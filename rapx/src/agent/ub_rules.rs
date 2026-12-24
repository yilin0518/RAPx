//! Stage I (`I. Bind UB obligations`): Fine-grained MIR UB operation matcher,
//! type-validity & `UnsafeCell` classifier, dominator-based CFG guard extractor,
//! and local-to-entry def-chain operand binder.
//!
//! Grounds MIR sites into the declarative 7-family / 19-rule UB taxonomy
//! (`C1.1`..`C7.2`) and Rust Reference Non-UB exclusions (`E1`..`E6`) defined
//! in `assets/agent-safety-spec.json`.

use crate::{
    agent::{
        model::{
            BoundOperand, GuardConditionInfo, GuardedObligation, MirSiteInfo, ObligationSummary,
            OperandLayoutInfo, SiteExitsInfo,
        },
        spec::{AgentSafetySpec, AtomicPredicate, UbOperationRuleSpec},
    },
    compat::MirTerminatorExt as _,
    util::mir_utils::{dep_callee_def_id, field_offset_in_bytes, layout_of_ty},
};
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{
    middle::codegen_fn_attrs::TargetFeatureKind,
    mir::{
        BasicBlock, BinOp, Body, CastKind, Local, Operand, Place, ProjectionElem, Rvalue,
        StatementKind, SwitchTargets, TerminatorKind, UnwindAction,
    },
    ty::{Ty, TyCtxt, TyKind, TypeVisitableExt},
};
use rustc_span::{BytePos, ExpnKind, Span};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Result of inspecting a MIR `Place` for raw-pointer dereference and
/// post-deref field/index offsets.
#[derive(Debug, Clone)]
pub struct RawDerefInfo<'tcx> {
    pub raw_ptr_ty: Ty<'tcx>,
    pub pointee_ty: Ty<'tcx>,
    pub final_ty: Ty<'tcx>,
    pub has_nonzero_post_deref_offset: bool,
}

/// Locals that hold the result of the compiler's safe `*box` deref lowering
/// (`CastKind::BoxDerefTransmute` plus copy/cast forwarding).
pub fn box_deref_transmute_locals(body: &Body<'_>) -> HashSet<Local> {
    let mut result = HashSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for bb in body.basic_blocks.iter() {
            for stmt in &bb.statements {
                let StatementKind::Assign(assign) = &stmt.kind else {
                    continue;
                };
                let (target, rhs) = &**assign;
                if !target.projection.is_empty() {
                    continue;
                }
                let from_box = if matches!(rhs, Rvalue::Cast(CastKind::BoxDerefTransmute, _, _)) {
                    true
                } else if let Rvalue::Use(Operand::Copy(p) | Operand::Move(p), ..)
                | Rvalue::Cast(_, Operand::Copy(p) | Operand::Move(p), _) = rhs
                {
                    p.projection.is_empty() && result.contains(&p.local)
                } else {
                    false
                };
                if from_box && result.insert(target.local) {
                    changed = true;
                }
            }
        }
    }
    result
}

/// Inspect a `Place` across its entire projection chain for a raw-pointer `Deref`
/// (excluding safe `*box` lowering locals) and any non-zero post-deref offset.
pub fn inspect_place_raw_deref<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller_def_id: DefId,
    body: &Body<'tcx>,
    place: &Place<'tcx>,
    box_derefs: &HashSet<Local>,
) -> Option<RawDerefInfo<'tcx>> {
    if box_derefs.contains(&place.local) {
        return None;
    }
    let mut cur_ty = body.local_decls[place.local].ty;
    let mut found: Option<(Ty<'tcx>, Ty<'tcx>)> = None;
    let mut has_nonzero_offset = false;

    for elem in place.projection.iter() {
        match elem {
            ProjectionElem::Deref => {
                if let TyKind::RawPtr(inner, _) = cur_ty.kind() {
                    if found.is_none() {
                        found = Some((cur_ty, *inner));
                    }
                    cur_ty = *inner;
                } else {
                    cur_ty = match cur_ty.kind() {
                        TyKind::Ref(_, inner, _) => *inner,
                        TyKind::Adt(adt, args) if adt.is_box() => args.type_at(0),
                        _ => break,
                    };
                }
            }
            ProjectionElem::Field(fidx, fty) => {
                if found.is_some() {
                    let off = field_offset_in_bytes(tcx, caller_def_id, cur_ty, fidx.as_usize());
                    if off > 0
                        || (layout_of_ty(tcx, caller_def_id, cur_ty).is_none()
                            && fidx.as_usize() > 0)
                    {
                        has_nonzero_offset = true;
                    }
                }
                cur_ty = fty;
            }
            ProjectionElem::Index(_)
            | ProjectionElem::ConstantIndex { .. }
            | ProjectionElem::Subslice { .. } => {
                let elem_ty = match cur_ty.kind() {
                    TyKind::Array(t, _) | TyKind::Slice(t) => Some(*t),
                    _ => None,
                };
                if let Some(et) = elem_ty {
                    if found.is_some() {
                        let is_zst =
                            layout_of_ty(tcx, caller_def_id, et).is_some_and(|l| l.size.bytes() == 0);
                        if !is_zst {
                            has_nonzero_offset = true;
                        }
                    }
                    cur_ty = et;
                }
            }
            _ => {}
        }
    }

    let (raw_ptr_ty, pointee_ty) = found?;
    let final_ty = place.ty(body, tcx).ty;
    Some(RawDerefInfo {
        raw_ptr_ty,
        pointee_ty,
        final_ty,
        has_nonzero_post_deref_offset: has_nonzero_offset,
    })
}

/// Whether `ty` directly (without crossing pointer/reference/`Box`/`PhantomData` indirection)
/// contains `core::cell::UnsafeCell` (e.g. `UnsafeCell<T>`, `SyncUnsafeCell<T>`, `AtomicU32`,
/// `AtomicPtr<T>`, `Cell<T>`, `RefCell<T>`, `[AtomicU8; 4]`).
pub fn ty_contains_direct_unsafe_cell<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    depth: usize,
) -> bool {
    if depth > 6 {
        return false;
    }
    match ty.kind() {
        TyKind::Adt(adt, args) => {
            if adt.is_box() || adt.is_phantom_data() {
                return false;
            }
            if tcx.lang_items().unsafe_cell_type() == Some(adt.did()) {
                return true;
            }
            for field in adt.all_fields() {
                let fty = field.ty(tcx, *args).skip_norm_wip();
                if ty_contains_direct_unsafe_cell(tcx, fty, depth + 1) {
                    return true;
                }
            }
            false
        }
        TyKind::Tuple(elems) => elems
            .iter()
            .any(|e| ty_contains_direct_unsafe_cell(tcx, e, depth + 1)),
        TyKind::Array(elem, _) | TyKind::Slice(elem) => {
            ty_contains_direct_unsafe_cell(tcx, *elem, depth + 1)
        }
        _ => false,
    }
}

/// Classify a Rust type's bit-level validity sensitivity for Stage I obligations:
/// - `"uninit_allowed"`: `MaybeUninit<..>`, `[MaybeUninit<..>; N]`, `()`, `[T; 0]`
/// - `"restricted_bit_pattern"`: `bool`, `char`, `str`, `!`, `&T`, `&mut T`, `fn(..)`,
///   `Box`, `dyn Trait`, `enum`, `NonNull`, `NonZero*` (or composite containing them)
/// - `"generic_or_unknown"`: contains generic `TyKind::Param`, alias, or `union`
/// - `"arbitrary_init_bits"`: integers, floats, thin raw pointers, or composites thereof
pub fn classify_type_validity<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    depth: usize,
) -> &'static str {
    if depth > 6 {
        return "generic_or_unknown";
    }
    match ty.kind() {
        TyKind::Bool
        | TyKind::Char
        | TyKind::Str
        | TyKind::Never
        | TyKind::Ref(..)
        | TyKind::FnPtr(..)
        | TyKind::Dynamic(..) => "restricted_bit_pattern",
        TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) => "arbitrary_init_bits",
        TyKind::RawPtr(inner, _) => {
            if matches!(inner.kind(), TyKind::Dynamic(..)) {
                "restricted_bit_pattern"
            } else {
                "arbitrary_init_bits"
            }
        }
        TyKind::Param(_) | TyKind::Alias(..) => "generic_or_unknown",
        TyKind::Tuple(elems) => {
            if elems.is_empty() {
                return "uninit_allowed";
            }
            let mut has_unknown = false;
            let mut all_uninit = true;
            for e in elems.iter() {
                match classify_type_validity(tcx, e, depth + 1) {
                    "restricted_bit_pattern" => return "restricted_bit_pattern",
                    "generic_or_unknown" => {
                        has_unknown = true;
                        all_uninit = false;
                    }
                    "uninit_allowed" => {}
                    _ => all_uninit = false,
                }
            }
            if all_uninit {
                "uninit_allowed"
            } else if has_unknown {
                "generic_or_unknown"
            } else {
                "arbitrary_init_bits"
            }
        }
        TyKind::Array(elem, len) => {
            if len.try_to_target_usize(tcx) == Some(0) {
                return "uninit_allowed";
            }
            classify_type_validity(tcx, *elem, depth + 1)
        }
        TyKind::Slice(elem) => classify_type_validity(tcx, *elem, depth + 1),
        TyKind::Adt(adt, args) => {
            if tcx.lang_items().maybe_uninit() == Some(adt.did()) || adt.is_phantom_data() {
                return "uninit_allowed";
            }
            if adt.is_box() || adt.is_enum() {
                return "restricted_bit_pattern";
            }
            let path = tcx.def_path_str(adt.did());
            if path.contains("NonNull") || path.contains("NonZero") {
                return "restricted_bit_pattern";
            }
            if adt.is_union() {
                return "generic_or_unknown";
            }
            let mut has_unknown = false;
            let mut all_uninit = true;
            for field in adt.all_fields() {
                let fty = field.ty(tcx, *args).skip_norm_wip();
                match classify_type_validity(tcx, fty, depth + 1) {
                    "restricted_bit_pattern" => return "restricted_bit_pattern",
                    "generic_or_unknown" => {
                        has_unknown = true;
                        all_uninit = false;
                    }
                    "uninit_allowed" => {}
                    _ => all_uninit = false,
                }
            }
            if all_uninit {
                "uninit_allowed"
            } else if has_unknown {
                "generic_or_unknown"
            } else {
                "arbitrary_init_bits"
            }
        }
        _ => "generic_or_unknown",
    }
}

/// Whether `ty` carries pointer/reference provenance bytes.
pub fn ty_has_pointer_provenance<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, depth: usize) -> bool {
    if depth > 5 {
        return false;
    }
    match ty.kind() {
        TyKind::RawPtr(..) | TyKind::Ref(..) | TyKind::FnPtr(..) => true,
        TyKind::Adt(adt, args) => {
            if adt.is_phantom_data() {
                return false;
            }
            if adt.is_box() {
                return true;
            }
            let path = tcx.def_path_str(adt.did());
            if path.contains("NonNull") || path.contains("Unique") {
                return true;
            }
            adt.all_fields()
                .any(|f| ty_has_pointer_provenance(tcx, f.ty(tcx, *args).skip_norm_wip(), depth + 1))
        }
        TyKind::Tuple(elems) => elems
            .iter()
            .any(|e| ty_has_pointer_provenance(tcx, e, depth + 1)),
        TyKind::Array(e, _) | TyKind::Slice(e) => ty_has_pointer_provenance(tcx, *e, depth + 1),
        _ => false,
    }
}

/// Whether `ty` exposes integer/float/bool/char scalar bytes (sensitive to CTFE provenance rules).
pub fn ty_has_raw_scalar_bytes<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, depth: usize) -> bool {
    if depth > 5 {
        return false;
    }
    match ty.kind() {
        TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char => true,
        TyKind::Adt(adt, args) => {
            if tcx.lang_items().maybe_uninit() == Some(adt.did()) || adt.is_phantom_data() {
                return false;
            }
            adt.all_fields()
                .any(|f| ty_has_raw_scalar_bytes(tcx, f.ty(tcx, *args).skip_norm_wip(), depth + 1))
        }
        TyKind::Tuple(elems) => elems
            .iter()
            .any(|e| ty_has_raw_scalar_bytes(tcx, e, depth + 1)),
        TyKind::Array(e, _) | TyKind::Slice(e) => ty_has_raw_scalar_bytes(tcx, *e, depth + 1),
        _ => false,
    }
}

/// Lightweight wrapper/pointer tag classifier for bound operand types.
pub fn operand_wrapper_tags<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Vec<String> {
    let mut tags = BTreeSet::new();
    collect_op_tags(tcx, ty, 0, &mut tags);
    tags.into_iter().collect()
}

fn collect_op_tags<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    depth: usize,
    tags: &mut BTreeSet<String>,
) {
    if depth > 2 {
        return;
    }
    match ty.kind() {
        TyKind::RawPtr(inner, mutbl) => {
            tags.insert(if mutbl.is_mut() {
                "raw_ptr_mut".to_string()
            } else {
                "raw_ptr_const".to_string()
            });
            collect_op_tags(tcx, *inner, depth + 1, tags);
        }
        TyKind::Ref(_, inner, mutbl) => {
            if depth == 0 {
                tags.insert(if mutbl.is_mut() {
                    "mut_ref".to_string()
                } else {
                    "shared_ref".to_string()
                });
            }
            if matches!(inner.kind(), TyKind::Slice(_) | TyKind::Str) {
                tags.insert("slice".to_string());
            }
            collect_op_tags(tcx, *inner, depth + 1, tags);
        }
        TyKind::Slice(_) | TyKind::Str => {
            tags.insert("slice".to_string());
        }
        TyKind::Adt(adt, args) => {
            if tcx.lang_items().unsafe_cell_type() == Some(adt.did()) {
                tags.insert("unsafe_cell".to_string());
            }
            if tcx.lang_items().maybe_uninit() == Some(adt.did()) {
                tags.insert("maybe_uninit".to_string());
            }
            let path = tcx.def_path_str(adt.did());
            if path.contains("NonNull") {
                tags.insert("non_null".to_string());
            }
            if path.contains("Atomic") {
                tags.insert("atomic".to_string());
            }
            if path.contains("ManuallyDrop") {
                tags.insert("manually_drop".to_string());
            }
            if path.contains("Layout") {
                tags.insert("alloc_layout".to_string());
            }
            if adt.is_union() {
                tags.insert("union".to_string());
            }
            for inner in args.types() {
                collect_op_tags(tcx, inner, depth + 1, tags);
            }
        }
        _ => {}
    }
}

/// Whether `ty` is provably fully initialized with NO uninitialized bytes or padding
/// (used to recognize provably runtime-safe `CastKind::Transmute` into `arbitrary_init_bits` types).
pub fn ty_is_padding_free_initialized<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    depth: usize,
) -> bool {
    if depth > 5 {
        return false;
    }
    match ty.kind() {
        TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::Bool
        | TyKind::Char
        | TyKind::RawPtr(..)
        | TyKind::Ref(..)
        | TyKind::FnPtr(..) => true,
        TyKind::Array(elem, _) => ty_is_padding_free_initialized(tcx, *elem, depth + 1),
        TyKind::Adt(adt, _) => {
            if !matches!(
                tcx.crate_name(adt.did().krate).as_str(),
                "core" | "alloc" | "std"
            ) {
                return false;
            }
            let path = strip_generic_args(&tcx.def_path_str(adt.did()));
            let tail = path.rsplit("::").next().unwrap_or("");
            matches!(tail, "NonNull" | "NonZero")
                || tail.starts_with("NonZeroU")
                || tail.starts_with("NonZeroI")
        }
        _ => false,
    }
}

/// Extract pointee `Ty` if `ty` is `*const T`, `*mut T`, `&T`, `&mut T`, `Box<T>`, `NonNull<T>`, or `Unique<T>`.
pub fn extract_ptr_pointee_ty<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    match ty.kind() {
        TyKind::RawPtr(inner, _) | TyKind::Ref(_, inner, _) => Some(*inner),
        TyKind::Adt(adt, args) => {
            if adt.is_box() {
                return Some(args.type_at(0));
            }
            let path = tcx.def_path_str(adt.did());
            if path.contains("NonNull") || path.contains("Unique") {
                args.types().next()
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Find the dynamically-sized tail of a Rust type (following the last field of a struct/tuple).
pub fn unsized_tail_ty<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, depth: usize) -> Option<Ty<'tcx>> {
    if depth > 8 {
        return None;
    }
    match ty.kind() {
        TyKind::Slice(_) | TyKind::Str | TyKind::Dynamic(..) | TyKind::Foreign(_) => Some(ty),
        TyKind::Tuple(elems) => elems
            .last()
            .and_then(|last| unsized_tail_ty(tcx, *last, depth + 1)),
        TyKind::Adt(adt, args) if adt.is_struct() => adt
            .non_enum_variant()
            .fields
            .raw
            .last()
            .and_then(|f| unsized_tail_ty(tcx, f.ty(tcx, *args).skip_norm_wip(), depth + 1)),
        _ => None,
    }
}

/// Sound zero-byte check: returns `true` ONLY if the total accessed byte size of `ty` is
/// provably `0` at compile time:
/// - Sized compile-time ZST (`layout.is_sized() && layout.size.bytes() == 0`, e.g. `()`, `[u64; 0]`), OR
/// - Unsized slice-tailed DST whose sized head is 0 bytes AND slice element is itself a compile-time ZST
///   (e.g. `[()]`, `struct Wrap([()])`).
///
/// Unsized slices with non-ZST elements (e.g. `[u8]`, `[MaybeUninit<u8>]`, `str`, `UninitSlice`)
/// or `dyn Trait` ALWAYS return `false`, even though `rustc_abi::Layout::size` reports `0` for their
/// sized head prefix!
pub fn is_proven_zero_byte_pointee<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_def_id: DefId,
    ty: Ty<'tcx>,
) -> bool {
    let Some(layout) = layout_of_ty(tcx, owner_def_id, ty) else {
        return false;
    };
    if layout.is_sized() {
        return layout.size.bytes() == 0;
    }
    if layout.size.bytes() != 0 {
        return false;
    }
    match unsized_tail_ty(tcx, ty, 0).map(|t| t.kind()) {
        Some(TyKind::Slice(elem)) => is_proven_zero_byte_pointee(tcx, owner_def_id, *elem),
        _ => false,
    }
}

/// Sound alignment-1 check: returns `true` ONLY when `align_of::<ty>() == 1` is statically known.
/// Accepts sized types (`u8`, `MaybeUninit<u8>`) and slice-tailed DSTs (`[u8]`, `[MaybeUninit<u8>]`,
/// `str`, `UninitSlice`), while rejecting `dyn Trait` (whose alignment is dynamic in the vtable).
pub fn is_proven_align_one_pointee<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_def_id: DefId,
    ty: Ty<'tcx>,
) -> bool {
    let Some(layout) = layout_of_ty(tcx, owner_def_id, ty) else {
        return false;
    };
    if layout.is_unsized()
        && matches!(
            unsized_tail_ty(tcx, ty, 0).map(|t| t.kind()),
            Some(TyKind::Dynamic(..) | TyKind::Foreign(_)) | None
        )
    {
        return false;
    }
    layout.align.bytes() == 1
}

/// Compute structured compiler layout metadata for an operand type (or its pointee type when pointer-like).
pub fn compute_operand_layout<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner_def_id: DefId,
    ty: Ty<'tcx>,
) -> OperandLayoutInfo {
    let target_ty = extract_ptr_pointee_ty(tcx, ty).unwrap_or(ty);
    let is_generic = target_ty.has_param() || matches!(target_ty.kind(), TyKind::Alias(..));
    let layout = layout_of_ty(tcx, owner_def_id, target_ty);
    let is_zst = is_proven_zero_byte_pointee(tcx, owner_def_id, target_ty);
    let is_sized = layout.is_some_and(|l| l.is_sized());
    let size_bytes = if is_sized {
        layout.map(|l| l.size.bytes())
    } else if is_zst {
        Some(0)
    } else {
        None
    };
    let align_bytes = match layout {
        None => None,
        Some(l) if l.is_unsized() => match unsized_tail_ty(tcx, target_ty, 0).map(|t| t.kind()) {
            Some(TyKind::Dynamic(..) | TyKind::Foreign(_)) | None => None,
            _ => Some(l.align.bytes()),
        },
        Some(l) => Some(l.align.bytes()),
    };

    OperandLayoutInfo {
        target_ty: target_ty.to_string(),
        is_sized,
        size_bytes,
        align_bytes,
        is_zst,
        is_generic,
    }
}

/// Extract pointee type text if `ty` is `*const T`, `*mut T`, `&T`, `&mut T`, or `NonNull<T>`.
pub fn pointee_ty_str<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<String> {
    extract_ptr_pointee_ty(tcx, ty).map(|t| t.to_string())
}

/// Maps each MIR local to an approximate entry-oriented expression and tracks
/// compiler-generated `Operand::RuntimeChecks` locals to ignore in guard extraction.
pub struct BodyOriginContext {
    pub local_origins: HashMap<Local, String>,
    pub runtime_check_locals: HashSet<Local>,
}

fn format_place_with_origin<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    place: &Place<'tcx>,
    origins: &HashMap<Local, String>,
) -> String {
    let base = origins
        .get(&place.local)
        .cloned()
        .unwrap_or_else(|| format!("local:{:?}", place.local));
    if place.projection.is_empty() {
        return base;
    }
    let mut cur = base;
    let mut cur_ty = body.local_decls[place.local].ty;
    for elem in place.projection.iter() {
        match elem {
            ProjectionElem::Deref => {
                cur_ty = match cur_ty.kind() {
                    TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => *inner,
                    TyKind::Adt(adt, args) if adt.is_box() => args.type_at(0),
                    _ => cur_ty,
                };
            }
            ProjectionElem::Field(fidx, fty) => {
                let fname = if let TyKind::Adt(adt, _) = cur_ty.kind()
                    && !adt.is_enum()
                {
                    adt.non_enum_variant()
                        .fields
                        .get(fidx)
                        .map(|f| f.name.to_string())
                        .unwrap_or_else(|| fidx.as_usize().to_string())
                } else {
                    fidx.as_usize().to_string()
                };
                cur = format!("{cur}.{fname}");
                cur_ty = fty;
            }
            ProjectionElem::Index(idx_local) => {
                let idx_s = origins
                    .get(&idx_local)
                    .cloned()
                    .unwrap_or_else(|| format!("{idx_local:?}"));
                cur = format!("{cur}[{idx_s}]");
                if let TyKind::Array(et, _) | TyKind::Slice(et) = cur_ty.kind() {
                    cur_ty = *et;
                }
            }
            ProjectionElem::ConstantIndex { offset, .. } => {
                cur = format!("{cur}[{offset}]");
                if let TyKind::Array(et, _) | TyKind::Slice(et) = cur_ty.kind() {
                    cur_ty = *et;
                }
            }
            _ => {}
        }
    }
    let _ = tcx;
    cur
}

pub fn format_operand_origin<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    op: &Operand<'tcx>,
    origins: &HashMap<Local, String>,
) -> String {
    match op {
        Operand::Copy(p) | Operand::Move(p) => format_place_with_origin(tcx, body, p, origins),
        Operand::Constant(c) => {
            if let Some(static_id) = c.check_static_ptr(tcx) {
                format!("static:{}", tcx.def_path_str(static_id))
            } else {
                format!("const:{c}")
            }
        }
        Operand::RuntimeChecks(rc) => format!("runtime_check:{rc:?}"),
    }
}

/// Idempotently mark an origin expression as having undergone pointer offset arithmetic,
/// capping string length to keep grouped formulas compact across loops.
pub fn append_offset_origin(base: &str) -> String {
    let s = if base.ends_with("+offset") {
        base.to_string()
    } else {
        format!("{base}+offset")
    };
    if s.chars().count() > 120 {
        let mut trimmed: String = s.chars().take(110).collect();
        trimmed.push_str("..+offset");
        trimmed
    } else {
        s
    }
}

fn is_entry_rooted(origin: &str) -> bool {
    origin.starts_with("param:")
        || origin.starts_with("callee_param:")
        || origin.starts_with("static:")
}

fn insert_or_upgrade_origin(origins: &mut HashMap<Local, String>, loc: Local, candidate: String) {
    match origins.get(&loc) {
        None => {
            origins.insert(loc, candidate);
        }
        Some(existing) if !is_entry_rooted(existing) && is_entry_rooted(&candidate) => {
            origins.insert(loc, candidate);
        }
        _ => {}
    }
}

/// Build a lightweight local-to-entry origin map (5 relaxation passes, supporting cross-call
/// `param_origins` propagation and loop-friendly `+offset` folding) plus the set of
/// `RuntimeChecks` locals (`ub_checks` / overflow flags).
pub fn build_body_origin_context<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    depth: usize,
    param_origins: &[String],
) -> BodyOriginContext {
    let mut origins: HashMap<Local, String> = HashMap::new();
    let mut runtime_check_locals: HashSet<Local> = HashSet::new();

    for arg_idx in 0..body.arg_count {
        let local = Local::from_usize(arg_idx + 1);
        let label = if depth == 0 {
            if let Some(raw) = param_origins.get(arg_idx).filter(|s| !s.is_empty()) {
                if raw.starts_with("param:") {
                    raw.clone()
                } else {
                    format!("param:{arg_idx}({raw})")
                }
            } else {
                format!("param:{arg_idx}(_)")
            }
        } else if let Some(propagated) = param_origins.get(arg_idx).filter(|s| !s.is_empty()) {
            propagated.clone()
        } else {
            format!("callee_param:{arg_idx}")
        };
        origins.insert(local, label);
    }

    for _pass in 0..5 {
        for bb in body.basic_blocks.iter() {
            for stmt in &bb.statements {
                let StatementKind::Assign(assign) = &stmt.kind else {
                    continue;
                };
                let (lhs, rhs) = &**assign;
                if !lhs.projection.is_empty() {
                    continue;
                }
                match rhs {
                    Rvalue::Use(Operand::RuntimeChecks(_), ..) => {
                        runtime_check_locals.insert(lhs.local);
                    }
                    Rvalue::Use(op, ..) => {
                        if let Operand::Copy(p) | Operand::Move(p) = op
                            && p.projection.is_empty()
                            && runtime_check_locals.contains(&p.local)
                        {
                            runtime_check_locals.insert(lhs.local);
                        }
                        let expr = format_operand_origin(tcx, body, op, &origins);
                        insert_or_upgrade_origin(&mut origins, lhs.local, expr);
                    }
                    Rvalue::Ref(_, _, p)
                    | Rvalue::RawPtr(_, p)
                    | Rvalue::CopyForDeref(p)
                    | Rvalue::Discriminant(p) => {
                        let expr = format_place_with_origin(tcx, body, p, &origins);
                        insert_or_upgrade_origin(&mut origins, lhs.local, expr);
                    }
                    Rvalue::Cast(_, op, _) => {
                        let expr = format_operand_origin(tcx, body, op, &origins);
                        insert_or_upgrade_origin(&mut origins, lhs.local, expr);
                    }
                    Rvalue::UnaryOp(uop, op) => {
                        let inner = format_operand_origin(tcx, body, op, &origins);
                        insert_or_upgrade_origin(&mut origins, lhs.local, format!("{uop:?}({inner})"));
                    }
                    Rvalue::BinaryOp(BinOp::Offset, pair) => {
                        let sa = format_operand_origin(tcx, body, &pair.0, &origins);
                        insert_or_upgrade_origin(
                            &mut origins,
                            lhs.local,
                            append_offset_origin(&sa),
                        );
                    }
                    Rvalue::BinaryOp(bop, pair) => {
                        let (a, b) = &**pair;
                        let sa = format_operand_origin(tcx, body, a, &origins);
                        let sb = format_operand_origin(tcx, body, b, &origins);
                        insert_or_upgrade_origin(
                            &mut origins,
                            lhs.local,
                            format!("({sa} {bop:?} {sb})"),
                        );
                    }
                    _ => {}
                }
            }

            if let TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } = &bb.rapx_terminator().kind
                && destination.projection.is_empty()
                && let Some(callee_id) = dep_callee_def_id(func)
            {
                let path = tcx.def_path_str(callee_id);
                if path.contains("ub_checks::") {
                    runtime_check_locals.insert(destination.local);
                    continue;
                }
                if let Some(arg0) = args.first() {
                    let a0 = format_operand_origin(tcx, body, &arg0.node, &origins);
                    if path.ends_with("::is_null") {
                        insert_or_upgrade_origin(
                            &mut origins,
                            destination.local,
                            format!("{a0}.is_null()"),
                        );
                    } else if path.ends_with("::add")
                        || path.ends_with("::sub")
                        || path.ends_with("::offset")
                        || path.ends_with("::byte_add")
                        || path.ends_with("::byte_sub")
                        || path.ends_with("::byte_offset")
                        || path.ends_with("::wrapping_add")
                        || path.ends_with("::wrapping_sub")
                        || path.ends_with("::wrapping_offset")
                        || path.ends_with("::wrapping_byte_add")
                        || path.ends_with("::wrapping_byte_sub")
                        || path.ends_with("::wrapping_byte_offset")
                    {
                        let arg0_ty = arg0.node.ty(body, tcx);
                        let is_ptr_like = matches!(arg0_ty.kind(), TyKind::RawPtr(..) | TyKind::Ref(..))
                            || matches!(arg0_ty.kind(), TyKind::Adt(adt, _) if tcx.def_path_str(adt.did()).contains("NonNull"));
                        if is_ptr_like || path.contains("ptr::") || path.contains("NonNull") {
                            insert_or_upgrade_origin(
                                &mut origins,
                                destination.local,
                                append_offset_origin(&a0),
                            );
                        }
                    } else if path.ends_with("::new_unchecked")
                        || path.ends_with("::assume_init")
                        || path.ends_with("::assume_init_ref")
                        || path.ends_with("::assume_init_mut")
                        || path.ends_with("::as_non_null_ptr")
                        || path.ends_with("::as_slice")
                    {
                        insert_or_upgrade_origin(&mut origins, destination.local, a0);
                    } else if path.ends_with("::as_ptr")
                        || path.ends_with("::as_mut_ptr")
                        || path.ends_with("::cast")
                        || path.ends_with("::cast_mut")
                        || path.ends_with("::cast_const")
                        || path.ends_with("::get")
                        || path.ends_with("::deref")
                        || path.ends_with("::deref_mut")
                        || path.ends_with("::addr")
                    {
                        let short = path.rsplit("::").next().unwrap_or("call");
                        insert_or_upgrade_origin(
                            &mut origins,
                            destination.local,
                            format!("{a0}.{short}()"),
                        );
                    } else if path.ends_with("::len") {
                        insert_or_upgrade_origin(
                            &mut origins,
                            destination.local,
                            format!("{a0}.len()"),
                        );
                    }
                }
            }
        }
    }

    BodyOriginContext {
        local_origins: origins,
        runtime_check_locals,
    }
}

/// Bind a MIR `Operand` to a structured `BoundOperand` with monomorphized type & layout metadata.
pub fn bind_operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    origin_ctx: &BodyOriginContext,
    layout_owner_def_id: DefId,
    subst_ty: &dyn Fn(Ty<'tcx>) -> Ty<'tcx>,
    role: &str,
    op: &Operand<'tcx>,
) -> BoundOperand {
    let ty = subst_ty(op.ty(body, tcx));
    BoundOperand {
        role: role.to_string(),
        mir_expr: format!("{op:?}"),
        ty: ty.to_string(),
        pointee_ty: pointee_ty_str(tcx, ty),
        entry_origin: format_operand_origin(tcx, body, op, &origin_ctx.local_origins),
        wrapper_tags: operand_wrapper_tags(tcx, ty),
        layout: Some(compute_operand_layout(tcx, layout_owner_def_id, ty)),
    }
}

/// Bind a MIR `Place` to a structured `BoundOperand` with monomorphized type & layout metadata.
pub fn bind_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    origin_ctx: &BodyOriginContext,
    layout_owner_def_id: DefId,
    subst_ty: &dyn Fn(Ty<'tcx>) -> Ty<'tcx>,
    role: &str,
    place: &Place<'tcx>,
) -> BoundOperand {
    let ty = subst_ty(place.ty(body, tcx).ty);
    BoundOperand {
        role: role.to_string(),
        mir_expr: format!("{place:?}"),
        ty: ty.to_string(),
        pointee_ty: pointee_ty_str(tcx, ty),
        entry_origin: format_place_with_origin(tcx, body, place, &origin_ctx.local_origins),
        wrapper_tags: operand_wrapper_tags(tcx, ty),
        layout: Some(compute_operand_layout(tcx, layout_owner_def_id, ty)),
    }
}

/// Bind a raw-pointer-dereferencing MIR `Place` (`*ptr`, `(*ptr).field`, etc.)
/// with uniform pointer `ty`, `pointee_ty`, pointer `wrapper_tags`, and `layout` metadata.
pub fn bind_deref_ptr_place<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    origin_ctx: &BodyOriginContext,
    layout_owner_def_id: DefId,
    subst_ty: &dyn Fn(Ty<'tcx>) -> Ty<'tcx>,
    role: &str,
    place: &Place<'tcx>,
    deref_info: &RawDerefInfo<'tcx>,
) -> BoundOperand {
    let raw_ptr_ty = subst_ty(deref_info.raw_ptr_ty);
    let pointee_ty = subst_ty(deref_info.pointee_ty);
    BoundOperand {
        role: role.to_string(),
        mir_expr: format!("{place:?}"),
        ty: raw_ptr_ty.to_string(),
        pointee_ty: Some(pointee_ty.to_string()),
        entry_origin: format_place_with_origin(tcx, body, place, &origin_ctx.local_origins),
        wrapper_tags: operand_wrapper_tags(tcx, raw_ptr_ty),
        layout: Some(compute_operand_layout(tcx, layout_owner_def_id, raw_ptr_ty)),
    }
}

/// Rule B4: If `span` expands from `debug_assert*!` or `assert_unsafe_precondition!`
/// (`ub_checks`), return that macro invocation's immediate `call_site` span (NOT the
/// outermost `source_callsite()`, so a `debug_assert!` inside another user macro does
/// not swallow sibling statements of that outer macro).
pub fn debug_or_ub_assert_callsite_span(tcx: TyCtxt<'_>, mut span: Span) -> Option<Span> {
    let mut depth = 0usize;
    while span.from_expansion() && depth < 16 {
        let expn_data = span.ctxt().outer_expn_data();
        if let ExpnKind::Macro(_, sym) = expn_data.kind {
            let name = sym.as_str();
            if name.starts_with("debug_assert")
                || name.starts_with("assert_unsafe_precondition")
            {
                return Some(expn_data.call_site);
            }
        }
        if let Some(macro_did) = expn_data.macro_def_id {
            let path = tcx.def_path_str(macro_did);
            if path.contains("debug_assert")
                || path.contains("assert_unsafe_precondition")
                || path.contains("ub_checks::")
            {
                return Some(expn_data.call_site);
            }
        }
        if expn_data.call_site == span {
            break;
        }
        span = expn_data.call_site;
        depth += 1;
    }
    None
}

/// Rule B4: Detect whether `span` originates from `debug_assert*!` or
/// `assert_unsafe_precondition!` (`ub_checks`) by walking its macro expansion
/// backtrace. Works even in `dev` profile where `cfg!(debug_assertions)` folds
/// to `true` before MIR construction.
pub fn span_is_debug_or_ub_assert(tcx: TyCtxt<'_>, span: Span) -> bool {
    debug_or_ub_assert_callsite_span(tcx, span).is_some()
}

/// Rule B4: Pre-collect immediate `call_site` byte ranges for all `debug_assert*!`
/// and `assert_unsafe_precondition!` invocations in `body`. Because arguments inside
/// `debug_assert!(end.sub(...) >= start)` may retain user call-site hygiene
/// (`from_expansion() == false`), checking span containment against these ranges
/// catches the entire assertion body without touching sibling statements or real `assert!`.
pub fn collect_debug_assert_callsite_ranges(
    tcx: TyCtxt<'_>,
    body: &Body<'_>,
) -> Vec<(BytePos, BytePos)> {
    let mut ranges: Vec<(BytePos, BytePos)> = Vec::new();
    let mut record = |span: Span| {
        if let Some(cs) = debug_or_ub_assert_callsite_span(tcx, span)
            && !cs.is_dummy()
            && cs.lo() < cs.hi()
        {
            ranges.push((cs.lo(), cs.hi()));
        }
    };
    for bb in body.basic_blocks.iter() {
        for stmt in &bb.statements {
            record(stmt.source_info.span);
        }
        record(bb.rapx_terminator().source_info.span);
    }
    ranges.sort_unstable();
    ranges.dedup();
    ranges
}

/// Rule B4: Returns `true` if `span` either expands from a `debug_assert*!` /
/// `assert_unsafe_precondition!` macro OR falls inside a collected invocation range.
pub fn span_in_debug_or_ub_assert(
    tcx: TyCtxt<'_>,
    span: Span,
    debug_ranges: &[(BytePos, BytePos)],
) -> bool {
    if span_is_debug_or_ub_assert(tcx, span) {
        return true;
    }
    if span.is_dummy() {
        return false;
    }
    let lo = span.lo();
    let hi = span.hi();
    debug_ranges
        .iter()
        .any(|&(rlo, rhi)| lo >= rlo && hi <= rhi)
}

/// Rule B4: Return `true` specifically when `span` comes from `assert_unsafe_precondition!`
/// or `ub_checks::` (runtime UB precondition checks, distinct from user `debug_assert!`).
pub fn span_is_ub_precondition_check(tcx: TyCtxt<'_>, mut span: Span) -> bool {
    let mut depth = 0usize;
    while span.from_expansion() && depth < 16 {
        let expn_data = span.ctxt().outer_expn_data();
        if let ExpnKind::Macro(_, sym) = expn_data.kind
            && sym.as_str().starts_with("assert_unsafe_precondition")
        {
            return true;
        }
        if let Some(macro_did) = expn_data.macro_def_id {
            let path = tcx.def_path_str(macro_did);
            if path.contains("assert_unsafe_precondition") || path.contains("ub_checks::") {
                return true;
            }
        }
        if expn_data.call_site == span {
            break;
        }
        span = expn_data.call_site;
        depth += 1;
    }
    false
}

/// Rule B4: Check whether a dominating `SwitchInt` terminator at `dom` belongs to a
/// `debug_assert*!` or `assert_unsafe_precondition!` expansion (inspecting both the
/// switch span and its non-dominating sibling branch target spans, since the condition
/// token itself may carry user call-site hygiene while the panic arm carries macro hygiene).
pub fn switch_is_debug_or_ub_assert(
    tcx: TyCtxt<'_>,
    body: &Body<'_>,
    dom: BasicBlock,
    dom_succ: BasicBlock,
    targets: &SwitchTargets,
) -> bool {
    let dom_term = body.basic_blocks[dom].rapx_terminator();
    if span_is_debug_or_ub_assert(tcx, dom_term.source_info.span) {
        return true;
    }
    // Check sibling (non-dominating) targets: in `debug_assert!(cond)`, the failing arm
    // executes panic/assert_failed whose span traces back to `debug_assert*!`.
    let mut sibling_bbs: Vec<BasicBlock> = targets
        .iter()
        .map(|(_, t)| t)
        .chain(std::iter::once(targets.otherwise()))
        .filter(|t| *t != dom_succ)
        .collect();
    sibling_bbs.sort();
    sibling_bbs.dedup();
    for sbb in sibling_bbs {
        let mut cur = sbb;
        for _hop in 0..3 {
            let bb_data = &body.basic_blocks[cur];
            let term = bb_data.rapx_terminator();
            if span_is_debug_or_ub_assert(tcx, term.source_info.span) {
                // Only treat the whole switch as a debug_assert if the sibling arm
                // does not execute a non-macro `Return` (which would still run in release).
                if !matches!(term.kind, TerminatorKind::Return) {
                    return true;
                }
            }
            if bb_data
                .statements
                .iter()
                .any(|s| span_is_debug_or_ub_assert(tcx, s.source_info.span))
            {
                if !matches!(term.kind, TerminatorKind::Return) {
                    return true;
                }
            }
            if let TerminatorKind::Goto { target, .. } = term.kind {
                cur = target;
            } else {
                break;
            }
        }
    }
    false
}

/// Dominator-based CFG branch guard extraction: collects conditions from every
/// strict dominator `SwitchInt` whose single-predecessor arm dominates `bb`,
/// automatically ignoring `ub_checks`, `Operand::RuntimeChecks`, and `debug_assert*!` branches.
pub fn extract_dominating_guards<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    origin_ctx: &BodyOriginContext,
    bb: BasicBlock,
) -> GuardConditionInfo {
    let dominators = body.basic_blocks.dominators();
    let predecessors = body.basic_blocks.predecessors();
    if !dominators.is_reachable(bb) {
        return GuardConditionInfo::default();
    }

    let mut dom_chain: Vec<BasicBlock> = Vec::new();
    let mut cur = dominators.immediate_dominator(bb);
    while let Some(d) = cur {
        dom_chain.push(d);
        cur = dominators.immediate_dominator(d);
    }
    // Reverse so guards appear from entry toward `bb`.
    dom_chain.reverse();

    let mut conditions = Vec::new();
    for dom in dom_chain {
        let TerminatorKind::SwitchInt {
            ref discr,
            ref targets,
        } = body.basic_blocks[dom].rapx_terminator().kind
        else {
            continue;
        };

        // Ignore `Operand::RuntimeChecks` (`ub_checks`, `overflow_checks`).
        match discr {
            Operand::RuntimeChecks(_) => continue,
            Operand::Copy(p) | Operand::Move(p)
                if p.projection.is_empty() && origin_ctx.runtime_check_locals.contains(&p.local) =>
            {
                continue;
            }
            _ => {}
        }

        // Collect all unique targets of this SwitchInt that dominate `bb` and have `dom` as sole predecessor.
        let mut arm_targets: BTreeMap<BasicBlock, (Vec<u128>, bool)> = BTreeMap::new();
        for (val, tgt) in targets.iter() {
            arm_targets.entry(tgt).or_default().0.push(val);
        }
        arm_targets.entry(targets.otherwise()).or_default().1 = true;

        let dom_succs: Vec<(BasicBlock, Vec<u128>, bool)> = arm_targets
            .into_iter()
            .filter(|(tgt, _)| dominators.dominates(*tgt, bb) && predecessors[*tgt].len() == 1)
            .map(|(tgt, (vals, is_other))| (tgt, vals, is_other))
            .collect();

        if dom_succs.len() != 1 {
            continue;
        }
        let (succ, vals, is_otherwise) = &dom_succs[0];
        // Rule B4: Never treat `debug_assert*!` or `assert_unsafe_precondition!` as a valid guard.
        if switch_is_debug_or_ub_assert(tcx, body, dom, *succ, targets) {
            continue;
        }
        let discr_ty = discr.ty(body, tcx);
        let discr_expr = format_operand_origin(tcx, body, discr, &origin_ctx.local_origins);

        let cond_str = if discr_ty.is_bool() {
            if *is_otherwise && vals.is_empty() {
                format!("{discr_expr} == true")
            } else if vals.as_slice() == [0] && !*is_otherwise {
                format!("{discr_expr} == false")
            } else if vals.as_slice() == [1] && !*is_otherwise {
                format!("{discr_expr} == true")
            } else {
                format!("{discr_expr} matches {vals:?}")
            }
        } else if *is_otherwise && vals.is_empty() {
            let excluded: Vec<String> = targets.iter().map(|(v, _)| v.to_string()).collect();
            format!("{discr_expr} not in {{{}}}", excluded.join(", "))
        } else if vals.len() == 1 && !*is_otherwise {
            format!("{discr_expr} == {}", vals[0])
        } else {
            let joined: Vec<String> = vals.iter().map(u128::to_string).collect();
            format!("{discr_expr} in {{{}}}", joined.join(", "))
        };
        conditions.push(cond_str);
    }

    GuardConditionInfo {
        is_conditional: !conditions.is_empty(),
        branch_conditions: conditions,
    }
}

/// Format a compiler `Span` as `file:line`.
pub fn format_span(tcx: TyCtxt<'_>, span: Span) -> String {
    let sm = tcx.sess.source_map();
    let loc = sm.lookup_char_pos(span.source_callsite().lo());
    let file = loc.file.name.prefer_remapped_unconditionally().to_string();
    format!("{file}:{}", loc.line)
}

/// Extract a compact single-line Rust source snippet for `span` (truncated to 200 chars).
pub fn format_source_snippet(tcx: TyCtxt<'_>, span: Span) -> Option<String> {
    let cs = span.source_callsite();
    if cs.is_dummy() {
        return None;
    }
    let sm = tcx.sess.source_map();
    let raw = sm
        .span_to_snippet(cs)
        .ok()
        .filter(|s| !s.trim().is_empty())
        .or_else(|| {
            let loc = sm.lookup_char_pos(cs.lo());
            loc.file
                .get_line(loc.line.saturating_sub(1))
                .map(|cow| cow.into_owned())
        })?;
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.is_empty() {
        return None;
    }
    if collapsed.chars().count() > 200 {
        let mut s: String = collapsed.chars().take(197).collect();
        s.push_str("...");
        Some(s)
    } else {
        Some(collapsed)
    }
}

/// Extract explicitly enabled `#[target_feature]` names for a concrete function/method.
/// Returns empty for trait method declarations or non-function items to avoid ICEs.
pub fn fn_enabled_target_features(tcx: TyCtxt<'_>, def_id: DefId) -> Vec<String> {
    if !matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
        return Vec::new();
    }
    if let Some(assoc) = tcx.opt_associated_item(def_id)
        && assoc.trait_container(tcx).is_some()
        && !tcx.is_mir_available(def_id)
    {
        return Vec::new();
    }
    tcx.codegen_fn_attrs(def_id)
        .target_features
        .iter()
        .filter(|tf| tf.kind == TargetFeatureKind::Enabled)
        .map(|tf| tf.name.as_str().to_string())
        .collect()
}

/// All target features active inside `def_id` (both `Enabled` and `Implied`).
pub fn fn_all_target_features(tcx: TyCtxt<'_>, def_id: DefId) -> HashSet<String> {
    if !matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
        return HashSet::new();
    }
    if let Some(assoc) = tcx.opt_associated_item(def_id)
        && assoc.trait_container(tcx).is_some()
        && !tcx.is_mir_available(def_id)
    {
        return HashSet::new();
    }
    tcx.codegen_fn_attrs(def_id)
        .target_features
        .iter()
        .map(|tf| tf.name.as_str().to_string())
        .collect()
}

/// Whether a MIR terminator `UnwindAction` allows unwinding.
pub fn unwind_action_can_unwind(unwind: &UnwindAction) -> bool {
    matches!(unwind, UnwindAction::Continue | UnwindAction::Cleanup(_))
}

/// Helper to construct a native `AtomicPredicate`.
pub fn atomic_pred(id: &str, desc: &str, slot_id: Option<&str>) -> AtomicPredicate {
    AtomicPredicate {
        id: id.to_string(),
        desc: desc.to_string(),
        slot_id: slot_id.map(str::to_string),
    }
}

/// Filter out initialization and bit-validity predicates from a rule when
/// the accessed pointee is `MaybeUninit`-wrapped (`validity_sensitivity == "uninit_allowed"`)
/// or accessed via a bytewise copy (`copy` / `copy_nonoverlapping`).
pub fn filter_out_init_predicates(rule: &UbOperationRuleSpec) -> Vec<AtomicPredicate> {
    rule.atomic_predicates
        .iter()
        .filter(|p| p.id != "mem_initialized" && p.id != "val_bit_valid")
        .cloned()
        .collect()
}

/// Return `(predicate_override, slot_override)` omitting initialization/bit-validity
/// requirements for `C1.1_RawLoad`, `C1.4_PtrToSharedRef`, or `C1.6_PtrToMutRef`.
pub fn c1_uninit_exempt_overrides(
    spec: &AgentSafetySpec,
    rule_id: &str,
) -> (Option<Vec<AtomicPredicate>>, Option<Vec<String>>) {
    let pred_override = spec.ub_rule(rule_id).map(filter_out_init_predicates);
    let slot_override = match rule_id {
        "C1.1_RawLoad" | "C1.4_PtrToSharedRef" => Some(vec![
            "ptr.non_null".to_string(),
            "ptr.valid_for_reads".to_string(),
            "ptr.aligned".to_string(),
            "ptr.aliasing_and_lifetime".to_string(),
            "ptr.zst_or_zero_len_exemption".to_string(),
        ]),
        "C1.6_PtrToMutRef" => Some(vec![
            "ptr.non_null".to_string(),
            "ptr.valid_for_writes".to_string(),
            "ptr.aligned".to_string(),
            "ptr.aliasing_and_lifetime".to_string(),
            "ptr.zst_or_zero_len_exemption".to_string(),
        ]),
        _ => None,
    };
    (pred_override, slot_override)
}

/// Structured result of matching a known std/core/intrinsic unsafe callee
/// to a fine-grained Miri-detectable Stage I UB operation rule.
#[derive(Debug, Clone)]
pub struct CalleeRuleMatch {
    pub rule_id: &'static str,
    pub predicate_override: Option<Vec<AtomicPredicate>>,
    pub slot_override: Option<Vec<String>>,
}

/// Build a `GuardedObligation` instantiated from a declarative `UbOperationRuleSpec`
/// with optional per-site atomic predicate, extra requires, exemption, slot, and unwind overrides.
#[allow(clippy::too_many_arguments)]
pub fn instantiate_obligation(
    obligation_id: String,
    rule: &UbOperationRuleSpec,
    site: MirSiteInfo,
    guard: GuardConditionInfo,
    operands: Vec<BoundOperand>,
    validity_sensitivity: &str,
    predicate_override: Option<Vec<AtomicPredicate>>,
    extra_requires: Vec<String>,
    extra_exemptions: Vec<String>,
    slot_override: Option<Vec<String>>,
    can_unwind_override: Option<bool>,
) -> GuardedObligation {
    let mut requires_predicates = rule.requires.clone();
    for r in extra_requires {
        if !requires_predicates.contains(&r) {
            requires_predicates.push(r);
        }
    }
    let mut exemptions = rule.exemptions.clone();
    for e in extra_exemptions {
        if !exemptions.contains(&e) {
            exemptions.push(e);
        }
    }
    let has_pred_override = predicate_override.is_some();
    let atomic_predicates =
        predicate_override.unwrap_or_else(|| rule.atomic_predicates.clone());
    let canonical_slot_ids = if let Some(slots) = slot_override {
        slots
    } else if has_pred_override {
        let mut derived = Vec::new();
        for pred in &atomic_predicates {
            if let Some(sid) = &pred.slot_id
                && !derived.contains(sid)
            {
                derived.push(sid.clone());
            }
        }
        if rule
            .default_slots
            .iter()
            .any(|s| s == "ptr.zst_or_zero_len_exemption")
            && derived.iter().any(|s| s.starts_with("ptr."))
            && !derived.iter().any(|s| s == "ptr.zst_or_zero_len_exemption")
        {
            derived.push("ptr.zst_or_zero_len_exemption".to_string());
        }
        derived
    } else {
        rule.default_slots.clone()
    };
    let can_unwind = can_unwind_override.unwrap_or(rule.exits.can_unwind_by_default);

    GuardedObligation {
        obligation_id,
        rule_id: rule.rule_id.clone(),
        family: rule.family.clone(),
        reference_clauses: rule.reference_clauses.clone(),
        atomic_predicates,
        site,
        guard,
        operands,
        validity_sensitivity: validity_sensitivity.to_string(),
        requires_predicates,
        exemptions,
        transitions: rule.transition.clone(),
        modifies: rule.modifies.clone(),
        exits: SiteExitsInfo {
            normal: rule.exits.normal.clone(),
            can_unwind,
            unwind_note: rule.exits.unwind.clone(),
        },
        canonical_slot_ids,
        required_target_features: Vec::new(),
    }
}

/// Normalize generic path segments such as `ManuallyDrop::<String>::new` -> `ManuallyDrop::new`
/// so path-based rule and non-UB exclusion matchers work uniformly on generic inherent methods.
fn strip_generic_args(path: &str) -> String {
    let mut out = String::with_capacity(path.len());
    let mut depth = 0usize;
    let bytes = path.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if depth == 0
            && i + 2 < bytes.len()
            && bytes[i] == b':'
            && bytes[i + 1] == b':'
            && bytes[i + 2] == b'<'
        {
            depth = 1;
            i += 3;
            continue;
        }
        if depth > 0 {
            if bytes[i] == b'<' {
                depth += 1;
            } else if bytes[i] == b'>' {
                depth -= 1;
            }
            i += 1;
            continue;
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}

/// Classify a known std/core/intrinsic/third-party unsafe callee into fine-grained
/// Stage I UB rule ID(s) plus optional per-rule slot overrides.
///
/// Returns `Vec<(&'static str, Option<Vec<String>>)>`.
/// Classify a known std/core/intrinsic/third-party pure-Rust unsafe callee
/// into fine-grained Miri-detectable Stage I UB rule(s) with native atomic
/// predicate specialization (no Safety Tag or `std-api-requires.json` dependency).
pub fn classify_callee_ub_rules(
    public_path: &str,
    def_path: &str,
    intrinsic_name: Option<&str>,
) -> Vec<CalleeRuleMatch> {
    let mut out: Vec<CalleeRuleMatch> = Vec::new();
    let pub_lower = strip_generic_args(public_path).to_ascii_lowercase();
    let def_lower = strip_generic_args(def_path).to_ascii_lowercase();
    let has = |pat: &str| pub_lower.contains(pat) || def_lower.contains(pat);
    let ends = |suf: &str| pub_lower.ends_with(suf) || def_lower.ends_with(suf);

    // Never classify runtime UB precondition helpers as UB operations themselves.
    if has("precondition_check") || has("ub_checks::") {
        return out;
    }

    // `intrinsics::arith_offset` is the sole `unsafe`-marked intrinsic whose Rust Reference
    // semantics explicitly guarantee wrapping pointer arithmetic with no UB precondition
    // (stabilized as safe `pointer::wrapping_offset`). Safe arithmetic methods are already
    // gated out at the call site via `is_unsafe`.
    if intrinsic_name == Some("arith_offset") {
        return out;
    }

    // 1. Unaligned load/store (C1.3) — MUST precede aligned load/store!
    if has("::read_unaligned")
        || has("::unaligned_volatile_load")
        || intrinsic_name == Some("unaligned_volatile_load")
    {
        out.push(CalleeRuleMatch {
            rule_id: "C1.3_UnalignedLoadStore",
            predicate_override: None,
            slot_override: Some(vec![
                "ptr.non_null".to_string(),
                "ptr.valid_for_reads".to_string(),
                "ptr.initialized_value".to_string(),
                "ptr.aliasing_and_lifetime".to_string(),
                "ptr.zst_or_zero_len_exemption".to_string(),
            ]),
        });
        return out;
    }
    if has("::write_unaligned")
        || has("::unaligned_volatile_store")
        || intrinsic_name == Some("unaligned_volatile_store")
    {
        out.push(CalleeRuleMatch {
            rule_id: "C1.3_UnalignedLoadStore",
            predicate_override: Some(vec![
                atomic_pred(
                    "ptr_non_null",
                    "Destination pointer must be non-null (unless zero-byte write).",
                    Some("ptr.non_null"),
                ),
                atomic_pred(
                    "ptr_allocated_in_bounds",
                    "Destination pointer must be valid for writes of `size_of::<T>()` bytes within one live allocated object (alignment and prior init NOT required).",
                    Some("ptr.valid_for_writes"),
                ),
                atomic_pred(
                    "ptr_writable_provenance",
                    "Target memory must have writable provenance.",
                    Some("ptr.valid_for_writes"),
                ),
                atomic_pred(
                    "alias_no_conflict",
                    "No conflicting active references or concurrent data races during write.",
                    Some("ptr.aliasing_and_lifetime"),
                ),
            ]),
            slot_override: Some(vec![
                "ptr.non_null".to_string(),
                "ptr.valid_for_writes".to_string(),
                "ptr.aliasing_and_lifetime".to_string(),
                "ptr.zst_or_zero_len_exemption".to_string(),
            ]),
        });
        return out;
    }

    // 2. Atomic / UnsafeCell reference creation (C1.5)
    if (has("::atomic::") && ends("::from_ptr")) || has("unsafecell::raw_get") {
        out.push(CalleeRuleMatch {
            rule_id: "C1.5_PtrToCellRef",
            predicate_override: None,
            slot_override: None,
        });
        return out;
    }

    // 3. Pointer-to-ref (C1.4 / C1.6)
    if ends("::as_mut") || ends("::as_mut_unchecked") {
        if has("ptr::") || has("nonnull") {
            out.push(CalleeRuleMatch {
                rule_id: "C1.6_PtrToMutRef",
                predicate_override: None,
                slot_override: None,
            });
            return out;
        }
    }
    if ends("::as_ref") || ends("::as_ref_unchecked") {
        if has("ptr::") || has("nonnull") {
            out.push(CalleeRuleMatch {
                rule_id: "C1.4_PtrToSharedRef",
                predicate_override: None,
                slot_override: None,
            });
            return out;
        }
    }

    // 4. Bytewise copy (`copy*`) vs value-typed `swap` / `replace`
    //    - `copy` / `copy_nonoverlapping` copy untyped raw bytes and do NOT require `src`
    //      to be initialized or bit-valid for `T`.
    //    - `swap` / `replace` move typed `T` values and retain full `C1.1_RawLoad` checks.
    let is_nonoverlap = has("nonoverlapping") || intrinsic_name == Some("copy_nonoverlapping");
    let is_bytewise_copy = has("::copy_nonoverlapping")
        || ends("::copy")
        || ends("::copy_to")
        || ends("::copy_to_nonoverlapping")
        || ends("::copy_from")
        || ends("::copy_from_nonoverlapping")
        || matches!(intrinsic_name, Some("copy" | "copy_nonoverlapping"));
    let is_value_swap_or_replace =
        ends("::swap") || ends("::swap_nonoverlapping") || ends("::replace");
    if (is_bytewise_copy && (has("ptr::") || has("nonnull") || intrinsic_name.is_some()))
        || (is_value_swap_or_replace && (has("ptr::") || has("nonnull")))
    {
        if is_bytewise_copy {
            out.push(CalleeRuleMatch {
                rule_id: "C1.1_RawLoad",
                predicate_override: Some(vec![
                    atomic_pred(
                        "ptr_non_null",
                        "Source pointer must be non-null (unless zero-byte copy).",
                        Some("ptr.non_null"),
                    ),
                    atomic_pred(
                        "ptr_allocated_in_bounds",
                        "Source pointer must be valid for reads of `count * size_of::<T>()` bytes within one live allocated object (unless zero-byte copy).",
                        Some("ptr.valid_for_reads"),
                    ),
                    atomic_pred(
                        "ptr_aligned",
                        "Source pointer must be properly aligned for `T`.",
                        Some("ptr.aligned"),
                    ),
                    atomic_pred(
                        "alias_no_racing_write",
                        "No conflicting mutable reference or concurrent unsynchronized write during copy.",
                        Some("ptr.aliasing_and_lifetime"),
                    ),
                ]),
                slot_override: Some(vec![
                    "ptr.non_null".to_string(),
                    "ptr.valid_for_reads".to_string(),
                    "ptr.aligned".to_string(),
                    "ptr.aliasing_and_lifetime".to_string(),
                    "ptr.zst_or_zero_len_exemption".to_string(),
                ]),
            });
        } else {
            out.push(CalleeRuleMatch {
                rule_id: "C1.1_RawLoad",
                predicate_override: None,
                slot_override: None,
            });
        }
        let pred_override = if is_nonoverlap {
            Some(vec![
                atomic_pred(
                    "ptr_non_null",
                    "Destination pointer must be non-null (unless zero-byte write).",
                    Some("ptr.non_null"),
                ),
                atomic_pred(
                    "ptr_allocated_in_bounds",
                    "Destination pointer must be valid for writes of `count * size_of::<T>()` bytes within one live allocated object.",
                    Some("ptr.valid_for_writes"),
                ),
                atomic_pred(
                    "ptr_aligned",
                    "Destination pointer must be properly aligned for `T`.",
                    Some("ptr.aligned"),
                ),
                atomic_pred(
                    "regions_non_overlapping",
                    "Source and destination memory ranges `[src, src + count)` and `[dst, dst + count)` must not overlap.",
                    Some("ptr.non_overlap"),
                ),
                atomic_pred(
                    "alias_no_conflict",
                    "No conflicting active references or concurrent data races during copy.",
                    Some("ptr.aliasing_and_lifetime"),
                ),
            ])
        } else {
            None
        };
        let mut store_slots = vec![
            "ptr.non_null".to_string(),
            "ptr.valid_for_writes".to_string(),
            "ptr.aligned".to_string(),
            "ptr.aliasing_and_lifetime".to_string(),
            "ptr.zst_or_zero_len_exemption".to_string(),
        ];
        if is_nonoverlap {
            store_slots.push("ptr.non_overlap".to_string());
        }
        out.push(CalleeRuleMatch {
            rule_id: "C1.2_RawStore",
            predicate_override: pred_override,
            slot_override: Some(store_slots),
        });
        return out;
    }

    // 5. Aligned load/store (C1.1 / C1.2)
    if has("::read_volatile")
        || intrinsic_name == Some("volatile_load")
        || (ends("::read") && (has("ptr::") || has("nonnull")))
    {
        out.push(CalleeRuleMatch {
            rule_id: "C1.1_RawLoad",
            predicate_override: None,
            slot_override: None,
        });
        return out;
    }
    if has("::write_volatile")
        || has("::write_bytes")
        || matches!(
            intrinsic_name,
            Some("write_bytes" | "volatile_store" | "volatile_set_memory")
        )
        || (ends("::write") && (has("ptr::") || has("nonnull")))
    {
        out.push(CalleeRuleMatch {
            rule_id: "C1.2_RawStore",
            predicate_override: None,
            slot_override: None,
        });
        return out;
    }

    // 6. Pointer diff vs in-bounds offset (C2.2 vs C2.1)
    if has("offset_from")
        || ends("::sub_ptr")
        || intrinsic_name.is_some_and(|i| i.starts_with("ptr_offset_from"))
    {
        out.push(CalleeRuleMatch {
            rule_id: "C2.2_PtrDiff",
            predicate_override: None,
            slot_override: None,
        });
        return out;
    }
    if has("::offset")
        || has("::byte_offset")
        || has("::byte_add")
        || has("::byte_sub")
        || intrinsic_name == Some("offset")
        || ((ends("::add") || ends("::sub")) && (has("ptr::") || has("nonnull")))
    {
        out.push(CalleeRuleMatch {
            rule_id: "C2.1_InBoundsOffset",
            predicate_override: None,
            slot_override: None,
        });
        return out;
    }

    // 7. Wide-pointer / slice / str / CStr construction (C2.3)
    if has("from_raw_parts") && !has("vec::from_raw_parts") && !has("string::from_raw_parts") {
        out.push(CalleeRuleMatch {
            rule_id: "C2.3_WidePtrMeta",
            predicate_override: None,
            slot_override: None,
        });
        return out;
    }
    if has("from_utf8_unchecked") {
        out.push(CalleeRuleMatch {
            rule_id: "C2.3_WidePtrMeta",
            predicate_override: Some(vec![atomic_pred(
                "str_valid_utf8",
                "Byte slice must contain valid UTF-8.",
                Some("slice.utf8_invariant"),
            )]),
            slot_override: Some(vec!["slice.utf8_invariant".to_string()]),
        });
        return out;
    }
    if has("cstr::from_ptr")
        || has("c_str::from_ptr")
        || has("from_bytes_with_nul_unchecked")
        || has("from_bytes_until_nul")
    {
        out.push(CalleeRuleMatch {
            rule_id: "C2.3_WidePtrMeta",
            predicate_override: Some(vec![atomic_pred(
                "cstr_nul_terminated",
                "Memory must contain a valid NUL terminator with no interior NUL bytes within one allocated object.",
                Some("slice.cstr_nul_invariant"),
            )]),
            slot_override: Some(vec!["slice.cstr_nul_invariant".to_string()]),
        });
        return out;
    }

    // 8. Transmute & value validity (C3.1)
    if has("::transmute")
        || has("assume_init")
        || has("mem::zeroed")
        || has("mem::uninitialized")
        || has("from_u32_unchecked")
        || has("new_unchecked")
        || matches!(
            intrinsic_name,
            Some("transmute" | "transmute_unchecked" | "raw_eq")
        )
    {
        if has("pin::new_unchecked") {
            out.push(CalleeRuleMatch {
                rule_id: "C7.1_TypeSafetyInvariant",
                predicate_override: Some(vec![atomic_pred(
                    "pin_structural_guarantee",
                    "Pointee must not be moved or invalidated before its `Drop` runs.",
                    Some("pin.structural_pinning_invariant"),
                )]),
                slot_override: Some(vec!["pin.structural_pinning_invariant".to_string()]),
            });
        } else if has("assume_init")
            || has("mem::zeroed")
            || has("mem::uninitialized")
        {
            out.push(CalleeRuleMatch {
                rule_id: "C3.1_TransmuteAndValidity",
                predicate_override: Some(vec![atomic_pred(
                    "mem_initialized_and_valid",
                    "Value/memory must be fully initialized and bit-valid for `T`.",
                    Some("mem.initialized_and_valid"),
                )]),
                slot_override: Some(vec!["mem.initialized_and_valid".to_string()]),
            });
        } else {
            out.push(CalleeRuleMatch {
                rule_id: "C3.1_TransmuteAndValidity",
                predicate_override: None,
                slot_override: None,
            });
        }
        return out;
    }

    // 9. Drop & Alloc lifecycle (C4.1 / C4.2)
    if has("drop_in_place")
        || has("manuallydrop::drop")
        || has("manually_drop::drop")
        || has("manuallydrop::take")
        || has("manually_drop::take")
    {
        out.push(CalleeRuleMatch {
            rule_id: "C4.1_DropInPlace",
            predicate_override: None,
            slot_override: None,
        });
        return out;
    }
    if has("string::from_raw_parts") {
        out.push(CalleeRuleMatch {
            rule_id: "C4.2_AllocLifecycle",
            predicate_override: Some(vec![
                atomic_pred(
                    "alloc_same_allocator_and_valid_layout",
                    "Buffer must come from the global allocator with matching capacity/alignment and `length <= capacity`.",
                    Some("alloc.same_allocator_and_layout"),
                ),
                atomic_pred(
                    "alloc_exclusive_live_ownership",
                    "Caller transfers exclusive ownership without double-free.",
                    Some("mem.ownership_and_liveness"),
                ),
                atomic_pred(
                    "str_valid_utf8",
                    "Initialized prefix `0..length` must contain valid UTF-8.",
                    Some("slice.utf8_invariant"),
                ),
            ]),
            slot_override: Some(vec![
                "alloc.same_allocator_and_layout".to_string(),
                "mem.ownership_and_liveness".to_string(),
                "slice.utf8_invariant".to_string(),
            ]),
        });
        return out;
    }
    if has("from_size_align_unchecked")
        || has("globalalloc::")
        || has("allocator::")
        || has("box::from_raw")
        || has("boxed::from_raw")
        || has("vec::from_raw_parts")
        || has("rc::from_raw")
        || has("arc::from_raw")
        || ((ends("::alloc")
            || ends("::alloc_zeroed")
            || ends("::dealloc")
            || ends("::realloc")
            || ends("::grow")
            || ends("::shrink"))
            && (has("alloc::") || has("allocator") || has("alloc")))
    {
        out.push(CalleeRuleMatch {
            rule_id: "C4.2_AllocLifecycle",
            predicate_override: None,
            slot_override: None,
        });
        return out;
    }

    // 10. Struct / Pin / str invariant mutators (C7.1)
    if ends("::as_bytes_mut") {
        out.push(CalleeRuleMatch {
            rule_id: "C7.1_TypeSafetyInvariant",
            predicate_override: Some(vec![atomic_pred(
                "str_valid_utf8_preserved",
                "Bytes written through `&mut [u8]` must leave the string containing valid UTF-8 when the borrow ends.",
                Some("slice.utf8_invariant"),
            )]),
            slot_override: Some(vec!["slice.utf8_invariant".to_string()]),
        });
        return out;
    }
    if ends("::set_len")
        || has("pin::get_unchecked_mut")
        || has("pin::map_unchecked")
        || ends("::as_mut_vec")
    {
        let (pred_override, slot_override) = if has("pin::") {
            (
                Some(vec![atomic_pred(
                    "pin_structural_guarantee",
                    "Pointee must not be moved or invalidated before its `Drop` runs.",
                    Some("pin.structural_pinning_invariant"),
                )]),
                Some(vec!["pin.structural_pinning_invariant".to_string()]),
            )
        } else {
            (None, None)
        };
        out.push(CalleeRuleMatch {
            rule_id: "C7.1_TypeSafetyInvariant",
            predicate_override: pred_override,
            slot_override,
        });
        return out;
    }

    // 11. Unchecked arithmetic / bounds / assume / unreachable (C6.1)
    if has("unreachable_unchecked")
        || has("assert_unchecked")
        || has("unchecked_")
        || has("get_unchecked")
        || has("disjoint_bitor")
        || has("exact_div")
        || matches!(
            intrinsic_name,
            Some("unreachable" | "assume" | "exact_div" | "disjoint_bitor")
        )
        || intrinsic_name.is_some_and(|i| i.starts_with("unchecked_"))
    {
        out.push(CalleeRuleMatch {
            rule_id: "C6.1_UncheckedIntrinsic",
            predicate_override: None,
            slot_override: None,
        });
        return out;
    }

    // 12. Pure Rust SIMD / arch memory load/store and target-feature intrinsics
    if has("core::arch::")
        || has("std::arch::")
        || has("core_arch::")
        || intrinsic_name.is_some_and(|i| i.starts_with("simd_"))
    {
        let short = pub_lower.rsplit("::").next().unwrap_or("");
        if has("core::arch::") || has("std::arch::") || has("core_arch::") {
            if short.contains("_loadu_")
                || short.starts_with("v128_load")
                || short.starts_with("vld1")
            {
                out.push(CalleeRuleMatch {
                    rule_id: "C1.3_UnalignedLoadStore",
                    predicate_override: None,
                    slot_override: Some(vec![
                        "ptr.non_null".to_string(),
                        "ptr.valid_for_reads".to_string(),
                        "ptr.initialized_value".to_string(),
                        "ptr.aliasing_and_lifetime".to_string(),
                        "ptr.zst_or_zero_len_exemption".to_string(),
                    ]),
                });
            } else if short.contains("_load_si")
                || short.ends_with("_load_ps")
                || short.ends_with("_load_pd")
                || short.ends_with("_load_ss")
                || short.ends_with("_load_sd")
            {
                out.push(CalleeRuleMatch {
                    rule_id: "C1.1_RawLoad",
                    predicate_override: None,
                    slot_override: None,
                });
            } else if short.contains("_storeu_")
                || short.starts_with("v128_store")
                || short.starts_with("vst1")
            {
                out.push(CalleeRuleMatch {
                    rule_id: "C1.3_UnalignedLoadStore",
                    predicate_override: Some(vec![
                        atomic_pred(
                            "ptr_non_null",
                            "Destination pointer must be non-null (unless zero-byte write).",
                            Some("ptr.non_null"),
                        ),
                        atomic_pred(
                            "ptr_allocated_in_bounds",
                            "Destination pointer must be valid for writes within one live allocated object (alignment and prior init NOT required).",
                            Some("ptr.valid_for_writes"),
                        ),
                        atomic_pred(
                            "ptr_writable_provenance",
                            "Target memory must have writable provenance.",
                            Some("ptr.valid_for_writes"),
                        ),
                        atomic_pred(
                            "alias_no_conflict",
                            "No conflicting active references or concurrent data races during write.",
                            Some("ptr.aliasing_and_lifetime"),
                        ),
                    ]),
                    slot_override: Some(vec![
                        "ptr.non_null".to_string(),
                        "ptr.valid_for_writes".to_string(),
                        "ptr.aliasing_and_lifetime".to_string(),
                        "ptr.zst_or_zero_len_exemption".to_string(),
                    ]),
                });
            } else if short.contains("_store_si")
                || short.ends_with("_store_ps")
                || short.ends_with("_store_pd")
                || short.ends_with("_store_ss")
                || short.ends_with("_store_sd")
            {
                out.push(CalleeRuleMatch {
                    rule_id: "C1.2_RawStore",
                    predicate_override: None,
                    slot_override: None,
                });
            }
        }
        out.push(CalleeRuleMatch {
            rule_id: "C6.2_TargetFeatureAndFnPtrAbi",
            predicate_override: Some(vec![atomic_pred(
                "target_feature_enabled",
                "Executing target/CPU must support the required SIMD/architecture feature.",
                Some("target_feature.cpu_support"),
            )]),
            slot_override: Some(vec!["target_feature.cpu_support".to_string()]),
        });
        return out;
    }

    out
}

/// Detect whether a callee corresponds to a known Rust Reference Non-UB Exclusion
/// (`behavior-not-considered-unsafe.html`), returning the `exclusion_id` if so.
///
/// To avoid matching arbitrary user-defined method names (e.g. `MyParser::checked_header`),
/// standard-library primitive exclusions (`E1`, `E3`, `E6`) are restricted strictly to
/// `core`/`alloc`/`std` crate primitives; user helpers are instead expanded via MIR BFS.
pub fn detect_non_ub_exclusion_for_callee(
    public_path: &str,
    def_path: &str,
    intrinsic_name: Option<&str>,
    is_panic_family: bool,
    is_std_core_crate: bool,
    is_unsafe: bool,
) -> Option<&'static str> {
    let pub_lower = strip_generic_args(public_path).to_ascii_lowercase();
    let def_lower = strip_generic_args(def_path).to_ascii_lowercase();
    let has = |pat: &str| pub_lower.contains(pat) || def_lower.contains(pat);
    let fn_name_pub = pub_lower.rsplit("::").next().unwrap_or("");
    let fn_name_def = def_lower.rsplit("::").next().unwrap_or("");
    let fn_starts = |pre: &str| fn_name_pub.starts_with(pre) || fn_name_def.starts_with(pre);

    if is_std_core_crate
        && (has("mem::forget") || has("manuallydrop::new") || has("manually_drop::new"))
    {
        return Some("E1_MemoryLeakOrSkipDrop");
    }
    if is_std_core_crate && (!is_unsafe || intrinsic_name == Some("arith_offset")) {
        if intrinsic_name == Some("arith_offset") {
            return Some("E3_CheckedOrWrappingOverflow");
        }
        let is_ptr_or_num = has("ptr::") || has("nonnull") || has("num::");
        if is_ptr_or_num
            && (fn_starts("wrapping_")
                || fn_starts("saturating_")
                || fn_starts("checked_")
                || fn_starts("overflowing_"))
        {
            return Some("E3_CheckedOrWrappingOverflow");
        }
    }
    if is_panic_family
        || has("assert_failed")
        || (is_std_core_crate && has("process::abort"))
    {
        return Some("E4_ExplicitPanicOrAbort");
    }
    if is_std_core_crate
        && !is_unsafe
        && (fn_name_pub == "addr" || fn_name_def == "addr")
        && (has("ptr::") || has("nonnull"))
    {
        return Some("E6_PointerAddrInteger");
    }
    None
}

/// Format a Non-UB exclusion note from the spec.
pub fn format_non_ub_note(spec: &AgentSafetySpec, exclusion_id: &str, trigger: &str) -> String {
    if let Some(ex) = spec.non_ub_exclusion(exclusion_id) {
        format!(
            "[{}] {} (observed `{}`): {}",
            ex.exclusion_id, ex.title, trigger, ex.rationale
        )
    } else {
        format!("[{exclusion_id}] Observed non-UB operation `{trigger}`.")
    }
}

/// Build an `ObligationSummary` from a list of `GuardedObligation` records.
pub fn summarize_obligations(obligations: &[GuardedObligation]) -> ObligationSummary {
    let mut summary = ObligationSummary {
        total_obligations: obligations.len(),
        ..Default::default()
    };
    for obl in obligations {
        *summary.rule_counts.entry(obl.rule_id.clone()).or_insert(0) += 1;
        *summary.family_counts.entry(obl.family.clone()).or_insert(0) += 1;
        if obl.guard.is_conditional {
            summary.conditional_obligations += 1;
        }
        if obl.exits.can_unwind {
            summary.unwinding_obligations += 1;
        }
    }
    summary
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generic_turbofish_paths_match_rules_and_non_ub_exclusions() {
        assert_eq!(
            strip_generic_args("core::mem::ManuallyDrop::<alloc::string::String>::new"),
            "core::mem::ManuallyDrop::new"
        );
        assert_eq!(
            detect_non_ub_exclusion_for_callee(
                "core::mem::manually_drop::new",
                "core::mem::ManuallyDrop::<String>::new",
                None,
                false,
                true,
                false
            ),
            Some("E1_MemoryLeakOrSkipDrop")
        );
        // `unsafe fn CheckedCastFromInt::unchecked_cast_from` must NOT be suppressed as safe `checked_*`
        // nor tagged as E3!
        let cast_rules = classify_callee_ub_rules(
            "core::convert::num::CheckedCastFromInt::unchecked_cast_from",
            "convert::num::CheckedCastFromInt::unchecked_cast_from",
            None,
        );
        assert_eq!(cast_rules.len(), 1);
        assert_eq!(cast_rules[0].rule_id, "C6.1_UncheckedIntrinsic");
        assert_eq!(
            detect_non_ub_exclusion_for_callee(
                "core::convert::num::CheckedCastFromInt::unchecked_cast_from",
                "convert::num::CheckedCastFromInt::unchecked_cast_from",
                None,
                false,
                true,
                true
            ),
            None
        );
        // User crate methods named `checked_*` or `wrapping_*` must NOT falsely trigger E3.
        assert_eq!(
            detect_non_ub_exclusion_for_callee(
                "my_crate::ptr::MyParser::checked_header",
                "my_crate::ptr::MyParser::checked_header",
                None,
                false,
                false,
                false
            ),
            None
        );
        // Std `core::ptr::const_ptr::wrapping_add` (safe) DOES trigger E3.
        assert_eq!(
            detect_non_ub_exclusion_for_callee(
                "core::ptr::const_ptr::wrapping_add",
                "core::ptr::const_ptr::<impl *const u8>::wrapping_add",
                None,
                false,
                true,
                false
            ),
            Some("E3_CheckedOrWrappingOverflow")
        );
        let rules = classify_callee_ub_rules(
            "alloc::boxed::from_raw",
            "alloc::boxed::Box::<u32>::from_raw",
            None,
        );
        assert_eq!(rules.len(), 1);
        assert_eq!(rules[0].rule_id, "C4.2_AllocLifecycle");
    }

    #[test]
    fn bytewise_copy_omits_init_while_swap_keeps_full_raw_load() {
        let copy_rules = classify_callee_ub_rules(
            "core::ptr::copy_nonoverlapping",
            "core::ptr::copy_nonoverlapping",
            Some("copy_nonoverlapping"),
        );
        assert_eq!(copy_rules.len(), 2);
        let load = &copy_rules[0];
        let store = &copy_rules[1];
        assert_eq!(load.rule_id, "C1.1_RawLoad");
        let load_preds = load
            .predicate_override
            .as_ref()
            .expect("bytewise copy must override C1.1 predicates");
        assert!(!load_preds.iter().any(|p| p.id == "mem_initialized"));
        assert!(!load_preds.iter().any(|p| p.id == "val_bit_valid"));
        let load_slots = load
            .slot_override
            .as_ref()
            .expect("bytewise copy must override C1.1 slots");
        assert!(!load_slots.iter().any(|s| s == "ptr.initialized_value"));
        assert_eq!(store.rule_id, "C1.2_RawStore");
        assert!(
            store
                .predicate_override
                .as_ref()
                .unwrap()
                .iter()
                .any(|p| p.id == "regions_non_overlapping")
        );

        let swap_rules = classify_callee_ub_rules("core::ptr::swap", "core::ptr::swap", None);
        assert_eq!(swap_rules.len(), 2);
        assert_eq!(swap_rules[0].rule_id, "C1.1_RawLoad");
        assert!(swap_rules[0].predicate_override.is_none());
        assert!(swap_rules[0].slot_override.is_none());
    }
}
