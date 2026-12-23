use crate::compat;
use crate::audit::safety_doc::model::{DocStatus, UnsafeApiEntry, UnsafeApiKind, VisibilityKind};
use rustc_hir::{
    ImplItem, ImplItemKind, Item, ItemKind, Safety, TraitItem, TraitItemKind,
    def_id::{LOCAL_CRATE, LocalDefId},
    intravisit::{Visitor, walk_impl_item, walk_item, walk_trait_item},
};
use rustc_middle::{hir::nested_filter, ty::TyCtxt};
use rustc_span::Span;

pub struct DocAuditVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    crate_name: String,
    entries: Vec<UnsafeApiEntry>,
}

impl<'tcx> DocAuditVisitor<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        let crate_name = tcx.crate_name(LOCAL_CRATE).as_str().to_string();
        Self {
            tcx,
            crate_name,
            entries: Vec::new(),
        }
    }

    pub fn into_entries(self) -> Vec<UnsafeApiEntry> {
        self.entries
    }

    fn is_external_macro(&self, span: Span) -> bool {
        span.in_external_macro(self.tcx.sess.source_map())
    }

    fn item_visibility(&self, local_id: LocalDefId) -> VisibilityKind {
        let vis = self.tcx.effective_visibilities(());
        if vis.is_directly_public(local_id) || vis.is_exported(local_id) {
            VisibilityKind::Public
        } else {
            VisibilityKind::Private
        }
    }

    fn module_path(&self, local_id: LocalDefId) -> String {
        let mod_id = self.tcx.parent_module_from_def_id(local_id);
        let mod_def_id = mod_id.to_def_id();
        if mod_def_id.is_crate_root() {
            self.crate_name.clone()
        } else {
            let path = self.tcx.def_path_str(mod_def_id);
            if path.is_empty() {
                self.crate_name.clone()
            } else {
                format!("{}::{}", self.crate_name, path)
            }
        }
    }

    fn format_location(&self, span: Span) -> String {
        let sm = self.tcx.sess.source_map();
        let loc = sm.lookup_char_pos(span.source_callsite().lo());
        let file = loc.file.name.prefer_remapped_unconditionally().to_string();
        format!("{}:{}", file, loc.line)
    }

    fn record_doc_item(
        &mut self,
        local_id: LocalDefId,
        span: Span,
        kind: UnsafeApiKind,
        visibility: VisibilityKind,
    ) {
        if self.is_external_macro(span) {
            return;
        }
        let def_id = local_id.to_def_id();
        let docs = compat::doc_strings(self.tcx, def_id);
        let status = analyze_safety_doc(&docs);
        let def_path = self.tcx.def_path_str(def_id);
        let module_path = self.module_path(local_id);
        let location = self.format_location(span);

        self.entries.push(UnsafeApiEntry {
            def_path,
            module_path,
            kind,
            visibility,
            status,
            location,
        });
    }
}

impl<'tcx> Visitor<'tcx> for DocAuditVisitor<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx Item<'tcx>) {
        let local_id = item.owner_id.def_id;
        match &item.kind {
            ItemKind::Fn { sig, .. } if sig.header.is_unsafe() => {
                let vis = self.item_visibility(local_id);
                self.record_doc_item(local_id, item.span, UnsafeApiKind::UnsafeFn, vis);
            }
            ItemKind::Trait { safety, .. } if matches!(safety, Safety::Unsafe) => {
                let vis = self.item_visibility(local_id);
                self.record_doc_item(local_id, item.span, UnsafeApiKind::UnsafeTrait, vis);
            }
            _ => {}
        }
        walk_item(self, item);
    }

    fn visit_trait_item(&mut self, trait_item: &'tcx TraitItem<'tcx>) {
        if let TraitItemKind::Fn(sig, _) = &trait_item.kind
            && sig.header.is_unsafe()
        {
            let local_id = trait_item.owner_id.def_id;
            let vis = self.item_visibility(local_id);
            self.record_doc_item(local_id, trait_item.span, UnsafeApiKind::UnsafeTraitFn, vis);
        }
        walk_trait_item(self, trait_item);
    }

    fn visit_impl_item(&mut self, impl_item: &'tcx ImplItem<'tcx>) {
        if let ImplItemKind::Fn(sig, _) = &impl_item.kind
            && sig.header.is_unsafe()
        {
            let local_id = impl_item.owner_id.def_id;
            let parent_impl_id = self.tcx.local_parent(local_id);
            let parent_item = self.tcx.hir_expect_item(parent_impl_id);
            let is_trait_impl = matches!(
                &parent_item.kind,
                ItemKind::Impl(impl_block) if impl_block.of_trait.is_some()
            );
            if !is_trait_impl {
                let vis = self.item_visibility(local_id);
                self.record_doc_item(local_id, impl_item.span, UnsafeApiKind::UnsafeMethod, vis);
            }
        }
        walk_impl_item(self, impl_item);
    }
}

/// Structured result of parsing a Rustdoc comment for Markdown safety headings (H1–H6).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedSafetyDoc {
    pub status: DocStatus,
    /// Extracted safety section text (if present).
    pub section: Option<String>,
    /// Raw matched Markdown ATX heading line (e.g. `"# Safety"`, `"## Safety"`).
    pub heading: Option<String>,
    /// `true` iff the section uses a standard Markdown level-1 heading (`# ...`).
    pub is_standard_h1: bool,
    /// Non-`None` when safety documentation uses a Markdown level-2..6 heading instead of level-1 `# Safety`.
    pub format_warning: Option<String>,
}

/// Parse ATX Markdown heading (`# ...` through `###### ...`), returning `(level, title)`.
fn parse_atx_heading(trimmed: &str) -> Option<(usize, &str)> {
    let hashes = trimmed.bytes().take_while(|&b| b == b'#').count();
    if hashes == 0 || hashes > 6 {
        return None;
    }
    let rest = &trimmed[hashes..];
    if !rest.is_empty() && !rest.starts_with(char::is_whitespace) {
        return None;
    }
    let title = rest.trim().trim_end_matches('#').trim();
    Some((hashes, title))
}

/// Case-insensitive ASCII word-boundary search (e.g., matches `"safety"` without matching `"unsafety"`).
fn contains_word_ci(haystack: &str, needle_lower: &str) -> bool {
    let h = haystack.to_ascii_lowercase();
    let bytes = h.as_bytes();
    let nlen = needle_lower.len();
    let mut start = 0;
    while let Some(rel) = h[start..].find(needle_lower) {
        let pos = start + rel;
        let end = pos + nlen;
        let left_ok = pos == 0 || (!bytes[pos - 1].is_ascii_alphanumeric() && bytes[pos - 1] != b'_');
        let right_ok =
            end == bytes.len() || (!bytes[end].is_ascii_alphanumeric() && bytes[end] != b'_');
        if left_ok && right_ok {
            return true;
        }
        start = pos + 1;
    }
    false
}

/// Parse doc comment lines for Markdown ATX safety headings (`#` through `######`).
///
/// Only Markdown ATX headings (levels 1–6) containing the word `safety` are recognized.
/// Level-1 headings are treated as standard; levels 2–6 are still classified as
/// `DocStatus::HasSafetyDoc` with a `format_warning` indicating the heading level mismatch.
/// Non-heading labels (`**Safety:**`, `Safety:`), Setext headings, and unheaded prose
/// are NOT treated as safety sections.
pub fn parse_safety_doc(docs: &[String]) -> ParsedSafetyDoc {
    let all_lines: Vec<&str> = docs.iter().flat_map(|s| s.lines()).collect();
    let has_any_doc = all_lines.iter().any(|l| !l.trim().is_empty());
    if !has_any_doc {
        return ParsedSafetyDoc {
            status: DocStatus::NoDoc,
            section: None,
            heading: None,
            is_standard_h1: false,
            format_warning: None,
        };
    }

    let mut in_code_block = false;
    let mut in_safety = false;
    let mut safety_heading_level: Option<usize> = None;
    let mut matched_heading: Option<String> = None;
    let mut is_standard_h1 = false;
    let mut section_lines: Vec<String> = Vec::new();

    for raw_line in all_lines {
        let trimmed = raw_line.trim();

        if trimmed.starts_with("```") || trimmed.starts_with("~~~") {
            in_code_block = !in_code_block;
            if in_safety {
                section_lines.push(raw_line.to_string());
            }
            continue;
        }

        if !in_code_block
            && let Some((level, title)) = parse_atx_heading(trimmed)
        {
            if !in_safety && contains_word_ci(title, "safety") {
                in_safety = true;
                safety_heading_level = Some(level);
                matched_heading = Some(trimmed.to_string());
                is_standard_h1 = level == 1;
                continue;
            } else if in_safety {
                // Stop at any sibling/higher-level heading (e.g. `## Panics` ends `## Safety`).
                let stop_level = safety_heading_level.unwrap_or(1);
                if level <= stop_level {
                    break;
                }
            }
        }

        if in_safety {
            section_lines.push(raw_line.to_string());
        }
    }

    let extracted = section_lines.join("\n").trim().to_string();
    if matched_heading.is_some() && !extracted.is_empty() {
        let format_warning = if is_standard_h1 {
            None
        } else {
            Some(format!(
                "Safety section uses Markdown level-{} heading `{}` instead of level-1 `# Safety`.",
                safety_heading_level.unwrap_or(2),
                matched_heading.as_deref().unwrap_or("")
            ))
        };
        return ParsedSafetyDoc {
            status: DocStatus::HasSafetyDoc,
            section: Some(extracted),
            heading: matched_heading,
            is_standard_h1,
            format_warning,
        };
    }

    ParsedSafetyDoc {
        status: DocStatus::DocWithoutSafety,
        section: None,
        heading: None,
        is_standard_h1: false,
        format_warning: None,
    }
}

/// Analyze doc comment lines for safety documentation.
pub fn analyze_safety_doc(docs: &[String]) -> DocStatus {
    parse_safety_doc(docs).status
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_standard_h1_safety_heading() {
        let docs =
            vec!["Summary.\n\n# Safety\n\n`ptr` must be valid.\n\n# Panics\n\nNever.".to_string()];
        let parsed = parse_safety_doc(&docs);
        assert_eq!(parsed.status, DocStatus::HasSafetyDoc);
        assert_eq!(parsed.heading.as_deref(), Some("# Safety"));
        assert!(parsed.is_standard_h1);
        assert!(parsed.format_warning.is_none());
        assert_eq!(parsed.section.as_deref(), Some("`ptr` must be valid."));
    }

    #[test]
    fn parses_h2_safety_heading_with_format_warning_and_stops_at_h2_sibling() {
        let docs = vec![
            "Summary.\n\n## Safety\n\n`ptr` must be aligned.\n\n## Panics\n\nPanics on OOB."
                .to_string(),
        ];
        let parsed = parse_safety_doc(&docs);
        assert_eq!(parsed.status, DocStatus::HasSafetyDoc);
        assert_eq!(parsed.heading.as_deref(), Some("## Safety"));
        assert!(!parsed.is_standard_h1);
        assert!(parsed.format_warning.is_some());
        assert_eq!(parsed.section.as_deref(), Some("`ptr` must be aligned."));
    }

    #[test]
    fn parses_h3_through_h6_safety_headings_with_format_warning() {
        for (heading, body) in [
            ("### Safety", "Caller must uphold invariant."),
            ("###### Safety", "Pointer must remain live."),
        ] {
            let docs = vec![format!("{heading}\n\n{body}\n\n# Panics\n\nNever.")];
            let parsed = parse_safety_doc(&docs);
            assert_eq!(parsed.status, DocStatus::HasSafetyDoc);
            assert_eq!(parsed.heading.as_deref(), Some(heading));
            assert!(!parsed.is_standard_h1);
            assert!(parsed.format_warning.is_some());
            assert_eq!(parsed.section.as_deref(), Some(body));
        }
    }

    #[test]
    fn rejects_non_markdown_heading_labels_and_prose() {
        for doc in [
            "**Safety:** Caller must initialize memory.",
            "Safety: Caller must initialize memory.",
            "Safety\n---\nCaller must initialize memory.",
            "For safety, `len` must not exceed capacity.",
        ] {
            let parsed = parse_safety_doc(&[doc.to_string()]);
            assert_eq!(
                parsed.status,
                DocStatus::DocWithoutSafety,
                "expected DocWithoutSafety for: {doc}"
            );
            assert!(parsed.section.is_none());
            assert!(parsed.heading.is_none());
            assert!(parsed.format_warning.is_none());
        }
    }

    #[test]
    fn does_not_confuse_unsafe_word_or_code_block_with_safety_doc() {
        let docs = vec!["An unsafe helper.\n```rust\n// # Safety\nlet x = 1;\n```".to_string()];
        let parsed = parse_safety_doc(&docs);
        assert_eq!(parsed.status, DocStatus::DocWithoutSafety);
        assert!(parsed.section.is_none());
    }
}
