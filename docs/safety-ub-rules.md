# RAPx 安全文档分析 UB 规则与非 UB 操作参考手册

本文档是 [agent-safety-spec.json](../rapx/src/agent/assets/agent-safety-spec.json)（`version: 3`）的人类可读参考，涵盖：

- **7 大类 / 19 条 Miri 可检测的纯 Rust 未定义行为（UB）操作规则**（`C1.1`–`C7.2`）
- **6 条在 Rust 中不视为 UB 的操作**（`E1`–`E6`）
- **附录：32 个 Canonical Slots（Tier 1–8）速查表**

---

## 1. 概述与适用边界

### 1.1 设计原则

1. **原生原子谓词（无运行时 Safety Tag 耦合）**：每条细粒度 UB 规则直接由 Rust Reference、标准库安全契约及既有安全标签研究归纳而来，并自带结构化 `atomic_predicates`，供 Stage II 逐项判定 `discharged` / `residual` / `conditional_residual`。
2. **Miri-Scope 边界（不包含 FFI 与内联汇编）**：
   - 本规则集聚焦 **纯 Rust 且 Miri 可检** 的 UB 语义。
   - **不包含** 外部 `extern` FFI 函数/静态变量声明以及内联汇编（`asm!`）。遇到此类路径时，RAPx 会将 `miri_scope.miri_testable` 标为 `false` 并记录阻断原因（`blockers`），不会伪造 UB 义务。
   - 对于无方法体的必需 `unsafe trait fn`，系统通过 `analysis_scope = "bodyless_trait_method"` 分流，交由 Agent 根据父 trait 文档和兄弟方法上下文判断，或在信息不足时显式标记 `[UNRESOLVED]`。
3. **双通道文档原则（UB 与非 UB 分离）**：
   - **`# Safety` 通道**：仅包含违反后会导致 UB 的前提条件（对应 `C1.1`–`C7.2`）。
   - **伴随文档通道（`# Panics` / 行为说明）**：`E1`–`E6` 属于合法但可能影响正确性或调用者预期的非 UB 行为，**不得**作为 UB 条件写入 `# Safety`，而应检查并补充到 `# Panics` 或正文行为说明中。

### 1.2 7 大类家族总览

| 家族 ID | 中文名称 | 包含规则 | 规则数量 |
|---|---|---|---:|
| `F1_DerefAndRef` | 裸指针解引用与引用构造 | `C1.1`、`C1.2`、`C1.3`、`C1.4`、`C1.5`、`C1.6` | 6 |
| `F2_PtrArithAndMeta` | 指针算术与宽指针元数据 | `C2.1`、`C2.2`、`C2.3` | 3 |
| `F3_ValidityAndCast` | 值有效性、类型转换与常量求值 | `C3.1`、`C3.2`、`C3.3` | 3 |
| `F4_DropAndAlloc` | 析构与堆分配生命周期 | `C4.1`、`C4.2` | 2 |
| `F5_StaticAndSync` | 可变静态变量与同步 | `C5.1` | 1 |
| `F6_IntrinsicsAndAbi` | 无检查内建函数、目标特性与函数指针 ABI | `C6.1`、`C6.2` | 2 |
| `F7_TypeAndTraitInvariants` | 类型与 Trait 安全不变量 | `C7.1`、`C7.2` | 2 |
| **合计** | | | **19** |

---

## 2. 19 条 UB 规则速查总表

| # | Rule ID | 中文名称 | 家族 | Rust Reference 锚点 | 原子谓词数 | 默认 Canonical Slots |
|---:|---|---|---|---|---:|---|
| 1 | `C1.1_RawLoad` | 对齐裸指针读取 | `F1_DerefAndRef` | `[safety.unsafe-deref]`, `[undefined.dangling]`, `[undefined.misaligned.load-store]`, `[undefined.validity]`, `[undefined.race]` | 6 | `ptr.non_null`, `ptr.valid_for_reads`, `ptr.aligned`, `ptr.initialized_value`, `ptr.aliasing_and_lifetime`, `ptr.zst_or_zero_len_exemption` |
| 2 | `C1.2_RawStore` | 对齐裸指针写入 | `F1_DerefAndRef` | `[safety.unsafe-deref]`, `[undefined.dangling]`, `[undefined.misaligned.load-store]`, `[undefined.immutable]`, `[undefined.race]` | 5 | `ptr.non_null`, `ptr.valid_for_writes`, `ptr.aligned`, `ptr.aliasing_and_lifetime`, `ptr.zst_or_zero_len_exemption` |
| 3 | `C1.3_UnalignedLoadStore` | 非对齐裸指针读写 | `F1_DerefAndRef` | `[undefined.dangling]`, `[undefined.misaligned.load-store]`, `[undefined.validity]` | 5 | `ptr.non_null`, `ptr.valid_for_reads`, `ptr.initialized_value`, `ptr.aliasing_and_lifetime`, `ptr.zst_or_zero_len_exemption` |
| 4 | `C1.4_PtrToSharedRef` | 裸指针转普通共享引用 `&T` | `F1_DerefAndRef` | `[safety.unsafe-deref]`, `[undefined.validity.reference-box]`, `[undefined.dangling]`, `[undefined.immutable]` | 6 | `ptr.non_null`, `ptr.valid_for_reads`, `ptr.aligned`, `ptr.initialized_value`, `ptr.aliasing_and_lifetime`, `ptr.zst_or_zero_len_exemption` |
| 5 | `C1.5_PtrToCellRef` | 裸指针转内部可变共享引用 | `F1_DerefAndRef` | `[undefined.validity.reference-box]`, `[undefined.immutable]`, `[undefined.race]` | 4 | `ptr.non_null`, `ptr.valid_for_reads`, `ptr.aligned`, `sync.aliasing_and_race_freedom`, `ptr.zst_or_zero_len_exemption` |
| 6 | `C1.6_PtrToMutRef` | 裸指针转独占可变引用 `&mut T` | `F1_DerefAndRef` | `[safety.unsafe-deref]`, `[undefined.validity.reference-box]`, `[undefined.dangling]` | 6 | `ptr.non_null`, `ptr.valid_for_writes`, `ptr.aligned`, `ptr.initialized_value`, `ptr.aliasing_and_lifetime`, `ptr.zst_or_zero_len_exemption` |
| 7 | `C2.1_InBoundsOffset` | 越界敏感的指针偏移 | `F2_PtrArithAndMeta` | `[undefined.place-projection]`, `[undefined.misaligned.raw]` | 2 | `ptr_arith.same_allocated_object`, `ptr_arith.isize_overflow` |
| 8 | `C2.2_PtrDiff` | 同分配对象指针差值计算 | `F2_PtrArithAndMeta` | `[undefined.place-projection]` | 2 | `ptr_arith.same_allocated_object`, `value.bounds_or_no_overflow` |
| 9 | `C2.3_WidePtrMeta` | 宽指针/切片/字符串构造与元数据 | `F2_PtrArithAndMeta` | `[undefined.validity.wide]`, `[undefined.validity.reference-box]`, `[undefined.validity.str]` | 2 | `slice.total_byte_size_le_isize_max`, `slice.valid_and_initialized_range` |
| 10 | `C3.1_TransmuteAndValidity` | 位模式重解释与类型有效性 | `F3_ValidityAndCast` | `[undefined.validity]`, `[undefined.validity.scalar]`, `[undefined.validity.enum]`, `[undefined.validity.fn-ptr]`, `[undefined.validity.undef]` | 2 | `transmute.valid_bit_pattern` |
| 11 | `C3.2_UnionFieldRead` | Union 字段读取/借用 | `F3_ValidityAndCast` | `[safety.unsafe-union-access]`, `[undefined.validity.union]`, `[undefined.validity.undef]` | 1 | `union.active_field_valid` |
| 12 | `C3.3_ConstProvenance` | 常量求值（CTFE）指针溯源泄漏 | `F3_ValidityAndCast` | `[undefined.validity.const-provenance]` | 1 | `const_eval.provenance_and_ctfe` |
| 13 | `C4.1_DropInPlace` | 手动析构 `drop_in_place` | `F4_DropAndAlloc` | `[undefined.dangling]`, `[undefined.validity]` | 1 | `drop.valid_and_no_double_drop` |
| 14 | `C4.2_AllocLifecycle` | 堆分配器生命周期与 Layout | `F4_DropAndAlloc` | `[undefined.allocator]`, `[undefined.dangling]` | 2 | `alloc.same_allocator_and_layout`, `mem.ownership_and_liveness` |
| 15 | `C5.1_StaticMutAccess` | 纯 Rust `static mut` 访问 | `F5_StaticAndSync` | `[safety.unsafe-static]`, `[undefined.race]`, `[undefined.validity.reference-box]` | 1 | `static_mut.exclusive_sync` |
| 16 | `C6.1_UncheckedIntrinsic` | 无检查内建函数/假设/不可达/算术越界 | `F6_IntrinsicsAndAbi` | `[undefined.unreachable]` | 1 | `value.bounds_or_no_overflow` |
| 17 | `C6.2_TargetFeatureAndFnPtrAbi` | CPU 目标特性与间接函数指针 ABI | `F6_IntrinsicsAndAbi` | `[safety.unsafe-target-feature-call]`, `[undefined.call]` | 2 | `target_feature.cpu_support`, `fn_ptr.abi_and_contract` |
| 18 | `C7.1_TypeSafetyInvariant` | 类型/模块安全不变量维护 | `F7_TypeAndTraitInvariants` | `[safety.unsafe-fn]`, `[unsafe.fn]` | 1 | `type_invariant.preserved` |
| 19 | `C7.2_UnsafeTraitContract` | `unsafe trait` 实现契约 | `F7_TypeAndTraitInvariants` | `[safety.unsafe-trait-impl]`, `[unsafe.trait]`, `[unsafe.impl]` | 1 | `trait.implementor_invariants` |

---

## 3. 19 条 UB 规则逐条详解

### 家族 `F1_DerefAndRef`：裸指针解引用与引用构造

#### `C1.1_RawLoad` — 对齐裸指针读取

- **hazard_category**：`raw_ptr_read`
- **Rust Reference 锚点**：`[safety.unsafe-deref]`, `[undefined.dangling]`, `[undefined.misaligned.load-store]`, `[undefined.validity]`, `[undefined.race]`
- **MIR 匹配模式**：`Copy(*ptr) / Move(*ptr) / Discriminant(*ptr)`（排除 `BoxDerefTransmute`），或对齐读取调用（`ptr::read`、`read_volatile`、`copy*` 源指针）
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `ptr_non_null` | 指针必须非空（零字节读取除外） | `ptr.non_null` |
| `ptr_allocated_in_bounds` | 指针必须在单个存活分配对象内对 `count * size_of::<T>()` 字节可读（零字节读取除外） | `ptr.valid_for_reads` |
| `ptr_aligned` | 指针必须满足 `T` 的对齐要求 | `ptr.aligned` |
| `mem_initialized` | 目标内存字节必须已初始化（读取 `MaybeUninit<U>` 时豁免） | `ptr.initialized_value` |
| `val_bit_valid` | 读取出的字节必须构成类型 `T` 的合法位模式 | `ptr.initialized_value` |
| `alias_no_racing_write` | 读取期间不得存在冲突的可变引用或并发无同步写入 | `ptr.aliasing_and_lifetime` |

- **前置条件（requires）**：
  - `size_of::<T>() == 0 || (NonNull(ptr) && AllocatedInBounds(ptr, T, count))`
  - `Aligned(ptr, T)`
  - `Initialized(ptr, T, count) && BitValid(ptr, T)`（除非 `T` 为 `MaybeUninit`）
  - 读取期间无并发无同步写入或冲突的 `&mut`
- **边界豁免（exemptions）**：
  - 零字节读取（`size_of::<T>() == 0` 或 `count == 0`）不访问任何字节；允许悬垂、非空、对齐的指针（`[undefined.dangling.zero-size]`）。
  - 读取为 `MaybeUninit<U>` 时豁免 `U` 的初始化与位有效性要求。
  - 按字节拷贝（`ptr::copy`、`ptr::copy_nonoverlapping`）搬运未类型化字节，**不要求** `src` 持有已初始化或位模式合法的 `T`。
- **状态转移（transition）**：在目标局部变量中产生已初始化的 `T` 值（若对 `!Copy` 类型执行 `ptr::read`，逻辑所有权从 `*ptr` 移出）。
- **修改范围（modifies）**：目标局部变量。
- **退出语义（exits）**：正常返回读取的 `T` 值；不会 unwind（`can_unwind_by_default: false`）。

#### `C1.2_RawStore` — 对齐裸指针写入

- **hazard_category**：`raw_ptr_write`
- **Rust Reference 锚点**：`[safety.unsafe-deref]`, `[undefined.dangling]`, `[undefined.misaligned.load-store]`, `[undefined.immutable]`, `[undefined.race]`
- **MIR 匹配模式**：赋值左值 `*ptr = val`（排除 `BoxDerefTransmute`），或对齐写入调用（`ptr::write`、`write_volatile`、`write_bytes`、`copy*` 目标指针）
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `ptr_non_null` | 目标指针必须非空（零字节写入除外） | `ptr.non_null` |
| `ptr_allocated_in_bounds` | 目标指针必须在单个存活分配对象内对 `count * size_of::<T>()` 字节可写（零字节写入除外） | `ptr.valid_for_writes` |
| `ptr_aligned` | 目标指针必须满足 `T` 的对齐要求 | `ptr.aligned` |
| `ptr_writable_provenance` | 目标内存必须具有可写溯源（不能派生自不含 `UnsafeCell` 的共享引用 `&T`） | `ptr.valid_for_writes` |
| `alias_no_conflict` | 写入期间不得存在冲突的活跃引用或并发数据竞争 | `ptr.aliasing_and_lifetime` |

- **前置条件（requires）**：
  - `size_of::<T>() == 0 || (NonNull(ptr) && AllocatedInBounds(ptr, T, count))`
  - `Aligned(ptr, T)`
  - 具备可写溯源：内存不能为不可变或派生自不含 `UnsafeCell` 的 `&T`（`[undefined.immutable]`）
  - 写入期间无冲突活跃引用或并发数据竞争
- **边界豁免（exemptions）**：
  - 覆写/写入**不要求** `*ptr` 事先已初始化（省略 `ptr.initialized_value`）。
  - 零字节写入（`size_of::<T>() == 0` 或 `count == 0`）不视为写变更（`[undefined.immutable]`）。
- **状态转移（transition）**：建立 `Initialized(ptr, T, count)` 与 `BitValid(ptr, T)`。
- **修改范围（modifies）**：`memory[ptr .. ptr + count * size_of::<T>()]`。
- **退出语义（exits）**：完成写入；基础存储指令本身不会 unwind（旧值析构通过 `C4.1_DropInPlace` 单独建模，`can_unwind_by_default: false`）。

#### `C1.3_UnalignedLoadStore` — 非对齐裸指针读写

- **hazard_category**：`raw_ptr_unaligned_read`
- **Rust Reference 锚点**：`[undefined.dangling]`, `[undefined.misaligned.load-store]`, `[undefined.validity]`
- **MIR 匹配模式**：`ptr::read_unaligned`、`ptr::write_unaligned`、`unaligned_volatile_load`、`unaligned_volatile_store`
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `ptr_non_null` | 指针必须非空（零字节传输除外） | `ptr.non_null` |
| `ptr_allocated_in_bounds` | 指针必须在单个存活分配对象内对 `size_of::<T>()` 字节可读/可写（**不要求对齐**） | `ptr.valid_for_reads` |
| `mem_initialized` | 对于读取，目标字节必须已初始化（非对齐写入或 `MaybeUninit` 时省略） | `ptr.initialized_value` |
| `val_bit_valid` | 对于读取，字节必须构成 `T` 的合法位模式（非对齐写入或 `MaybeUninit` 时省略） | `ptr.initialized_value` |
| `alias_no_conflict` | 访问必须遵守 Rust 别名与无数据竞争规则 | `ptr.aliasing_and_lifetime` |

- **前置条件（requires）**：
  - `size_of::<T>() == 0 || (NonNull(ptr) && AllocatedInBounds(ptr, T, 1))`
  - 对于读取：`Initialized(ptr, T, 1) && BitValid(ptr, T)`（除非 `MaybeUninit`）
  - 遵守读写别名与无数据竞争规则
- **边界豁免（exemptions）**：
  - **显式不要求对齐**（`Aligned(ptr, T)` 有效对齐度为 1 字节）。
  - 非对齐写入不要求 `*ptr` 事先已初始化。
  - 零大小类型访问 0 字节。
- **状态转移（transition）**：非对齐写入建立 `Initialized(ptr, T, 1)` 和 `BitValid(ptr, T)`。
- **修改范围（modifies）**：目标局部变量（读）或 `memory[ptr .. ptr + size_of::<T>()]`（写）。
- **退出语义（exits）**：完成非对齐内存传输；不会 unwind（`can_unwind_by_default: false`）。

#### `C1.4_PtrToSharedRef` — 裸指针转普通共享引用 `&T`

- **hazard_category**：`raw_ptr_read`
- **Rust Reference 锚点**：`[safety.unsafe-deref]`, `[undefined.validity.reference-box]`, `[undefined.dangling]`, `[undefined.immutable]`
- **MIR 匹配模式**：`Rvalue::Ref(Shared, *ptr)`（其中 `T` 不直接含 `UnsafeCell`），或 `ptr::as_ref` / `NonNull::as_ref`
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `ptr_non_null` | 指针必须严格非空（**即使 `size_of::<T>() == 0`**） | `ptr.non_null` |
| `ptr_allocated_in_bounds` | 若 `size_of::<T>() > 0`，指针必须在生命周期 `'a` 内指向单个存活分配对象 | `ptr.valid_for_reads` |
| `ptr_aligned` | 指针必须满足 `T` 的对齐要求（**即使对于 ZST**） | `ptr.aligned` |
| `mem_initialized` | 目标内存必须已初始化（`MaybeUninit<U>` 豁免） | `ptr.initialized_value` |
| `val_bit_valid` | 目标值必须满足 `T` 的位有效性不变量 | `ptr.initialized_value` |
| `alias_immutable_for_lifetime` | 在整个生命周期 `'a` 内，目标字节不得通过任何指针/引用被修改 | `ptr.aliasing_and_lifetime` |

- **前置条件（requires）**：
  - `NonNull(ptr)`（即使 `size_of::<T>() == 0`）
  - `Aligned(ptr, T)`
  - `size_of::<T>() == 0 || AllocatedInBounds(ptr, T, 1)`
  - `Initialized(ptr, T, 1) && BitValid(ptr, T)`（除非 `T` 为 `MaybeUninit`）
  - 在整个引用生命周期 `'a` 内不得修改目标内存
- **边界豁免（exemptions）**：
  - 若 `size_of::<T>() == 0`，`ptr` 可以悬垂（未分配），但**必须**仍旧非空且对齐（如 `NonNull::dangling()`）。
- **状态转移（transition）**：在生命周期 `'a` 内冻结 `memory[ptr .. ptr + size_of::<T>()]`。
- **修改范围（modifies）**：目标引用局部变量。
- **退出语义（exits）**：产生合法共享引用 `&'a T`；不会 unwind（`can_unwind_by_default: false`）。

#### `C1.5_PtrToCellRef` — 裸指针转内部可变共享引用

- **hazard_category**：`ptr_to_cell_ref`
- **Rust Reference 锚点**：`[undefined.validity.reference-box]`, `[undefined.immutable]`, `[undefined.race]`
- **MIR 匹配模式**：`Rvalue::Ref(Shared, *ptr)`（其中点对象直接含 `UnsafeCell`，如 `UnsafeCell<T>`、`Atomic*`、`Cell<T>`），或 `Atomic*::from_ptr`
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `ptr_non_null` | 指针必须严格非空（即使对于 ZST） | `ptr.non_null` |
| `ptr_allocated_in_bounds` | 若 `size_of::<T>() > 0`，指针必须在生命周期 `'a` 内位于单个存活分配对象内 | `ptr.valid_for_reads` |
| `ptr_aligned` | 指针必须满足 cell/atomic 类型 `T` 的对齐要求（注意某些平台上原子类型对齐可能大于对应整数） | `ptr.aligned` |
| `alias_sync_no_data_race` | 在生命周期 `'a` 内的并发访问必须遵守原子/内部可变同步规则，无数据竞争且无冲突的 `&mut` | `sync.aliasing_and_race_freedom` |

- **前置条件（requires）**：
  - `NonNull(ptr)`（即使 `size_of::<T>() == 0`）
  - `Aligned(ptr, T)`（注意某些目标平台原子类型对齐度更高）
  - `size_of::<T>() == 0 || AllocatedInBounds(ptr, T, 1)`
  - 生命周期 `'a` 内的并发访问必须满足原子/内部可变同步，无数据竞争与冲突 `&mut`
- **边界豁免（exemptions）**：
  - 点对象含 `UnsafeCell`：豁免共享引用期间的不可变约束（`[undefined.immutable]`）。
  - 原始/原子 cell 自行管理初始化时，豁免即刻的 `Freeze` 值初始化检查。
  - ZST 允许悬垂、非空、对齐指针。
- **状态转移（transition）**：创建生命周期 `'a` 的内部可变共享借用 `&'a T`。
- **修改范围（modifies）**：目标引用局部变量。
- **退出语义（exits）**：产生指向内部可变 cell/atomic 的共享引用；不会 unwind（`can_unwind_by_default: false`）。

#### `C1.6_PtrToMutRef` — 裸指针转独占可变引用 `&mut T`

- **hazard_category**：`raw_ptr_write`
- **Rust Reference 锚点**：`[safety.unsafe-deref]`, `[undefined.validity.reference-box]`, `[undefined.dangling]`
- **MIR 匹配模式**：`Rvalue::Ref(Mut, *ptr)`、`ptr::as_mut` 或 `NonNull::as_mut`
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `ptr_non_null` | 指针必须严格非空（即使对于 ZST） | `ptr.non_null` |
| `ptr_allocated_in_bounds` | 若 `size_of::<T>() > 0`，指针必须在生命周期 `'a` 内对单个存活分配对象可读且可写 | `ptr.valid_for_writes` |
| `ptr_aligned` | 指针必须满足 `T` 的对齐要求（即使对于 ZST） | `ptr.aligned` |
| `mem_initialized` | 目标内存必须已初始化（`MaybeUninit<U>` 豁免） | `ptr.initialized_value` |
| `val_bit_valid` | 目标值必须满足 `T` 的位有效性不变量（`MaybeUninit<U>` 豁免） | `ptr.initialized_value` |
| `alias_exclusive_mut` | 在整个生命周期 `'a` 内严格独占访问（无其他活跃读写，**对 `&mut` 无 `UnsafeCell` 例外**） | `ptr.aliasing_and_lifetime` |

- **前置条件（requires）**：
  - `NonNull(ptr)`（即使 `size_of::<T>() == 0`）
  - `Aligned(ptr, T)`
  - `size_of::<T>() == 0 || AllocatedInBounds(ptr, T, 1)`
  - `Initialized(ptr, T, 1) && BitValid(ptr, T)`（除非 `T` 为 `MaybeUninit`）
  - 生命周期 `'a` 内严格独占访问（无 `UnsafeCell` 例外）
- **边界豁免（exemptions）**：
  - `MaybeUninit<U>` 点对象豁免内部 `U` 的初始化与位有效性要求。
  - ZST 允许悬垂、非空、对齐指针。
- **状态转移（transition）**：在生命周期 `'a` 内取得 `memory[ptr .. ptr + size_of::<T>()]` 的独占读写借用。
- **修改范围（modifies）**：目标可变引用局部变量；目标内存可通过 `&'a mut T` 被修改。
- **退出语义（exits）**：产生唯一可变引用 `&'a mut T`；不会 unwind（`can_unwind_by_default: false`）。

---

### 家族 `F2_PtrArithAndMeta`：指针算术与宽指针元数据

#### `C2.1_InBoundsOffset` — 越界敏感的指针偏移

- **hazard_category**：`raw_ptr_arith`
- **Rust Reference 锚点**：`[undefined.place-projection]`, `[undefined.misaligned.raw]`
- **MIR 匹配模式**：`ptr::{offset, add, sub, byte_offset, byte_add, byte_sub}`（排除 `wrapping_*` / `arith_offset`），或产生非零字节偏移的 `&raw const/mut (*ptr).field` / `(*ptr)[idx]`
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `offset_in_bounds_same_alloc` | 若字节偏移量 `!= 0`，起始指针和结果指针都必须位于同一存活分配对象内或其末尾后 1 字节处 | `ptr_arith.same_allocated_object` |
| `offset_fits_isize` | 计算得到的字节偏移量必须能容纳在 `isize` 内且不发生地址空间回绕 | `ptr_arith.isize_overflow` |

- **前置条件（requires）**：
  - `byte_offset == 0 || (ptr 和 ptr + byte_offset 位于同一存活分配对象内或末尾后 1 字节处)`
  - 计算出的字节偏移量不超出 `isize` 且不回绕地址空间
- **边界豁免（exemptions）**：
  - 零字节偏移（`count == 0`、`size_of::<T>() == 0` 或零偏移字段 `&raw const (*ptr).first_field`）即使在空指针或悬垂指针上也**总是安全**。
  - **不要求**点对象对齐或已初始化（`[undefined.misaligned.raw]`）。
- **状态转移（transition）**：保留分配溯源（provenance）并平移指针偏移。
- **修改范围（modifies）**：目标指针局部变量。
- **退出语义（exits）**：产生偏移后的裸指针；不会 unwind（`can_unwind_by_default: false`）。

#### `C2.2_PtrDiff` — 同分配对象指针差值计算

- **hazard_category**：`raw_ptr_arith`
- **Rust Reference 锚点**：`[undefined.place-projection]`
- **MIR 匹配模式**：`ptr::{offset_from, offset_from_unsigned, byte_offset_from, sub_ptr}`
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `diff_same_alloc_in_bounds` | 除非 `p1 == p2`，两个指针必须派生自并位于同一存活分配对象内（或末尾后 1 字节处） | `ptr_arith.same_allocated_object` |
| `diff_non_zst_divisible_fits_isize` | `size_of::<T>() > 0`，字节距离是 `size_of::<T>()` 的整数倍且容纳在 `isize` 内（无符号变体还要求 `p1 >= p2`） | `value.bounds_or_no_overflow` |

- **前置条件（requires）**：
  - `size_of::<T>() > 0`（ZST 会 panic）
  - `(p1 == p2) || (p1 和 p2 派生自同一分配对象且在其范围内或末尾后 1 字节)`
  - 字节距离必须能被 `size_of::<T>()` 整除并容纳在 `isize` 内（无符号变体还需 `p1 >= p2`）
- **边界豁免（exemptions）**：
  - 当 `p1 == p2`（地址相同）时，即使为空指针、悬垂或未分配指针，`offset_from` 也合法。
  - **不要求**点对象对齐或已初始化。
- **状态转移（transition）**：纯溯源/地址距离计算。
- **修改范围（modifies）**：目标标量局部变量。
- **退出语义（exits）**：返回有符号/无符号元素距离；若 `size_of::<T>() == 0` 会 panic（`can_unwind_by_default: false`）。

#### `C2.3_WidePtrMeta` — 宽指针/切片/字符串构造与元数据

- **hazard_category**：`slice_from_raw`
- **Rust Reference 锚点**：`[undefined.validity.wide]`, `[undefined.validity.reference-box]`, `[undefined.validity.str]`
- **MIR 匹配模式**：`slice::from_raw_parts*`、`str::from_utf8_unchecked*`、`CStr::from_ptr`、`CStr::from_bytes_with_nul_unchecked`、`ptr::from_raw_parts*` 或宽 `dyn Trait` 指针转换
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `slice_byte_len_le_isize_max` | 总字节大小 `len * size_of::<T>()` 必须 `<= isize::MAX` 且不发生地址回绕 | `slice.total_byte_size_le_isize_max` |
| `slice_valid_initialized_range` | 数据指针必须非空、对齐，并在返回生命周期内在单个分配对象内指向 `len` 个已初始化 `T`（`len == 0`/ZST 允许悬垂） | `slice.valid_and_initialized_range` |

- **前置条件（requires）**：
  - 总字节长度 `len * size_of::<T>() <= isize::MAX` 且地址不回绕
  - 对于 `&[T]` / `&mut [T]`：`NonNull(data)`、`Aligned(data, T)`、单个分配对象内含 `len` 个已初始化 `T`、满足生命周期 `'a` 的别名约束
  - 对于 `dyn Trait` 宽指针：vtable 元数据必须是编译器生成的合法 vtable（`[undefined.validity.wide]`）
  - 对于 `&str` / `&CStr`：必须在单个分配对象内满足合法 UTF-8 / NUL 结尾不变量
- **边界豁免（exemptions）**：
  - 裸切片指针 `*const [T]`（`ptr::slice_from_raw_parts`）在解引用前不要求 `data` 非空、对齐或在界内。
  - `slice::from_raw_parts` 在 `len == 0` 或 `size_of::<T>() == 0` 时允许悬垂、非空、对齐指针。
- **状态转移（transition）**：在生命周期 `'a` 内借用切片/字符串区间 `[data .. data + len * size_of::<T>()]`。
- **修改范围（modifies）**：目标宽指针或切片引用局部变量。
- **退出语义（exits）**：返回构造的宽指针或切片/`str`/`CStr` 引用；不会 unwind（`can_unwind_by_default: false`）。

---

### 家族 `F3_ValidityAndCast`：值有效性、类型转换与常量求值

#### `C3.1_TransmuteAndValidity` — 位模式重解释与类型有效性

- **hazard_category**：`transmute_or_cast`
- **Rust Reference 锚点**：`[undefined.validity]`, `[undefined.validity.scalar]`, `[undefined.validity.enum]`, `[undefined.validity.fn-ptr]`, `[undefined.validity.undef]`
- **MIR 匹配模式**：`CastKind::Transmute`（排除安全的 `NonNull`/`NonZero`/指针转地址 lowering）、`mem::transmute*`、`MaybeUninit::assume_init*`、`mem::zeroed`、`char::from_u32_unchecked`、`NonNull/NonZero::new_unchecked`
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `no_uninit_padding_read` | 目标类型 `U` 所有非填充字段读取的字节都必须已初始化 | `transmute.valid_bit_pattern` |
| `val_bit_valid` | 源位模式必须满足目标类型 `U` 的全部位级有效性不变量 | `transmute.valid_bit_pattern` |

- **前置条件（requires）**：
  - 目标类型 `U` 读取的所有字节必须已初始化（不得将未初始化/填充字节映射到 `U` 的非填充字段）
  - 位模式必须满足 `U` 的类型有效性不变量（`bool ∈ {0, 1}`、合法 `char`、`NonZero != 0`、合法枚举判别值、非空引用/fn-ptr/`Box`）
- **边界豁免（exemptions）**：
  - 若目标 `U` 为 `MaybeUninit<V>`，允许未初始化字节和任意位模式（`[undefined.validity.undef]`）。
  - 若目标 `U` 为无约束整数/浮点/裸指针且源无未初始化填充字节，运行时每个已初始化位模式都合法（常量求值中仍受 `C3.3` 约束）。
- **状态转移（transition）**：将位表示重解释为目标类型 `U`。
- **修改范围（modifies）**：目标局部变量。
- **退出语义（exits）**：产生目标类型 `U` 的值；不会 unwind（`can_unwind_by_default: false`）。

#### `C3.2_UnionFieldRead` — Union 字段读取/借用

- **hazard_category**：`union_field_access`
- **Rust Reference 锚点**：`[safety.unsafe-union-access]`, `[undefined.validity.union]`, `[undefined.validity.undef]`
- **MIR 匹配模式**：读取或借用 `union` ADT 的字段（`Use` / `Ref` / `CopyForDeref` / `Call` 参数中的 `place_union_field`）
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `union_field_initialized_and_valid` | 被访问的 union 字段对应字节当前必须已初始化且构成该字段类型的合法值 | `union.active_field_valid` |

- **前置条件（requires）**：被访问的 union 字段字节当前必须已初始化且构成该字段类型的合法值。
- **边界豁免（exemptions）**：
  - 读取 `MaybeUninit<V>` 类型的 union 字段不会因未初始化字节触发有效性 UB。
  - 写入 `Copy` 类型的 union 字段是安全的（`[unsafe.block.union-field]`）。
- **状态转移（transition）**：按目标字段类型读取或借用 union 字段字节。
- **修改范围（modifies）**：目标局部变量。
- **退出语义（exits）**：返回 union 字段值或引用；不会 unwind（`can_unwind_by_default: false`）。

#### `C3.3_ConstProvenance` — 常量求值（CTFE）指针溯源泄漏

- **hazard_category**：`const_fn`
- **Rust Reference 锚点**：`[undefined.validity.const-provenance]`
- **MIR 匹配模式**：`const fn` / `const unsafe fn` 中执行裸指针加载、transmute 或 union 字段读取到整数/浮点/布尔标量字节
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `ctfe_no_ptr_provenance_in_scalar` | 在编译期求值（CTFE）期间，整数/浮点/布尔标量值不得包含指针溯源字节 | `const_eval.provenance_and_ctfe` |

- **前置条件（requires）**：在 CTFE 期间，整数/浮点/布尔标量值不得包含指针溯源（provenance）字节（`[undefined.validity.const-provenance]`）。
- **边界豁免（exemptions）**：非 `const` 上下文的运行时调用不适用；字节保留在 `MaybeUninit<u8>` 中时不适用。
- **状态转移（transition）**：在 CTFE 中强制标量表示不含指针溯源。
- **修改范围（modifies）**：CTFE 有效性约束。
- **退出语义（exits）**：不含指针溯源时常量求值成功；否则触发编译期求值错误（`can_unwind_by_default: false`）。

---

### 家族 `F4_DropAndAlloc`：析构与堆分配生命周期

#### `C4.1_DropInPlace` — 手动析构 `drop_in_place`

- **hazard_category**：`drop_in_place`
- **Rust Reference 锚点**：`[undefined.dangling]`, `[undefined.validity]`
- **MIR 匹配模式**：裸指针解引用位置上的 `TerminatorKind::Drop`（当 `needs_drop`）、`ptr::drop_in_place`、`ManuallyDrop::drop`、`ManuallyDrop::take`
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `drop_valid_aligned_once_and_pinned` | 点对象必须对齐（即使 ZST 实现了 `Drop`）、可读写、已初始化、遵守 `Pin` 析构保证，且此后不得再次使用或重复析构（除非重新初始化） | `drop.valid_and_no_double_drop` |

- **前置条件（requires）**：
  - 点对象必须对齐（若 `T: Drop`，即使 ZST 也需对齐）、可读可写，并持有已初始化的合法 `T` 值
  - 析构后除非重新初始化，否则不得再次使用或析构（禁止 double-drop）
  - 若点对象曾被 pin，必须遵守 `Pin` 的结构性析构不变量
- **边界豁免（exemptions）**：
  - 若 `!T::needs_drop()`（平凡析构），`drop_in_place` 是空操作（对于泛型 `T` 仍需检查）。
- **状态转移（transition）**：使 `Initialized(ptr, T, 1)` 失效；点对象转为逻辑上已析构/未初始化状态。
- **修改范围（modifies）**：`memory[ptr .. ptr + size_of::<T>()]` 以及 `T::drop` 可能修改的任意状态。
- **退出语义（exits）**：正常完成析构后点对象转为逻辑未初始化；若 `T::drop` panic **可能 unwind**（`can_unwind_by_default: true`），调用方必须在 unwind 时保持析构安全不变量。

#### `C4.2_AllocLifecycle` — 堆分配器生命周期与 Layout

- **hazard_category**：`alloc_layout`
- **Rust Reference 锚点**：`[undefined.allocator]`, `[undefined.dangling]`
- **MIR 匹配模式**：`GlobalAlloc::{alloc, alloc_zeroed, dealloc, realloc}`、`Allocator::*`、`Layout::from_size_align_unchecked`、`Box/Rc/Arc::from_raw`、`Vec/String::from_raw_parts*`
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `alloc_same_allocator_and_valid_layout` | `alloc` 要求 `layout.size() > 0`；`from_size_align_unchecked` 要求 `align` 为 2 的幂且对齐后大小 `<= isize::MAX`；`dealloc`/`realloc`/`from_raw*` 要求匹配同一分配器与 `Layout` | `alloc.same_allocator_and_layout` |
| `alloc_exclusive_live_ownership` | 指针必须指向当前存活的分配块并排他转移所有权，不得 double-free 或 use-after-free | `mem.ownership_and_liveness` |

- **前置条件（requires）**：
  - `alloc` / `alloc_zeroed` 要求 `layout.size() > 0`（`[undefined.allocator]`）
  - `from_size_align_unchecked` 要求 `align > 0` 且为 2 的幂、舍入后尺寸 `<= isize::MAX`
  - `dealloc` / `realloc` / `from_raw*` 要求指向同一分配器分配的存活块、`Layout` 匹配并排他转移所有权（无 double-free）
- **边界豁免（exemptions）**：
  - 对 ZST（`size_of::<T>() == 0`）调用 `Box::from_raw` 允许传入 `NonNull::dangling().as_ptr()`，无需堆分配。
- **状态转移（transition）**：转移或终结堆分配所有权（`Alive` → 已释放，或裸指针 → 拥有型 ADT）。
- **修改范围（modifies）**：堆分配器状态 / 所有权跟踪。
- **退出语义（exits）**：完成分配、释放或所有权重建；原生分配器调用不 unwind（`can_unwind_by_default: false`）。

---

### 家族 `F5_StaticAndSync`：可变静态变量与同步

#### `C5.1_StaticMutAccess` — 纯 Rust `static mut` 访问

- **hazard_category**：`static_mut`
- **Rust Reference 锚点**：`[safety.unsafe-static]`, `[undefined.race]`, `[undefined.validity.reference-box]`
- **MIR 匹配模式**：`Operand::Constant` 解析到纯 Rust `static mut`（外部 `extern static` 超出 Miri 范围而被排除）
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `static_mut_no_race_or_alias_ref` | 不得有并发线程或重入调用帧与该 `static mut` 发生数据竞争或持有冲突的 `&`/`&mut` 引用 | `static_mut.exclusive_sync` |

- **前置条件（requires）**：不得存在并发线程或重入栈帧同时访问或创建指向该 `static mut` 的别名 `&` / `&mut` 引用。
- **边界豁免（exemptions）**：
  - 仅获取裸指针 `&raw const STATIC` / `&raw mut STATIC` 而不解引用本身不会创建别名引用（`[undefined.misaligned.raw]`）。
- **状态转移（transition）**：访问或修改全局 `static mut` 存储。
- **修改范围（modifies）**：全局 `static mut` 存储。
- **退出语义（exits）**：完成可变静态变量访问；不会 unwind（`can_unwind_by_default: false`）。

---

### 家族 `F6_IntrinsicsAndAbi`：无检查内建函数、目标特性与函数指针 ABI

#### `C6.1_UncheckedIntrinsic` — 无检查内建函数/假设/不可达/算术越界

- **hazard_category**：`unchecked_arith_or_index`
- **Rust Reference 锚点**：`[undefined.unreachable]`
- **MIR 匹配模式**：`NonDivergingIntrinsic::Assume`、`unreachable_unchecked`、`assert_unchecked`、`unchecked_*` 算术、`exact_div`、`get_unchecked*`
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `assume_or_arith_bounds_hold` | 假设条件成立（`cond == true`），`unreachable_unchecked` 永不可达，且无检查算术/移位/索引不溢出、不除零、不越界 | `value.bounds_or_no_overflow` |

- **前置条件（requires）**：
  - `assume(cond)` / `assert_unchecked(cond)` 要求 `cond == true`
  - `unreachable_unchecked` 要求控制流永不到达该点（`[undefined.unreachable]`）
  - 无检查算术/移位/索引要求无溢出、除数非零、满足整除/移位范围约束且索引在界内
- **边界豁免（exemptions）**：无。
- **状态转移（transition）**：建立优化器路径假设 `cond`（或在不可达处发散）。
- **修改范围（modifies）**：目标标量/切片局部变量或优化器路径事实。
- **退出语义（exits）**：在假设不变量下继续执行（`unreachable` 永不返回）；不会 unwind（`can_unwind_by_default: false`）。

#### `C6.2_TargetFeatureAndFnPtrAbi` — CPU 目标特性与间接函数指针 ABI

- **hazard_category**：`simd_or_target_feature`
- **Rust Reference 锚点**：`[safety.unsafe-target-feature-call]`, `[undefined.call]`
- **MIR 匹配模式**：根函数或被调函数上的纯 Rust `#[target_feature]` 不匹配，或间接 `unsafe fn` 指针调用（外部 FFI 与 `asm!` 超出 Miri 范围而被排除）
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `target_feature_enabled` | 执行目标/CPU 必须支持全部所需的 `#[target_feature]` 特性（由 Miri `check_fn_target_features` 原生检查） | `target_feature.cpu_support` |
| `fn_ptr_abi_and_contract` | 间接 `unsafe fn` 指针必须匹配声明的 ABI、签名布局、unwind 兼容性及目标安全前提（由 Miri 调用 ABI 验证原生检查） | `fn_ptr.abi_and_contract` |

- **前置条件（requires）**：
  - 对于 `#[target_feature]`：执行 CPU/目标必须支持所有要求的特性（`[safety.unsafe-target-feature-call]`）
  - 对于间接 `unsafe fn` 指针：ABI、参数/返回值布局、unwind 行为及被调安全契约必须匹配（`[undefined.call]`）
- **边界豁免（exemptions）**：
  - 编译目标或调用方 `#[target_feature]` 已静态启用的特性对该调用点视为满足。
- **状态转移（transition）**：调用带目标特性的函数或间接 `unsafe fn` 指针。
- **修改范围（modifies）**：目标特性函数 / 间接被调函数修改的状态。
- **退出语义（exits）**：按声明的 ABI 返回；跨非 unwind ABI 边界 unwind 会立即触发 UB（`[undefined.call]`，`can_unwind_by_default: false`）。

---

### 家族 `F7_TypeAndTraitInvariants`：类型与 Trait 安全不变量

#### `C7.1_TypeSafetyInvariant` — 类型/模块安全不变量维护

- **hazard_category**：`struct_invariant_mutation`
- **Rust Reference 锚点**：`[safety.unsafe-fn]`, `[unsafe.fn]`
- **MIR 匹配模式**：任何处于 Miri 范围内、具有 MIR 函数体但未扫描出直接 UB 义务的 `unsafe fn`（涵盖类型/模块级安全不变量，如 `set_len`、`new_unchecked`、`as_mut_vec`、`Pin::new_unchecked`），或显式修改不变量的被调函数
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `type_safety_invariant_upheld` | 调用方必须建立或维护类型的表示安全不变量 `I(Self)`，确保后续安全消费者和 `Drop` 不会触发 UB | `type_invariant.preserved` |

- **前置条件（requires）**：调用方必须建立或维护类型的表示安全不变量 `I(Self)`（如 `len <= cap`、已初始化范围、UTF-8、`Pin` 结构保证），使后续安全方法与 `Drop` 不会触发 UB。
- **边界豁免（exemptions）**：所有字段均公开且无封装安全消费者或 `Drop` 不变量的类型不存在隐藏的类型不变量。
- **状态转移（transition）**：更新接收者/输出的表示字段（供 Stage II-C 作为 `Output invariant`）。
- **修改范围（modifies）**：`Self` 表示字段。
- **退出语义（exits）**：正常返回时保持不变量 `I(Self)`；若恢复前发生 panic，必须使 `Self` 处于析构安全状态（`can_unwind_by_default: false`）。

#### `C7.2_UnsafeTraitContract` — `unsafe trait` 实现契约

- **hazard_category**：`unsafe_trait`
- **Rust Reference 锚点**：`[safety.unsafe-trait-impl]`, `[unsafe.trait]`, `[unsafe.impl]`
- **MIR 匹配模式**：`unsafe trait` 项声明（或在 Stage I 中遇到无法静态解析具体实现的泛型/`dyn Trait` unsafe 方法调用）
- **原子谓词**：

| `predicate_id` | 说明 | 对应 `slot_id` |
|---|---|---|
| `unsafe_trait_contract_upheld` | 每个 `unsafe impl` 实现者必须遵守安全泛型消费者所依赖的 trait 安全不变量与后置条件 | `trait.implementor_invariants` |

- **前置条件（requires）**：每个 `unsafe impl` 实现者必须遵守安全泛型消费者所依赖的 trait 安全不变量与后置条件。
- **边界豁免（exemptions）**：无。
- **状态转移（transition）**：为所有 `unsafe impl` 块声明实现者侧的安全契约。
- **修改范围（modifies）**：无（trait 级契约声明）。
- **退出语义（exits）**：实现者方法在正常返回与 unwind 路径上都必须保持契约健壮（`can_unwind_by_default: false`）。

---

## 4. 6 条不视为 UB 的操作（`E1`–`E6`）

以下 6 类行为依据 Rust Reference `[not-unsafe]`（*Behavior not considered unsafe*）**不构成 UB**，不应作为 UB 前提条件写入 `# Safety`，但仍需在 `# Panics` 或正文行为说明中进行检查与补充：

| # | Exclusion ID | 名称与典型例子 | Rust Reference | 为何不是 UB | 文档双通道处理建议 |
|---:|---|---|---|---|---|
| 1 | `E1_MemoryLeakOrSkipDrop` | **内存泄漏或跳过析构**（`mem::forget`、`ManuallyDrop`、`Rc` 循环引用） | `[not-unsafe]` | 未释放内存或未运行 `Drop` 在 Rust 中是安全的，不是 UB（除非违反显式的 `Pin` 结构性析构保证） | 在正文行为说明中提示不会自动调用 `Drop` / 可能泄漏内存 |
| 2 | `E2_DeadlockOrRaceFreeStall` | **死锁与无数据竞争的同步停滞** | `[not-unsafe]` | 死锁是安全行为，不是 UB；只有无同步数据竞争（`[undefined.race]`）才构成 UB | 在正文说明可能的阻塞/死锁风险，避免误写成 UB |
| 3 | `E3_CheckedOrWrappingOverflow` | **安全/回绕/检查/饱和整数或指针算术**（`wrapping_*`、`checked_*`、`saturating_*`、`overflowing_*`、`ptr::wrapping_add`、`wrapping_offset`、`arith_offset`） | `[not-unsafe]` | 常规检查/回绕算术及上述指针算术不会触发 UB（不同于 `unchecked_*` 或要求界内的 `ptr::offset`） | 说明回绕/饱和/返回 `None` 等实际语义，防止调用方误判为 UB 或未捕获异常 |
| 4 | `E4_ExplicitPanicOrAbort` | **安全 panic、断言失败与进程 abort**（`panic!`、`assert!`、`unreachable!()`、`abort()`） | `[not-unsafe]` | 显式 panic/abort 不是 UB（除非 unwind 跨越非 unwind ABI 边界，或留下已破坏的 unsafe 类型不变量） | 检查并补充 **`# Panics`** 小节，写明触发 panic 的条件 |
| 5 | `E5_SafeLogicError` | **安全逻辑错误**（例如不一致的 `Ord` / `Eq` / `Hash` 实现） | `[not-unsafe]` | 安全 trait 的逻辑错误不是 UB（除非 unsafe 代码不健壮地依赖了非 `unsafe trait`） | 在正文说明错误行为/契约降级，不归入 `# Safety` |
| 6 | `E6_PointerAddrInteger` | **运行时读取指针数值地址**（`ptr as usize`、`ptr.addr()`） | `[not-unsafe]` | 运行时将指针地址作为整数转换或检查不是 UB（只有解引用或在 `const` 求值中违反 CTFE 溯源规则才是 UB） | 如涉及跨平台/溯源注意点可写在正文说明，不把运行时取地址当 UB |

---

## 5. 附录：32 个 Canonical Slots（Tier 1–8）速查表

Stage III Layer 1 按以下 Tier 顺序确定性地组织 `# Safety` 文档条目；仅当某槽位关联的**全部 100%** 原子谓词都在 Stage II 被消解（且未被 Stage III Miri 证伪降级）时，才会在生成文档中省略该槽位。

| Tier | `slot_id` | 默认分类 | 责任归属策略 (`attribution_policy`) |
|---:|---|---|---|
| 1 | `ptr.non_null` | `raw_ptr_read` | `ptr_non_null` |
| 1 | `ptr.valid_for_reads` | `raw_ptr_read` | `ptr_general` |
| 1 | `ptr.valid_for_writes` | `raw_ptr_write` | `ptr_general` |
| 1 | `ptr.valid_trait_object_metadata` | `raw_ptr_read` | `ptr_general` |
| 2 | `ptr.aligned` | `raw_ptr_read` | `ptr_general` |
| 3 | `ptr.initialized_value` | `raw_ptr_read` | `ptr_general` |
| 3 | `mem.initialized_and_valid` | `uninit_or_assume_init` | `always_caller` |
| 3 | `mem.valid_bit_pattern` | `uninit_or_assume_init` | `ptr_general` |
| 3 | `mem.no_uninit_padding` | `uninit_or_assume_init` | `always_caller` |
| 3 | `transmute.valid_bit_pattern` | `transmute_or_cast` | `always_caller` |
| 3 | `union.active_field_valid` | `union_field_access` | `always_caller` |
| 3 | `slice.utf8_invariant` | `slice_from_raw` | `always_caller` |
| 3 | `slice.cstr_nul_invariant` | `slice_from_raw` | `always_caller` |
| 4 | `slice.total_byte_size_le_isize_max` | `slice_from_raw` | `ptr_general` |
| 4 | `slice.valid_and_initialized_range` | `slice_from_raw` | `ptr_general` |
| 4 | `ptr_arith.isize_overflow` | `raw_ptr_arith` | `ptr_general` |
| 4 | `value.bounds_or_no_overflow` | `unchecked_arith_or_index` | `always_caller` |
| 5 | `ptr_arith.same_allocated_object` | `raw_ptr_arith` | `ptr_general` |
| 5 | `alloc.same_allocator_and_layout` | `alloc_layout` | `always_caller` |
| 5 | `mem.ownership_and_liveness` | `alloc_layout` | `always_caller` |
| 6 | `ptr.non_overlap` | `raw_ptr_write` | `ptr_general` |
| 6 | `ptr.aliasing_and_lifetime` | `raw_ptr_read` | `ptr_general` |
| 6 | `static_mut.exclusive_sync` | `static_mut` | `always_caller` |
| 6 | `sync.aliasing_and_race_freedom` | `interior_mut_or_sync` | `always_caller` |
| 6 | `target_feature.cpu_support` | `simd_or_target_feature` | `always_caller` |
| 6 | `fn_ptr.abi_and_contract` | `fn_ptr_call` | `always_caller` |
| 7 | `drop.valid_and_no_double_drop` | `drop_in_place` | `always_caller` |
| 7 | `type_invariant.preserved` | `struct_invariant_mutation` | `always_caller` |
| 7 | `pin.structural_pinning_invariant` | `struct_invariant_mutation` | `always_caller` |
| 7 | `trait.implementor_invariants` | `unsafe_trait` | `always_caller` |
| 8 | `ptr.zst_or_zero_len_exemption` | `raw_ptr_read` | `verify_with_miri` |
| 8 | `const_eval.provenance_and_ctfe` | `const_fn` | `verify_with_miri` |
