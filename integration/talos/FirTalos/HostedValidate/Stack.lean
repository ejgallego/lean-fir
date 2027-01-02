module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedAdapterCoverage
public import FirTalos.HostedProtocolRoutedAdapt
import all Fir.Wasm.Validate
import all FirTalos.HostedProtocolRoutedAdapt
import all FirTalos.HostedEntry
import all FirTalos.HostedBackend
import all FirTalos.TailCallRefinementSim

/-!
# Physical validation of symbolic functions

Talos checks physical operand types even in unreachable code, and the
adapter emits structured blocks with no arguments or results. Symbolic
validation alone permits a wider range of stacks. The inductive relation
`StrictFlow` records exactly the additional stack evidence used here.

The adapter also needs unique exported strings. For a module without a
memory export, injectivity of the chosen spelling suffices.
-/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.CachedExport
open FirTalos FirTalos.HostedSteps

open private bind_success from FirTalos.HostedEntry
open private forIn_list_cons forIn_list_congr forIn_list_except_ok_iff
  checkInstrImmediates step2_body_eq_checkInstrImmediates validateFromElements
  checkBranchDepth_of_function
  from FirTalos.HostedProtocolRoutedAdapt
open private firstDuplicateIndexed?_none_nodup declarationNames_nodup validator_bind_ok
  shape_throw
  from Fir.Wasm.Validate
open Fir.Wasm (validateModuleShapeWithIndex firstDuplicateIndexed? checkUnaryPhysical
  checkBinaryPhysical checkLoadPhysical checkStorePhysical)
open private checkInstructions_unindexed_eq_indexed from FirTalos.TailCallRefinementSim
open Fir.Wasm.Emit.TailCall (zeroValue)
open Fir.Wasm.Emit.TailCall (AssignmentFlow AssignmentFlow.fallthrough
  AssignmentFlow.needsInitialization parameterAssignments localInitializations
  localsNeedingInitialization analyzeInstructions analyzeInstruction)
open Fir.Wasm.Emit.TailCall (freshLoopLabel rewriteInstructions rewriteInstruction
  containsDirectSelfTailCall functionBodyFallsThrough)
open Fir.Wasm.Emit.TailCall (restartInstructions)
open Fir.Wasm.Emit.CachedExport (routeOne)
open private hostedLookupExport_exists_of_sourceFunction from FirTalos.HostedBackend

/-! ## Part 1: `Wasm.Module.validate` from `Fir.Wasm.validateModule` + `StrictBody` -/

/-- Exact Talos `Wasm.Module` constructed by `FirTalos.adapt m spell` when
`m.functions.toList.mapM (FirTalos.function m) = .ok rows`. -/
def adaptedModuleOf (m : Fir.Wasm.Module) (spell : Name → String)
    (rows : List Wasm.Function) : Wasm.Module :=
  { funcs := rows
    imports := m.imports.toList.map importDecl
    exports := m.exports.toList.filterMap fun name =>
      (m.functions.findIdx? (·.name == name)).map fun index =>
        { name := spell name, funcIdx := m.imports.size + index : Wasm.Export }
    memory := m.memory.map fun memory =>
      { pagesMin := memory.pagesMin
        pagesMax := memory.pagesMax
        data := m.dataSegments.toList.map dataSegment }
    memoryExports := m.memory.toList.filterMap fun memory =>
      memory.exportName.map fun name => (name, 0)
    globals := globalDecls m }

/-- Interface export-string uniqueness after spelling, matching
`Wasm.Module.checkInterface`. Automatically discharged for injective `spell`
when `m.memory = none`. -/
def ExportsUnique (m : Fir.Wasm.Module) (spell : Name → String) : Prop :=
  ((m.exports.toList.filterMap fun name =>
      (m.functions.findIdx? (·.name == name)).map fun _ => spell name) ++
    (m.memory.toList.filterMap fun memory => memory.exportName)).Nodup

/-- Physical Wasm `(inputs, outputs)` signature (both in bottom-to-top stack
order) for every flat `Fir.Wasm.Instruction`. Returns `none` for structured
control and terminators (`.block`, `.loop`, `.ifElse`, `.br`, `.ret`,
`.unreachable`), or when an operand lookup fails. -/
def physSig? (m : Fir.Wasm.Module) (fn : Fir.Wasm.Function) :
    Fir.Wasm.Instruction → Option (List Wasm.ValueType × List Wasm.ValueType)
  | .i32Const _ _ => some ([], [.i32])
  | .i64Const _ _ => some ([], [.i64])
  | .f32Const _ => some ([], [.f32])
  | .f64Const _ => some ([], [.f64])
  | .localGet x | .localGetObject x =>
      (findLocalKind? (fn.params.toList ++ fn.locals.toList) x).map fun k => ([], [abiKind k])
  | .localSet x =>
      (findLocalKind? (fn.params.toList ++ fn.locals.toList) x).map fun k => ([abiKind k], [])
  | .globalGet idx _ =>
      (m.globalKinds[idx]?).map fun k => ([], [abiKind k])
  | .globalSet idx _ =>
      (m.globalKinds[idx]?).map fun k => ([abiKind k], [])
  | .call target =>
      (m.callSignature? target).map fun sig =>
        (sig.params.toList.map abiKind, sig.results.toList.map abiKind)
  | .i32Eqz | .i32Clz | .i32Ctz | .i32Popcnt
  | .i32Extend8S _ | .i32Extend16S _ => some ([.i32], [.i32])
  | .i32Eq | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32GtU
  | .i32LeS | .i32LeU | .i32GeS | .i32GeU
  | .i32Add | .i32Sub | .i32Mul | .i32DivS | .i32DivU | .i32RemS | .i32RemU
  | .i32And | .i32Or | .i32Xor | .i32Shl | .i32ShrS | .i32ShrU
  | .i32Rotl | .i32Rotr => some ([.i32, .i32], [.i32])
  | .i64Eqz => some ([.i64], [.i32])
  | .i64Eq | .i64Ne | .i64LtS | .i64LtU | .i64GtS | .i64GtU
  | .i64LeS | .i64LeU | .i64GeS | .i64GeU => some ([.i64, .i64], [.i32])
  | .i64Clz | .i64Ctz | .i64Popcnt
  | .i64Extend8S _ | .i64Extend16S _ | .i64Extend32S _ => some ([.i64], [.i64])
  | .i64Add | .i64Sub | .i64Mul | .i64DivS | .i64DivU | .i64RemS | .i64RemU
  | .i64And | .i64Or | .i64Xor | .i64Shl | .i64ShrS | .i64ShrU
  | .i64Rotl | .i64Rotr => some ([.i64, .i64], [.i64])
  | .f32Eq | .f32Ne | .f32Lt | .f32Gt | .f32Le | .f32Ge => some ([.f32, .f32], [.i32])
  | .f32Abs | .f32Neg | .f32Ceil | .f32Floor | .f32Trunc | .f32Nearest | .f32Sqrt =>
      some ([.f32], [.f32])
  | .f32Add | .f32Sub | .f32Mul | .f32Div | .f32Min | .f32Max | .f32Copysign =>
      some ([.f32, .f32], [.f32])
  | .f64Eq | .f64Ne | .f64Lt | .f64Gt | .f64Le | .f64Ge => some ([.f64, .f64], [.i32])
  | .f64Abs | .f64Neg | .f64Ceil | .f64Floor | .f64Trunc | .f64Nearest | .f64Sqrt =>
      some ([.f64], [.f64])
  | .f64Add | .f64Sub | .f64Mul | .f64Div | .f64Min | .f64Max | .f64Copysign =>
      some ([.f64, .f64], [.f64])
  | .i32Load _ _ | .i32Load8S _ _ | .i32Load8U _ _ | .i32Load16S _ _ | .i32Load16U _ _ =>
      if m.memory.isSome then some ([.i32], [.i32]) else none
  | .i64Load _ _ | .i64Load8S _ _ | .i64Load8U _ _ | .i64Load16S _ _ | .i64Load16U _ _
  | .i64Load32S _ _ | .i64Load32U _ _ =>
      if m.memory.isSome then some ([.i32], [.i64]) else none
  | .f32Load _ => if m.memory.isSome then some ([.i32], [.f32]) else none
  | .f64Load _ => if m.memory.isSome then some ([.i32], [.f64]) else none
  | .i32Store8 _ _ | .i32Store16 _ _ | .i32Store _ _ =>
      if m.memory.isSome then some ([.i32, .i32], []) else none
  | .i64Store _ _ | .i64Store8 _ _ | .i64Store16 _ _ | .i64Store32 _ _ =>
      if m.memory.isSome then some ([.i32, .i64], []) else none
  | .f32Store _ => if m.memory.isSome then some ([.i32, .f32], []) else none
  | .f64Store _ => if m.memory.isSome then some ([.i32, .f64], []) else none
  | .memorySize => if m.memory.isSome then some ([], [.i32]) else none
  | .memoryGrow => if m.memory.isSome then some ([.i32], [.i32]) else none
  | .i32WrapI64 _ => some ([.i64], [.i32])
  | .i64ExtendI32S _ | .i64ExtendI32U _ => some ([.i32], [.i64])
  | .f32ConvertI32S | .f32ConvertI32U | .f32ReinterpretI32 _ => some ([.i32], [.f32])
  | .f32ConvertI64S | .f32ConvertI64U => some ([.i64], [.f32])
  | .f64ConvertI32S | .f64ConvertI32U => some ([.i32], [.f64])
  | .f64ConvertI64S | .f64ConvertI64U | .f64ReinterpretI64 _ => some ([.i64], [.f64])
  | .i32TruncF32S _ | .i32TruncF32U _ | .i32TruncSatF32S _ | .i32TruncSatF32U _
  | .i32ReinterpretF32 _ => some ([.f32], [.i32])
  | .i32TruncF64S _ | .i32TruncF64U _ | .i32TruncSatF64S _ | .i32TruncSatF64U _ =>
      some ([.f64], [.i32])
  | .i64TruncF32S _ | .i64TruncF32U _ | .i64TruncSatF32S _ | .i64TruncSatF32U _ =>
      some ([.f32], [.i64])
  | .i64TruncF64S _ | .i64TruncF64U _ | .i64TruncSatF64S _ | .i64TruncSatF64U _
  | .i64ReinterpretF64 _ => some ([.f64], [.i64])
  | .f32DemoteF64 => some ([.f64], [.f32])
  | .f64PromoteF32 => some ([.f32], [.f64])
  | .block .. | .loop .. | .ifElse .. | .br .. | .ret | .unreachable => none

/-- Exact physical Wasm stack-flow discipline across every instruction
(including unreachable code and zero-arity structured blocks), matching
`Wasm.Program.checkTypes`. Stacks are stored bottom-to-top. -/
inductive StrictFlow (m : Fir.Wasm.Module) (fn : Fir.Wasm.Function) :
    LabelContext → List Wasm.ValueType → List Fir.Wasm.Instruction →
      List Wasm.ValueType → Prop
  | nil {ls stk} : StrictFlow m fn ls stk [] stk
  | flat {ls inst rest pre ins outs out} :
      physSig? m fn inst = some (ins, outs) →
      StrictFlow m fn ls (pre ++ outs) rest out →
      StrictFlow m fn ls (pre ++ ins) (inst :: rest) out
  | block {ls lbl body rest stk out} :
      StrictFlow m fn (some lbl :: ls) [] body [] →
      StrictFlow m fn ls stk rest out →
      StrictFlow m fn ls stk (.block lbl body :: rest) out
  | loop {ls lbl body rest stk out} :
      StrictFlow m fn (some lbl :: ls) [] body [] →
      StrictFlow m fn ls stk rest out →
      StrictFlow m fn ls stk (.loop lbl body :: rest) out
  | ifElse {ls thn els rest pre out} :
      StrictFlow m fn (none :: ls) [] thn [] →
      StrictFlow m fn (none :: ls) [] els [] →
      StrictFlow m fn ls pre rest out →
      StrictFlow m fn ls (pre ++ [.i32]) (.ifElse thn els :: rest) out
  | br {ls lbl rest stk out} :
      (findLabel? ls lbl).isSome = true →
      StrictFlow m fn ls [] rest out →
      StrictFlow m fn ls stk (.br lbl :: rest) out
  | ret {ls rest pre out} :
      StrictFlow m fn ls [] rest out →
      StrictFlow m fn ls (pre ++ fn.results.toList.map abiKind) (.ret :: rest) out
  | unreachable {ls rest stk out} :
      StrictFlow m fn ls [] rest out →
      StrictFlow m fn ls stk (.unreachable :: rest) out

/-- A function body obeys `StrictFlow` from the empty entry stack. -/
def StrictBody (m : Fir.Wasm.Module) (fn : Fir.Wasm.Function) : Prop :=
  ∃ out, StrictFlow m fn [] [] fn.body out

theorem StrictFlow.append {m fn ls s1 s2 s3 p1 p2}
    (h1 : StrictFlow m fn ls s1 p1 s2)
    (h2 : StrictFlow m fn ls s2 p2 s3) :
    StrictFlow m fn ls s1 (p1 ++ p2) s3 := by
  induction h1 with
  | nil => exact h2
  | flat hSig _ ih => exact .flat hSig (ih h2)
  | block hB _ _ ihR => exact .block hB (ihR h2)
  | loop hB _ _ ihR => exact .loop hB (ihR h2)
  | ifElse hT hE _ _ _ ihR => exact .ifElse hT hE (ihR h2)
  | br hL _ ih => exact .br hL (ih h2)
  | ret _ ih => exact .ret (ih h2)
  | unreachable _ ih => exact .unreachable (ih h2)

theorem StrictFlow.singleton_flat {m fn ls pre ins outs inst}
    (hSig : physSig? m fn inst = some (ins, outs)) :
    StrictFlow m fn ls (pre ++ ins) [inst] (pre ++ outs) :=
  .flat hSig .nil

private theorem StrictFlow.push_flat {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ls : LabelContext} {pre outs : List Wasm.ValueType} {inst : Fir.Wasm.Instruction}
    (hSig : physSig? m fn inst = some ([], outs)) :
    StrictFlow m fn ls pre [inst] (pre ++ outs) := by
  simpa using StrictFlow.singleton_flat (pre := pre) hSig

/-! ### Helper lemmas connecting `validateModule` to `adaptedModuleOf` -/

private def isNumeric (t : Wasm.ValueType) : Prop :=
  t = .i32 ∨ t = .i64 ∨ t = .f32 ∨ t = .f64

private theorem abiKind_isNumeric (k : Fir.Wasm.AbiKind) : isNumeric (abiKind k) := by
  cases k <;> simp [isNumeric, abiKind, FirTalos.valueType, AbiKind.valueType]

private theorem vtCompat_refl_of_isNumeric (target : Wasm.Module) {t : Wasm.ValueType}
    (hNum : isNumeric t) : target.vtCompat t t = true := by
  rcases hNum with rfl | rfl | rfl | rfl <;> rfl

private theorem isDefaultable_of_isNumeric {t : Wasm.ValueType} (hNum : isNumeric t) :
    t.isDefaultable = true := by
  rcases hNum with rfl | rfl | rfl | rfl <;> rfl

private theorem abiKind_leanCompatible {a b : Fir.Wasm.AbiKind}
    (h : a.leanCompatible b = true) : abiKind a = abiKind b := by
  cases a <;> cases b <;>
    simp [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
      abiKind, FirTalos.valueType, AbiKind.valueType] at h ⊢

private theorem map_abiKind_of_stackMatches {a b : OperandStack}
    (h : stackMatches a b = true) : a.map abiKind = b.map abiKind := by
  simp only [stackMatches, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hLen, hAll⟩ := h
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at hLen
  | cons x xs ih =>
      cases b with
      | nil => simp at hLen
      | cons y ys =>
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
          simp only [List.map_cons, abiKind_leanCompatible hAll.1,
            ih (by simpa using hLen) hAll.2]

private theorem mapM_length {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h; rfl
  | cons x rest ih =>
      rw [List.mapM_cons] at h
      obtain ⟨y, _, hRest⟩ := bind_success h
      obtain ⟨ys', hYs, hEq⟩ := bind_success hRest
      cases hEq
      simp [ih hYs]

private theorem mapM_getElem?_ok {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) {i : Nat} {x : α} (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons a rest ih =>
      rw [List.mapM_cons] at h
      obtain ⟨b, hb, hRest⟩ := bind_success h
      obtain ⟨bs, hbs, hEq⟩ := bind_success hRest
      cases hEq
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          exact ⟨b, rfl, hb⟩
      | succ k =>
          simp only [List.getElem?_cons_succ] at hx ⊢
          exact ih hbs hx

private theorem mapM_mem_source {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h; cases hy
  | cons a rest ih =>
      rw [List.mapM_cons] at h
      obtain ⟨b, hb, hRest⟩ := bind_success h
      obtain ⟨bs, hbs, hEq⟩ := bind_success hRest
      cases hEq
      rcases List.mem_cons.mp hy with rfl | hMem
      · exact ⟨a, List.mem_cons_self .., hb⟩
      · obtain ⟨x, hx, hfx⟩ := ih hbs hMem
        exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

private theorem funcSig?_of_import {m : Fir.Wasm.Module} {spell : Name → String}
    {rows : List Wasm.Function} {i : Nat} {imp : Fir.Wasm.Import}
    (hImp : m.imports[i]? = some imp) :
    (adaptedModuleOf m spell rows).funcSig? i =
      some { params := imp.signature.params.toList.map abiKind
             results := imp.signature.results.toList.map abiKind } := by
  have hAt : (m.imports.toList.map importDecl)[i]? = some (importDecl imp) := by
    rw [List.getElem?_map]
    have hL : m.imports.toList[i]? = some imp := by simpa using hImp
    rw [hL]; rfl
  unfold Wasm.Module.funcSig? adaptedModuleOf
  simp only [hAt]
  rfl

private theorem funcSig?_of_function {m : Fir.Wasm.Module} {spell : Name → String}
    {rows : List Wasm.Function}
    (hRows : m.functions.toList.mapM (FirTalos.function m) = .ok rows)
    {j : Nat} {fn : Fir.Wasm.Function}
    (hFn : m.functions[j]? = some fn) :
    (adaptedModuleOf m spell rows).funcSig? (m.imports.size + j) =
      some { params := fn.params.toList.map (abiKind ∘ Prod.snd)
             results := fn.results.toList.map abiKind } := by
  have hFnL : m.functions.toList[j]? = some fn := by simpa using hFn
  obtain ⟨f, hfAt, hfOk⟩ := mapM_getElem?_ok hRows hFnL
  have hNone : (m.imports.toList.map importDecl)[m.imports.size + j]? = none := by
    apply List.getElem?_eq_none
    simp
  have hLen : (m.imports.toList.map importDecl).length = m.imports.size := by simp
  have hfFields : f.params = fn.params.toList.map (abiKind ∘ Prod.snd) ∧
      f.results = fn.results.toList.map abiKind := by
    unfold FirTalos.function at hfOk
    obtain ⟨_, _, hEq⟩ := bind_success hfOk
    cases hEq
    exact ⟨by simp [Function.comp], rfl⟩
  unfold Wasm.Module.funcSig? adaptedModuleOf
  simp only [hNone, hLen, Nat.add_sub_cancel_left, hfAt, hfFields.1, hfFields.2]

private theorem bind_except_ok {ε α β : Type} {a : Except ε α} {k : α → Except ε β} {x : α} {y : β}
    (ha : a = .ok x) (hk : k x = .ok y) : (a >>= k) = .ok y := by
  simp [bind, Except.bind, ha, hk]

set_option maxHeartbeats 1000000 in
private theorem exports_nodup_of_validateModule {m : Fir.Wasm.Module}
    (checked : Fir.Wasm.validateModule m = .ok ()) : m.exports.toList.Nodup := by
  apply firstDuplicateIndexed?_none_nodup
  unfold Fir.Wasm.validateModule at checked
  obtain ⟨_, shape, _⟩ := validator_bind_ok checked
  cases dup : firstDuplicateIndexed? m.exports with
  | none => rfl
  | some name =>
    simp only [validateModuleShapeWithIndex, dup, shape_throw] at shape
    repeat' first
      | contradiction
      | obtain ⟨_, _, shape⟩ := validator_bind_ok shape
      | split at shape

private theorem globals_init_type_of_validateModule {m : Fir.Wasm.Module}
    (checked : Fir.Wasm.validateModule m = .ok ()) :
    ∀ g ∈ m.globals.toList, g.kind.valueType = g.init.valueType := by
  unfold Fir.Wasm.validateModule at checked
  obtain ⟨_, shape, _⟩ := validator_bind_ok checked
  have hLoop :
      ((for (global, index) in m.globals.toList.zipIdx do
          unless global.kind.valueType == global.init.valueType do
            throw (.invalidGlobalInitializer index)) : Except SymbolicError Unit) = .ok () := by
    unfold validateModuleShapeWithIndex at shape
    dsimp only at shape
    cases h1 : firstDuplicateIndexed? (m.functions.map (·.name)) with
    | some _ => rw [h1] at shape; cases shape
    | none =>
      rw [h1] at shape
      cases h2 : firstDuplicateIndexed? m.closureDispatch with
      | some _ => rw [h2] at shape; cases shape
      | none =>
        rw [h2] at shape
        cases h3 : firstDuplicateIndexed? m.closureDescriptors with
        | some _ => rw [h3] at shape; cases shape
        | none =>
          rw [h3] at shape
          obtain ⟨_, _, shape⟩ := validator_bind_ok shape
          cases h4 : runtimeOperationsValid m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) with
          | false => rw [h4] at shape; simp only [Bool.false_eq_true, ↓reduceIte] at shape; cases shape
          | true =>
            rw [h4] at shape; simp only [↓reduceIte] at shape
            obtain ⟨_, _, shape⟩ := validator_bind_ok shape
            obtain ⟨_, _, shape⟩ := validator_bind_ok shape
            cases h5 : (firstDuplicateIndexed? (m.imports.map (·.key))).isSome with
            | true => rw [h5] at shape; simp only [↓reduceIte] at shape; cases shape
            | false =>
              rw [h5] at shape; simp only [Bool.false_eq_true, ↓reduceIte] at shape
              cases h6 : firstDuplicateIndexed?
                  (m.imports.map fun import_ => (import_.moduleName, import_.itemName)) with
              | some _ => rw [h6] at shape; cases shape
              | none =>
                rw [h6] at shape
                cases h7 : firstDuplicateIndexed?
                    (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) with
                | some _ => rw [h7] at shape; cases shape
                | none =>
                  rw [h7] at shape
                  cases h8 : firstDuplicateIndexed? m.exports with
                  | some _ => rw [h8] at shape; cases shape
                  | none =>
                    rw [h8] at shape
                    obtain ⟨_, _, shape⟩ := validator_bind_ok shape
                    have hAfterMem :
                        ((if (firstDuplicateIndexed? m.initializers).isSome = true then
                            throw (.invalidInitializer m.initializers[0]!)
                          else do
                            for initializer in m.initializers do
                              let some signature := m.checkIndex.callSignature? (.declaration initializer) |
                                throw (.invalidInitializer initializer)
                              unless signature.params.isEmpty && signature.results.size == 1 do
                                throw (.invalidInitializer initializer)
                            for (global, index) in m.globals.toList.zipIdx do
                              unless global.kind.valueType == global.init.valueType do
                                throw (.invalidGlobalInitializer index)) : Except SymbolicError Unit) = .ok () := by
                      cases hM : m.memory with
                      | none =>
                          rw [hM] at shape
                          cases hDS : m.dataSegments.isEmpty with
                          | false =>
                              rw [hDS] at shape
                              simp only [Bool.not_false, ↓reduceIte] at shape
                              cases shape
                          | true =>
                              rw [hDS] at shape
                              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at shape
                              exact shape
                      | some mem =>
                          rw [hM] at shape
                          dsimp only at shape
                          by_cases hMin : mem.pagesMin.toNat ≤ 65536
                          · rw [ite_eq_left hMin] at shape
                            have hAfterMax :
                                ((do
                                  if let some exportName := mem.exportName then
                                    if m.exports.any (·.toString == exportName) then
                                      throw (.duplicateExport (Name.mkSimple exportName))
                                  let initialBytes := mem.pagesMin.toNat * 65536
                                  for (segment, index) in m.dataSegments.toList.zipIdx do
                                    unless segment.offset.toNat + segment.bytes.size ≤ initialBytes do
                                      throw (.dataSegmentOutOfBounds index)
                                  if (firstDuplicateIndexed? m.initializers).isSome then
                                    throw (.invalidInitializer m.initializers[0]!)
                                  for initializer in m.initializers do
                                    let some signature := m.checkIndex.callSignature? (.declaration initializer) |
                                      throw (.invalidInitializer initializer)
                                    unless signature.params.isEmpty && signature.results.size == 1 do
                                      throw (.invalidInitializer initializer)
                                  for (global, index) in m.globals.toList.zipIdx do
                                    unless global.kind.valueType == global.init.valueType do
                                      throw (.invalidGlobalInitializer index)) : Except SymbolicError Unit) = .ok () := by
                              cases hMax : mem.pagesMax with
                              | none => rw [hMax] at shape; exact shape
                              | some pMax =>
                                  rw [hMax] at shape; dsimp only at shape
                                  cases hLim : (decide (mem.pagesMin.toNat ≤ pMax.toNat) && decide (pMax.toNat ≤ 65536)) with
                                  | true =>
                                      rw [hLim, ite_eq_left rfl] at shape
                                      exact shape
                                  | false =>
                                      rw [hLim, ite_eq_right Bool.false_ne_true] at shape
                                      cases shape
                            have hAfterExp :
                                ((do
                                  let initialBytes := mem.pagesMin.toNat * 65536
                                  for (segment, index) in m.dataSegments.toList.zipIdx do
                                    unless segment.offset.toNat + segment.bytes.size ≤ initialBytes do
                                      throw (.dataSegmentOutOfBounds index)
                                  if (firstDuplicateIndexed? m.initializers).isSome then
                                    throw (.invalidInitializer m.initializers[0]!)
                                  for initializer in m.initializers do
                                    let some signature := m.checkIndex.callSignature? (.declaration initializer) |
                                      throw (.invalidInitializer initializer)
                                    unless signature.params.isEmpty && signature.results.size == 1 do
                                      throw (.invalidInitializer initializer)
                                  for (global, index) in m.globals.toList.zipIdx do
                                    unless global.kind.valueType == global.init.valueType do
                                      throw (.invalidGlobalInitializer index)) : Except SymbolicError Unit) = .ok () := by
                              cases hExp : mem.exportName with
                              | none => rw [hExp] at hAfterMax; exact hAfterMax
                              | some en =>
                                  rw [hExp] at hAfterMax; dsimp only at hAfterMax
                                  cases hAny : m.exports.any (·.toString == en) with
                                  | true => rw [hAny, ite_eq_left rfl] at hAfterMax; cases hAfterMax
                                  | false =>
                                      rw [hAny, ite_eq_right Bool.false_ne_true] at hAfterMax
                                      exact hAfterMax
                            obtain ⟨_, _, hAfterSegs⟩ := validator_bind_ok hAfterExp
                            exact hAfterSegs
                          · rw [ite_eq_right hMin] at shape; cases shape
                    cases h9 : (firstDuplicateIndexed? m.initializers).isSome with
                    | true => rw [h9] at hAfterMem; simp only [↓reduceIte] at hAfterMem; cases hAfterMem
                    | false =>
                      rw [h9] at hAfterMem; simp only [Bool.false_eq_true, ↓reduceIte] at hAfterMem
                      obtain ⟨_, _, hEnd⟩ := validator_bind_ok hAfterMem
                      exact hEnd
  have hAll : ∀ p ∈ m.globals.toList.zipIdx,
      p.1.kind.valueType = p.1.init.valueType := by
    have go : ∀ (xs : List (Fir.Wasm.GlobalDecl × Nat)),
        ((for (global, index) in xs do
            unless global.kind.valueType == global.init.valueType do
              throw (.invalidGlobalInitializer index)) : Except SymbolicError Unit) = .ok () →
        ∀ p ∈ xs, p.1.kind.valueType = p.1.init.valueType := by
      intro xs
      induction xs with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
          intro h p hp
          simp only [forIn, List.forIn'_cons] at h
          cases hEq : (hd.1.kind.valueType == hd.1.init.valueType) with
          | false =>
              simp [hEq, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
          | true =>
              simp only [hEq, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
              rcases List.mem_cons.mp hp with rfl | hp'
              · cases hK : p.1.kind.valueType <;> cases hI : p.1.init.valueType <;>
                  first | rfl | (rw [hK, hI] at hEq; exact absurd hEq (by decide))
              · exact ih h p hp'
    exact go _ hLoop
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  have hZip : (m.globals.toList[i], i) ∈ m.globals.toList.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by simp⟩
  exact hAll _ hZip

set_option maxHeartbeats 1000000 in
private theorem validateImportPrefix_of_validateModule {m : Fir.Wasm.Module}
    (checked : Fir.Wasm.validateModule m = .ok ()) :
    validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList
      m.imports.toList 0 = .ok () := by
  unfold Fir.Wasm.validateModule at checked
  obtain ⟨_, shape, _⟩ := validator_bind_ok checked
  cases hPref : validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList
      m.imports.toList 0 with
  | ok u => cases u; rfl
  | error e =>
      simp only [validateModuleShapeWithIndex, hPref, shape_throw] at shape
      repeat' first
        | contradiction
        | obtain ⟨_, _, shape⟩ := validator_bind_ok shape
        | split at shape

set_option maxHeartbeats 1000000 in
/-- FIR's validator already bounds the declared memory as Talos requires. -/
private theorem memoryLimits_of_validateModule {m : Fir.Wasm.Module}
    (checked : Fir.Wasm.validateModule m = .ok ()) {mem : Fir.Wasm.MemoryDecl}
    (hM : m.memory = some mem) :
    mem.pagesMin.toNat ≤ 65536 ∧ ∀ most, mem.pagesMax = some most →
      mem.pagesMin.toNat ≤ most.toNat ∧ most.toNat ≤ 65536 := by
  unfold Fir.Wasm.validateModule at checked
  obtain ⟨_, shape, _⟩ := validator_bind_ok checked
  constructor
  · by_contra hMin
    simp only [validateModuleShapeWithIndex, hM, hMin, ↓reduceIte, shape_throw] at shape
    repeat' first
      | contradiction
      | obtain ⟨_, _, shape⟩ := validator_bind_ok shape
      | split at shape
  · intro most hMost
    by_contra hMax
    have hBad : (decide (mem.pagesMin.toNat ≤ most.toNat) && decide (most.toNat ≤ 65536)) = false := by
      simpa [← Bool.not_eq_true] using hMax
    simp only [validateModuleShapeWithIndex, hM, hMost, hBad, Bool.false_eq_true, ↓reduceIte,
      shape_throw] at shape
    repeat' first
      | contradiction
      | obtain ⟨_, _, shape⟩ := validator_bind_ok shape
      | split at shape

private theorem import_beq_eq {a b : Fir.Wasm.Import} (h : (a == b) = true) :
    a.key = b.key ∧ a.signature = b.signature := by
  cases a with | mk k1 m1 i1 s1 e1 =>
  cases b with | mk k2 m2 i2 s2 e2 =>
  have h' : (k1 == k2 && (m1 == m2 && (i1 == i2 && (s1 == s2 && e1 == e2)))) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨hk, _, _, hs, _⟩ := h'
  have hkEq : k1 = k2 := by
    cases k1 with
    | runtime r1 =>
        cases k2 with
        | runtime r2 => exact congrArg ImportKey.runtime (beq_iff_eq.mp hk)
        | external _ => cases hk
    | external n1 =>
        cases k2 with
        | runtime _ => cases hk
        | external n2 => exact congrArg ImportKey.external (beq_iff_eq.mp hk)
  have hsEq : s1 = s2 := by
    cases s1 with | mk p1 r1 =>
    cases s2 with | mk p2 r2 =>
    have hs' : (p1 == p2 && r1 == r2) = true := hs
    simp only [Bool.and_eq_true] at hs'
    exact congrArg₂ Signature.mk (beq_iff_eq.mp hs'.1) (beq_iff_eq.mp hs'.2)
  exact ⟨hkEq, hsEq⟩

private theorem validateImportPrefix_runtime_sig :
    ∀ (expected actual : List Fir.Wasm.Import) (idx : Nat),
      validateImportPrefix expected actual idx = .ok () →
      (∀ i ∈ expected, ∀ op, i.operation? = some op → i.signature = op.signature) →
      ∀ i ∈ actual, ∀ op, i.operation? = some op → i.signature = op.signature := by
  intro expected
  induction expected with
  | nil =>
      intro actual idx hPref _ i hi op hOp
      have hNoRt : ∀ (xs : List Fir.Wasm.Import) (k : Nat),
          validateImportPrefix.go xs k = .ok () →
          ∀ x ∈ xs, ∀ op, x.operation? = some op → False := by
        intro xs
        induction xs with
        | nil => intro _ _ _ h; cases h
        | cons x rest ih =>
            intro k hGo y hy op' hOp'
            unfold validateImportPrefix.go at hGo
            cases hKey : x.key with
            | runtime r =>
                simp [hKey, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hGo
            | external name =>
                rcases List.mem_cons.mp hy with rfl | hy'
                · simp [Fir.Wasm.Import.operation?, hKey] at hOp'
                · simp only [hKey] at hGo
                  cases hET : x.externalTypes? with
                  | none =>
                      simp [hET, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hGo
                  | some et =>
                      simp only [hET] at hGo
                      cases hSig : et.signature with
                      | error _ =>
                          simp [hSig, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hGo
                      | ok sig =>
                          simp only [hSig] at hGo
                          cases hEq : (sig == x.signature) with
                          | false =>
                              simp [hEq, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hGo
                          | true =>
                              simp only [hEq, ↓reduceIte] at hGo
                              exact ih (k + 1) hGo y hy' op' hOp'
      exact False.elim (hNoRt actual idx hPref i hi op hOp)
  | cons exp expRest ih =>
      intro actual idx hPref hExpSig i hi op hOp
      cases actual with
      | nil =>
          simp [validateImportPrefix, throw, throwThe, MonadExceptOf.throw] at hPref
      | cons act actRest =>
          unfold validateImportPrefix at hPref
          cases hEq : (act == exp) with
          | false =>
              simp [hEq, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hPref
          | true =>
              simp only [hEq, ↓reduceIte] at hPref
              rcases List.mem_cons.mp hi with rfl | hi'
              · have ⟨hKeyEq, hSigEq⟩ := import_beq_eq hEq
                have hExpOp : exp.operation? = some op := by
                  simpa [Fir.Wasm.Import.operation?, hKeyEq] using hOp
                rw [hSigEq]
                exact hExpSig exp (List.mem_cons_self ..) op hExpOp
              · exact ih actRest (idx + 1) hPref
                  (fun j hj => hExpSig j (List.mem_cons_of_mem _ hj)) i hi' op hOp

private theorem import_runtime_sig_of_validateModule {m : Fir.Wasm.Module}
    (checked : Fir.Wasm.validateModule m = .ok ()) {imp : Fir.Wasm.Import}
    (hMem : imp ∈ m.imports.toList) {op : RuntimeOp} (hOp : imp.operation? = some op) :
    imp.signature = op.signature := by
  have hPref := validateImportPrefix_of_validateModule checked
  refine validateImportPrefix_runtime_sig _ _ 0 hPref ?_ imp hMem op hOp
  intro i hi op' hOp'
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
  have hk' : k < m.runtimeOperations.size := by simpa using hk
  have hAt : (m.runtimeOperations.mapIdx runtimeImport).toList[k] =
      runtimeImport k m.runtimeOperations[k] := by simp
  rw [hAt] at hOp' ⊢
  simp only [runtimeImport, Fir.Wasm.Import.operation?] at hOp' ⊢
  cases hOp'
  rfl

/-- `ExportsUnique` follows automatically from `validateModule` when `m.memory = none`
and `spell` is injective. -/
theorem exportsUnique_of_noMemory_inj {m : Fir.Wasm.Module} {spell : Name → String}
    (checked : Fir.Wasm.validateModule m = .ok ())
    (hNoMem : m.memory = none) (hInj : Function.Injective spell) :
    ExportsUnique m spell := by
  unfold ExportsUnique
  simp only [hNoMem, Option.toList_none, List.filterMap_nil, List.append_nil]
  have hNodup := exports_nodup_of_validateModule checked
  have hSub : ∀ (xs : List Name), xs.Nodup →
      (xs.filterMap fun name =>
        (m.functions.findIdx? (·.name == name)).map fun _ => spell name).Nodup := by
    intro xs
    induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons a rest ih =>
        intro hN
        obtain ⟨hNotMem, hRest⟩ := List.nodup_cons.mp hN
        simp only [List.filterMap_cons]
        cases hIdx : m.functions.findIdx? (·.name == a) with
        | none => exact ih hRest
        | some idx =>
            simp only [Option.map_some, List.nodup_cons]
            refine ⟨?_, ih hRest⟩
            intro hMem
            obtain ⟨b, hb, hbMap⟩ := List.mem_filterMap.mp hMem
            cases hIdxB : m.functions.findIdx? (·.name == b) with
            | none => simp [hIdxB] at hbMap
            | some _ =>
                simp only [hIdxB, Option.map_some, Option.some.injEq] at hbMap
                exact hNotMem ((hInj hbMap) ▸ hb)
  exact hSub m.exports.toList hNodup

/-! ### Non-`checkFuncStraight` sections of `Wasm.Module.validate` -/

private theorem checkInterface_of_valid {m : Fir.Wasm.Module} {spell : Name → String}
    {rows : List Wasm.Function}
    (hRows : m.functions.toList.mapM (FirTalos.function m) = .ok rows)
    (hUnique : ExportsUnique m spell) :
    (adaptedModuleOf m spell rows).checkInterface = .ok () := by
  let target := adaptedModuleOf m spell rows
  have hExpOk :
      (forIn (m := Except String) target.exports PUnit.unit fun item _ => do
        if (target.funcSig? item.funcIdx).isNone then throw "unknown function"
        pure (.yield PUnit.unit)) = .ok () := by
    have hEq :
        (forIn (m := Except String) target.exports PUnit.unit fun item _ => do
          if (target.funcSig? item.funcIdx).isNone then throw "unknown function"
          pure (.yield PUnit.unit)) =
        (forIn (m := Except String) target.exports PUnit.unit fun item _ => do
          (if (target.funcSig? item.funcIdx).isNone then throw "unknown function" else pure ())
          pure (.yield PUnit.unit)) :=
      forIn_list_congr target.exports PUnit.unit _ _ (fun item _ _ => by
        cases (target.funcSig? item.funcIdx).isNone <;> rfl)
    rw [hEq, forIn_list_except_ok_iff]
    intro item hItem
    simp only [target, adaptedModuleOf] at hItem
    obtain ⟨name, _, hMap⟩ := List.mem_filterMap.mp hItem
    cases hIdx : m.functions.findIdx? (·.name == name) with
    | none => simp [hIdx] at hMap
    | some idx =>
        simp only [hIdx, Option.map_some, Option.some.injEq] at hMap
        subst hMap
        have hBound : idx < m.functions.size :=
          (Array.findIdx?_eq_some_iff_getElem.mp hIdx).1
        have hSig := funcSig?_of_function (spell := spell) hRows
          (Array.getElem?_eq_getElem hBound)
        change (if (target.funcSig? (m.imports.size + idx)).isNone then
          (throw "unknown function" : Except String Unit) else pure ()) = .ok ()
        simp [target, hSig, pure, Except.pure]
  have hMemExpOk :
      (forIn (m := Except String) target.memoryExports PUnit.unit fun p _ => do
        if (target.memoryDecl? p.2).isNone then throw "unknown memory"
        pure (.yield PUnit.unit)) = .ok () := by
    have hEq :
        (forIn (m := Except String) target.memoryExports PUnit.unit fun p _ => do
          if (target.memoryDecl? p.2).isNone then throw "unknown memory"
          pure (.yield PUnit.unit)) =
        (forIn (m := Except String) target.memoryExports PUnit.unit fun p _ => do
          (if (target.memoryDecl? p.2).isNone then throw "unknown memory" else pure ())
          pure (.yield PUnit.unit)) :=
      forIn_list_congr target.memoryExports PUnit.unit _ _ (fun p _ _ => by
        cases (target.memoryDecl? p.2).isNone <;> rfl)
    rw [hEq, forIn_list_except_ok_iff]
    intro p hp
    cases hM : m.memory with
    | none => simp [target, adaptedModuleOf, hM] at hp
    | some mem =>
        simp only [target, adaptedModuleOf, hM, Option.toList_some, List.filterMap_cons,
          List.filterMap_nil] at hp
        cases hEN : mem.exportName with
        | none => simp [hEN] at hp
        | some en =>
            simp only [hEN, Option.map_some, List.mem_singleton] at hp
            subst hp
            simp [target, adaptedModuleOf, Wasm.Module.memoryDecl?, hM, pure, Except.pure]
  have hNamesEq :
      target.exports.map (·.name) ++ target.globalExports.map (·.1) ++
      target.tableExports.map (·.1) ++ target.memoryExports.map (·.1) ++
      target.tagExports.map (·.1) =
      (m.exports.toList.filterMap fun name =>
          (m.functions.findIdx? (·.name == name)).map fun _ => spell name) ++
      (m.memory.toList.filterMap fun memory => memory.exportName) := by
    have hExpNames : target.exports.map (·.name) =
        m.exports.toList.filterMap fun name =>
          (m.functions.findIdx? (·.name == name)).map fun _ => spell name := by
      simp only [target, adaptedModuleOf]
      have go : ∀ (xs : List Name),
          (xs.filterMap fun name =>
            (m.functions.findIdx? (·.name == name)).map fun index =>
              ({ name := spell name, funcIdx := m.imports.size + index : Wasm.Export })).map (·.name) =
          xs.filterMap fun name =>
            (m.functions.findIdx? (·.name == name)).map fun _ => spell name := by
        intro xs
        induction xs with
        | nil => rfl
        | cons a rest ih =>
            simp only [List.filterMap_cons]
            cases m.functions.findIdx? (·.name == a) with
            | none => exact ih
            | some idx => simp [ih]
      exact go m.exports.toList
    have hMemNames : target.memoryExports.map (·.1) =
        m.memory.toList.filterMap fun memory => memory.exportName := by
      cases hM : m.memory with
      | none => simp [target, adaptedModuleOf, hM]
      | some mem =>
          cases hEN : mem.exportName <;> simp [target, adaptedModuleOf, hM, hEN]
    have hGEEmpty : target.globalExports = [] := rfl
    have hTEEmpty : target.tableExports = [] := rfl
    have hTagEmpty : target.tagExports = [] := rfl
    rw [hExpNames, hMemNames, hGEEmpty, hTEEmpty, hTagEmpty]
    simp
  have hNodup : (target.exports.map (·.name) ++ target.globalExports.map (·.1) ++
      target.tableExports.map (·.1) ++ target.memoryExports.map (·.1) ++
      target.tagExports.map (·.1)).Nodup := by
    rw [hNamesEq]; exact hUnique
  unfold Wasm.Module.checkInterface
  change ((do
    for item in target.exports do
      if (target.funcSig? item.funcIdx).isNone then throw "unknown function"
    for (_, index) in target.globalExports do
      if target.globals[index]?.isNone then throw "unknown global"
    for (_, index) in target.tableExports do
      if (target.tableDecl? index).isNone then throw "unknown table"
    for (_, index) in target.memoryExports do
      if (target.memoryDecl? index).isNone then throw "unknown memory"
    for (_, index) in target.tagExports do
      if target.tags[index]?.isNone then throw "unknown tag"
    let names :=
      target.exports.map (·.name) ++
      target.globalExports.map (·.1) ++
      target.tableExports.map (·.1) ++
      target.memoryExports.map (·.1) ++
      target.tagExports.map (·.1)
    if _h : names.Nodup then pure () else throw "duplicate export name"
    target.checkStart) : Except String Unit) = .ok ()
  refine bind_except_ok hExpOk ?_
  have hGE : (forIn (m := Except String) target.globalExports PUnit.unit fun p _ => do
      if target.globals[p.2]?.isNone then throw "unknown global"
      pure (.yield PUnit.unit)) = .ok () := rfl
  refine bind_except_ok hGE ?_
  have hTE : (forIn (m := Except String) target.tableExports PUnit.unit fun p _ => do
      if (target.tableDecl? p.2).isNone then throw "unknown table"
      pure (.yield PUnit.unit)) = .ok () := rfl
  refine bind_except_ok hTE ?_
  refine bind_except_ok hMemExpOk ?_
  have hTagE : (forIn (m := Except String) target.tagExports PUnit.unit fun p _ => do
      if target.tags[p.2]?.isNone then throw "unknown tag"
      pure (.yield PUnit.unit)) = .ok () := rfl
  refine bind_except_ok hTagE ?_
  simp only [hNodup, ↓reduceDIte]
  rfl

private theorem globalDecls_getElem?_spec {m : Fir.Wasm.Module}
    (checked : Fir.Wasm.validateModule m = .ok ()) {idx : Nat} {k : Fir.Wasm.AbiKind}
    (hAt : m.globalKinds[idx]? = some k) :
    ∃ gd, (globalDecls m)[idx]? = some gd ∧
      gd.isMut = true ∧ gd.declaredType = none ∧ gd.sourceInit = none ∧
      gd.initExpr = [] ∧ gd.valueType = abiKind k := by
  have hInit := globals_init_type_of_validateModule checked
  simp only [Module.globalKinds, Array.getElem?_append] at hAt
  by_cases hLt : idx < m.cacheGlobalKinds.size
  · simp only [hLt, ↓reduceIte] at hAt
    have hAtL : m.cacheGlobalKinds.toList[idx]? = some k := by simpa using hAt
    have hGAt : (globalDecls m)[idx]? = some { init := zeroValue k } := by
      unfold globalDecls
      rw [List.getElem?_append_left (by simp [hLt]), List.getElem?_map, hAtL]
      rfl
    refine ⟨{ init := zeroValue k }, hGAt, rfl, rfl, rfl, rfl, ?_⟩
    cases k <;> rfl
  · simp only [hLt, ↓reduceIte, Array.getElem?_map] at hAt
    cases hG : m.globals[idx - m.cacheGlobalKinds.size]? with
    | none => simp [hG] at hAt
    | some g =>
        simp only [hG, Option.map_some, Option.some.injEq] at hAt
        subst hAt
        have hGL : m.globals.toList[idx - m.cacheGlobalKinds.size]? = some g := by simpa using hG
        have hGAt : (globalDecls m)[idx]? = some { init := globalValue g.init } := by
          unfold globalDecls
          rw [List.getElem?_append_right (by simp; omega)]
          simp only [List.length_map, Array.length_toList, List.getElem?_map, hGL]
          rfl
        refine ⟨{ init := globalValue g.init }, hGAt, rfl, rfl, rfl, rfl, ?_⟩
        have hMem : g ∈ m.globals.toList := List.mem_of_getElem? hGL
        have hTyEq := hInit g hMem
        unfold Wasm.GlobalDecl.valueType
        simp only [Option.getD_none]
        cases hGI : g.init <;> simp [globalValue, Wasm.Value.toValueType, abiKind] <;>
          simp [hGI, GlobalInit.valueType] at hTyEq <;> rw [hTyEq] <;> rfl

private theorem globalDecls_fields {m : Fir.Wasm.Module} {g : Wasm.GlobalDecl}
    (hg : g ∈ globalDecls m) :
    g.sourceInit = none ∧ g.initExpr = [] ∧ g.declaredType = none ∧ g.isMut = true ∧
    isNumeric g.init.toValueType ∧
    (∀ fnIdx, g.init ≠ .funcref (some fnIdx)) := by
  unfold globalDecls at hg
  rcases List.mem_append.mp hg with hC | hG
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
    cases k <;> simp [zeroValue, abiKind, FirTalos.valueType, AbiKind.valueType,
      Wasm.Value.toValueType, isNumeric]
  · obtain ⟨gl, _, rfl⟩ := List.mem_map.mp hG
    cases gl.init <;> simp [globalValue, Wasm.Value.toValueType, isNumeric]

/-! ### Step 2: `checkInstrImmediates` for every adapted instruction -/

private theorem findFVar?_lt {α : Type} :
    ∀ (xs : List (FVarId × α)) (x : FVarId) (idx : Nat),
      findFVar? xs x = some idx → idx < xs.length
  | [], _, _, h => by simp [findFVar?] at h
  | (c, _) :: rest, x, idx, h => by
      simp only [findFVar?] at h
      split at h
      · cases h; simp
      · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        have := findFVar?_lt rest x k hk
        simp; omega

private theorem findFVar?_getElem? :
    ∀ (xs : LocalKinds) (x : FVarId) (idx : Nat),
      findFVar? xs x = some idx →
      ∃ y, xs[idx]? = some y ∧ y.1.name = x.name ∧ findLocalKind? xs x = some y.2
  | [], _, _, h => by simp [findFVar?] at h
  | (c, k) :: rest, x, idx, h => by
      simp only [findFVar?, findLocalKind?] at h ⊢
      split at h
      · next hEq =>
          cases h
          exact ⟨(c, k), rfl, beq_iff_eq.mp hEq, by simp [hEq]⟩
      · next hNe =>
          obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
          have hFalse : (c.name == x.name) = false := by
            cases hB : (c.name == x.name)
            · rfl
            · exact False.elim (hNe hB)
          simp only [hFalse, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ]
          exact findFVar?_getElem? rest x n hn

private theorem callIndex?_funcSig? {m : Fir.Wasm.Module} {spell : Name → String}
    {rows : List Wasm.Function}
    (checked : Fir.Wasm.validateModule m = .ok ())
    (hRows : m.functions.toList.mapM (FirTalos.function m) = .ok rows)
    {t : Fir.Wasm.CallTarget} {idx : Nat}
    (hCall : callIndex? m t = some idx) :
    ∃ sig, m.callSignature? t = some sig ∧
      (adaptedModuleOf m spell rows).funcSig? idx =
        some { params := sig.params.toList.map abiKind
               results := sig.results.toList.map abiKind } := by
  cases t with
  | runtime op =>
      simp only [callIndex?, findImportTarget?] at hCall
      obtain ⟨hLt, hPred, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hCall
      have hOp : m.imports[idx].operation? = some op := beq_iff_eq.mp hPred
      have hSigEq := import_runtime_sig_of_validateModule checked
        (Array.mem_toList_iff.mpr (Array.getElem_mem hLt)) hOp
      have hKey : m.imports[idx].key = .runtime op := by
        cases hK : m.imports[idx].key with
        | runtime r => simp [Fir.Wasm.Import.operation?, hK] at hOp; subst hOp; rfl
        | external _ => simp [Fir.Wasm.Import.operation?, hK] at hOp
      have hAny : m.imports.any (·.key == .runtime op) = true :=
        Array.any_eq_true'.mpr ⟨m.imports[idx], Array.getElem_mem hLt, by simp [hKey]⟩
      refine ⟨op.signature, by simp [Fir.Wasm.Module.callSignature?, hAny], ?_⟩
      rw [funcSig?_of_import (Array.getElem?_eq_getElem hLt), hSigEq]
  | declaration name =>
      simp only [callIndex?] at hCall
      cases hImp : findImportTarget? m (.declaration name) with
      | some i =>
          simp only [hImp] at hCall
          have hIdxEq : i = idx := Option.some.inj hCall
          subst hIdxEq
          obtain ⟨hLt, hPred, hEarlier⟩ := Array.findIdx?_eq_some_iff_getElem.mp hImp
          have hFind : m.imports.find? (·.declaration? == some name) = some m.imports[i] := by
            rw [Array.find?_eq_some_iff_getElem]
            refine ⟨hPred, i, hLt, rfl, ?_⟩
            intro j hj
            have hF := hEarlier j hj
            simpa using hF
          refine ⟨m.imports[i].signature,
            by simp [Fir.Wasm.Module.callSignature?, hFind],
            funcSig?_of_import (Array.getElem?_eq_getElem hLt)⟩
      | none =>
          simp only [hImp, findFunctionTarget?] at hCall
          obtain ⟨j, hJ, rfl⟩ := Option.map_eq_some_iff.mp hCall
          obtain ⟨hLt, hPred, hEarlier⟩ := Array.findIdx?_eq_some_iff_getElem.mp hJ
          have hNoImp : m.imports.find? (·.declaration? == some name) = none := by
            rw [Array.find?_eq_none]
            intro imp hMem
            have hNotAny : m.imports.any (fun r => r.declaration? == some name) = false := by
              cases hA : m.imports.any (fun r => r.declaration? == some name) with
              | false => rfl
              | true =>
                  have hSome : (m.imports.findIdx? (fun r => r.declaration? == some name)).isSome = true := by
                    simpa [Array.findIdx?_isSome] using hA
                  unfold findImportTarget? at hImp
                  simp [hImp] at hSome
            have hF := (Array.any_eq_false'.mp hNotAny) imp hMem
            simpa using hF
          have hFindFn : m.functions.find? (·.name == name) = some m.functions[j] := by
            rw [Array.find?_eq_some_iff_getElem]
            refine ⟨hPred, j, hLt, rfl, ?_⟩
            intro k hk
            simpa using hEarlier k hk
          refine ⟨m.functions[j].signature,
            by simp [Fir.Wasm.Module.callSignature?, hNoImp, hFindFn], ?_⟩
          rw [funcSig?_of_function hRows (Array.getElem?_eq_getElem hLt)]
          simp [Fir.Wasm.Function.signature]

private theorem list_attach_flatMap {α β : Type} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun x => f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      exact congrArg (f a ++ ·) ih

private theorem allInstrs_eq_flatMap (p : Wasm.Program) :
    Wasm.Program.allInstrs p =
      p.flatMap fun i => i :: match i with
        | .block _ _ body _ _ | .loop _ _ body _ _ => Wasm.Program.allInstrs body
        | .iff _ _ thn els _ _ => Wasm.Program.allInstrs thn ++ Wasm.Program.allInstrs els
        | .tryTable _ _ _ body _ _ => Wasm.Program.allInstrs body
        | _ => [] := by
  unfold Wasm.Program.allInstrs
  rw [← list_attach_flatMap p]
  congr 1
  funext x
  rcases x with ⟨i, hi⟩
  dsimp only
  cases i <;> (try rfl)
  all_goals
    congr 1
    conv_lhs => unfold Wasm.Program.allInstrs

private theorem allInstrs_append (p q : Wasm.Program) :
    Wasm.Program.allInstrs (p ++ q) = Wasm.Program.allInstrs p ++ Wasm.Program.allInstrs q := by
  rw [allInstrs_eq_flatMap, allInstrs_eq_flatMap, allInstrs_eq_flatMap, List.flatMap_append]

private theorem allInstrs_cons (i : Wasm.Instruction) (rest : Wasm.Program) :
    Wasm.Program.allInstrs (i :: rest) =
      (i :: match i with
        | .block _ _ body _ _ | .loop _ _ body _ _ => Wasm.Program.allInstrs body
        | .iff _ _ thn els _ _ => Wasm.Program.allInstrs thn ++ Wasm.Program.allInstrs els
        | .tryTable _ _ _ body _ _ => Wasm.Program.allInstrs body
        | _ => []) ++ Wasm.Program.allInstrs rest := by
  rw [allInstrs_eq_flatMap, List.flatMap_cons, ← allInstrs_eq_flatMap]

private theorem checkInstrImmediates_unreachable (target : Wasm.Module) (lc : Nat) :
    checkInstrImmediates target lc .unreachable = .ok () := by
  simp [checkInstrImmediates, Wasm.Instruction.gcTypeRefs, Wasm.Instruction.checkBulkMemoryRefs,
    Wasm.Instruction.isScalarMemoryAccess, Wasm.Instruction.isSimdMemoryAccess,
    Wasm.Instruction.checkTableSegmentRefs, Wasm.Instruction.checkGlobalRefs,
    Wasm.Instruction.checkLocalRefs, Wasm.Instruction.checkFunctionRefs,
    Wasm.Instruction.checkSimdImmediates, Wasm.Instruction.checkSelectAnnotation,
      Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
      Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
      Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes,
    forIn, bind, Except.bind, pure, Except.pure]

set_option maxHeartbeats 1500000 in
private theorem checkInstrImmediates_of_instructions
    {m : Fir.Wasm.Module} {spell : Name → String} {rows : List Wasm.Function}
    (checked : Fir.Wasm.validateModule m = .ok ())
    (hRows : m.functions.toList.mapM (FirTalos.function m) = .ok rows)
    {fn : Fir.Wasm.Function} {ts : List LabelTarget} {ls : LabelContext}
    {stk? : Option OperandStack} {flow : Flow}
    {body : List Fir.Wasm.Instruction} {prog : Wasm.Program}
    (hChk : checkInstructions { validationContext m.checkIndex m fn with labels := ts } stk? body = .ok flow)
    (hInst : FirTalos.instructions m fn ls body = .ok prog) :
    ∀ i ∈ prog.allInstrs,
      checkInstrImmediates (adaptedModuleOf m spell rows) (fn.params.size + fn.locals.size) i = .ok () := by
  let target := adaptedModuleOf m spell rows
  let lc := fn.params.size + fn.locals.size
  cases hBody : body with
  | nil =>
      rw [hBody, FirTalos.instructions] at hInst
      cases hInst
      intro i hi; simp [Wasm.Program.allInstrs] at hi
  | cons inst rest =>
      rw [hBody, checkInstructions_cons] at hChk
      obtain ⟨f1, hOne, hNext⟩ := bind_success hChk
      obtain ⟨f2, hTail, _⟩ := bind_success hNext
      rw [hBody, FirTalos.instructions] at hInst
      obtain ⟨wi, hWi, hInst2⟩ := bind_success hInst
      obtain ⟨wrest, hWrest, hEq⟩ := bind_success hInst2
      cases hEq
      have ihRest := checkInstrImmediates_of_instructions (spell := spell) checked hRows hTail hWrest
      intro i hi
      rw [allInstrs_cons, List.mem_append] at hi
      rcases hi with hHead | hInRest
      · cases inst
        case block lbl b =>
            simp only [FirTalos.instruction] at hWi
            obtain ⟨wb, hWb, hWiEq⟩ := bind_success hWi
            cases hWiEq
            simp only [checkInstruction] at hOne
            obtain ⟨_, hSub, _⟩ := bind_success hOne
            rcases List.mem_cons.mp hHead with rfl | hSubMem
            · simp [checkInstrImmediates, Wasm.Instruction.gcTypeRefs,
                Wasm.Instruction.checkBulkMemoryRefs, Wasm.Instruction.isScalarMemoryAccess,
                Wasm.Instruction.isSimdMemoryAccess, Wasm.Instruction.checkTableSegmentRefs,
                Wasm.Instruction.checkGlobalRefs, Wasm.Instruction.checkLocalRefs,
                Wasm.Instruction.checkFunctionRefs, Wasm.Instruction.checkSimdImmediates,
                Wasm.Instruction.checkSelectAnnotation,
      Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
      Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
      Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes, forIn, bind, Except.bind, pure, Except.pure]
            · exact checkInstrImmediates_of_instructions (spell := spell) checked hRows hSub hWb i hSubMem
        case loop lbl b =>
            simp only [FirTalos.instruction] at hWi
            obtain ⟨wb, hWb, hWiEq⟩ := bind_success hWi
            cases hWiEq
            simp only [checkInstruction] at hOne
            obtain ⟨_, hSub, _⟩ := bind_success hOne
            rcases List.mem_cons.mp hHead with rfl | hSubMem
            · simp [checkInstrImmediates, Wasm.Instruction.gcTypeRefs,
                Wasm.Instruction.checkBulkMemoryRefs, Wasm.Instruction.isScalarMemoryAccess,
                Wasm.Instruction.isSimdMemoryAccess, Wasm.Instruction.checkTableSegmentRefs,
                Wasm.Instruction.checkGlobalRefs, Wasm.Instruction.checkLocalRefs,
                Wasm.Instruction.checkFunctionRefs, Wasm.Instruction.checkSimdImmediates,
                Wasm.Instruction.checkSelectAnnotation,
      Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
      Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
      Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes, forIn, bind, Except.bind, pure, Except.pure]
            · exact checkInstrImmediates_of_instructions (spell := spell) checked hRows hSub hWb i hSubMem
        case ifElse thn els =>
            simp only [FirTalos.instruction] at hWi
            obtain ⟨wt, hWt, hWi1⟩ := bind_success hWi
            obtain ⟨we, hWe, hWiEq⟩ := bind_success hWi1
            cases hWiEq
            simp only [checkInstruction] at hOne
            obtain ⟨_, _, hOne1⟩ := bind_success hOne
            obtain ⟨_, hThn, hOne2⟩ := bind_success hOne1
            obtain ⟨_, hEls, _⟩ := bind_success hOne2
            rcases List.mem_cons.mp hHead with rfl | hSubMem
            · simp [checkInstrImmediates, Wasm.Instruction.gcTypeRefs,
                Wasm.Instruction.checkBulkMemoryRefs, Wasm.Instruction.isScalarMemoryAccess,
                Wasm.Instruction.isSimdMemoryAccess, Wasm.Instruction.checkTableSegmentRefs,
                Wasm.Instruction.checkGlobalRefs, Wasm.Instruction.checkLocalRefs,
                Wasm.Instruction.checkFunctionRefs, Wasm.Instruction.checkSimdImmediates,
                Wasm.Instruction.checkSelectAnnotation,
      Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
      Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
      Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes, forIn, bind, Except.bind, pure, Except.pure]
            · rcases List.mem_append.mp hSubMem with hInT | hInE
              · exact checkInstrImmediates_of_instructions (spell := spell) checked hRows hThn hWt i hInT
              · exact checkInstrImmediates_of_instructions (spell := spell) checked hRows hEls hWe i hInE
        case localGet x | localGetObject x | localSet x =>
            simp only [FirTalos.instruction] at hWi
            cases hFV : findFVar? (fn.params.toList ++ fn.locals.toList) x with
            | none => simp [hFV, throw, throwThe, MonadExceptOf.throw] at hWi
            | some idx =>
                simp only [hFV, pure, Except.pure, Except.ok.injEq] at hWi
                subst hWi
                rcases List.mem_cons.mp hHead with rfl | hEmpty
                · have hLt : idx < fn.params.size + fn.locals.size := by
                    have h := findFVar?_lt _ _ _ hFV
                    simpa using h
                  have hNotGe : ¬ idx ≥ fn.params.size + fn.locals.size := by omega
                  simp [checkInstrImmediates, Wasm.Instruction.gcTypeRefs,
                    Wasm.Instruction.checkBulkMemoryRefs, Wasm.Instruction.isScalarMemoryAccess,
                    Wasm.Instruction.isSimdMemoryAccess, Wasm.Instruction.checkTableSegmentRefs,
                    Wasm.Instruction.checkGlobalRefs, Wasm.Instruction.checkLocalRefs,
                    Wasm.Instruction.checkFunctionRefs, Wasm.Instruction.checkSimdImmediates,
                    Wasm.Instruction.checkSelectAnnotation,
      Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
      Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
      Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes, hNotGe, forIn, bind, Except.bind,
                    pure, Except.pure]
                · cases hEmpty
        case globalGet idx k | globalSet idx k =>
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hWi
            subst hWi
            rcases List.mem_cons.mp hHead with rfl | hEmpty
            · simp only [checkInstruction, CheckContext.globalKinds, validationContext,
                Module.checkIndex] at hOne
              cases hGK : m.globalKinds[idx]? with
              | none => simp [hGK, throw, throwThe, MonadExceptOf.throw] at hOne
              | some gk =>
                  obtain ⟨gd, hGd, hMut, _⟩ := globalDecls_getElem?_spec checked hGK
                  simp [checkInstrImmediates, adaptedModuleOf, Wasm.Instruction.gcTypeRefs,
                    Wasm.Instruction.checkBulkMemoryRefs, Wasm.Instruction.isScalarMemoryAccess,
                    Wasm.Instruction.isSimdMemoryAccess, Wasm.Instruction.checkTableSegmentRefs,
                    Wasm.Instruction.checkGlobalRefs, Wasm.Instruction.checkLocalRefs,
                    Wasm.Instruction.checkFunctionRefs, Wasm.Instruction.checkSimdImmediates,
                    Wasm.Instruction.checkSelectAnnotation,
      Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
      Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
      Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes, hGd, hMut, forIn, bind, Except.bind,
                    pure, Except.pure]
            · cases hEmpty
        case call t =>
            simp only [FirTalos.instruction] at hWi
            cases hCI : callIndex? m t with
            | none => simp [hCI, throw, throwThe, MonadExceptOf.throw] at hWi
            | some idx =>
                simp only [hCI, pure, Except.pure, Except.ok.injEq] at hWi
                subst hWi
                rcases List.mem_cons.mp hHead with rfl | hEmpty
                · obtain ⟨sig, _, hSig⟩ := callIndex?_funcSig? (spell := spell) checked hRows hCI
                  simp [checkInstrImmediates, hSig, Wasm.Instruction.gcTypeRefs,
                    Wasm.Instruction.checkBulkMemoryRefs, Wasm.Instruction.isScalarMemoryAccess,
                    Wasm.Instruction.isSimdMemoryAccess, Wasm.Instruction.checkTableSegmentRefs,
                    Wasm.Instruction.checkGlobalRefs, Wasm.Instruction.checkLocalRefs,
                    Wasm.Instruction.checkFunctionRefs, Wasm.Instruction.checkSimdImmediates,
                    Wasm.Instruction.checkSelectAnnotation,
      Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
      Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
      Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes, forIn, bind, Except.bind, pure, Except.pure]
                · cases hEmpty
        case br lbl =>
            simp only [FirTalos.instruction] at hWi
            cases hFL : findLabel? ls lbl with
            | none => simp [hFL, throw, throwThe, MonadExceptOf.throw] at hWi
            | some d =>
                simp only [hFL, pure, Except.pure, Except.ok.injEq] at hWi
                subst hWi
                rcases List.mem_cons.mp hHead with rfl | hEmpty
                · simp [checkInstrImmediates, Wasm.Instruction.gcTypeRefs,
                    Wasm.Instruction.checkBulkMemoryRefs, Wasm.Instruction.isScalarMemoryAccess,
                    Wasm.Instruction.isSimdMemoryAccess, Wasm.Instruction.checkTableSegmentRefs,
                    Wasm.Instruction.checkGlobalRefs, Wasm.Instruction.checkLocalRefs,
                    Wasm.Instruction.checkFunctionRefs, Wasm.Instruction.checkSimdImmediates,
                    Wasm.Instruction.checkSelectAnnotation,
      Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
      Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
      Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes, forIn, bind, Except.bind, pure, Except.pure]
                · cases hEmpty
        case i32Load _ _ | i32Load8S _ _ | i32Load8U _ _ | i32Load16S _ _ | i32Load16U _ _
           | i64Load _ _ | i64Load8S _ _ | i64Load8U _ _ | i64Load16S _ _ | i64Load16U _ _
           | i64Load32S _ _ | i64Load32U _ _ | f32Load _ | f64Load _
           | i32Store8 _ _ | i32Store16 _ _ | i32Store _ _
           | i64Store _ _ | i64Store8 _ _ | i64Store16 _ _ | i64Store32 _ _
           | f32Store _ | f64Store _ | memorySize | memoryGrow =>
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hWi
            subst hWi
            rcases List.mem_cons.mp hHead with rfl | hEmpty
            · have hMemSome : m.memory.isSome = true := by
                cases hM : m.memory with
                | some _ => rfl
                | none =>
                    simp [checkInstruction, checkLoadPhysical, checkStorePhysical,
                      validationContext, hM, throw, throwThe, MonadExceptOf.throw,
                      bind, Except.bind] at hOne
                    first | done | (split at hOne <;> simp_all)
              cases hM : m.memory with
              | none => simp [hM] at hMemSome
              | some mem =>
                  simp [checkInstrImmediates, adaptedModuleOf, Wasm.Module.memoryDecl?, hM,
                    Wasm.Instruction.gcTypeRefs, Wasm.Instruction.checkBulkMemoryRefs,
                    Wasm.Instruction.isScalarMemoryAccess, Wasm.Instruction.isSimdMemoryAccess,
                    Wasm.Instruction.checkTableSegmentRefs, Wasm.Instruction.checkGlobalRefs,
                    Wasm.Instruction.checkLocalRefs, Wasm.Instruction.checkFunctionRefs,
                    Wasm.Instruction.checkSimdImmediates, Wasm.Instruction.checkSelectAnnotation,
      Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
      Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
      Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes,
                    forIn, bind, Except.bind, pure, Except.pure]
            · cases hEmpty
        all_goals
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hWi
            subst hWi
            rcases List.mem_cons.mp hHead with rfl | hEmpty
            · simp [checkInstrImmediates, Wasm.Instruction.gcTypeRefs,
                Wasm.Instruction.checkBulkMemoryRefs, Wasm.Instruction.isScalarMemoryAccess,
                Wasm.Instruction.isSimdMemoryAccess, Wasm.Instruction.checkTableSegmentRefs,
                Wasm.Instruction.checkGlobalRefs, Wasm.Instruction.checkLocalRefs,
                Wasm.Instruction.checkFunctionRefs, Wasm.Instruction.checkSimdImmediates,
                Wasm.Instruction.checkSelectAnnotation,
      Wasm.Instruction.valueTypeRefs, Wasm.Module.checkValueTypeRefs,
      Wasm.Instruction.scalarMemorySig, Wasm.Instruction.simdMemorySig,
      Wasm.Instruction.checkIndirectCallTable, Wasm.Instruction.checkElementTypes, forIn, bind, Except.bind, pure, Except.pure]
            · cases hEmpty
      · exact ihRest i hInRest
termination_by sizeOf body
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals omega

/-! ### Value types and default values -/

private theorem checkValueTypeRef_of_numeric (target : Wasm.Module) {t : Wasm.ValueType}
    (hNum : isNumeric t) : target.checkValueTypeRef t = .ok () := by
  rcases hNum with rfl | rfl | rfl | rfl <;> rfl

private theorem checkValueTypeRefs_of_numeric (target : Wasm.Module) {ts : List Wasm.ValueType}
    (hNum : ∀ t ∈ ts, isNumeric t) : target.checkValueTypeRefs ts = .ok () := by
  unfold Wasm.Module.checkValueTypeRefs
  exact bind_except_ok ((forIn_list_except_ok_iff ts _).mpr fun t ht =>
    checkValueTypeRef_of_numeric target (hNum t ht)) rfl

private theorem abiKinds_numeric {α : Type} (xs : List α) (kind : α → Fir.Wasm.AbiKind) :
    ∀ t ∈ xs.map (fun x => abiKind (kind x)), isNumeric t := by
  intro t ht
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
  exact abiKind_isNumeric _

private theorem allInstrs_empty : Wasm.Program.allInstrs [] = [] := by
  simp [Wasm.Program.allInstrs]

/-- The adapter emits no garbage-collected default constructor. -/
private theorem checkDefaultInit_of_instructions (target : Wasm.Module)
    {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {ls : LabelContext}
    {body : List Fir.Wasm.Instruction} {prog : Wasm.Program}
    (hInst : FirTalos.instructions m fn ls body = .ok prog) :
    ∀ i ∈ prog.allInstrs, i.checkDefaultInit target = .ok () := by
  cases hBody : body with
  | nil =>
      rw [hBody, FirTalos.instructions] at hInst
      cases hInst
      intro i hi; simp [Wasm.Program.allInstrs] at hi
  | cons inst rest =>
      rw [hBody, FirTalos.instructions] at hInst
      obtain ⟨wi, hWi, hInst2⟩ := bind_success hInst
      obtain ⟨wrest, hWrest, hEq⟩ := bind_success hInst2
      cases hEq
      have ihRest := checkDefaultInit_of_instructions target hWrest
      intro i hi
      rw [allInstrs_cons, List.mem_append] at hi
      rcases hi with hHead | hInRest
      · cases inst
        case block lbl b | loop lbl b =>
            simp only [FirTalos.instruction] at hWi
            obtain ⟨wb, hWb, hWiEq⟩ := bind_success hWi
            cases hWiEq
            rcases List.mem_cons.mp hHead with rfl | hSub
            · rfl
            · exact checkDefaultInit_of_instructions target hWb i hSub
        case ifElse thn els =>
            simp only [FirTalos.instruction] at hWi
            obtain ⟨wt, hWt, hWi1⟩ := bind_success hWi
            obtain ⟨we, hWe, hWiEq⟩ := bind_success hWi1
            cases hWiEq
            rcases List.mem_cons.mp hHead with rfl | hSub
            · rfl
            · rcases List.mem_append.mp hSub with hInT | hInE
              · exact checkDefaultInit_of_instructions target hWt i hInT
              · exact checkDefaultInit_of_instructions target hWe i hInE
        case localGet x | localGetObject x | localSet x =>
            simp only [FirTalos.instruction] at hWi
            cases hFV : findFVar? (fn.params.toList ++ fn.locals.toList) x with
            | none => simp [hFV, throw, throwThe, MonadExceptOf.throw] at hWi
            | some idx =>
                simp only [hFV, pure, Except.pure, Except.ok.injEq] at hWi
                subst hWi
                rcases List.mem_cons.mp hHead with rfl | hEmpty
                · rfl
                · cases hEmpty
        case call t =>
            simp only [FirTalos.instruction] at hWi
            cases hCI : callIndex? m t with
            | none => simp [hCI, throw, throwThe, MonadExceptOf.throw] at hWi
            | some idx =>
                simp only [hCI, pure, Except.pure, Except.ok.injEq] at hWi
                subst hWi
                rcases List.mem_cons.mp hHead with rfl | hEmpty
                · rfl
                · cases hEmpty
        case br lbl =>
            simp only [FirTalos.instruction] at hWi
            cases hFL : findLabel? ls lbl with
            | none => simp [hFL, throw, throwThe, MonadExceptOf.throw] at hWi
            | some d =>
                simp only [hFL, pure, Except.pure, Except.ok.injEq] at hWi
                subst hWi
                rcases List.mem_cons.mp hHead with rfl | hEmpty
                · rfl
                · cases hEmpty
        all_goals
            simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hWi
            subst hWi
            rcases List.mem_cons.mp hHead with rfl | hEmpty
            · rfl
            · cases hEmpty
      · exact ihRest i hInRest
termination_by sizeOf body
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals omega

private theorem functionTerminal_cases (m : Fir.Wasm.Module) (fn : Fir.Wasm.Function) :
    functionTerminal m fn = [] ∨ functionTerminal m fn = [.unreachable] := by
  unfold functionTerminal
  dsimp only
  cases hCheck : checkInstructions _ (some []) fn.body with
  | error _ => exact Or.inl rfl
  | ok fl =>
      dsimp only
      cases fl.fallthrough.isNone
      · simp
      · simp only [↓reduceIte]
        cases fn.body.getLast? with
        | none => exact Or.inr rfl
        | some last => cases last <;> simp

/-! ### Step 4b: `Wasm.Module.checkFuncStraight` from `StrictBody` -/

private theorem applySig_exact (target : Wasm.Module) (state : Wasm.CheckState)
    (pre ins outs : List Wasm.ValueType)
    (hInsNum : ∀ t ∈ ins, isNumeric t)
    (hStack : state.stack = (pre ++ ins).reverse.map some) :
    state.applySig target (ins.reverse, outs) =
      .ok { state with stack := (pre ++ outs).reverse.map some } := by
  unfold Wasm.CheckState.applySig
  have hLoop : ∀ (xs : List Wasm.ValueType) (st : Wasm.CheckState) (rem : List Wasm.CheckedType),
      (∀ t ∈ xs, isNumeric t) →
      st.stack = xs.map some ++ rem →
      forIn (m := Except String) xs st (fun expected c => do
        let c' ← c.popExpected target expected
        pure (.yield c')) = .ok { st with stack := rem } := by
    intro xs
    induction xs with
    | nil =>
        intro st rem _ hS
        simp only [List.map_nil, List.nil_append] at hS
        cases st; simp only at hS; subst hS; rfl
    | cons x rest ih =>
        intro st rem hN hS
        rw [forIn_list_cons]
        have hPop : st.popExpected target x = .ok { st with stack := rest.map some ++ rem } := by
          unfold Wasm.CheckState.popExpected
          rw [hS]
          simp [Wasm.checkedCompat, vtCompat_refl_of_isNumeric target (hN x (List.mem_cons_self ..))]
        rw [hPop]
        simp only [bind, Except.bind, pure, Except.pure]
        exact ih { st with stack := rest.map some ++ rem } rem
          (fun t ht => hN t (List.mem_cons_of_mem _ ht)) rfl
  have hS' : state.stack = ins.reverse.map some ++ pre.reverse.map some := by
    rw [hStack, List.reverse_append, List.map_append]
  dsimp only
  rw [hLoop ins.reverse state (pre.reverse.map some)
    (fun t ht => hInsNum t (List.mem_reverse.mp ht)) hS']
  simp only [bind, Except.bind, pure, Except.pure, List.reverse_append, List.map_append]

private theorem all_isNumeric_of_all {xs : List Wasm.ValueType}
    (h : xs.all (fun t => t == .i32 || t == .i64 || t == .f32 || t == .f64) = true) :
    ∀ t ∈ xs, isNumeric t := by
  intro t ht
  have hb := List.all_eq_true.mp h t ht
  cases t <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))
    | cases hb

private theorem physSig?_inputs_numeric {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {inst : Fir.Wasm.Instruction} {ins outs : List Wasm.ValueType}
    (hSig : physSig? m fn inst = some (ins, outs)) :
    (∀ t ∈ ins, isNumeric t) ∧ (∀ t ∈ outs, isNumeric t) := by
  cases inst
  case block _ _ | loop _ _ | ifElse _ _ | br _ | ret | unreachable =>
    simp [physSig?] at hSig
  case localGet x | localGetObject x | localSet x | globalGet idx k | globalSet idx k | call t =>
    simp only [physSig?] at hSig
    obtain ⟨x, _, hEq⟩ := Option.map_eq_some_iff.mp hSig
    cases hEq
    constructor <;> intro t ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ht
    all_goals
      first
      | (rcases ht with rfl; exact abiKind_isNumeric _)
      | (obtain ⟨k, _, rfl⟩ := ht; exact abiKind_isNumeric _)
  all_goals
    simp only [physSig?] at hSig
    try (split at hSig <;> cases hSig)
    try cases hSig
    exact ⟨all_isNumeric_of_all rfl, all_isNumeric_of_all rfl⟩

set_option maxHeartbeats 1500000 in
private theorem checkTypes_flat_step
    {m : Fir.Wasm.Module} {spell : Name → String} {rows : List Wasm.Function}
    (checked : Fir.Wasm.validateModule m = .ok ())
    (hRows : m.functions.toList.mapM (FirTalos.function m) = .ok rows)
    {fn : Fir.Wasm.Function} {ls : LabelContext}
    {inst : Fir.Wasm.Instruction} {wi : Wasm.Instruction}
    {pre ins outs : List Wasm.ValueType}
    (hSig : physSig? m fn inst = some (ins, outs))
    (hWi : FirTalos.instruction m fn ls inst = .ok wi)
    (results : List Wasm.ValueType) (labels : List Wasm.LabelType)
    (rest : Wasm.Program) (state : Wasm.CheckState)
    (hStack : state.stack = (pre ++ ins).reverse.map some) :
    ∃ next,
      Wasm.Program.checkTypes (adaptedModuleOf m spell rows)
        (fn.params.toList.map (abiKind ∘ Prod.snd) ++ fn.locals.toList.map (abiKind ∘ Prod.snd))
        results labels (wi :: rest) state =
      Wasm.Program.checkTypes (adaptedModuleOf m spell rows)
        (fn.params.toList.map (abiKind ∘ Prod.snd) ++ fn.locals.toList.map (abiKind ∘ Prod.snd))
        results labels rest next ∧
      next.stack = (pre ++ outs).reverse.map some ∧
      next.unreachable = state.unreachable := by
  let target := adaptedModuleOf m spell rows
  let locals := fn.params.toList.map (abiKind ∘ Prod.snd) ++ fn.locals.toList.map (abiKind ∘ Prod.snd)
  have hInsNum := (physSig?_inputs_numeric hSig).1
  have hApply := applySig_exact target state pre ins outs hInsNum hStack
  have hFromStraight :
      wi.straightSig target locals = some (ins.reverse, outs) →
      (match wi with
        | .nop | .unreachable | .drop | .select _ | .refIsNull | .refAsNonNull
        | .brOnNull _ | .brOnNonNull _ | .tryTable .. | .block .. | .loop .. | .iff ..
        | .br _ | .br_if _ | .brTable .. | .ret | .throwI _ | .throwRef
        | .returnCall _ | .returnCallIndirect .. | .returnCallRef _
        | .localGet _ | .localSet _ | .localTee _ | .gc _ => False
        | _ => True) →
      ∃ next,
        Wasm.Program.checkTypes target locals results labels (wi :: rest) state =
          Wasm.Program.checkTypes target locals results labels rest next ∧
        next.stack = (pre ++ outs).reverse.map some ∧
        next.unreachable = state.unreachable := by
    intro hSS hOrd
    refine ⟨{ state with stack := (pre ++ outs).reverse.map some }, ?_, rfl, rfl⟩
    conv_lhs => rw [Wasm.Program.checkTypes.eq_def]
    dsimp only
    cases wi <;> simp at hOrd
    all_goals
      simp only [hSS, hApply, Functor.map, Except.map, bind, Except.bind]
  cases inst
  case block _ _ | loop _ _ | ifElse _ _ | br _ | ret | unreachable =>
      simp [physSig?] at hSig
  case localGet x | localGetObject x =>
      simp only [physSig?] at hSig
      obtain ⟨k, hLK, hEq⟩ := Option.map_eq_some_iff.mp hSig
      cases hEq
      simp only [FirTalos.instruction] at hWi
      cases hFV : findFVar? (fn.params.toList ++ fn.locals.toList) x with
      | none => simp [hFV, throw, throwThe, MonadExceptOf.throw] at hWi
      | some idx =>
          simp only [hFV, pure, Except.pure, Except.ok.injEq] at hWi
          subst hWi
          obtain ⟨y, hyAt, _, hyLK⟩ := findFVar?_getElem? _ _ _ hFV
          have hkEq : y.2 = k := Option.some.inj (hyLK.symm.trans hLK)
          have hLocAt : (fn.params.toList.map (abiKind ∘ Prod.snd) ++
              fn.locals.toList.map (abiKind ∘ Prod.snd))[idx]? = some (abiKind k) := by
            have hMap : ((fn.params.toList ++ fn.locals.toList).map (abiKind ∘ Prod.snd))[idx]? =
                some (abiKind k) := by
              rw [List.getElem?_map, hyAt]; simp [hkEq]
            simpa [List.map_append] using hMap
          have hDef : (abiKind k).isDefaultable = true :=
            isDefaultable_of_isNumeric (abiKind_isNumeric k)
          refine ⟨{ state with stack := (pre ++ [abiKind k]).reverse.map some }, ?_, rfl, rfl⟩
          conv_lhs => rw [Wasm.Program.checkTypes.eq_def]
          dsimp only
          simp only [target, List.reverse_nil] at hApply
          simp only [hLocAt, hDef, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            hApply, Functor.map, Except.map, bind, Except.bind]
  case localSet x =>
      simp only [physSig?] at hSig
      obtain ⟨k, hLK, hEq⟩ := Option.map_eq_some_iff.mp hSig
      cases hEq
      simp only [FirTalos.instruction] at hWi
      cases hFV : findFVar? (fn.params.toList ++ fn.locals.toList) x with
      | none => simp [hFV, throw, throwThe, MonadExceptOf.throw] at hWi
      | some idx =>
          simp only [hFV, pure, Except.pure, Except.ok.injEq] at hWi
          subst hWi
          obtain ⟨y, hyAt, _, hyLK⟩ := findFVar?_getElem? _ _ _ hFV
          have hkEq : y.2 = k := Option.some.inj (hyLK.symm.trans hLK)
          have hLocAt : (fn.params.toList.map (abiKind ∘ Prod.snd) ++
              fn.locals.toList.map (abiKind ∘ Prod.snd))[idx]? = some (abiKind k) := by
            have hMap : ((fn.params.toList ++ fn.locals.toList).map (abiKind ∘ Prod.snd))[idx]? =
                some (abiKind k) := by
              rw [List.getElem?_map, hyAt]; simp [hkEq]
            simpa [List.map_append] using hMap
          refine ⟨({ state with stack := (pre ++ []).reverse.map some }).initialize idx, ?_,
            by simp [Wasm.CheckState.initialize]; split <;> rfl,
            by simp [Wasm.CheckState.initialize]; split <;> rfl⟩
          conv_lhs => rw [Wasm.Program.checkTypes.eq_def]
          dsimp only
          simp only [target, List.reverse_singleton] at hApply
          simp only [hLocAt, hApply, bind, Except.bind, pure, Except.pure]
  case globalGet idx _ =>
      simp only [physSig?] at hSig
      obtain ⟨k, hGK, hEq⟩ := Option.map_eq_some_iff.mp hSig
      cases hEq
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hWi
      subst hWi
      obtain ⟨gd, hGd, _, _, _, _, hVT⟩ := globalDecls_getElem?_spec checked hGK
      exact hFromStraight (by simp [Wasm.Instruction.straightSig, target, adaptedModuleOf, hGd, hVT])
        trivial
  case globalSet idx _ =>
      simp only [physSig?] at hSig
      obtain ⟨k, hGK, hEq⟩ := Option.map_eq_some_iff.mp hSig
      cases hEq
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hWi
      subst hWi
      obtain ⟨gd, hGd, _, _, _, _, hVT⟩ := globalDecls_getElem?_spec checked hGK
      exact hFromStraight (by simp [Wasm.Instruction.straightSig, target, adaptedModuleOf, hGd, hVT])
        trivial
  case call t =>
      simp only [physSig?] at hSig
      obtain ⟨sig, hCS, hEq⟩ := Option.map_eq_some_iff.mp hSig
      cases hEq
      simp only [FirTalos.instruction] at hWi
      cases hCI : callIndex? m t with
      | none => simp [hCI, throw, throwThe, MonadExceptOf.throw] at hWi
      | some idx =>
          simp only [hCI, pure, Except.pure, Except.ok.injEq] at hWi
          subst hWi
          obtain ⟨sig', hCS', hFS⟩ := callIndex?_funcSig? (spell := spell) checked hRows hCI
          have hSigEq : sig' = sig := Option.some.inj (hCS'.symm.trans hCS)
          subst hSigEq
          exact hFromStraight (by simp [Wasm.Instruction.straightSig, target, hFS]) trivial
  case i32Load _ _ | i32Load8S _ _ | i32Load8U _ _ | i32Load16S _ _ | i32Load16U _ _
     | i64Load _ _ | i64Load8S _ _ | i64Load8U _ _ | i64Load16S _ _ | i64Load16U _ _
     | i64Load32S _ _ | i64Load32U _ _ | f32Load _ | f64Load _
     | i32Store8 _ _ | i32Store16 _ _ | i32Store _ _
     | i64Store _ _ | i64Store8 _ _ | i64Store16 _ _ | i64Store32 _ _
     | f32Store _ | f64Store _ | memorySize | memoryGrow =>
      simp only [physSig?] at hSig
      cases hM : m.memory with
      | none => simp [hM] at hSig
      | some mem =>
          simp only [hM, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hSig
          cases hSig
          simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hWi
          subst hWi
          exact hFromStraight (by
            simp [Wasm.Instruction.straightSig, Wasm.Instruction.scalarMemorySig,
              Wasm.MemDecl.addressType, target, adaptedModuleOf, hM]) trivial
  all_goals
      simp only [physSig?, Option.some.injEq] at hSig
      cases hSig
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hWi
      subst hWi
      exact hFromStraight (by simp [Wasm.Instruction.straightSig]) trivial

private theorem strictFlow_nil_inv {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ls : LabelContext} {s1 s2 : List Wasm.ValueType}
    (h : StrictFlow m fn ls s1 [] s2) : s1 = s2 := by
  cases h; rfl

private theorem checkTypes_nil (target : Wasm.Module)
    (locals results : List Wasm.ValueType) (labels : List Wasm.LabelType)
    (s : Wasm.CheckState) :
    Wasm.Program.checkTypes target locals results labels [] s = .ok (some s) := by
  rw [Wasm.Program.checkTypes.eq_def]; rfl

private theorem checkTypes_of_strictFlow
    {m : Fir.Wasm.Module} {spell : Name → String} {rows : List Wasm.Function}
    (checked : Fir.Wasm.validateModule m = .ok ())
    (hRows : m.functions.toList.mapM (FirTalos.function m) = .ok rows)
    {fn : Fir.Wasm.Function} {ls : LabelContext}
    {stk out : List Wasm.ValueType} {body : List Fir.Wasm.Instruction}
    (hFlow : StrictFlow m fn ls stk body out)
    {prog : Wasm.Program}
    (hInst : FirTalos.instructions m fn ls body = .ok prog)
    {labels : List Wasm.LabelType}
    (hLbls : ∀ lbl d, findLabel? ls lbl = some d → labels[d]? = some (0, some []))
    (tail : Wasm.Program) (state : Wasm.CheckState)
    (hStack : state.stack = stk.reverse.map some) :
    ∃ finalState,
      Wasm.Program.checkTypes (adaptedModuleOf m spell rows)
        (fn.params.toList.map (abiKind ∘ Prod.snd) ++ fn.locals.toList.map (abiKind ∘ Prod.snd))
        (fn.results.toList.map abiKind) labels (prog ++ tail) state =
      Wasm.Program.checkTypes (adaptedModuleOf m spell rows)
        (fn.params.toList.map (abiKind ∘ Prod.snd) ++ fn.locals.toList.map (abiKind ∘ Prod.snd))
        (fn.results.toList.map abiKind) labels tail finalState ∧
      finalState.stack = out.reverse.map some ∧
      ((body.getLast? = some .ret ∨ body.getLast? = some .unreachable) →
        finalState.stack = [] ∧ finalState.unreachable = true) := by
  let target := adaptedModuleOf m spell rows
  let locals := fn.params.toList.map (abiKind ∘ Prod.snd) ++ fn.locals.toList.map (abiKind ∘ Prod.snd)
  let results := fn.results.toList.map abiKind
  induction hFlow generalizing prog labels tail state with
  | nil =>
      rw [FirTalos.instructions] at hInst
      cases hInst
      refine ⟨state, rfl, hStack, ?_⟩
      intro h; simp at h
  | @flat ls inst rest pre ins outs out hSig hRest ih =>
      rw [FirTalos.instructions] at hInst
      obtain ⟨wi, hWi, hInst2⟩ := bind_success hInst
      obtain ⟨wrest, hWrest, hEq⟩ := bind_success hInst2
      cases hEq
      obtain ⟨mid, hMid, hMidStack, _⟩ :=
        checkTypes_flat_step (spell := spell) checked hRows hSig hWi results labels
          (wrest ++ tail) state hStack
      obtain ⟨fin, hFin, hFinStack, hFinEnd⟩ := ih hWrest hLbls tail mid hMidStack
      refine ⟨fin, hMid.trans hFin, hFinStack, ?_⟩
      intro hLast
      cases rest with
      | nil =>
          cases inst <;> simp [physSig?] at hSig <;> simp at hLast
      | cons r rs =>
          exact hFinEnd (by simpa [List.getLast?_cons_cons] using hLast)
  | @block ls lbl b rest stk out hB hRest ihB ihR =>
      rw [FirTalos.instructions] at hInst
      obtain ⟨wi, hWi, hInst2⟩ := bind_success hInst
      obtain ⟨wrest, hWrest, hEq⟩ := bind_success hInst2
      cases hEq
      simp only [FirTalos.instruction] at hWi
      obtain ⟨wb, hWb, hWiEq⟩ := bind_success hWi
      cases hWiEq
      have hSubLbls : ∀ x d, findLabel? (some lbl :: ls) x = some d →
          ((0, some []) :: labels)[d]? = some (0, some []) := by
        intro x d hd
        simp only [findLabel?] at hd
        split at hd
        · cases hd; rfl
        · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hd
          simpa using hLbls x k hk
      let inner : Wasm.CheckState :=
        { stack := [], unreachable := false, initialized := state.initialized }
      obtain ⟨bState, hBStep, hBStack, _⟩ := ihB hWb hSubLbls [] inner rfl
      have hBState : Wasm.Program.checkTypes target locals results ((0, some []) :: labels) wb inner =
          .ok (some bState) := by
        simpa [List.append_nil] using hBStep.trans (checkTypes_nil target locals results _ bState)
      have hReq : bState.requireTypes target [] = .ok [] := by
        unfold Wasm.CheckState.requireTypes Wasm.CheckState.requireArity
        cases bState.unreachable <;> simp [hBStack, pure, Except.pure, bind, Except.bind, forIn]
      let mid : Wasm.CheckState :=
        { stack := [] ++ state.stack
          unreachable := state.unreachable
          initialized := state.initialized
          transfers := Wasm.lowerTransfers bState.transfers ++ state.transfers }
      have hOne : Wasm.Program.checkTypes target locals results labels (.block 0 0 wb :: (wrest ++ tail)) state =
          Wasm.Program.checkTypes target locals results labels (wrest ++ tail) mid := by
        conv_lhs => rw [Wasm.Program.checkTypes.eq_def]
        dsimp only
        have hApp0 : state.applySig target ([], []) = .ok state := by
          unfold Wasm.CheckState.applySig; rfl
        dsimp only [target, locals, results, inner, mid] at hApp0 hBState hReq ⊢
        simp only [Wasm.CheckState.enterBlock, Wasm.CheckState.exitBlock, Wasm.declaredTypes?,
          List.length_nil, ↓reduceIte, hApp0, hBState, hReq,
          bind, Except.bind, pure, Except.pure, List.reverse_nil, List.map_nil]
      obtain ⟨fin, hFin, hFinStack, hFinEnd⟩ := ihR hWrest hLbls tail mid (by simpa [mid] using hStack)
      refine ⟨fin, hOne.trans hFin, hFinStack, ?_⟩
      intro hLast
      cases rest with
      | nil => simp at hLast
      | cons r rs => exact hFinEnd (by simpa [List.getLast?_cons_cons] using hLast)
  | @loop ls lbl b rest stk out hB hRest ihB ihR =>
      rw [FirTalos.instructions] at hInst
      obtain ⟨wi, hWi, hInst2⟩ := bind_success hInst
      obtain ⟨wrest, hWrest, hEq⟩ := bind_success hInst2
      cases hEq
      simp only [FirTalos.instruction] at hWi
      obtain ⟨wb, hWb, hWiEq⟩ := bind_success hWi
      cases hWiEq
      have hSubLbls : ∀ x d, findLabel? (some lbl :: ls) x = some d →
          ((0, some []) :: labels)[d]? = some (0, some []) := by
        intro x d hd
        simp only [findLabel?] at hd
        split at hd
        · cases hd; rfl
        · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hd
          simpa using hLbls x k hk
      let inner : Wasm.CheckState :=
        { stack := [], unreachable := false, initialized := state.initialized }
      obtain ⟨bState, hBStep, hBStack, _⟩ := ihB hWb hSubLbls [] inner rfl
      have hBState : Wasm.Program.checkTypes target locals results ((0, some []) :: labels) wb inner =
          .ok (some bState) := by
        simpa [List.append_nil] using hBStep.trans (checkTypes_nil target locals results _ bState)
      have hReq : bState.requireTypes target [] = .ok [] := by
        unfold Wasm.CheckState.requireTypes Wasm.CheckState.requireArity
        cases bState.unreachable <;> simp [hBStack, pure, Except.pure, bind, Except.bind, forIn]
      let mid : Wasm.CheckState :=
        { stack := [] ++ state.stack
          unreachable := state.unreachable
          initialized := state.initialized
          transfers := Wasm.lowerTransfers bState.transfers ++ state.transfers }
      have hOne : Wasm.Program.checkTypes target locals results labels (.loop 0 0 wb :: (wrest ++ tail)) state =
          Wasm.Program.checkTypes target locals results labels (wrest ++ tail) mid := by
        conv_lhs => rw [Wasm.Program.checkTypes.eq_def]
        dsimp only
        have hApp0 : state.applySig target ([], []) = .ok state := by
          unfold Wasm.CheckState.applySig; rfl
        dsimp only [target, locals, results, inner, mid] at hApp0 hBState hReq ⊢
        simp only [Wasm.CheckState.enterBlock, Wasm.CheckState.exitBlock, Wasm.declaredTypes?,
          List.length_nil, ↓reduceIte, hApp0, hBState, hReq,
          bind, Except.bind, pure, Except.pure, List.reverse_nil, List.map_nil]
      obtain ⟨fin, hFin, hFinStack, hFinEnd⟩ := ihR hWrest hLbls tail mid (by simpa [mid] using hStack)
      refine ⟨fin, hOne.trans hFin, hFinStack, ?_⟩
      intro hLast
      cases rest with
      | nil => simp at hLast
      | cons r rs => exact hFinEnd (by simpa [List.getLast?_cons_cons] using hLast)
  | @ifElse ls thn els rest pre out hT hE hRest ihT ihE ihR =>
      rw [FirTalos.instructions] at hInst
      obtain ⟨wi, hWi, hInst2⟩ := bind_success hInst
      obtain ⟨wrest, hWrest, hEq⟩ := bind_success hInst2
      cases hEq
      simp only [FirTalos.instruction] at hWi
      obtain ⟨wt, hWt, hWi1⟩ := bind_success hWi
      obtain ⟨we, hWe, hWiEq⟩ := bind_success hWi1
      cases hWiEq
      have hPop : state.popExpected target .i32 = .ok { state with stack := pre.reverse.map some } := by
        unfold Wasm.CheckState.popExpected
        rw [hStack, List.reverse_append]
        simp [Wasm.checkedCompat, vtCompat_refl_of_isNumeric target (Or.inl rfl)]
      have hSubLbls : ∀ x d, findLabel? (none :: ls) x = some d →
          ((0, some []) :: labels)[d]? = some (0, some []) := by
        intro x d hd
        simp only [findLabel?] at hd
        obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hd
        simpa using hLbls x k hk
      let inner : Wasm.CheckState :=
        { stack := [], unreachable := false, initialized := state.initialized }
      obtain ⟨tState, hTStep, hTStack, _⟩ := ihT hWt hSubLbls [] inner rfl
      obtain ⟨eState, hEStep, hEStack, _⟩ := ihE hWe hSubLbls [] inner rfl
      have hTState : Wasm.Program.checkTypes target locals results ((0, some []) :: labels) wt inner =
          .ok (some tState) := by
        simpa [List.append_nil] using hTStep.trans (checkTypes_nil target locals results _ tState)
      have hEState : Wasm.Program.checkTypes target locals results ((0, some []) :: labels) we inner =
          .ok (some eState) := by
        simpa [List.append_nil] using hEStep.trans (checkTypes_nil target locals results _ eState)
      have hReqT : tState.requireTypes target [] = .ok [] := by
        unfold Wasm.CheckState.requireTypes Wasm.CheckState.requireArity
        cases tState.unreachable <;> simp [hTStack, pure, Except.pure, bind, Except.bind, forIn]
      have hReqE : eState.requireTypes target [] = .ok [] := by
        unfold Wasm.CheckState.requireTypes Wasm.CheckState.requireArity
        cases eState.unreachable <;> simp [hEStack, pure, Except.pure, bind, Except.bind, forIn]
      let mid : Wasm.CheckState :=
        { stack := [] ++ pre.reverse.map some
          unreachable := state.unreachable
          initialized := state.initialized
          transfers := Wasm.lowerTransfers tState.transfers ++
            Wasm.lowerTransfers eState.transfers ++ state.transfers }
      have hOne : Wasm.Program.checkTypes target locals results labels (.iff 0 0 wt we :: (wrest ++ tail)) state =
          Wasm.Program.checkTypes target locals results labels (wrest ++ tail) mid := by
        conv_lhs => rw [Wasm.Program.checkTypes.eq_def]
        dsimp only
        have hApp0 : ({ state with stack := pre.reverse.map some } : Wasm.CheckState).applySig
            target ([], []) = .ok { state with stack := pre.reverse.map some } := by
          unfold Wasm.CheckState.applySig; rfl
        dsimp only [target, locals, results, inner, mid] at hPop hApp0 hTState hEState hReqT hReqE ⊢
        simp only [hPop, Wasm.declaredTypes?, List.length_nil, ↓reduceIte, hApp0,
          hTState, hEState, hReqT, hReqE, List.zip_nil_left,
          bind, Except.bind, pure, Except.pure, List.reverse_nil, List.map_nil]
        rfl
      obtain ⟨fin, hFin, hFinStack, hFinEnd⟩ := ihR hWrest hLbls tail mid (by simp [mid])
      refine ⟨fin, hOne.trans hFin, hFinStack, ?_⟩
      intro hLast
      cases rest with
      | nil => simp at hLast
      | cons r rs => exact hFinEnd (by simpa [List.getLast?_cons_cons] using hLast)
  | @br ls lbl rest stk out hL hRest ihR =>
      rw [FirTalos.instructions] at hInst
      obtain ⟨wi, hWi, hInst2⟩ := bind_success hInst
      obtain ⟨wrest, hWrest, hEq⟩ := bind_success hInst2
      cases hEq
      simp only [FirTalos.instruction] at hWi
      cases hFL : findLabel? ls lbl with
      | none => simp [hFL] at hL
      | some d =>
          simp only [hFL, pure, Except.pure, Except.ok.injEq] at hWi
          subst hWi
          have hBr : state.branchTo target labels d =
              .ok { state with stack := [], unreachable := true, transfers := d :: state.transfers } := by
            unfold Wasm.CheckState.branchTo
            rw [hLbls lbl d hFL]
            have hApp0 : state.applySig target ([], []) = .ok state := by
              unfold Wasm.CheckState.applySig; rfl
            simp [hApp0, bind, Except.bind, pure, Except.pure]
          let mid : Wasm.CheckState :=
            { state with stack := [], unreachable := true, transfers := d :: state.transfers }
          have hOne : Wasm.Program.checkTypes target locals results labels (.br d :: (wrest ++ tail)) state =
              Wasm.Program.checkTypes target locals results labels (wrest ++ tail) mid := by
            conv_lhs => rw [Wasm.Program.checkTypes.eq_def]
            dsimp only
            dsimp only [target, mid] at hBr ⊢
            simp only [hBr, Functor.map, Except.map, bind, Except.bind]
          obtain ⟨fin, hFin, hFinStack, hFinEnd⟩ := ihR hWrest hLbls tail mid rfl
          refine ⟨fin, hOne.trans hFin, hFinStack, ?_⟩
          intro hLast
          cases rest with
          | nil => simp at hLast
          | cons r rs => exact hFinEnd (by simpa [List.getLast?_cons_cons] using hLast)
  | @ret ls rest pre out hRest ihR =>
      rw [FirTalos.instructions] at hInst
      obtain ⟨wi, hWi, hInst2⟩ := bind_success hInst
      obtain ⟨wrest, hWrest, hEq⟩ := bind_success hInst2
      cases hEq
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hWi
      subst hWi
      have hResNum : ∀ t ∈ results, isNumeric t := by
        intro t ht
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
        exact abiKind_isNumeric k
      have hApp := applySig_exact target state pre results [] hResNum hStack
      let mid : Wasm.CheckState :=
        { stack := []
          unreachable := true
          initialized := state.initialized
          transfers := 0 :: state.transfers }
      have hOne : Wasm.Program.checkTypes target locals results labels (.ret :: (wrest ++ tail)) state =
          Wasm.Program.checkTypes target locals results labels (wrest ++ tail) mid := by
        conv_lhs => rw [Wasm.Program.checkTypes.eq_def]
        dsimp only
        dsimp only [target, results, mid] at hApp ⊢
        simp only [hApp, bind, Except.bind, pure, Except.pure]
      cases rest with
      | nil =>
          have hOut : [] = out := strictFlow_nil_inv hRest
          subst hOut
          rw [FirTalos.instructions] at hWrest
          cases hWrest
          exact ⟨mid, hOne, rfl, fun _ => ⟨rfl, rfl⟩⟩
      | cons r rs =>
          obtain ⟨fin, hFin, hFinStack, hFinEnd⟩ := ihR hWrest hLbls tail mid rfl
          exact ⟨fin, hOne.trans hFin, hFinStack, fun hLast =>
            hFinEnd (by simpa [List.getLast?_cons_cons] using hLast)⟩
  | @unreachable ls rest stk out hRest ihR =>
      rw [FirTalos.instructions] at hInst
      obtain ⟨wi, hWi, hInst2⟩ := bind_success hInst
      obtain ⟨wrest, hWrest, hEq⟩ := bind_success hInst2
      cases hEq
      simp only [FirTalos.instruction, pure, Except.pure, Except.ok.injEq] at hWi
      subst hWi
      let mid : Wasm.CheckState := { state with stack := [], unreachable := true }
      have hOne : Wasm.Program.checkTypes target locals results labels (.unreachable :: (wrest ++ tail)) state =
          Wasm.Program.checkTypes target locals results labels (wrest ++ tail) mid := by
        conv_lhs => rw [Wasm.Program.checkTypes.eq_def]
        dsimp only [mid]
        simp only [bind, Except.bind, pure, Except.pure]
      cases rest with
      | nil =>
          have hOut : [] = out := strictFlow_nil_inv hRest
          subst hOut
          rw [FirTalos.instructions] at hWrest
          cases hWrest
          exact ⟨mid, hOne, rfl, fun _ => ⟨rfl, rfl⟩⟩
      | cons r rs =>
          obtain ⟨fin, hFin, hFinStack, hFinEnd⟩ := ihR hWrest hLbls tail mid rfl
          exact ⟨fin, hOne.trans hFin, hFinStack, fun hLast =>
            hFinEnd (by simpa [List.getLast?_cons_cons] using hLast)⟩

private theorem instructions_append {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ls : LabelContext} {p q : List Fir.Wasm.Instruction} {wp wq : Wasm.Program}
    (hp : FirTalos.instructions m fn ls p = .ok wp)
    (hq : FirTalos.instructions m fn ls q = .ok wq) :
    FirTalos.instructions m fn ls (p ++ q) = .ok (wp ++ wq) := by
  induction p generalizing wp with
  | nil =>
      rw [FirTalos.instructions] at hp; cases hp; simpa using hq
  | cons i rest ih =>
      rw [FirTalos.instructions] at hp
      obtain ⟨wi, hWi, h1⟩ := bind_success hp
      obtain ⟨wr, hWr, hEq⟩ := bind_success h1
      cases hEq
      rw [List.cons_append, FirTalos.instructions]
      simp [hWi, ih hWr, bind, Except.bind, pure, Except.pure]

private theorem instructions_split {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ls : LabelContext} {p q : List Fir.Wasm.Instruction} {w : Wasm.Program}
    (h : FirTalos.instructions m fn ls (p ++ q) = .ok w) :
    ∃ wp wq, FirTalos.instructions m fn ls p = .ok wp ∧
      FirTalos.instructions m fn ls q = .ok wq ∧ w = wp ++ wq := by
  induction p generalizing w with
  | nil => exact ⟨[], w, by rw [FirTalos.instructions]; rfl, h, rfl⟩
  | cons i rest ih =>
      rw [List.cons_append, FirTalos.instructions] at h
      obtain ⟨wi, hWi, h1⟩ := bind_success h
      obtain ⟨wr, hWr, hEq⟩ := bind_success h1
      cases hEq
      obtain ⟨wp, wq, hP, hQ, rfl⟩ := ih hWr
      refine ⟨wi :: wp, wq, ?_, hQ, rfl⟩
      rw [FirTalos.instructions]
      simp [hWi, hP, bind, Except.bind, pure, Except.pure]

private theorem popKinds_map_abiKind {name : Name} {stk exp rem : OperandStack}
    (h : popKinds name stk exp = .ok rem) :
    stk.map abiKind = rem.map abiKind ++ exp.map abiKind := by
  unfold popKinds at h
  by_cases hLt : stk.length < exp.length
  · simp [hLt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · by_cases hM : stackMatches (stk.drop (stk.length - exp.length)) exp = true
    · simp only [hLt, ↓reduceIte, hM, pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hDrop := map_abiKind_of_stackMatches hM
      rw [← hDrop, ← List.map_append, List.take_append_drop]
    · simp [hLt, hM, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem valueType_beq_eq {a b : Fir.Wasm.ValueType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem checkUnaryPhysical_map_abiKind {ctx : CheckContext} {stk : OperandStack}
    {inTy : Fir.Wasm.ValueType} {res : Fir.Wasm.AbiKind} {flow : Flow}
    (h : checkUnaryPhysical ctx (some stk) inTy res = .ok flow) :
    ∃ pre out, flow.fallthrough = some out ∧
      stk.map abiKind = pre ++ [valueType inTy] ∧
      out.map abiKind = pre ++ [abiKind res] := by
  unfold checkUnaryPhysical at h
  simp only [Option.mapM_some, bind, Except.bind, pure, Except.pure,
    Functor.map, Except.map] at h
  by_cases hEmp : stk.isEmpty = true
  · simp [hEmp, throw, throwThe, MonadExceptOf.throw] at h
  · cases hLast : stk.getLast? with
    | none => simp [hEmp, hLast, throw, throwThe, MonadExceptOf.throw] at h
    | some op =>
        by_cases hTy : (op.valueType == inTy) = true
        · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, hLast, hTy, Except.ok.injEq] at h
          subst h
          have hEq := valueType_beq_eq hTy
          have hNe : stk ≠ [] := by intro hE; subst hE; simp at hLast
          have hSplit : stk = stk.take (stk.length - 1) ++ [op] := by
            have hGL := List.dropLast_append_getLast hNe
            have hOp : stk.getLast hNe = op := by
              rw [List.getLast?_eq_some_getLast hNe] at hLast
              exact Option.some.inj hLast
            rw [hOp, List.dropLast_eq_take] at hGL
            exact hGL.symm
          refine ⟨(stk.take (stk.length - 1)).map abiKind, stk.take (stk.length - 1) ++ [res],
            rfl, ?_, by simp⟩
          conv_lhs => rw [hSplit]
          simp [abiKind, hEq]
        · simp [hEmp, hLast, hTy, throw, throwThe, MonadExceptOf.throw] at h

private theorem checkBinaryPhysical_map_abiKind {ctx : CheckContext} {stk : OperandStack}
    {inTy : Fir.Wasm.ValueType} {res : Fir.Wasm.AbiKind} {flow : Flow}
    (h : checkBinaryPhysical ctx (some stk) inTy res = .ok flow) :
    ∃ pre out, flow.fallthrough = some out ∧
      stk.map abiKind = pre ++ [valueType inTy, valueType inTy] ∧
      out.map abiKind = pre ++ [abiKind res] := by
  unfold checkBinaryPhysical at h
  simp only [Option.mapM_some, bind, Except.bind, pure, Except.pure,
    Functor.map, Except.map] at h
  by_cases hLt : stk.length < 2
  · simp [hLt, throw, throwThe, MonadExceptOf.throw] at h
  · by_cases hAll : (stk.drop (stk.length - 2)).all (·.valueType == inTy) = true
    · simp only [hLt, ↓reduceIte, hAll, Except.ok.injEq] at h
      subst h
      have hAll' := List.all_eq_true.mp hAll
      have hDropLen : (stk.drop (stk.length - 2)).length = 2 := by simp; omega
      cases hD : stk.drop (stk.length - 2) with
      | nil => simp [hD] at hDropLen
      | cons a rest =>
          cases rest with
          | nil => simp [hD] at hDropLen
          | cons b rest' =>
              cases rest' with
              | cons _ _ => simp [hD] at hDropLen
              | nil =>
                  have ha : a.valueType = inTy :=
                    valueType_beq_eq (hAll' a (by rw [hD]; simp))
                  have hb : b.valueType = inTy :=
                    valueType_beq_eq (hAll' b (by rw [hD]; simp))
                  refine ⟨(stk.take (stk.length - 2)).map abiKind,
                    stk.take (stk.length - 2) ++ [res], rfl, ?_, by simp⟩
                  have hSp : stk = stk.take (stk.length - 2) ++ [a, b] := by
                    rw [← hD, List.take_append_drop]
                  conv_lhs => rw [hSp]
                  simp [abiKind, ha, hb]
    · simp [hLt, hAll, throw, throwThe, MonadExceptOf.throw] at h

private theorem checkLoadPhysical_map_abiKind {ctx : CheckContext} {stk : OperandStack}
    {res : Fir.Wasm.AbiKind} {flow : Flow}
    (h : checkLoadPhysical ctx (some stk) res = .ok flow) :
    ∃ pre out, flow.fallthrough = some out ∧
      stk.map abiKind = pre ++ [.i32] ∧
      out.map abiKind = pre ++ [abiKind res] := by
  unfold checkLoadPhysical at h
  simp only [Option.mapM_some, bind, Except.bind, pure, Except.pure,
    Functor.map, Except.map] at h
  by_cases hMem : ctx.module.memory.isSome = true
  · by_cases hEmp : stk.isEmpty = true
    · simp [hMem, hEmp, throw, throwThe, MonadExceptOf.throw] at h
    · cases hLast : stk.getLast? with
      | none => simp [hMem, hEmp, hLast, throw, throwThe, MonadExceptOf.throw] at h
      | some addr =>
          by_cases hTy : (addr.valueType == .i32) = true
          · simp only [hMem, ↓reduceIte, hEmp, Bool.false_eq_true, hLast, hTy,
              Except.ok.injEq] at h
            subst h
            have hEq := valueType_beq_eq hTy
            have hNe : stk ≠ [] := by intro hE; subst hE; simp at hLast
            have hSplit : stk = stk.take (stk.length - 1) ++ [addr] := by
              have hGL := List.dropLast_append_getLast hNe
              have hA : stk.getLast hNe = addr := by
                rw [List.getLast?_eq_some_getLast hNe] at hLast; exact Option.some.inj hLast
              rw [hA, List.dropLast_eq_take] at hGL; exact hGL.symm
            refine ⟨(stk.take (stk.length - 1)).map abiKind,
              stk.take (stk.length - 1) ++ [res], rfl, ?_, by simp⟩
            conv_lhs => rw [hSplit]
            simp [abiKind, hEq, FirTalos.valueType]
          · simp [hMem, hEmp, hLast, hTy, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hMem, throw, throwThe, MonadExceptOf.throw] at h

private theorem checkStorePhysical_map_abiKind {ctx : CheckContext} {stk : OperandStack}
    {val : Fir.Wasm.AbiKind} {flow : Flow}
    (h : checkStorePhysical ctx (some stk) val = .ok flow) :
    ∃ pre out, flow.fallthrough = some out ∧
      stk.map abiKind = pre ++ [.i32, abiKind val] ∧
      out.map abiKind = pre := by
  unfold checkStorePhysical at h
  simp only [Option.mapM_some, bind, Except.bind, pure, Except.pure,
    Functor.map, Except.map] at h
  by_cases hMem : ctx.module.memory.isSome = true
  · cases hPop : popKinds ctx.function.name stk [.uint32, val] with
    | error _ => simp [hMem, hPop] at h
    | ok rem =>
        simp only [hMem, ↓reduceIte, hPop, Except.ok.injEq] at h
        subst h
        refine ⟨rem.map abiKind, rem, rfl, ?_, rfl⟩
        simpa [abiKind, FirTalos.valueType, AbiKind.valueType] using popKinds_map_abiKind hPop
  · simp [hMem, throw, throwThe, MonadExceptOf.throw] at h

private theorem append_cancel_right {α : Type} {a b c : List α}
    (h : a ++ c = b ++ c) : a = b :=
  List.append_cancel_right h

set_option maxHeartbeats 1500000 in
private theorem flat_fallthrough_eq
    {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {ts : List LabelTarget}
    {inst : Fir.Wasm.Instruction} {pre ins outs : List Wasm.ValueType}
    {stkA outA : OperandStack} {flow : Flow}
    (hSig : physSig? m fn inst = some (ins, outs))
    (hChk : checkInstruction (CheckContext.mk m fn
        (fn.params ++ fn.locals).toList none ts none) (some stkA) inst = .ok flow)
    (hStk : stkA.map abiKind = pre ++ ins)
    (hFall : flow.fallthrough = some outA) :
    outA.map abiKind = pre ++ outs := by
  cases inst
  case block _ _ | loop _ _ | ifElse _ _ | br _ | ret | unreachable =>
      simp [physSig?] at hSig
  case i32Const k _ =>
      simp only [physSig?, Option.some.injEq] at hSig; cases hSig
      simp only [checkInstruction] at hChk
      split at hChk
      · next hTy =>
          simp only [Option.map_some, pure, Except.pure, Except.ok.injEq] at hChk
          subst hChk; cases hFall
          have hk := valueType_beq_eq hTy
          simp [hStk, abiKind, hk, FirTalos.valueType]
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hChk
  case i64Const k _ =>
      simp only [physSig?, Option.some.injEq] at hSig; cases hSig
      simp only [checkInstruction] at hChk
      split at hChk
      · next hTy =>
          simp only [Option.map_some, pure, Except.pure, Except.ok.injEq] at hChk
          subst hChk; cases hFall
          have hk := valueType_beq_eq hTy
          simp [hStk, abiKind, hk, FirTalos.valueType]
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hChk
  case f32Const _ =>
      simp only [physSig?, Option.some.injEq] at hSig; cases hSig
      simp only [checkInstruction, Option.map_some, pure, Except.pure, Except.ok.injEq] at hChk
      subst hChk; cases hFall; simp [hStk, abiKind, FirTalos.valueType, AbiKind.valueType]
  case f64Const _ =>
      simp only [physSig?, Option.some.injEq] at hSig; cases hSig
      simp only [checkInstruction, Option.map_some, pure, Except.pure, Except.ok.injEq] at hChk
      subst hChk; cases hFall; simp [hStk, abiKind, FirTalos.valueType, AbiKind.valueType]
  case localGet x =>
      simp only [physSig?] at hSig
      obtain ⟨k, hLK, hEq⟩ := Option.map_eq_some_iff.mp hSig; cases hEq
      have hLK' : findLocalKind? (fn.params ++ fn.locals).toList x = some k := by simpa using hLK
      simp only [checkInstruction, CheckContext.localKind?, hLK', Option.map_some,
        pure, Except.pure, Except.ok.injEq] at hChk
      subst hChk; cases hFall
      simpa using congrArg (· ++ [abiKind k]) hStk
  case localGetObject x =>
      simp only [physSig?] at hSig
      obtain ⟨k, hLK, hEq⟩ := Option.map_eq_some_iff.mp hSig; cases hEq
      have hLK' : findLocalKind? (fn.params ++ fn.locals).toList x = some k := by simpa using hLK
      simp only [checkInstruction, CheckContext.localKind?, hLK'] at hChk
      split at hChk
      · next hObj =>
          simp only [Option.map_some, pure, Except.pure, Except.ok.injEq] at hChk
          subst hChk; cases hFall
          have hk : abiKind k = .i32 := by
            cases k <;> simp [abiKind, FirTalos.valueType, AbiKind.valueType] at hObj ⊢
          rw [List.map_append, List.map_singleton, hStk, List.append_nil, hk]
          rfl
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hChk
  case localSet x =>
      simp only [physSig?] at hSig
      obtain ⟨k, hLK, hEq⟩ := Option.map_eq_some_iff.mp hSig; cases hEq
      have hLK' : findLocalKind? (fn.params ++ fn.locals).toList x = some k := by simpa using hLK
      simp only [checkInstruction, CheckContext.localKind?, hLK', Option.mapM_some,
        bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at hChk
      cases hPop : popKinds fn.name stkA [k] with
      | error _ => simp [hPop] at hChk
      | ok rem =>
          simp only [hPop, Except.ok.injEq] at hChk; subst hChk; cases hFall
          have hP := popKinds_map_abiKind hPop
          rw [hStk] at hP
          simpa using (append_cancel_right hP).symm
  case globalGet idx k =>
      simp only [physSig?] at hSig
      obtain ⟨gk, hGK, hEq⟩ := Option.map_eq_some_iff.mp hSig; cases hEq
      simp only [checkInstruction, CheckContext.globalKinds, hGK] at hChk
      split at hChk
      · next hLC =>
          simp only [Option.map_some, pure, Except.pure, Except.ok.injEq] at hChk
          subst hChk; cases hFall
          have hEqA : k = gk := beq_iff_eq.mp hLC
          subst hEqA
          simpa using congrArg (· ++ [abiKind k]) hStk
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hChk
  case globalSet idx k =>
      simp only [physSig?] at hSig
      obtain ⟨gk, hGK, hEq⟩ := Option.map_eq_some_iff.mp hSig; cases hEq
      simp only [checkInstruction, CheckContext.globalKinds, hGK] at hChk
      split at hChk
      · next hLC =>
          simp only [Option.mapM_some, bind, Except.bind, pure, Except.pure,
            Functor.map, Except.map] at hChk
          cases hPop : popKinds fn.name stkA [k] with
          | error _ => simp [hPop] at hChk
          | ok rem =>
              simp only [hPop, Except.ok.injEq] at hChk; subst hChk; cases hFall
              have hP := popKinds_map_abiKind hPop
              have hEqA : k = gk := beq_iff_eq.mp hLC
              subst hEqA
              rw [hStk] at hP
              simpa using (append_cancel_right hP).symm
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hChk
  case call t =>
      simp only [physSig?] at hSig
      obtain ⟨sig, hCS, hEq⟩ := Option.map_eq_some_iff.mp hSig; cases hEq
      simp only [checkInstruction, CheckContext.callSignature?, hCS, Option.mapM_some,
        bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at hChk
      cases hPop : popKinds fn.name stkA sig.params.toList with
      | error _ => simp [hPop] at hChk
      | ok rem =>
          simp only [hPop, Except.ok.injEq] at hChk; subst hChk; cases hFall
          have hP := popKinds_map_abiKind hPop
          rw [hStk] at hP
          have hRem : rem.map abiKind = pre := (append_cancel_right hP).symm
          simp [hRem]
  case i32Load k _ | i32Load8S k _ | i32Load8U k _ | i32Load16S k _ | i32Load16U k _ =>
      simp only [physSig?] at hSig
      split at hSig <;> cases hSig
      simp only [checkInstruction] at hChk
      split at hChk
      · next hTy =>
          obtain ⟨pre', out', hF, hS', hO'⟩ := checkLoadPhysical_map_abiKind hChk
          rw [hFall] at hF; cases hF
          rw [hStk] at hS'
          have hPreEq := append_cancel_right hS'
          have hk := valueType_beq_eq hTy
          rw [hO', ← hPreEq]; simp [abiKind, hk, FirTalos.valueType]
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hChk
  case i64Load k _ | i64Load8S k _ | i64Load8U k _ | i64Load16S k _ | i64Load16U k _
     | i64Load32S k _ | i64Load32U k _ =>
      simp only [physSig?] at hSig
      split at hSig <;> cases hSig
      simp only [checkInstruction] at hChk
      split at hChk
      · next hTy =>
          obtain ⟨pre', out', hF, hS', hO'⟩ := checkLoadPhysical_map_abiKind hChk
          rw [hFall] at hF; cases hF
          rw [hStk] at hS'
          have hPreEq := append_cancel_right hS'
          have hk := valueType_beq_eq hTy
          rw [hO', ← hPreEq]; simp [abiKind, hk, FirTalos.valueType]
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hChk
  case f32Load _ | f64Load _ =>
      simp only [physSig?] at hSig
      split at hSig <;> cases hSig
      simp only [checkInstruction] at hChk
      obtain ⟨pre', out', hF, hS', hO'⟩ := checkLoadPhysical_map_abiKind hChk
      rw [hFall] at hF; cases hF
      rw [hStk] at hS'
      have hPreEq := append_cancel_right hS'
      rw [hO', ← hPreEq]; simp [abiKind, FirTalos.valueType, AbiKind.valueType]
  case i32Store8 k _ | i32Store16 k _ | i32Store k _ =>
      simp only [physSig?] at hSig
      split at hSig <;> cases hSig
      simp only [checkInstruction] at hChk
      split at hChk
      · next hTy =>
          obtain ⟨pre', out', hF, hS', hO'⟩ := checkStorePhysical_map_abiKind hChk
          rw [hFall] at hF; cases hF
          have hk := valueType_beq_eq hTy
          rw [hStk] at hS'
          simp only [abiKind, hk, FirTalos.valueType] at hS'
          have hPreEq := append_cancel_right hS'
          rw [hO', ← hPreEq]; simp
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hChk
  case i64Store k _ | i64Store8 k _ | i64Store16 k _ | i64Store32 k _ =>
      simp only [physSig?] at hSig
      split at hSig <;> cases hSig
      simp only [checkInstruction] at hChk
      split at hChk
      · next hTy =>
          obtain ⟨pre', out', hF, hS', hO'⟩ := checkStorePhysical_map_abiKind hChk
          rw [hFall] at hF; cases hF
          have hk := valueType_beq_eq hTy
          rw [hStk] at hS'
          simp only [abiKind, hk, FirTalos.valueType] at hS'
          have hPreEq := append_cancel_right hS'
          rw [hO', ← hPreEq]; simp
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hChk
  case f32Store _ | f64Store _ =>
      simp only [physSig?] at hSig
      split at hSig <;> cases hSig
      simp only [checkInstruction] at hChk
      obtain ⟨pre', out', hF, hS', hO'⟩ := checkStorePhysical_map_abiKind hChk
      rw [hFall] at hF; cases hF
      rw [hStk] at hS'
      simp only [abiKind, FirTalos.valueType, AbiKind.valueType] at hS'
      have hPreEq := append_cancel_right hS'
      rw [hO', ← hPreEq]; simp
  case memorySize =>
      simp only [physSig?] at hSig
      cases hM : m.memory with
      | none => simp [hM] at hSig
      | some mem =>
          simp only [hM, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hSig
          cases hSig
          simp only [checkInstruction, hM, Option.isSome_some, ↓reduceIte,
            Option.map_some, pure, Except.pure, Except.ok.injEq] at hChk
          subst hChk; cases hFall
          simpa [abiKind, FirTalos.valueType, AbiKind.valueType] using
            congrArg (· ++ [Wasm.ValueType.i32]) hStk
  case memoryGrow =>
      simp only [physSig?] at hSig
      cases hM : m.memory with
      | none => simp [hM] at hSig
      | some mem =>
          simp only [hM, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hSig
          cases hSig
          simp only [checkInstruction, hM, Option.isSome_some, ↓reduceIte,
            Option.mapM_some, bind, Except.bind, pure, Except.pure,
            Functor.map, Except.map] at hChk
          cases hPop : popKinds fn.name stkA [.uint32] with
          | error _ => simp [hPop] at hChk
          | ok rem =>
              simp only [hPop, Except.ok.injEq] at hChk; subst hChk; cases hFall
              have hP := popKinds_map_abiKind hPop
              rw [hStk] at hP
              simp only [List.map_cons, List.map_nil, abiKind, FirTalos.valueType,
                AbiKind.valueType] at hP
              have hRem := (append_cancel_right hP).symm
              simp [hRem, abiKind, FirTalos.valueType, AbiKind.valueType]
  case i32ReinterpretF32 k | i64ReinterpretF64 k | f32ReinterpretI32 k | f64ReinterpretI64 k =>
      simp only [physSig?, Option.some.injEq] at hSig; cases hSig
      simp only [checkInstruction, Option.mapM_some, bind, Except.bind, pure, Except.pure,
        Functor.map, Except.map] at hChk
      split at hChk
      · next hTy =>
          by_cases hEmp : stkA = []
          · subst hEmp; simp [throw, throwThe, MonadExceptOf.throw] at hChk
          · cases hLast : stkA.getLast? with
            | none => simp [hEmp, hLast, throw, throwThe, MonadExceptOf.throw] at hChk
            | some op =>
                have hNE : stkA.isEmpty = false := by cases stkA <;> simp_all
                simp only [hNE, Bool.false_eq_true, ↓reduceIte, hLast] at hChk
                split at hChk
                · cases hChk
                · cases hChk; cases hFall
                  rename_i hInner hV
                  split at hV
                  · cases hV
                  · rename_i v hV'
                    simp only [Except.ok.injEq, Option.some.injEq] at hV; subst outA
                    split at hV'
                    · next hOpTy =>
                        simp only [Except.ok.injEq] at hV'; subst v
                        have hk := valueType_beq_eq hTy
                        have hOp := valueType_beq_eq hOpTy
                        have hSplit : stkA = stkA.take (stkA.length - 1) ++ [op] := by
                          have hGL := List.dropLast_append_getLast hEmp
                          have hO : stkA.getLast hEmp = op := by
                            rw [List.getLast?_eq_some_getLast hEmp] at hLast; exact Option.some.inj hLast
                          rw [hO, List.dropLast_eq_take] at hGL; exact hGL.symm
                        have hS' : (stkA.take (stkA.length - 1)).map abiKind ++ [abiKind op] = stkA.map abiKind := by
                          conv_rhs => rw [hSplit]
                          rw [List.map_append, List.map_singleton]
                        rw [hStk] at hS'
                        simp only [abiKind, hOp, FirTalos.valueType] at hS'
                        have hPreEq := append_cancel_right hS'
                        simp [hPreEq, abiKind, hk, FirTalos.valueType]
                    · simp [throw, throwThe, MonadExceptOf.throw] at hV'
      · simp [throw, throwThe, MonadExceptOf.throw] at hChk
  case i32Eq =>
      simp only [physSig?, Option.some.injEq] at hSig; cases hSig
      simp only [checkInstruction, Option.mapM_some, bind, Except.bind, pure, Except.pure,
        Functor.map, Except.map] at hChk
      by_cases hLt : stkA.length < 2
      · simp [hLt, throw, throwThe, MonadExceptOf.throw] at hChk
      · simp only [hLt, ↓reduceIte] at hChk
        have hDropLen : (stkA.drop (stkA.length - 2)).length = 2 := by simp; omega
        cases hD : stkA.drop (stkA.length - 2) with
        | nil => simp [hD] at hDropLen
        | cons a rest =>
            cases rest with
            | nil => simp [hD] at hDropLen
            | cons b rest' =>
                cases rest' with
                | cons _ _ => simp [hD] at hDropLen
                | nil =>
                    rw [hD] at hChk
                    have hZero : ([a, b])[0]? = some a := rfl
                    have hOne : ([a, b])[1]? = some b := rfl
                    simp only [hZero, hOne, throw, throwThe, MonadExceptOf.throw] at hChk
                    by_cases hCond : (a.valueType == .i32 && b.valueType == .i32 &&
                        a.refines b && b.refines a) = true
                    · simp only [ite_eq_left hCond, Except.ok.injEq] at hChk
                      subst hChk; cases hFall
                      simp only [Bool.and_eq_true] at hCond
                      have ha := valueType_beq_eq hCond.1.1.1
                      have hb := valueType_beq_eq hCond.1.1.2
                      have hSp : stkA = stkA.take (stkA.length - 2) ++ [a, b] := by
                        rw [← hD, List.take_append_drop]
                      have hS' : (stkA.take (stkA.length - 2)).map abiKind ++ [.i32, .i32] =
                          pre ++ [.i32, .i32] := by
                        rw [← hStk]
                        conv_rhs => rw [hSp]
                        simp [abiKind, ha, hb, FirTalos.valueType]
                      have hPreEq := append_cancel_right hS'
                      simp [hPreEq, abiKind, FirTalos.valueType, AbiKind.valueType]
                    · simp [hCond] at hChk
  case i32Eqz | i32Clz | i32Ctz | i32Popcnt | i64Eqz | i64Clz | i64Ctz | i64Popcnt
     | f32Abs | f32Neg | f32Ceil | f32Floor | f32Trunc | f32Nearest | f32Sqrt
     | f64Abs | f64Neg | f64Ceil | f64Floor | f64Trunc | f64Nearest | f64Sqrt
     | f32ConvertI32S | f32ConvertI32U | f32ConvertI64S | f32ConvertI64U
     | f64ConvertI32S | f64ConvertI32U | f64ConvertI64S | f64ConvertI64U
     | f32DemoteF64 | f64PromoteF32 =>
      simp only [physSig?, Option.some.injEq] at hSig; cases hSig
      simp only [checkInstruction] at hChk
      obtain ⟨pre', out', hF, hS', hO'⟩ := checkUnaryPhysical_map_abiKind hChk
      rw [hFall] at hF; cases hF
      rw [hStk] at hS'
      simp only [FirTalos.valueType] at hS'
      have hPreEq := append_cancel_right hS'
      rw [hO', ← hPreEq]; simp [abiKind, FirTalos.valueType, AbiKind.valueType]
  case i32WrapI64 k | i64ExtendI32S k | i64ExtendI32U k | i32Extend8S k | i32Extend16S k
     | i64Extend8S k | i64Extend16S k | i64Extend32S k
     | i32TruncF32S k | i32TruncF32U k | i32TruncSatF32S k | i32TruncSatF32U k
     | i32TruncF64S k | i32TruncF64U k | i32TruncSatF64S k | i32TruncSatF64U k
     | i64TruncF32S k | i64TruncF32U k | i64TruncSatF32S k | i64TruncSatF32U k
     | i64TruncF64S k | i64TruncF64U k | i64TruncSatF64S k | i64TruncSatF64U k =>
      simp only [physSig?, Option.some.injEq] at hSig; cases hSig
      simp only [checkInstruction] at hChk
      split at hChk
      · next hTy =>
          obtain ⟨pre', out', hF, hS', hO'⟩ := checkUnaryPhysical_map_abiKind hChk
          rw [hFall] at hF; cases hF
          rw [hStk] at hS'
          simp only [FirTalos.valueType] at hS'
          have hPreEq := append_cancel_right hS'
          have hk := valueType_beq_eq hTy
          rw [hO', ← hPreEq]; simp [abiKind, hk, FirTalos.valueType]
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hChk
  all_goals
      simp only [physSig?, Option.some.injEq] at hSig; cases hSig
      simp only [checkInstruction] at hChk
      obtain ⟨pre', out', hF, hS', hO'⟩ := checkBinaryPhysical_map_abiKind hChk
      rw [hFall] at hF; cases hF
      rw [hStk] at hS'
      simp only [FirTalos.valueType] at hS'
      have hPreEq := append_cancel_right hS'
      rw [hO', ← hPreEq]; simp [abiKind, FirTalos.valueType, AbiKind.valueType]

private theorem strictFlow_fallthrough_eq
    {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ls : LabelContext} {stk out : List Wasm.ValueType} {body : List Fir.Wasm.Instruction}
    (hFlow : StrictFlow m fn ls stk body out)
    {ts : List LabelTarget} {stkA outA : OperandStack} {flow : Flow}
    (hChk : checkInstructions (CheckContext.mk m fn
        (fn.params ++ fn.locals).toList none ts none) (some stkA) body = .ok flow)
    (hStk : stkA.map abiKind = stk)
    (hFall : flow.fallthrough = some outA) :
    outA.map abiKind = out := by
  induction hFlow generalizing ts stkA outA flow with
  | nil =>
      rw [checkInstructions_nil] at hChk
      cases hChk; cases hFall; exact hStk
  | flat hSig _ ih =>
      rw [checkInstructions_cons] at hChk
      obtain ⟨f1, hOne, hNext⟩ := bind_success hChk
      obtain ⟨f2, hTail, hEq⟩ := bind_success hNext
      cases hEq
      cases hF1 : f1.fallthrough with
      | none =>
          have hNone := checkInstructions_fallthrough_none_of_unreachable _ _ _ (hF1 ▸ hTail)
          simp [hNone] at hFall
      | some midA =>
          have hMid := flat_fallthrough_eq hSig hOne hStk hF1
          exact ih (flow := f2) (hF1 ▸ hTail) hMid hFall
  | block _ _ ihB ihR =>
      rw [checkInstructions_cons] at hChk
      obtain ⟨f1, hOne, hNext⟩ := bind_success hChk
      obtain ⟨f2, hTail, hEq⟩ := bind_success hNext
      cases hEq
      cases hF1 : f1.fallthrough with
      | none =>
          have hNone := checkInstructions_fallthrough_none_of_unreachable _ _ _ (hF1 ▸ hTail)
          simp [hNone] at hFall
      | some midA =>
          have hMidEq : midA = stkA := by
            simp only [checkInstruction] at hOne
            obtain ⟨bFlow, _, hOne1⟩ := bind_success hOne
            cases hBF : bFlow.fallthrough with
            | none =>
                simp only [hBF, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hOne1
                subst hOne1; simp only at hF1
                split at hF1
                · exact (Option.some.inj hF1).symm
                · cases hF1
            | some act =>
                simp only [hBF] at hOne1
                split at hOne1
                · simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hOne1
                  subst hOne1; simp only at hF1
                  split at hF1
                  · exact (Option.some.inj hF1).symm
                  · cases hF1
                · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hOne1
          subst hMidEq
          exact ihR (flow := f2) (hF1 ▸ hTail) hStk hFall
  | loop _ _ ihB ihR =>
      rw [checkInstructions_cons] at hChk
      obtain ⟨f1, hOne, hNext⟩ := bind_success hChk
      obtain ⟨f2, hTail, hEq⟩ := bind_success hNext
      cases hEq
      cases hF1 : f1.fallthrough with
      | none =>
          have hNone := checkInstructions_fallthrough_none_of_unreachable _ _ _ (hF1 ▸ hTail)
          simp [hNone] at hFall
      | some midA =>
          have hMidEq : midA = stkA := by
            simp only [checkInstruction] at hOne
            obtain ⟨bFlow, _, hOne1⟩ := bind_success hOne
            cases hBF : bFlow.fallthrough with
            | none =>
                simp only [hBF, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hOne1
                subst hOne1; simp only at hF1
                cases hF1
            | some act =>
                simp only [hBF] at hOne1
                split at hOne1
                · simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hOne1
                  subst hOne1; simp only at hF1
                  exact (Option.some.inj hF1).symm
                · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hOne1
          subst hMidEq
          exact ihR (flow := f2) (hF1 ▸ hTail) hStk hFall
  | @ifElse ls thn els rest pre out _ _ _ ihT ihE ihR =>
      rw [checkInstructions_cons] at hChk
      obtain ⟨f1, hOne, hNext⟩ := bind_success hChk
      obtain ⟨f2, hTail, hEq⟩ := bind_success hNext
      cases hEq
      cases hF1 : f1.fallthrough with
      | none =>
          have hNone := checkInstructions_fallthrough_none_of_unreachable _ _ _ (hF1 ▸ hTail)
          simp [hNone] at hFall
      | some midA =>
          have hMidMap : midA.map abiKind = pre := by
            simp only [checkInstruction] at hOne
            obtain ⟨branchIn, hPop, hOne1⟩ := bind_success hOne
            obtain ⟨_, _, hOne2⟩ := bind_success hOne1
            obtain ⟨_, _, hOne3⟩ := bind_success hOne2
            obtain ⟨ft, _, hOne4⟩ := bind_success hOne3
            simp only [Option.mapM_some, Functor.map, Except.map] at hPop
            cases hP : popKinds fn.name stkA [.uint32] with
            | error _ => simp [hP] at hPop
            | ok rem =>
                simp only [hP, Except.ok.injEq] at hPop
                subst hPop
                have hPR := popKinds_map_abiKind hP
                rw [hStk] at hPR
                simp only [List.map_cons, List.map_nil, abiKind, FirTalos.valueType,
                  AbiKind.valueType] at hPR
                have hRem := (append_cancel_right hPR).symm
                cases hFt : ft with
                | none =>
                    simp only [hFt, pure, Except.pure, Except.ok.injEq] at hOne4
                    subst hOne4; cases hF1
                | some act =>
                    simp only [hFt] at hOne4
                    split at hOne4
                    · next hEqv =>
                        simp only [pure, Except.pure, Except.ok.injEq] at hOne4
                        subst hOne4
                        simp only [Option.some.injEq] at hF1
                        subst hF1
                        simp only [stackEquivalent, Bool.and_eq_true] at hEqv
                        rw [map_abiKind_of_stackMatches hEqv.1, hRem]
                    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hOne4
          exact ihR (flow := f2) (hF1 ▸ hTail) hMidMap hFall
  | br _ _ _ =>
      rw [checkInstructions_cons] at hChk
      obtain ⟨f1, hOne, hNext⟩ := bind_success hChk
      obtain ⟨f2, hTail, hEq⟩ := bind_success hNext
      cases hEq
      have hNone1 : f1.fallthrough = none := by
        simp only [checkInstruction, pure, Except.pure, bind, Except.bind,
          throw, throwThe, MonadExceptOf.throw] at hOne
        repeat' first | split at hOne | cases hOne
        all_goals rfl
      have hNone := checkInstructions_fallthrough_none_of_unreachable _ _ _ (hNone1 ▸ hTail)
      simp [hNone] at hFall
  | ret _ _ =>
      rw [checkInstructions_cons] at hChk
      obtain ⟨f1, hOne, hNext⟩ := bind_success hChk
      obtain ⟨f2, hTail, hEq⟩ := bind_success hNext
      cases hEq
      have hNone1 : f1.fallthrough = none := by
        simp only [checkInstruction] at hOne
        split at hOne
        · simp only [pure, Except.pure, Except.ok.injEq] at hOne
          subst hOne; rfl
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hOne
      have hNone := checkInstructions_fallthrough_none_of_unreachable _ _ _ (hNone1 ▸ hTail)
      simp [hNone] at hFall
  | unreachable _ _ =>
      rw [checkInstructions_cons] at hChk
      obtain ⟨f1, hOne, hNext⟩ := bind_success hChk
      obtain ⟨f2, hTail, hEq⟩ := bind_success hNext
      cases hEq
      simp only [checkInstruction, pure, Except.pure, Except.ok.injEq] at hOne
      subst hOne
      have hNone := checkInstructions_fallthrough_none_of_unreachable _ _ _ hTail
      simp [hNone] at hFall

private theorem checkFuncStraight_of_strict
    {m : Fir.Wasm.Module} {spell : Name → String} {rows : List Wasm.Function}
    (checked : Fir.Wasm.validateModule m = .ok ())
    (hRows : m.functions.toList.mapM (FirTalos.function m) = .ok rows)
    {fn : Fir.Wasm.Function} {f : Wasm.Function}
    (hFnMem : fn ∈ m.functions.toList)
    (hFnOk : FirTalos.function m fn = .ok f)
    (hStrict : StrictBody m fn) :
    (adaptedModuleOf m spell rows).checkFuncStraight f = .ok () := by
  let target := adaptedModuleOf m spell rows
  have hValFn := validateFunction_ok_of_validateModule m fn checked hFnMem
  obtain ⟨_, _, flowIdx, hChkIdx, _, hMatchIdx⟩ := validateFunction_facts hValFn
  have hChkEq := checkInstructions_unindexed_eq_indexed m fn
    (localNamesNodup_of_validateFunction m fn hValFn) [] (some []) fn.body
  have hChkUnidx : checkInstructions
      (CheckContext.mk m fn (fn.params ++ fn.locals).toList none [] none)
      (some []) fn.body = .ok flowIdx := hChkEq.trans hChkIdx
  unfold FirTalos.function at hFnOk
  obtain ⟨wBody, hWBody, hFEq⟩ := bind_success hFnOk
  cases hFEq
  obtain ⟨out, hFlow⟩ := hStrict
  let initState : Wasm.CheckState :=
    { stack := []
      initialized := List.range (fn.params.toList.map (fun (entry : FVarId × AbiKind) => abiKind entry.snd)).length }
  obtain ⟨bodyState, hBodyStepNil, hBodyStack, hBodyEndUnr⟩ :=
    checkTypes_of_strictFlow (spell := spell) checked hRows hFlow hWBody
      (labels := [((fn.results.toList.map abiKind).length, some (fn.results.toList.map abiKind))])
      (by intro lbl d hd; simp [findLabel?] at hd) [] initState rfl
  have hBodyTypes : Wasm.Program.checkTypes target
      (fn.params.toList.map (fun (entry : FVarId × AbiKind) => abiKind entry.snd) ++
        fn.locals.toList.map (fun (entry : FVarId × AbiKind) => abiKind entry.snd))
      (fn.results.toList.map abiKind)
      [((fn.results.toList.map abiKind).length, some (fn.results.toList.map abiKind))]
      wBody initState = .ok (some bodyState) := by
    have hEq := hBodyStepNil.trans (checkTypes_nil target _ _ _ bodyState)
    simpa [target, List.append_nil, Function.comp_def] using hEq
  have hInit : ∀ i ∈ Wasm.Program.allInstrs (wBody ++ functionTerminal m fn),
      i.checkDefaultInit target = .ok () := by
    intro i hi
    rw [allInstrs_append, List.mem_append] at hi
    rcases hi with hi | hi
    · exact checkDefaultInit_of_instructions target hWBody i hi
    · rcases functionTerminal_cases m fn with hT | hT <;> rw [hT] at hi
      · simp [Wasm.Program.allInstrs] at hi
      · rw [allInstrs_cons] at hi
        have hEq : i = .unreachable := by simpa [Wasm.Program.allInstrs] using hi
        subst hEq; rfl
  unfold Wasm.Module.checkFuncStraight
  refine bind_except_ok ((forIn_list_except_ok_iff _ _).mpr hInit) ?_
  dsimp only
  have hTermDef : functionTerminal m fn =
      if flowIdx.fallthrough.isNone then
        match fn.body.getLast? with
        | some .ret | some .unreachable | some (.br _) => []
        | _ => [.unreachable]
      else [] := by
    unfold functionTerminal
    dsimp only
    rw [hChkUnidx]
    rfl
  have hFinishUnreach : ∀ (st : Wasm.CheckState),
      st.stack = [] → st.unreachable = true →
      (do
        let res ← st.requireArity (fn.results.toList.map abiKind).length
        for (actual, expected) in res.reverse.zip (fn.results.toList.map abiKind) do
          if !Wasm.checkedCompat target actual expected then throw "type mismatch") = .ok () := by
    intro st hS hU
    have hReq : st.requireArity (fn.results.toList.map abiKind).length =
        .ok (List.replicate (fn.results.toList.map abiKind).length none) := by
      simp [Wasm.CheckState.requireArity, hS, hU]
    rw [hReq]
    simp only [bind, Except.bind, List.reverse_replicate]
    have hLoop : ∀ (n : Nat) (ys : List Wasm.ValueType),
        (forIn (m := Except String) ((List.replicate n none).zip ys) PUnit.unit
          (fun p _ => do
            if !Wasm.checkedCompat target p.1 p.2 then throw "type mismatch"
            pure (.yield PUnit.unit))) = .ok () := by
      intro n
      induction n with
      | zero => intro ys; rfl
      | succ k ih =>
          intro ys
          cases ys with
          | nil => rfl
          | cons y yt =>
              rw [List.replicate_succ, List.zip_cons_cons, forIn_list_cons]
              dsimp only
              have hC : Wasm.checkedCompat target none y = true := rfl
              rw [hC]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                pure, Except.pure, bind, Except.bind]
              exact ih yt
    exact bind_except_ok (hLoop _ _) rfl
  cases hFall : flowIdx.fallthrough with
  | some stkA =>
      have hTerm : functionTerminal m fn = [] := by rw [hTermDef, hFall]; rfl
      rw [hTerm, List.append_nil]
      dsimp only [initState] at hBodyTypes
      rw [hBodyTypes]
      simp only [bind, Except.bind]
      have hOutEq : out = fn.results.toList.map abiKind := by
        have h1 := strictFlow_fallthrough_eq hFlow hChkUnidx rfl hFall
        have h2 := map_abiKind_of_stackMatches (hMatchIdx stkA hFall)
        exact h1.symm.trans h2
      rw [hOutEq] at hBodyStack
      have hReq : bodyState.requireArity (fn.results.toList.map abiKind).length =
          .ok ((fn.results.toList.map abiKind).reverse.map some) := by
        unfold Wasm.CheckState.requireArity
        cases bodyState.unreachable <;> simp [hBodyStack]
      rw [hReq]
      have hRevMap : (((fn.results.toList.map abiKind).reverse.map some).reverse) =
          (fn.results.toList.map abiKind).map some := by
        rw [← List.map_reverse, List.reverse_reverse]
      have hAllNum : ∀ t ∈ fn.results.toList.map abiKind, isNumeric t := by
        intro t ht; obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht; exact abiKind_isNumeric k
      have hLoop : ∀ (xs : List Wasm.ValueType),
          (∀ t ∈ xs, isNumeric t) →
          (forIn (m := Except String) ((xs.map some).zip xs) PUnit.unit
            (fun p _ => do
              if !Wasm.checkedCompat target p.1 p.2 then throw "type mismatch"
              pure (.yield PUnit.unit))) = .ok () := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x xt ih =>
            intro hN
            rw [List.map_cons, List.zip_cons_cons, forIn_list_cons]
            dsimp only
            have hC : Wasm.checkedCompat target (some x) x = true :=
              vtCompat_refl_of_isNumeric target (hN x (List.mem_cons_self ..))
            rw [hC]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              pure, Except.pure, bind, Except.bind]
            exact ih (fun t ht => hN t (List.mem_cons_of_mem _ ht))
      dsimp only [bind, Except.bind]
      rw [hRevMap]
      exact bind_except_ok (hLoop _ hAllNum) rfl
  | none =>
      rw [hTermDef, hFall]
      simp only [Option.isNone_none, ↓reduceIte]
      have hViaUnreach :
          (do
            let some finalState ←
                Wasm.Program.checkTypes target
                  (fn.params.toList.map (fun (entry : FVarId × AbiKind) => abiKind entry.snd) ++
                    fn.locals.toList.map (fun (entry : FVarId × AbiKind) => abiKind entry.snd))
                  (fn.results.toList.map abiKind)
                  [((fn.results.toList.map abiKind).length, some (fn.results.toList.map abiKind))]
                  (wBody ++ [Wasm.Instruction.unreachable]) initState
              | return ()
            let results ← finalState.requireArity (fn.results.toList.map abiKind).length
            for (actual, expected) in results.reverse.zip (fn.results.toList.map abiKind) do
              if !Wasm.checkedCompat target actual expected then throw "type mismatch") = .ok () := by
        obtain ⟨uState, hUStep, _, _⟩ :=
          checkTypes_of_strictFlow (spell := spell) checked hRows hFlow hWBody
            (labels := [((fn.results.toList.map abiKind).length, some (fn.results.toList.map abiKind))])
            (by intro lbl d hd; simp [findLabel?] at hd) [Wasm.Instruction.unreachable] initState rfl
        have hApp : Wasm.Program.checkTypes target
            (fn.params.toList.map (fun (entry : FVarId × AbiKind) => abiKind entry.snd) ++
              fn.locals.toList.map (fun (entry : FVarId × AbiKind) => abiKind entry.snd))
            (fn.results.toList.map abiKind)
            [((fn.results.toList.map abiKind).length, some (fn.results.toList.map abiKind))]
            (wBody ++ [Wasm.Instruction.unreachable]) initState =
            .ok (some { uState with stack := [], unreachable := true }) := by
          have hUStep' : Wasm.Program.checkTypes target
              (fn.params.toList.map (fun (entry : FVarId × AbiKind) => abiKind entry.snd) ++
                fn.locals.toList.map (fun (entry : FVarId × AbiKind) => abiKind entry.snd))
              (fn.results.toList.map abiKind)
              [((fn.results.toList.map abiKind).length, some (fn.results.toList.map abiKind))]
              (wBody ++ [Wasm.Instruction.unreachable]) initState =
              Wasm.Program.checkTypes target
                (fn.params.toList.map (fun (entry : FVarId × AbiKind) => abiKind entry.snd) ++
                  fn.locals.toList.map (fun (entry : FVarId × AbiKind) => abiKind entry.snd))
                (fn.results.toList.map abiKind)
                [((fn.results.toList.map abiKind).length, some (fn.results.toList.map abiKind))]
                [Wasm.Instruction.unreachable] uState := by
            simpa [target, Function.comp_def] using hUStep
          refine hUStep'.trans ?_
          conv_lhs => rw [Wasm.Program.checkTypes.eq_def]
          dsimp only
          simp only [pure, Except.pure, bind, Except.bind]
          exact checkTypes_nil target _ _ _ { uState with stack := [], unreachable := true }
        rw [hApp]
        exact hFinishUnreach { uState with stack := [], unreachable := true } rfl rfl
      cases hLast : fn.body.getLast? with
      | none => exact hViaUnreach
      | some last =>
          cases last
          case ret =>
              rw [List.append_nil]
              dsimp only [initState] at hBodyTypes
              rw [hBodyTypes]
              have ⟨hS, hU⟩ := hBodyEndUnr (Or.inl hLast)
              exact hFinishUnreach bodyState hS hU
          case unreachable =>
              rw [List.append_nil]
              dsimp only [initState] at hBodyTypes
              rw [hBodyTypes]
              have ⟨hS, hU⟩ := hBodyEndUnr (Or.inr hLast)
              exact hFinishUnreach bodyState hS hU
          case br lbl =>
              have hNe : fn.body ≠ [] := by intro hE; rw [hE] at hLast; simp at hLast
              have hL : fn.body.getLast hNe = .br lbl := by
                rw [List.getLast?_eq_some_getLast hNe] at hLast; exact Option.some.inj hLast
              have hSplit : fn.body = fn.body.dropLast ++ [.br lbl] := by
                rw [← hL, List.dropLast_append_getLast hNe]
              rw [hSplit] at hWBody
              obtain ⟨_, _, _, hQ, _⟩ := instructions_split hWBody
              rw [FirTalos.instructions] at hQ
              simp only [FirTalos.instruction, findLabel?, throw, throwThe, MonadExceptOf.throw,
                bind, Except.bind] at hQ
              cases hQ
          all_goals exact hViaUnreach

/-! ### Part 1 Main Theorems: `validate_of_strict` and `adapt_ok_of_validateModule` -/

/-- Direct proof of `Wasm.Module.validate` on `adaptedModuleOf m spell rows` from
symbolic validation, interface export uniqueness, and `StrictBody`. -/
theorem validate_of_strict {m : Fir.Wasm.Module} {spell : Name → String}
    {rows : List Wasm.Function}
    (checked : Fir.Wasm.validateModule m = .ok ())
    (hRows : m.functions.toList.mapM (FirTalos.function m) = .ok rows)
    (hUnique : ExportsUnique m spell)
    (hStrict : ∀ fn ∈ m.functions.toList, StrictBody m fn) :
    (adaptedModuleOf m spell rows).validate = .ok () := by
  let target := adaptedModuleOf m spell rows
  have hIf : target.checkInterface = .ok () := checkInterface_of_valid hRows hUnique
  have hTabs : (forIn (m := Except String) target.tables.zipIdx PUnit.unit fun p _ => do
      p.1.checkLimits
      if p.2 ≥ target.importedTables.length then p.1.checkDefaultableElement
      pure (.yield PUnit.unit)) = .ok () := rfl
  have hMem : ∀ (memory : Wasm.MemDecl), target.memory = some memory →
      (forIn (m := Except String) memory.data PUnit.unit fun segment _ => do
        segment.checkMemoryRef target
        match segment.offset with
        | none => pure ()
        | some _ =>
            let some selectedMemory := target.memoryDecl? segment.memIdx
              | throw "unknown memory"
            target.checkSegmentOffset segment.offsetType segment.offsetExpr
              segment.offsetExprPresent selectedMemory.addressType
        pure (.yield PUnit.unit)) = .ok () := by
    intro memory hMemEq
    cases hM : m.memory with
    | none => simp [target, adaptedModuleOf, hM] at hMemEq
    | some mem =>
        have hMemDef : memory =
            { pagesMin := mem.pagesMin
              pagesMax := mem.pagesMax
              data := m.dataSegments.toList.map dataSegment } := by
          simp only [target, adaptedModuleOf, hM, Option.map_some, Option.some.injEq] at hMemEq
          exact hMemEq.symm
        subst hMemDef
        have hEq : (forIn (m := Except String) (m.dataSegments.toList.map dataSegment) PUnit.unit
            fun segment _ => do
              segment.checkMemoryRef target
              match segment.offset with
              | none => pure ()
              | some _ =>
                  let some selectedMemory := target.memoryDecl? segment.memIdx
                    | throw "unknown memory"
                  target.checkSegmentOffset segment.offsetType segment.offsetExpr
                    segment.offsetExprPresent selectedMemory.addressType
              pure (.yield PUnit.unit)) =
            (forIn (m := Except String) (m.dataSegments.toList.map dataSegment) PUnit.unit
              fun _ _ => do (pure () : Except String Unit); pure (.yield PUnit.unit)) := by
          apply forIn_list_congr
          intro seg hSeg _
          obtain ⟨ds, _, rfl⟩ := List.mem_map.mp hSeg
          simp [dataSegment, Wasm.DataSegment.checkMemoryRef, Wasm.Module.memoryDecl?,
            Wasm.MemDecl.addressType, Wasm.Module.vtCompat, Wasm.Module.checkSegmentOffset, target, adaptedModuleOf, hM,
            bind, Except.bind, pure, Except.pure]
        rw [hEq]
        have hYieldOk : ∀ (xs : List Wasm.DataSegment),
            (forIn (m := Except String) xs PUnit.unit fun _ _ => pure (.yield PUnit.unit)) = .ok () := by
          intro xs; induction xs with
          | nil => rfl
          | cons _ _ ih => rw [forIn_list_cons]; exact ih
        exact hYieldOk _
  have hElems : (forIn (m := Except String) target.elements PUnit.unit fun segment _ => do
      segment.checkTableRef target
      for functionIndex in segment.funcs do
        match functionIndex with
        | none => pure ()
        | some index =>
            if (target.funcSig? index).isNone then throw "unknown function"
      let segmentType := segment.valueType
      if !segment.plainItemsFit target segmentType then throw "type mismatch"
      for expression in segment.exprs do
        target.checkConstProgram expression segmentType
      match segment.offset with
      | none => pure ()
      | some _ =>
          let some tableIndex := segment.tableIdx | throw "unknown table"
          let some table := target.tableDecl? tableIndex | throw "unknown table"
          if !target.storedRefCompat segmentType table.elemType then throw "type mismatch"
          target.checkSegmentOffset segment.offsetType segment.offsetExpr
            segment.offsetExprPresent table.addressType
      pure (.yield PUnit.unit)) = .ok () := rfl
  have hYieldOk : ∀ {α : Type} (xs : List α),
      (forIn (m := Except String) xs PUnit.unit fun _ _ => pure (.yield PUnit.unit)) = .ok () := by
    intro α xs; induction xs with
    | nil => rfl
    | cons _ _ ih => rw [forIn_list_cons]; exact ih
  have hGlob1 : (forIn (m := Except String) target.globals PUnit.unit fun global _ => do
      if global.sourceInit.isNone && global.initExpr.isEmpty &&
          !target.vtCompat global.init.toValueType global.valueType then
        throw "type mismatch"
      match global.init with
      | .funcref (some functionIndex) =>
          if (target.funcSig? functionIndex).isNone then throw "unknown function"
      | _ => pure ()
      pure (.yield PUnit.unit)) = .ok () := by
    refine (forIn_list_congr target.globals PUnit.unit _
      (fun _ _ => pure (.yield PUnit.unit)) ?_).trans (hYieldOk _)
    intro g hg _
    obtain ⟨hSI, hIE, hDT, _, hNum, hNoFR⟩ := globalDecls_fields hg
    have hVT : g.valueType = g.init.toValueType := by
      simp [Wasm.GlobalDecl.valueType, hDT]
    have hCompat : target.vtCompat g.init.toValueType g.valueType = true := by
      rw [hVT]; exact vtCompat_refl_of_isNumeric target hNum
    cases hI : g.init with
    | funcref opt =>
        cases opt with
        | none =>
            rw [hI] at hCompat
            simp only [hSI, hIE, hCompat, Option.isNone_none, List.isEmpty_nil,
              Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              pure, Except.pure]
        | some idx => exact False.elim (hNoFR idx hI)
    | _ =>
        rw [hI] at hCompat
        simp only [hSI, hIE, hCompat, Option.isNone_none, List.isEmpty_nil,
          Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          pure, Except.pure]
  have hGlob2 : (forIn (m := Except String) target.globals.zipIdx PUnit.unit fun p _ => do
      match p.1.sourceInit with
      | none => pure ()
      | some program =>
        if !program.isConstExpr then throw "constant expression required"
        target.checkFuncStraight { body := program, results := [p.1.valueType] }
        for instruction in program.allInstrs do
          match instruction with
          | .globalGet referencedIndex =>
            if referencedIndex ≥ p.2 then throw "unknown global"
            match target.globals[referencedIndex]? with
            | some referenced =>
              if referenced.isMut then throw "constant expression required"
            | none => throw "unknown global"
          | _ => pure ()
      pure (.yield PUnit.unit)) = .ok () := by
    refine (forIn_list_congr target.globals.zipIdx PUnit.unit _
      (fun _ _ => pure (.yield PUnit.unit)) ?_).trans (hYieldOk _)
    intro p hp _
    have hMem : p.1 ∈ globalDecls m := by
      obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hp
      have hLen : i < (globalDecls m).length := by simpa [target, adaptedModuleOf] using hi
      have hP1 : p.1 = (globalDecls m)[i] := by
        have := congrArg Prod.fst hAt
        simpa [target, adaptedModuleOf] using this.symm
      rw [hP1]; exact List.getElem_mem hLen
    obtain ⟨hSI, _⟩ := globalDecls_fields hMem
    simp [hSI, pure, Except.pure]
  have hGc : (forIn (m := Except String) target.gcTypes PUnit.unit fun td _ => do
      match td.super with
      | none => pure ()
      | some s =>
        if s ≥ target.gcTypes.length then throw "unknown type"
        let sup := target.gcTypes[s]!
        if sup.«final» then throw "sub type"
        if !td.comp.structSubtype sup.comp then throw "sub type"
      pure (.yield PUnit.unit)) = .ok () := rfl
  have hStep2 : (forIn (m := Except String) target.funcs PUnit.unit fun f _ => do
      for i in f.body.allInstrs do
        for t in i.gcTypeRefs do
          if t ≥ target.gcTypes.length then throw "unknown type"
        target.checkValueTypeRefs i.valueTypeRefs
        i.checkBulkMemoryRefs target
        i.checkTableSegmentRefs target
        i.checkGlobalRefs target
        i.checkLocalRefs (f.params.length + f.locals.length)
        i.checkFunctionRefs target
        i.checkIndirectCallTable target
        i.checkElementTypes target
        i.checkSimdImmediates
        i.checkSelectAnnotation
        match i with
        | .gc (.structSet t fld) =>
          match target.structField? t fld with
          | some ft => if !ft.isMut then throw "immutable field"
          | none    => throw "unknown type"
        | .gc (.arraySet t) | .gc (.arrayFill t) | .gc (.arrayInitElem t _) =>
          match target.arrayElem? t with
          | some ft => if !ft.isMut then throw "immutable array"
          | none    => throw "unknown type"
        | .gc (.arrayInitData t _) =>
          match target.arrayElem? t with
          | none => throw "unknown type"
          | some ft =>
            if !ft.isMut then throw "immutable array"
            match ft.storage with
            | .packed _ => pure ()
            | .val .i32 | .val .i64 | .val .f32 | .val .f64 | .val .v128 => pure ()
            | _ => throw "array type is not numeric or vector"
        | .gc (.arrayCopy destinationType sourceType) =>
          let destination ← match target.arrayElem? destinationType with
            | some fieldType => pure fieldType
            | none => throw "unknown type"
          let source ← match target.arrayElem? sourceType with
            | some fieldType => pure fieldType
            | none => throw "unknown type"
          if !destination.isMut then throw "immutable array"
          if destination.storage != source.storage then
            throw "array types do not match"
        | _ => pure ()
      pure (.yield PUnit.unit)) = .ok () := by
    rw [forIn_list_except_ok_iff]
    intro f hf
    have hCon := forIn_list_congr f.body.allInstrs PUnit.unit _ _
      (fun i _ _ => step2_body_eq_checkInstrImmediates target (f.params.length + f.locals.length) i)
    refine hCon.trans ((forIn_list_except_ok_iff f.body.allInstrs _).mpr ?_)
    intro i hi
    obtain ⟨fn, hFnMem, hFnOk⟩ := mapM_mem_source hRows hf
    have hValFn := validateFunction_ok_of_validateModule m fn checked hFnMem
    obtain ⟨_, hChk⟩ := checkInstructions_ok_of_validateFunction m fn hValFn
    unfold FirTalos.function at hFnOk
    obtain ⟨wBody, hWBody, hFEq⟩ := bind_success hFnOk
    cases hFEq
    simp only [List.length_map, Array.length_toList] at hi ⊢
    rw [allInstrs_append, List.mem_append] at hi
    rcases hi with hInBody | hInTerm
    · exact checkInstrImmediates_of_instructions (spell := spell) checked hRows hChk hWBody i hInBody
    · rcases functionTerminal_cases m fn with hNil | hUnr
      · rw [hNil] at hInTerm; simp [Wasm.Program.allInstrs] at hInTerm
      · rw [hUnr] at hInTerm
        have hEqUnr : i = .unreachable := by
          rw [allInstrs_cons] at hInTerm
          simpa [Wasm.Program.allInstrs] using hInTerm
        subst hEqUnr
        exact checkInstrImmediates_unreachable target _
  have hGlob3 : (forIn (m := Except String) target.globals PUnit.unit fun g _ => do
      if !g.initExpr.isEmpty && !g.initExpr.isConstExpr then
        throw "constant expression required"
      pure (.yield PUnit.unit)) = .ok () := by
    refine (forIn_list_congr target.globals PUnit.unit _
      (fun _ _ => pure (.yield PUnit.unit)) ?_).trans (hYieldOk _)
    intro g hg _
    obtain ⟨_, hIE, _⟩ := globalDecls_fields hg
    simp [hIE, pure, Except.pure]
  have hStep4 : (forIn (m := Except String) target.funcs PUnit.unit fun f _ => do
      Wasm.Program.checkBranchDepth 0 f.body
      target.checkFuncStraight f
      pure (.yield PUnit.unit)) = .ok () := by
    have hAssoc : (forIn (m := Except String) target.funcs PUnit.unit fun f _ => do
        Wasm.Program.checkBranchDepth 0 f.body
        target.checkFuncStraight f
        pure (.yield PUnit.unit)) =
      (forIn (m := Except String) target.funcs PUnit.unit fun f _ => do
        (do Wasm.Program.checkBranchDepth 0 f.body; target.checkFuncStraight f)
        pure (.yield PUnit.unit)) :=
      forIn_list_congr target.funcs PUnit.unit _ _ (fun g _ _ => by
        cases Wasm.Program.checkBranchDepth 0 g.body <;> cases target.checkFuncStraight g <;> rfl)
    rw [hAssoc, forIn_list_except_ok_iff]
    intro f hf
    obtain ⟨fn, hFnMem, hFnOk⟩ := mapM_mem_source hRows hf
    have hDepth := checkBranchDepth_of_function hFnOk
    have hStraight := checkFuncStraight_of_strict (spell := spell) checked hRows hFnMem hFnOk
      (hStrict fn hFnMem)
    exact bind_except_ok hDepth hStraight
  have hTail : validateFromElements target = .ok () := by
    unfold validateFromElements
    refine bind_except_ok hElems ?_
    dsimp only
    refine bind_except_ok hGlob1 (bind_except_ok hGlob2 (bind_except_ok hGc
      (bind_except_ok hStep2 (bind_except_ok hGlob3 ?_))))
    have hDoUnit : ∀ e : Except String Unit, (do e; pure ()) = e := by
      intro e; cases e with | error _ => rfl | ok u => cases u; rfl
    rw [hDoUnit]
    exact hStep4
  have hIndices : target.checkValueTypeIndices = .ok () := by
    unfold Wasm.Module.checkValueTypeIndices
    refine bind_except_ok (x := PUnit.unit) rfl (bind_except_ok (x := PUnit.unit) rfl
      (bind_except_ok (x := PUnit.unit) rfl
        (bind_except_ok ((forIn_list_except_ok_iff target.imports _).mpr ?_)
          (bind_except_ok ((forIn_list_except_ok_iff target.funcs _).mpr ?_)
            (bind_except_ok (x := PUnit.unit) ?_ (bind_except_ok (x := PUnit.unit) rfl
              (bind_except_ok (x := PUnit.unit) rfl ?_)))))))
    · intro imp hImp
      obtain ⟨source, _, rfl⟩ := List.mem_map.mp hImp
      apply checkValueTypeRefs_of_numeric
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact abiKinds_numeric source.signature.params.toList (fun k => k) t
          (by simpa [importDecl] using ht)
      · exact abiKinds_numeric source.signature.results.toList (fun k => k) t
          (by simpa [importDecl] using ht)
    · intro f hf
      obtain ⟨fn, _, hFnOk⟩ := mapM_mem_source hRows hf
      unfold FirTalos.function at hFnOk
      obtain ⟨_, _, hFEq⟩ := bind_success hFnOk
      cases hFEq
      apply checkValueTypeRefs_of_numeric
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht <;> exact abiKinds_numeric _ _ t ht
      · exact abiKinds_numeric _ (fun k => k) t ht
    · refine (forIn_list_congr target.globals PUnit.unit _
        (fun _ _ => pure (.yield PUnit.unit)) ?_).trans (hYieldOk _)
      intro g hg _
      obtain ⟨hSI, hIE, hDT, _, hNum, _⟩ := globalDecls_fields hg
      have hVT : g.valueType = g.init.toValueType := by simp [Wasm.GlobalDecl.valueType, hDT]
      have hRef : target.checkValueTypeRef g.valueType = .ok () :=
        checkValueTypeRef_of_numeric target (hVT ▸ hNum)
      simp [hSI, hIE, hRef, allInstrs_empty, bind, Except.bind, pure, Except.pure]
    · refine bind_except_ok (x := PUnit.unit) ?_ rfl
      cases hM : m.memory with
      | none =>
          have hMemList : target.memory.toList = [] := by simp [target, adaptedModuleOf, hM]
          rw [hMemList]; rfl
      | some mem =>
          have hSegs := (forIn_list_congr (m.dataSegments.toList.map dataSegment) PUnit.unit
            (fun segment _ => do
              for instruction in segment.offsetExpr.allInstrs do
                target.checkValueTypeRefs instruction.valueTypeRefs
              pure (.yield PUnit.unit))
            (fun _ _ => pure (.yield PUnit.unit)) (fun segment hSeg _ => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hSeg
              simp [dataSegment, allInstrs_empty, bind, Except.bind, pure, Except.pure])).trans (hYieldOk _)
          have hMemList : target.memory.toList =
              [{ pagesMin := mem.pagesMin, pagesMax := mem.pagesMax,
                 data := m.dataSegments.toList.map dataSegment }] := by
            simp [target, adaptedModuleOf, hM]
          rw [hMemList, forIn_list_cons]
          simp only [bind, Except.bind, pure, Except.pure] at hSegs ⊢
          rw [hSegs]; rfl
  have hMems : (forIn (m := Except String) (target.memory.toList ++ target.extraMemories)
      PUnit.unit fun memory _ => do
        memory.checkLimits
        pure (.yield PUnit.unit)) = .ok () := by
    rw [forIn_list_except_ok_iff]
    intro memory hMemory
    cases hM : m.memory with
    | none => simp [target, adaptedModuleOf, hM] at hMemory
    | some mem =>
        obtain ⟨hMin, hMax⟩ := memoryLimits_of_validateModule checked hM
        simp only [target, adaptedModuleOf, hM, Option.map_some, Option.toList_some,
          List.append_nil, List.mem_singleton] at hMemory
        subst hMemory
        cases hMost : mem.pagesMax with
        | none => simp [Wasm.MemDecl.checkLimits, Nat.not_lt.mpr hMin]
        | some most =>
            obtain ⟨hLe, hMost'⟩ := hMax most hMost
            simp [Wasm.MemDecl.checkLimits, Nat.not_lt.mpr hMin, Nat.not_lt.mpr hLe,
              Nat.not_lt.mpr hMost']
  have hDWM : target.dataWithoutMemory = false := rfl
  change target.validate = .ok ()
  unfold Wasm.Module.validate
  refine bind_except_ok hIf (bind_except_ok hIndices (bind_except_ok hTabs
    (bind_except_ok hMems ?_)))
  simp only [hDWM, Bool.false_eq_true, ↓reduceIte]
  cases hMemOpt : target.memory with
  | none =>
      exact hTail
  | some memory =>
      exact bind_except_ok (hMem memory hMemOpt) hTail

/-- Part 1 main theorem: every symbolically valid `Fir.Wasm.Module` whose
spelled exports are unique and whose functions obey `StrictBody` adapts
cleanly through `FirTalos.adapt` with zero `.targetValidation` escape. -/
theorem adapt_ok_of_validateModule {m : Fir.Wasm.Module} {spell : Name → String}
    (checked : Fir.Wasm.validateModule m = .ok ())
    (hUnique : ExportsUnique m spell)
    (hStrict : ∀ fn ∈ m.functions.toList, StrictBody m fn) :
    ∃ a, FirTalos.adapt m spell = .ok a := by
  obtain ⟨rows, hRows, hEq⟩ := HostedSteps.adapt_of_checked spell checked
  have hVal : (adaptedModuleOf m spell rows).validate = .ok () :=
    validate_of_strict checked hRows hUnique hStrict
  refine ⟨{ wasmModule := adaptedModuleOf m spell rows
            sourceMap := {
              functionOrigins :=
                m.imports.map (FunctionOrigin.import ·.key) ++
                m.functions.map (FunctionOrigin.definition ·.name) } }, ?_⟩
  rw [hEq]
  change (match (adaptedModuleOf m spell rows).validate with | .ok _ => _ | .error _ => _) = _
  rw [hVal]
  rfl

/-- Specialization for unlinked modules (`m.memory = none`) with an injective
export spelling (such as `Fir.Wasm.Symbol.spelling`): export uniqueness is
discharged automatically from `validateModule`. -/
theorem adapt_ok_of_validateModule_noMemory {m : Fir.Wasm.Module} {spell : Name → String}
    (checked : Fir.Wasm.validateModule m = .ok ())
    (hNoMem : m.memory = none)
    (hInj : Function.Injective spell)
    (hStrict : ∀ fn ∈ m.functions.toList, StrictBody m fn) :
    ∃ a, FirTalos.adapt m spell = .ok a :=
  adapt_ok_of_validateModule checked (exportsUnique_of_noMemory_inj checked hNoMem hInj) hStrict

end FirTalos.HostedValidate
