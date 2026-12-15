import FirBlueprint.Targets.PapScanAdmission
import FirTalos.Adapter
import FirTalos.ConcreteRuntimeAlignment

/-! Physical adapted import table length and per-slot `Wasm.FuncType` signatures
for the filtered pair module `pairModule q` across arbitrary reference-count
schedules. -/

set_option autoImplicit false

open Lean Fir.Wasm FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem pairModule_imports_eq (q : Invocation) :
    (pairModule q).imports = (pairModule q).runtimeOperations.mapIdx runtimeImport :=
  rfl

/-- Any successful `FirTalos.adapt (pairModule q)` preserves the exact adapted
import list `(pairModule q).imports.toList.map FirTalos.importDecl`. -/
theorem pairModule_adapt_imports_eq (q : Invocation) {target : AdaptedModule}
    (hAdapt : FirTalos.adapt (pairModule q) = .ok target) :
    target.wasmModule.imports = (pairModule q).imports.toList.map FirTalos.importDecl := by
  obtain ⟨_, _, hLayout⟩ := adapt_preserves_module_layout hAdapt
  exact congrArg Wasm.Module.imports hLayout

/-- The adapted physical import list of `pairModule q` has the same length as
`(pairModule q).imports`. -/
theorem pairModule_adaptedImports_length (q : Invocation) :
    ((pairModule q).imports.toList.map FirTalos.importDecl).length =
      (pairModule q).imports.size := by
  simp only [List.length_map, Array.length_toList]

/-- Exact length of the adapted physical import list of `pairModule q`:
the 4 fixed projection-dispatch imports plus one per distinct scheduled
`(Bool × Nat)` count step. -/
theorem pairModule_adaptedImports_length_eq (q : Invocation) :
    ((pairModule q).imports.toList.map FirTalos.importDecl).length =
      4 + q.steps.eraseDups.length := by
  rw [pairModule_adaptedImports_length, pairModule_imports_size_eq]

/-- In any physical `Wasm.Module` carrying the adapted imports of `pairModule q`,
a runtime operation at slot `i` of `(pairModule q).runtimeOperations` has its
exact adapted `Wasm.FuncType` at `m.funcSig? i`. -/
theorem pairModule_funcSig?_of_runtimeOp_at (q : Invocation) {m : Wasm.Module}
    (hImp : m.imports = (pairModule q).imports.toList.map FirTalos.importDecl)
    {i : Nat} {op : RuntimeOp}
    (hOp : (pairModule q).runtimeOperations[i]? = some op) :
    m.funcSig? i = some
      { params := op.signature.params.toList.map FirTalos.abiKind
        results := op.signature.results.toList.map FirTalos.abiKind } := by
  obtain ⟨hiOps, hOpEq⟩ := Array.getElem?_eq_some_iff.mp hOp
  have hiImp : i < (pairModule q).imports.size := by
    simpa [pairModule_imports_eq] using hiOps
  have hAt : (pairModule q).imports[i]? = some (runtimeImport i op) := by
    rw [Array.getElem?_eq_getElem hiImp]
    simp [pairModule_imports_eq, hOpEq]
  have hPhysImp : m.imports[i]? = some (FirTalos.importDecl (runtimeImport i op)) := by
    rw [hImp, List.getElem?_map]
    have hAtList : (pairModule q).imports.toList[i]? = some (runtimeImport i op) := by
      simpa using hAt
    rw [hAtList]
    rfl
  simp only [Wasm.Module.funcSig?, hPhysImp, FirTalos.importDecl, runtimeImport]

/-- Every in-bounds import slot `i < (pairModule q).imports.size` matches the
runtime operation at `(pairModule q).runtimeOperations[i]?` and carries its
exact physical `Wasm.FuncType` in any `Wasm.Module` with the adapted imports of
`pairModule q`. -/
theorem pairModule_funcSig?_slot (q : Invocation) {m : Wasm.Module}
    (hImp : m.imports = (pairModule q).imports.toList.map FirTalos.importDecl)
    {i : Nat} (hi : i < (pairModule q).imports.size) :
    ∃ op, (pairModule q).runtimeOperations[i]? = some op ∧
      m.funcSig? i = some
        { params := op.signature.params.toList.map FirTalos.abiKind
          results := op.signature.results.toList.map FirTalos.abiKind } := by
  have hiOps : i < (pairModule q).runtimeOperations.size := by
    simpa [pairModule_imports_eq] using hi
  have hOp : (pairModule q).runtimeOperations[i]? =
      some ((pairModule q).runtimeOperations[i]'hiOps) :=
    Array.getElem?_eq_getElem hiOps
  exact ⟨_, hOp, pairModule_funcSig?_of_runtimeOp_at q hImp hOp⟩

/-- Any runtime operation resolved by `FirTalos.callIndex?` in `pairModule q`
has its exact physical `Wasm.FuncType` in any `Wasm.Module` carrying the
adapted imports of `pairModule q`. -/
theorem pairModule_funcSig?_of_callIndex (q : Invocation) {m : Wasm.Module}
    (hImp : m.imports = (pairModule q).imports.toList.map FirTalos.importDecl)
    {op : RuntimeOp} {idx : Nat}
    (hCall : FirTalos.callIndex? (pairModule q) (.runtime op) = some idx) :
    m.funcSig? idx = some
      { params := op.signature.params.toList.map FirTalos.abiKind
        results := op.signature.results.toList.map FirTalos.abiKind } := by
  obtain ⟨imp, hAt, hKey⟩ := runtimeImport_at_of_callIndex hCall
  obtain ⟨hLt, hEq⟩ := Array.getElem?_eq_some_iff.mp hAt
  have hLtOps : idx < (pairModule q).runtimeOperations.size := by
    simpa [pairModule_imports_eq] using hLt
  have hImpEq : imp = runtimeImport idx ((pairModule q).runtimeOperations[idx]'hLtOps) := by
    rw [← hEq]
    simp [pairModule_imports_eq]
  have hOpEq : (pairModule q).runtimeOperations[idx]'hLtOps = op := by
    rw [hImpEq] at hKey
    simpa [runtimeImport] using hKey
  have hOpAt : (pairModule q).runtimeOperations[idx]? = some op := by
    rw [Array.getElem?_eq_getElem hLtOps, hOpEq]
  exact pairModule_funcSig?_of_runtimeOp_at q hImp hOpAt

/-- Concrete physical signature of `partialOp `project`: `[i32] -> [i32]`. -/
theorem pairModule_funcSig?_partialOp (q : Invocation) {m : Wasm.Module}
    (hImp : m.imports = (pairModule q).imports.toList.map FirTalos.importDecl)
    {idx : Nat}
    (hCall : FirTalos.callIndex? (pairModule q) (.runtime (partialOp `project)) = some idx) :
    m.funcSig? idx = some { params := [.i32], results := [.i32] } := by
  simpa [partialOp, RuntimeOp.signature, FirTalos.abiKind, AbiKind.valueType, FirTalos.valueType]
    using pairModule_funcSig?_of_callIndex q hImp hCall

/-- Concrete physical signature of `.closureMatches `project 2 fixed`:
`[i32] -> [i32]`. -/
theorem pairModule_funcSig?_closureMatches (q : Invocation) {m : Wasm.Module}
    (hImp : m.imports = (pairModule q).imports.toList.map FirTalos.importDecl)
    {fixed idx : Nat}
    (hCall : FirTalos.callIndex? (pairModule q) (.runtime (.closureMatches `project 2 fixed)) =
      some idx) :
    m.funcSig? idx = some { params := [.i32], results := [.i32] } := by
  simpa [RuntimeOp.signature, FirTalos.abiKind, AbiKind.valueType, FirTalos.valueType]
    using pairModule_funcSig?_of_callIndex q hImp hCall

/-- Concrete physical signature of `fieldOp `project`: `[i32] -> [i32]`. -/
theorem pairModule_funcSig?_fieldOp (q : Invocation) {m : Wasm.Module}
    (hImp : m.imports = (pairModule q).imports.toList.map FirTalos.importDecl)
    {idx : Nat}
    (hCall : FirTalos.callIndex? (pairModule q) (.runtime (fieldOp `project)) = some idx) :
    m.funcSig? idx = some { params := [.i32], results := [.i32] } := by
  simpa [fieldOp, RuntimeOp.signature, FirTalos.abiKind, AbiKind.valueType, FirTalos.valueType]
    using pairModule_funcSig?_of_callIndex q hImp hCall

/-- Concrete physical signature of `.inc n true`: `[i32] -> []`. -/
theorem pairModule_funcSig?_inc (q : Invocation) {m : Wasm.Module}
    (hImp : m.imports = (pairModule q).imports.toList.map FirTalos.importDecl)
    {n idx : Nat}
    (hCall : FirTalos.callIndex? (pairModule q) (.runtime (.inc n true)) = some idx) :
    m.funcSig? idx = some { params := [.i32], results := [] } := by
  simpa [RuntimeOp.signature, FirTalos.abiKind, AbiKind.valueType, FirTalos.valueType]
    using pairModule_funcSig?_of_callIndex q hImp hCall

/-- Concrete physical signature of `.dec n true none`: `[i32] -> []`. -/
theorem pairModule_funcSig?_dec (q : Invocation) {m : Wasm.Module}
    (hImp : m.imports = (pairModule q).imports.toList.map FirTalos.importDecl)
    {n idx : Nat}
    (hCall : FirTalos.callIndex? (pairModule q) (.runtime (.dec n true none)) = some idx) :
    m.funcSig? idx = some { params := [.i32], results := [] } := by
  simpa [RuntimeOp.signature, FirTalos.abiKind, AbiKind.valueType, FirTalos.valueType]
    using pairModule_funcSig?_of_callIndex q hImp hCall

/-- Concrete physical signature of any scheduled reference-count step operation:
`[i32] -> []`. -/
theorem pairModule_funcSig?_step (q : Invocation) {m : Wasm.Module}
    (hImp : m.imports = (pairModule q).imports.toList.map FirTalos.importDecl)
    {step : Bool × Nat} {idx : Nat}
    (hCall : FirTalos.callIndex? (pairModule q)
      (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some idx) :
    m.funcSig? idx = some { params := [.i32], results := [] } := by
  rcases step with ⟨flag, n⟩
  cases flag with
  | true => exact pairModule_funcSig?_inc q hImp hCall
  | false => exact pairModule_funcSig?_dec q hImp hCall

/-- Complete per-slot classification of physical import signatures in
`pairModule q`: every slot `i < (pairModule q).imports.size` is either one of
the four fixed projection-dispatch operations with signature `[i32] -> [i32]`,
or a scheduled RC operation with signature `[i32] -> []`. -/
theorem pairModule_funcSig?_slot_cases (q : Invocation) {m : Wasm.Module}
    (hImp : m.imports = (pairModule q).imports.toList.map FirTalos.importDecl)
    {i : Nat} (hi : i < (pairModule q).imports.size) :
    (∃ op ∈ [partialOp `project, .closureMatches `project 2 0,
        .closureMatches `project 2 1, fieldOp `project],
      (pairModule q).runtimeOperations[i]? = some op ∧
      m.funcSig? i = some { params := [.i32], results := [.i32] }) ∨
    (∃ s ∈ q.steps,
      (pairModule q).runtimeOperations[i]? =
        some (if s.1 then .inc s.2 true else .dec s.2 true none) ∧
      m.funcSig? i = some { params := [.i32], results := [] }) := by
  obtain ⟨op, hOp, hSig⟩ := pairModule_funcSig?_slot q hImp hi
  have hMem : op ∈ (pairModule q).runtimeOperations := by
    obtain ⟨hiOps, hEq⟩ := Array.getElem?_eq_some_iff.mp hOp
    rw [← hEq]
    exact Array.getElem_mem hiOps
  rcases (mem_pairModule_runtimeOperations_iff q op).mp hMem with hFixed | ⟨s, hs, hEq⟩
  · left
    refine ⟨op, hFixed, hOp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hFixed
    rcases hFixed with rfl | rfl | rfl | rfl <;>
      simpa [partialOp, fieldOp, RuntimeOp.signature, FirTalos.abiKind,
        AbiKind.valueType, FirTalos.valueType] using hSig
  · right
    refine ⟨s, hs, hEq ▸ hOp, ?_⟩
    rcases s with ⟨flag, n⟩
    cases flag <;>
      simpa [← hEq, RuntimeOp.signature, FirTalos.abiKind,
        AbiKind.valueType, FirTalos.valueType] using hSig

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
