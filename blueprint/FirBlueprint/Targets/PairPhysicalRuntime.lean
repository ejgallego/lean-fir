import FirBlueprint.Targets.PairNumericCheck

/-! Direct physical signature lookup for every runtime import slot of
`q.physicalModule b`, derived from `FirTalos.Concrete.runtimeImport_at_of_callIndex`
and the generated `mapIdx runtimeImport` table without validation hypotheses. -/

set_option autoImplicit false

open Fir.Wasm FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Any runtime operation resolved by `FirTalos.callIndex?` in `q.symbolicModule`
has its exact adapted ABI signature in `(q.physicalModule b).funcSig?`. -/
theorem physical_runtime_sig (q : Invocation) (b : Wasm.Program)
    {op : RuntimeOp} {idx : Nat}
    (h : FirTalos.callIndex? q.symbolicModule (.runtime op) = some idx) :
    (q.physicalModule b).funcSig? idx =
      some { params := op.signature.params.toList.map FirTalos.abiKind,
             results := op.signature.results.toList.map FirTalos.abiKind } := by
  obtain ⟨imp, hAt, hKey⟩ := runtimeImport_at_of_callIndex h
  have hImpSig : imp.signature = op.signature := by
    have hImports :
        q.symbolicModule.imports = q.symbolicModule.runtimeOperations.mapIdx runtimeImport := rfl
    obtain ⟨hLt, hEq⟩ := Array.getElem?_eq_some_iff.mp hAt
    have hLtOps : idx < q.symbolicModule.runtimeOperations.size := by
      simpa [hImports] using hLt
    have hImpEq : imp = runtimeImport idx q.symbolicModule.runtimeOperations[idx] := by
      rw [← hEq]
      simp [hImports]
    have hOpEq : q.symbolicModule.runtimeOperations[idx] = op := by
      rw [hImpEq] at hKey
      simpa [runtimeImport] using hKey
    rw [hImpEq, hOpEq]
    rfl
  have hPhysImp : (q.physicalModule b).imports[idx]? = some (FirTalos.importDecl imp) := by
    change (q.symbolicModule.imports.toList.map FirTalos.importDecl)[idx]? =
      some (FirTalos.importDecl imp)
    rw [List.getElem?_map]
    have hAtList : q.symbolicModule.imports.toList[idx]? = some imp := by
      simpa using hAt
    rw [hAtList]
    rfl
  simp only [Wasm.Module.funcSig?, hPhysImp, FirTalos.importDecl, hImpSig]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
