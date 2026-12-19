import FirTalos.ConcreteCompilerCorrectness

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A local slot supplies both the instruction and the ABI row for a
single argument. This applies to scalar and object slots alike. -/
theorem compileArgs_local
    {ctx : Fir.Wasm.Context} {id : FVarId} {kind : AbiKind}
    (slot : getLocal ctx id = .ok (.localGet id, kind)) :
    compileArgs ctx #[.fvar id] = .ok ([.localGet id], #[kind]) := by
  unfold compileArgs
  rw [← Array.foldlM_toList]
  simp [compileArg_fvar_of_getLocal slot, Bind.bind, Except.bind, pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
