import FirBlueprint.Targets.PapPadLayout

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation ObjectBoundary.Shape

/-- The caller-first deployment preserves all runtime data. Its extra
internal functions only enlarge the interpreter's function identifier list. -/
theorem padded_initial (q : Invocation) (i : ScheduleIndices q)
    (extras : List (Name × Bool)) (provider : ConcreteExternalImpl) :
    initialStore (paddedModule q extras) (paddedPhysical q i extras) provider =
      { initialStore (pairModule q) (filteredPhysical q (filteredBody q i)) provider with
          functionIds := List.range ((pairModule q).imports.size + (extras.length + 2)) } := by
  have padded : cacheDeclarations (paddedModule q extras) = [] := rfl
  have original : cacheDeclarations (pairModule q) = [] := rfl
  simp only [initialStore, initialHost, Wasm.Module.initialStore, padded, original,
    paddedPhysical, filteredPhysical, physicalModule, List.length_map, Array.length_toList,
    List.length_cons, List.length_nil, List.length_append, closureDispatch, closureDescriptors]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
