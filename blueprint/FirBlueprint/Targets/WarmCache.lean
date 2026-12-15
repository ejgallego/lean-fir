import FirBlueprint.Targets.ObjectBudget

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- Replacing only the concrete heap and extending the witness persistently
preserves both the whole lazy-cache global relation and program-indexed
closure-allocation ABI alignment. Because `FirTalos.Concrete.replaceHeap`
leaves physical Wasm globals and the host's static cache layout definitionally
unchanged, this holds for every symbolic module and semantic runtime without
requiring `sym.initializers = #[]` or `runtime = {}`. -/
theorem warm_cache
    {p : Fir.LeanIR.ImpureProgram}
    {sym : Fir.Wasm.Module}
    {runtime : RuntimeState}
    {st : Wasm.Store Host}
    {w w' : RefinementWitness}
    {heap : MemoryState}
    (hCache : LazyCacheGlobalsRel w sym runtime st)
    (hAligned : ClosureAllocationsAbiAligned p w)
    (hPersist : ClosureAllocationsPersistent w w')
    (hExt : w.Extends w') :
    LazyCacheGlobalsRel w' sym runtime (replaceHeap st heap) ∧
      ClosureAllocationsAbiAligned p w' :=
  ⟨LazyCacheGlobalsRel.transport (beforeStore := st) (afterStore := replaceHeap st heap)
      (WitnessTransport.ofExtension hExt) rfl rfl rfl hCache,
    hAligned.ofPersistent hPersist⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
