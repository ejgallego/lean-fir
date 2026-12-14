import Fir.Wasm.Concrete.ClosureAllocationCorrectness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Fir.LeanIR.Impure
open Fir.Wasm.Concrete (semanticClosureResult semanticClosureCell)

/-- Taking a freshly allocated exclusive closure application consumes the fresh
closure cell in place (setting `rc := 0` and `live := false`), returns its
target function, arity, and captured values without requiring liveness of the
captures, and leaves all other heap lookups and runtime fields unchanged. -/
theorem papExclusive_take
    (runtime : RuntimeState) (fn : Lean.Name) (arity : Nat)
    (captures : Array Value) :
    let deadCell : HeapCell :=
      { semanticClosureCell fn arity captures with rc := 0, live := false }
    let after : RuntimeState :=
      { runtime with
        heap := (runtime.nextLocation, deadCell) :: runtime.heap
        nextLocation := runtime.nextLocation + 1 }
    takeClosureApplication (semanticClosureResult runtime fn arity captures)
        runtime.nextLocation = .ok (after, fn, arity, captures) ∧
      findCell? after.heap runtime.nextLocation = some deadCell ∧
      deadCell.live = false ∧
      ∀ loc, loc ≠ runtime.nextLocation →
        findCell? after.heap loc = findCell? runtime.heap loc := by
  dsimp only
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp [takeClosureApplication, semanticClosureResult, semanticClosureCell,
      getLiveCell, setCell, replaceCell, findCell?, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  · simp [findCell?]
  · intro loc hne
    simp [findCell?, Ne.symm hne]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
