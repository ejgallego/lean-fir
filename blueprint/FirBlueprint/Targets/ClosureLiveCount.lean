import Fir.Wasm.Concrete.GlobalCorrectness

open Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Every live semantic heap cell related to a concrete linear-memory runtime
carries a `UInt32` header reference count, so its semantic count fits strictly
below `UInt32.size`. -/
theorem liveCount_fits
    {concrete : ConcreteRuntimeState} {witness : RefinementWitness}
    {runtime : RuntimeState} {loc : Location} {cell : HeapCell}
    (related : ConcreteRuntimeRel concrete witness runtime)
    (found : findCell? runtime.heap loc = some cell)
    (live : cell.live = true) :
    cell.rc < UInt32.size := by
  obtain ⟨_, _, cellRel⟩ := related.heap.semanticToConcrete loc cell found
  cases cellRel.live_of_eq_true live with
  | @constructor _ _ _ header _ _ _ _ _ _ refCount _ _ =>
      rw [← refCount]
      exact header.refCount.toBitVec.isLt
  | @boxed _ _ header _ _ _ _ refCount _ _ =>
      rw [← refCount]
      exact header.refCount.toBitVec.isLt
  | @natural _ header _ _ _ _ refCount _ _ =>
      rw [← refCount]
      exact header.refCount.toBitVec.isLt
  | @integer _ header _ _ _ _ refCount _ _ =>
      rw [← refCount]
      exact header.refCount.toBitVec.isLt
  | @string _ header _ _ _ _ refCount _ _ =>
      rw [← refCount]
      exact header.refCount.toBitVec.isLt
  | @array _ _ header _ _ _ _ refCount _ _ =>
      rw [← refCount]
      exact header.refCount.toBitVec.isLt
  | closure closureRel =>
      cases closureRel with
      | @closure _ _ _ _ header _ _ _ _ _ _ _ _ refCount _ _ =>
          rw [← refCount]
          exact header.refCount.toBitVec.isLt

/-- Under concrete runtime refinement, the closure retention count bound for
every live heap cell follows from assuming it only for live heap locations
actually referenced in `captures`. Unreferenced live cells have zero capture
occurrences and already fit below `UInt32.size` by `liveCount_fits`. -/
theorem closureBounds_of_references
    {concrete : ConcreteRuntimeState} {witness : RefinementWitness}
    {runtime : RuntimeState} {captures : Array Value}
    (related : ConcreteRuntimeRel concrete witness runtime)
    (capturedBounds : ∀ loc c,
      Value.object (.heap loc) ∈ captures.toList →
      findCell? runtime.heap loc = some c →
      c.live = true →
      c.rc + (captures.toList.countP fun v => match v with
        | .object (.heap l) => l == loc
        | _ => false) < UInt32.size) :
    ∀ loc c, findCell? runtime.heap loc = some c → c.live = true →
      c.rc + (captures.toList.countP fun v => match v with
        | .object (.heap l) => l == loc
        | _ => false) < UInt32.size := by
  intro loc c found live
  by_cases mem : Value.object (.heap loc) ∈ captures.toList
  · exact capturedBounds loc c mem found live
  · have zeroCount :
        (captures.toList.countP fun v => match v with
          | .object (.heap l) => l == loc
          | _ => false) = 0 := by
      rw [List.countP_eq_zero]
      intro v vMem
      cases v with
      | object ref =>
          cases ref with
          | tagged _ => simp
          | heap l =>
              simp only [beq_iff_eq]
              intro hEq
              subst hEq
              exact mem vMem
      | usize _ | scalar _ | erased | reuseToken _ => simp
    rw [zeroCount, Nat.add_zero]
    exact liveCount_fits related found live

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
