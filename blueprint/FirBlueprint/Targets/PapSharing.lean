import FirBlueprint.Targets.ClosureTakeFrame
import FirTalos.ConcreteClosureDispatch

/-!
# Observing a captured object at callback entry

Retaining a closure increments its header. A shared take then retains the
captured objects. Distinguish the two operations when an argument may be
updated in place.
-/

open Lean Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Sharing at callback entry depends on both headers. A previously
shared child stays shared even when the parent is consumed exclusively. -/
def sharingBit (parent cell : HeapCell) : UInt8 :=
  if cell.persistent || cell.rc != 1 || (!parent.persistent && parent.rc != 1)
  then 1 else 0

/-- A sharing answer for a source location fixes the host result for
every representation of the object in the same related heap. -/
def SharingAt (after : RuntimeState) (child : Location) (answer : UInt8) : Prop :=
  isShared after (.object (.heap child)) = .ok (.scalar (.uint8 answer)) ∧
  ∀ {st : Wasm.Store Host} {w : RefinementWitness} {kind lane},
    ConcreteRuntimeRel st.host.runtime w after →
    PhysicalValueRel w kind lane (.object (.heap child)) →
    isSharedStep st [lane] = .Return [.i32 (UInt32.ofNat answer.toNat)] (clearFailure st)

/-- The captured object is live with a positive count unless persistent.
Any multiplicity of this capture suffices on a shared take. This determines
the result of the host operation on every related representation. -/
theorem isShared_after_take
    {before after : RuntimeState} {loc child : Location} {fn : Name} {arity : Nat}
    {caps : Array Value} {parent cell : HeapCell}
    (taken : Fir.LeanIR.Impure.takeClosureApplication before loc = .ok (after, fn, arity, caps))
    (closure : findCell? before.heap loc = some parent)
    (captured : Value.object (.heap child) ∈ caps.toList)
    (separate : child ≠ loc)
    (found : findCell? before.heap child = some cell)
    (live : cell.live = true) (positive : cell.persistent = false → 0 < cell.rc) :
    SharingAt after child (sharingBit parent cell) := by
  have check : isShared after (.object (.heap child)) = .ok (.scalar (.uint8 (sharingBit parent cell))) := by
    obtain ⟨_, _, hit, _, _, effect⟩ := closureTake_effect taken
    cases Option.some.inj (hit.symm.trans closure)
    have read := effect child
    rw [found] at read
    cases frozen : parent.persistent with
    | true => simp [isShared, getLiveCell, read, frozen, live, sharingBit]
    | false =>
      by_cases last : parent.rc = 1
      · simp [isShared, getLiveCell, read, frozen, last, separate, live, sharingBit]
      · cases fixed : cell.persistent with
        | true => simp [isShared, getLiveCell, read, frozen, last, fixed, live, sharingBit]
        | false =>
          have retained : caps.toList.countP (retainsLocation child) ≠ 0 :=
            fun h => retainCount_eq_zero.mp h captured
          have many : cell.rc + caps.toList.countP (retainsLocation child) ≠ 1 := by
            have := positive fixed
            omega
          simpa [isShared, getLiveCell, read, frozen, last, separate, fixed, live, sharingBit]
            using many
  refine ⟨check, ?_⟩
  intro st w kind lane store related
  obtain ⟨_, rfl, mapped⟩ := related.heapAddress
  exact (isSharedStep_of_refines store (.tobject (.heap (.mapped mapped))) check).1

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
