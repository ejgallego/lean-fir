import FirBlueprint.Targets.ClosureTakeFrame
import FirBlueprint.Targets.ClosureSharedCount

open Lean Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Taking a shared closure application whose parent is not self-captured
decrements the parent's reference count by one, preserves `nextLocation`, and
increments every other live nonpersistent cell by its exact capture
multiplicity. -/
theorem sharedParent_after_take
    {before after : RuntimeState} {location : Location} {parent : HeapCell}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (found : findCell? before.heap location = some parent)
    (live : parent.live = true) (ordinary : parent.persistent = false)
    (shared : 1 < parent.rc)
    (objectEq : parent.object = .closure fn arity captures)
    (taken : Fir.LeanIR.Impure.takeClosureApplication before location = .ok (after, fn, arity, captures))
    (notSelfCaptured : Value.object (.heap location) ∉ captures.toList) :
    findCell? after.heap location = some { parent with rc := parent.rc - 1 } ∧
    after.nextLocation = before.nextLocation ∧
    ∀ loc cell,
      loc ≠ location →
      findCell? before.heap loc = some cell →
      cell.live = true →
      cell.persistent = false →
      findCell? after.heap loc = some { cell with
        rc := cell.rc +
          captures.toList.countP (fun v => match v with
            | .object (.heap l) => l == loc
            | _ => false) } := by
  refine ⟨?_, ?_, ?_⟩
  · have hParent :=
      closureTake_shared_count found live ordinary shared objectEq taken found live ordinary
    rw [ite_eq_left rfl, List.countP_eq_zero.mpr ?_, Nat.add_zero] at hParent
    · exact hParent
    · intro v hMem hMatch
      cases v with
      | object ref =>
        cases ref with
        | tagged _ => cases hMatch
        | heap l =>
          have hEq : l = location := beq_iff_eq.mp hMatch
          subst hEq
          exact notSelfCaptured hMem
      | usize _ | scalar _ | erased | reuseToken _ => cases hMatch
  · exact (closureTake_frame taken).1
  · intro loc cell hNe start alive mutableCell
    have hCell :=
      closureTake_shared_count found live ordinary shared objectEq taken start alive mutableCell
    rw [ite_eq_right hNe] at hCell
    refine hCell.trans (congrArg (fun n => some { cell with rc := cell.rc + n }) ?_)
    apply List.countP_congr
    intro v _
    cases v with
    | object ref =>
      cases ref <;> rfl
    | usize _ | scalar _ | erased | reuseToken _ => rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
