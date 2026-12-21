import FirBlueprint.Targets.PapDiscovery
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

/-- A captured object which was exclusive becomes shared precisely on an
ordinary shared take. Repeated references also cause sharing. A persistent
header does not increment its captures. -/
theorem isShared_after_take
    {before after : RuntimeState} {loc child : Location} {fn : Name} {arity : Nat}
    {caps : Array Value} {parent cell : HeapCell}
    (taken : Fir.LeanIR.Impure.takeClosureApplication before loc = .ok (after, fn, arity, caps))
    (closure : findCell? before.heap loc = some parent)
    (captured : Value.object (.heap child) ∈ caps.toList)
    (separate : child ≠ loc)
    (found : findCell? before.heap child = some cell)
    (live : cell.live = true) (ordinary : cell.persistent = false) (one : cell.rc = 1) :
    isShared after (.object (.heap child)) =
      .ok (.scalar (.uint8 (if parent.persistent = false ∧ 1 < parent.rc then 1 else 0))) := by
  obtain ⟨_, p, hit, _, positive, effect⟩ := closureTake_effect taken
  cases Option.some.inj (hit.symm.trans closure)
  have read := effect child
  rw [found] at read
  cases frozen : parent.persistent with
  | true => simp [isShared, getLiveCell, read, frozen, live, ordinary, one]
  | false =>
    by_cases last : parent.rc = 1
    · simp [isShared, getLiveCell, read, frozen, last, separate, live, ordinary, one]
    · have many : 1 < parent.rc := Nat.lt_of_le_of_ne (positive frozen) (Ne.symm last)
      simp [isShared, getLiveCell, read, frozen, last, separate, live, ordinary, one,
        many]
      exact ⟨.object (.heap child), by simpa using captured, by simp [retainsLocation]⟩

/-- Observe the same decision on the logical object and its actual argument
lane. Extra operands may follow the captured row. -/
def SharingAt (after : RuntimeState) (caps : Array Value) (index : Nat) (child : Location)
    (answer : UInt8) : Prop :=
  isShared after (.object (.heap child)) = .ok (.scalar (.uint8 answer)) ∧
  ∀ {st : Wasm.Store Host} {w : RefinementWitness} {kinds values args},
    ConcreteRuntimeRel st.host.runtime w after →
    ConstructorArgumentsRelated w kinds values (caps.toList ++ args) →
    ∃ lane, values[index]? = some lane ∧
      isSharedStep st [lane] =
        .Return [.i32 (UInt32.ofNat answer.toNat)] (clearFailure st)

/-- The source decision also determines the sharing observation on the
selected physical argument. The row may include additional supplied
operands. This requires a related store and row at the same point. -/
theorem NamedTransfer.Saturates.sharing {entry ready : MachineState} {slot index : Nat}
    {t : NamedTransfer entry slot} {after : RuntimeState} {child : Location}
    {parent cell : HeapCell} (sat : t.Saturates ready after)
    (closure : findCell? ready.runtime.heap t.atPap.runtime.nextLocation = some parent)
    (captured : t.captured[index]? = some (.object (.heap child)))
    (separate : child ≠ t.atPap.runtime.nextLocation)
    (found : findCell? ready.runtime.heap child = some cell)
    (live : cell.live = true) (ordinary : cell.persistent = false) (one : cell.rc = 1) :
    let answer : UInt8 := if parent.persistent = false ∧ 1 < parent.rc then 1 else 0
    SharingAt after t.captured index child answer := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, take, _⟩ := sat
  have hit : t.captured.toList[index]? = some (.object (.heap child)) := by
    simpa using captured
  have check := isShared_after_take take closure (List.mem_of_getElem? hit)
    separate found live ordinary one
  refine ⟨check, ?_⟩
  intro st w kinds values args store row
  have pos := (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨_, lane, _, atLane, related⟩ := row.resolveAt
    ((List.getElem?_append_left pos).trans hit)
  obtain ⟨addr, rfl, mapped⟩ := related.heapAddress
  exact ⟨_, atLane, (isSharedStep_of_refines store (.tobject (.heap (.mapped mapped))) check).1⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
