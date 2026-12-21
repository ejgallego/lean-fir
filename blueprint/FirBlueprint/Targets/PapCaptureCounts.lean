import FirBlueprint.Targets.PapNamedTransfer
import FirBlueprint.Targets.ClosureRetainCounts

/-!
# Charging retained captures at caller entry

The physical matcher checks a finite count for each live captured cell.
Use the caller's original environment, the argument syntax and the names
bound in preparation. An allocating producer always creates a new cell.
-/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

variable {caps : Array Value}

/-- Read only inherited variables, preserving repeated and aliased inputs.
Fresh operands have their own reference-count proof. -/
def inheritedOperands (inputs : Env) (extra : LocalKinds) (args : Array (LCNF.Arg .impure)) :
    Array Value :=
  args.filterMap fun
    | .fvar x => if (findLocalKind? extra x).isNone then lookup inputs x else none
    | _ => none

/-- At every old address the entry row predicts the exact number of
occurrences in the evaluated capture. -/
theorem OperandSteps.inheritedCount {first last : MachineState} {extra : LocalKinds}
    {heap : OperandHeap} {args : Array (LCNF.Arg .impure)}
    (steps : OperandSteps first last extra heap) (read : evalArgs last.env args = .ok caps)
    {l : Location} (old : l < first.runtime.nextLocation) :
    (inheritedOperands first.env extra args).toList.countP (retainsLocation l) =
      caps.toList.countP (retainsLocation l) := by
  rw [inheritedOperands, Array.toList_filterMap, List.countP_filterMap]
  have rows := evaluatedArguments read
  generalize args.toList = xs, caps.toList = vs at rows ⊢
  induction rows with
  | nil => rfl
  | @cons arg v _ _ eval _ ih =>
    rw [List.countP_cons, List.countP_cons, ih]
    cases arg with
    | type _ h => nomatch h
    | erased => cases eval; rfl
    | fvar x =>
      cases hit : lookup last.env x with
      | none => simp [evalArg, hit] at eval
      | some val =>
        simp only [evalArg, hit, Except.ok.injEq] at eval
        subst val
        cases kind : findLocalKind? extra x with
        | none =>
          rw [steps.frame kind] at hit
          simp [kind, hit]
        | some k =>
          have no : retainsLocation l v = false := by
            cases v with
            | object ref =>
              cases ref with
              | heap idx =>
                rcases steps.referenceOrigin hit with ⟨clear, _⟩ | ⟨lo, _⟩
                · rw [kind] at clear; contradiction
                · exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (old.trans_le lo)).symm
              | _ => rfl
            | _ => rfl
          simp [kind, no]

/-- Budget only the referenced live cells in the original caller heap.
An unrepresented source state may contain forward references. -/
def InitialCaptureRoom (rt : RuntimeState) (caps : Array Value) : Prop :=
  ∀ l cell, Value.object (.heap l) ∈ caps.toList → l < rt.nextLocation →
    findCell? rt.heap l = some cell → cell.live = true →
    cell.rc + retainDemand caps.toList l cell.persistent < UInt32.size

/-- Count old aliases at function entry. New cells start at one and can
tolerate every occurrence in a short, representable capture row. -/
theorem InitialCaptureRoom.prepare_iff {first last : MachineState} {extra : LocalKinds}
    {heap : OperandHeap} (steps : OperandSteps first last extra heap)
    (width : caps.size + 1 < UInt32.size) :
    InitialCaptureRoom last.runtime caps ↔ InitialCaptureRoom first.runtime caps := by
  constructor
  · intro space l cell mem old hit alive
    obtain ⟨below, same⟩ := steps.findCell?_below old
    exact space l cell mem below (same.trans hit) alive
  · intro space l cell mem below hit alive
    have lookup := steps.lookupCell l
    split at lookup
    · obtain ⟨_, fresh⟩ := lookup
      cases Option.some.inj (hit.symm.trans fresh)
      have bound := (retainDemand_le mem false).trans List.countP_le_length
      rw [Array.length_toList] at bound
      rw [Nat.add_comm]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right bound 1) width
    · rename_i outside
      have old := Nat.lt_of_not_ge (fun ge => outside ⟨ge, below⟩)
      exact space l cell mem old (lookup.symm.trans hit) alive

/-- At entry only the inherited operands matter. This equality needs
neither a physical invocation nor an arity bound. -/
theorem InitialCaptureRoom.inherited_iff {first last : MachineState} {extra : LocalKinds}
    {heap : OperandHeap} {args : Array (LCNF.Arg .impure)}
    (steps : OperandSteps first last extra heap) (read : evalArgs last.env args = .ok caps) :
    InitialCaptureRoom first.runtime caps ↔
      InitialCaptureRoom first.runtime (inheritedOperands first.env extra args) := by
  unfold InitialCaptureRoom
  apply forall_congr'
  intro l
  apply forall_congr'
  intro cell
  by_cases old : l < first.runtime.nextLocation
  · have count := steps.inheritedCount read old
    have eq : Value.object (.heap l) ∈ (inheritedOperands first.env extra args).toList ↔
        Value.object (.heap l) ∈ caps.toList := by
      apply not_iff_not.mp
      rw [← retainCount_eq_zero, ← retainCount_eq_zero, count]
    simp only [eq, retainDemand, count]
  · simp [old]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
