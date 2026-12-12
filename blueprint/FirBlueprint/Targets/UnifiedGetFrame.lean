import FirBlueprint.Targets.UnifiedGetDomain

/-! Exact remaining reads of the same element. A retained word may also
be the receiver or index. Updating its count preserves the data used
to make the next selection, without any disjointness hypothesis. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open FirBlueprint.Targets (NatArgument)
open FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples (rcBound)

namespace FirBlueprint.Targets.UnifiedFragment.RetainedRead

inductive Credits (s : RuntimeState) : Value → Option Nat → Prop where
  | tagged : Credits s (.object (.tagged x)) none
  | persistent (cell : HeapCell) (found : findCell? s.heap l = some cell)
      (live : cell.live = true) (saved : cell.persistent = true) :
      Credits s (.object (.heap l)) none
  | ordinary (cell : HeapCell) (found : findCell? s.heap l = some cell)
      (live : cell.live = true) (owned : cell.persistent = false)
      (count : cell.rc + remaining + 1 = UInt32.size) :
      Credits s (.object (.heap l)) (some remaining)

def Preserves (s t : RuntimeState) : Prop :=
  ∀ l c, findCell? s.heap l = some c → ∃ d, findCell? t.heap l = some d ∧
    d.live = c.live ∧ d.object = c.object

variable {s t : RuntimeState} {w : RefinementWitness} {heap : MemoryState}
  {word : Word32} {value : Value} {left : Option Nat} {request : ConcreteExternalRequest}

theorem credits (related : LiveHeapRel heap w s)
    (repr : ValueRel w .tobject (.word32 word) value) (live : Live s value) :
    ∃ left, Credits s value left := by
  cases repr with
  | tobject obj =>
    cases obj with
    | tagged => exact ⟨_, .tagged⟩
    | @heap l =>
      obtain ⟨cell, found, active⟩ := live l rfl
      cases eq : cell.persistent with
      | true => exact ⟨_, .persistent cell found active eq⟩
      | false =>
        have bound := rcBound related found active
        exact ⟨some (UInt32.size - 1 - cell.rc), .ordinary cell found active eq (by omega)⟩

theorem Credits.live (h : Credits s value left) : Live s value := by
  cases h with
  | tagged => intro l eq; cases eq
  | persistent cell found live _ | ordinary cell found live _ _ =>
    rintro l eq
    cases eq
    exact ⟨cell, found, live⟩

theorem Credits.full_iff (h : Credits s value left) : Full s value ↔ left = some 0 := by
  cases h with
  | tagged => simp [Full]
  | persistent cell found live saved => simp [Full, found, saved]
  | ordinary cell found live ordinary count =>
    simp [Full, found, ordinary]
    unfold UInt32.size at count
    omega

private theorem fixed : Preserves s s := fun _ c h => ⟨c, h, rfl, rfl⟩

theorem Credits.after (h : Credits s value left) (positive : left ≠ some 0)
    (inc : incValue s value 1 true = .ok t) :
    Preserves s t ∧ Credits t value (left.map (· - 1)) := by
  cases h with
  | tagged => cases inc; exact ⟨fixed, .tagged⟩
  | persistent cell found live saved =>
    simp [incValue, incLocation, getLiveCell, found, live, saved, Bind.bind, Except.bind,
      pure, Except.pure] at inc
    subst t
    exact ⟨fixed, .persistent cell found live saved⟩
  | @ordinary l n cell found live own count =>
    obtain ⟨next, changed, post, frame, _⟩ :=
      Fir.LeanIR.Impure.setCell_spec_of_find s l cell {cell with rc := cell.rc + 1} found
    have same : incValue s (.object (.heap l)) 1 true = .ok next := by
      simpa [incValue, incLocation, getLiveCell, found, live, own, Bind.bind, Except.bind] using changed
    cases Except.ok.inj (inc.symm.trans same)
    refine ⟨?_, .ordinary _ post live own ?_⟩
    · intro other c got
      by_cases eq : other = l
      · subst other
        cases Option.some.inj (found.symm.trans got)
        exact ⟨_, post, rfl, rfl⟩
      · exact ⟨c, (frame other eq).trans got, rfl, rfl⟩
    · change cell.rc + 1 + (n - 1) + 1 = UInt32.size
      simp at positive
      omega

private theorem Preserves.natural {v n} (frame : Preserves s t)
    (arg : NatArgument s v n) : NatArgument t v n := by
  cases arg with
  | tagged => exact .tagged _
  | heap loc cell n read natural =>
    unfold getLiveCell at read
    split at read <;> try contradiction
    split at read <;> try contradiction
    cases read
    obtain ⟨d, post, live, obj⟩ := frame loc cell (by assumption)
    exact .heap loc d n (by simp [getLiveCell, *]) (obj.trans natural)

theorem Preserves.selected (frame : Preserves s t)
    (h : Selected s w request value) : Selected t w request value := by
  cases h with
  | read array arg fallback receiver idx name result args =>
    obtain ⟨d, found, active, same⟩ := frame _ _ array.found
    exact .read ⟨found, active.trans array.live, same.trans array.shape, array.sizeFits⟩
      (frame.natural arg) fallback receiver idx name result args


end FirBlueprint.Targets.UnifiedFragment.RetainedRead
