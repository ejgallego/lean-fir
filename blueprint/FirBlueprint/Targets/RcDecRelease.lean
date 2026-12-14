import FirBlueprint.Targets.RcDecCell

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Lean
open Fir.LeanIR.Impure

private theorem foldlM_release_noHeap
    (values : Array Value) (init : RuntimeState)
    (step : RuntimeState → Location → Except RuntimeFault RuntimeState)
    (hNoHeap : ∀ child, Value.object (.heap child) ∉ values.toList) :
    values.foldlM (init := init) (fun runtime value =>
      match value with
      | .object (.heap child) => step runtime child
      | _ => .ok runtime) = .ok init := by
  rw [← Array.foldlM_toList]
  generalize hxs : values.toList = xs at hNoHeap ⊢
  clear hxs values
  induction xs with
  | nil => rfl
  | cons v vs ih =>
      have hTail : ∀ child, Value.object (.heap child) ∉ vs := by
        intro child hMem
        exact hNoHeap child (List.mem_cons_of_mem v hMem)
      cases v with
      | object ref =>
          cases ref with
          | tagged _ => exact ih hTail
          | heap child => exact absurd List.mem_cons_self (hNoHeap child)
      | usize _ | scalar _ | erased | reuseToken _ =>
          exact ih hTail

private theorem decLocation_release_closure_one
    (rt : RuntimeState) (l : Location) (c : HeapCell)
    (fn : Name) (arity : Nat) (captures : Array Value)
    (hFind : findCell? rt.heap l = some c)
    (hLive : c.live = true)
    (hPers : c.persistent = false)
    (hObj : c.object = .closure fn arity captures)
    (hRc : c.rc = 1)
    (hNoHeap : ∀ child, Value.object (.heap child) ∉ captures.toList) :
    ∃ after,
      decLocation rt l = .ok after ∧
      findCell? after.heap l = some { c with rc := 0, live := false } ∧
      after.nextLocation = rt.nextLocation ∧
      ∀ x, x ≠ l → findCell? after.heap x = findCell? rt.heap x := by
  obtain ⟨after, hSet, hAfterFind, hFrame, _, hNext, _, _, _⟩ :=
    setCell_spec_of_find rt l c { c with rc := 0, live := false } hFind
  refine ⟨after, ?_, hAfterFind, hNext, hFrame⟩
  unfold decLocation
  simp only [decLocationFuel, getLiveCell, hFind, hLive, ↓reduceIte,
    Bind.bind, Except.bind]
  rw [ite_eq_right (by simp [hPers])]
  rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  rw [hSet]
  simp only [hObj, HeapObject.ownedValues]
  exact foldlM_release_noHeap captures after (decLocationFuel rt.heap.length) hNoHeap

/-- Exact-boundary release of a live nonpersistent closure whose captures
contain no heap references: decrementing `c.rc` times marks the closure cell
dead with `rc = 0`, preserves `nextLocation`, and leaves all other heap cells
unchanged. -/
theorem rcDec_release
    (rt : RuntimeState) (l : Location) (c : HeapCell)
    (fn : Name) (arity : Nat) (captures : Array Value)
    (hFind : findCell? rt.heap l = some c)
    (hLive : c.live = true)
    (hPers : c.persistent = false)
    (hObj : c.object = .closure fn arity captures)
    (hRcPos : 0 < c.rc)
    (hNoHeap : ∀ child, Value.object (.heap child) ∉ captures.toList) :
    ∃ after,
      decValue rt (.object (.heap l)) c.rc true = .ok after ∧
      findCell? after.heap l = some { c with rc := 0, live := false } ∧
      after.nextLocation = rt.nextLocation ∧
      ∀ x, x ≠ l → findCell? after.heap x = findCell? rt.heap x := by
  cases hRc : c.rc with
  | zero => omega
  | succ n =>
      obtain ⟨mid, step, found, cursor, frame⟩ :=
        rcDec_cell hFind hLive hPers (amount := n) (by omega)
      obtain ⟨after, last, dead, next, rest⟩ :=
        decLocation_release_closure_one mid l { c with rc := c.rc - n } fn arity captures
          found hLive hPers hObj (by dsimp; omega) hNoHeap
      refine ⟨after, ?_, dead, next.trans cursor, fun x ne => (rest x ne).trans (frame x ne)⟩
      unfold decValue at step ⊢
      rw [List.replicate_succ', List.foldlM_append, step]
      change decLocation mid l >>= pure = .ok after
      rw [last]
      rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
