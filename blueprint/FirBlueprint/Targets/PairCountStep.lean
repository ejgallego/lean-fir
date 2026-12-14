import FirBlueprint.Targets.PairInvariant

/-! Single-step `coreStep` transitions for reference-count increments and
decrements on the pair-program closure, together with preservation of the
count positivity, `UInt32` bound, and remaining `rcBalance`. -/

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

private theorem lookupValue_callerEnv_c :
    lookupValue q.callerEnv c = .ok (.object (.heap 0)) := by
  simp [callerEnv, lookupValue]

theorem incValue_liveHeap (n amount : Nat) :
    incValue (q.liveHeap n) (.object (.heap 0)) amount true =
      .ok (q.liveHeap (n + amount)) := by
  simp [incValue, incLocation, getLiveCell, setCell, liveHeap, findCell?, replaceCell,
    semanticClosureCell, Bind.bind, Except.bind]

theorem decValue_liveHeap {n amount : Nat} (amountLt : amount < n) :
    decValue (q.liveHeap n) (.object (.heap 0)) amount true =
      .ok (q.liveHeap (n - amount)) := by
  induction amount generalizing n with
  | zero =>
      simp [decValue, pure, Except.pure]
  | succ amount ih =>
      have hOneLt : 1 < n := by omega
      have hFind :
          findCell? (q.liveHeap n).heap 0 =
            some { semanticClosureCell `project 2 #[q.left] with rc := n } := by
        simp [liveHeap, findCell?]
      have hDec : decLocation (q.liveHeap n) 0 = .ok (q.liveHeap (n - 1)) := by
        rw [decLocation_above_one (q.liveHeap n) 0
          { semanticClosureCell `project 2 #[q.left] with rc := n }
          hFind rfl rfl hOneLt]
        simp [setCell, liveHeap, replaceCell]
      simp only [decValue, List.replicate_succ, List.foldlM_cons, decValueOnce, hDec,
        Bind.bind, Except.bind]
      have hTail := ih (n := n - 1) (by omega)
      simpa [decValue, decValueOnce, Nat.sub_sub, Nat.add_comm] using hTail

theorem counted_inc_next_invariant
    {n amount : Nat} {rest : List (Bool × Nat)}
    (positive : 0 < n) (_fits : n < UInt32.size)
    (remaining : rcBalance n ((true, amount) :: rest) = some q.owners) :
    0 < n + amount ∧ n + amount < UInt32.size ∧
      rcBalance (n + amount) rest = some q.owners := by
  rw [rcBalance] at remaining
  split at remaining
  · rename_i hFits
    exact ⟨by omega, hFits, remaining⟩
  · contradiction

theorem counted_dec_next_invariant
    {n amount : Nat} {rest : List (Bool × Nat)}
    (_positive : 0 < n) (fits : n < UInt32.size)
    (remaining : rcBalance n ((false, amount) :: rest) = some q.owners) :
    0 < n - amount ∧ n - amount < UInt32.size ∧
      rcBalance (n - amount) rest = some q.owners := by
  rw [rcBalance] at remaining
  split at remaining
  · rename_i hLt
    exact ⟨by omega, by omega, remaining⟩
  · contradiction

theorem coreStep_counted_inc
    {n amount : Nat} {rest : List (Bool × Nat)}
    (_positive : 0 < n) (_fits : n < UInt32.size)
    (_remaining : rcBalance n ((true, amount) :: rest) = some q.owners) :
    coreStep (q.counted n ((true, amount) :: rest)) =
      .next (q.counted (n + amount) rest) := by
  simp [counted, rcPrefix, coreStep, q.lookupValue_callerEnv_c, q.incValue_liveHeap n amount]

theorem coreStep_counted_dec
    {n amount : Nat} {rest : List (Bool × Nat)}
    (_positive : 0 < n) (_fits : n < UInt32.size)
    (remaining : rcBalance n ((false, amount) :: rest) = some q.owners) :
    coreStep (q.counted n ((false, amount) :: rest)) =
      .next (q.counted (n - amount) rest) := by
  rw [rcBalance] at remaining
  split at remaining
  · rename_i hLt
    simp [counted, rcPrefix, coreStep, q.lookupValue_callerEnv_c, q.decValue_liveHeap hLt]
  · contradiction

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
