import FirBlueprint.Targets.UnifiedGetBatch

/-! Compare the source interpreter and the compiled reader from fresh
inputs. Successful prefixes agree on the entire external trace, including
the arguments and result of each read. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open private word_eq from FirBlueprint.Targets.UnifiedGetExecutable
open private immediateRelated from FirBlueprint.Targets.CoreFragmentPreservation
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.RetainedRead

variable {xs : Array Small} {cap extra : Nat} {w : RefinementWitness} {addr : Word32}
  {st : Wasm.Store Host} {indices : List Small}

def Agrees (w : RefinementWitness) (target : Wasm.Value) (value : Value) : Prop :=
  ∃ word, target = physical word ∧ ValueRel w .tobject (.word32 word) value

private theorem agrees {tr} (s : Active xs cap extra w addr st tr) (is : List Small) :
    List.Forall₂ (Agrees w) (is.map (answer xs)) (is.map (selectedValue xs)) := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    refine .cons ?_ ih
    suffices ∃ word, ValueRel w .tobject (.word32 word) (selectedValue xs i) by
      obtain ⟨word, repr⟩ := this
      exact ⟨word, (word_eq s.tags s.mapped s.base repr).symm, repr⟩
    unfold selectedValue elements
    rw [Array.getElem?_map]
    cases h : xs[i.val]? with
    | none => exact ⟨addr, s.receiver⟩
    | some x => exact ⟨encode x, immediateRelated w (Nat.le_of_lt_succ x.isLt)⟩

private theorem withStore {c} (ok : checkUnifiedCompilation program = .ok c)
    (layout : Layout c.target.wasmModule c.hosts.env)
    (made : prepare c xs cap extra = some (st, addr)) :
    batch? xs indices cap extra =
      some (runIndices c.target.wasmModule 1 c.hosts.env addr indices st) := by
  simp only [batch?, ok, Except.toOption, Bind.bind, Option.bind_some, made, layout.exportIndex, pure]

theorem batch_starts (xs : Array Small) (indices : List Small) (cap extra : Nat) :
    (batch? xs indices cap extra).isSome = true ↔ Fits xs cap extra := by
  obtain ⟨c, ok, _, layout⟩ := compiled
  cases made : prepare c xs cap extra with
  | none =>
    simp only [batch?, ok, Except.toOption, Bind.bind, Option.bind_some, made, Option.bind_none]
    constructor
    · intro h; contradiction
    · intro fits
      obtain ⟨_, _, _, yes, _⟩ := start c fits
      rw [made] at yes
      contradiction
  | some pair =>
    obtain ⟨st, addr⟩ := pair
    rw [withStore ok layout made]
    exact iff_of_true rfl (prepared_only_if made)

theorem batch_success (fits : Fits xs cap extra)
    (ok : 1 + extra + misses xs indices < UInt32.size) :
    ∃ runtime last w,
      sourceReads? indices (source xs cap extra) =
        some (indices.map (selectedValue xs), runtime) ∧
      batch? xs indices cap extra = some (.Success (indices.map (answer xs)) last) ∧
      List.Forall₂ (Agrees w) (indices.map (answer xs)) (indices.map (selectedValue xs)) ∧
      ConcreteRuntimeRel last.host.runtime w runtime ∧
      last.host.runtime.heap.heapCursor = heapBase + residentArrayAllocationBytes cap ∧
      last.host.runtime.trace.size = indices.length ∧ last.host.failure? = none := by
  obtain ⟨c, checked, _, layout⟩ := compiled
  obtain ⟨st, addr, w, made, active⟩ := start c fits
  obtain ⟨last, ran, done⟩ := active.finish layout indices ok
  refine ⟨_, last, w, source_reads fits.1 indices extra #[], ?_, agrees active indices,
    done.related, done.cursor, ?_, done.clean⟩
  · rw [withStore checked layout made, ran]
  · rw [done.related.trace.size]
    simp [traced]

theorem batch_overflow {prior : List Small} {i : Small} (fits : Fits xs cap extra)
    (bad : FirstMiss xs indices extra prior i) :
    ∃ runtime last msg w,
      sourceReads? prior (source xs cap extra) = some (prior.map (selectedValue xs), runtime) ∧
      batch? xs indices cap extra = some (.Trap last msg) ∧
      last.host.failure? = some IncrementFirstOverflow.overflowFailure ∧
      last.host.runtime.heap.heapCursor = heapBase + residentArrayAllocationBytes cap ∧
      last.host.runtime.trace.size = prior.length ∧
      ConcreteRuntimeRel last.host.runtime w runtime ∧
      runProgram 6 validationExternals program entry (sourceArgs i) runtime =
        .done ⟨.returned (.object (.heap 0)), (source xs cap (UInt32.size - 1)).heap,
          0, runtime.trace.push (event xs i)⟩ := by
  obtain ⟨c, checked, _, layout⟩ := compiled
  obtain ⟨st, addr, w, made, active⟩ := start c fits
  obtain ⟨last, msg, failed, fault, cursor, related⟩ := active.failAt layout bad
  refine ⟨_, last, msg, w, source_reads fits.1 prior extra #[], ?_, fault, cursor, ?_, related, ?_⟩
  · rw [withStore checked layout made, failed]
  · rw [related.trace.size]
    simp [traced]
  · have full := bad.2.2
    have outside := bad.2.1
    have count : extra + misses xs prior + charge xs i = UInt32.size - 1 := by
      rw [charge, ite_eq_right (Nat.not_lt.mpr outside)]
      omega
    have fallback : selectedValue xs i = .object (.heap 0) := by
      rw [selectedValue, elements, Array.getElem?_map, Array.getElem?_eq_none outside]
      rfl
    rw [source_read fits.1, count, fallback]
    rfl

theorem batch_iff (xs : Array Small) (indices : List Small) (cap extra : Nat)
    (values : List Wasm.Value) :
    (∃ last, batch? xs indices cap extra = some (.Success values last)) ↔
      Fits xs cap extra ∧ 1 + extra + misses xs indices < UInt32.size ∧
      values = indices.map (answer xs) := by
  constructor
  · rintro ⟨last, ran⟩
    have fits := (batch_starts xs indices cap extra).mp (by rw [ran]; rfl)
    by_cases ok : 1 + extra + misses xs indices < UInt32.size
    · obtain ⟨_, _, _, _, success, _⟩ := batch_success fits ok
      rw [ran] at success
      cases success
      exact ⟨fits, ok, rfl⟩
    · obtain ⟨_, _, bad⟩ := first_miss indices fits.2.2 (Nat.le_of_not_gt ok)
      obtain ⟨_, _, _, _, _, trap, _⟩ := batch_overflow fits bad
      rw [ran] at trap
      cases trap
  · rintro ⟨fits, ok, rfl⟩
    obtain ⟨_, _, _, _, success, _⟩ := batch_success fits ok
    exact ⟨_, success⟩

/-- The number of completed physical calls locates the first index
that needs an increment at a saturated header. -/
theorem batch_trap_iff (xs : Array Small) (indices : List Small) (cap extra k : Nat) :
    (∃ last msg, batch? xs indices cap extra = some (.Trap last msg) ∧
      last.host.runtime.trace.size = k) ↔
      Fits xs cap extra ∧ ∃ prior i, FirstMiss xs indices extra prior i ∧ prior.length = k := by
  constructor
  · rintro ⟨last, msg, failed, len⟩
    have fits := (batch_starts xs indices cap extra).mp (by rw [failed]; rfl)
    by_cases ok : 1 + extra + misses xs indices < UInt32.size
    · obtain ⟨_, _, _, _, success, _⟩ := batch_success fits ok
      rw [failed] at success
      cases success
    · obtain ⟨prior, i, bad⟩ := first_miss indices fits.2.2 (Nat.le_of_not_gt ok)
      obtain ⟨_, _, _, _, _, trap, _, _, length, _⟩ := batch_overflow fits bad
      rw [failed] at trap
      cases trap
      exact ⟨fits, prior, i, bad, length.symm.trans len⟩
  · rintro ⟨fits, prior, i, bad, rfl⟩
    obtain ⟨_, _, _, _, _, trap, _, _, len, _⟩ := batch_overflow fits bad
    exact ⟨_, _, trap, len⟩


end FirBlueprint.Targets.UnifiedFragment.RetainedRead
