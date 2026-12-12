import FirBlueprint.Targets.CapturedListCost
import FirBlueprint.Targets.CapturedListReads

/-! During the recursive sum all partial results are source tags when
the input has word-sized elements and fits the heap. The target may
promote them, so the allocated bytes remain part of the cursor. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine

open private natValue natWord immediateRelated from FirBlueprint.Targets.CoreFragmentPreservation
open private clearFailure_eq from FirBlueprint.Targets.CoreFragmentUniversal

variable {before rt : RuntimeState} {w next : RefinementWitness} {st : Wasm.Store Host}
  {word : Word32} {n : Nat}

/-- The suffix sum can alter the trace and install new physical words.
An existing natural head can still be decoded when recursion returns. -/
structure Ready (rt : RuntimeState) (w : RefinementWitness) (st : Wasm.Store Host) : Prop where
  related : ConcreteRuntimeRel st.host.runtime w rt
  clean : st.host.failure? = none
  installed : st.host.externals = unifiedProvider
  descriptors : st.host.closureDescriptors = w.closureDescriptors
  budget : st.host.runtime.heap.AddressSpaceBudget 0

theorem zero (state : Ready rt w st) :
    (naturalLiteralFn 0).invoke st [] =
      .Return [physicalOfLane (.word32 (natWord 0 (by decide)))] st := by
  let z := natWord 0 (by decide)
  have same := clearFailure_eq state.clean
  have allocated : allocateNatural st.host.runtime.heap 0 = .ok (st.host.runtime.heap, z) := by
    rfl
  simp only [naturalLiteralFn, naturalLiteralStep, same, allocated, replaceHeap]
  rfl

theorem release (state : Ready rt w st) (obj : ValueRel w .tobject (.word32 word) (natValue n)) :
    ∃ after, (decrementFn 1 true none).invoke st [physicalOfLane (.word32 word)] =
      .Return [] after ∧ Ready rt w after ∧
        after.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor := by
  have unchanged : decValue rt (natValue n) 1 true = .ok rt := by rfl
  obtain ⟨heap, invoked, related, cursor, _⟩ :=
    decrementStep_of_refines_with_capacity (objectFields? := none) state.related obj
      state.descriptors unchanged
  refine ⟨_, invoked, ⟨related, rfl, state.installed, state.descriptors, ?_⟩, cursor⟩
  exact ⟨cursor ▸ state.budget.cursorPositive, cursor ▸ state.budget.endWithinAddressSpace⟩

theorem taggedArgument (rt : RuntimeState) {n : Nat} (tag : n ≤ maxTaggedPayload) :
    NatArgument rt (natValue n) n := by
  simpa [literal, tag] using NatFragment.literalNatArgument rt n

theorem additionHeap {left right : Value} (tag : n ≤ maxTaggedPayload) :
    (NatFragment.additionRuntime rt left right n).heap = rt.heap := by
  change (literal rt (.nat n)).1.heap = _
  simp [literal, tag]

def exhausted (cursor : Nat) : HostFailure :=
  .runtime (.target (.memory (.addressSpaceExhausted (cursor + 40))))

/-- The arithmetic that first fails asks for one 40-byte promotion.
At most 39 bytes of the address space remain. -/
def Exhausted (st : Wasm.Store Host) : Prop :=
  let cursor := st.host.runtime.heap.heapCursor
  cursor ≤ wordModulus ∧ wordModulus < cursor + 40 ∧
    st.host.failure? = some (exhausted cursor)

/-- The suffix already returned when the very next addition exhausted
the address space. The failed host call leaves its cursor unchanged. -/
def FailedAt (base : Nat) (xs : List Nat) (last : Wasm.Store Host) : Prop :=
  Exhausted last ∧ ∃ pre x tail, xs = pre ++ x :: tail ∧
    last.host.runtime.heap.heapCursor = base + sumBytes tail ∧
    maxImmediatePayload < x + tail.sum

theorem FailedAt.cons {base xs last} (err : FailedAt base xs last) (x : Nat) :
    FailedAt base (x :: xs) last := by
  obtain ⟨error, pre, y, ys, rfl, facts⟩ := err
  exact ⟨error, x :: pre, y, ys, rfl, facts⟩

private theorem sumBytes_suffix (pre xs : List Nat) : sumBytes xs ≤ sumBytes (pre ++ xs) := by
  induction pre with
  | nil => exact le_rfl
  | cons n pre ih =>
    rw [List.cons_append, sumBytes]
    exact Nat.le_trans ih (Nat.le_add_right ..)

theorem FailedAt.short {base xs last} (err : FailedAt base xs last)
    (tag : xs.sum ≤ maxTaggedPayload) : wordModulus < base + sumBytes xs := by
  obtain ⟨⟨_, short, _⟩, pre, y, ys, rfl, cursor, promoted⟩ := err
  rw [List.sum_append, List.sum_cons] at tag
  have bound := sumBytes_suffix pre (y :: ys)
  rw [sumBytes, naturalBytes_of_tagged (show y + ys.sum ≤ maxTaggedPayload by omega),
    ite_eq_left promoted] at bound
  omega

private theorem multiple {xs : List Nat} (tag : xs.sum ≤ maxTaggedPayload) :
    40 ∣ sumBytes xs := by
  induction xs with
  | nil => decide
  | cons n xs ih =>
    rw [List.sum_cons] at tag
    rw [sumBytes, naturalBytes_of_tagged tag]
    apply Nat.dvd_add (ih (by omega))
    split <;> simp

/-- Each paid promotion consumes a full 40-byte block. -/
theorem FailedAt.cursor {base xs last} (err : FailedAt base xs last)
    (tag : xs.sum ≤ maxTaggedPayload) :
    last.host.runtime.heap.heapCursor = base + 40 * ((wordModulus - base) / 40) := by
  obtain ⟨⟨paid, short, _⟩, pre, y, ys, rfl, cursor, _⟩ := err
  rw [List.sum_append, List.sum_cons] at tag
  have blocks := multiple (xs := ys) (by omega)
  omega

private theorem prefixCharge (pre : List Nat) {y : Nat} {ys : List Nat}
    (big : maxImmediatePayload < y + ys.sum)
    (tag : (pre ++ y :: ys).sum ≤ maxTaggedPayload) :
    sumBytes (pre ++ y :: ys) = sumBytes ys + 40 * (pre.length + 1) := by
  induction pre with
  | nil =>
    rw [List.nil_append, List.sum_cons] at tag
    rw [List.nil_append, sumBytes, naturalBytes_of_tagged tag, ite_eq_left big]
    simp
  | cons n pre ih =>
    rw [List.cons_append, List.sum_cons] at tag
    have large : maxImmediatePayload < n + (pre ++ y :: ys).sum := by
      rw [List.sum_append, List.sum_cons]
      omega
    rw [List.cons_append, sumBytes, naturalBytes_of_tagged tag, ite_eq_left large,
      ih (by omega), List.length_cons]
    omega

/-- Zero-based position in source order of the first addition to fail
during the right-to-left traversal. -/
def failedIndex (base : Nat) (xs : List Nat) : Nat :=
  sumBytes xs / 40 - ((wordModulus - base) / 40 + 1)

theorem FailedAt.index {base xs last} (err : FailedAt base xs last)
    (tag : xs.sum ≤ maxTaggedPayload) :
    ∃ x tail, xs.drop (failedIndex base xs) = x :: tail ∧
      base + sumBytes tail = last.host.runtime.heap.heapCursor ∧
      maxImmediatePayload < x + tail.sum := by
  have cur := err.cursor tag
  obtain ⟨_, pre, y, ys, rfl, cursor, promoted⟩ := err
  have cost := prefixCharge pre promoted tag
  have index : failedIndex base (pre ++ y :: ys) = pre.length := by
    unfold failedIndex
    omega
  exact ⟨y, ys, by rw [index, List.drop_left], cursor.symm, promoted⟩


end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine
