import FirBlueprint.Targets.UnifiedProductHeap

/-! Inspect the actual trace and final memory of the mixed export. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ScalarFragment.Examples (roundTripRuntime)
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.UnifiedFragment.Examples.Showcase

private theorem productLookup (base m j : Nat) (tail : Heap) (lt : j < m) :
    findCell? (products base m ++ tail) (base + j) = some (productCell j) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases last : m = j
    · subst m
      simp [products, findCell?]
    · simp [products, findCell?, last, ih (by omega)]

variable {x k : UInt64} {t : RuntimeState} {j : Nat}

/-- The lookup for a product too large for a source tag. Only the
outermost product was released by the caller. -/
theorem Released.product_lookup (released : Released x k t)
    (bound : k.toNat ≤ maxTaggedPayload + 1) (large : 20 < j) (le : j ≤ k.toNat) :
    findCell? t.heap (2 + (j - 21)) =
      some (if j = k.toNat then dead (productCell (j - 21)) else productCell (j - 21)) := by
  rw [(released.heap_eq bound).1, show k.toNat - 20 = (k.toNat - 21) + 1 by omega, dropped]
  by_cases last : j = k.toNat
  · subst j
    simp [findCell?]
  · have ne : k.toNat - 21 ≠ j - 21 := by omega
    simp [findCell?, ne, last, productLookup 2 _ _ _ (by omega : j - 21 < k.toNat - 21)]

/-- Read the lane from the actual multiplication event. Indices in
the trace start at zero. -/
def productWord? (rt : ConcreteRuntimeState) (n j : Nat) : Option Word32 := do
  let event ← rt.trace[2 * n + j]?
  guard (event.name == ``Nat.mul)
  let .word32 word := event.result | none
  return word

private theorem asObject {w kind lane ref} (rel : ValueRel w kind lane (.object ref)) :
    ∃ word, lane = .word32 word ∧ ObjectReferenceRel w word ref := by
  cases rel with
  | object heap => exact ⟨_, rfl, .heap heap⟩
  | tagged tag => exact ⟨_, rfl, .tagged tag⟩
  | tobject obj => exact ⟨_, rfl, obj⟩

private theorem productWord {rt w} (released : Released x k t)
    (related : ConcreteRuntimeRel rt w t)
    (bound : k.toNat ≤ maxTaggedPayload + 1) (pos : 1 ≤ j) (le : j ≤ k.toNat) :
    ∃ word, productWord? rt k.toNat j = some word ∧
      (if j ≤ 20 then TaggedReferenceRel w word (UInt64.ofNat j.factorial)
       else HeapReferenceRel w word (2 + (j - 21))) := by
  obtain ⟨ev, found, name, value⟩ := factorialEvent k.toNat j (roundTripRuntime x)
    (.object (.tagged k)) bound pos le
  have source : t.trace[2 * k.toNat + j]? = some ev := by
    rw [released.trace]
    change (answer x k).1.trace[0 + 2 * k.toNat + j]? = some ev at found
    rwa [Nat.zero_add] at found
  have index : 2 * k.toNat + j < rt.trace.size := by
    rw [related.trace.size, released.events]
    omega
  have present := Array.getElem?_eq_getElem index
  have pair := related.trace.events _ _ _ present source
  have result := pair.result
  rw [value, factorialValue] at result
  have obtainWord {word} (lane : rt.trace[2 * k.toNat + j].result = .word32 word) :
      productWord? rt k.toNat j = some word := by
    simp [productWord?, present, pair.name, name, lane]
  by_cases small : j ≤ 20
  · rw [ite_eq_left small] at result
    obtain ⟨word, lane, obj⟩ := asObject result
    cases obj with
    | tagged tag => exact ⟨word, obtainWord lane, by rw [ite_eq_left small]; exact tag⟩
  · rw [ite_eq_right small] at result
    obtain ⟨word, lane, obj⟩ := asObject result
    cases obj with
    | heap addr => exact ⟨word, obtainWord lane, by rw [ite_eq_right small]; exact addr⟩


/-- Replay the provider's checked natural decoder on an event lane
using the final store. This can observe that a product has died. -/
def inspectProduct? (rt : ConcreteRuntimeState) (n j : Nat) :
    Option (Except ConcreteError Nat) :=
  (productWord? rt n j).map (decodeNaturalOperand rt.heap)

private theorem decodeDead {heap word} (dead : DeadCellRel heap word) :
    decodeNaturalOperand heap word = .error (.sourceAddress (.deadObject word)) := by
  obtain ⟨_, _, heapWord, _⟩ := dead.header
  rw [decodeNaturalOperand, heapWord, dead.readLiveHeader_eq]
  rfl

/-- All trace products except the dropped heap result still decode
from the final concrete memory. The stale pointer fails at its own
physical address. -/
theorem inspect {rt w} (released : Released x k t)
    (related : ConcreteRuntimeRel rt w t)
    (bound : k.toNat ≤ maxTaggedPayload + 1) (pos : 1 ≤ j) (le : j ≤ k.toNat) :
    if 20 < j ∧ j = k.toNat then
      ∃ word, productWord? rt k.toNat j = some word ∧
        inspectProduct? rt k.toNat j = some (.error (.sourceAddress (.deadObject word)))
    else inspectProduct? rt k.toNat j = some (.ok j.factorial) := by
  obtain ⟨word, read, repr⟩ := productWord released related bound pos le
  have access : inspectProduct? rt k.toNat j = some (decodeNaturalOperand rt.heap word) := by
    simp [inspectProduct?, read]
  by_cases small : j ≤ 20
  · rw [ite_eq_left small] at repr
    have exactNat : (UInt64.ofNat j.factorial).toNat = j.factorial := by
      have tag := (factorialTagged_iff _).mpr small
      unfold maxTaggedPayload at tag
      exact UInt64.toNat_ofNat_of_lt' (by change j.factorial < 18446744073709551616; omega)
    rw [ite_eq_right (by omega : ¬ (20 < j ∧ j = k.toNat)), access,
      decodeNaturalOperand_tagged related.heap repr, exactNat]
  · rw [ite_eq_right small] at repr
    have found := released.product_lookup bound (by omega : 20 < j) le
    split
    · rename_i h
      rw [ite_eq_left h.2] at found
      have dead := related.heap.deadCellRel repr found rfl
      exact ⟨word, read, by rw [access, decodeDead dead]⟩
    · rename_i h
      rw [ite_eq_right (by omega : j ≠ k.toNat)] at found
      have cell : (productCell (j - 21)).object = .natural j.factorial := by
        simp [productCell, show 21 + (j - 21) = j by omega]
      obtain ⟨_, admitted⟩ := related.heap.naturalValidatorAdmission repr found rfl cell
      rw [access, decodeNaturalOperand_natural admitted]

/-- At indices 13 through 20 the decoder succeeds even after the
outermost decrement because the physical natural is a persistent tag. -/
theorem persistent {rt w} (released : Released x k t)
    (related : ConcreteRuntimeRel rt w t)
    (bound : k.toNat ≤ maxTaggedPayload + 1) (large : 13 ≤ j) (small : j ≤ 20) (le : j ≤ k.toNat) :
    ∃ word header, productWord? rt k.toNat j = some word ∧
      rt.heap.readLiveHeader word = .ok header ∧ header.persistent = true ∧
      header.refCount = 0 ∧ header.aux0 = promotedTagMarker := by
  obtain ⟨word, read, repr⟩ := productWord released related bound (by omega : 1 ≤ j) le
  rw [ite_eq_left small] at repr
  cases repr with
  | immediate payload fits =>
    have tag := (factorialTagged_iff _).mpr small
    unfold maxTaggedPayload at tag
    rw [UInt64.toNat_ofNat_of_lt' (by change j.factorial < 18446744073709551616; omega)] at fits
    exact absurd ((Nat.factorial_le large).trans fits)
      (by decide +kernel : ¬ (13 : Nat).factorial ≤ maxImmediatePayload)
  | promoted mapped =>
    obtain ⟨header, headerRead, _, pers, rc, marker, _⟩ :=
      (related.heap.promoted _ _ mapped).header
    exact ⟨word, header, read, headerRead, pers, rc, marker⟩


/-- Observable consequences for the target runtime alone. -/
structure ProductTrace (rt : ConcreteRuntimeState) (n : Nat) : Prop where
  size : rt.trace.size = 3 * n + 1
  decode : ∀ j, 1 ≤ j → j ≤ n →
    if 20 < j ∧ j = n then
      ∃ word, productWord? rt n j = some word ∧
        inspectProduct? rt n j = some (.error (.sourceAddress (.deadObject word)))
    else inspectProduct? rt n j = some (.ok j.factorial)
  promoted : ∀ j, 13 ≤ j → j ≤ 20 → j ≤ n →
    ∃ word header, productWord? rt n j = some word ∧
      rt.heap.readLiveHeader word = .ok header ∧ header.persistent = true ∧
      header.refCount = 0 ∧ header.aux0 = promotedTagMarker

/-- All sufficiently fuelled target runs expose the same live and
stale trace entries through the provider decoder. -/
theorem traceRange :
    ∃ symbolic target hosts, Compiles showcaseProgram symbolic target hosts ∧
      ∀ x k : UInt64, k.toNat ≤ 70201 →
        ConcreteExportTerminatesWith hosts.env target.wasmModule showcaseName.toString
          (initialStore symbolic target.wasmModule unifiedProvider)
          [.i32 (UInt32.ofNat (k.toNat * 2 + 1)), .i64 x]
          (fun store results => store.host.failure? = none ∧ results = [.i64 x] ∧
            ProductTrace store.host.runtime k.toNat) := by
  obtain ⟨symbolic, target, hosts, compiled, agree⟩ := range
  refine ⟨symbolic, target, hosts, compiled, ?_⟩
  intro x k fits
  have bound : k.toNat ≤ maxTaggedPayload + 1 := fits.trans (by decide)
  obtain ⟨t, released, _, idx, exported, threshold, runs⟩ := agree x k fits
  refine ⟨idx, exported, threshold, fun fuel enough => ?_⟩
  obtain ⟨vs, st, ran, ⟨w, _, related, clear, _, _⟩, word⟩ := runs fuel enough
  exact ⟨vs, st, ran, clear, word, related.trace.size.trans released.events,
    fun _ => inspect released related bound, fun _ => persistent released related bound⟩

end FirBlueprint.Targets.UnifiedFragment.Examples.Showcase
