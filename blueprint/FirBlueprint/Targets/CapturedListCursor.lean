import FirBlueprint.Targets.CapturedListEntry

/-! The exact address-space criterion for the concrete list encoder. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment FirBlueprint.Targets.CoreFragment
open private consInfo from FirBlueprint.Targets.CoreFragmentPreservation
open private decodeObjectWords from FirBlueprint.Targets.CoreFragmentExecution

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

private theorem consCost {before after : MemoryState} {head tail word : Word32}
    (valid : before.FrontierInvariant)
    (made : allocateConstructor before consInfo #[head, tail] = .ok (after, word)) :
    after.heapCursor = before.heapCursor + constructorAllocationBytes consInfo ∧
      after.heapCursor ≤ wordModulus := by
  obtain ⟨mid, obj, _, endEq⟩ :=
    allocateConstructor_nonempty_decompose _ _ _ _ _ rfl (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) made
  obtain ⟨raw, alloc, _, pos, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ obj
  have post := MemoryState.allocate_spec _ _ _ _ alloc
  rw [endEq, pos, post.cursor, align8_eq_of_mod_eq_zero _ valid.cursorAligned]
  constructor
  · rfl
  · simpa only [post.addressValue, align8_eq_of_mod_eq_zero _ valid.cursorAligned]
      using post.endWithinAddressSpace

private theorem prependCost {st after : Wasm.Store Host} {n : Nat} {tail word : Word32}
    {s w} (rel : ConcreteRuntimeRel st.host.runtime w s)
    (made : prepend? st n tail = some (after, word)) :
    after.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor +
      (naturalAllocationBytes n + constructorAllocationBytes consInfo) ∧
      after.host.runtime.heap.heapCursor ≤ wordModulus := by
  cases first : allocateNatural st.host.runtime.heap n with
  | error e => simp [prepend?, first, Except.toOption] at made
  | ok pair =>
    obtain ⟨heap, head⟩ := pair
    have cur := NatAddRun.cursor rel.heap.frontier first
    obtain ⟨_, _, _, mid, _⟩ := ConcreteRuntimeRel.allocateNatural rel first
    have valid : heap.FrontierInvariant := mid.heap.frontier
    have read := decodeObjectWords 0 [head, tail]
    simp only [List.map_cons, List.map_nil] at read
    simp only [prepend?, first, Except.toOption, Bind.bind, Option.bind_some, allocCtorFn,
      allocCtorStep, List.length_cons, List.length_nil, Array.size, read] at made
    cases second : allocateConstructor heap consInfo #[head, tail] with
    | error e => simp [replaceHeap, clearFailure, second, trap] at made
    | ok pair =>
      obtain ⟨last, addr⟩ := pair
      have cost := consCost valid second
      simp [replaceHeap, clearFailure, second] at made
      obtain ⟨rfl, rfl⟩ := made
      rw [cur, Nat.add_assoc] at cost
      exact cost

/-- Successful encoding fixes the consumed bytes. Apply sufficiency to
the already encoded tail to recover the heap relation at the next cell. -/
theorem cursor {sym m xs st word}
    (small : ∀ n ∈ xs, n ≤ maxTaggedPayload)
    (made : encode? (initialStore sym m unifiedProvider) xs = some (st, word)) :
    st.host.runtime.heap.heapCursor = heapBase + bytes xs ∧
      heapBase + bytes xs ≤ wordModulus := by
  induction xs generalizing st word with
  | nil =>
    simp only [encode?, Option.some.injEq, Prod.mk.injEq] at made
    obtain ⟨rfl, rfl⟩ := made
    exact ⟨rfl, by decide⟩
  | cons n xs ih =>
    simp only [encode?, Bind.bind, Option.bind_eq_some_iff] at made
    obtain ⟨⟨mid, tail⟩, encoded, step⟩ := made
    have remain : ∀ v ∈ xs, v ≤ maxTaggedPayload :=
      fun v mem => small v (List.mem_cons_of_mem _ mem)
    obtain ⟨cur, room⟩ := ih remain encoded
    obtain ⟨_, _, _, same, ready, _⟩ :=
      encode sym m xs remain (reserve := 0) (by simpa using room)
    cases Option.some.inj (same.symm.trans encoded)
    obtain ⟨next, fits⟩ := prependCost ready.related step
    rw [cur, Nat.add_assoc, ← bytes] at next
    exact ⟨next, next ▸ fits⟩

theorem encode_iff (sym : Fir.Wasm.Module) (m : Wasm.Module)
    {xs} (small : ∀ n ∈ xs, n ≤ maxTaggedPayload) :
    (encode? (initialStore sym m unifiedProvider) xs).isSome = true ↔
      heapBase + bytes xs ≤ wordModulus := by
  constructor
  · intro got
    obtain ⟨⟨st, word⟩, made⟩ := Option.isSome_iff_exists.mp got
    exact (cursor small made).2
  · intro room
    obtain ⟨_, _, _, made, _⟩ := encode sym m xs small (reserve := 0) (by simpa using room)
    exact Option.isSome_iff_exists.mpr ⟨_, made⟩


end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
