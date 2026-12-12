import FirBlueprint.Targets.UnifiedGetEntry

/-! No caller-supplied runtime, witnesses or prepared operands. In range
the generated export returns the immediate element, and outside it
retains the receiver that was also passed as the fallback. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open FirBlueprint.Targets (NatArgument)


open private each from FirBlueprint.Targets.UnifiedGetEntry
open private mappedObject from FirBlueprint.Targets.ArrayFragmentPreservation
open private natWord from FirBlueprint.Targets.CoreFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.RetainedRead

def readMany? (xs : Array Small) (index : Small) (capacity extra n : Nat) :
    Option (Wasm.Result Host) := do
  let c ← (checkUnifiedCompilation program).toOption
  let (st, addr) ← prepare c xs capacity extra
  let idx ← c.target.wasmModule.findExport entry.toString
  return run c.target.wasmModule idx c.hosts.env (arguments addr addr (encode index)) n st

def answer (xs : Array Small) (index : Small) : Wasm.Value :=
  match xs[index.val]? with
  | none => .i32 (UInt32.ofNat heapBase)
  | some x => physical (encode x)

variable {xs : Array Small} {index : Small} {capacity extra n : Nat}

private theorem from_live {c st addr} (ok : checkUnifiedCompilation program = .ok c)
    (made : prepare c xs capacity extra = some (st, addr)) :
    readMany? xs index capacity extra n = evaluate? st addr addr (encode index) n := by
  simp only [readMany?, evaluate?, ok, Except.toOption, Bind.bind, Option.bind_some, made]

private theorem word_eq {w : RefinementWitness} {addr word : Word32}
    (tags : w.promotedTags = []) (mapped : w.locations.lookup? 0 = some addr)
    (base : addr.value = heapBase)
    (repr : ValueRel w .tobject (.word32 word) (selectedValue xs index)) :
    physical word = answer xs index := by
  unfold selectedValue elements at repr
  rw [Array.getElem?_map] at repr
  unfold answer
  cases item : xs[index.val]? with
  | none =>
    rw [item] at repr
    have same := mappedObject (location := 0) repr
    cases Option.some.inj (mapped.symm.trans same)
    simp [physical, physicalOfLane, base]
  | some x =>
    rw [item] at repr
    change ValueRel w .tobject (.word32 word) (.object (.tagged (UInt64.ofNat x.val))) at repr
    cases repr with
    | tobject obj =>
      cases obj with
      | tagged tag =>
        cases tag with
        | immediate =>
          have small := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ x.isLt)
            (by decide : maxImmediatePayload < UInt64.size)
          simp [physical, physicalOfLane, encode, natWord, Word32.encodeImmediate,
            UInt64.toNat_ofNat_of_lt' small]
        | promoted found => simp [PromotedTags.Contains, tags] at found

private theorem answers_eq {w : RefinementWitness} {addr : Word32} {values : List Wasm.Value}
    (tags : w.promotedTags = []) (mapped : w.locations.lookup? 0 = some addr)
    (base : addr.value = heapBase) (valuesOk : Answers w (selectedValue xs index) n values) :
    values = List.replicate n (answer xs index) := by
  apply List.eq_replicate_iff.mpr
  refine ⟨valuesOk.1, ?_⟩
  intro x mem
  obtain ⟨_, rfl, repr⟩ := valuesOk.2 x mem
  exact word_eq tags mapped base repr

private theorem enough_iff (count : 1 + extra < UInt32.size) :
    Enough (allowance xs index extra) n ↔ index.val < xs.size ∨ 1 + extra + n < UInt32.size := by
  unfold Enough allowance
  split
  · simp [*]
  · simp only [Option.some.injEq, forall_eq']
    omega

theorem read_many (size : xs.size ≤ capacity)
    (room : heapBase + residentArrayAllocationBytes capacity ≤ wordModulus)
    (count : 1 + extra < UInt32.size)
    (can : index.val < xs.size ∨ 1 + extra + n < UInt32.size) :
    ∃ last, readMany? xs index capacity extra n =
      some (.Success (List.replicate n (answer xs index)) last) ∧
      last.host.runtime.heap.heapCursor = heapBase + residentArrayAllocationBytes capacity ∧
      last.host.runtime.trace.size = n ∧ last.host.failure? = none := by
  obtain ⟨c, ok, _, layout⟩ := compiled
  obtain ⟨st, addr, w, made, start, tags, mapped, base, cursor, events⟩ :=
    ready c xs index size room count
  obtain ⟨values, last, ran, results, _, used, recorded, clean⟩ :=
    evaluate_success start ((enough_iff count).mpr can)
  rw [from_live ok made, ran, answers_eq tags mapped base results]
  refine ⟨last, rfl, used.trans cursor, by omega, ?_⟩
  cases n with
  | succ => exact clean (by omega)
  | zero =>
    simp only [evaluate?, ok, Except.toOption, Bind.bind, Option.bind_some, layout.exportIndex, run] at ran
    cases ran
    unfold prepare at made
    simp only [Bind.bind, Option.bind] at made
    split at made <;> try contradiction
    dsimp only at made
    split at made <;> try contradiction
    cases made
    rfl

theorem read_overflow (size : xs.size ≤ capacity)
    (room : heapBase + residentArrayAllocationBytes capacity ≤ wordModulus)
    (count : 1 + extra < UInt32.size) (outside : xs.size ≤ index.val)
    (overflow : UInt32.size ≤ 1 + extra + n) :
    ∃ last msg, readMany? xs index capacity extra n = some (.Trap last msg) ∧
      last.host.failure? = some IncrementFirstOverflow.overflowFailure ∧
      last.host.runtime.heap.heapCursor = heapBase + residentArrayAllocationBytes capacity ∧
      last.host.runtime.trace.size = UInt32.size - 2 - extra := by
  obtain ⟨c, ok, _⟩ := compiled
  obtain ⟨st, addr, w, made, start, _, _, _, cursor, events⟩ := ready c xs index size room count
  rw [allowance, ite_eq_right (Nat.not_lt.mpr outside)] at start
  obtain ⟨last, msg, trap, failed, _, used, recorded⟩ := evaluate_trap start (n := n) (by omega)
  rw [from_live ok made]
  exact ⟨last, msg, trap, failed, used.trans cursor, by omega⟩

private theorem allocation_bounds {state heap : MemoryState} {words : Array Word32}
    {addr : Word32} (valid : state.FrontierInvariant)
    (made : allocateResidentArray state words capacity = .ok (heap, addr)) :
    words.size ≤ capacity ∧ capacity < UInt32.size ∧
      state.heapCursor + residentArrayAllocationBytes capacity ≤ wordModulus ∧ addr.classify = .heap := by
  by_cases size : words.size ≤ capacity
  · by_cases field : capacity < UInt32.size
    · obtain ⟨mid, step, _⟩ :=
        allocateResidentArray_decompose _ _ _ _ _ size (size.trans_lt field) field made
      obtain ⟨_, fresh, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ step
      have extent := MemoryState.allocate_spec _ _ _ _ fresh
      have room := extent.endWithinAddressSpace
      rw [valid.allocateObject_address step, align8_align8] at room
      exact ⟨size, field, room, extent.addressClass⟩
    · by_cases length : words.size < UInt32.size <;>
        simp [allocateResidentArray, size, uint32Field, length, field, Bind.bind, Except.bind] at made
  · simp [allocateResidentArray, size, Bind.bind, Except.bind] at made

theorem prepared_only_if {c st addr} (made : prepare c xs capacity extra = some (st, addr)) :
    xs.size ≤ capacity ∧ heapBase + residentArrayAllocationBytes capacity ≤ wordModulus ∧
      1 + extra < UInt32.size := by
  let start := initialStore c.symbolic c.target.wasmModule unifiedProvider
  have valid := (UnifiedFragment.fresh c.symbolic c.target.wasmModule
    (reserve := 0) (by decide)).related.heap.frontier
  unfold prepare at made
  cases alloc : allocateResidentArray start.host.runtime.heap (xs.map encode) capacity with
  | error =>
    unfold start at alloc
    simp [alloc, Except.toOption] at made
  | ok pair =>
    obtain ⟨heap, address⟩ := pair
    obtain ⟨size, field, room, shape⟩ := allocation_bounds valid alloc
    have length : xs.size ≤ capacity := by simpa using size
    refine ⟨length, room, ?_⟩
    obtain ⟨header, _, obj, rc, ordinary, _⟩ :=
      allocateResidentArray_objectRel _ _ {} _ (elements xs) _ _ valid (by simp [elements])
        (by simpa [elements]) (by simpa [elements] using length.trans_lt field)
        field (each xs _) alloc
    by_contra tooMany
    have bad : incrementReference heap address extra true =
        .error (.target (.headerValueOverflow "reference count" (1 + extra))) := by
      have notTag : header.isPromotedTag = false := by simp [Header.isPromotedTag, ordinary]
      simp [incrementReference, shape, liftMemory, obj.headerRead, notTag, ordinary, rc,
        uint32Field, tooMany, Bind.bind, Except.bind]
    unfold start at alloc
    simp [alloc, bad, Except.toOption] at made

def Fits (xs : Array Small) (capacity extra : Nat) : Prop :=
  xs.size ≤ capacity ∧ heapBase + residentArrayAllocationBytes capacity ≤ wordModulus ∧
    1 + extra < UInt32.size

theorem starts_iff (xs : Array Small) (index : Small) (capacity extra n : Nat) :
    (readMany? xs index capacity extra n).isSome = true ↔ Fits xs capacity extra := by
  obtain ⟨c, ok, _, layout⟩ := compiled
  simp only [readMany?, ok, Except.toOption, Bind.bind, Option.bind_some, layout.exportIndex]
  cases made : prepare c xs capacity extra with
  | none =>
    constructor
    · intro h; contradiction
    · rintro ⟨size, room, count⟩
      obtain ⟨_, _, _, yes, _⟩ := prepare_ok c xs size room count
      rw [made] at yes
      contradiction
  | some pair =>
    obtain ⟨st, addr⟩ := pair
    exact iff_of_true rfl (prepared_only_if made)

theorem read_many_iff (xs : Array Small) (index : Small) (capacity extra n : Nat)
    (values : List Wasm.Value) :
    (∃ last, readMany? xs index capacity extra n = some (.Success values last)) ↔
      Fits xs capacity extra ∧ (index.val < xs.size ∨ 1 + extra + n < UInt32.size) ∧
        values = List.replicate n (answer xs index) := by
  constructor
  · rintro ⟨last, ran⟩
    have fits := (starts_iff xs index capacity extra n).mp (by rw [ran]; rfl)
    refine ⟨fits, ?_⟩
    obtain ⟨size, room, count⟩ := fits
    by_cases can : index.val < xs.size ∨ 1 + extra + n < UInt32.size
    · obtain ⟨_, done, _⟩ := read_many size room count can
      rw [ran] at done
      cases done
      exact ⟨can, rfl⟩
    · obtain ⟨_, _, trap, _⟩ := read_overflow (index := index) (n := n) size room count
        (by omega) (by omega)
      rw [ran] at trap
      cases trap
  · rintro ⟨⟨size, room, count⟩, can, rfl⟩
    obtain ⟨last, ran, _⟩ := read_many size room count can
    exact ⟨last, ran⟩


end FirBlueprint.Targets.UnifiedFragment.RetainedRead
