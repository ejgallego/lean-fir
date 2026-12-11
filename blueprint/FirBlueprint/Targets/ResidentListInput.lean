import FirBlueprint.Targets.ResidentListAlgorithmsWasmBytesMemory
import FirBlueprint.Targets.CapturedCharges

/-! Executable recognition and a source heap for arbitrary resident lists.
The constructor addresses can occur in any order. The heap models the
fields read by these two algorithms, without imposing a global relation
on the rest of Wasm memory. -/

open Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirBlueprint.Targets.CapturedRealAlgorithms
open private FirBlueprint.Targets.CoreFragment.Examples.findCellListed
  from FirBlueprint.Targets.CoreFragmentPreservation

namespace FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes

variable {mem : Wasm.Mem} {addr tail : UInt32} {xs ys : List Nat} {n : Nat}

private theorem nonNil {head : UInt32} (cell : ConsCell mem addr head tail) : addr ≠ 1 := by
  intro eq
  subst addr
  have := cell.aligned
  contradiction

theorem ResidentImmediateNatList.length_unique (a : ResidentImmediateNatList mem addr xs)
    (b : ResidentImmediateNatList mem addr ys) : xs.length = ys.length := by
  induction a generalizing ys with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ cell => exact absurd rfl (nonNil cell)
  | cons _ cell _ ih =>
    cases b with
    | nil => exact absurd rfl (nonNil cell)
    | cons _ other rest =>
      cases cell.tailSlot.symm.trans other.tailSlot
      exact congrArg Nat.succ (ih rest)

/-- Each constructor starts on an eight-byte boundary. Counting just these
possible starts suffices, even without a disjoint allocation hypothesis. -/
def slotCount (mem : Wasm.Mem) : Nat := min (mem.pages * 8192) (UInt32.size / 8)

def slots (mem : Wasm.Mem) (addr : UInt32) : Nat → List Nat
  | 0 => []
  | k + 1 => addr.toNat / 8 :: slots mem (mem.read32 (addr + 40)) k

private theorem slotAddress {head : UInt32} (cell : ConsCell mem addr head tail) :
    UInt32.ofNat (addr.toNat / 8 * 8) = addr := by
  have := cell.aligned
  rw [show addr.toNat / 8 * 8 = addr.toNat by omega, UInt32.ofNat_toNat]

private theorem slots_spec (input : ResidentImmediateNatList mem addr xs) :
    let path := slots mem addr xs.length
    path.length = xs.length ∧ path.Nodup ∧
      ∀ i ∈ path, i < slotCount mem ∧
        ∃ ys, ResidentImmediateNatList mem (UInt32.ofNat (i * 8)) ys ∧ ys.length ≤ xs.length := by
  induction input with
  | nil => exact ⟨rfl, .nil, by simp [slots]⟩
  | @cons ptr next h ns small cell rest ih =>
    obtain ⟨len, unique, locs⟩ := ih
    have current := ResidentImmediateNatList.cons small cell rest
    have fresh : ptr.toNat / 8 ∉ slots mem next ns.length := by
      intro earlier
      obtain ⟨_, suffix, same, short⟩ := locs _ earlier
      rw [slotAddress cell] at same
      have impossible := current.length_unique same
      rw [List.length_cons] at impossible
      omega
    simp only [List.length_cons, slots, cell.tailSlot, len]
    refine ⟨trivial, List.nodup_cons.mpr ⟨fresh, unique⟩, ?_⟩
    intro i member
    rcases List.mem_cons.mp member with rfl | later
    · refine ⟨?_, h :: ns, ?_, Nat.le_refl _⟩
      · have := cell.wasm32
        have := cell.extent
        unfold slotCount
        omega
      · rw [slotAddress cell]
        exact current
    obtain ⟨fits, suffix, encoded, short⟩ := locs i later
    exact ⟨fits, suffix, encoded, Nat.le.step short⟩

theorem ResidentImmediateNatList.length_bound (input : ResidentImmediateNatList mem addr xs) :
    xs.length ≤ slotCount mem := by
  obtain ⟨len, nd, locs⟩ := slots_spec input
  have count := nd.length_le_of_subset (l₂ := List.range (slotCount mem))
    (fun i member => List.mem_range.mpr (locs i member).1)
  simpa [len] using count

theorem ResidentImmediateNatList.length_fits (input : ResidentImmediateNatList mem addr xs) :
    xs.length ≤ maxImmediatePayload :=
  input.length_bound.trans ((Nat.min_le_right _ _).trans (by decide))

/-- Check the header, extent and fields from the existing representation.
Reject invalid addresses before reading the contents. -/
def readCons? (mem : Wasm.Mem) (addr : UInt32) : Option (Nat × UInt32) :=
  if heapBase ≤ addr.toNat ∧ addr.toNat % 8 = 0 ∧ addr.toNat + 48 ≤ UInt32.size ∧
      addr.toNat + 48 ≤ mem.pages * 65536 then
    let h := mem.read32 (addr + 32)
    let n := h.toNat / 2
    if mem.read32 addr = ObjectKind.constructor.code ∧
        mem.read32 (addr + 4) &&& liveFlag = liveFlag ∧
        mem.read32 (addr + 12) = 48 ∧ mem.read32 (addr + 16) = 1 ∧
        mem.read32 (addr + 20) = 2 ∧ h = natWord n then
      some (n, mem.read32 (addr + 40))
    else none
  else none

private theorem untag (small : n ≤ maxImmediatePayload) : (natWord n).toNat / 2 = n := by
  have bound : n * 2 + 1 < UInt32.size := by
    change n ≤ 2147483647 at small
    change n * 2 + 1 < 4294967296
    omega
  rw [natWord, UInt32.toNat_ofNat_of_lt' bound]
  omega

theorem readCons?_iff : readCons? mem addr = some (n, tail) ↔
    n ≤ maxImmediatePayload ∧ ConsCell mem addr (natWord n) tail := by
  constructor
  · intro read
    unfold readCons? at read
    split at read
    · rename_i fits
      obtain ⟨base, aligned, wasm32, extent⟩ := fits
      dsimp only at read
      split at read
      · rename_i fields
        obtain ⟨kind, live, allocation, tag, size, head⟩ := fields
        cases read
        refine ⟨?_, base, aligned, wasm32, extent, kind, live, allocation, tag, size, head, rfl⟩
        have limit := (mem.read32 (addr + 32)).toNat_lt
        change _ < 4294967296 at limit
        change _ ≤ 2147483647
        omega
      · contradiction
    · contradiction
  · rintro ⟨small, cell⟩
    simp [readCons?, cell.base, cell.aligned, cell.wasm32, cell.extent, cell.kind,
      cell.live, cell.allocation, cell.tag, cell.size, cell.headSlot, cell.tailSlot, untag small]

/-- Traverse in tail position. Reject a repeated pointer immediately, even
in a memory whose page count would permit a much longer list. -/
private def readListLoop (mem : Wasm.Mem) :
    Nat → UInt32 → Std.HashSet UInt32 → List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, ptr, seen, acc =>
    if ptr = 1 then some acc.reverse
    else if ptr ∈ seen then none
    else match readCons? mem ptr with
    | none => none
    | some (head, next) => readListLoop mem fuel next (seen.insert ptr) (head :: acc)

private theorem readListLoop_sound {fuel seen acc}
    (read : readListLoop mem fuel addr seen acc = some ys) :
    ∃ xs, ResidentImmediateNatList mem addr xs ∧ ys = acc.reverse ++ xs := by
  induction fuel generalizing addr seen acc with
  | zero => contradiction
  | succ fuel ih =>
    rw [readListLoop] at read
    split at read
    · subst addr
      cases read
      exact ⟨[], .nil, by simp⟩
    split at read
    · contradiction
    split at read
    · contradiction
    rename_i head next cell
    obtain ⟨small, valid⟩ := readCons?_iff.mp cell
    obtain ⟨xs, rest, eq⟩ := ih read
    exact ⟨_, .cons small valid rest, by simpa using eq⟩

private theorem readListLoop_complete {fuel : Nat} {seen : Std.HashSet UInt32}
    (input : ResidentImmediateNatList mem addr xs) (enough : xs.length < fuel)
    (earlier : ∀ p ∈ seen, ∃ ys, ResidentImmediateNatList mem p ys ∧ xs.length < ys.length)
    (acc : List Nat) :
    readListLoop mem fuel addr seen acc = some (acc.reverse ++ xs) := by
  induction input generalizing fuel seen acc with
  | nil =>
    cases fuel with
    | zero => omega
    | succ => simp [readListLoop]
  | @cons ptr next h ns small cell rest ih =>
    have current := ResidentImmediateNatList.cons small cell rest
    have unseen : ptr ∉ seen := by
      intro already
      obtain ⟨ys, repeated, longer⟩ := earlier _ already
      exact Nat.ne_of_lt longer (current.length_unique repeated)
    have prior : ∀ p ∈ seen.insert ptr,
        ∃ ys, ResidentImmediateNatList mem p ys ∧ ns.length < ys.length := by
      intro p member
      simp only [Std.HashSet.mem_insert, beq_iff_eq] at member
      rcases member with rfl | old
      · exact ⟨_, current, Nat.lt_succ_self _⟩
      obtain ⟨ys, encoded, longer⟩ := earlier p old
      exact ⟨ys, encoded, Nat.lt_trans (Nat.lt_succ_self _) longer⟩
    cases fuel with
    | zero => omega
    | succ fuel =>
      have read := readCons?_iff.mpr ⟨small, cell⟩
      simp [readListLoop, nonNil cell, unseen, read,
        ih (Nat.lt_of_succ_lt_succ enough) prior (h :: acc)]

/-- Read a list using only the memory and input word. The extra unit
of fuel inspects nil. -/
def readList? (mem : Wasm.Mem) (addr : UInt32) : Option (List Nat) :=
  readListLoop mem (slotCount mem + 1) addr ∅ []

theorem readList?_iff :
    readList? mem addr = some xs ↔ ResidentImmediateNatList mem addr xs := by
  constructor
  · intro read
    obtain ⟨ys, encoded, rfl⟩ := readListLoop_sound read
    exact encoded
  · intro input
    exact readListLoop_complete (seen := ∅) input (Nat.lt_succ_of_le input.length_bound)
      (by simp) []

theorem readList?_selfLoop (notNil : addr ≠ 1) (cycle : mem.read32 (addr + 40) = addr) :
    readList? mem addr = none := by
  cases read : readList? mem addr with
  | none => rfl
  | some xs =>
    have encoded := readList?_iff.mp read
    cases encoded with
    | nil => contradiction
    | cons small cell rest =>
      cases cell.tailSlot.symm.trans cycle
      have impossible := (ResidentImmediateNatList.cons small cell rest).length_unique rest
      simp at impossible

theorem ResidentImmediateNatList.unique (a : ResidentImmediateNatList mem addr xs)
    (b : ResidentImmediateNatList mem addr ys) : xs = ys :=
  Option.some.inj ((readList?_iff.mpr a).symm.trans (readList?_iff.mpr b))

def sourceInput (ptr : UInt32) : Value :=
  if ptr = 1 then .object (.tagged 0) else .object (.heap (ptr.toNat / 8))

private def sourceCell (mem : Wasm.Mem) (i : Nat) : HeapCell :=
  let ptr := UInt32.ofNat (i * 8)
  let head := (mem.read32 (ptr + 32)).toNat / 2
  let next := mem.read32 (ptr + 40)
  { object := .ctor { tag := 1, objectFields := #[.object (.tagged (UInt64.ofNat head)),
      sourceInput next], usizeFields := #[], scalarFields := [] } }

/-- Project precisely the visited cells. The location of a constructor is
its aligned address divided by eight. Only the two object fields and the
tag matter to the source reads. -/
def sourceRuntime (mem : Wasm.Mem) (ptr : UInt32) (length : Nat) : RuntimeState :=
  { heap := (slots mem ptr length).map fun i => (i, sourceCell mem i)
    nextLocation := slotCount mem }

private theorem lookupCell {indices : List Nat} {i : Nat} (present : i ∈ indices) :
    findCell? (indices.map fun j => (j, sourceCell mem j)) i = some (sourceCell mem i) := by
  induction indices with
  | nil => contradiction
  | cons j js ih =>
    by_cases eq : j = i
    · simp [eq, findCell?]
    · have later := (List.mem_cons.mp present).resolve_left (Ne.symm eq)
      simp [findCell?, eq, ih later]

private theorem encodedOfSlots {indices : List Nat} {cursor : Nat}
    (input : ResidentImmediateNatList mem addr xs) (cover : slots mem addr xs.length ⊆ indices) :
    EncodedNatList { heap := indices.map fun i => (i, sourceCell mem i), nextLocation := cursor }
      (sourceInput addr) xs := by
  induction input with
  | nil => exact .nil
  | @cons ptr next h ns small cell rest ih =>
    simp only [List.length_cons, slots, cell.tailSlot, List.cons_subset] at cover
    have lookup := lookupCell (mem := mem) cover.1
    have shape : sourceCell mem (ptr.toNat / 8) =
        { object := .ctor { tag := 1, objectFields := #[.object (.tagged (UInt64.ofNat h)),
          sourceInput next], usizeFields := #[], scalarFields := [] } } := by
      simp [sourceCell, slotAddress cell, cell.headSlot, untag small, cell.tailSlot]
    have fits : h < UInt64.size := by
      change h ≤ 2147483647 at small
      change h < 18446744073709551616
      omega
    have natural {runtime : RuntimeState} :
        NatArgument runtime (.object (.tagged (UInt64.ofNat h))) h := by
      simpa only [UInt64.toNat_ofNat_of_lt' fits] using
        (NatArgument.tagged (before := runtime) (UInt64.ofNat h))
    rw [shape] at lookup
    refine .cons ?_ ?_ ?_ natural (ih cover.2) <;>
      simp [sourceInput, nonNil cell, getTag, getObjectField, getConstructor, getLiveCell, lookup,
        Bind.bind, Except.bind, pure, Except.pure]

theorem ResidentImmediateNatList.encoded (input : ResidentImmediateNatList mem addr xs) :
    EncodedNatList (sourceRuntime mem addr xs.length) (sourceInput addr) xs :=
  encodedOfSlots input (List.Subset.refl _)

theorem ResidentImmediateNatList.fresh (input : ResidentImmediateNatList mem addr xs) :
    ∀ loc cell, findCell? (sourceRuntime mem addr xs.length).heap loc = some cell →
      loc < (sourceRuntime mem addr xs.length).nextLocation := by
  intro loc cell found
  have listed := FirBlueprint.Targets.CoreFragment.Examples.findCellListed found
  simp [sourceRuntime] at listed
  exact ((slots_spec input).2.2 _ listed).1

/-- Even when the sum exceeds the *target* immediate range, it fits in
a tagged source natural. The slot bound uses no assumption on address
order or non-overlap of object extents. -/
theorem ResidentImmediateNatList.sum_tagged (input : ResidentImmediateNatList mem addr xs) :
    xs.sum ≤ maxTaggedPayload := by
  have limit := input.length_bound.trans (Nat.min_le_right _ _)
  have size : xs.sum ≤ xs.length * maxImmediatePayload := by
    clear limit
    induction input with
    | nil => simp
    | cons small _ _ ih =>
      rw [List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  exact size.trans ((Nat.mul_le_mul_right _ limit).trans (by decide))

end FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes
