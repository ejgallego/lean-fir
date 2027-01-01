module

public import Fir.Wasm.Concrete.SpecHeapReuse
public import FirTalos.ConcreteResidentAllocator

/-!
# The free lists of the emitted allocator

The emitted allocator keeps released blocks in linked lists. A table of 256
words at address 0 holds the first block of each list, and the last header word
of a block holds the next one. The model has one list of all released
blocks. `FreeLists` relates the two: the list of each table entry contains the
blocks of the model that belong to this entry, in the same order.

This file has the facts about memory. `FreeListsSearch` and `FreeListsCode` have
the emitted code.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Resident.Reuse

open Fir.Wasm.Concrete
open Fir.Wasm.Concrete.SpecHeap (Apart)
open FirTalos.Concrete FirTalos.Concrete.ResidentAllocator

/-- The table entry for blocks of this size. -/
def slot (bytes : Nat) : Nat := (bytes / 8 - 1) % 256

def word (b : ReleasedBlock) : UInt32 := UInt32.ofNat b.address.value

/-- The address of the word that holds the next block. -/
def linkAt (b : ReleasedBlock) : UInt32 := UInt32.ofNat (b.address.value + headerAux3Offset)

/-- The address of a table entry. -/
def entryAt (i : Nat) : UInt32 := UInt32.ofNat (4 * i)

/-- The header words of a released block of this size. The last word is the link. -/
def deadWords (bytes : Nat) : List UInt32 :=
  [ObjectKind.freed.code, 0, 0, UInt32.ofNat bytes, 0, 0, 0]

/-- A complete released block below the frontier. -/
structure DeadBlock (mem : Wasm.Mem) (frontier : Nat) (b : ReleasedBlock) : Prop where
  base : heapBase ≤ b.address.value
  aligned : b.address.value % 8 = 0
  complete : headerBytes ≤ b.bytes
  bytesAligned : b.bytes % 8 = 0
  limit : b.address.value + b.bytes ≤ frontier
  header : ∀ i w, (deadWords b.bytes)[i]? = some w → mem.read32 (UInt32.ofNat (b.address.value + 4 * i)) = w

/-- The words from `head` on link exactly these blocks. -/
def Chain (mem : Wasm.Mem) : UInt32 → ReleasedBlockIndex → Prop
  | head, [] => head = 0
  | head, b :: rest => head = word b ∧ Chain mem (mem.read32 (linkAt b)) rest

/-- The blocks of one table entry, in the order of the model. -/
def inSlot (blocks : ReleasedBlockIndex) (i : Nat) : ReleasedBlockIndex := blocks.filter (slot ·.bytes = i)

/-- The linked lists in memory represent the list of the model. -/
structure FreeLists (mem : Wasm.Mem) (frontier : Nat) (blocks : ReleasedBlockIndex) : Prop where
  fits : frontier < UInt32.size
  dead : ∀ b ∈ blocks, DeadBlock mem frontier b
  least : ∀ b ∈ blocks, leastReusable ≤ b.bytes
  apart : blocks.Pairwise Apart
  chain : ∀ i < 256, Chain mem (mem.read32 (entryAt i)) (inSlot blocks i)

/-- The bytes that `FreeLists` reads: the table, the headers and the links. -/
def Watched (blocks : ReleasedBlockIndex) (n : Nat) : Prop :=
  n < heapBase ∨ ∃ b ∈ blocks, b.address.value ≤ n ∧ n < b.address.value + leastReusable

section Memory
variable {mem mem' : Wasm.Mem} {frontier : Nat} {blocks : ReleasedBlockIndex} {b : ReleasedBlock}

theorem slot_lt (bytes : Nat) : slot bytes < 256 := Nat.mod_lt _ (by decide)

theorem entry_toNat {i : Nat} (lt : i < 256) : (entryAt i).toNat = 4 * i :=
  UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)

theorem bucketAddressWord_eq {bytes : Nat} (least : 8 ≤ bytes) (fits : bytes < UInt32.size) :
    bucketAddressWord (UInt32.ofNat bytes) = entryAt (slot bytes) := by
  have lt := slot_lt bytes
  have third : (UInt32.ofNat bytes >>> 3).toNat = bytes / 8 := by
    rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' fits]
    simp [Nat.shiftRight_eq_div_pow]
  have less : (UInt32.ofNat bytes >>> 3 - 1).toNat = bytes / 8 - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, third]; exact Nat.div_pos least (by decide)), third]
    rfl
  have masked : ((UInt32.ofNat bytes >>> 3 - 1) &&& 255).toNat = slot bytes := by
    rw [UInt32.toNat_and, less]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  apply UInt32.toNat_inj.mp
  rw [bucketAddressWord, UInt32.toNat_mul, masked, entry_toNat lt]
  change slot bytes * 4 % 4294967296 = _
  omega

theorem read32_congr {n : Nat} (small : n < UInt32.size) (same : ∀ k, n ≤ k → k < n + 4 → mem'.bytes k = mem.bytes k) :
    mem'.read32 (UInt32.ofNat n) = mem.read32 (UInt32.ofNat n) := by
  simp only [Wasm.Mem.read32, UInt32.toNat_ofNat_of_lt' small]
  rw [same n (by omega) (by omega), same (n + 1) (by omega) (by omega), same (n + 2) (by omega) (by omega),
    same (n + 3) (by omega) (by omega)]

theorem Chain.congr {head : UInt32} (chain : Chain mem head blocks)
    (same : ∀ b ∈ blocks, mem'.read32 (linkAt b) = mem.read32 (linkAt b)) : Chain mem' head blocks := by
  induction blocks generalizing head with
  | nil => exact chain
  | cons b rest ih =>
    refine ⟨chain.1, ?_⟩
    rw [same b (List.mem_cons_self ..)]
    exact ih chain.2 fun x mem => same x (List.mem_cons_of_mem _ mem)

theorem DeadBlock.congr {frontier' : Nat} (dead : DeadBlock mem frontier b) (grow : frontier ≤ frontier')
    (same : ∀ i < 7, mem'.read32 (UInt32.ofNat (b.address.value + 4 * i)) =
      mem.read32 (UInt32.ofNat (b.address.value + 4 * i))) : DeadBlock mem' frontier' b :=
  { dead with
    limit := Nat.le_trans dead.limit grow
    header := fun i w at_ => by
      rw [same i (List.getElem?_eq_some_iff.mp at_).1]
      exact dead.header i w at_ }

/-- The lists stay valid when the code writes elsewhere or moves the frontier up. -/
theorem free_lists_frame {frontier' : Nat} (lists : FreeLists mem frontier blocks) (grow : frontier ≤ frontier')
    (fits : frontier' < UInt32.size) (same : ∀ n, Watched blocks n → mem'.bytes n = mem.bytes n) :
    FreeLists mem' frontier' blocks := by
  have small := lists.fits
  refine { fits, dead := fun b at_ => ?_, least := lists.least, apart := lists.apart, chain := fun i lt => ?_ }
  · have dead := lists.dead b at_
    have limit := dead.limit
    have complete := dead.complete
    refine dead.congr grow fun i lt => read32_congr ?_ fun k lo hi => same k (.inr ⟨b, at_, ?_, ?_⟩)
    all_goals simp only [headerBytes, headerAux3Offset, leastReusable] at *; omega
  · have entry : mem'.read32 (entryAt i) = mem.read32 (entryAt i) :=
      read32_congr (by unfold UInt32.size; omega) fun k lo hi => same k (.inl (by unfold heapBase; omega))
    rw [entry]
    refine (lists.chain i lt).congr fun b at_ => ?_
    have at_ := (List.mem_filter.mp at_).1
    have limit := (lists.dead b at_).limit
    have least := lists.least b at_
    refine read32_congr ?_ fun k lo hi => same k (.inr ⟨b, at_, ?_, ?_⟩)
    all_goals simp only [headerBytes, headerAux3Offset, leastReusable] at *; omega

/-- With an empty table there are no released blocks. -/
theorem free_lists_empty (fits : frontier < UInt32.size) (zero : ∀ n < heapBase, mem.bytes n = 0) :
    FreeLists mem frontier [] := by
  refine { fits, dead := by simp, least := by simp, apart := .nil, chain := fun i lt => ?_ }
  have small := entry_toNat lt
  have base : heapBase = 1024 := rfl
  change mem.read32 (entryAt i) = 0
  simp only [Wasm.Mem.read32, small]
  rw [zero _ (by omega), zero _ (by omega), zero _ (by omega), zero _ (by omega)]
  rfl

theorem read32_away {n m : Nat} (value : UInt32) (small : n < UInt32.size) (small' : m < UInt32.size)
    (away : n + 4 ≤ m ∨ m + 4 ≤ n) :
    (mem.write32 (UInt32.ofNat m) value).read32 (UInt32.ofNat n) = mem.read32 (UInt32.ofNat n) := by
  apply ResidentMemoryRel.read32_write32_disjoint
  rw [UInt32.toNat_ofNat_of_lt' small, UInt32.toNat_ofNat_of_lt' small']
  omega

/-- The word that points to the block after `done` in the list of an entry. -/
def pointerTo (i : Nat) (done : ReleasedBlockIndex) : UInt32 :=
  match done.getLast? with
  | none => entryAt i
  | some y => linkAt y

/-- Bounds of a block in the lists, in the form that `omega` needs. -/
theorem FreeLists.bounds (lists : FreeLists mem frontier blocks) (at_ : b ∈ blocks) :
    1024 ≤ b.address.value ∧ 32 ≤ b.bytes ∧ b.address.value + b.bytes < UInt32.size :=
  ⟨(lists.dead b at_).base, lists.least b at_, Nat.lt_of_le_of_lt (lists.dead b at_).limit lists.fits⟩

theorem FreeLists.apart_of_ne (lists : FreeLists mem frontier blocks) {x y : ReleasedBlock} (hx : x ∈ blocks) (hy : y ∈ blocks)
    (ne : x ≠ y) : Apart x y :=
  have : Std.Symm Apart := ⟨fun _ _ => Apart.symm⟩
  lists.apart.forall hx hy ne

/-- A new value in a table entry. -/
theorem write_entry {i : Nat} (value : UInt32) (lt : i < 256) (lists : FreeLists mem frontier blocks) :
    (∀ b ∈ blocks, DeadBlock (mem.write32 (entryAt i) value) frontier b) ∧
      (∀ b ∈ blocks, (mem.write32 (entryAt i) value).read32 (linkAt b) = mem.read32 (linkAt b)) ∧
      (∀ j < 256, j ≠ i → (mem.write32 (entryAt i) value).read32 (entryAt j) = mem.read32 (entryAt j)) := by
  have size : UInt32.size = 4294967296 := rfl
  have link_ : headerAux3Offset = 28 := rfl
  refine ⟨fun b at_ => ?_, fun b at_ => ?_, fun j less ne => ?_⟩
  · obtain ⟨base, least, limit⟩ := lists.bounds at_
    exact (lists.dead b at_).congr (Nat.le_refl _) fun k less => read32_away value (by omega) (by omega) (by omega)
  · obtain ⟨base, least, limit⟩ := lists.bounds at_
    exact read32_away value (by omega) (by omega) (by omega)
  · exact read32_away value (by omega) (by omega) (by omega)

/-- A new value in the link word of `y`. The block `y` may be in the lists. -/
theorem write_link {y : ReleasedBlock} (value : UInt32) (lists : FreeLists mem frontier blocks) (base : 1024 ≤ y.address.value)
    (least : 32 ≤ y.bytes) (limit : y.address.value + y.bytes < UInt32.size) (apart : ∀ b ∈ blocks, b ≠ y → Apart b y) :
    (∀ b ∈ blocks, DeadBlock (mem.write32 (linkAt y) value) frontier b) ∧
      (∀ b ∈ blocks, b ≠ y → (mem.write32 (linkAt y) value).read32 (linkAt b) = mem.read32 (linkAt b)) ∧
      (∀ j < 256, (mem.write32 (linkAt y) value).read32 (entryAt j) = mem.read32 (entryAt j)) := by
  have size : UInt32.size = 4294967296 := rfl
  have link_ : headerAux3Offset = 28 := rfl
  refine ⟨fun b at_ => ?_, fun b at_ ne => ?_, fun j less => ?_⟩
  · obtain ⟨base', least', limit'⟩ := lists.bounds at_
    refine (lists.dead b at_).congr (Nat.le_refl _) fun k less => read32_away value (by omega) (by omega) ?_
    rcases Classical.em (b = y) with rfl | ne
    · omega
    · rcases apart b at_ ne with le | le <;> omega
  · obtain ⟨base', least', limit'⟩ := lists.bounds at_
    refine read32_away value (by omega) (by omega) ?_
    rcases apart b at_ ne with le | le <;> omega
  · exact read32_away value (by omega) (by omega) (by omega)

theorem Chain.skip {head : UInt32} {x y : ReleasedBlock} {ds todo : ReleasedBlockIndex}
    (chain : Chain mem head (ds ++ y :: x :: todo)) (last : mem'.read32 (linkAt y) = mem.read32 (linkAt x))
    (before : ∀ z ∈ ds, mem'.read32 (linkAt z) = mem.read32 (linkAt z))
    (after : ∀ z ∈ todo, mem'.read32 (linkAt z) = mem.read32 (linkAt z)) : Chain mem' head (ds ++ y :: todo) := by
  induction ds generalizing head with
  | nil => exact ⟨chain.1, by rw [last]; exact chain.2.2.congr after⟩
  | cons z ds ih =>
    refine ⟨chain.1, ?_⟩
    rw [before z (List.mem_cons_self ..)]
    exact ih chain.2 fun x mem => before x (List.mem_cons_of_mem _ mem)

theorem takeExact_split {bytes : Nat} {rest : ReleasedBlockIndex} (take : blocks.takeExact bytes = some (b, rest)) :
    ∃ before after, blocks = before ++ b :: after ∧ rest = before ++ after ∧ (∀ x ∈ before, x.bytes ≠ bytes) ∧
      b.bytes = bytes := by
  replace take := ReleasedBlockIndex.takeExact_sound take
  induction take with
  | head exact => exact ⟨[], _, rfl, rfl, by simp, exact⟩
  | tail different _ ih =>
    obtain ⟨before, after, rfl, rfl, miss, same⟩ := ih
    exact ⟨_ :: before, after, rfl, rfl, by simpa using ⟨different, miss⟩, same⟩

theorem takeExact_none {bytes : Nat} (take : blocks.takeExact bytes = none) : ∀ x ∈ blocks, x.bytes ≠ bytes := by
  induction blocks with
  | nil => simp
  | cons b rest ih =>
    unfold ReleasedBlockIndex.takeExact at take
    split at take
    · cases take
    · next different =>
      split at take
      · next none_ => simpa using ⟨different, ih none_⟩
      · cases take

/-- The first block of a size is unique. -/
theorem first_unique {bytes : Nat} {x y : ReleasedBlock} {as bs cs ds : ReleasedBlockIndex}
    (eq : as ++ x :: bs = cs ++ y :: ds) (as_ : ∀ z ∈ as, z.bytes ≠ bytes) (cs_ : ∀ z ∈ cs, z.bytes ≠ bytes)
    (hx : x.bytes = bytes) (hy : y.bytes = bytes) : as = cs ∧ x = y ∧ bs = ds := by
  induction as generalizing cs with
  | nil =>
    cases cs with
    | nil => cases eq; exact ⟨rfl, rfl, rfl⟩
    | cons c cs => cases eq; exact absurd hx (cs_ _ (List.mem_cons_self ..))
  | cons a as ih =>
    cases cs with
    | nil => cases eq; exact absurd hy (as_ _ (List.mem_cons_self ..))
    | cons c cs =>
      injection eq with head tail
      obtain ⟨rfl, same⟩ := ih tail (fun z mem => as_ z (List.mem_cons_of_mem _ mem))
        fun z mem => cs_ z (List.mem_cons_of_mem _ mem)
      exact ⟨by rw [head], same⟩

/-- Taking the first block of a size from the lists. Only one word changes. -/
theorem FreeLists.unlink (lists : FreeLists mem frontier blocks) {bytes : Nat} {rest done todo : ReleasedBlockIndex} {x : ReleasedBlock}
    (take : blocks.takeExact bytes = some (b, rest)) (here : inSlot blocks (slot bytes) = done ++ x :: todo)
    (miss : ∀ z ∈ done, z.bytes ≠ bytes) (hit : x.bytes = bytes) :
    x = b ∧ (∀ z ∈ done, z ∈ rest) ∧
      FreeLists (mem.write32 (pointerTo (slot bytes) done) (mem.read32 (linkAt x))) frontier rest := by
  obtain ⟨before, after, rfl, rfl, miss', rfl⟩ := takeExact_split take
  have lt := slot_lt b.bytes
  have split : inSlot (before ++ b :: after) (slot b.bytes) =
      inSlot before (slot b.bytes) ++ b :: inSlot after (slot b.bytes) := by simp [inSlot]
  obtain ⟨rfl, rfl, rfl⟩ := first_unique (split.symm.trans here)
    (fun z mem => miss' z (List.mem_filter.mp mem).1) miss rfl hit
  have less : ∀ z ∈ before ++ after, z ∈ before ++ b :: after := by simp; tauto
  have sub : (before ++ after).Sublist (before ++ b :: after) := (List.Sublist.refl _).append (List.sublist_cons_self ..)
  refine ⟨rfl, fun z mem => List.mem_append_left _ (List.mem_filter.mp mem).1, ?_⟩
  have chain := lists.chain _ lt
  have apart := lists.apart.sublist (List.filter_sublist (p := fun z => decide (slot z.bytes = slot b.bytes)))
  change (inSlot _ _).Pairwise _ at apart
  rw [split] at chain apart
  have rest : inSlot (before ++ after) (slot b.bytes) = inSlot before (slot b.bytes) ++ inSlot after (slot b.bytes) := by
    simp [inSlot]
  have other : ∀ j ≠ slot b.bytes, inSlot (before ++ after) j = inSlot (before ++ b :: after) j := by
    intro j ne
    simp [inSlot, Ne.symm ne]
  generalize inSlot after (slot b.bytes) = todo at *
  rcases List.eq_nil_or_concat' (inSlot before (slot b.bytes)) with nil | ⟨ds, y, eq⟩
  · rw [nil] at chain rest ⊢
    obtain ⟨dead, links, entries⟩ := write_entry (mem.read32 (linkAt b)) lt lists
    rw [show pointerTo (slot b.bytes) [] = entryAt (slot b.bytes) from rfl]
    refine { lists with
      dead := fun z mem => dead z (less z mem)
      least := fun z mem => lists.least z (less z mem)
      apart := lists.apart.sublist sub
      chain := fun j lt' => ?_ }
    by_cases ne : j = slot b.bytes
    · subst j
      rw [ResidentMemoryRel.read32_write32_self, rest]
      refine chain.2.congr fun z at_ => links z ?_
      exact less z (List.mem_filter.mp (show z ∈ inSlot (before ++ after) _ by rw [rest]; exact at_)).1
    · rw [entries j lt' ne, other j ne]
      exact (lists.chain j lt').congr fun z at_ => links z (List.mem_filter.mp at_).1
  · rw [eq] at chain rest apart ⊢
    have inside : y ∈ before ++ b :: after :=
      less y (List.mem_filter.mp (rest ▸ (by simp) : y ∈ inSlot (before ++ after) (slot b.bytes))).1
    have slotY : slot y.bytes = slot b.bytes := by
      simpa using (List.mem_filter.mp (rest ▸ (by simp) : y ∈ inSlot (before ++ after) (slot b.bytes))).2
    obtain ⟨base, least, limit⟩ := lists.bounds inside
    obtain ⟨dead, links, entries⟩ := write_link (mem.read32 (linkAt b)) lists base least limit fun z at_ => lists.apart_of_ne at_ inside
    have place : pointerTo (slot b.bytes) (ds ++ [y]) = linkAt y := by simp [pointerTo]
    rw [place]
    have irrefl : ¬ Apart y y := fun h => by rcases h with h | h <;> omega
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.pairwise_append, List.pairwise_cons,
      List.mem_cons] at apart
    refine { lists with
      dead := fun z mem => dead z (less z mem)
      least := fun z mem => lists.least z (less z mem)
      apart := lists.apart.sublist sub
      chain := fun j lt' => ?_ }
    rw [entries j lt']
    by_cases ne : j = slot b.bytes
    · subst j
      have member : ∀ z ∈ ds ++ [y] ++ todo, z ∈ before ++ b :: after := fun z at_ => less z (List.mem_filter.mp (rest ▸ at_)).1
      rw [rest]
      simp only [List.append_assoc, List.cons_append, List.nil_append] at chain ⊢
      refine chain.skip (ResidentMemoryRel.read32_write32_self ..) (fun z at_ => links z (member z (by simp [at_])) ?_)
        fun z at_ => links z (member z (by simp [at_])) ?_
      · rintro rfl
        exact irrefl (apart.2.2 z at_ z (.inl rfl))
      · rintro rfl
        exact irrefl (apart.2.1.1 z (.inr at_))
    · rw [other j ne]
      refine (lists.chain j lt').congr fun z at_ => links z (List.mem_filter.mp at_).1 ?_
      rintro rfl
      exact ne (by simpa [slotY, eq_comm] using (List.mem_filter.mp at_).2)

/-- The memory after the recycler has put a block in front of its list. -/
def pushed (mem : Wasm.Mem) (b : ReleasedBlock) : Wasm.Mem :=
  (mem.write32 (linkAt b) (mem.read32 (entryAt (slot b.bytes)))).write32 (entryAt (slot b.bytes)) (word b)

theorem FreeLists.push (lists : FreeLists mem frontier blocks) (dead : DeadBlock mem frontier b) (least : leastReusable ≤ b.bytes)
    (apart : ∀ x ∈ blocks, Apart b x) : FreeLists (pushed mem b) frontier (b :: blocks) := by
  have lt := slot_lt b.bytes
  have base : 1024 ≤ b.address.value := dead.base
  have limit := Nat.lt_of_le_of_lt dead.limit lists.fits
  have away : ∀ x ∈ blocks, x ≠ b := by
    rintro x at_ rfl
    have least : 32 ≤ x.bytes := least
    rcases apart x at_ with h | h <;> omega
  obtain ⟨dead₁, links₁, entries₁⟩ := write_link (mem.read32 (entryAt (slot b.bytes))) lists base least limit
    fun x at_ _ => (apart x at_).symm
  have size : UInt32.size = 4294967296 := rfl
  have link_ : headerAux3Offset = 28 := rfl
  have least' : 32 ≤ b.bytes := least
  have headerKept : DeadBlock (pushed mem b) frontier b := dead.congr (Nat.le_refl _) fun k less => by
    refine (read32_away _ (by omega) (by omega) (by omega)).trans (read32_away _ (by omega) (by omega) (by omega))
  have linkKept : (pushed mem b).read32 (linkAt b) = mem.read32 (entryAt (slot b.bytes)) :=
    (read32_away _ (by omega) (by omega) (by omega)).trans (ResidentMemoryRel.read32_write32_self ..)
  have one : FreeLists (mem.write32 (linkAt b) (mem.read32 (entryAt (slot b.bytes)))) frontier blocks :=
    { fits := lists.fits, dead := dead₁, least := lists.least, apart := lists.apart, chain := fun j lt' => by
        rw [entries₁ j lt']
        exact (lists.chain j lt').congr fun z at_ => links₁ z (List.mem_filter.mp at_).1 (away z (List.mem_filter.mp at_).1) }
  obtain ⟨dead₂, links₂, entries₂⟩ := write_entry (word b) lt one
  refine { fits := lists.fits, dead := ?_, least := ?_, apart := List.pairwise_cons.mpr ⟨apart, lists.apart⟩, chain := fun j lt' => ?_ }
  · simpa using ⟨headerKept, dead₂⟩
  · simpa using ⟨least, lists.least⟩
  · by_cases ne : j = slot b.bytes
    · subst j
      have list : inSlot (b :: blocks) (slot b.bytes) = b :: inSlot blocks (slot b.bytes) := by simp [inSlot]
      rw [list]
      refine ⟨ResidentMemoryRel.read32_write32_self .., ?_⟩
      rw [linkKept, ← entries₁ _ lt]
      exact (one.chain _ lt).congr fun z at_ => links₂ z (List.mem_filter.mp at_).1
    · have list : inSlot (b :: blocks) j = inSlot blocks j := by simp [inSlot, Ne.symm ne]
      rw [list]
      change Chain _ ((Wasm.Mem.write32 _ (entryAt _) _).read32 _) _
      rw [entries₂ j lt' ne]
      exact (one.chain j lt').congr fun z at_ => links₂ z (List.mem_filter.mp at_).1

/-- The recycler writes only the link word of the block and one table entry. -/
theorem pushed_bytes {n : Nat} (fits : b.address.value + headerBytes < UInt32.size)
    (link : n < b.address.value + headerAux3Offset ∨ b.address.value + headerBytes ≤ n)
    (entry : n < 4 * slot b.bytes ∨ 4 * slot b.bytes + 4 ≤ n) : (pushed mem b).bytes n = mem.bytes n := by
  have one := entry_toNat (slot_lt b.bytes)
  have header : headerBytes = 32 := rfl
  have link_ : headerAux3Offset = 28 := rfl
  have two : (linkAt b).toNat = _ := UInt32.toNat_ofNat_of_lt' (by omega)
  rw [pushed, ResidentMemoryRel.bytes_write32_of_disjoint _ _ _ _ (by omega),
    ResidentMemoryRel.bytes_write32_of_disjoint _ _ _ _ (by omega)]

end Memory
end FirTalos.Resident.Reuse
