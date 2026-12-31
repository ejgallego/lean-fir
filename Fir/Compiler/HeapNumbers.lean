module

public import Fir.Compiler.PrimitiveHeap
public import Fir.Wasm.Concrete.SpecHeapNumbers
public import Fir.Wasm.Concrete.SpecHeapReleased
public import Fir.Wasm.Concrete.SpecHeapReuse

/-!
# Allocations keep the numbers canonical

An allocation in a released block copies the header that the operation wrote at the frontier.
The allocators of numbers write the least count of limbs, and the other objects are no numbers.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Wasm.Concrete.SpecHeap
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives

variable {tables : ClosureTables} {s t : MemoryState} {m : AddrMap} {h : Heap .bits32} {a : Word32}
  {blocks rest : ReleasedBlockIndex}

private theorem old_cell {obj : HeapObject .bits32} {l : Nat} {c : HeapCell .bits32} (ne : l ≠ h.size)
    (at_ : (Spec.alloc h obj).1[l]? = some c) : h[l]? = some c := by
  change (h.push { object := obj })[l]? = some c at at_
  have lt := (Array.getElem?_eq_some_iff.mp at_).1
  rw [Array.size_push] at lt
  have bound : l < h.size := by omega
  rw [Array.getElem?_push_lt bound] at at_
  rwa [Array.getElem?_eq_getElem bound]

/-- Only the new block has to be checked, at the place where the operation built it. -/
theorem Numbers.alloc_in (inv : Numbers h s m) (rel : HeapRel tables h s m) (free : Blocks blocks h s m)
    {op : MemoryState → Except ConcreteError (MemoryState × Word32)} {bytes : Nat} {obj : HeapObject .bits32}
    (ok : ∀ {h₀ s₀ t₀ a₀}, HeapRel tables h₀ s₀ m → h₀.size = h.size → op s₀ = .ok (t₀, a₀) →
      Allocates tables s₀ t₀ (m.extend h.size a₀) a₀ bytes obj ∧
        ∀ hdr, t₀.readLiveHeader a₀ = .ok hdr → NumberShape obj hdr)
    (ran : allocateIn op blocks s = .ok (t, rest, a)) :
    Numbers (Spec.alloc h obj).1 t (m.extend h.size a) := by
  have direct (ran : (op s).map (fun (t, a) => (t, blocks, a)) = .ok (t, rest, a)) :
      Numbers (Spec.alloc h obj).1 t (m.extend h.size a) := by
    cases done : op s with
    | error => rw [done] at ran; cases ran
    | ok r =>
      rw [done] at ran
      cases ran
      obtain ⟨new, shape⟩ := ok rel rfl done
      intro l c w r cell live map get
      by_cases eq : l = h.size
      · subst l
        rw [AddrMap.extend_self] at map
        cases map
        simp [Spec.alloc] at cell
        subst c
        exact shape r get
      · rw [AddrMap.extend_other m _ eq] at map
        obtain ⟨r', before, limit, _⟩ := rel.at_live (old_cell eq cell) live map
        have least := (MemoryState.PrefixExtension.readLiveHeader_facts s w r' before).2.2.2.1
        cases (new.growth.readLiveHeader_eq_ok w r' (by omega) before).symm.trans get
        exact inv l c w r (old_cell eq cell) live map before
  unfold allocateIn at ran
  dsimp only at ran
  split at ran
  · exact direct ran
  · next t₀ a₀ done =>
    split at ran
    · exact direct ran
    · next b rest' found =>
      cases ran
      have take := ReleasedBlockIndex.takeExact_sound found
      obtain ⟨new, shape⟩ := ok rel.scratch (by simp [allDead]) done
      have mem := (takeExact_perm take).mem_iff.mpr (List.mem_cons_self ..)
      obtain ⟨heap, limit, least⟩ := free.fits b mem
      have limit' := Nat.le_trans limit rel.frontier.cursorInBounds
      obtain ⟨hdr, read, end_, _⟩ := new.cell
      have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ a₀ hdr read
      have width : (t₀.memory.extract a₀.value (a₀.value + b.bytes)).size ≤ b.bytes := by
        rw [Array.size_extract]; omega
      have same : (s.moveTo t₀ a₀ b).memory.size = s.memory.size := LinearMemory.paste_size ..
      have size : hdr.allocationBytes.toNat ≤ b.bytes := by
        have := new.spent
        have := new.fresh
        have := take.selectedExact
        omega
      have copied : Copied t₀.memory (s.moveTo t₀ a₀ b).memory a₀.value b.address.value hdr.allocationBytes.toNat := by
        intro off lt
        have two : a₀.value + off < t₀.memory.size := by omega
        have one : (s.moveTo t₀ a₀ b).memory[b.address.value + off]? = t₀.memory[a₀.value + off]? := by
          refine (LinearMemory.paste_byte _ _ (by rw [Array.size_extract]; omega) (by omega)).trans ?_
          rw [Array.getElem?_extract, ite_eq_left (by omega)]
        simp only [LinearMemory.readByte, one, Array.getElem?_eq_getElem two]
      intro l c w r cell live map get
      by_cases eq : l = h.size
      · subst l
        rw [AddrMap.extend_self] at map
        cases map
        simp [Spec.alloc] at cell
        subst c
        have here := Copied.live (t := s.moveTo t₀ a₀ b) (q := b.address) copied read heap (by rw [same]; omega)
        cases here.symm.trans get
        exact shape _ read
      · rw [AddrMap.extend_other m _ eq] at map
        have old := old_cell eq cell
        obtain ⟨r', before, _⟩ := rel.at_live old live map
        have small := (MemoryState.PrefixExtension.readLiveHeader_facts s w r' before).2.2.2.1
        have apart := free.live b mem l c w r' old live map before
        have bytes : ∀ off, w.value ≤ off → off < w.value + headerBytes →
            (s.moveTo t₀ a₀ b).memory.readByte off = s.memory.readByte off := by
          intro off lo hi
          simp only [LinearMemory.readByte]
          rw [show (s.moveTo t₀ a₀ b).memory[off]? = s.memory[off]? from
            LinearMemory.paste_other _ _ (by rcases apart with h | h <;> dsimp only at h <;> omega), same]
        cases (readLiveHeader_of_bytes_eq (Nat.le_of_eq same.symm) before bytes).symm.trans get
        exact inv l c w r old live map before

/-- The allocators of the runtime write canonical numbers. -/
theorem leaf_number (rel : HeapRel tables h s m) {o : HeapObject .bits32}
    (fine : answerable (.leaf o) = true) (ok : allocateLeaf s o = .ok (t, a)) :
    ∀ hdr, t.readLiveHeader a = .ok hdr → NumberShape o hdr := by
  have p := allocateLeaf_placed rel fine ok
  intro hdr read
  obtain ⟨hdr', read', inside, _⟩ := p.cell m
  cases read.symm.trans read'
  cases o with
  | natural n =>
    have big : Impure.maxTaggedPayload < n := of_decide_eq_true fine
    obtain ⟨count, mid, counted, alloc, write, cursor⟩ := allocateNatural_heap_decompose s t n a big ok
    obtain ⟨small, rfl⟩ := uint32Field_success _ _ _ counted
    have room := (rel.frontier.allocateObject alloc).cursorInBounds
    rw [MemoryState.allocateObject_extent alloc, align8_limbs] at room
    have frame := mid.readLiveHeader_of_writeNaturalLimbs t.memory a _
      (writeNaturalLimbs_post _ _ _ _ _ (by rw [Nat.zero_add]; omega) write)
    have old := MemoryState.readLiveHeader_of_allocateObject_eq_ok _ _ _ _ _ _ _ _ _ _ alloc
    have get : t.readLiveHeader a = .ok _ := frame.trans old
    cases read.symm.trans get
    obtain ⟨raw, rawAlloc, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ alloc
    have within := (MemoryState.allocate_spec _ _ _ _ rawAlloc).endWithinAddressSpace
    rw [align8_align8, align8_limbs] at within
    have word : wordModulus = UInt32.size := rfl
    have nz : a.value ≠ 0 := by
      intro zero
      have := p.heap
      simp [Word32.classify, zero] at this
    refine ⟨big, UInt32.toNat_ofNat_of_lt' small, rfl, rfl, ?_⟩
    simp only [Header.forAllocation, align8_limbs]
    exact UInt32.toNat_ofNat_of_lt' (by omega)
  | integer i =>
    obtain ⟨count, mid, counted, alloc, write, cursor⟩ := allocateInteger_decompose s t i a ok
    obtain ⟨small, rfl⟩ := uint32Field_success _ _ _ counted
    have room := (rel.frontier.allocateObject alloc).cursorInBounds
    rw [MemoryState.allocateObject_extent alloc, align8_limbs] at room
    have frame := mid.readLiveHeader_of_writeNaturalLimbs t.memory a _
      (writeNaturalLimbs_post _ _ _ _ _ (by rw [Nat.zero_add]; omega) write)
    have old := MemoryState.readLiveHeader_of_allocateObject_eq_ok _ _ _ _ _ _ _ _ _ _ alloc
    cases read.symm.trans (frame.trans old)
    exact ⟨by simpa [answerable] using fine, UInt32.toNat_ofNat_of_lt' small⟩
  | _ => trivial

end Fir.Wasm.Concrete.SpecHeap
