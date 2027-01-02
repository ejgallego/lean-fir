module

public import FirTalos.Binary.HostedIncrement
public import FirTalos.ConcreteResidentRelease
public import FirTalos.Resident.FreeListsCode

/-!
# The release of a block

A release has two steps. First the header is marked dead, which leaves a complete
dead block that is in no list. After the children are released, the recycler puts
the block into the free lists of the linked module, and the hosted model adds it
to its list. Both steps keep `StoreView`. `delete` and the recursive decrement
use them.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Wasm FirTalos.Concrete FirTalos.Resident.Reuse FirTalos.Concrete.ResidentRelease

variable {start g : Nat} {a : Store Host} {b : Store Unit}

/-- The bytes of a linear memory as a memory of the model. -/
def bytesOf (mem : Mem) (size : Nat) : LinearMemory := Array.ofFn fun i : Fin size => mem.bytes i

theorem bytesOf_get {mem : Mem} {size x : Nat} : (bytesOf mem size)[x]? = if x < size then some (mem.bytes x) else none := by
  simp only [bytesOf, Array.getElem?_ofFn]
  split <;> rfl

theorem residentRel_bytesOf {t : MemoryState} {mem mem' : Mem} (rel : ResidentMemoryRel t mem) (pages : mem'.pages = mem.pages) :
    ResidentMemoryRel { t with memory := bytesOf mem' t.memory.size } mem' where
  size_eq := by simp only [bytesOf, Array.size_ofFn, pages]; exact rel.size_eq
  size_le := by simp only [bytesOf, Array.size_ofFn]; exact rel.size_le
  byte_eq x lt := by simp [bytesOf]

theorem StoreView.push (view : StoreView start g a b) {w : Word32} {hdr : Header}
    (dead : DeadBlock b.mem a.host.runtime.heap.heapCursor ⟨w, hdr.allocationBytes.toNat⟩)
    (base : heapBase ≤ start)
    (apart : ∀ x ∈ a.host.runtime.heap.released, Apart ⟨w, hdr.allocationBytes.toNat⟩ x) :
    StoreView start g (setHeap a a.host.runtime.heap (ReleasedBlockIndex.free a.host.runtime.heap.released w hdr))
      { b with mem := recycled b.mem ⟨w, hdr.allocationBytes.toNat⟩ } := by
  by_cases least : leastReusable ≤ hdr.allocationBytes.toNat
  swap
  · have one : ReleasedBlockIndex.free a.host.runtime.heap.released w hdr = a.host.runtime.heap.released := by simp [ReleasedBlockIndex.free, least]
    have two : recycled b.mem ⟨w, hdr.allocationBytes.toNat⟩ = b.mem := by simp [recycled, least]
    rw [one, two]
    exact ⟨view.memory, view.lists, view.frontier⟩
  have one : ReleasedBlockIndex.free a.host.runtime.heap.released w hdr = ⟨w, hdr.allocationBytes.toNat⟩ :: a.host.runtime.heap.released := by
    simp [ReleasedBlockIndex.free, least]
  have two : recycled b.mem ⟨w, hdr.allocationBytes.toNat⟩ = pushed b.mem ⟨w, hdr.allocationBytes.toNat⟩ := by simp [recycled, least]
  rw [one, two]
  obtain ⟨t, same, mirrors⟩ := view.memory
  have limit := dead.limit
  have small := view.lists.fits
  have inside := mirrors.frontier.cursorInBounds
  rw [mirrors.cursor] at inside
  have : heapBase = 1024 := rfl
  have : headerBytes = 32 := rfl
  have : leastReusable = 32 := rfl
  have : headerAux3Offset = 28 := rfl
  have lt := slot_lt hdr.allocationBytes.toNat
  dsimp only at limit
  have kept {x : Nat} (link : x < w.value + headerAux3Offset ∨ w.value + leastReusable ≤ x) (table : heapBase ≤ x) :
      (pushed b.mem ⟨w, hdr.allocationBytes.toNat⟩).bytes x = b.mem.bytes x :=
    pushed_bytes (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  have get {x : Nat} (link : x < w.value + headerAux3Offset ∨ w.value + leastReusable ≤ x) (table : heapBase ≤ x) :
      (bytesOf (pushed b.mem ⟨w, hdr.allocationBytes.toNat⟩) t.memory.size)[x]? = t.memory[x]? := by
    rw [bytesOf_get]
    split
    · next lt => rw [kept link table, same.byte_eq x lt, Array.getElem?_eq_getElem lt]
    · next no => rw [Array.getElem?_eq_none (Nat.not_lt.mp no)]
  refine ⟨⟨_, residentRel_bytesOf same (mem' := pushed b.mem ⟨w, hdr.allocationBytes.toNat⟩) rfl, ?_⟩,
    view.lists.push dead least apart, view.frontier⟩
  exact {
    bytes := fun x own lt => by
      have here := own.2 _ (List.mem_cons_self ..)
      dsimp only at here
      have here' : x < w.value + headerAux3Offset ∨ w.value + leastReusable ≤ x :=
        here.imp id (by omega)
      rw [get here' (Nat.le_trans base own.1)]
      exact mirrors.bytes x ⟨own.1, fun r mem => own.2 r (List.mem_cons_of_mem _ mem)⟩ lt
    size := by simp only [bytesOf, Array.size_ofFn]; exact mirrors.size
    cursor := mirrors.cursor
    frontier := {
      cursorAligned := mirrors.frontier.cursorAligned
      cursorInBounds := by simp only [bytesOf, Array.size_ofFn]; exact mirrors.frontier.cursorInBounds
      unusedZero := fun x past lt => by
        have past : a.host.runtime.heap.heapCursor ≤ x := mirrors.cursor ▸ past
        have first := dead.base
        simp only [bytesOf, Array.size_ofFn] at lt
        rw [get (.inr (by omega)) (by dsimp only at first; omega)]
        exact mirrors.frontier.unusedZero x (mirrors.cursor.symm ▸ past) lt }
    low := mirrors.low
    aligned := mirrors.aligned
    least := fun r mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact least
      · exact mirrors.least r mem }

variable {tables : ClosureTables} {h : Spec.Heap .bits32} {am : AddrMap}

/-- The release of a header, on both sides. The object is then a complete dead block that is in no list. -/
theorem StoreView.markDead (view : StoreView start g a b) (rel : HeapRel tables h a.host.runtime.heap am)
    (free : Free a.host.runtime.heap.released h a.host.runtime.heap am) (base : heapBase ≤ start) {l : Spec.Location}
    {c : Spec.HeapCell .bits32} {w : Word32} {hdr : Header} (cell : h[l]? = some c) (live : c.live = true) (map : am l = some w)
    (read : a.host.runtime.heap.readLiveHeader w = .ok hdr) {s' : MemoryState}
    (wrote : writeLiveHeader a.host.runtime.heap w hdr.forRelease = .ok s') :
    StoreView start g (replaceHeap a s') { b with mem := releaseHeaderMemory b.mem (UInt32.ofNat w.value) } ∧
      DeadBlock (releaseHeaderMemory b.mem (UInt32.ofNat w.value)) a.host.runtime.heap.heapCursor ⟨w, hdr.allocationBytes.toNat⟩ := by
  obtain ⟨u, same, mirrors⟩ := view.memory
  have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ w hdr read
  obtain ⟨_, read', limit, _⟩ := rel.at_live cell live map
  cases read.symm.trans read'
  have readU := mirrors.sameHeader free.blocks cell live map read
  have factsU := MemoryState.PrefixExtension.readLiveHeader_facts _ w hdr readU
  have exact_ := mirrors.exactWords free (.inr ⟨l, c, cell, live, map⟩) rel readU
  simp only [writeLiveHeader, bind, Except.bind, pure, Except.pure] at wrote
  split at wrote
  · cases wrote
  next r done =>
  cases wrote
  have least : headerBytes ≤ hdr.allocationBytes.toNat := facts.2.2.2.1
  have size : headerBytes = 32 := rfl
  obtain ⟨r', done', inside, inside', shares, valid⟩ := mirrors.write rel free.blocks cell live map read
    (write := (hdr.forRelease.write · w)) (writes_words (Nat.le_refl _) (by
      simp only [Header.words, List.length_cons, List.length_nil]; omega)) (lifted done)
  have bound : w.value + headerBytes ≤ u.memory.size := by have := factsU.2.2.2.2.2; omega
  have memory := ResidentRelease.ResidentMemoryRel.releaseHeader same exact_ bound done'
  refine ⟨view.write same mirrors rel free.blocks inside inside' shares memory valid base, ?_⟩
  have words := Header.ExactWords.ofWrite_eq_ok bound done'
  refine ⟨Nat.le_trans base (mirrors.above read), ?_, least, facts.2.2.2.2.1, limit, fun i word at_ => ?_⟩
  · have := facts.1
    unfold Word32.classify at this
    repeat' split at this
    all_goals first | assumption | cases this
  · have here : hdr.forRelease.words[i]? = some word := by
      have lt : i < 7 := (List.getElem?_eq_some_iff.mp at_).1
      rw [← at_]
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | omega | simp [Header.words, Header.forRelease, deadWords, Header.flags]
    have := (residentHeaderWord memory words (by rw [inside'.size]; exact bound) here).2
    rwa [← UInt32.ofNat_add] at this

end FirTalos.Linking
