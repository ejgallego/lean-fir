module

public import FirTalos.Binary.HostedRelease

/-!
# Blocks that wait for the end of their release

While the children of an object are released, the object is dead and in no list,
and the code still reads the other children from its block. `Keeps` says that a
step leaves such blocks as they are. Here it is proved for the three steps of the
recursive decrement that write: the release of a header, the recycler, and the
smaller count of an object that has other references.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Wasm FirTalos.HostedSteps FirTalos.Concrete FirTalos.Resident.Reuse FirTalos.Concrete.ResidentRelease

variable {start : Nat} {held : ReleasedBlockIndex} {mem mem' mem'' : Mem}

theorem Keeps.refl : Keeps start held mem mem := ⟨rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Keeps.trans (one : Keeps start held mem mem') (two : Keeps start held mem' mem'') : Keeps start held mem mem'' :=
  ⟨two.pages.trans one.pages, fun r at_ x lo hi => (two.bytes r at_ x lo hi).trans (one.bytes r at_ x lo hi),
    fun x lo out => (two.other x lo (by rw [one.pages]; exact out)).trans (one.other x lo out)⟩

theorem Keeps.sub {held' : ReleasedBlockIndex} (keeps : Keeps start held mem mem') (sub : ∀ r ∈ held', r ∈ held) : Keeps start held' mem mem' :=
  ⟨keeps.pages, fun r at_ => keeps.bytes r (sub r at_), keeps.other⟩

/-- A word of a block that is kept. -/
theorem Keeps.read (keeps : Keeps start held mem mem') {r : ReleasedBlock} (at_ : r ∈ held) {n : Nat} (lt : n < UInt32.size)
    (lo : r.address.value ≤ n) (hi : n + 4 ≤ r.address.value + r.bytes) :
    mem'.read32 (UInt32.ofNat n) = mem.read32 (UInt32.ofNat n) :=
  read32_congr lt fun k first last => keeps.bytes r at_ k (by omega) (by omega)

/-- A block that is kept stays a dead block. -/
theorem Keeps.dead (keeps : Keeps start held mem mem') {r : ReleasedBlock} (at_ : r ∈ held) {frontier : Nat} (dead : DeadBlock mem frontier r)
    (small : frontier < UInt32.size) : DeadBlock mem' frontier r :=
  dead.congr (Nat.le_refl _) fun i lt => by
    have := dead.limit; have := dead.complete; have : headerBytes = 32 := rfl
    exact keeps.read at_ (by omega) (by omega) (by omega)

theorem writeLiveHeader_size {s t : MemoryState} {w : Word32} {hdr : Header} (ok : writeLiveHeader s w hdr = .ok t)
    (inside : w.value + headerBytes ≤ s.memory.size) : t.memory.size = s.memory.size := by
  simp only [writeLiveHeader, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  next m eq => cases ok; exact Header.write_preserves_size _ _ _ _ inside (lifted eq)

/-- The recycler keeps the other dead blocks. -/
theorem keeps_recycled {w : Word32} {bytes frontier : Nat} (dead : DeadBlock mem frontier ⟨w, bytes⟩) (small : frontier < UInt32.size)
    (base : ∀ r ∈ held, heapBase ≤ r.address.value) (apart : ∀ r ∈ held, Apart ⟨w, bytes⟩ r) (above : start ≤ w.value)
    (room : w.value + bytes ≤ mem.pages * wasmPageBytes) :
    Keeps start held mem (recycled mem ⟨w, bytes⟩) := by
  refine ⟨recycled_pages _ _, fun r at_ x lo hi => ?_, fun x lo out => ?_⟩
  rotate_left
  · unfold recycled
    split
    · next least =>
      have := dead.limit; have := slot_lt bytes
      have : heapBase = 1024 := rfl; have : headerBytes = 32 := rfl; have : leastReusable = 32 := rfl
      dsimp only at *
      exact pushed_bytes (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    · rfl
  unfold recycled
  split
  · next least =>
    have := base r at_; have := apart r at_; have := dead.limit; have := slot_lt bytes
    have : heapBase = 1024 := rfl; have : headerBytes = 32 := rfl; have : leastReusable = 32 := rfl
    simp only [Apart] at *
    exact pushed_bytes (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  · rfl

/-- The release of a header changes only this header. -/
theorem releaseHeader_bytes {w x : Nat} (fits : w + headerBytes < UInt32.size) (out : x < w ∨ w + headerBytes ≤ x) :
    (releaseHeaderMemory mem (UInt32.ofNat w)).bytes x = mem.bytes x := by
  have size : headerBytes = 32 := rfl
  have at_ {k : Nat} (small : k + 4 ≤ headerBytes) : (UInt32.ofNat w + UInt32.ofNat k).toNat = w + k := by
    rw [← UInt32.ofNat_add]; exact UInt32.toNat_ofNat_of_lt' (by omega)
  unfold releaseHeaderMemory
  simp only
  rw [ResidentMemoryRel.bytes_write32_of_disjoint _ _ _ _ (by rw [at_ (by decide)]; simp only [headerAux3Offset]; omega),
    ResidentMemoryRel.bytes_write32_of_disjoint _ _ _ _ (by rw [at_ (by decide)]; simp only [headerAux2Offset]; omega),
    ResidentMemoryRel.bytes_write32_of_disjoint _ _ _ _ (by rw [at_ (by decide)]; simp only [headerAux1Offset]; omega),
    ResidentMemoryRel.bytes_write32_of_disjoint _ _ _ _ (by rw [at_ (by decide)]; simp only [headerAux0Offset]; omega),
    ResidentMemoryRel.bytes_write32_of_disjoint _ _ _ _ (by rw [at_ (by decide)]; simp only [headerRefCountOffset]; omega),
    ResidentMemoryRel.bytes_write32_of_disjoint _ _ _ _ (by rw [at_ (by decide)]; simp only [headerFlagsOffset]; omega),
    ResidentMemoryRel.bytes_write32_of_disjoint _ _ _ _ (by rw [at_ (by decide)]; simp only [headerKindOffset]; omega)]

theorem keeps_releaseHeader {w : Word32} {bytes : Nat} (complete : headerBytes ≤ bytes) (fits : w.value + bytes < UInt32.size)
    (apart : ∀ r ∈ held, Apart ⟨w, bytes⟩ r) (above : start ≤ w.value) (room : w.value + bytes ≤ mem.pages * wasmPageBytes) :
    Keeps start held mem (releaseHeaderMemory mem (UInt32.ofNat w.value)) := by
  refine ⟨rfl, fun r at_ x lo hi => releaseHeader_bytes (by omega) ?_, fun x lo out => releaseHeader_bytes (by omega) (by omega)⟩
  have := apart r at_
  simp only [Apart] at this
  omega

variable {g : Nat} {a : Store Host} {b : Store Unit} {tables : ClosureTables} {h : Spec.Heap .bits32} {am : AddrMap}

/-- One reference less to an object that has more, on both sides. -/
theorem StoreView.lower (view : StoreView start g a b) (rel : HeapRel tables h a.host.runtime.heap am)
    (free : Free a.host.runtime.heap.released h a.host.runtime.heap am) (base : heapBase ≤ start) {l : Spec.Location}
    {c : Spec.HeapCell .bits32} {w : Word32} {hdr : Header} (cell : h[l]? = some c) (live : c.live = true) (map : am l = some w)
    (read : a.host.runtime.heap.readLiveHeader w = .ok hdr) {count : UInt32} {s' : MemoryState}
    (wrote : writeLiveHeader a.host.runtime.heap w { hdr with refCount := count } = .ok s')
    (apart : ∀ r ∈ held, Apart ⟨w, hdr.allocationBytes.toNat⟩ r) :
    StoreView start g (replaceHeap a s')
        { b with mem := b.mem.write32 (UInt32.ofNat w.value + UInt32.ofNat headerRefCountOffset) count } ∧
      Keeps start held b.mem (b.mem.write32 (UInt32.ofNat w.value + UInt32.ofNat headerRefCountOffset) count) := by
  obtain ⟨u, same, mirrors⟩ := view.memory
  have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ w hdr read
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
    (write := (({ hdr with refCount := count } : Header).write · w)) (writes_words (Nat.le_refl _) (by
      simp only [Header.words, List.length_cons, List.length_nil]; omega)) (lifted done)
  have bound : w.value + headerBytes ≤ u.memory.size := by have := factsU.2.2.2.2.2; omega
  refine ⟨view.write same mirrors rel free.blocks inside inside' shares
    (ResidentRelease.ResidentMemoryRel.writeHeaderRefCount same exact_ bound done') valid base, ?_⟩
  have small := same.size_le
  have pages := same.size_eq
  have above := mirrors.above read
  have here : (UInt32.ofNat w.value + UInt32.ofNat headerRefCountOffset).toNat = w.value + 8 := by
    rw [← UInt32.ofNat_add]
    exact UInt32.toNat_ofNat_of_lt' (by simp only [headerRefCountOffset]; omega)
  refine ⟨rfl, fun r at_ x lo hi => ?_, fun x lo out => ResidentMemoryRel.bytes_write32_of_disjoint _ _ _ _ (by rw [here]; omega)⟩
  have := apart r at_
  simp only [Apart] at this
  exact ResidentMemoryRel.bytes_write32_of_disjoint _ _ _ _ (by rw [here]; omega)

end FirTalos.Linking
