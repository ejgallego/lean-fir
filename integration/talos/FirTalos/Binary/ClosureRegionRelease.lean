module

public import FirTalos.Binary.ClosureRegion
public import FirTalos.Binary.HeldBlocks

/-! Release a closure after its last projection. The closure need not belong
to the source heap relation: its live header is carried by `ClosureRegion`. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Wasm FirTalos.Concrete FirTalos.Concrete.ResidentRelease FirTalos.Resident.Reuse

def closureRegionReleasedMemory (mem : Wasm.Mem) (w : Word32) (hdr : Header) : Wasm.Mem :=
  recycled (releaseHeaderMemory mem (UInt32.ofNat w.value))
    ⟨w, hdr.allocationBytes.toNat⟩

theorem headerWrite_fields {s s' : MemoryState} {w : Word32} {hdr : Header}
    (wrote : writeLiveHeader s w hdr = .ok s') :
    s'.heapCursor = s.heapCursor ∧ s'.released = s.released := by
  simp only [writeLiveHeader, bind, Except.bind, pure, Except.pure] at wrote
  split at wrote <;> cases wrote
  exact ⟨rfl, rfl⟩

theorem ClosureRegion.markDead {start g : Nat} {a : Store Host} {b : Store Unit}
    {w : Word32} {hdr : Header} {s' : MemoryState}
    (view : StoreView start g a b) (base : heapBase ≤ start)
    (region : ClosureRegion a.host.runtime.heap w hdr)
    (wrote : writeLiveHeader a.host.runtime.heap w hdr.forRelease = .ok s') :
    StoreView start g (replaceHeap a s')
      { b with mem := releaseHeaderMemory b.mem (UInt32.ofNat w.value) } ∧
      DeadBlock (releaseHeaderMemory b.mem (UInt32.ofNat w.value))
        a.host.runtime.heap.heapCursor ⟨w, hdr.allocationBytes.toNat⟩ := by
  obtain ⟨u, memoryRel, mirrors⟩ := view.memory
  have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ region.read
  obtain ⟨readU, exactU⟩ := region.mirrored mirrors
  have factsU := MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ readU
  have headerBound : w.value + headerBytes ≤ a.host.runtime.heap.memory.size := by
    have := facts.2.2.2.2.2
    omega
  have headerBoundU : w.value + headerBytes ≤ u.memory.size := by
    have := factsU.2.2.2.2.2
    omega
  simp only [writeLiveHeader, bind, Except.bind, pure, Except.pure] at wrote
  split at wrote
  · cases wrote
  next r done =>
  cases wrote
  let P : Nat → Prop := fun x => w.value ≤ x ∧ x < w.value + headerBytes
  have shares : Shares P a.host.runtime.heap.memory u.memory := by
    intro x inside
    exact mirrors.bytes x (region.own mirrors inside.1 (by
      have size := facts.2.2.2.1
      have : headerBytes = 32 := rfl
      omega)) (by omega)
  have writeCarries : Writes w.value (w.value + headerBytes)
      (·.writeUInt32s w.value hdr.forRelease.words) :=
    writes_words (lo := w.value) (hi := w.value + headerBytes)
      (p := w.value) (vs := hdr.forRelease.words) (Nat.le_refl w.value) (by
    have wordCount : hdr.forRelease.words.length = 8 := by simp [Header.words]
    have : headerBytes = 32 := rfl
    omega)
  obtain ⟨r', done', shares', keeps'⟩ :=
    writeCarries (P := P) (fun _ lo hi => ⟨lo, hi⟩) shares (lifted done)
  have selfShares : Shares P a.host.runtime.heap.memory a.host.runtime.heap.memory :=
    fun _ _ => rfl
  obtain ⟨r₀, done₀, _, keeps₀⟩ :=
    writeCarries (P := P) (fun _ lo hi => ⟨lo, hi⟩) selfShares (lifted done)
  have resultEq : r₀ = r := by exact (Except.ok.inj (done₀.symm.trans (lifted done)))
  subst r₀
  have exactAfter := Header.ExactWords.ofWrite_eq_ok headerBound (lifted done)
  have exactAfterU := Header.ExactWords.ofWrite_eq_ok headerBoundU (by simpa [Header.write] using done')
  let post : MemoryState := { a.host.runtime.heap with memory := r }
  have inside : Spares start a.host.runtime.heap.released a.host.runtime.heap post := by
    refine ⟨Header.write_preserves_size _ _ w hdr.forRelease headerBound (lifted done), rfl, rfl, ?_⟩
    intro x out
    have outside : ¬ P x := by
      rcases out with low | ⟨block, mem, lo, hi⟩
      · have above := mirrors.above region.read
        omega
      · have apart := region.apart block mem
        simp only [Apart] at apart
        rcases apart with apart | apart <;> omega
    exact keeps₀.same x outside
  have insideU : Spares start a.host.runtime.heap.released u { u with memory := r' } := by
    refine ⟨keeps'.size, rfl, rfl, ?_⟩
    intro x out
    have outside : ¬ P x := by
      rcases out with low | ⟨block, mem, lo, hi⟩
      · have above := mirrors.above region.read
        omega
      · have apart := region.apart block mem
        simp only [Apart] at apart
        rcases apart with apart | apart <;> omega
    exact keeps'.same x outside
  have valid : ({ u with memory := r' } : MemoryState).FrontierInvariant := by
    refine ⟨mirrors.frontier.cursorAligned, ?_, ?_⟩
    · rw [keeps'.size, memoryRel.size_eq]
      have inBounds := mirrors.frontier.cursorInBounds
      rw [memoryRel.size_eq] at inBounds
      exact inBounds
    · intro x low lt
      have outside : ¬ P x := by
        intro inP
        have complete := facts.2.2.2.1
        have within : w.value + headerBytes ≤ u.heapCursor := by
          calc
            w.value + headerBytes ≤ w.value + hdr.allocationBytes.toNat := Nat.add_le_add_left complete _
            _ ≤ u.heapCursor := by rw [mirrors.cursor]; exact region.limit
        change u.heapCursor ≤ x at low
        omega
      have ltU : x < u.memory.size := by rw [← keeps'.size]; exact lt
      change r'[x]? = some 0
      rw [keeps'.same x outside]
      exact mirrors.frontier.unusedZero x low ltU
  have afterRel :=
    ResidentRelease.ResidentMemoryRel.releaseHeader memoryRel exactU headerBoundU
      (by simpa [Header.write] using done')
  have sharesMine : Shares (Mine start a.host.runtime.heap) r r' := by
    intro x mine
    by_cases inP : P x
    · exact shares' x inP
    · rw [keeps'.same x inP, keeps₀.same x inP]
      exact mirrors.bytes x mine.1 mine.2
  have storeAfter := view.spared memoryRel mirrors
    (by
      have above := mirrors.above region.read
      have limit := region.limit
      have heapBaseEq : heapBase = 1024 := rfl
      have positive : 0 < w.value := by omega
      omega)
    (by simpa only [post] using inside) insideU sharesMine afterRel valid base
  refine ⟨storeAfter, ?_⟩
  have nonzero : w.value ≠ 0 := by
    intro zero
    have h := facts.1
    unfold Word32.classify at h
    simp [zero] at h
  have notOdd : w.value % 2 ≠ 1 := by
    intro odd
    have h := facts.1
    simp [Word32.classify, nonzero, odd] at h
  have aligned : w.value % target.heapAlignment = 0 := by
    by_contra no
    have h := facts.1
    simp [Word32.classify, nonzero, notOdd, no] at h
  have aligned8 : w.value % 8 = 0 := by
    rw [show target.heapAlignment = 8 by rfl] at aligned
    exact aligned
  have shape : w.value ≠ 0 ∧ w.value % 2 ≠ 1 ∧ w.value % 8 = 0 := by
    exact ⟨nonzero, notOdd, aligned8⟩
  have bytesAligned : hdr.allocationBytes.toNat % 8 = 0 := by
    have alignedBytes := facts.2.2.2.2.1
    rw [show target.heapAlignment = 8 by rfl] at alignedBytes
    exact alignedBytes
  refine ⟨Nat.le_trans base (mirrors.above region.read), shape.2.2,
    facts.2.2.2.1, bytesAligned, region.limit, fun i word at_ => ?_⟩
  · have wordAt : hdr.forRelease.words[i]? = some word := by
      have lt : i < 7 := (List.getElem?_eq_some_iff.mp at_).1
      rw [← at_]
      rcases i with _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | omega | simp [Header.words, Header.forRelease, deadWords, Header.flags]
    have loaded :=
      (residentHeaderWord afterRel exactAfterU (by simpa only [keeps'.size] using headerBoundU) wordAt).2
    rwa [← UInt32.ofNat_add] at loaded

theorem ClosureRegion.release {R : Store Host → Store Unit → Prop}
    {ends : Store Host → Prop} {start g : Nat} {a : Store Host} {b : Store Unit}
    {w : Word32} {hdr : Header} {s' : MemoryState}
    (writing : Writing R ends start g) (rel : R a b)
    (region : ClosureRegion a.host.runtime.heap w hdr)
    (wrote : writeLiveHeader a.host.runtime.heap w hdr.forRelease = .ok s') :
    R (setHeap a s' (ReleasedBlockIndex.free a.host.runtime.heap.released w hdr))
      { b with mem := closureRegionReleasedMemory b.mem w hdr } := by
  obtain ⟨view₁, dead⟩ :=
    ClosureRegion.markDead (writing.store rel) writing.base region wrote
  have same : s'.heapCursor = a.host.runtime.heap.heapCursor ∧
      s'.released = a.host.runtime.heap.released := headerWrite_fields wrote
  obtain ⟨u, sameU, mirrors⟩ := (writing.store rel).memory
  have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ region.read
  have factsU := MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ (region.mirrored mirrors).1
  have above := mirrors.above region.read
  have apart : ∀ x ∈ a.host.runtime.heap.released,
      Apart ⟨w, hdr.allocationBytes.toNat⟩ x := region.apart
  have view₂ := view₁.push (w := w) (hdr := hdr)
    (by
      show DeadBlock _ s'.heapCursor _
      rw [same.1]
      exact dead)
    writing.base (by
      show ∀ x ∈ s'.released, _
      rw [same.2]
      exact apart)
  have view₃ := view₂
  rw [show (replaceHeap a s').host.runtime.heap.released = a.host.runtime.heap.released from same.2] at view₃
  have room : w.value + hdr.allocationBytes.toNat ≤ b.mem.pages * wasmPageBytes := by
    rw [← sameU.size_eq]
    exact factsU.2.2.2.2.2
  have listFits : a.host.runtime.heap.heapCursor < UInt32.size := by
    have listFits0 := view₁.lists.fits
    change s'.heapCursor < UInt32.size at listFits0
    rw [same.1] at listFits0
    exact listFits0
  have fits : w.value + hdr.allocationBytes.toNat < UInt32.size :=
    Nat.lt_of_le_of_lt dead.limit listFits
  have sizeBound : w.value + headerBytes ≤ a.host.runtime.heap.memory.size := by
    have := facts.2.2.2.2.2
    omega
  have releaseKeeps :
      Keeps start [] b.mem (releaseHeaderMemory b.mem (UInt32.ofNat w.value)) := by
    exact keeps_releaseHeader facts.2.2.2.1 fits (by simp) above room
  have recycleKeeps :
      Keeps start [] (releaseHeaderMemory b.mem (UInt32.ofNat w.value))
        (recycled (releaseHeaderMemory b.mem (UInt32.ofNat w.value))
          ⟨w, hdr.allocationBytes.toNat⟩) := by
    exact keeps_recycled dead listFits (by simp) (by simp) above room
  have finalSize :
      ({ s' with released := ReleasedBlockIndex.free a.host.runtime.heap.released w hdr }).memory.size =
        a.host.runtime.heap.memory.size := by
    have wroteSize := writeLiveHeader_size wrote sizeBound
    simpa using wroteSize
  exact writing.replace (b := b) (s' := { s' with
      released := ReleasedBlockIndex.free a.host.runtime.heap.released w hdr })
      (mem := closureRegionReleasedMemory b.mem w hdr) rel
    ⟨finalSize, same.1, fun x mem => by
      simp only [ReleasedBlockIndex.free] at mem
      split at mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .inr above
        · exact .inl mem
      · exact .inl mem,
      releaseKeeps.trans recycleKeeps⟩ view₃

end FirTalos.Linking
