module

public import FirTalos.Binary.ClosureRecycleCall
public import FirTalos.Binary.ClosureRegionRelease
public import FirTalos.Binary.LinkerAllocBlock
public import FirTalos.Binary.LinkerClosureRead
import all FirTalos.Binary.LinkerClosureRead

/-! The exclusive match with no projections and the last projection with a
zero count run the same deletion and the same allocator. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking
open Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Concrete.ResidentRelease FirTalos.Resident.Reuse
open private closureHeader_facts from FirTalos.Binary.LinkerClosureRead

theorem ClosureRegion.delete {s : MemoryState} {w : Word32} {hdr : Header}
    (region : ClosureRegion s w hdr) (closure : readClosureHeader s w = .ok hdr) :
    ∃ t, writeLiveHeader s w hdr.forRelease = .ok t ∧
      deleteIn (s, s.released) w = .ok (t, ReleasedBlockIndex.free s.released w hdr) := by
  obtain ⟨heap, ne, _, _, kind, _⟩ := closureHeader_facts closure
  have inside := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ region.read).2.2.2.2.2
  obtain ⟨memory, write, _⟩ := Header.write_spec s.memory w hdr.forRelease (by omega)
  have wrote : writeLiveHeader s w hdr.forRelease = .ok { s with memory } := by
    unfold writeLiveHeader; rw [write]; rfl
  have nonzero : (w == Word32.zero) = false := by
    change (w.value == 0) = false
    exact beq_eq_false_iff_ne.mpr ne
  have tag : hdr.isPromotedTag = false := by simp [Header.isPromotedTag, kind]; intro e; cases e
  exact ⟨_, wrote, by
    simp [deleteIn, deleteObject, nonzero, heap, region.read, liftMemory, bind, Except.bind, tag,
      wrote, Except.map]⟩

theorem ClosureRegion.recycle {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g : Nat} {a : Store Host} {b : Store Unit}
    {w : Word32} {hdr : Header} {s' : MemoryState}
    (view : StoreView start g a b) (base : heapBase ≤ start)
    (region : ClosureRegion a.host.runtime.heap w hdr)
    (wrote : writeLiveHeader a.host.runtime.heap w hdr.forRelease = .ok s')
    (closed : n.imports = []) (installed : ClosureRecycler sm n g) :
    ClosureRecycleCall sm n g b (UInt32.ofNat w.value)
      (closureRegionReleasedMemory b.mem w hdr) := by
  intro i target gs front
  obtain ⟨wf, adapted, found⟩ := installed target
  obtain ⟨marked, dead⟩ := region.markDead view base wrote
  have same := headerWrite_fields wrote
  have lists := marked.lists
  change FreeLists _ s'.heapCursor s'.released at lists
  rw [same.1, same.2] at lists
  have lower : heapBase ≤ a.host.runtime.heap.heapCursor := by
    obtain ⟨_, _, mirrors⟩ := view.memory
    exact base.trans ((mirrors.above region.read).trans
      ((Nat.le_add_right _ _).trans region.limit))
  have here := atFrontier_of_storeView view lower
  have frontier : AtFrontier
      { b with globals := { globals := gs }, mem := releaseHeaderMemory b.mem (UInt32.ofNat w.value) }
      g a.host.runtime.heap.heapCursor :=
    ⟨front.trans here.global, here.base, here.aligned, here.inside, here.pages⟩
  exact (recycle_push (env := {}) (functionIndex := i) adapted (by rw [closed]; rfl)
    (by rw [closed]; exact found) frontier lists dead region.apart).2

end FirTalos.Linking
