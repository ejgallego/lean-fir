module

public import FirTalos.Binary.BinaryModel

/-!
# Released objects in the address map of the binary

`binaryHeapRel` lets a released object keep its address, and that address may lie anywhere. The theorems here compare it with the relation
that maps live objects only. The legal inputs, the related starts and the related results are the same.
The two relations differ only while an object has an open field, that is, in what the host laws cover.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.BinaryModel

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.Correctness

variable {art : BinaryArtifact} {h : Spec.Heap .bits32} {mem : MemoryState} {am : AddrMap}

/-- `binaryHeapRel` with a map of live objects only. -/
def liveBinaryHeapRel (art : BinaryArtifact) : HeapRelation := fun h mem am =>
  binaryHeapRel art h mem am ∧ ∀ l addr, am l = some addr → Spec.LiveAt h l

/-- With a map of live objects only, every address in the map lies from the end of the report range on. -/
theorem live_addresses (rel : liveBinaryHeapRel art h mem am)
    (fits : linkedReportFinish art.linked + floorBytes < wordModulus) (l : Spec.Location) (addr : Word32)
    (map : am l = some addr) : linkedReportFinish art.linked ≤ addr.value :=
  let ⟨⟨_, related⟩, live⟩ := rel
  let ⟨c, cell, alive⟩ := live l addr map
  (related.2 fits).2.2.2.1 l c addr cell alive map

theorem restrict_le {l : Spec.Location} {a : Word32} (map : restrictAddrMapToLive h am l = some a) : am l = some a := by
  rwa [restrictAddrMapToLive_preserves (restrictAddrMapToLive_entry_isLive map)] at map

/-- Without the released objects the map satisfies every condition of `BinaryBlocks` still. -/
theorem BinaryBlocks.restrict {m : Spec.Module} {rt : Spec.Runtime .bits32} {roots : Spec.Roots}
    {blocks : ReleasedBlockIndex} (own : Spec.Ownership m rt roots Spec.noSlots)
    (rel : BinaryBlocks art blocks rt.heap mem am) :
    BinaryBlocks art blocks rt.heap mem (restrictAddrMapToLive rt.heap am) := by
  refine ⟨(HeapRel.restrictAtClosed own rel.1).1, fun fits => ?_⟩
  obtain ⟨low, high, size, addrs, free, headers, numbers⟩ := rel.2 fits
  exact ⟨low, high, size, fun l c a cell live map => addrs l c a cell live (restrict_le map),
    ⟨free.lists, ⟨free.free.fits, free.free.apart, fun b x l c a hdr cell live map =>
      free.free.live b x l c a hdr cell live (restrict_le map)⟩, free.above⟩,
    ⟨headers.cursor, fun l c a hdr cell live map => headers.header l c a hdr cell live (restrict_le map)⟩,
    fun l c a hdr cell live map => numbers l c a hdr cell live (restrict_le map)⟩

/-- With no open field, a map can drop its released objects. -/
theorem binary_liveMap (art : BinaryArtifact) : LiveMap (liveBinaryHeapRel art) (binaryHeapRel art) :=
  ⟨fun rel => rel.1, fun own ⟨blocks, rel⟩ => ⟨⟨blocks, rel.restrict own⟩,
    fun _ _ map => restrictAddrMapToLive_entry_isLive map⟩⟩

variable {m : Spec.Module} {entries : Array Name} {entry : Name} {slots : List Name}
  {src : Spec.ExternalOracle .bits32}

theorem live_legal {Abi : Type} {M : Abi → Spec.Module → Name → Prop} {abi : Abi} {input : SourceInput} :
    LegalInput m entry slots src (liveBinaryHeapRel art) M abi input ↔
      LegalInput m entry slots src (binaryHeapRel art) M abi input := (binary_liveMap art).legal_iff

/-- **No new start.** A released object that has an address inside a released block or inside a live
object adds no initial state. -/
theorem live_start {artifact : CompiledArtifact typedBinaryBackend m.program entries entry}
    {input : SourceInput} {init : TargetInit}
    (legal : LegalInput m entry slots src (binaryHeapRel art) HostedAbiMatches artifact.abi input) :
    RelatedStart (liveBinaryHeapRel art) artifact input init ↔
      RelatedStart (binaryHeapRel art) artifact input init := (binary_liveMap art).start_iff legal

/-- **No weaker result.** The final heap has no open field, so there is a map of live objects only. -/
theorem live_result {target : TargetResult} {source : SourceResult} :
    ResultRel m src (liveBinaryHeapRel art) target source ↔ ResultRel m src (binaryHeapRel art) target source := by
  constructor
  · rintro ⟨rt, v, base, map, rel, val, rest⟩
    exact ⟨rt, v, base, map, ⟨rel.heap.1, rel.caches, rel.host⟩, val, rest⟩
  · rintro ⟨rt, v, base, map, rel, val, world, fresh, owned, rest⟩
    have held : ∀ l ∈ base, Spec.LiveAt rt.heap l := by
      intro l mem
      apply owned.heap.rootsLive l
      change l ∈ (Spec.Roots.add {owned := base} v (source.mode == .borrowed)).owned ++
        (Spec.Roots.add {owned := base} v (source.mode == .borrowed)).borrowed
      cases atLoc : v.loc? <;> cases borrow : source.mode == .borrowed <;> simp [Spec.Roots.add, atLoc, mem]
    exact ⟨rt, v, base, _, (binary_liveMap art).closed_state owned.heap held rel,
      SpecValueRel.restrictAtOwnedRoots owned.heap (fun _ h => Spec.Roots.add_live h) val, world, fresh, owned, rest⟩

end FirTalos.Binary.BinaryModel
