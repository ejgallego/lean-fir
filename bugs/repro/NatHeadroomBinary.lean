import NatHeadroom
import FirTalos.Binary.BinaryModel
import Batteries.Tactic.OpenPrivate

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary.BinaryModel
open Fir.Compiler.ContractProbes
open Lean.Compiler.LCNF.ImpureType (tobject)

namespace NatHeadroom

/-- Extending a packed image with zeros and moving the aligned cursor leaves
all live cells and the empty free lists unchanged. -/
private theorem raiseFrontier {art : BinaryArtifact} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {cursor : Nat}
    (heap : LiveMappedHeapRel (ClosureTables.ofModule art.source) h s am)
    (low : linkedReportFinish art.linked ≤ s.heapCursor)
    (addr : ∀ l a, am l = some a → linkedReportFinish art.linked ≤ a.value)
    (zero : ∀ n < linkedReportFinish art.linked, s.memory[n]? = some 0)
    (canon : CanonicalFrom 0 h s am) (nums : Numbers h s am)
    (le : s.memory.size ≤ cursor) (fits : cursor < wordModulus) (aligned : cursor % 8 = 0) :
    ∃ t, binaryHeapRel art h t am ∧ t.heapCursor = cursor ∧ t.memory.size = wordModulus := by
  let t : MemoryState := {s with
    memory := s.memory ++ Array.replicate (wordModulus - s.memory.size) 0
    heapCursor := cursor}
  have size : t.memory.size = wordModulus := by
    simp only [t, Array.size_append, Array.size_replicate]; omega
  have inside := heap.1.frontier.cursorInBounds
  have grow : s.memory.size ≤ t.memory.size := by omega
  have before (n : Nat) (lt : n < s.memory.size) : t.memory[n]? = s.memory[n]? :=
    Array.getElem?_append_left lt
  have bytes (n : Nat) (lt : n < s.memory.size) : t.memory.readByte n = s.memory.readByte n := by
    simp [LinearMemory.readByte, before n lt, Array.getElem?_eq_getElem lt]
  have header {a : Word32} {hdr : Header} (read : s.readLiveHeader a = .ok hdr)
      (n : Nat) (_ : a.value ≤ n) (lt : n < a.value + headerBytes) :
      t.memory.readByte n = s.memory.readByte n := by
    obtain ⟨_, _, _, least, _, bounded⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ read
    exact bytes n (by omega)
  have old {l : Nat} {c : Spec.HeapCell .bits32} {a : Word32} {hdr : Header}
      (e : h[l]? = some c) (live : c.live) (map : am l = some a)
      (read : t.readLiveHeader a = .ok hdr) : s.readLiveHeader a = .ok hdr := by
    obtain ⟨a', at_, _, hdr', r, _⟩ := heap.1.live l c e live
    cases map.symm.trans at_
    cases read.symm.trans (readLiveHeader_of_bytes_eq grow r (header r))
    exact r
  have rel : HeapRel (ClosureTables.ofModule art.source) h t am := by
    refine ⟨⟨aligned, by change cursor ≤ _; omega, ?_⟩, lt_of_lt_of_le heap.1.cursorPos
      (le_trans inside le), heap.1.domainBound, ?_, ?_⟩
    · intro n lo hi
      change cursor ≤ n at lo
      simp only [t, Array.getElem?_append_right (le_trans le lo), Array.getElem?_replicate]
      split <;> first | rfl | omega
    · intro l c e live
      obtain ⟨a, map, cls, cell⟩ := heap.1.live l c e live
      refine ⟨a, map, cls, cell.of_bytes_eq (.refl _) (le_trans inside le) grow ?_⟩
      intro hdr r n _ lt
      obtain ⟨_, _, _, _, _, bounded⟩ := MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ r
      exact bytes n (by omega)
    · intro l k c d a b u v ne e liveE f liveF m n r q
      exact heap.1.disjoint l k c d a b u v ne e liveE f liveF m n
        (old e liveE m r) (old f liveF n q)
  refine ⟨t, ⟨[], ⟨rel, heap.2⟩, fun _ =>
    ⟨le_trans low (le_trans inside le), fits, le_of_eq size, addr,
      .empty fits ?_, ⟨Nat.zero_le _, ?_⟩, ?_⟩⟩, rfl, size⟩
  · intro n lt
    have below := Nat.lt_of_lt_of_le lt (linkedReportFinish_ge_heapBase art.linked)
    exact (before n (by omega)).trans (zero n below)
  · intro l c a hdr e live map read
    have prev := old e live map read
    obtain ⟨lo, words, count⟩ := canon.header l c a hdr e live map prev
    exact ⟨lo, exactWords_of_bytes_eq words (header prev), count⟩
  · intro l c a hdr e live map read
    exact nums l c a hdr e live map (old e live map read)

open private packFromBase from FirTalos.Binary.BinaryModel in
/-- Start with the model's own packing. No address is attached to a dead cell. -/
private theorem startAt {m : Spec.Module} {entries : Array Name} {input : SourceInput}
    (art : CompiledArtifact typedBinaryBackend m.program entries `zero)
    (legal : LegalInput m `zero (binaryModel.slots art.artifact) scalarPrimitives.meaning
      (binaryHeapRel art.artifact) binaryModel.AbiMatches art.abi input)
    (small : SmallRun m scalarPrimitives.meaning `zero input) {cursor : Nat}
    (room : linkedReportFinish art.artifact.linked + floorBytes ≤ cursor)
    (fits : cursor < wordModulus) (aligned : cursor % 8 = 0) :
    ∃ init, RelatedStart (binaryHeapRel art.artifact) art input init ∧
      init.state.mem.heapCursor = cursor ∧ init.state.mem.memory.size = wordModulus := by
  have limit : heapBytes input.rt.heap ≤ floorBytes := small.heap (n := 0) rfl
  obtain ⟨_, _, _, old⟩ := legal.representable
  obtain ⟨mem, am, live, lo, hi, size, addr, zero, canon, nums⟩ :=
    packFromBase (tables := ClosureTables.ofModule art.artifact.source)
      (linkedReportFinish_pos art.artifact.linked) (linkedReportFinish_mod art.artifact.linked)
      (lt_of_le_of_lt room fits) legal.owned.heap limit (fun l c e alive => by
        obtain ⟨_, _, _, _, _, _, _, obj⟩ := old.1.1.live l c e alive
        exact obj.layout)
  simp only [Spec.start] at live hi zero canon nums
  obtain ⟨t, rel, cur, full⟩ := raiseFrontier (art := art.artifact) live lo addr zero
    canon nums (by omega) fits aligned
  let H : HeapRelation := fun h s f =>
    binaryHeapRel art.artifact h s f ∧ s.heapCursor = cursor ∧ s.memory.size = wordModulus
  have a : LegalInput m `zero (binaryModel.slots art.artifact) scalarPrimitives.meaning H
      binaryModel.AbiMatches art.abi input :=
    ⟨legal.abi, legal.trace, legal.args, legal.owned, legal.caches, legal.entrySlot,
     t, am, rel, cur, full⟩
  obtain ⟨init, world, map, state, args⟩ :=
    relatedStart_exists (H := H) (fun r => binaryHeapRel_mapped r.1) art input a
  exact ⟨init, ⟨world, map, ⟨state.heap.1, state.caches, state.host⟩, args⟩, state.heap.2⟩

/-- The arithmetic and state premises of binary headroom. The implication
keeps both host laws visible. It does not assert a target execution. -/
def Boundary (m : Spec.Module) (input : SourceInput) (left : Nat) : Prop :=
  ∀ {entries} (art : CompiledArtifact typedBinaryBackend m.program entries `zero),
    Accepted m `zero →
    linkedReportFinish art.artifact.linked + floorBytes ≤ wordModulus - left →
    ∃ init, RelatedStart (binaryHeapRel art.artifact) art input init ∧
      init.state.mem.heapCursor = wordModulus - left ∧ init.state.mem.memory.size = wordModulus ∧
      (∀ tgt, Hosts m scalarPrimitives (binaryHeapRel art.artifact) scalarPrimitives.meaning tgt →
        Frugal m (binaryHeapRel art.artifact) scalarPrimitives.meaning tgt →
        binaryHeadroom art.artifact tgt m `zero input init)

private theorem boundary {m input left}
    (legal : Legal m input) (small : SmallRun m scalarPrimitives.meaning `zero input)
    (lt : wordModulus - left < wordModulus) (aligned : (wordModulus - left) % 8 = 0)
    (budget : wordModulus - left ≤ wordModulus - floorBytes - 8 + heapBytes input.rt.heap) :
    Boundary m input left := by
  intro entries art acc room
  obtain ⟨init, related, cursor, size⟩ :=
    startAt art (legal binaryModel art acc _) small room lt aligned
  refine ⟨init, related, cursor, size, fun tgt hosts frugal => ?_⟩
  exact ⟨⟨wordModulus - floorBytes - 8, by decide, by rw [cursor]; exact budget⟩,
    scalarPrimitives, scalarPrimitives.meaning, hosts, frugal, small⟩

theorem pow_boundary : Boundary pow powStart 64 :=
  boundary pow_legal pow_small.1 (by decide) (by decide) (by rw [pow_charge]; decide)

theorem div_boundary : Boundary div divStart 16 :=
  boundary div_legal div_small.1 (by decide) (by decide) (by rw [div_charge]; decide)

theorem mod_boundary : Boundary mod modStart 16 :=
  boundary mod_legal mod_small.1 (by decide) (by decide) (by rw [mod_charge]; decide)

theorem div_wide_boundary : Boundary div divWide 64 :=
  boundary div_wide_legal div_wide_small.1 (by decide) (by decide) (by rw [div_wide_charge]; decide)

theorem mod_wide_boundary : Boundary mod modWide 8 :=
  boundary mod_wide_legal mod_wide_small.1 (by decide) (by decide) (by rw [mod_wide_charge]; decide)

theorem pow_wide_boundary : Boundary pow powWide 64 :=
  boundary pow_wide_legal pow_wide_small.1 (by decide) (by decide) (by rw [pow_wide_charge]; decide)

/-- Even a headerless two-limb remainder buffer would go past the last
address. The source run and the related initial heap do not depend on
selecting a host. The last implication retains both host obligations. -/
theorem mod_wide_no_workspace {entries}
    (art : CompiledArtifact typedBinaryBackend mod.program entries `zero)
    (accepted : Accepted mod `zero)
    (room : linkedReportFinish art.artifact.linked + floorBytes ≤ wordModulus - 8) :
    ∃ init, RelatedStart (binaryHeapRel art.artifact) art modWide init ∧
      init.state.mem.heapCursor = wordModulus - 8 ∧
      ¬ init.state.mem.AddressSpaceBudget (payloadBytes (.natural (2^64 + 1))) ∧
      (∀ tgt, Hosts mod scalarPrimitives (binaryHeapRel art.artifact) scalarPrimitives.meaning tgt →
        Frugal mod (binaryHeapRel art.artifact) scalarPrimitives.meaning tgt →
        binaryHeadroom art.artifact tgt mod `zero modWide init) := by
  obtain ⟨init, related, cursor, _, cert⟩ := mod_wide_boundary art accepted room
  refine ⟨init, related, cursor, ?_, cert⟩
  intro budget
  have limit := budget.endWithinAddressSpace
  rw [cursor, show payloadBytes (.natural (2^64 + 1)) = 16 by decide +kernel] at limit
  exact (by decide : ¬ wordModulus - 8 + 16 ≤ wordModulus) limit

private def request : Spec.Request .bits32 := {
  name := ``Nat.pow
  params := #[⟨⟨.num `x 0⟩, `x, tobject, false⟩, ⟨⟨.num `x 1⟩, `x, tobject, false⟩]
  result := .tobject
  args := #[tag 2, tag 33]
  publicIO := false
  attr := ⟨[]⟩ }

private def words : Array ConcreteValue :=
  #[.word32 (.encodeImmediate 2 (by decide)), .word32 (.encodeImmediate 33 (by decide))]

private theorem wf : request.wellFormed pow :=
  ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩

private theorem typed : request.typed #[] = true := by decide +kernel

private theorem live : LiveArgs #[] request.args := by
  intro l reach
  induction reach with
  | root at_ pt =>
    simp [request] at at_
    rcases at_ with rfl | rfl <;> cases pt
  | field _ at_ _ _ _ _ => simp at at_

private theorem wordArgs (am : AddrMap) : TraceRel (SpecValueRel am) words request.args := by
  refine ⟨rfl, ?_⟩
  intro i hi _
  rcases i with _|_|k
  · exact .tagged 2 (by decide)
  · exact .tagged 33 (by decide)
  · change k + 2 < 2 at hi
    omega

private def out : Content := .leaf (.natural (2^33))

private theorem source_ok : scalarPrimitives.meaning request #[] 0 =
    .ok (build #[] out).2 (build #[] out).1 0 := by rfl

private theorem target_ok (s : MemoryState) : leafHost pow scalarTable ``Nat.pow words s 0 =
    answer s 0 out := by rfl

open private packFromBase from FirTalos.Binary.BinaryModel in
/-- The generic leaf host can fill the last byte. Such a successful
reply cannot preserve the binary relation's strict frontier bound. -/
theorem exact_fit_not_related (art : BinaryArtifact)
    (room : linkedReportFinish art.linked + floorBytes ≤ wordModulus - 40) :
    ¬ OracleRel pow (binaryHeapRel art) scalarPrimitives.meaning (leafHost pow scalarTable) := by
  have limit : wordModulus - 40 < wordModulus := by decide
  have fits := lt_of_le_of_lt room limit
  obtain ⟨mem, am, heap, lo, hi, size, addr, zero, canon, nums⟩ :=
    packFromBase (tables := ClosureTables.ofModule art.source)
      (linkedReportFinish_pos art.linked) (linkedReportFinish_mod art.linked)
      fits (empty_owned pow) (by decide) (by simp)
  have bound : mem.memory.size ≤ wordModulus - 40 := by
    change mem.heapCursor ≤ linkedReportFinish art.linked + 0 at hi
    omega
  obtain ⟨s, rel, cursor, _⟩ :=
    raiseFrontier (art := art) heap lo addr zero canon nums bound limit (by decide)
  intro agrees
  have eq := agrees request #[] s am words 0 wf typed live rel (wordArgs am)
  rw [source_ok] at eq
  have h := rel.choose_spec.1.1
  have fine : answerable (.leaf (.natural (2^33))) = true := by decide
  have extent : cellBytes (.natural (2^33)) = 40 := by
    have length : (naturalLimbs (2^33)).length = 1 :=
      naturalLimbs_length_eq_of_pow_bounds (width := 1) (by decide) (by decide) (by decide)
    simp only [cellBytes, payloadBytes, length]
    rfl
  have enough : cellBytes (.natural (2^33)) ≤ wordModulus - s.heapCursor := by
    rw [cursor, extent]; decide
  obtain ⟨t, a, alloc⟩ := allocateLeaf_enough h fine enough
  have spent := (allocateLeaf_placed h fine alloc).spent
  have full : t.heapCursor = wordModulus := by rw [spent, cursor, extent]; rfl
  have reply : leafHost pow scalarTable request.name words s 0 = .ok (.word32 a) t 0 none := by
    change leafHost pow scalarTable ``Nat.pow words s 0 = _
    rw [target_ok]
    simp only [out, answer, Nat.not_lt_of_le enough, ↓reduceDIte, alloc]
  rw [reply] at eq
  rcases eq with ⟨_, no⟩ | ⟨_, _, _, _, ok, _, _, ⟨_, r⟩, _⟩
  · cases no
  · cases ok
    exact (Nat.ne_of_lt (r.2 fits).2.1) full

end NatHeadroom
