import NatHeadroom
import FirTalos.Binary.NatHost
import Batteries.Tactic.OpenPrivate

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary.BinaryModel FirTalos.Binary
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
  have inside := heap.1.frontier.cursorInBounds
  have start : binaryHeapRel art h s am := by
    refine ⟨[], heap.1, fun _ => ⟨low, by omega, by omega, fun l _ a _ _ => addr l a, .empty (by omega) ?_, canon, nums⟩⟩
    exact fun n lt => zero n (lt_of_lt_of_le lt (linkedReportFinish_ge_heapBase art.linked))
  have cap := (Nat.le_of_lt fits)
  have size := le_trans le cap
  exact ⟨_, NatHost.extend_related start size (Nat.le_refl _) (le_trans inside le) cap fits aligned,
    rfl, NatHost.extend_size size⟩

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
        obtain ⟨_, _, _, _, _, _, _, obj⟩ := old.1.live l c e alive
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

/-- The wrapper has exactly one external declaration. This is a fact
about every well-formed request to the module, not only the sample. -/
private theorem ops {name : Name} (f : Nat → Nat → Nat) (lent : Bool)
    (table : leafTable name = some (fn2 f)) : NatHost.PrivateNat (call name lent) := by
  intro q wf
  obtain ⟨_, d, found, ext, _, _, pub, _⟩ := wf
  refine ⟨pub.symm, f, ?_⟩
  unfold Program.findDecl? at found
  have named := Array.find?_some found
  change (d.name == q.name) = true at named
  rw [beq_iff_eq] at named
  have mem := Array.mem_of_find?_eq_some found
  simp [call, Spec.Module.ofProgram] at mem
  rcases mem with rfl | rfl
  · cases ext
  · rw [← named]
    exact table

/-- All input, host and headroom obligations, for any accepted compilation
whose report range fits. This statement has no target-execution premise. -/
def Boundary (m : Spec.Module) (input : SourceInput) (left : Nat) : Prop :=
  ∀ {entries} (art : CompiledArtifact typedBinaryBackend m.program entries `zero),
    Accepted m `zero →
    linkedReportFinish art.artifact.linked + floorBytes ≤ wordModulus - left →
    ∃ init, RelatedStart (binaryHeapRel art.artifact) art input init ∧
      init.state.mem.heapCursor = wordModulus - left ∧ init.state.mem.memory.size = wordModulus ∧
      Hosts m scalarPrimitives (binaryHostRel art.artifact) scalarPrimitives.meaning (leafHostIn m scalarTable) ∧
      Frugal m (binaryHostRel art.artifact) scalarPrimitives.meaning (leafHostIn m scalarTable) ∧
      binaryHeadroom art.artifact (leafHostIn m scalarTable) m `zero input init

private theorem boundary {m input left}
    (ops : NatHost.PrivateNat m) (legal : Legal m input) (small : SmallRun m scalarPrimitives.meaning `zero input)
    (lt : wordModulus - left < wordModulus) (aligned : (wordModulus - left) % 8 = 0)
    (budget : wordModulus - left ≤ wordModulus - floorBytes - 8 + heapBytes input.rt.heap) :
    Boundary m input left := by
  intro entries art acc room
  obtain ⟨init, related, cursor, size⟩ :=
    startAt art (legal binaryModel art acc _) small room lt aligned
  have hosts := NatHost.hosts_in (art := art.artifact) ops
  have frugal := NatHost.frugal_in (art := art.artifact) m
  exact ⟨init, related, cursor, size, hosts, frugal,
    ⟨wordModulus - floorBytes - 8, by decide, by rw [cursor]; exact budget⟩,
    scalarPrimitives, scalarPrimitives.meaning, hosts, frugal, small⟩

theorem pow_boundary : Boundary pow powStart 64 :=
  boundary (ops Nat.pow false rfl) pow_legal pow_small.1 (by decide) (by decide) (by rw [pow_charge]; decide)

theorem div_boundary : Boundary div divStart 16 :=
  boundary (ops Nat.div true rfl) div_legal div_small.1 (by decide) (by decide) (by rw [div_charge]; decide)

theorem mod_boundary : Boundary mod modStart 16 :=
  boundary (ops Nat.mod true rfl) mod_legal mod_small.1 (by decide) (by decide) (by rw [mod_charge]; decide)

theorem div_wide_boundary : Boundary div divWide 64 :=
  boundary (ops Nat.div true rfl) div_wide_legal div_wide_small.1 (by decide) (by decide) (by rw [div_wide_charge]; decide)

theorem mod_wide_boundary : Boundary mod modWide 8 :=
  boundary (ops Nat.mod true rfl) mod_wide_legal mod_wide_small.1 (by decide) (by decide) (by rw [mod_wide_charge]; decide)

theorem pow_wide_boundary : Boundary pow powWide 64 :=
  boundary (ops Nat.pow false rfl) pow_wide_legal pow_wide_small.1 (by decide) (by decide) (by rw [pow_wide_charge]; decide)

/-- Even a headerless two-limb remainder buffer would go past the last
address. This start satisfies the complete binary headroom certificate. -/
theorem mod_wide_no_workspace {entries}
    (art : CompiledArtifact typedBinaryBackend mod.program entries `zero)
    (accepted : Accepted mod `zero)
    (room : linkedReportFinish art.artifact.linked + floorBytes ≤ wordModulus - 8) :
    ∃ init, RelatedStart (binaryHeapRel art.artifact) art modWide init ∧
      init.state.mem.heapCursor = wordModulus - 8 ∧
      ¬ init.state.mem.AddressSpaceBudget (payloadBytes (.natural (2^64 + 1))) ∧
      Hosts mod scalarPrimitives (binaryHostRel art.artifact) scalarPrimitives.meaning (leafHostIn mod scalarTable) ∧
      binaryHeadroom art.artifact (leafHostIn mod scalarTable) mod `zero modWide init := by
  obtain ⟨init, related, cursor, _, hosts, _, cert⟩ := mod_wide_boundary art accepted room
  refine ⟨init, related, cursor, ?_, hosts, cert⟩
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
  have h := rel.choose_spec.1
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
