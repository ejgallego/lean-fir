import FirTalos.Binary.JointReleased

/-!
The certificate of headroom asked the laws of the host in the states of `binaryHeapRel`. The host that
allocates in released blocks (`tableHostIn`) does not satisfy them there, whatever the source host is:

* `no_host`: `binaryHeapRel` says nothing about the list `mem.released`. The list can name the block of a
  live number, and the host then overwrites it.
* `no_host_end`: the host may fill the memory to the last byte, but `binaryHeapRel` wants the frontier
  below `2^32`.

The program only has to declare `Nat.add` as the compiler does. `binaryHostRel` is the repair.
`ones_related` shows that it is not weaker than `binaryHeapRel` on all points, only another relation.
See `bugs/FIR-BUG-wasm-none-headroom-certificate-heap-relation.md`.
-/

set_option autoImplicit false
namespace Certificate
open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete hiding ObjectKind
open Fir.Wasm.Concrete.SpecHeap FirTalos.Binary.BinaryModel FirTalos.Linking FirTalos.Linking.Joint

variable {m : Spec.Module} {entry : Name} {art : BinaryArtifact} {src : ExternalOracle .bits32}

/-- One live number of one limb, in a block of 40 bytes. -/
def rt : Runtime .bits32 := {heap := #[{object := .natural (2^40)}]}

theorem rt_index {l : Nat} {c} (cell : rt.heap[l]? = some c) : l = 0 :=
  Nat.lt_one_iff.mp (Array.getElem?_eq_some_iff.mp cell).1

theorem rt_owned (m : Spec.Module) : Ownership m rt {owned := [0]} noSlots where
  rootsLive l x := by
    simp only [List.append_nil, List.mem_singleton] at x; subst x
    exact ⟨_, rfl, rfl⟩
  loans l x := by cases x
  global p x := by cases x
  coherent l c cell _ := by
    cases rt_index cell; cases cell
    exact ⟨by change 2^40 > _; decide, .inr (.inr ⟨rfl, rfl, by decide, by decide, by decide⟩)⟩
  opened l j x := by cases x
  graph := ⟨fun _ => 0, fun l c j v child cell _ field => by
    cases rt_index cell; cases cell
    simp [rt, HeapObject.fields] at field⟩

theorem size : cellBytes (.natural (2^31)) = 40 := by
  have one : naturalLimbs (2^31) = [UInt64.ofNat (2^31)] := by
    unfold naturalLimbs
    rw [dite_eq_left (by decide)]
  simp only [cellBytes, payloadBytes, one]
  rfl

def words : Array ConcreteValue :=
  #[.word32 (Word32.encodeImmediate (2^31-1) (by decide)), .word32 (Word32.encodeImmediate 1 (by decide))]

/-- The call `(2^31 - 1) + 1` on immediate numbers. The answer is a new object. -/
structure Ask (m : Spec.Module) (q : Request .bits32) : Prop where
  wf : q.wellFormed m
  typed : ∀ h, q.typed h = true
  closed : ∀ h l, ¬ Reachable h q.args l
  args : ∀ am, TraceRel (SpecValueRel am) words q.args
  other : isArrayRead q.name = false
  owned : requestRoots {owned := [0]} q = {owned := [0]}
  answer : (leafPrimitives scalarTable).meaning q #[] 0 =
    .ok (.object (.heap 0)) #[{object := .natural (2^31)}] 0 none

theorem ask (p : ProgramFacts m entry) (decl : TwoObjects m ``Nat.add) : ∃ q, Ask m q := by
  obtain ⟨d, attr, found, ext, core, tys, borrow, ret⟩ := decl
  let x : Value .bits32 := .object (.tagged (2^31-1) (by decide))
  let y : Value .bits32 := .object (.tagged 1 (by decide))
  let q : Request .bits32 := ⟨``Nat.add, d.params, .tobject, #[x, y], false, attr, .owned⟩
  obtain ⟨a, b, params⟩ : ∃ a b, d.params = #[a, b] := by
    have size : d.params.size = 2 := by simpa using congrArg List.length tys
    exact ⟨d.params[0], d.params[1], Array.ext (by simp [size]) fun i _ h => by
      match i, h with
      | 0, _ => rfl
      | 1, _ => rfl⟩
  have ta : ImpureType.ofExpr? a.type = some .tobject := by rw [params] at tys; simp at tys; exact tys.1
  have tb : ImpureType.ofExpr? b.type = some .tobject := by rw [params] at tys; simp at tys; exact tys.2
  refine ⟨q, ?_, fun _ => rfl, fun _ l r => ?_, fun _ => ⟨rfl, fun i lt _ => ?_⟩, by
    change isArrayRead ``Nat.add = false; decide, ?_, ?_⟩
  · refine ⟨core, d, found, ext, rfl, ret, p.priv _ d found _ ext,
      ((checkModule_sound (FirTalos.HostedSteps.accepted_start p.accepted).1).mode found).trans rfl, ?_⟩
    have inputs : Spec.RC.Inputs q.params.toList q.args.toList := by
      simp only [q, params]
      exact .cons ta rfl (.cons tb rfl .nil)
    exact ⟨_, inputs.bind⟩
  · induction r with
    | root mem at_ =>
      simp only [q, x, y, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> cases at_
    | field _ _ _ _ _ no => exact no
  · match i with
    | 0 => exact .tagged _ _
    | 1 => exact .tagged _ _
    | n + 2 => simp [words] at lt
  · simp [requestRoots, q, params, x, y, Roots.add, Value.loc?]
  · have lent : allLent q.params q.args = true := by
      simp only [q, params] at borrow ⊢
      simp at borrow
      simp [allLent, borrow]
    change leafMeaning (scalarTable ``Nat.add) q #[] 0 = _
    have run : scalarTable ``Nat.add [.tagged (2^31-1) (by decide), .tagged 1 (by decide)] =
        some (.leaf (.natural (2^31))) := by rfl
    have got : contents #[] q.args = some [.tagged (2^31-1) (by decide), .tagged 1 (by decide)] := by rfl
    simp only [leafMeaning, lent, got, Option.bind_some, run]
    rfl

/-- In a memory of the empty heap the host answers with one allocation. -/
theorem Ask.host {q mem am} (a : Ask m q) (rel : HeapRel (ClosureTables.ofModule art.source) #[] mem am) :
    tableHostIn m q.name words mem 0 = answerIn mem 0 (.leaf (.natural (2^31))) := by
  simp only [tableHostIn, a.other, Bool.false_eq_true, ↓reduceIte]
  rcases leafHostIn_agrees m scalarTable 0 a.wf (h := #[]) (fun l r => (a.closed _ l r).elim) rel (a.args _) with
    ⟨r, src, _⟩ | ⟨c, _, src, tgt⟩
  · exact nomatch src.symm.trans a.answer
  · have same : c = .leaf (.natural (2^31)) := by
      have eq := src.symm.trans a.answer
      cases c with
      | leaf o => simpa [build, Spec.alloc] using eq
      | _ => simp [build] at eq
    rw [tgt, same]

theorem host_rel_empty {mem : MemoryState} (front : mem.FrontierInvariant) (pos : 0 < mem.heapCursor)
    (blocks : Blocks mem.released #[] mem .empty) : binaryHostRel art #[] mem .empty :=
  ⟨{ frontier := front
     cursorPos := pos
     domainBound := fun _ _ x => by cases x
     live := fun _ _ x => by simp at x
     disjoint := fun _ _ _ _ _ _ _ _ _ x => by simp at x },
    blocks, ⟨Nat.zero_le _, fun _ _ _ _ x => by simp at x⟩, fun _ _ _ _ x => by simp at x⟩

/-- `binaryHeapRel` does not look at the list of released blocks. -/
theorem any_list {h mem am} (rel : binaryHeapRel art h mem am) (list : ReleasedBlockIndex) :
    binaryHeapRel art h { mem with released := list } am := by
  obtain ⟨blocks, rel, rest⟩ := rel
  refine ⟨blocks, rel.withReleased list, fun fits => ?_⟩
  obtain ⟨a, b, c, d, free, headers, numbers⟩ := rest fits
  exact ⟨a, b, c, d, ⟨free.lists, free.free.withReleased list, free.above⟩, headers.withReleased list,
    numbers.withReleased list⟩

/-- The memory lists the block of a live number as released. -/
theorem no_host (p : ProgramFacts m entry) (decl : TwoObjects m ``Nat.add) (adm : ExternalOracle.Admissible m src) :
    ¬ OracleRel m (binaryHeapRel art) src (tableHostIn m) := by
  intro all
  obtain ⟨q, a⟩ := ask p decl
  obtain ⟨mem, am, rel⟩ := binaryHeapRel_represents (art := art) (rt_owned m) (by decide)
    (fun l c cell _ => by cases rt_index cell; cases cell; trivial)
  obtain ⟨addr, map, class_, hdr, read, inside, _, obj⟩ := HeapRel.live rel.choose_spec.1 0 _ rfl rfl
  have room : 40 ≤ hdr.allocationBytes.toNat := by
    obtain ⟨_, _, fits, limbs⟩ := obj
    have : hdr.aux1.toNat ≠ 0 := by
      intro zero; rw [zero] at limbs; cases limbs
    simp only [headerBytes, naturalLimbBytes] at fits; omega
  let mem' : MemoryState := { mem with released := [⟨addr, 40⟩] }
  have cursor := HeapRel.frontier rel.choose_spec.1
  have empty : binaryHostRel art #[] mem' .empty := host_rel_empty ⟨cursor.1, cursor.2, cursor.3⟩
    (show 0 < mem.heapCursor from HeapRel.cursorPos rel.choose_spec.1) {
      fits := fun b x => by
        cases List.mem_singleton.mp x
        exact ⟨class_, by change addr.value + 40 ≤ mem.heapCursor; omega, by change headerBytes ≤ 40; decide⟩
      apart := List.pairwise_singleton _ _
      live := fun _ _ _ _ _ _ x => by simp at x }
  obtain ⟨t₀, a₀, first⟩ := allocateLeaf_enough (tables := ClosureTables.ofModule art.source) HeapRel.initial
    (o := .natural (2^31)) rfl (by rw [size]; decide)
  have forty : t₀.heapCursor - MemoryState.initial.heapCursor = 40 := by
    rw [((leaf_fresh (ClosureTables.ofModule art.source) .empty 0 (o := .natural (2^31)) rfl).made
      HeapRel.initial rfl first).1.spent, Nat.add_sub_cancel_left, size]
  -- The host puts the sum into the listed block.
  obtain ⟨t, host⟩ : ∃ t, tableHostIn m q.name words mem' 0 = .ok (.word32 addr) t 0 none := by
    rw [a.host empty.1]
    simp only [answerIn, place, allocateIn, first, forty, mem', ReleasedBlockIndex.takeExact, ↓reduceIte]
    exact ⟨_, rfl⟩
  have new := leafHostIn_related m scalarTable (w := 0) a.wf (fun l r => (a.closed _ l r).elim) empty (a.args _) a.answer
  have leaf : tableHostIn m q.name words mem' 0 = leafHostIn m scalarTable q.name words mem' 0 := by
    simp only [tableHostIn, a.other, Bool.false_eq_true, ↓reduceIte]
  rcases new with ⟨e, out, _⟩ | ⟨z, t', am₁, out, _, _, after, val, _⟩
  · exact nomatch (leaf.trans out).symm.trans host
  cases (leaf.trans out).symm.trans host
  have at₁ : am₁ 0 = some addr := by cases val; assumption
  have reply := all q rt.heap mem' am _ 0 a.wf (a.typed _) (fun l r => (a.closed _ l r).elim) (any_list rel _) (a.args _)
  cases eq : src q rt.heap 0 with
  | refuse r => rw [eq] at reply; exact nomatch reply.symm.trans host
  | panic r => rw [eq] at reply; exact nomatch reply.symm.trans host
  | ok v h' w' r =>
    rw [eq] at reply
    rcases reply with ⟨_, out⟩ | ⟨_, _, am₂, _, out, _, ext, next, _⟩
    · exact nomatch out.symm.trans host
    cases out.symm.trans host
    -- The source host keeps the old number, but its address now holds the sum.
    have kept := (adm.preserves rt {owned := [0]} q noSlots a.wf (a.owned.symm ▸ rt_owned m) (fun _ _ _ => rfl)
      v h' _ r eq).frame 0 (by decide) (a.closed _ 0)
    obtain ⟨a₂, map₂, _, hdr₂, read₂, _, _, obj₂⟩ := HeapRel.live next.choose_spec.1 0 _ (kept.trans rfl) rfl
    cases map₂.symm.trans (ext _ _ map)
    obtain ⟨a₁, map₁, _, hdr₁, read₁, _, _, obj₁⟩ := HeapRel.live after.1 0 _ rfl rfl
    cases map₁.symm.trans at₁
    cases read₁.symm.trans read₂
    have := obj₁.2.2.2.symm.trans obj₂.2.2.2
    injection this with this
    exact absurd this (by decide)

/-- The memory has room for exactly one more block. No law of the source host is needed. -/
theorem no_host_end (p : ProgramFacts m entry) (decl : TwoObjects m ``Nat.add)
    (fits : linkedReportFinish art.linked + floorBytes < wordModulus) :
    ¬ OracleRel m (binaryHeapRel art) src (tableHostIn m) := by
  intro all
  obtain ⟨q, a⟩ := ask p decl
  obtain ⟨buffer, long, zero⟩ : ∃ b : Array UInt8, b.size = wordModulus ∧ ∀ n < wordModulus, b[n]? = some 0 :=
    ⟨Array.replicate _ _, Array.size_replicate, fun n lt => by rw [Array.getElem?_replicate, ite_eq_left lt]⟩
  let mem : MemoryState := {memory := buffer, heapCursor := wordModulus - 40, released := []}
  have room : linkedReportFinish art.linked ≤ wordModulus - 40 := by
    have : 40 ≤ floorBytes := by decide
    omega
  have low : mem.heapCursor < wordModulus := by change wordModulus - 40 < wordModulus; decide
  have bytes : mem.memory.size = wordModulus := long
  have here : binaryHostRel art #[] mem .empty := host_rel_empty
    ⟨by change (wordModulus - 40) % _ = 0; decide, by rw [bytes]; omega, fun n _ lt => zero n (bytes ▸ lt)⟩
    (by change 0 < wordModulus - 40; decide) .none
  have rel : binaryHeapRel art #[] mem .empty :=
    ⟨[], here.1, fun _ => ⟨room, low, Nat.le_of_eq bytes, fun _ _ _ x => by simp at x,
      .empty low (fun n lt => zero n (Nat.lt_trans lt (by decide))), here.2.headers, here.2.numbers⟩⟩
  obtain ⟨t, at_, made⟩ := allocateLeaf_enough here.1 (o := .natural (2^31)) rfl
    (by rw [size]; change 40 ≤ wordModulus - (wordModulus - 40); decide)
  have full : t.heapCursor = wordModulus := by
    rw [((leaf_fresh (ClosureTables.ofModule art.source) .empty 0 (o := .natural (2^31)) rfl).made
      here.1 rfl made).1.spent, size]
    change wordModulus - 40 + 40 = _; decide
  obtain ⟨t', full', host⟩ : ∃ t', t'.heapCursor = wordModulus ∧
      tableHostIn m q.name words mem 0 = .ok (.word32 at_) t' 0 none := by
    have run : allocateIn (allocateLeaf · (.natural (2^31))) [] mem = .ok (t, [], at_) := by
      unfold allocateIn
      simp only [made, Except.map, ReleasedBlockIndex.takeExact]
      split <;> rfl
    refine ⟨{ t with released := [] }, full, (a.host here.1).trans ?_⟩
    simp only [answerIn, place, mem] at run ⊢
    rw [run]
  have reply := all q #[] mem .empty _ 0 a.wf (a.typed _) (fun l r => (a.closed _ l r).elim) rel (a.args _)
  cases eq : src q #[] 0 with
  | refuse r => rw [eq] at reply; exact nomatch reply.symm.trans host
  | panic r => rw [eq] at reply; exact nomatch reply.symm.trans host
  | ok v h' w' r =>
    rw [eq] at reply
    rcases reply with ⟨_, out⟩ | ⟨_, _, _, _, out, _, _, ⟨_, next⟩, _⟩
    · exact nomatch out.symm.trans host
    cases out.symm.trans host
    have := (next.2 fits).2.1
    omega

/-- The new relation accepts a memory with other bytes in the table of the free lists. `binaryHeapRel`
rejects it (`ones_not_related` in `BinaryStartFreeLists.lean`). A host with such a reply satisfies the new
laws. The binary cannot call one, because it has no imports (`binary_no_public`). -/
theorem ones_related (base : Nat) (pos : 0 < base) (aligned : base % target.heapAlignment = 0) :
    binaryHostRel art #[] {memory := Array.replicate base 1, heapCursor := base, released := []} .empty :=
  host_rel_empty ⟨aligned, by simp, fun n lo hi => by simp at lo hi; omega⟩ pos .none

/-- `Correct` says nothing about a binary for a program that has a public import. -/
theorem binary_no_public {entries : Array Name}
    (artifact : CompiledArtifact typedBinaryBackend m.program entries entry)
    (pub : PublicImported m (binaryModel.imports artifact.artifact)) :
    ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr → isPanicCore d.name attr = false →
      (m.metaOf d.name).publicIO = false := by
  intro d mem attr ext core
  cases io : (m.metaOf d.name).publicIO with
  | false => rfl
  | true =>
    have none := (binaryArtifact_selfContained_invariants artifact).2.2.2.2.1
    have := pub d mem attr ext core io
    change d.name ∈ binaryImports artifact.artifact at this
    rw [none] at this
    cases this

end Certificate

#print axioms Certificate.no_host
#print axioms Certificate.no_host_end
#print axioms Certificate.ones_related
#print axioms Certificate.binary_no_public
