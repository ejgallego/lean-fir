import Fir.Compiler.PrimitiveString
import Fir.Compiler.HeapHeadroom
import Fir.Compiler.WideCheck

/-!
# Live address maps at call and return

At a boundary with no open fields, requiring every mapped location to be
live leaves the sets of legal inputs, related starts and related results
unchanged. Transport the existing witnesses, including caches and caller
addresses. No map extension across the discarded entries is asserted.
-/

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler.Contract

variable {L H : HeapRelation} {m : Spec.Module} {entry : Name} {slots : List Name}
  {oracle : Spec.ExternalOracle .bits32} {tables : ClosureTables}
  {Abi : Type} {M : Abi → Spec.Module → Name → Prop} {abi : Abi}
  {rt : Spec.Runtime .bits32} {roots : Spec.Roots} {base : List Spec.Location}
  {state : InstanceState} {host : List Word32} {am : AddrMap}
  {backend : TargetBackend .bits32} {entries : Array Name}
  {art : CompiledArtifact backend m.program entries entry}
  {input : SourceInput} {init : TargetInit}

/-- The arguments of every checked call are live: the caller owns or borrows
them, and no object that they reach has an open field. Other objects may have
open fields. -/
theorem _root_.Fir.LeanIR.Spec.Ownership.liveArgs {caller : Spec.Roots} {q : Spec.Request .bits32} {o : Spec.OpenSlots}
    (owned : Spec.Ownership m rt (Spec.requestRoots caller q) o) (wf : q.wellFormed m)
    (closed : ∀ l, Spec.Reachable rt.heap q.args l → Spec.Closed o l) : LiveArgs rt.heap q.args := by
  obtain ⟨_, _, _, _, _, _, _, _, _, bound⟩ := wf
  have size := (Spec.RC.bindParams_typed bound).1
  have held (ps : List (Spec.Param × Spec.Value .bits32)) : ∀ (r : Spec.Roots) l,
      (l ∈ r.owned ++ r.borrowed ∨ ∃ p ∈ ps, Spec.pointsTo p.2 l) →
      l ∈ (ps.foldl (fun acc (p, v) => acc.add v p.borrow) r).owned ++
        (ps.foldl (fun acc (p, v) => acc.add v p.borrow) r).borrowed := by
    induction ps with
    | nil =>
      rintro r l (old | ⟨_, no, _⟩)
      · exact old
      · cases no
    | cons p ps ih =>
      intro r l from_
      refine ih _ l ?_
      rcases from_ with old | ⟨p', at_, points⟩
      · refine .inl ?_
        obtain ⟨p, v⟩ := p
        simp only [Spec.Roots.add]
        cases v.loc? with
        | none => exact old
        | some k =>
          rcases List.mem_append.mp old with own | lent <;> cases p.borrow <;> simp_all
      · rcases List.mem_cons.mp at_ with rfl | later
        · refine .inl ?_
          exact Spec.Roots.add_live points
        · exact .inr ⟨p', later, points⟩
  intro l reach
  induction reach with
  | @root v l at_ points =>
    refine owned.rootsLive l ?_
    unfold Spec.requestRoots
    rw [← Array.foldl_toList, Array.toList_zip]
    refine held _ caller l (.inr ?_)
    obtain ⟨i, lt, rfl⟩ := Array.getElem_of_mem at_
    refine ⟨(q.params[i]'(size ▸ lt), q.args[i]), ?_, points⟩
    rw [← Array.toList_zip, Array.mem_toList_iff]
    refine Array.mem_of_getElem (i := i) (h := by simp only [Array.size_zip]; omega) ?_
    simp
  | @field l c v k reach cell live at_ points ih =>
    obtain ⟨_, graph⟩ := owned.graph
    obtain ⟨j, lt, rfl⟩ := Array.getElem_of_mem at_
    obtain ⟨d, child, alive, _⟩ := graph l c j _ k cell live (Array.getElem?_eq_getElem lt) (closed l reach j) points
    exact ⟨d, child, alive⟩

/-- The host law covers every external call that an accepted program reaches,
for every host. The caller may have objects with open fields at that moment. -/
theorem _root_.Fir.Compiler.Contract.WideAccepted.externalCall {xs : Array (Spec.Value .bits32)}
    (accepted : WideAccepted m entry) (args : Spec.EntryArgs m entry xs base)
    (owned : Spec.Owned m (Spec.start m entry xs rt) [] Spec.noSlots base)
    (adm : Spec.ExternalOracle.Admissible m oracle) {n : Nat} {q : Spec.Request .bits32}
    {frames : List (Spec.Frame .bits32)} {now : Spec.Runtime .bits32}
    (at_ : Spec.atTime m (Spec.stickyRcPolicy .bits32) oracle (Spec.start m entry xs rt) n =
      .inr ⟨.call q.name q.args, frames, now⟩) (rule : Spec.HostRule m q) :
    LiveArgs now.heap q.args ∧ ∃ caller o, Spec.Ownership m now (Spec.requestRoots caller q) o ∧
      ∀ l, Spec.Reachable now.heap q.args l → Spec.Closed o l := by
  obtain ⟨_, _, _, ok, _⟩ := Spec.wide_preservation accepted.1 args owned adm (Spec.stickyRcPolicy .bits32)
  obtain ⟨own, closed⟩ := ok.externalCall at_ rule
  exact ⟨own.liveArgs rule.valid closed, _, _, own, closed⟩

/-- `L` is `H` for maps without dead objects: a closed state related by `H`
is related by `L` after its map drops the dead objects. -/
structure LiveMap (L H : HeapRelation) : Prop where
  weaken : ∀ {h mem am}, L h mem am → H h mem am
  restrict : ∀ {m : Spec.Module} {rt : Spec.Runtime .bits32} {roots : Spec.Roots} {mem am},
    Spec.Ownership m rt roots Spec.noSlots → H rt.heap mem am → L rt.heap mem (restrictAddrMapToLive rt.heap am)

theorem liveMapped (tables : ClosureTables) : LiveMap (LiveMappedHeapRel tables) (HeapRel tables) :=
  ⟨fun rel => rel.1, fun own rel => HeapRel.restrictAtClosed own rel⟩

/-- Closed ownership backs every cached location. The host addresses
are carried through individually, preserving their order and multiplicity. -/
theorem LiveMap.closed_state (pair : LiveMap L H)
    (owned : Spec.Ownership m rt roots Spec.noSlots)
    (held : ∀ l ∈ base, Spec.LiveAt rt.heap l)
    (related : StateRel H am rt state base host) :
    StateRel L (restrictAddrMapToLive rt.heap am) rt state base host where
  heap := pair.restrict owned related.heap
  caches := by
    refine ⟨related.caches.1, ?_⟩
    intro i first second
    obtain ⟨name,value⟩ := related.caches.2 i first second
    refine ⟨name,SpecValueRel.restrictAtLive value ?_⟩
    intro l points
    obtain ⟨cell,atCell,live,_⟩ := owned.global _ (List.getElem_mem first) l points
    exact ⟨cell,atCell,live⟩
  host := by
    refine ⟨related.host.1, ?_⟩
    intro i first second
    rw [restrictAddrMapToLive_preserves (held _ (List.getElem_mem first))]
    exact related.host.2 i first second

theorem LiveMap.legal_iff (pair : LiveMap L H) :
    LegalInput m entry slots oracle L M abi input ↔
      LegalInput m entry slots oracle H M abi input := by
  constructor
  · intro ok
    obtain ⟨mem,addr,relation⟩ := ok.representable
    exact { ok with representable := ⟨mem,addr,pair.weaken relation⟩ }
  · intro ok
    obtain ⟨mem,addr,relation⟩ := ok.representable
    exact { ok with representable := ⟨mem,_,pair.restrict ok.owned.heap relation⟩ }

/-- This holds for the same target initialization, even if the original
map aliases a live and a dead source location. -/
theorem LiveMap.start_iff (pair : LiveMap L H)
    (ok : LegalInput m entry slots oracle H M abi input) :
    RelatedStart L art input init ↔
      RelatedStart H art input init := by
  constructor
  · rintro ⟨world,map,rel,args⟩
    exact ⟨world,map,⟨pair.weaken rel.heap,rel.caches,rel.host⟩,args⟩
  · rintro ⟨world,map,rel,args⟩
    refine ⟨world,_,pair.closed_state ok.owned.heap ok.live.2 rel,args.1,?_⟩
    intro i left right
    exact SpecValueRel.restrictAtLive (args.2 i left right)
      (ok.live.1 _ (Array.mem_toList_iff.mpr (Array.getElem_mem right)))

/-! ## `HeapRel` -/

theorem restrict_state
    (owned : Spec.Ownership m rt roots Spec.noSlots)
    (held : ∀ l ∈ base, Spec.LiveAt rt.heap l)
    (related : StateRel (HeapRel tables) am rt state base host) :
    StateRel (LiveMappedHeapRel tables) (restrictAddrMapToLive rt.heap am) rt state base host :=
  (liveMapped tables).closed_state owned held related

theorem live_legal_iff :
    LegalInput m entry slots oracle (LiveMappedHeapRel tables) M abi input ↔
      LegalInput m entry slots oracle (HeapRel tables) M abi input := (liveMapped tables).legal_iff

theorem live_start_iff
    (ok : LegalInput m entry slots oracle (HeapRel tables) M abi input) :
    RelatedStart (LiveMappedHeapRel tables) art input init ↔
      RelatedStart (HeapRel tables) art input init := (liveMapped tables).start_iff ok

/-- The small-run packing witness works for the live relation at the
same charge and with the same concrete memory. -/
theorem live_roomy_start {M : backend.EntryAbi → Spec.Module → Name → Prop}
    (art : CompiledArtifact backend m.program entries entry)
    (ok : LegalInput m entry slots oracle (LiveMappedHeapRel tables) M art.abi input)
    (small : SmallRun m oracle entry input) :
    ∃ init, RelatedStart (LiveMappedHeapRel tables) art input init ∧
      WithinCharge init.state.mem input.rt.heap ∧
      init.state.mem.heapCursor ≤ heapBase + floorBytes := by
  have legal := live_legal_iff.mp ok
  obtain ⟨i,start,rest⟩ := HeapRel.roomy_start art legal small
  exact ⟨i,(live_start_iff legal).mpr start,rest⟩

/-- The three clauses of the contract, for a model that uses `H`. -/
theorem meets_contract_iff
    (T : TargetModel backend)
    (art : CompiledArtifact backend m.program entries entry)
    (same : T.HeapRel art.artifact = H)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle) :
    MeetsContract T art src tgt ↔
      let legal := LegalInput m entry (T.slots art.artifact) src H T.AbiMatches
      let cut := T.ValidCut tgt art.artifact art.exportSymbol
      ArtifactRefines art Eq (ResultRel m src H) cut legal
        (RelatedStart H) (SourceBehaves m (Spec.stickyRcPolicy .bits32) src entry)
        (T.Behaves tgt) ∧
      NoExhaustionWithinHeadroom art legal (RelatedStart H)
        (T.FitsHeadroom art.artifact tgt m entry) (T.Behaves tgt) ∧
      ValidCutIsReal art cut legal (RelatedStart H) (T.Behaves tgt) := by
  subst same
  exact Iff.rfl

end Fir.Compiler.Primitives
