import Fir.Compiler.PrimitiveString
import Fir.Compiler.HeapHeadroom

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

variable {m : Spec.Module} {entry : Name} {slots : List Name}
  {oracle : Spec.ExternalOracle .bits32} {tables : ClosureTables}
  {Abi : Type} {M : Abi → Spec.Module → Name → Prop} {abi : Abi}
  {rt : Spec.Runtime .bits32} {roots : Spec.Roots} {base : List Spec.Location}
  {state : InstanceState} {host : List Word32} {am : AddrMap}
  {backend : TargetBackend .bits32} {entries : Array Name}
  {art : CompiledArtifact backend m.program entries entry}
  {input : SourceInput} {init : TargetInit}

/-- Closed ownership backs every cached location. The host addresses
are carried through individually, preserving their order and multiplicity. -/
theorem restrict_state
    (owned : Spec.Ownership m rt roots Spec.noSlots)
    (held : ∀ l ∈ base, Spec.LiveAt rt.heap l)
    (related : StateRel (HeapRel tables) am rt state base host) :
    StateRel (LiveMappedHeapRel tables) (restrictAddrMapToLive rt.heap am) rt state base host where
  heap := HeapRel.restrictAtClosed owned related.heap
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

theorem live_legal_iff :
    LegalInput m entry slots oracle (LiveMappedHeapRel tables) M abi input ↔
      LegalInput m entry slots oracle (HeapRel tables) M abi input := by
  constructor
  · intro ok
    obtain ⟨mem,addr,relation⟩ := ok.representable
    exact { ok with representable := ⟨mem,addr,relation.1⟩ }
  · intro ok
    obtain ⟨mem,addr,relation⟩ := ok.representable
    exact { ok with representable := ⟨mem,_,HeapRel.restrictAtClosed ok.owned.heap relation⟩ }

/-- This holds for the same target initialization, even if the original
map aliases a live and a dead source location. -/
theorem live_start_iff
    (ok : LegalInput m entry slots oracle (HeapRel tables) M abi input) :
    RelatedStart (LiveMappedHeapRel tables) art input init ↔
      RelatedStart (HeapRel tables) art input init := by
  constructor
  · rintro ⟨world,map,rel,args⟩
    exact ⟨world,map,⟨rel.heap.1,rel.caches,rel.host⟩,args⟩
  · rintro ⟨world,map,rel,args⟩
    refine ⟨world,_,restrict_state ok.owned.heap ok.live.2 rel,args.1,?_⟩
    intro i left right
    exact SpecValueRel.restrictAtLive (args.2 i left right)
      (ok.live.1 _ (Array.mem_toList_iff.mpr (Array.getElem_mem right)))

/-- Terminal ownership also supports restricting a result's address map.
The source graph and the concrete final state themselves stay fixed. -/
theorem live_result_iff {target : TargetResult} {source : SourceResult} :
    ResultRel m oracle (LiveMappedHeapRel tables) target source ↔
      ResultRel m oracle (HeapRel tables) target source := by
  constructor
  · rintro ⟨rt,v,base,map,rel,val,rest⟩
    exact ⟨rt,v,base,map,⟨rel.heap.1,rel.caches,rel.host⟩,val,rest⟩
  · rintro ⟨rt,v,base,map,rel,val,world,fresh,owned,rest⟩
    have held : ∀ l ∈ base, Spec.LiveAt rt.heap l := by
      intro l mem
      apply owned.heap.rootsLive l
      change l ∈ (Spec.Roots.add {owned := base} v (source.mode == .borrowed)).owned ++
        (Spec.Roots.add {owned := base} v (source.mode == .borrowed)).borrowed
      cases atLoc : v.loc? <;> cases borrow : source.mode == .borrowed <;>
        simp [Spec.Roots.add,atLoc,mem]
    exact ⟨rt,v,base,_,restrict_state owned.heap held rel,
      SpecValueRel.restrictAtOwnedRoots owned.heap (fun _ h => Spec.Roots.add_live h) val,
      world,fresh,owned,rest⟩

/-- With the same compiled code, execution and cuts, either choice of
address-map domain proves exactly the same artifact refinement statement.
The separate oracle law still distinguishes these domains. -/
theorem live_artifact_iff
    (art : CompiledArtifact backend m.program entries entry)
    (M : backend.EntryAbi → Spec.Module → Name → Prop)
    (target : backend.Artifact → backend.Export → TargetInit → TargetBehavior → Prop)
    (cut : TargetInit → Array Observed → Nat → ExhaustionWitness → Prop)
    (slots : List Name) (oracle : Spec.ExternalOracle .bits32) (tables : ClosureTables) :
    ArtifactRefines art Eq (ResultRel m oracle (LiveMappedHeapRel tables)) cut
      (LegalInput m entry slots oracle (LiveMappedHeapRel tables) M)
      (RelatedStart (LiveMappedHeapRel tables))
      (SourceBehaves m (Spec.stickyRcPolicy .bits32) oracle entry) target ↔
    ArtifactRefines art Eq (ResultRel m oracle (HeapRel tables)) cut
      (LegalInput m entry slots oracle (HeapRel tables) M)
      (RelatedStart (HeapRel tables))
      (SourceBehaves m (Spec.stickyRcPolicy .bits32) oracle entry) target := by
  have result : ResultRel m oracle (LiveMappedHeapRel tables) =
      ResultRel m oracle (HeapRel tables) :=
    funext fun _ => funext fun _ => propext live_result_iff
  have legal : LegalInput m entry slots oracle (LiveMappedHeapRel tables) M =
      LegalInput m entry slots oracle (HeapRel tables) M :=
    funext fun _ => funext fun _ => propext live_legal_iff
  rw [result, legal]
  constructor
  · intro ref
    refine ⟨?_,?_,?_⟩
    · intro src ok
      obtain ⟨init,h⟩ := ref.startExists src ok
      exact ⟨init,(live_start_iff ok).mp h⟩
    · exact fun src init ok h => ref.targetTotal src init ok ((live_start_iff ok).mpr h)
    · exact fun src init ok h => ref.allRelatedRefine src init ok ((live_start_iff ok).mpr h)
  · intro ref
    refine ⟨?_,?_,?_⟩
    · intro src ok
      obtain ⟨init,h⟩ := ref.startExists src ok
      exact ⟨init,(live_start_iff ok).mpr h⟩
    · exact fun src init ok h => ref.targetTotal src init ok ((live_start_iff ok).mp h)
    · exact fun src init ok h => ref.allRelatedRefine src init ok ((live_start_iff ok).mp h)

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

/-- All three clauses of the fixed-artifact contract transport. In
particular cut honesty and headroom are quantified over the very same
target initial states as before. This does not transfer a host-law proof
or change any operations of the target model. -/
theorem live_meets_contract_iff
    (T : TargetModel backend)
    (art : CompiledArtifact backend m.program entries entry)
    (live : T.HeapRel art.artifact = LiveMappedHeapRel tables)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle) :
    MeetsContract T art src tgt ↔
      let legal := LegalInput m entry (T.slots art.artifact) src (HeapRel tables) T.AbiMatches
      let cut := T.ValidCut tgt art.artifact art.exportSymbol
      ArtifactRefines art Eq (ResultRel m src (HeapRel tables)) cut legal
        (RelatedStart (HeapRel tables)) (SourceBehaves m (Spec.stickyRcPolicy .bits32) src entry)
        (T.Behaves tgt) ∧
      NoExhaustionWithinHeadroom art legal (RelatedStart (HeapRel tables))
        (T.FitsHeadroom tgt m entry) (T.Behaves tgt) ∧
      ValidCutIsReal art cut legal (RelatedStart (HeapRel tables)) (T.Behaves tgt) := by
  have legal : LegalInput m entry (T.slots art.artifact) src (LiveMappedHeapRel tables) T.AbiMatches =
      LegalInput m entry (T.slots art.artifact) src (HeapRel tables) T.AbiMatches :=
    funext fun _ => funext fun _ => propext live_legal_iff
  unfold MeetsContract
  simp only [live]
  rw [live_artifact_iff, legal]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨safe,real⟩
    exact ⟨fun i j ok h => safe i j ok ((live_start_iff ok).mpr h),
      fun i j ok h => real i j ok ((live_start_iff ok).mpr h)⟩
  · rintro ⟨safe,real⟩
    exact ⟨fun i j ok h => safe i j ok ((live_start_iff ok).mp h),
      fun i j ok h => real i j ok ((live_start_iff ok).mp h)⟩

end Fir.Compiler.Primitives
