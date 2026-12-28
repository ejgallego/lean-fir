import FirTalos.HostedCacheLayout
import FirTalos.HostedCacheSource
import FirTalos.HostedCacheAdvance
import FirTalos.HostedCacheOutcome

/-!
# Hosted contract for a routed lazy scalar export

The fragment restricts only the exported evaluator. Other declarations
can call the constant, inducing the actual cache slot passed to the router.
A legal invocation may start with the slot empty or already populated.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


open Fir.Compiler.Primitives

variable {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
  {body : Spec.Code} {count : Nat} {t : ScalarType} {input : SourceInput}
  {init : TargetInit} {tables : ClosureTables} {oracle : Spec.ExternalOracle .bits32}

private theorem cached_target {c : ConcreteValue} {am : AddrMap} {s : Spec.ScalarValue .bits32}
    (chain : ScalarBody body count)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program #[entry] entry)
    (accepted : WideAccepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true)
    (code : decl.value = .code body)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (eager : (mod.metaOf entry).eager = false)
    (oneSlot : SingleCacheDeclaration art.artifact entry (scalarKind t).abiKind)
    (kind : effectiveDeclarationResultKind? decl = some (scalarKind t).abiKind)
    (runtime : ∀ op ∈ art.artifact.symbolic.runtimeOperations.toList,
      ConcreteRuntimeImportResolves op)
    (services : HostServices) (target : TargetOracle)
    (legal : LegalInput mod entry (instanceSlots art.artifact) oracle
      (HeapRel tables) HostedAbiMatches art.abi input)
    (start : RelatedStart (HeapRel tables) art input init)
    (ty : s.type = t) (val : SpecValueRel am c (.scalar s))
    (path : (input.rt.globals.lookup entry = none ∧ init.state.caches.lookup entry = none ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (2 + count + 1) =
          .inr ⟨.ret (.scalar s),[.cache entry],input.rt⟩) ∨
      init.state.caches.lookup entry = some c) :
    ∀ out, (hostedModel services).Behaves target art.artifact art.exportSymbol init out ↔
      out = .terminates #[] input.rt.world
        ⟨⟨{init.state with caches :=
            (entry,c) :: init.state.caches.filter (fun p => decide (p.1 ≠ entry))},c⟩,init.hostAddrs⟩ := by
  obtain ⟨eval,loader,row⟩ :=
    chain.routedEvaluator art accepted found code nullary kind oneSlot.1
  obtain ⟨hosts,resolved⟩ := cacheHosts art.artifact runtime
  rw [← start.1]
  rcases path with ⟨miss,empty,returned⟩ | hit
  · obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
      accepted.1 legal.args legal.owned admissible
    obtain ⟨d,lookup,inputs⟩ := legal.args.params
    rw [found] at lookup
    cases lookup
    have zero : decl.params = #[] := by simpa using nullary
    have nilArgs : input.args = #[] := by simpa [zero] using inputs.length.symm
    have entered := cachedEntry_start oracle accepted found nullary code scalar lazy eager miss
    rw [← nilArgs] at entered
    obtain ⟨flag,value,blank,h,w,tr,healthy,_⟩ :=
      initializeInstance_one_slot_cold (externals := services.externals target) oneSlot empty
    have cold : EmptySlot (initializeInstance art.artifact init (services.externals target))
        entry 0 (scalarKind t).abiKind := ⟨flag,⟨_,value⟩,blank,healthy⟩
    obtain ⟨out,load,slot,heap,trace,world⟩ :=
      row.publish art.artifact.adaptedFromSource resolved chain evidence entered returned
        ty val cold (readInstance art.artifact init) (services.trap target)
    exact CacheLoad.behaves resolved loader healthy load (trace.trans tr) (world.trans w)
      (heap.trans h) (readInstance_one_slot_of_globals oneSlot slot.flag slot.value
        (returnedLane_physical c))
  · subst t
    obtain ⟨flag,value,read,h,w,tr,healthy,project⟩ :=
      initializeInstance_one_slot_warm (externals := services.externals target)
        oneSlot hit (scalarCacheLane val).1
    have warm : PublishedSlot (initializeInstance art.artifact init (services.externals target))
        entry 0 (scalarKind s.type).abiKind c := ⟨flag,value,read,healthy⟩
    exact CacheLoad.behaves resolved loader healthy warm.load tr w h project

open private concreteOfScalar from Fir.Compiler.EmptyStart
open private concrete_scalar_related from FirTalos.HostedCacheSource

private theorem cache_behavior
    (chain : ScalarBody body count)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program #[entry] entry)
    (accepted : WideAccepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true)
    (code : decl.value = .code body)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (eager : (mod.metaOf entry).eager = false)
    (oneSlot : SingleCacheDeclaration art.artifact entry (scalarKind t).abiKind)
    (kind : effectiveDeclarationResultKind? decl = some (scalarKind t).abiKind)
    (runtime : ∀ op ∈ art.artifact.symbolic.runtimeOperations.toList,
      ConcreteRuntimeImportResolves op)
    (services : HostServices) (target : TargetOracle)
    (legal : LegalInput mod entry (instanceSlots art.artifact) oracle
      (HeapRel tables) HostedAbiMatches art.abi input)
    (start : RelatedStart (HeapRel tables) art input init) :
    ∃ c s rt, SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input
        (.terminates #[] input.rt.world ⟨rt,.scalar s,.owned,input.base⟩) ∧
      ResultRel mod oracle (HeapRel tables)
        ⟨⟨{init.state with caches :=
            (entry,c) :: init.state.caches.filter (fun p => decide (p.1 ≠ entry))},c⟩,init.hostAddrs⟩
        ⟨rt,.scalar s,.owned,input.base⟩ ∧
      ∀ out, (hostedModel services).Behaves target art.artifact art.exportSymbol init out ↔
        out = .terminates #[] input.rt.world
          ⟨⟨{init.state with caches :=
              (entry,c) :: init.state.caches.filter (fun p => decide (p.1 ≠ entry))},c⟩,init.hostAddrs⟩ := by
  have single := singleCacheDeclaration_cacheDeclarations oneSlot
  cases lookup : input.rt.globals.lookup entry with
  | none =>
    obtain ⟨am,s,k,codeBody,type,_,eval,isCode,_,miss,empty,returned,source,rel⟩ :=
      ScalarProgram.cachedSingleSlotMiss art accepted admissible found code chain nullary scalar
        lazy eager single legal start lookup
    exact ⟨concreteOfScalar s,s,_,source,rel,
      cached_target eval art accepted admissible found nullary isCode scalar lazy eager
        oneSlot kind runtime services target legal start type (concrete_scalar_related am s)
          (.inl ⟨miss,empty,returned⟩)⟩
  | some cached =>
    obtain ⟨am,s,c,type,_,_,val,hit,_,_,source,rel⟩ :=
      ScalarProgram.cachedSingleSlotHit art accepted admissible found code chain nullary scalar
        lazy eager single legal start lookup
    exact ⟨c,s,input.rt,source,rel,cached_target chain art accepted admissible found nullary
      code scalar lazy eager oneSlot kind runtime services target legal start type val (.inr hit)⟩

private theorem scalar_result_kind
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t)) :
    effectiveDeclarationResultKind? decl = some (scalarKind t).abiKind := by
  unfold ImpureType.ofExpr? at scalar
  split at scalar <;> cases scalar
  all_goals
    rename_i _ eq
    unfold effectiveDeclarationResultKind?
    rw [eq]
    rfl

/-- A single exported lazy scalar with a generated cache slot satisfies
the complete hosted contract on every legal related start. This includes
the transition from an empty instance and calls that reuse an initialized
instance, with arbitrary caller roots and unslotted cache entries. -/
theorem ScalarBody.meetsContract_cached
    (chain : ScalarBody body count)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program #[entry] entry)
    (accepted : WideAccepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true)
    (code : decl.value = .code body)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (eager : (mod.metaOf entry).eager = false)
    (slots : cachedDeclarationNames mod.program = #[entry])
    (runtime : ∀ op ∈ art.artifact.symbolic.runtimeOperations.toList,
      ConcreteRuntimeImportResolves op)
    (services : HostServices) (target : TargetOracle) :
    MeetsContract (hostedModel services) art oracle target := by
  have kind := scalar_result_kind scalar
  have oneSlot := chain.singleCacheDeclaration art accepted found code nullary kind slots
  let tables := ClosureTables.ofModule art.artifact.symbolic
  apply (meets_contract_iff (H := HeapRel tables) (hostedModel services) art rfl oracle target).mpr
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨b,exec⟩ := (hostedModel services).total target art.artifact art.exportSymbol dst
    exact ⟨_,b,exec,rfl⟩
  · intro src dst legal start out run
    obtain ⟨_,_,_,source,rel,exactRun⟩ :=
      cache_behavior chain art accepted admissible found nullary code scalar lazy eager
        oneSlot kind runtime services target legal start
    rw [(exactRun out).mp run]
    exact ⟨_,source,by simp [TraceRel],rfl,rel⟩
  · intro src dst legal start _ tr w e exhausted
    obtain ⟨_,_,_,_,_,exactRun⟩ :=
      cache_behavior chain art accepted admissible found nullary code scalar lazy eager
        oneSlot kind runtime services target legal start
    cases (exactRun _).mp exhausted
  · intro src dst legal start tr w e cut
    exact hostedModel.cut_real cut

end FirTalos.HostedSteps
