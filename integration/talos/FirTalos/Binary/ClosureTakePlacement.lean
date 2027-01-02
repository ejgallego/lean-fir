module

public import FirTalos.Binary.ClosureFront
public import FirTalos.Binary.ClosureTransfer
public import FirTalos.Binary.ClosureTransferIncrement
public import FirTalos.Binary.ClosureMatchPlan
public import FirTalos.Binary.ClosureTakeRemap
public import FirTalos.Binary.ClosureRewriteRemap
public import FirTalos.Binary.ClosurePlacedHits
public import FirTalos.Binary.ClosureTakeStart
public import FirTalos.Binary.ClosureBeforeIncrement
public import FirTalos.Binary.ClosureIncrement
import all Fir.Wasm.Emit.ResidentPanicReport
import all FirTalos.Binary.BinaryPureBridge
import all FirTalos.Binary.ClosureFront
import all FirTalos.Binary.HostedClosureStart
import all FirTalos.Binary.LinkerClosureRead
import all FirTalos.HostedBackend

/-! # The take function called by a linked closure matcher

The take function can retain object captures. Its increment calls become
calls to resident helpers, even on runs that only use the persistent branch.
Recover that rewritten row from the same binary as the matcher.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking
open Lean (Name)
open Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open Fir.Wasm.Emit.ResidentRuntime
open Fir.Compiler.Contract
open FirTalos.Binary.HelperStays FirTalos.Binary.BinaryModel
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.CoreHelperStays (CallsRuntime CallsRuntimeOne)

open Fir.Wasm.Emit.ResidentRuntime (existingClosureApplicationGlobals)
open Fir.Wasm.Emit.ResidentRuntime (ClosureApplicationGlobals ClosureApplicationGlobals.mk
  takeClosureApplicationFunction takeClosureApplicationName closureMatchFunction)
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyPersistentPlan helperTailCalls
  RewritePlan)
open private applySteps_append_ok applySteps_stay noSelfTail_of_callsNe
  isHelper_releasedBlockRecyclerName callIndex_of_mem_valid_closed
  from FirTalos.Binary.HostedClosureStart
open FirTalos.Linking (postCacheSteps)
open FirTalos.Linking (midPreCacheSteps)
open private closureMatchLinked_adapted from FirTalos.Binary.LinkerClosureRead

private theorem rewritten_take_shape {ds : Array (Array AbiKind)}
    {obj rem : Nat} {recycle : Bool} {tf : Function} {φ : Instruction → Instruction}
    (emit : takeClosureApplicationFunction ds (ClosureApplicationGlobals.mk obj rem)
      recycle = .ok tf) (rewrite : Rewriter φ) :
    tf.name = takeClosureApplicationName ∧ tf.body.map φ ≠ [] ∧
      FirTalos.Linker.terminal (tf.body.map φ) = [] := by
  unfold takeClosureApplicationFunction at emit
  obtain ⟨_, _, h⟩ := FirTalos.Linker.bind_ok emit
  cases h
  have ret : φ .ret = .ret := rewrite.other _ (by simp) (by simp) (by simp) (by simp)
  exact ⟨rfl, by simp, by simp [FirTalos.Linker.terminal, ret]⟩

private theorem rewritten_take {before middle after : Fir.Wasm.Module}
    {ds : Array (Array AbiKind)} {obj rem : Nat}
    (nonempty : (before.runtimeOperations.filter isClosureMatch).isEmpty = false)
    (globs : existingClosureApplicationGlobals before = .ok (ClosureApplicationGlobals.mk obj rem))
    (dsEq : before.closureDescriptors = ds)
    (recycler : ∃ f ∈ before.functions, f.name = ResidentAllocator.recycleName)
    (cm : applyStep false .closureMatches before = .ok middle)
    (mid : applySteps false midPreCacheSteps middle = .ok after) :
    ∃ tf φ,
      takeClosureApplicationFunction ds (ClosureApplicationGlobals.mk obj rem) true = .ok tf ∧
      Rewriter φ ∧
      φ (.call (.declaration ResidentAllocator.recycleName)) =
        .call (.declaration ResidentAllocator.recycleName) ∧
      let t := {tf with body := tf.body.map φ}
      t.name = takeClosureApplicationName ∧ Settled t ∧ t.body ≠ [] ∧ Has after.functions [t] ∧
      Calls (fun n => n = ResidentRuntime.releasedBlockRecyclerName ∨
        ∃ h : Fir.Wasm.Function, h.name = n ∧ Settled h ∧ h.body ≠ [] ∧
          isHelper h.name = true ∧ Has after.functions [h]) t.body ∧
      (CallsRuntime (.inc 1 true) tf.body →
        ∃ incName k inc,
          φ (.call (.runtime (.inc 1 true))) = .call (.declaration incName) ∧
          Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction k 1 true = .ok inc ∧
          inc.name = incName ∧ Rooted after.functions inc) := by
  obtain ⟨tf, g, emit, mem, same, calls⟩ :=
    closureMatches_installs_take_recycling nonempty globs dsEq recycler cm
  have helperCalls : Calls (fun n => isHelper n = true) tf.body (· = .inc 1 true) :=
    calls.imp (fun n hn => by rw [hn]; exact isHelper_releasedBlockRecyclerName) _
  obtain ⟨m, prep, later⟩ := applySteps_append_ok
    (xs := [.constructors, .immediateNaturals, .partialApplications, .setters])
    (ys := [.increments, .releases, .tagSetters]) mid
  obtain ⟨f, here, same'⟩ := before_increments_take prep mem (by rw [same.body]; exact helperCalls)
  have both := same.trans same'
  rw [applySteps] at later
  obtain ⟨m', inc, rest⟩ := FirTalos.Linker.bind_ok later
  obtain ⟨φ, rewrite, declFixed, ⟨k, installed, sameK⟩, targets, incrementHit⟩ :=
    increment_take inc here (by rw [both.body]; exact calls) (before_increments_collect prep)
  rw [both.body] at targets
  let t := {tf with body := tf.body.map φ}
  obtain ⟨named, real, _⟩ := rewritten_take_shape emit rewrite
  have placed : Same t k := Same.trans
    (g := {f with body := f.body.map φ})
    ⟨both.name, both.params, both.results, both.locals, by simp only [t, both.body]⟩ sameK
  have settled : Settled t := by
    refine ⟨by change tf.name ≠ _; rw [named]; decide_names, ?_, noSelfTail_of_callsNe t t.body ?_⟩
    · refine Calls.imp ?_ _ targets
      rintro n (rfl | ⟨h, rooted, rfl, _⟩)
      · exact isHelper_releasedBlockRecyclerName
      · exact rooted.helper
    · refine Calls.imp ?_ _ targets
      change ∀ n, _ → n ≠ tf.name
      rw [named]
      rintro n (rfl | ⟨_, _, _, ne⟩)
      · decide_names
      · exact ne
  have stay := applySteps_stay rest
  obtain ⟨v, atV, sameV⟩ := stay k installed (placed.settled settled)
  refine ⟨tf, φ, emit, rewrite, declFixed ResidentAllocator.recycleName,
    named, settled, real, ?_, ?_, ?_⟩
  · intro h hh
    rw [List.mem_singleton.mp hh]
    exact ⟨v, atV, placed.trans sameV⟩
  refine Calls.imp ?_ _ targets
  rintro n (rfl | ⟨h, rooted, hn, _⟩)
  · exact .inl rfl
  obtain ⟨h', mem', same'⟩ := rooted.here
  obtain ⟨h'', mem'', more⟩ := stay h' mem' (same'.settled rooted.settled)
  exact .inr ⟨h, hn, rooted.settled, rooted.real, rooted.helper,
    by intro j hj; rw [List.mem_singleton.mp hj]; exact ⟨h'', mem'', same'.trans more⟩⟩
  · intro runtime
    have runtimeF : CallsRuntime (.inc 1 true) f.body := by
      rw [both.body]
      exact runtime
    obtain ⟨incName, incK, inc, rewritten, made, incNamed, rooted⟩ := incrementHit runtimeF
    obtain ⟨incBefore, incBeforeMem, incSameBefore⟩ := rooted.here
    obtain ⟨incOut, incMem, incSame⟩ :=
      stay incBefore incBeforeMem (incSameBefore.settled rooted.settled)
    have sameIncOut : Same inc incOut := incSameBefore.trans incSame
    have rootedOut : Rooted after.functions inc := by
      refine ⟨⟨incOut, incMem, sameIncOut⟩, rooted.settled, ?_, rooted.helper, rooted.real⟩
      exact (increment_silent made).imp
        (fun _ impossible => impossible.elim) _
    exact ⟨incName, incK, inc, rewritten, made, incNamed, rootedOut⟩

open FirTalos.Linker FirTalos.Binary.CompiledAbi
open Fir.Wasm.Emit.ResidentLinker (applyStepsPlanned)
open FirTalos.Binary.LowerStorage (lowerWithTailCalls_empty_storage)
open private applyStepsPlanned_preserves_data_and_init from FirTalos.Binary.BinaryPureBridge
open private availableClosedApp_split closure_plans prepare_preserves_hasClosureMatch
  match_is_application installFunctions_init_globals from FirTalos.Binary.HostedClosureStart
open private front_application from FirTalos.Binary.ClosureFront

mutual
private theorem runtime_calls_targets {op : RuntimeOp} {target : CallTarget}
    {φ : Instruction → Instruction} (rewrite : Rewriter φ)
    (call : φ (.call (.runtime op)) = .call target) :
    ∀ p : List Instruction, CallsRuntime op p → target ∈ FirTalos.Linker.targets (p.map φ)
  | [], h => by simp [CallsRuntime] at h
  | i :: is, h => by
      rw [CallsRuntime] at h
      rw [FirTalos.Linker.targets.eq_def, List.map_cons]
      rcases h with one | rest
      · exact List.mem_append_left _ (runtime_one_targets rewrite call i one)
      · exact List.mem_append_right _ (runtime_calls_targets rewrite call is rest)
  termination_by p => sizeOf p

private theorem runtime_one_targets {op : RuntimeOp} {target : CallTarget}
    {φ : Instruction → Instruction} (rewrite : Rewriter φ)
    (call : φ (.call (.runtime op)) = .call target) :
    ∀ i : Instruction, CallsRuntimeOne op i → target ∈ FirTalos.Linker.targetsOne (φ i)
  | i, h => by
      cases i
      case call t =>
        cases t with
        | declaration name => simp only [CallsRuntimeOne] at h
        | runtime candidate =>
            simp only [CallsRuntimeOne] at h
            subst candidate
            rw [call]
            simp [FirTalos.Linker.targetsOne]
      case block label body =>
        simp only [CallsRuntimeOne] at h
        rw [rewrite.block, FirTalos.Linker.targetsOne]
        exact runtime_calls_targets rewrite call body h
      case loop label body =>
        simp only [CallsRuntimeOne] at h
        rw [rewrite.loop, FirTalos.Linker.targetsOne]
        exact runtime_calls_targets rewrite call body h
      case ifElse yes no =>
        simp only [CallsRuntimeOne] at h
        rw [rewrite.ifElse, FirTalos.Linker.targetsOne, List.mem_append]
        rcases h with hy | hn
        · exact Or.inl (runtime_calls_targets rewrite call yes hy)
        · exact Or.inr (runtime_calls_targets rewrite call no hn)
      all_goals simp only [CallsRuntimeOne] at h ⊢
  termination_by i => sizeOf i
end

mutual
private theorem callsRuntime_regl {ρ : Nat → Nat} {op : RuntimeOp} :
    ∀ p : List Instruction,
      CallsRuntime op (FirTalos.Linker.regl ρ p) ↔ CallsRuntime op p
  | [] => by simp [FirTalos.Linker.regl, CallsRuntime]
  | i :: is => by
      simp only [FirTalos.Linker.regl, CallsRuntime]
      rw [callsRuntime_reglOne (ρ := ρ) (op := op) i,
        callsRuntime_regl (ρ := ρ) (op := op) is]
  termination_by p => sizeOf p

private theorem callsRuntime_reglOne {ρ : Nat → Nat} {op : RuntimeOp} :
    ∀ i : Instruction,
      CallsRuntimeOne op (FirTalos.Linker.reglOne ρ i) ↔ CallsRuntimeOne op i
  | i => by
      cases hI : i
      all_goals change CallsRuntimeOne op (FirTalos.Linker.reglOne ρ i) ↔
        CallsRuntimeOne op i
      all_goals subst i
      case call target =>
        cases hI
        simp [FirTalos.Linker.reglOne]
      case block label body =>
        cases hI
        simpa only [FirTalos.Linker.reglOne, CallsRuntimeOne] using
          (callsRuntime_regl (ρ := ρ) (op := op) body)
      case loop label body =>
        cases hI
        simpa only [FirTalos.Linker.reglOne, CallsRuntimeOne] using
          (callsRuntime_regl (ρ := ρ) (op := op) body)
      case ifElse yes no =>
        cases hI
        simp only [FirTalos.Linker.reglOne, CallsRuntimeOne]
        apply Iff.intro
        · intro h
          rcases h with hy | hn
          · exact Or.inl ((callsRuntime_regl (ρ := ρ) (op := op) yes).mp hy)
          · exact Or.inr ((callsRuntime_regl (ρ := ρ) (op := op) no).mp hn)
        · intro h
          rcases h with hy | hn
          · have hy' := (callsRuntime_regl (ρ := ρ) (op := op) yes).mpr hy
            exact Or.inl hy'
          · have hn' := (callsRuntime_regl (ρ := ρ) (op := op) no).mpr hn
            exact Or.inr hn'
      all_goals cases hI
      all_goals simp [FirTalos.Linker.reglOne, CallsRuntimeOne]
  termination_by i => sizeOf i
end

private theorem declarationName_of_callIndex {m : Fir.Wasm.Module} {name : Name} {idx : Nat}
    (closed : m.imports = #[])
    (called : FirTalos.callIndex? m (.declaration name) = some idx) :
    ∃ f ∈ m.functions, f.name = name := by
  have noImport : FirTalos.findImportTarget? m (.declaration name) = none := by
    unfold FirTalos.findImportTarget?
    rw [closed]
    simp
  change (FirTalos.findImportTarget? m (.declaration name) <|>
    FirTalos.findFunctionTarget? m name) = some idx at called
  rw [noImport] at called
  have found : m.functions.findIdx? (·.name == name) = some idx := by
    simpa [FirTalos.findFunctionTarget?, closed] using called
  obtain ⟨lt, nameEq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  exact ⟨m.functions[idx], Array.getElem_mem lt, eq_of_beq nameEq⟩

/-- Recover the take helper from the real plan, following its calls through
the increment pass and its global operands through pruning. -/
private theorem compiled_take_helper {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {fn : Name} {arity fixed : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (mem : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations)
    (survives : ∃ g ∈ art.linked.functions, g.name = takeClosureApplicationName) :
    ∃ tf φ g,
      takeClosureApplicationFunction art.linked.closureDescriptors
        (ClosureApplicationGlobals.mk (art.linked.cacheGlobalCount + 1)
          (art.linked.cacheGlobalCount + 2)) true = .ok tf ∧
      Rewriter φ ∧
      φ (.call (.declaration ResidentAllocator.recycleName)) =
        .call (.declaration ResidentAllocator.recycleName) ∧
      g ∈ art.linked.functions ∧ Same {tf with body := tf.body.map φ} g ∧
      (CallsRuntime (.inc 1 true) tf.body →
        ∃ incName k inc,
          φ (.call (.runtime (.inc 1 true))) = .call (.declaration incName) ∧
          inc.name = incName ∧
          Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction k 1 true = .ok inc ∧
          ((∃ h ∈ art.linked.functions, h.name = incName) →
            ∃ e ∈ art.linked.functions, Same inc e)) := by
  obtain ⟨d, link⟩ := compiled_link compiled
  unfold ResidentPanicReport.link at link
  obtain ⟨⟨p, report⟩, install, link⟩ := bind_ok link
  dsimp only at link
  obtain ⟨l, linked, link⟩ := bind_ok link
  obtain ⟨out, reserve, link⟩ := bind_ok link
  cases link
  have linked : ResidentLinker.linkModule (artifactFrontPolicy art entries) p = .ok l :=
    mapError_ok linked
  obtain ⟨s, x, front, steps, ending⟩ := linkModule_runs rfl linked
  obtain ⟨op, used, matcher⟩ := prepare_preserves_hasClosureMatch
    (m := art.source) ⟨_, mem, rfl⟩
  obtain ⟨_, _, ops, checked⟩ := installFunctions_init_globals install
  have present := front_application checked (ops op used) (match_is_application matcher) front
  have gs := (front_rest front).2.trans ((install_rest install).2.trans
    ((FirTalos.Binary.BinaryPureBridge.prepare_preserves_metadata art.source).2.1.trans
      (lowerWithTailCalls_empty_storage (compileBinaryArtifact_source compiled)).2.1))
  obtain ⟨ρ, moves, places⟩ := last_places ending
  have ends : Ends x art.linked d ρ := ⟨l, reserve, linkModule_valid rfl linked, moves, places⟩
  obtain ⟨_, reserved⟩ := reserveRange_reserved reserve
  have ds : art.linked.closureDescriptors = s.closureDescriptors := by
    have bounds : (ResidentPanicReport.installBounds d l).closureDescriptors =
        l.closureDescriptors := by
      unfold ResidentPanicReport.installBounds
      dsimp only
      split <;> rfl
    have pruned : l.closureDescriptors = x.closureDescriptors := by
      rcases ending with eq | ⟨_, pr⟩
      · rw [eq]
      · exact congrArg Prod.snd (FirTalos.Binary.ClosureTables.prune pr)
    exact (congrArg Fir.Wasm.Module.closureDescriptors reserved.rest).trans
      (bounds.trans (pruned.trans (congrArg Prod.snd
        (FirTalos.Binary.ClosureTables.plannedSteps _ _ #[] s x steps))))
  have shift (k : Nat) : ρ (s.cacheGlobalCount + k) = art.linked.cacheGlobalCount + k := by
    have old : x.cacheGlobalCount = s.cacheGlobalCount := by
      unfold Fir.Wasm.Module.cacheGlobalCount
      rw [(applyStepsPlanned_preserves_data_and_init _ _ #[] steps).2]
    have new : art.linked.cacheGlobalCount = l.cacheGlobalCount := by
      unfold Fir.Wasm.Module.cacheGlobalCount
      rw [(congrArg Fir.Wasm.Module.initializers reserved.rest).trans (bounds_rest d l).1]
    rw [places.runtime _ (by omega), new, old, Nat.add_sub_cancel_left]
  obtain ⟨pre, allowed, eq⟩ := availableClosedApp_split (BinaryNames.prepare art.source)
  change applyStepsPlanned s.functions.size (ResidentLinker.availableCommonSteps
    (BinaryNames.prepare art.source) ++ ResidentLinker.closedApplicationFamilySteps).toList #[] s = .ok x at steps
  rw [eq] at steps
  obtain ⟨m, n, z, first, cache, last, tail⟩ := closure_plans allowed steps
  rcases persistentPlan _ s m first with ⟨nil, _⟩ | ⟨after, _, run⟩
  · simp at nil
  obtain ⟨before, middle, nonempty, globs, tables, recycler, cm, mid⟩ :=
    closure_probe_match (pre := pre) (after := after) gs ⟨_, present, matcher⟩ allowed
      (by simpa using run.steps)
  have recyclerName : ∃ f ∈ before.functions, f.name = ResidentAllocator.recycleName := by
    obtain ⟨f, hf, same⟩ := recycler _ (List.mem_singleton_self _)
    exact ⟨f, hf, same.name.trans (by rfl)⟩
  obtain ⟨tf, φ, emit, rewrite, incrementFixed, name, settled, real, has, calls,
      incrementHit⟩ :=
    rewritten_take nonempty globs (tables.trans ds.symm) recyclerName cm mid
  rw [tail] at ends
  obtain ⟨g, found, moved⟩ :=
    transfer_take first run cache last ends name settled real has calls survives
  have remap := takeClosureApplicationFunction_regl_ok ρ emit
  rw [shift, shift] at remap
  obtain ⟨ψ, valid, commutes⟩ := rewrite.regl ρ
  have recyclerFixed : ψ (.call (.declaration ResidentAllocator.recycleName)) =
      .call (.declaration ResidentAllocator.recycleName) := by
    have singleton := commutes [.call (.declaration ResidentAllocator.recycleName)]
    have singletonFixed : .call (.declaration ResidentAllocator.recycleName) =
        ψ (.call (.declaration ResidentAllocator.recycleName)) := by
      simpa [incrementFixed, FirTalos.Linker.regl, FirTalos.Linker.reglOne] using singleton
    exact singletonFixed.symm
  have incrementResult : CallsRuntime (.inc 1 true) (FirTalos.Linker.regl ρ tf.body) →
      ∃ incName incK inc,
        ψ (.call (.runtime (.inc 1 true))) = .call (.declaration incName) ∧
        inc.name = incName ∧
        Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction incK 1 true = .ok inc ∧
        ((∃ h ∈ art.linked.functions, h.name = incName) →
          ∃ e ∈ art.linked.functions, Same inc e) := by
    intro callInc
    have callIncBefore : CallsRuntime (.inc 1 true) tf.body :=
      (callsRuntime_regl (ρ := ρ) (op := .inc 1 true) tf.body).mp callInc
    obtain ⟨incName, incK, inc, rewritten, made, incNamed, rooted⟩ := incrementHit callIncBefore
    have rewrittenFinal : ψ (.call (.runtime (.inc 1 true))) =
        .call (.declaration incName) := by
      have singleton := commutes [.call (.runtime (.inc 1 true))]
      have singletonFixed : .call (.declaration incName) =
          ψ (.call (.runtime (.inc 1 true))) := by
        simpa [rewritten, FirTalos.Linker.regl, FirTalos.Linker.reglOne] using singleton
      exact singletonFixed.symm
    have transferInc : (∃ h ∈ art.linked.functions, h.name = incName) →
        ∃ e ∈ art.linked.functions, Same inc e := by
      intro survivesInc
      obtain ⟨g, gmem, gname⟩ := survivesInc
      have survives : ∃ h ∈ art.linked.functions, h.name = inc.name :=
        ⟨g, gmem, gname.trans incNamed.symm⟩
      have inPlan : Has after.functions [inc] := by
        intro h hh
        have eq := List.mem_singleton.mp hh
        subst h
        exact rooted.here
      obtain ⟨e, emem, sameInc⟩ :=
        transfer_take_increment first run cache last ends made inPlan survives
      exact ⟨e, emem, sameInc⟩
    exact ⟨incName, incK, inc, rewrittenFinal, incNamed, made, transferInc⟩
  have sameOut : Same {tf with body := (FirTalos.Linker.regl ρ tf.body).map ψ} g :=
    ⟨moved.name, moved.params, moved.results, moved.locals,
      moved.body.trans (commutes tf.body)⟩
  exact ⟨_, ψ, g, remap, valid, recyclerFixed, found, sameOut, incrementResult⟩

/-- An adapted match calls the take function emitted with allocator recycling.
Its increment rewrite preserves calls to the allocator recycler. -/
theorem compiled_match_take_row_recycling {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {fn : Name} {arity fixed : Nat} {f : Function} {wf : Wasm.Function}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (mem : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations)
    (emit : closureMatchFunction art.source.closureDispatch true
      (.closureMatches fn arity fixed) = .ok f)
    (adapt : FirTalos.function art.linked f = .ok wf) :
    ∃ idx tf φ w,
      FirTalos.callIndex? art.linked (.declaration takeClosureApplicationName) = some idx ∧
      takeClosureApplicationFunction art.source.closureDescriptors
        (ClosureApplicationGlobals.mk (art.linked.cacheGlobalCount + 1)
          (art.linked.cacheGlobalCount + 2)) true = .ok tf ∧
      Rewriter φ ∧
      φ (.call (.declaration ResidentAllocator.recycleName)) =
        .call (.declaration ResidentAllocator.recycleName) ∧
      FirTalos.function art.linked {tf with body := tf.body.map φ} = .ok w ∧
      (translated art.linked rows).funcs[idx]? = some w := by
  obtain ⟨_, k, _, _, _, _, atK, _⟩ := closureMatchLinked_adapted emit adapt
  obtain ⟨i, lt, name, _⟩ := FirTalos.Linker.defined_target atK (by simp [d.closed])
  obtain ⟨tf, φ, g, take, rewrite, recyclerFixed, found, same, _increment⟩ :=
    compiled_take_helper compiled mem ⟨_, Array.getElem_mem lt, (CallTarget.declaration.inj name).symm⟩
  obtain ⟨named, _, terminal⟩ := rewritten_take_shape take rewrite
  obtain ⟨idx, w, atIdx, adapted, row⟩ :=
    callIndex_of_mem_valid_closed d.valid d.closed d.translated found
  rw [show g.name = takeClosureApplicationName from same.name.trans named] at atIdx
  rw [(FirTalos.Binary.ClosureTables.compiled compiled).1] at take
  exact ⟨idx, tf, φ, w, atIdx, take, rewrite, recyclerFixed,
    function_of_same_terminal_nil d.valid found same adapted terminal, row⟩

/-- A closure take row also carries the exact resident increment helper for
each persistent capture increment it calls. -/
theorem compiled_match_take_row_increments {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {fn : Name} {arity fixed : Nat} {f : Function} {wf : Wasm.Function}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (mem : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations)
    (emit : closureMatchFunction art.source.closureDispatch true
      (.closureMatches fn arity fixed) = .ok f)
    (adapt : FirTalos.function art.linked f = .ok wf) :
    ∃ idx tf φ w,
      FirTalos.callIndex? art.linked (.declaration takeClosureApplicationName) = some idx ∧
      takeClosureApplicationFunction art.source.closureDescriptors
        (ClosureApplicationGlobals.mk (art.linked.cacheGlobalCount + 1)
          (art.linked.cacheGlobalCount + 2)) true = .ok tf ∧
      Rewriter φ ∧
      φ (.call (.declaration ResidentAllocator.recycleName)) =
        .call (.declaration ResidentAllocator.recycleName) ∧
      FirTalos.function art.linked {tf with body := tf.body.map φ} = .ok w ∧
      (translated art.linked rows).funcs[idx]? = some w ∧
      (CallsRuntime (.inc 1 true) tf.body →
        ∃ incName incIdx k inc e incW,
          φ (.call (.runtime (.inc 1 true))) = .call (.declaration incName) ∧
          FirTalos.callIndex? art.linked (.declaration incName) = some incIdx ∧
          Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction k 1 true = .ok inc ∧
          Same inc e ∧ FirTalos.function art.linked e = .ok incW ∧
          (translated art.linked rows).funcs[incIdx]? = some incW) := by
  obtain ⟨_, k, _, _, _, _, atK, _⟩ := closureMatchLinked_adapted emit adapt
  obtain ⟨i, lt, name, _⟩ := FirTalos.Linker.defined_target atK (by simp [d.closed])
  obtain ⟨tf, φ, g, take, rewrite, recyclerFixed, found, same, increment⟩ :=
    compiled_take_helper compiled mem
      ⟨_, Array.getElem_mem lt, (CallTarget.declaration.inj name).symm⟩
  obtain ⟨named, _, terminal⟩ := rewritten_take_shape take rewrite
  obtain ⟨idx, w, atIdx, adaptedTake, row⟩ :=
    callIndex_of_mem_valid_closed d.valid d.closed d.translated found
  rw [show g.name = takeClosureApplicationName from same.name.trans named] at atIdx
  rw [(FirTalos.Binary.ClosureTables.compiled compiled).1] at take
  have incrementRow : CallsRuntime (.inc 1 true) tf.body →
      ∃ incName incIdx k inc e incW,
        φ (.call (.runtime (.inc 1 true))) = .call (.declaration incName) ∧
        FirTalos.callIndex? art.linked (.declaration incName) = some incIdx ∧
        Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction k 1 true = .ok inc ∧
        Same inc e ∧ FirTalos.function art.linked e = .ok incW ∧
        (translated art.linked rows).funcs[incIdx]? = some incW := by
    intro callInc
    obtain ⟨incName, incK, inc, rewritten, incNamed, made, transferInc⟩ := increment callInc
    have inst := FirTalos.Correctness.function_preserves_body adaptedTake
    obtain ⟨body, bodyAdapted, _⟩ := inst
    have callsTarget := runtime_calls_targets rewrite rewritten tf.body callInc
    have bodySame : g.body = tf.body.map φ := same.body
    rw [← bodySame] at callsTarget
    obtain ⟨_, atInc⟩ := FirTalos.Linker.targets_found g.body [] body bodyAdapted
      (.declaration incName) callsTarget
    obtain ⟨incDecl, incDeclMem, incDeclName⟩ := declarationName_of_callIndex d.closed atInc
    have survivesInc : ∃ h ∈ art.linked.functions, h.name = incName :=
      ⟨incDecl, incDeclMem, incDeclName⟩
    obtain ⟨e, emem, sameInc⟩ := transferInc survivesInc
    obtain ⟨incIdx, incW, atInc, adaptedInc, rowInc⟩ :=
      callIndex_of_mem_valid_closed d.valid d.closed d.translated emem
    rw [sameInc.name.trans incNamed] at atInc
    exact ⟨incName, incIdx, incK, inc, e, incW, rewritten, atInc, made,
      sameInc, adaptedInc, rowInc⟩
  exact ⟨idx, tf, φ, w, atIdx, take, rewrite, recyclerFixed,
    function_of_same_terminal_nil d.valid found same adaptedTake terminal, row, incrementRow⟩

/-- Compatibility form for callers that allow either take mode. -/
theorem compiled_match_take_row_cached {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {fn : Name} {arity fixed : Nat} {f : Function} {wf : Wasm.Function}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (mem : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations)
    (emit : closureMatchFunction art.source.closureDispatch true
      (.closureMatches fn arity fixed) = .ok f)
    (adapt : FirTalos.function art.linked f = .ok wf) :
    ∃ idx recycle tf φ w,
      FirTalos.callIndex? art.linked (.declaration takeClosureApplicationName) = some idx ∧
      takeClosureApplicationFunction art.source.closureDescriptors
        (ClosureApplicationGlobals.mk (art.linked.cacheGlobalCount + 1)
          (art.linked.cacheGlobalCount + 2)) recycle = .ok tf ∧
      Rewriter φ ∧ FirTalos.function art.linked {tf with body := tf.body.map φ} = .ok w ∧
      (translated art.linked rows).funcs[idx]? = some w := by
  obtain ⟨idx, tf, φ, w, atIdx, take, rewrite, _recyclerFixed, adapted, row⟩ :=
    compiled_match_take_row_recycling compiled d mem emit adapt
  exact ⟨idx, true, tf, φ, w, atIdx, take, rewrite, adapted, row⟩

theorem compiled_match_take_row {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {fn : Name} {arity fixed : Nat} {f : Function} {wf : Wasm.Function}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (empty : art.source.initializers = #[])
    (d : Decoded art.linked art.bytes rows decoded)
    (mem : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations)
    (emit : closureMatchFunction art.source.closureDispatch true
      (.closureMatches fn arity fixed) = .ok f)
    (adapt : FirTalos.function art.linked f = .ok wf) :
    ∃ idx recycle tf φ w,
      FirTalos.callIndex? art.linked (.declaration takeClosureApplicationName) = some idx ∧
      takeClosureApplicationFunction art.source.closureDescriptors
        (ClosureApplicationGlobals.mk 1 2) recycle = .ok tf ∧
      Rewriter φ ∧ FirTalos.function art.linked {tf with body := tf.body.map φ} = .ok w ∧
      (translated art.linked rows).funcs[idx]? = some w := by
  have noCache := (compiled_cacheFree_globals_shape compiled empty).1
  simpa only [Fir.Wasm.Module.cacheGlobalCount, noCache, Array.size_empty, Nat.mul_zero,
    Nat.zero_add] using compiled_match_take_row_cached compiled d mem emit adapt

open Wasm Fir.Compiler Fir.Compiler.Primitives Fir.Compiler.Coverage
open Fir.Wasm.Concrete.SpecHeap hiding offset
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.BinaryPureBridge FirTalos.Binary.Endless FirTalos.Linker
open FirTalos.Binary.CompiledAbi
open private list_mapM_getElem? from FirTalos.HostedBackend

/-- At binary entry the compiled layout provides both the idle globals and
the linked ownership helper. A successful match still requires persistence. -/
theorem compiled_cacheFree_first_closureMatches_return
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {T : Table}
    {observe : ConcreteExternalEvent → Option Observed}
    {i arity fixed : Nat} {fn : Lean.Name}
    {f : Fir.Wasm.Function}
    {a₀ a' : Store Host} {args vs tail : List Value}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hCacheFree : art.source.initializers = #[])
    {entry : Lean.Name} {externals : ConcreteExternalImpl}
    (hosted : CompiledArtifact FirTalos.hostedBackend program entries entry)
    (op : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations)
    (d : Decoded art.linked art.bytes rows decoded)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (start : a₀ = initializeInstance hosted.artifact (binaryHostedInit art rows blocks init) externals)
    (hFAt : art.linked.functions[i]? = some f)
    (hEmitMatch : closureMatchFunction art.linked.closureDispatch true
      (.closureMatches (BinaryNames.reference art.source fn) arity fixed) = .ok f)
    (ran : (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      (closureMatchesFn fn arity fixed)).invoke a₀ args = .Return vs a')
    (persistentOnMatch : ∀ bits md,
      args = [.i32 bits] → vs = [.i32 1] →
      readClosureMetadata a₀.host.runtime.heap a₀.host.closureDispatch
        a₀.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true) :
    HeapStart art.linked 0 ∧
    TerminatesWith {} (translated art.linked rows) i
      (binaryInitialStore (translated art.linked rows) [] init) (args.reverse ++ tail)
      (fun b' out => out = vs ++ tail ∧
        HostedStoreRel (translated art.linked rows) T (linkedReportFinish art.linked) 0
          init.world art.source.closureDispatch art.source.closureDescriptors
          (ReportImage (translated art.linked rows) observe) a' b') := by
  obtain ⟨_, _, _, hStart0, hKUnique, _⟩ := compiled_cacheFree_globals_shape ok hCacheFree
  obtain ⟨hEmptyGlobals, k, hStartK, hRelK⟩ :=
    compiled_closure_entry (T := T) (observe := observe) ok hosted hCacheFree d related start
  have hHasCM : HasClosureMatchOp art.source := ⟨_, op, rfl⟩
  have hk0 : k = 0 := hKUnique k hStartK
  subst hk0
  obtain ⟨hNodup, matchEq⟩ := compiled_match_emission ok d op
  rw [matchEq] at hEmitMatch
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  obtain ⟨wf, hRowI, hAdaptF⟩ := list_mapM_getElem? d.translated
    (index := i) (x := f) (by simpa using hFAt)
  have hIdle := compiled_cacheFree_closureGlobalsIdle (T := T)
    ok hCacheFree hHasCM d hStartK related hEmptyGlobals
  obtain ⟨takeIdx, recycle, tfSym, φ, tfWasm, hTakeIdx, hEmitTake12, rewrite,
      hAdaptTake, hRowTake⟩ := compiled_match_take_row ok hCacheFree d op hEmitMatch hAdaptF
  exact ⟨hStart0, closureMatches_hostedStoreRel_mismatch_or_persistent_return_rewritten
    (n := translated art.linked rows) (T := T)
    (start := linkedReportFinish art.linked) (g := 0) (world0 := init.world)
    (objGlobal := 1) (remGlobal := 2) (i := i) (takeIdx := takeIdx) (tail := tail)
    hNodup hClosed hEmitMatch hAdaptF hTakeIdx hEmitTake12 rewrite hAdaptTake
    (by simpa [translated] using hRowI) hRowTake
    hRelK (closureJustified_of_strict_return ran) hIdle ran persistentOnMatch⟩

/-- Lift the actual return flag to a walk at the initial store, with
the remaining code and frames supplied by the caller. -/
theorem compiled_cacheFree_first_closureMatches_walk
    {V : Type} {m : Wasm.Module} {env : HostEnv Host}
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {T : Table}
    {observe : ConcreteExternalEvent → Option Observed}
    {view : Store Unit → V} {z : Shape}
    {callK i arity fixed fuel : Nat}
    {fn : Lean.Name} {imp : ImportDecl}
    {f : Fir.Wasm.Function}
    {a₀ a' : Store Host} {s s' t : Locals}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hCacheFree : art.source.initializers = #[])
    {entry : Lean.Name} {externals : ConcreteExternalImpl}
    (hosted : CompiledArtifact FirTalos.hostedBackend program entries entry)
    (op : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations)
    (d : Decoded art.linked art.bytes rows decoded)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (start : a₀ = initializeInstance hosted.artifact (binaryHostedInit art rows blocks init) externals)
    (hFAt : art.linked.functions[i]? = some f)
    (hEmitMatch : closureMatchFunction art.linked.closureDispatch true
      (.closureMatches (BinaryNames.reference art.source fn) arity fixed) = .ok f)
    (imported : m.imports[callK]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[callK]? = some (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      (closureMatchesFn fn arity fixed)))
    (more : More z s t)
    (done : execOne fuel m a₀ s (.call callK) env = .Fallthrough a' s')
    (persistentOnMatch : ∀ bits md,
      (s.values.take imp.params.length).reverse = [.i32 bits] →
      s'.values = .i32 1 :: s.values.drop imp.params.length →
      readClosureMetadata a₀.host.runtime.heap a₀.host.closureDispatch
        a₀.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true) :
    HeapStart art.linked 0 ∧
    ∃ b' t',
      HostedStoreRel (translated art.linked rows) T (linkedReportFinish art.linked) 0
        init.world art.source.closureDispatch art.source.closureDescriptors
        (ReportImage (translated art.linked rows) observe) a' b' ∧
      More z s' t' ∧
      ∀ rest frames,
        Walk (translated art.linked rows) (Quiet view (callDepth frames) b')
          (Quiet view (callDepth frames) (binaryInitialStore (translated art.linked rows) [] init))
          ⟨binaryInitialStore (translated art.linked rows) [] init, .running t ([.call i] ++ rest), frames⟩
          ⟨b', .running t' rest, frames⟩ := by
  refine ⟨(compiled_cacheFree_globals_shape ok hCacheFree).2.2.2.1, ?_⟩
  refine closureMatches_walk_of_return (by simp [translated, d.closed])
    (translated_emitted d) imported resultsLen host more done ?_
  intro vs values invoked
  refine (compiled_cacheFree_first_closureMatches_return (T := T) (observe := observe)
    (tail := s.values.drop imp.params.length) ok hCacheFree hosted op d related start hFAt
    hEmitMatch invoked ?_).2
  intro bits md args hit read
  exact persistentOnMatch bits md args (by rw [values, hit]; rfl) read

end FirTalos.Linking
