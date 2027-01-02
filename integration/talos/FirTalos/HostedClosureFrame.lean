module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedCallFrames
public import FirTalos.HostedClosureUnder
public import FirTalos.HostedGeneralClosureBuild
import all FirTalos.HostedClosureUnder
import all FirTalos.HostedReturn
import all FirTalos.HostedEntry
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedGeneralSimulation

/-!
# Returning from a closure call in the general simulation

The callee of an exact application returns into a row of the dispatch chain.
The row stores the result, the enclosing tests end, and the code after the
chain loads the result and stores it again. Then the caller goes on exactly as
after a direct call.

`ClosureFrame` relates the source frame of the let to these target frames, for
any number of enclosing tests. `general_step_closure_return` is the step of
the simulation at a return into such a frame.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Fir.Compiler.Primitives (MemRel)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open private unwind_under_labels reload_result_local from FirTalos.HostedClosureUnder
open private return_adapted from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn
open private bind_success from FirTalos.HostedEntry
open private NoFail noFail_pure noFail_bind noFail_need noFail_checkedValue from FirTalos.HostedBalancedRC
open private binderNamesUnique_let_step progress_of_runCode_or_fault return_frame_progress_or_fault
  from FirTalos.HostedGeneralSimulation

variable {mod : Spec.Module} {entry : Name} {art : HostedArtifact} {tables : ClosureTables}
  {hosts : FirTalos.Concrete.ResolvedHosts} {services : HostServices} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
  {budgetGuard : Prop} {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
  {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}

/-- From the end of a row to the code after the let. -/
theorem leave_rows {module : Wasm.Module} {env : Wasm.HostEnv Host} {cache : CacheProjection}
    {trap : Nat → Wasm.Store Host → HostedOutcome} {start : StructuredWasmState Host} {store : Wasm.Store Host}
    {ls : Wasm.Locals} {dest depth time : Nat} {v : Wasm.Value} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} (assigned : ls.get dest = some v) (empty : ls.values = [])
    (atEnd : atTime (returnMachine cache trap module env) start time = .inr ⟨store, .running ls [],
      List.replicate depth (.label 0 [] []) ++ (.label 0 [] (.localGet dest :: .localSet dest :: rest) :: frames)⟩) :
    atTime (returnMachine cache trap module env) start (time + depth + 3) = .inr ⟨store, .running ls rest, frames⟩ := by
  have after := unwind_under_labels hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) trap) module env empty
    (show atTime (returnMachine cache trap module env) start time = .inr ⟨store, .running ls [],
      List.replicate depth (.label 0 [] []) ++ [.label 0 [] (.localGet dest :: .localSet dest :: rest)] ++ frames⟩ by
        simpa using atEnd)
  exact reload_result_local hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) trap) module env rfl rfl assigned empty after

/-- **Returning from a closure call.** The step pops the frame and binds the result, at every
number of tests around the row, or the source faults. -/
theorem general_step_closure_return {base : List Spec.Location} {g : Nat → Spec.Cut .bits32} {clo lax : Bool}
    (preserved : Spec.Preserved mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) base g clo lax)
    (customFrameMono : ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse)
    {x : FVarId} (hBody : st.body = .return x)
    (frame : ClosureFrame mod art caches closureCands (GeneralFrameStackRel mod art caches closureCands CustomFrame)
      st.sFrames st.restWasm st.am st.retKind) : Nonempty (GeneralStepOutcome st) := by
  rcases st with ⟨n, time, decl, declBody, fn, labels, joinsCtx, checkLabels, curFlow,
    sc, body, sFrames, rt, am, store, ls, code, prog, outer, curLabels, restWasm,
    resTy, retKind, declMem, declCode, lowered, results, bodySub, checkCode, declTy, resEq, retSound,
    compiled, emitted, validated, nodup, image, emptyStack, kindSound, hygiene,
    labelStack, stackRel, sourceAt, traceRel, worldEq, hiddenWorld, cachesRel, cacheLayout,
    genuineLift, amExt, heapRel, descriptors, ready, idle, dispatch, chargeKeep, targetAt⟩
  dsimp only at hBody frame
  subst body
  have hFixed : Spec.RC.ReturnFixed sc x :=
    preserved.represented n _ sourceAt
  have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.return x), sFrames, rt⟩ = .inr next) ∨
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong rt.trace) := by
    apply progress_of_runCode_or_fault sourceAt
    dsimp only [Spec.runCode]
    refine noFail_bind (noFail_need _) fun v => ?_
    cases sc.result with
    | none => exact noFail_pure _
    | some t => exact noFail_bind (noFail_checkedValue v t) fun _ => noFail_pure _
  rcases hProg with ⟨next, hStep⟩ | hFault
  case inr => exact ⟨.sourceFault (n + 1) rt.trace hFault rfl .here⟩
  obtain ⟨v, hGet, hVMatches, hNextEq⟩ : ∃ v, sc.get x = .ok v ∧ v.matchesType resTy = true ∧
      next = ⟨.ret v, sFrames, rt⟩ := by
    have hRun : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code sc (.return x), sFrames, rt⟩ = .ok (.inr next) := by
      unfold Spec.step at hStep; split at hStep <;> cases hStep; assumption
    simp only [Spec.advance, Spec.runCode] at hRun
    obtain ⟨_, hRun, hDone⟩ := bind_success hRun; cases hDone
    obtain ⟨v, hGet, hRun⟩ := bind_success hRun
    rw [resEq] at hRun
    obtain ⟨w, hCheck, hNext⟩ := bind_success hRun
    have same : w = v := hFixed resTy v w resEq hGet hCheck
    subst w
    cases hNext
    exact ⟨v, hGet, Spec.RC.HasType.matches hCheck, rfl⟩
  obtain ⟨c, hLocC, hValRel⟩ := image.reads trivial hGet
  obtain ⟨xIdx, hXSlot, hXPhys⟩ := image.physical hLocC
  have hCodeRet : code = [.localGet x, .ret] := return_compiled compiled
  have hProgRet : prog = [.localGet xIdx, .ret] := return_adapted (hCodeRet ▸ emitted) hXSlot
  have hAtRet1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) = .inr ⟨.ret v, sFrames, rt⟩ := by
    rw [Spec.atTime, sourceAt]; dsimp only; rw [hStep, hNextEq]
  cases frame with
  | @exact callerSc y letTy tail callerLs dest rest inner amSaved _ _ callerKind sRest wRest depth caller amSavedExt
      tailStack =>
    obtain ⟨caller⟩ := caller
    rcases return_frame_progress_or_fault hAtRet1 caller.kept with ⟨_, hStepPop⟩ | hFaultPop
    case inr => exact ⟨.sourceFault (n + 2) rt.trace hFaultPop rfl (.other hAtRet1 trivial)⟩
    have hAtRet2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 2) =
        .inr ⟨.code (Spec.boundScope callerSc y v) tail, sRest, rt⟩ := by
      rw [Spec.atTime, hAtRet1]; exact hStepPop oracle
    have hTargetAt := targetAt
    rw [hProgRet] at hTargetAt
    obtain ⟨callerOut, ⟨callerImage⟩, callerEmpty, atRow⟩ :=
      directCall_return_frame (c := c) labelStack.allLabels hTargetAt hXPhys emptyStack amSavedExt hValRel
        caller.slot caller.image
    have bound : (Spec.boundScope callerSc y v).get y = .ok v := by
      simp [Spec.boundScope, Spec.Scope.get, Spec.need]
    obtain ⟨c', hLocY, _⟩ := callerImage.reads trivial bound
    obtain ⟨yIdx, hYSlot, hYPhys⟩ := callerImage.physical hLocY
    cases hYSlot.symm.trans caller.slot
    have hTargetNext := leave_rows hYPhys callerEmpty atRow
    rw [caller.restEq] at hTargetNext
    have hValKy : ∀ k', findLocalKind? (caller.fn.params.toList ++ caller.fn.locals.toList) y = some k' →
        ValueMatchesKind k' v := by
      intro k' hk'; rw [caller.slotKind] at hk'; cases hk'
      exact retSound caller.ky v caller.compat hVMatches
    obtain ⟨hFreshY, hNextHyg⟩ := binderNamesUnique_let_step caller.hygiene
    have hEnvExtY : EnvExtends callerSc.env (Spec.boundScope callerSc y v).env :=
      EnvExtends.cons_fresh fun p hp => hFreshY p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact ⟨.next
      { n := n + 2
        time := time + curLabels.length + 4 + depth + 3
        decl := caller.decl, declBody := caller.body, fn := caller.fn
        labels := caller.labels, joinsCtx := caller.joinsCtx
        checkLabels := caller.checkLabels, curFlow := caller.flow
        sc := Spec.boundScope callerSc y v, body := tail, sFrames := sRest, rt := rt
        am := am, store := store, ls := callerOut
        code := caller.code, prog := caller.prog, outer := caller.outer
        curLabels := inner, restWasm := wRest
        resTy := caller.resTy, retKind := callerKind
        declMem := caller.mem, declCode := caller.isCode, lowered := caller.lowered, results := caller.results
        bodySub := caller.tailSub, checkCode := caller.check
        declTy := caller.declTy, resEq := caller.resEq, retSound := caller.retSound
        compiled := caller.compiled, emitted := caller.emitted, validated := caller.validated, nodup := caller.nodup
        image := callerImage, emptyStack := callerEmpty
        kindSound := KindSound.bind caller.kindSound hValKy
        hygiene := by simpa [Spec.boundScope] using hNextHyg
        labelStack := caller.labelStack.extendEnv hEnvExtY
        stackRel := tailStack.mono customFrameMono amSavedExt
        sourceAt := hAtRet2
        traceRel := traceRel, worldEq := worldEq, hiddenWorld := hiddenWorld
        cachesRel := cachesRel, cacheLayout := cacheLayout, genuineLift := genuineLift
        amExt := amExt, heapRel := heapRel
        descriptors := descriptors, ready := ready, idle := idle, dispatch := dispatch
        chargeKeep := chargeKeep, targetAt := hTargetNext }
      (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩

end FirTalos.HostedSteps
