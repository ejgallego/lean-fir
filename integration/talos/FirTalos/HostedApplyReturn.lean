module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedApplyFrame
import all FirTalos.HostedEntry
import all FirTalos.HostedReturn
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedGeneralSimulation

/-!
# The result of an application reaches the site

`Around` collects the facts of the simulation that do not depend on the code
that runs. `finish_result` starts where the source has the result of an
application and the target has returned it into the frames `ResultFrame`. The
rows of the apply functions forward the result, and the let of the site binds
it.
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
open FirTalos.HostedSteps (PersistentPreserved)
open private bind_success from FirTalos.HostedEntry
open private return_adapted from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn
open private noFail_pure noFail_bind noFail_need noFail_checkedValue from FirTalos.HostedBalancedRC
open private binderNamesUnique_let_step return_frame_progress_or_fault progress_of_runCode_or_fault from FirTalos.HostedGeneralSimulation

variable {mod : Spec.Module} {entry : Name} {art : HostedArtifact} {tables : ClosureTables}
  {hosts : FirTalos.Concrete.ResolvedHosts} {services : HostServices} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
  {budgetGuard : Prop} {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
  {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}

/-- The facts of `SimStateRel` about the runtime of the source and the store of the target. -/
structure Around (mod : Spec.Module) (art : HostedArtifact) (tables : ClosureTables) (services : HostServices)
    (oracle : Spec.ExternalOracle .bits32) (tgt : TargetOracle) (budgetGuard : Prop) (input : SourceInput)
    (init : TargetInit) (am0 : AddrMap) (reuse : FirTalos.Concrete.Hosting) (rt : Spec.Runtime .bits32)
    (am : AddrMap) (store : Wasm.Store Host) : Prop where
  traceRel : TraceRel Eq (store.host.runtime.trace.filterMap (services.observe tgt))
    (publicObservedTrace mod rt.trace)
  worldEq : store.host.runtime.world = rt.world
  hiddenWorld : ∀ (i : Nat), i ≤ store.host.runtime.trace.size →
    (∀ j, i ≤ j → (hj : j < store.host.runtime.trace.size) →
      services.observe tgt store.host.runtime.trace[j] = none) →
    (match i with
     | 0 => init.world
     | k + 1 =>
       match store.host.runtime.trace[k]? with
       | some e => e.worldAfter
       | none => init.world) = store.host.runtime.world
  cachesRel : InstanceImage art init am rt.globals store
  genuineLift : ∀ {h' : Spec.Heap .bits32}, GenuineCaches mod oracle input.rt →
    PersistentPreserved rt.heap h' → GenuineCaches mod oracle { rt with heap := h' }
  amExt : am0.Extends am
  heapRel : MemRel reuse tables rt.heap store.host.runtime.heap am
  descriptors : store.host.closureDescriptors = tables.descriptors
  ready : clearFailure store = store
  chargeKeep : budgetGuard → ∀ {extra}, WithinReserve extra init.state.mem input.rt →
    WithinReserve extra store.host.runtime.heap rt
  idle : store.host.closureRemaining = 0
  dispatch : store.host.closureDispatch = tables.dispatch

/-- The facts of a state of the simulation. -/
theorem SimStateRel.around
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse) :
    Around mod art tables services oracle tgt budgetGuard input init am0 reuse st.rt st.am st.store :=
  { traceRel := st.traceRel, worldEq := st.worldEq, hiddenWorld := st.hiddenWorld, cachesRel := st.cachesRel
    genuineLift := st.genuineLift, amExt := st.amExt, heapRel := st.heapRel, descriptors := st.descriptors
    ready := st.ready, chargeKeep := st.chargeKeep, idle := st.idle, dispatch := st.dispatch }

theorem KeptCaller.dest_lt {sc : Spec.Scope .bits32} {y : FVarId} {letTy : ImpureType} {tail : Spec.Code}
    {ls : Wasm.Locals} {dest : Nat} {rest : Wasm.Program} {inner : List StructuredWasmFrame} {am : AddrMap}
    {k callerKind : AbiKind}
    (caller : KeptCaller mod art caches closureCands sc y letTy tail ls dest rest inner am k callerKind) :
    dest < ls.params.length + ls.locals.length := by
  have := findFVar?_lt_length caller.slot
  simpa [caller.image.shape] using this

/-- **The let of the site goes on.** The source has the result, and the target has stored it. -/
theorem resume_let
    (customFrameMono : ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse)
    {sc : Spec.Scope .bits32} {y : FVarId} {letTy : ImpureType} {tail : Spec.Code} {ls out : Wasm.Locals}
    {dest : Nat} {rest : Wasm.Program} {inner : List StructuredWasmFrame} {amSaved am : AddrMap}
    {k callerKind : AbiKind} {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
    (caller : KeptCaller mod art caches closureCands sc y letTy tail ls dest rest inner amSaved k callerKind)
    (ext : amSaved.Extends am)
    (tailStack : GeneralFrameStackRel mod art caches closureCands CustomFrame sRest wRest amSaved callerKind)
    {rt : Spec.Runtime .bits32} {store : Wasm.Store Host} (sameTrace : rt.trace = st.rt.trace)
    (around : Around mod art tables services oracle tgt budgetGuard input init am0 reuse rt am store)
    {v : Spec.Value .bits32} (kind : ValueMatchesKind k v) {n time : Nat} {w : Word32} (nLe : st.n ≤ n)
    (timeLt : st.time < time) (val : SpecValueRel am (.word32 w) v)
    (source : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle (Spec.start mod entry input.args input.rt) n =
      .inr ⟨.ret v, .bind sc y letTy tail :: sRest, rt⟩)
    (empty : out.values = []) (params : out.params.length = ls.params.length)
    (locals : out.locals.length = ls.locals.length) (load : out.get dest = some (objectArg w))
    (keep : ∀ j, j ≠ dest → out.get j = ls.get j)
    (target : atTime (returnMachine (readInstance art init) (services.trap tgt) art.adapted.wasmModule hosts.env)
      initial time = .inr ⟨store, .running out rest, inner ++ wRest⟩) : Nonempty (GeneralStepOutcome st) := by
  rcases return_frame_progress_or_fault source caller.kept with ⟨_, pop⟩ | fault
  case inr => exact ⟨.sourceFault (n + 1) rt.trace fault sameTrace (.other source trivial)⟩
  have next : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) = .inr ⟨.code (Spec.boundScope sc y v) tail, sRest, rt⟩ := by
    rw [Spec.atTime, source]; exact pop oracle
  let img := caller.image.assign caller.slot ext val ⟨load, fun ne => keep _ ne⟩ params locals
  rw [caller.restEq] at target
  have bound : ∀ k', findLocalKind? (caller.fn.params.toList ++ caller.fn.locals.toList) y = some k' →
      ValueMatchesKind k' v := by
    intro k' at_; rw [caller.slotKind] at at_; cases at_
    exact (valueMatchesKind_of_leanCompatible_iff caller.compat).mp kind
  obtain ⟨freshY, nextHyg⟩ := binderNamesUnique_let_step caller.hygiene
  have envExt : EnvExtends sc.env (Spec.boundScope sc y v).env :=
    EnvExtends.cons_fresh fun p mem => freshY p.1 (List.mem_map.mpr ⟨p, mem, rfl⟩)
  exact ⟨.next
    { n := n + 1
      time := time
      decl := caller.decl, declBody := caller.body, fn := caller.fn
      labels := caller.labels, joinsCtx := caller.joinsCtx
      checkLabels := caller.checkLabels, curFlow := caller.flow
      sc := Spec.boundScope sc y v, body := tail, sFrames := sRest, rt := rt
      am := am, store := store, ls := out
      code := caller.code, prog := caller.prog, outer := caller.outer
      curLabels := inner, restWasm := wRest
      resTy := caller.resTy, retKind := callerKind
      declMem := caller.mem, declCode := caller.isCode, lowered := caller.lowered, results := caller.results
      bodySub := caller.tailSub, checkCode := caller.check
      declTy := caller.declTy, resEq := caller.resEq, retSound := caller.retSound
      compiled := caller.compiled, emitted := caller.emitted, validated := caller.validated, nodup := caller.nodup
      image := { img with reads := fun _ get => img.reads (.inr trivial) get }, emptyStack := empty
      kindSound := KindSound.bind caller.kindSound bound
      hygiene := by simpa [Spec.boundScope] using nextHyg
      labelStack := caller.labelStack.extendEnv envExt
      stackRel := tailStack.mono customFrameMono ext
      sourceAt := next
      traceRel := around.traceRel, worldEq := around.worldEq, hiddenWorld := around.hiddenWorld
      cachesRel := around.cachesRel, cacheLayout := st.cacheLayout, genuineLift := around.genuineLift
      amExt := around.amExt, heapRel := around.heapRel
      descriptors := around.descriptors, ready := around.ready
      idle := around.idle, dispatch := around.dispatch
      chargeKeep := around.chargeKeep, targetAt := target }
    (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩

/-- **The result of an application is bound at the site.** `st` is the state where the step begins. -/
theorem finish_result
    (customFrameMono : ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse)
    {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {k : AbiKind}
    (frame : ResultFrame mod art caches closureCands (GeneralFrameStackRel mod art caches closureCands CustomFrame)
      sf wf am k)
    {rt : Spec.Runtime .bits32} {store : Wasm.Store Host} (sameTrace : rt.trace = st.rt.trace)
    (around : Around mod art tables services oracle tgt budgetGuard input init am0 reuse rt am store)
    {v : Spec.Value .bits32} (kind : ValueMatchesKind k v) :
    ∀ {n time : Nat} {w : Word32}, st.n ≤ n → st.time ≤ time → SpecValueRel am (.word32 w) v →
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.ret v, sf, rt⟩ →
      Back (readInstance art init) (services.trap tgt) art.adapted.wasmModule hosts.env initial store wf w time →
      Nonempty (GeneralStepOutcome st) := by
  induction frame with
  | forward depth slots passes below ih =>
    intro n time w nLe timeLe val source back
    obtain ⟨time', w', le, val', kind', back'⟩ := below.climb slots passes kind val back
    exact ih around kind' nLe (Nat.le_trans timeLe le) val' source back'
  | site frame =>
    intro n time w nLe timeLe val source back
    cases frame with
    | exact depth caller ext tailStack =>
      obtain ⟨caller⟩ := caller
      obtain ⟨_, _, _, eq, at_⟩ := back
      cases eq
      obtain ⟨out, empty, params, locals, load, keep, atEnd⟩ := set_local (caller.dest_lt) at_
      exact resume_let (CustomFrame := CustomFrame) customFrameMono st caller ext tailStack sameTrace around kind nLe (by omega) val source empty
        params locals load keep (leave_rows load empty atEnd)
  | bare caller ext tailStack =>
    intro n time w nLe timeLe val source back
    obtain ⟨caller⟩ := caller
    obtain ⟨_, _, _, eq, at_⟩ := back
    cases eq
    obtain ⟨out, empty, params, locals, load, keep, atEnd⟩ := set_local (caller.dest_lt) at_
    exact resume_let (CustomFrame := CustomFrame) customFrameMono st caller ext tailStack sameTrace around kind nLe (by omega) val source empty
      params locals load keep (leave_bare load empty atEnd)

/-! ## Returning -/

/-- **A function returns.** It faults, or the source has the value and the target has returned its word to the call
frame below the labels. The kind of the function is `erased` or an object kind. -/
theorem return_value {base : List Spec.Location} {g : Nat → Spec.Cut .bits32} {clo lax : Bool}
    (preserved : Spec.Preserved mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) base g clo lax)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse) {x : FVarId} (hBody : st.body = .return x) (passes : Passable st.retKind)
    (top : ∃ ls after rest, st.restWasm = .call 1 [] ls after :: rest) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle (Spec.start mod entry input.args input.rt) (st.n + 1) =
      .inl (.goesWrong st.rt.trace) ∨
    ∃ v w time, st.time < time ∧ ValueMatchesKind st.retKind v ∧ SpecValueRel st.am (.word32 w) v ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle (Spec.start mod entry input.args input.rt) (st.n + 1) =
        .inr ⟨.ret v, st.sFrames, st.rt⟩ ∧
      Back (readInstance art init) (services.trap tgt) art.adapted.wasmModule hosts.env initial st.store st.restWasm w
        time := by
  have source := st.sourceAt; rw [hBody] at source
  have compiled : compileCode st.ctx (.return x) = .ok st.code := by have h := st.compiled; rwa [hBody] at h
  have fixed : Spec.RC.ReturnFixed st.sc x := preserved.represented st.n _ source
  rcases progress_of_runCode_or_fault source (by
    dsimp only [Spec.runCode]
    refine noFail_bind (noFail_need _) fun v => ?_
    cases st.sc.result with
    | none => exact noFail_pure _
    | some t => exact noFail_bind (noFail_checkedValue v t) fun _ => noFail_pure _) with ⟨next, step⟩ | fault
  case inr => exact .inl fault
  obtain ⟨v, get, matched, nextEq⟩ : ∃ v, st.sc.get x = .ok v ∧ v.matchesType st.resTy = true ∧
      next = ⟨.ret v, st.sFrames, st.rt⟩ := by
    have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code st.sc (.return x), st.sFrames, st.rt⟩ = .ok (.inr next) := by
      unfold Spec.step at step; split at step <;> cases step; assumption
    simp only [Spec.advance, Spec.runCode] at run
    obtain ⟨_, run, done⟩ := bind_success run; cases done
    obtain ⟨v, get, run⟩ := bind_success run
    rw [st.resEq] at run
    obtain ⟨w, check, next⟩ := bind_success run
    have same : w = v := fixed st.resTy v w st.resEq get check
    subst w
    cases next
    exact ⟨v, get, Spec.RC.HasType.matches check, rfl⟩
  obtain ⟨c, inLocals, val⟩ := st.image.reads trivial get
  obtain ⟨slot, found, load⟩ := st.image.physical inLocals
  have codeEq : st.code = [.localGet x, .ret] := return_compiled compiled
  have progEq : st.prog = [.localGet slot, .ret] := return_adapted (codeEq ▸ st.emitted) found
  have kind : ValueMatchesKind st.retKind v := st.retSound st.retKind v (by
    generalize st.retKind = k; cases k <;> rfl) matched
  obtain ⟨w, rfl⟩ : ∃ w, c = .word32 w := by
    have objects : (∃ obj, v = .object obj) ∨ v = .erased := by
      rcases passes with e | o
      · rw [e] at kind; exact .inr kind
      · generalize st.retKind = k at o kind
        cases k <;> first | (cases o; done) | exact kind
    rcases objects with ⟨obj, rfl⟩ | rfl <;> cases val <;> exact ⟨_, rfl⟩
  have target := st.targetAt
  rw [progEq] at target
  refine .inr ⟨v, w, st.time + st.curLabels.length + 3, by omega, kind, val, ?_,
    return_back st.labelStack.allLabels top load st.emptyStack target⟩
  rw [Spec.atTime, source]; dsimp only; rw [step, nextEq]

end FirTalos.HostedSteps
