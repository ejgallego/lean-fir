module

public import FirTalos.Binary.JointGuard
public import FirTalos.Binary.ReportTrap
import all FirTalos.Binary.HostedEntryRuns
import all FirTalos.Binary.HostedInstanceRuns
import all FirTalos.HostedGeneralSimulation

/-! A hosted run that reaches an explicit trap has already passed every
guard on the way there. Replay just this prefix through the guarded entry
call and recover the observable reports from the linked binary. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Joint

open Wasm Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open Fir.Wasm.Concrete Headroom
open private underCall underCall_store time_under from FirTalos.Binary.HostedEntryRuns

/-- Transfer a prefix through host resolution, an optional extra check
on reached calls and the idle guard. The terminal step is never replayed. -/
theorem guarded_before_via {m : Wasm.Module} {tight wide checked : HostEnv Host}
    {ordinary : Nat → Prop} {cache : CacheProjection}
    {fallback : Nat → Store Host → HostedOutcome} {s u : StructuredWasmState Host} {k : Nat}
    (refuses : Refuses m tight wide) (idle : IdleRun m tight ordinary cache fallback s)
    (reached : atTime (returnMachine cache fallback m tight) s k = .inr u)
    (agree : ∀ i < k, ∀ x, atTime (returnMachine cache fallback m tight) s i = .inr x →
      returnMachine cache fallback m checked i x = returnMachine cache fallback m wide i x) :
    ∀ i ≤ k, atTime (returnMachine cache fallback m (idleEnv ordinary checked)) s i =
      atTime (returnMachine cache fallback m tight) s i := by
  induction k generalizing u with
  | zero =>
    intro i le
    rw [Nat.eq_zero_of_le_zero le]
    rfl
  | succ k ih =>
    rw [atTime_succ] at reached
    cases before : atTime (returnMachine cache fallback m tight) s k with
    | inl => rw [before] at reached; cases reached
    | inr y =>
      rw [before] at reached
      have earlier := ih before (fun i lt => agree i (Nat.lt_succ_of_lt lt))
      intro i le
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · rw [atTime_succ, atTime_succ, earlier k (Nat.le_refl k), before]
        refine (step_idle (idle k y before)).trans ((agree k (Nat.lt_succ_self k) y before).trans ?_)
        exact step_guard refuses fun a eq => by
          change returnMachine cache fallback m tight k y = .inr u at reached
          rw [reached] at eq
          cases eq
      · exact earlier i (Nat.le_of_lt_succ lt)

/-- Only steps before the fault have to pass the call guard. In particular
there is no requirement that the terminal outcome differ from the fallback. -/
theorem guarded_before {m : Wasm.Module} {tight wide : HostEnv Host}
    {ordinary : Nat → Prop} {cache : CacheProjection}
    {fallback : Nat → Store Host → HostedOutcome} {s u : StructuredWasmState Host} {k : Nat}
    (refuses : Refuses m tight wide) (idle : IdleRun m tight ordinary cache fallback s)
    (reached : atTime (returnMachine cache fallback m tight) s k = .inr u) :
    ∀ i ≤ k, atTime (returnMachine cache fallback m (idleEnv ordinary wide)) s i =
      atTime (returnMachine cache fallback m tight) s i :=
  guarded_before_via refuses idle reached fun _ _ _ _ => rfl

open private returnMachine_step_preserves_noFailure from FirTalos.HostedGeneralSimulation

/-- A reached explicit trap has no outstanding host failure. Its trace
determines the projected outcome of any run of the same instance. -/
theorem instanceRuns_unreachable
    {tgt : TargetOracle} {hosted : HostedArtifact} {sym : HostedExport} {input : TargetInit}
    {reuse : Hosting} {hosts : FirTalos.Concrete.ResolvedHosts} {f : Wasm.Function}
    {u : StructuredWasmState Host} {k : Nat} {locals : Locals} {rest : Program}
    {raw : RawTargetBehavior}
    (resolved : resolveHostsIn reuse hosted.symbolic = .ok hosts)
    (row : hosted.adapted.wasmModule.funcs[sym.sourceIndex]? = some f)
    (ready : (initializeInstance hosted input (hostedServices.externals tgt)).host.failure? = none)
    (run : instanceRunsIn reuse hostedServices tgt hosted sym input raw)
    (reached : atTime (returnMachine (readInstance hosted input) (hostedServices.trap tgt)
      hosted.adapted.wasmModule hosts.env)
      (entryFrame (initializeInstance hosted input (hostedServices.externals tgt)) f input) k = .inr u)
    (fault : u.control = .running locals (.unreachable :: rest)) :
    raw = .goesWrong (u.store.host.runtime.trace.filterMap (hostedServices.observe tgt)) := by
  let initial := entryFrame (initializeInstance hosted input (hostedServices.externals tgt)) f input
  let step := returnMachine (readInstance hosted input) (hostedServices.trap tgt)
    hosted.adapted.wasmModule hosts.env
  have clean : ∀ i x, atTime step initial i = .inr x → x.store.host.failure? = none := by
    intro i
    induction i with
    | zero =>
      intro x at_
      simp only [atTime_zero, Sum.inr.injEq] at at_
      subst x
      exact ready
    | succ i ih =>
      intro x at_
      rw [atTime_succ] at at_
      cases before : atTime step initial i with
      | inl => rw [before] at at_; cases at_
      | inr y =>
        rw [before] at at_
        exact returnMachine_step_preserves_noFailure hosted.adaptedFromSource resolved (ih y before) at_
  have stop : atTime step initial (k + 1) = .inl (.goesWrong u.store.host.runtime.trace) := by
    have ok := clean k u reached
    change atTime step initial k = .inr u at reached
    rw [atTime_succ, reached]
    change step k u = _
    simp [step, returnMachine, targetStepWithTerminal, fault, hostedAtomic, execOne.eq_def,
      classifyHeapTrap, ok, hostedServices]
  simp only [instanceRunsIn, ready, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    rawAtIn, resolved, row] at run
  obtain ⟨result, trace, rfl⟩ := run
  have imported : ImportedCallObservationLaw hosted.adapted.wasmModule hosts.env :=
    resolvedImportedCallObservationLaw hosted.adaptedFromSource resolved
      (FirTalos.HostedRuntimeLaws.resolvedHostReturnLaw resolved)
  have eq := hostedTraceRuns_unique imported trace (.finite stop)
  rw [eq]
  rfl

/-- The guarded entry actually reaches the explicit trap. This evidence
concerns the executed function at this input, including the initial store. -/
def ReachesUnreachable (hosted : HostedArtifact) (sym : HostedExport) (tgt : TargetOracle)
    (env : HostEnv Host) (input : TargetInit) : Prop :=
  let initial := initializeInstance hosted input (hostedServices.externals tgt)
  initial.host.failure? = none ∧
  ∃ f k u locals rest, hosted.adapted.wasmModule.funcs[sym.sourceIndex]? = some f ∧
    atTime (returnMachine (readInstance hosted input) (hostedServices.trap tgt)
      hosted.adapted.wasmModule env) (entryFrame initial f input) k = .inr u ∧
    u.control = .running locals (.unreachable :: rest)

open FirTalos.Resident.Reuse
open private service_unused from FirTalos.Binary.HostedInstanceRuns

/-- Compare the two actual entry calls. A safe hosted outcome uses the
whole-run argument. On an explicit trap only the prefix is replayed. -/
theorem guarded_entry_refines
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {init : TargetInit} {tgt : TargetOracle} {exp : Nat} {raw out : RawTargetBehavior}
    {blocks : ReleasedBlockIndex} {g : Nat} {sym : HostedExport} {f : Wasm.Function}
    {T : Table} {hosted : HostedArtifact} {tight : CallGuard} {ordinary : Nat → Prop}
    {hosts hosts' : FirTalos.Concrete.ResolvedHosts} {R : Store Host → Store Unit → Prop}
    (d : Decoded art.linked art.bytes rows decoded)
    (link : Linked T hosted.adapted.wasmModule (translated art.linked rows) (idleEnv ordinary hosts.env) R
      (shows (observer (translated art.linked rows) (binarySlots art) init))
      (ReadableMarked (translated art.linked rows) g) HostedExhausted)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (tighter : Tighter tight .strict) (guarded : resolveHostsIn (.lists tight) hosted.symbolic = .ok hosts')
    (front : FrontierExport (translated art.linked rows) g)
    (localFn : hosted.adapted.wasmModule.imports[sym.functionIndex]? = none)
    (offset : sym.functionIndex - hosted.adapted.wasmModule.imports.length = sym.sourceIndex)
    (row : hosted.adapted.wasmModule.funcs[sym.sourceIndex]? = some f)
    (args : init.args.size = f.numParams) :
    let input := binaryHostedInit art rows blocks init
    let a := initializeInstance hosted input (hostedServices.externals tgt)
    (∀ {x y}, R x y → ObserverView (translated art.linked rows) (binarySlots art) init
      (hostedServices.observe tgt) (readInstance hosted input) (linkedReportFinish art.linked) g x y) →
    Related T hosted.adapted.wasmModule R (hostedCall sym.functionIndex a init)
      (Observer.start exp (binaryInitialStore (translated art.linked rows) (binarySlots art) init)
        (binaryEntryArgs init)) →
    (∀ fallback, IdleRun hosted.adapted.wasmModule hosts'.env ordinary (readInstance hosted input)
      fallback (entryFrame a f input)) →
    a.host.failure? = none →
    instanceRunsIn (.lists tight) hostedServices tgt hosted sym input raw →
    Replayable raw (ReachesUnreachable hosted sym tgt hosts'.env input) →
    binaryRuns tgt art exp init out →
    Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked)) (binaryValidCut tgt art exp init) out
      (atWorld init.world raw) := by
  intro input a views entry idle ready run can binary
  have realRow := offset.symm ▸ row
  have refuses := resolved_refuses tighter guarded resolved
  rcases can with ⟨safe, noFail⟩ | hit
  · simp only [instanceRunsIn, show (initializeInstance hosted input _).host.failure? = none from ready,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, rawAtIn, guarded, row] at run
    obtain ⟨result, trace, rfl⟩ := run
    have clean : result.isSafe := by cases result <;> trivial
    have replay := run_without_fallback (fallback' := fun _ a => .goesWrong a.host.runtime.trace)
      trace (service_unused (tgt := tgt) safe noFail)
    have outer := hostedCall_runs_adapted (hosted := hosted) (a := a) (init := init) guarded localFn
      realRow args unsafeTrapFallback_goesWrong replay clean
    have unused : Unrefused _ _ _ _ _ := .of_run outer fun k a eq =>
      unsafeTrapFallback_goesWrong k a (by
        have safe := afterEntryCall_safe clean
        rwa [eq] at safe)
    have cuts : binaryValidCut tgt art exp init =
        moduleValidCut (translated art.linked rows) (binarySlots art) exp init := by
      funext tr world ev
      apply propext
      unfold binaryValidCut moduleValidCut
      rw [d.parsed]
      exact moduleRuns_eq_translated d _ exp init _
    rw [cuts]
    apply afterEntryCall_refines
    exact hosted_runs_idle link resolved views front (translatedReportDescriptor_bounds d).2.le
      unsafeTrapFallback_goesWrong (translated_emitted d) entry
      (supplied_of_hosted_topCall_run (store := a) (args := binaryEntryArgs init) (art := hosted)
        resolved localFn realRow (by simp [binaryEntryArgs, args]))
      ((IdleRun.outer (init := init) localFn realRow args (idle _)).guard refuses unused)
      (runs_guard refuses unused outer) (afterEntryCall_safe clean)
      ((binaryRuns_eq_translated d tgt _ init out).mp binary)
  · obtain ⟨_, f', k, u, locals, rest, row', reached, fault⟩ := hit
    obtain rfl := Option.some.inj (row'.symm.trans row)
    have wrong := instanceRuns_unreachable guarded row ready run reached fault
    rw [wrong]
    let trap : Nat → Store Host → HostedOutcome := fun _ a => .goesWrong a.host.runtime.trace
    have outer := time_under (init := init) localFn realRow args (atTime_fallback (fallback' := trap) reached)
    have idleOuter := IdleRun.outer (init := init) localFn realRow args (idle trap)
    have sameBefore := guarded_before refuses idleOuter outer
    have last := (sameBefore _ (Nat.le_refl _)).trans outer
    have bad : (underCall f'.results.length init u).control = .running locals (.unreachable :: rest) := by
      unfold underCall
      rw [fault]
    have laws := idle_laws (ordinary := ordinary) unsafeTrapFallback_goesWrong.safe
      (hostedArtifact_ideal_laws hosted (readInstance hosted input) resolved unsafeTrapFallback_goesWrong.safe)
    have outcome := Linked.binary_unreachable d link laws views front unsafeTrapFallback_goesWrong entry
      (fun i lt x at_ =>
        supplied_of_hosted_topCall_run (store := a) (args := binaryEntryArgs init) (art := hosted)
          guarded localFn realRow (by simp [binaryEntryArgs, args]) i x
          ((sameBefore i (Nat.le_of_lt lt)).symm.trans at_)) last bad binary
    rw [underCall_store] at outcome
    exact outcome

end FirTalos.Linking.Joint
