import FirTalos.Binary.JointGuard
import FirTalos.Binary.ReportTrap

/-! A hosted run that reaches an explicit trap has already passed every
guard on the way there. Replay just this prefix through the guarded entry
call and recover the observable reports from the linked binary. -/

set_option autoImplicit false

namespace FirTalos.Linking.Joint

open Wasm Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open Fir.Wasm.Concrete Headroom
open private underCall underCall_store time_under from FirTalos.Binary.HostedEntryRuns

/-- Only steps before the fault have to pass the call guard. In particular
there is no requirement that the terminal outcome differ from the fallback. -/
theorem guarded_before {m : Wasm.Module} {tight wide : HostEnv Host}
    {ordinary : Nat → Prop} {cache : CacheProjection}
    {fallback : Nat → Store Host → HostedOutcome} {s u : StructuredWasmState Host} {k : Nat}
    (refuses : Refuses m tight wide) (idle : IdleRun m tight ordinary cache fallback s)
    (reached : atTime (returnMachine cache fallback m tight) s k = .inr u) :
    ∀ i ≤ k, atTime (returnMachine cache fallback m (idleEnv ordinary wide)) s i =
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
      intro i le
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · rw [atTime_succ, atTime_succ, ih before k (Nat.le_refl k), before]
        exact (step_idle (idle k y before)).trans (step_guard refuses fun a eq => by
          change returnMachine cache fallback m tight k y = .inr u at reached
          rw [reached] at eq
          cases eq)
      · exact ih before i (Nat.le_of_lt_succ lt)

/-- Transfer a reached fault from the compiler's guarded function body
through the actual outer call, with the looser guard of the linked helpers. -/
theorem binary_entry_unreachable
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {init : TargetInit} {tgt : TargetOracle} {exp : Nat} {raw : RawTargetBehavior}
    {observe : ConcreteExternalEvent → Option Observed} {g : Nat}
    {T : Table} {hosted : HostedArtifact} {tight : CallGuard} {ordinary : Nat → Prop}
    {hosts hosts' : FirTalos.Concrete.ResolvedHosts} {R : Store Host → Store Unit → Prop}
    {cache : CacheProjection} {fallback : Nat → Store Host → HostedOutcome}
    {a : Store Host} {idx : Nat} {f : Wasm.Function}
    {u : StructuredWasmState Host} {k : Nat} {locals : Locals} {rest : Program}
    (d : Decoded art.linked art.bytes rows decoded)
    (link : Linked T hosted.adapted.wasmModule (translated art.linked rows) (idleEnv ordinary hosts.env) R
      (shows (observer (translated art.linked rows) (binarySlots art) init))
      (ReadableMarked (translated art.linked rows) g) HostedExhausted)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (tighter : Tighter tight .strict) (guarded : resolveHostsIn (.lists tight) hosted.symbolic = .ok hosts')
    (views : ∀ {a b}, R a b → ObserverView (translated art.linked rows) (binarySlots art)
      init observe cache (linkedReportFinish art.linked) g a b)
    (front : FrontierExport (translated art.linked rows) g)
    (entry : Related T hosted.adapted.wasmModule R (hostedCall idx a init)
      (Observer.start exp (binaryInitialStore (translated art.linked rows) (binarySlots art) init)
        (binaryEntryArgs init)))
    (localFn : hosted.adapted.wasmModule.imports[idx]? = none)
    (row : hosted.adapted.wasmModule.funcs[idx - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (idle : IdleRun hosted.adapted.wasmModule hosts'.env ordinary cache fallback (entryFrame a f init))
    (reached : atTime (returnMachine cache fallback hosted.adapted.wasmModule hosts'.env)
      (entryFrame a f init) k = .inr u)
    (fault : u.control = .running locals (.unreachable :: rest))
    (binary : binaryRuns tgt art exp init raw) :
    Behavior.MatchesWrongPrefix Eq (binaryValidCut tgt art exp init) raw
      (u.store.host.runtime.trace.filterMap observe) := by
  let trap : Nat → Store Host → HostedOutcome := fun _ a => .goesWrong a.host.runtime.trace
  have outer := time_under localFn row args (atTime_fallback (fallback' := trap) reached)
  have idleOuter := IdleRun.outer localFn row args (idle.any_fallback (fallback' := trap))
  have sameBefore := guarded_before (resolved_refuses tighter guarded resolved) idleOuter outer
  have last := (sameBefore _ (Nat.le_refl _)).trans outer
  have bad : (underCall f.results.length init u).control = .running locals (.unreachable :: rest) := by
    unfold underCall
    rw [fault]
  have laws := idle_laws (ordinary := ordinary) unsafeTrapFallback_goesWrong.safe
    (hostedArtifact_ideal_laws hosted cache resolved unsafeTrapFallback_goesWrong.safe)
  have outcome := Linked.binary_unreachable d link laws views front unsafeTrapFallback_goesWrong entry
    (fun i lt x at_ =>
      supplied_of_hosted_topCall_run (store := a) (args := binaryEntryArgs init) (art := hosted)
        guarded localFn row (by simp [binaryEntryArgs, args]) i x
        ((sameBefore i (Nat.le_of_lt lt)).symm.trans at_)) last bad binary
  rwa [underCall_store] at outcome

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

end FirTalos.Linking.Joint
