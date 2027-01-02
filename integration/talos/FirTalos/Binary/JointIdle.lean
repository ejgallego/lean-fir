module

public import FirTalos.Binary.JointState
public import FirTalos.Binary.ExternalWarmRuns
public import FirTalos.Binary.ExternalWarmHeadroom
import all FirTalos.Binary.HostedEntryRuns
import all FirTalos.Binary.HostedInstanceRuns
import all FirTalos.Binary.RuntimeHeadroomTransfer

/-!
# Hosted runs with the idle guard

`idleEnv` refuses an ordinary call while an application is in progress. A hosted run that never makes such a call is
also a run with this guard: `atTime_idle` and `runs_idle`. The hosted machine keeps its laws with the guard
(`idle_laws`), so the comparison with a linked module applies to it.

`IdleRun` is the condition on the run. `IdleRun.outer` takes it from the body of the entry to the call of the entry.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Wasm Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open Fir.Wasm.Concrete Headroom
open private underCall step_under enter_call from FirTalos.Binary.HostedEntryRuns
open private same_step from FirTalos.Binary.HostedInstanceRuns
open private bounded_step clean_run from FirTalos.Binary.RuntimeHeadroomTransfer

variable {m : Wasm.Module} {env : HostEnv Host} {ordinary : Nat → Prop} {cache : CacheProjection}
  {fallback : Nat → Store Host → HostedOutcome} {s t x : StructuredWasmState Host} {i k : Nat}

/-! ## 1. One step -/

/-- The next step is not an ordinary call during an application. -/
def IdleAt (m : Wasm.Module) (ordinary : Nat → Prop) (s : StructuredWasmState Host) : Prop :=
  ∀ {ls l rest imp}, s.control = .running ls (.call l :: rest) → m.imports[l]? = some imp → ordinary l →
    s.store.host.closureRemaining = 0

/-- No state of the run makes an ordinary call during an application. -/
def IdleRun (m : Wasm.Module) (env : HostEnv Host) (ordinary : Nat → Prop) (cache : CacheProjection)
    (fallback : Nat → Store Host → HostedOutcome) (s : StructuredWasmState Host) : Prop :=
  ∀ i x, atTime (returnMachine cache fallback m env) s i = .inr x → IdleAt m ordinary x

private theorem call_idle {a : Store Host} {ls : Locals} {l fuel : Nat} {imp : ImportDecl} (imported : m.imports[l]? = some imp)
    (zero : ordinary l → a.host.closureRemaining = 0) :
    execOne fuel m a ls (.call l) (idleEnv ordinary env) = execOne fuel m a ls (.call l) env := by
  cases fuel with
  | zero => simp [execOne.eq_def]
  | succ fuel =>
    rw [execOne_call_eq, execOne_call_eq]
    cases at_ : env.funcs[l]? with
    | none =>
      have none_ : (idleEnv ordinary env).funcs[l]? = none := by simp [idleEnv, at_]
      simp only [Wasm.run, imported, at_, none_]
    | some f =>
      by_cases own : ordinary l
      · simp only [Wasm.run, imported, at_, idleEnv_ordinary at_ own, idleFn, zero own, ↓reduceIte]
      · simp only [Wasm.run, imported, at_, idleEnv_other at_ own]

private theorem atomic_env {env' : HostEnv Host} {a : Store Host} {ls : Locals} {inst : Instruction}
    (atomic : hostedAtomic inst = true) : execOne 1 m a ls inst env' = execOne 1 m a ls inst env := by
  cases inst <;> first | (cases atomic; done) | simp only [execOne.eq_def]

/-- One machine step depends on the environment only at the import named
by the current call. Guards need only agree on this invocation. -/
theorem step_of_import_call {env' : HostEnv Host}
    (agree : ∀ {ls l rest imp}, s.control = .running ls (.call l :: rest) → m.imports[l]? = some imp →
      ∀ fuel, execOne fuel m s.store ls (.call l) env' = execOne fuel m s.store ls (.call l) env) :
    returnMachine cache fallback m env' k s = returnMachine cache fallback m env k s := by
  obtain ⟨store, control, frames⟩ := s
  cases control with
  | running ls p =>
    cases p with
    | nil => cases frames with
      | nil => rfl
      | cons frame => cases frame <;> rfl
    | cons inst rest =>
      by_cases call : ∃ l, inst = .call l
      · obtain ⟨l, rfl⟩ := call
        cases imported : m.imports[l]? with
        | none => simp only [returnMachine, targetStepWithTerminal, imported]
        | some imp =>
          simp only [returnMachine, targetStepWithTerminal, imported, agree rfl imported]
      · by_cases atomic : hostedAtomic inst = true
        · have same := atomic_env (m := m) (env' := env') (env := env) (a := store) (ls := ls) atomic
          cases inst <;> first | (cases atomic; done) | simp only [returnMachine, targetStepWithTerminal, atomic, same]
        · cases inst <;> first
            | exact absurd ⟨_, rfl⟩ call
            | exact absurd rfl atomic
            | rfl
            | (rename_i a b; cases a <;> cases b <;> rfl)
  | breaking level => cases level <;> rcases frames with _ | ⟨_ | _ | _, _⟩ <;> rfl
  | _ => rcases frames with _ | ⟨_ | _ | _, _⟩ <;> rfl

/-- With the guard the machine makes the same step, unless the guard refuses it. -/
theorem step_idle (idle : IdleAt m ordinary s) :
    returnMachine cache fallback m (idleEnv ordinary env) k s = returnMachine cache fallback m env k s :=
  step_of_import_call fun call imported _ => call_idle imported (idle call imported)

/-- A refusal ends the run. Its end is safe only if the fallback is. -/
theorem step_refused (safeFallback : SafeTrapFallback fallback) (busy : ¬ IdleAt m ordinary s) :
    ∃ c, returnMachine cache fallback m (idleEnv ordinary env) k s = .inl c ∧ (c.isSafe →
      ∃ e, c = .exhausted s.store.host.runtime.trace s.store.host.runtime.world e) := by
  obtain ⟨store, control, frames⟩ := s
  simp only [IdleAt, not_forall] at busy
  obtain ⟨ls, l, rest, imp, rfl, imported, own, busy⟩ := busy
  cases at_ : env.funcs[l]? with
  | none =>
    have none_ : (idleEnv ordinary env).funcs[l]? = none := by simp [idleEnv, at_]
    refine ⟨.goesWrong store.host.runtime.trace, ?_, False.elim⟩
    simp only [returnMachine, targetStepWithTerminal, imported, execOne_call_eq, Wasm.run, none_]
  | some f =>
    refine ⟨classifyHeapTrap (viewEvents id) fallback k (refused store), ?_,
      fun safe => classifyHeapTrap_safe_exhausted (store := refused store) safeFallback safe⟩
    simp only [returnMachine, targetStepWithTerminal, imported, execOne_call_eq, Wasm.run, idleEnv_ordinary at_ own, idleFn,
      busy, ↓reduceIte]

/-! ## 2. Whole runs -/

theorem atTime_idle (idle : IdleRun m env ordinary cache fallback s) (i : Nat) :
    atTime (returnMachine cache fallback m (idleEnv ordinary env)) s i = atTime (returnMachine cache fallback m env) s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [atTime_succ, atTime_succ, ih]
    cases at_ : atTime (returnMachine cache fallback m env) s i with
    | inl => rfl
    | inr x => exact step_idle (idle i x at_)

theorem runs_idle {c : HostedOutcome} (idle : IdleRun m env ordinary cache fallback s)
    (run : TraceRuns (returnMachine cache fallback m env) hostedTrace hostedWorld s c) :
    TraceRuns (returnMachine cache fallback m (idleEnv ordinary env)) hostedTrace hostedWorld s c := by
  cases run with
  | finite stop => exact .finite ((atTime_idle idle _).trans stop)
  | infinite path outcome =>
    exact .infinite ⟨path.start, fun i => (step_idle (idle i _ (path.atTime_eq i))).trans (path.follows i)⟩ outcome

/-- The guard keeps the laws of the machine. -/
theorem idle_laws (safeFallback : SafeTrapFallback fallback) (laws : (hostedIdeal cache fallback).Laws m env) :
    (hostedIdeal cache fallback).Laws m (idleEnv ordinary env) where
  emitted := laws.emitted
  grows n s t step := by
    by_cases idle : IdleAt m ordinary s
    · exact laws.grows n s t ((step_idle idle).symm.trans step)
    · obtain ⟨_, stop, _⟩ := step_refused (cache := cache) (env := env) (k := n) safeFallback idle
      cases stop.symm.trans step
  ends {n s c} step safe := by
    by_cases idle : IdleAt m ordinary s
    · exact laws.ends ((step_idle idle).symm.trans step) safe
    · obtain ⟨_, stop, exhausted⟩ := step_refused (cache := cache) (env := env) (k := n) safeFallback idle
      cases stop.symm.trans step
      exact .inr (exhausted safe)

/-- The states of a run do not depend on the fallback. -/
theorem atTime_fallback {fallback' : Nat → Store Host → HostedOutcome}
    (at_ : atTime (returnMachine cache fallback m env) s i = .inr x) :
    atTime (returnMachine cache fallback' m env) s i = .inr x := by
  induction i generalizing x with
  | zero => exact at_
  | succ i ih =>
    rw [atTime_succ] at at_ ⊢
    cases before : atTime (returnMachine cache fallback m env) s i with
    | inl => rw [before] at at_; cases at_
    | inr y =>
      rw [before] at at_
      rw [ih before]
      exact same_step at_ (fun _ => nofun)

theorem IdleRun.any_fallback {fallback' : Nat → Store Host → HostedOutcome} (idle : IdleRun m env ordinary cache fallback s) :
    IdleRun m env ordinary cache fallback' s := fun i x at_ => idle i x (atTime_fallback at_)

/-! ## 3. The call of the entry -/

section
variable {a : Store Host} {f : Wasm.Function} {init : TargetInit}

/-- After the body has ended, the call of the entry only returns. -/
private theorem under_end {arity : Nat} {c : HostedOutcome} (last : returnMachine cache fallback m env i s = .inl c) :
    (∃ c', returnMachine cache fallback m env (i+1) (underCall arity init s) = .inl c') ∨
      ∃ st ls, underCall arity init s = ⟨st, .running ls [], []⟩ := by
  rcases s with ⟨store, control, frames⟩
  cases control with
  | halted => exact .inr ⟨_, _, rfl⟩
  | breaking level =>
    left
    cases level <;> rcases frames with _ | ⟨_ | _ | _, _⟩ <;> first
      | (cases last; done)
      | exact ⟨_, rfl⟩
  | _ =>
    left
    unfold returnMachine targetStepWithTerminal at last
    dsimp only at last
    repeat' split at last
    all_goals cases last
    all_goals try (rcases frames with _ | ⟨_ | _ | _, _⟩)
    all_goals simp_all [returnMachine, underCall, targetStepWithTerminal]

/-- **The condition on the body of the entry gives the condition on its call.** -/
theorem IdleRun.outer (localFn : m.imports[k]? = none) (row : m.funcs[k - m.imports.length]? = some f)
    (args : init.args.size = f.numParams) (idle : IdleRun m env ordinary cache fallback (entryFrame a f init)) :
    IdleRun m env ordinary cache fallback (hostedCall k a init) := by
  have shape : ∀ i x, atTime (returnMachine cache fallback m env) (hostedCall k a init) i = .inr x →
      x = hostedCall k a init ∧ i = 0 ∨
      (∃ j s, i = j + 1 ∧ atTime (returnMachine cache fallback m env) (entryFrame a f init) j = .inr s ∧
        x = underCall f.results.length init s) ∨
      (∃ st ls, x = ⟨st, .running ls [], []⟩) ∨ ∃ st vs, x = ⟨st, .halted vs, []⟩ := by
    intro i
    induction i with
    | zero => intro x at_; cases at_; exact .inl ⟨rfl, rfl⟩
    | succ i ih =>
      intro x at_
      rw [atTime_succ] at at_
      cases before : atTime (returnMachine cache fallback m env) (hostedCall k a init) i with
      | inl => rw [before] at at_; cases at_
      | inr y =>
        rw [before] at at_
        change returnMachine cache fallback m env i y = .inr x at at_
        rcases ih y before with ⟨rfl, rfl⟩ | ⟨j, s, rfl, here, rfl⟩ | ⟨st, ls, rfl⟩ | ⟨st, vs, rfl⟩
        · rw [enter_call (cache := cache) localFn row args] at at_
          cases at_
          exact .inr (.inl ⟨0, _, rfl, rfl, rfl⟩)
        · cases next : returnMachine cache fallback m env j s with
          | inr t =>
            rw [step_under _ _ next] at at_
            cases at_
            exact .inr (.inl ⟨j + 1, t, rfl, by rw [atTime_succ, here]; exact next, rfl⟩)
          | inl c =>
            rcases under_end (arity := f.results.length) (init := init) next with ⟨_, stop⟩ | ⟨st, ls, eq⟩
            · rw [stop] at at_; cases at_
            · rw [eq] at at_; cases at_; exact .inr (.inr (.inr ⟨_, _, rfl⟩))
        · cases at_; exact .inr (.inr (.inr ⟨_, _, rfl⟩))
        · cases at_
  intro i x at_ ls l rest imp control imported own
  rcases shape i x at_ with ⟨rfl, _⟩ | ⟨j, s, _, here, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · cases control; rw [localFn] at imported; cases imported
  · obtain ⟨store, ctrl, frames⟩ := s
    cases ctrl with
    | halted => cases control
    | running => cases control; have zero := idle j _ here rfl imported own; exact zero
    | _ => cases control
  · cases control
  · cases control

end

/-! ## 4. The comparison with a linked module -/

variable {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts} {n : Wasm.Module} {T : Table}
  {R : Store Host → Store Unit → Prop} {init : TargetInit} {slots : List Lean.Name} {tgt : TargetOracle}

/-- `Linked.hosted_runs` for a linked module that knows the operations only with the guard. -/
theorem hosted_runs_idle {start g exp : Nat} {observe : ConcreteExternalEvent → Option Observed}
    (link : Linked T hosted.adapted.wasmModule n (idleEnv ordinary hosts.env) R (shows (observer n slots init))
      (ReadableMarked n g) HostedExhausted)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (views : ∀ {a b}, R a b → ObserverView n slots init observe cache start g a b)
    (front : FrontierExport n g) (high : (reportDescriptor n).finish ≤ start)
    (unsafeFallback : UnsafeTrapFallback fallback) (emitted : Emitted n)
    (rel : Related T hosted.adapted.wasmModule R s
      (Observer.start exp (binaryInitialStore n slots init) (binaryEntryArgs init)))
    (enough : ∀ i x, atTime (returnMachine cache fallback hosted.adapted.wasmModule hosts.env) s i =
      .inr x → Supplied hosted.adapted.wasmModule x)
    (idle : IdleRun hosted.adapted.wasmModule hosts.env ordinary cache fallback s)
    {c : HostedOutcome} {d : RawTargetBehavior}
    (run : TraceRuns (returnMachine cache fallback hosted.adapted.wasmModule hosts.env) hostedTrace hostedWorld s c)
    (safe : c.isSafe) (binary : moduleRuns n slots exp init d) :
    Behavior.Refines Eq (LinkedResult start) (moduleValidCut n slots exp init) d (projectOutcome observe init.world c) := by
  have laws := idle_laws (ordinary := ordinary) unsafeFallback.safe
    (hostedArtifact_ideal_laws hosted cache resolved unsafeFallback.safe)
  have sim := link.runs laws.project (hostedAgrees views front high unsafeFallback) emitted rel
    (Observer.start_fits ..) (fun i x at_ => enough i x (by
      rw [Ideal.project_atTime] at at_
      rw [← atTime_idle idle]
      cases eq : atTime ((hostedIdeal cache fallback).step hosted.adapted.wasmModule (idleEnv ordinary hosts.env)) s i <;>
        rw [eq] at at_ <;> cases at_
      exact eq))
    (laws.project_runs (runs_idle idle run)) (projectOutcome_safe.mpr safe) binary
  generalize projectOutcome observe init.world c = result at sim ⊢
  cases d <;> cases result <;> first | exact sim | exact ⟨binary, sim.2⟩

/-- A step of the bounded run is also one with the guard. -/
private theorem guarded_step {y : StructuredWasmState Host} {b : StructuredWasmState Unit} (rel : Related T m R x b)
    (idle : IdleAt m ordinary x)
    (step : StructuredWasmStep m env x y) : StructuredWasmStep m (idleEnv ordinary env) x y := by
  cases step with
  | @atomic fuel _ _ _ _ _ _ _ atomic executed =>
    obtain ⟨_, _, _⟩ := b
    obtain ⟨_, _, ctrl, _⟩ := rel
    cases ctrl with
    | running _ code =>
      cases code with
      | plain p _ =>
        apply StructuredWasmStep.atomic (fuel := fuel) atomic
        cases p <;> cases fuel <;> rw [execOne.eq_def] at executed ⊢ <;> exact executed
      | _ => exact atomic.elim
  | importedCall imported executed =>
    exact .importedCall imported ((call_idle imported (idle rfl imported)).trans executed)
  | enterCall h g => exact .enterCall h g
  | enterIffThen h => exact .enterIffThen h
  | enterIffElse => exact .enterIffElse
  | enterBlock => exact .enterBlock
  | enterLoop => exact .enterLoop
  | leaveLabel => exact .leaveLabel
  | leaveLoop => exact .leaveLoop
  | leaveCall => exact .leaveCall
  | beginBreak => exact .beginBreak
  | breakLabelZero => exact .breakLabelZero
  | breakLabelSucc => exact .breakLabelSucc
  | breakLoopZero => exact .breakLoopZero
  | breakLoopSucc => exact .breakLoopSucc
  | beginReturn => exact .beginReturn
  | returnLabel => exact .returnLabel
  | returnLoop => exact .returnLoop
  | returnCall => exact .returnCall
  | haltFallthrough => exact .haltFallthrough
  | haltReturn => exact .haltReturn

/-- `bounded_no_exhaust` with the guard. -/
theorem bounded_no_exhaust_idle {b : StructuredWasmState Unit} {o : Observer Observed RawTargetResult}
    {d : RawTargetBehavior}
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (link : Linked T hosted.adapted.wasmModule n (idleEnv ordinary (boundedEnv hosts.env)) R (shows o)
      (fun _ => False) (fun _ => False))
    (emitted : Emitted n) (entry : Related T hosted.adapted.wasmModule R s b) (fit : Fits b)
    (noFull : ∀ {s t}, R s t → ¬ o.full t)
    (noReturn : ∀ {s t vs tr w e}, R s t → o.returned t vs ≠ .exhausted tr w e)
    (enough : ∀ i x, atTime (returnMachine cache (hostedServices.trap tgt) hosted.adapted.wasmModule hosts.env) s i =
      .inr x → Supplied hosted.adapted.wasmModule x)
    (bound : ∀ i, Bounded (atTime (returnMachine cache (hostedServices.trap tgt)
      hosted.adapted.wasmModule hosts.env) s i))
    (idle : IdleRun hosted.adapted.wasmModule hosts.env ordinary cache (hostedServices.trap tgt) s)
    (binary : o.Runs n b d) : ∀ tr w e, d ≠ .exhausted tr w e := by
  obtain ⟨out, run⟩ := HostedRuntimeLaws.resolvedHostedTraceRuns_total
    (terminal := readReturn cache)
    (classifyTrap := classifyHeapTrap (viewEvents id) (hostedServices.trap tgt))
    hosted.adaptedFromSource resolved s
  obtain ⟨safe, ordinary_⟩ := clean_run bound run
  refine not_exhausted_of_leg (p := hostedIdeal cache (hostedServices.trap tgt))
    (env := hosts.env) (c := out) entry fit ?_ noFull noReturn run safe ordinary_ binary
  intro i x y z atX here next
  have fitNext := bound (i+1)
  rw [atTime_succ, ← hostedIdeal_step_eq, atX] at fitNext
  change (hostedIdeal cache (hostedServices.trap tgt)).step _ _ i x = .inr y at next
  simp only [next] at fitNext
  rcases link.leg emitted here (enough i x atX)
      (guarded_step here.related (idle i x atX) (bounded_step here.related (targetStepWithTerminal_sound next) fitNext)) with leg | out
  · exact leg
  · obtain ⟨_, _, _, _, _, impossible, _⟩ := out
    exact impossible.elim

end FirTalos.Linking.Joint
