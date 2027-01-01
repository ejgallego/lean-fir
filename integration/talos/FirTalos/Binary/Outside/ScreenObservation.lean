import FirTalos.Binary.Outside.ScreenRuns

/-!
# Binary observation on runs with no panic events

The resolved table gives the host functions for every import. Screening
can only refuse a call, and a refusal is unsafe. The machine laws thus
hold for the comparison environment on all states. On this run the
screen also preserves every step.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Wasm Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open Fir.Wasm.Concrete Headroom
variable {m : Wasm.Module} {env : HostEnv Host} {ordinary : Nat → Prop} {cache : CacheProjection}
  {fallback : Nat → Store Host → HostedOutcome} {s t x : StructuredWasmState Host} {i k : Nat}
variable {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts} {n : Wasm.Module} {T : Table}
  {R : Store Host → Store Unit → Prop} {init : TargetInit} {slots : List Lean.Name} {tgt : TargetOracle}

private theorem refuses_screen (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts) :
    Refuses hosted.adapted.wasmModule (screen hosts.env) hosts.env := by
  intro l imp imported
  obtain ⟨_, f, _, at_, _⟩ := resolved_refuses (hosted := hosted) (fun _ _ _ a => a) resolved resolved l imp imported
  refine ⟨_, _, screen_row at_, at_, ?_⟩
  intro a args
  simp only [screenFn]
  cases f.invoke a args with
  | Return =>
    simp only
    split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  | _ => exact .inl rfl

private theorem screened_laws {m : Wasm.Module} {env checked : HostEnv Host}
    {cache : CacheProjection} {fallback : Nat → Store Host → HostedOutcome}
    (refuses : Refuses m checked env) (unsafe_ : UnsafeTrapFallback fallback)
    (laws : (hostedIdeal cache fallback).Laws m env) :
    (hostedIdeal cache fallback).Laws m checked where
  emitted := laws.emitted
  grows i s t step := by
    refine laws.grows i s t ((step_guard refuses ?_).trans step)
    intro a eq
    cases eq.symm.trans step
  ends {i s c} step safe := by
    refine laws.ends ((step_guard refuses ?_).trans step) safe
    intro a eq
    cases eq.symm.trans step
    exact unsafe_ _ _ safe

/-- The linked module simulates the original run on a clean trace. -/
theorem hosted_runs_screen {start g exp : Nat} {observe : ConcreteExternalEvent → Option Observed}
    (link : Linked T hosted.adapted.wasmModule n (idleEnv ordinary (screen hosts.env)) R (shows (observer n slots init))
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
    (clean : CleanRun hosted.adapted.wasmModule hosts.env cache fallback s)
    {c : HostedOutcome} {d : RawTargetBehavior}
    (run : TraceRuns (returnMachine cache fallback hosted.adapted.wasmModule hosts.env) hostedTrace hostedWorld s c)
    (safe : c.isSafe) (binary : moduleRuns n slots exp init d) :
    Behavior.Refines Eq (LinkedResult start) (moduleValidCut n slots exp init) d (projectOutcome observe init.world c) := by
  have laws := idle_laws (ordinary := ordinary) unsafeFallback.safe
    (screened_laws (refuses_screen resolved) unsafeFallback
      (hostedArtifact_ideal_laws hosted cache resolved unsafeFallback.safe))
  have ok := idle.screened clean
  have sim := link.runs laws.project (hostedAgrees views front high unsafeFallback) emitted rel
    (Observer.start_fits ..) (fun i x at_ => enough i x (by
      rw [Ideal.project_atTime] at at_
      rw [← atTime_screen clean, ← atTime_idle ok]
      cases eq : atTime ((hostedIdeal cache fallback).step hosted.adapted.wasmModule (idleEnv ordinary (screen hosts.env))) s i <;>
        rw [eq] at at_ <;> cases at_
      exact eq))
    (laws.project_runs (runs_idle ok (runs_screen clean run))) (projectOutcome_safe.mpr safe) binary
  generalize projectOutcome observe init.world c = result at sim ⊢
  cases d <;> cases result <;> first | exact sim | exact ⟨binary, sim.2⟩

open FirTalos.Resident.Reuse
open private service_unused from FirTalos.Binary.HostedInstanceRuns

/-- Safe hosted entry calls need no replay of a failing prefix. -/
theorem screened_entry_refines
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {init : TargetInit} {tgt : TargetOracle} {exp : Nat} {raw out : RawTargetBehavior}
    {blocks : ReleasedBlockIndex} {g : Nat} {sym : HostedExport} {f : Wasm.Function}
    {T : Table} {hosted : HostedArtifact} {tight : CallGuard} {ordinary : Nat → Prop}
    {hosts hosts' : FirTalos.Concrete.ResolvedHosts} {R : Store Host → Store Unit → Prop}
    (d : Decoded art.linked art.bytes rows decoded)
    (link : Linked T hosted.adapted.wasmModule (translated art.linked rows) (idleEnv ordinary (screen hosts.env)) R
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
    CleanRun hosted.adapted.wasmModule hosts'.env (readInstance hosted input)
      (hostedServices.trap tgt) (entryFrame a f input) →
    a.host.failure? = none →
    instanceRunsIn (.lists tight) hostedServices tgt hosted sym input raw →
    (raw.isSafe ∧ ∀ tr w err, raw ≠ .definedFail tr w err) →
    binaryRuns tgt art exp init out →
    Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked)) (binaryValidCut tgt art exp init) out
      (atWorld init.world raw) := by
  intro input a views entry idle quiet ready run can binary
  have realRow := offset.symm ▸ row
  have refuses := resolved_refuses tighter guarded resolved
  obtain ⟨safe, noFail⟩ := can
  simp only [instanceRunsIn, show (initializeInstance hosted input _).host.failure? = none from ready,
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
  exact hosted_runs_screen link resolved views front (translatedReportDescriptor_bounds d).2.le
    unsafeTrapFallback_goesWrong (translated_emitted d) entry
    (supplied_of_hosted_topCall_run (store := a) (args := binaryEntryArgs init) (art := hosted)
      resolved localFn realRow (by simp [binaryEntryArgs, args]))
    ((IdleRun.outer (init := init) localFn realRow args (idle _)).guard refuses unused)
    ((CleanRun.outer (init := init) localFn realRow args quiet.any_fallback).guard refuses unused)
    (runs_guard refuses unused outer) (afterEntryCall_safe clean)
    ((binaryRuns_eq_translated d tgt _ init out).mp binary)

end FirTalos.Linking.Joint
