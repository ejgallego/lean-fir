import FirBlueprint.Targets.NamedTrace
import FirBlueprint.Targets.NamedTransport

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Multi-step execution consisting solely of internal `coreStep` transitions,
independent of any `ExternalImpl`. -/
inductive CoreSteps : Nat → MachineState → MachineState → Prop where
  /-- The empty path stays at its starting state. -/
  | refl (state : MachineState) : CoreSteps 0 state state
  /-- Prepend an internal advance without issuing a request. -/
  | step {count : Nat} {first second last : MachineState}
      (head : coreStep first = .next second)
      (tail : CoreSteps count second last) :
      CoreSteps (count + 1) first last

/-- Concatenating internal paths adds their exact interpreter step counts. -/
theorem CoreSteps.append {x y z : MachineState} {m n : Nat}
    (first : CoreSteps m x y) (second : CoreSteps n y z) :
    CoreSteps (m + n) x z := by
  induction first with
  | refl => simpa using second
  | step head _ ih =>
    rw [Nat.succ_add]
    exact .step head (ih second)

private theorem coreSteps_preserves_world_trace {n : Nat} {start final : MachineState}
    (steps : CoreSteps n start final) :
    final.runtime.world = start.runtime.world ∧ final.runtime.trace = start.runtime.trace := by
  induction steps with
  | refl _ => exact ⟨rfl, rfl⟩
  | step head _ ih =>
      obtain ⟨hw, ht⟩ := coreStep_next_preserves_world_trace head
      exact ⟨ih.1.trans hw, ih.2.trans ht⟩

private theorem coreSteps_succ_iff {n : Nat} {start body final : MachineState}
    (hstep : coreStep start = .next body) :
    CoreSteps (n + 1) start final ↔ CoreSteps n body final := by
  constructor
  · intro h
    cases h with
    | step head tail =>
        rw [hstep] at head
        cases head
        exact tail
  · exact .step hstep

private theorem coreStep_done_of_executeStep_returned
    {impl : ExternalImpl} {last : MachineState} {obs : Observation} {v : Value}
    (done : executeStep impl last = .done obs)
    (returned : obs.outcome = .returned v) :
    coreStep last = .done obs := by
  unfold executeStep at done
  cases hcore : coreStep last with
  | next _ => simp [hcore] at done
  | done _ =>
      simp only [hcore, ExecResult.done.injEq] at done
      subst done
      rfl
  | external request waiting =>
      simp only [hcore] at done
      cases hcall : impl.call request waiting.runtime with
      | ok _ => simp [hcall] at done
      | error _ =>
          simp only [hcall, ExecResult.done.injEq] at done
          subst done
          simp [observe] at returned

/-- Along any executable `ExecSteps` path, zero external events are appended if and only if
every transition along the path is an internal `coreStep` transition. -/
theorem execSteps_zero_events_iff_coreSteps
    {impl : ExternalImpl} {n : Nat} {start final : MachineState}
    (steps : ExecSteps impl n start final) :
    final.runtime.trace = start.runtime.trace ↔ CoreSteps n start final := by
  constructor
  · intro htrace
    induction steps with
    | refl s => exact .refl s
    | @step count first second last head tail ih =>
        unfold executeStep at head
        cases hcore : coreStep first with
        | next nextState =>
            simp only [hcore, ExecResult.next.injEq] at head
            subst head
            have hstepTrace := (coreStep_next_preserves_world_trace hcore).2
            exact .step hcore (ih (htrace.trans hstepTrace.symm))
        | done _ =>
            simp [hcore] at head
        | external request waiting =>
            simp only [hcore] at head
            cases hcall : impl.call request waiting.runtime with
            | error _ => simp [hcall] at head
            | ok response =>
                simp only [hcall, ExecResult.next.injEq] at head
                subst head
                obtain ⟨_, hinc, _⟩ := externalStep_appends_one_event (response := response) hcore
                obtain ⟨tailSuffix, _, _, _, htailTrace, _⟩ := execSteps_trace_decomposition tail
                have hsz : last.runtime.trace.size = first.runtime.trace.size :=
                  congrArg Array.size htrace
                rw [htailTrace, Array.size_append, hinc] at hsz
                omega
  · intro hcore
    exact (coreSteps_preserves_world_trace hcore).2

private theorem first_coreStep_event_bound
    {impl : ExternalImpl} {start bodyState : MachineState} {fuel : Nat} {obs : Observation}
    (entry : coreStep start = .next bodyState)
    (ran : run fuel impl start = .done obs) :
    ∃ (n : Nat) (last : MachineState) (suffix : Array ExternalEvent),
      ExecSteps impl n bodyState last ∧
      ExecSteps impl (n + 1) start last ∧
      executeStep impl last = .done obs ∧
      obs.trace = start.runtime.trace ++ suffix ∧
      suffix.size ≤ n ∧
      n + 2 ≤ fuel ∧
      suffix.size + 2 ≤ fuel ∧
      (suffix.size = 0 → obs.world = start.runtime.world) ∧
      (suffix.size = 0 ↔ CoreSteps (n + 1) start last) ∧
      (suffix.size = 0 ↔ CoreSteps n bodyState last) := by
  have hfirst := executeStep_of_coreStep_next impl entry
  have hrt := coreStep_next_preserves_world_trace entry
  cases fuel with
  | zero => cases ran
  | succ fuel =>
      have bodyRun : run fuel impl bodyState = .done obs :=
        (run_succ_eq hfirst fuel).symm.trans ran
      obtain ⟨n, hlt, last, bodySteps, done⟩ := SourceFuel.done_iff.mp bodyRun
      have fullSteps : ExecSteps impl (n + 1) start last := .step hfirst bodySteps
      obtain ⟨suffix, _, _, hle, hbodyTrace, hbodyWorld⟩ := execSteps_trace_decomposition bodySteps
      obtain ⟨hdw, hdt⟩ := executeStep_done_preserves_world_trace done
      have hobsTrace : obs.trace = start.runtime.trace ++ suffix := by
        rw [hdt, hbodyTrace, hrt.2]
      have hzeroWorld : suffix.size = 0 → obs.world = start.runtime.world := fun h0 => by
        rw [hdw, hbodyWorld h0, hrt.1]
      have hzeroBody : suffix.size = 0 ↔ CoreSteps n bodyState last := by
        rw [← execSteps_zero_events_iff_coreSteps bodySteps]
        constructor
        · intro h0
          have hempty : suffix = #[] := Array.eq_empty_of_size_eq_zero h0
          simpa [hempty] using hbodyTrace
        · intro heq
          have hsz := congrArg Array.size (heq.symm.trans hbodyTrace)
          simp only [Array.size_append] at hsz
          omega
      have hzeroFull : suffix.size = 0 ↔ CoreSteps (n + 1) start last :=
        hzeroBody.trans (coreSteps_succ_iff entry).symm
      exact ⟨n, last, suffix, bodySteps, fullSteps, done, hobsTrace, hle,
        by omega, by omega, hzeroWorld, hzeroFull, hzeroBody⟩

/-- Sharp external-event bound and internal-path characterization for exact positive-arity
named code entry from an arbitrary runtime state `rt`. Because the first transition enters
the declaration body via an internal `coreStep` and termination consumes one final fuel unit,
at most `fuel - 2` external events can occur (`suffix.size + 2 ≤ fuel`). -/
theorem named_code_entry_event_bound
    {p : Fir.LeanIR.ImpureProgram} {name : Name} {d : LCNF.Decl .impure}
    {body : LCNF.Code .impure} {impl : ExternalImpl} {args : Array Value}
    {rt : RuntimeState} {env : Env} {fuel : Nat} {obs : Observation}
    (found : p.findDecl? name = some d)
    (code : d.value = .code body)
    (positive : 0 < d.params.size)
    (bound : bindParams d.params args = .ok env)
    (ran : runProgram fuel impl p name args rt = .done obs) :
    ∃ (n : Nat) (last : MachineState) (suffix : Array ExternalEvent),
      ExecSteps impl n { program := p, control := .code body, env, runtime := rt } last ∧
      ExecSteps impl (n + 1) (initialState p name args rt) last ∧
      executeStep impl last = .done obs ∧
      obs.trace = rt.trace ++ suffix ∧
      suffix.size ≤ n ∧
      n + 2 ≤ fuel ∧
      suffix.size + 2 ≤ fuel ∧
      (suffix.size = 0 → obs.world = rt.world) ∧
      (suffix.size = 0 ↔ CoreSteps (n + 1) (initialState p name args rt) last) ∧
      (suffix.size = 0 ↔
        CoreSteps n { program := p, control := .code body, env, runtime := rt } last) :=
  first_coreStep_event_bound
    (coreStep_initialState_code_iff.mpr ⟨d, found, code, positive, bound⟩) ran

/-- Sharp external-event bound and internal-path characterization for a selected
`ConcreteSupportedExport` entered at positive arity from an arbitrary runtime state `rt`,
reusing `NamedTransport.enter_export`. -/
theorem export_entry_event_bound
    {p : Fir.LeanIR.ImpureProgram} {name : Name} {ctx : Fir.Wasm.Context}
    {body : LCNF.Code .impure} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {impl : ExternalImpl} {args : Array Value} {rt : RuntimeState} {env : Env}
    {fuel : Nat} {obs : Observation}
    (spec : ConcreteSupportedExport p ctx body sym fn target hosts name.toString)
    (selected : spec.sourceDeclaration.name = name)
    (positive : 0 < spec.sourceDeclaration.params.size)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env)
    (ran : runProgram fuel impl p name args rt = .done obs) :
    ∃ (n : Nat) (last : MachineState) (suffix : Array ExternalEvent),
      ExecSteps impl n (sourceCodeState ctx rt env body) last ∧
      ExecSteps impl (n + 1) (initialState p name args rt) last ∧
      executeStep impl last = .done obs ∧
      obs.trace = rt.trace ++ suffix ∧
      suffix.size ≤ n ∧
      n + 2 ≤ fuel ∧
      suffix.size + 2 ≤ fuel ∧
      (suffix.size = 0 → obs.world = rt.world) ∧
      (suffix.size = 0 ↔ CoreSteps (n + 1) (initialState p name args rt) last) ∧
      (suffix.size = 0 ↔ CoreSteps n (sourceCodeState ctx rt env body) last) :=
  first_coreStep_event_bound (enter_export spec selected positive bound rt) ran

/-- For a returning positive-arity export invocation (`obs.outcome = .returned v`), the terminal
step is also a pure `coreStep`, so zero appended external events characterize pure core
evaluation from entry to termination. -/
theorem export_entry_returned_event_bound
    {p : Fir.LeanIR.ImpureProgram} {name : Name} {ctx : Fir.Wasm.Context}
    {body : LCNF.Code .impure} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {impl : ExternalImpl} {args : Array Value} {rt : RuntimeState} {env : Env}
    {fuel : Nat} {obs : Observation} {v : Value}
    (spec : ConcreteSupportedExport p ctx body sym fn target hosts name.toString)
    (selected : spec.sourceDeclaration.name = name)
    (positive : 0 < spec.sourceDeclaration.params.size)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env)
    (ran : runProgram fuel impl p name args rt = .done obs)
    (returned : obs.outcome = .returned v) :
    ∃ (n : Nat) (last : MachineState) (suffix : Array ExternalEvent),
      ExecSteps impl n (sourceCodeState ctx rt env body) last ∧
      ExecSteps impl (n + 1) (initialState p name args rt) last ∧
      coreStep last = .done obs ∧
      obs.trace = rt.trace ++ suffix ∧
      suffix.size ≤ n ∧
      n + 2 ≤ fuel ∧
      suffix.size + 2 ≤ fuel ∧
      (suffix.size = 0 → obs.world = rt.world) ∧
      (suffix.size = 0 ↔ CoreSteps (n + 1) (initialState p name args rt) last) ∧
      (suffix.size = 0 ↔ CoreSteps n (sourceCodeState ctx rt env body) last) ∧
      (suffix.size = 0 ↔
        ∃ m final, CoreSteps (m + 1) (initialState p name args rt) final ∧
          coreStep final = .done obs) := by
  obtain ⟨n, last, suffix, bodySteps, fullSteps, done, htrace, hle, hnfuel, hsfuel,
    hworld, hfull, hbody⟩ := export_entry_event_bound spec selected positive bound ran
  have hcoreDone : coreStep last = .done obs :=
    coreStep_done_of_executeStep_returned done returned
  refine ⟨n, last, suffix, bodySteps, fullSteps, hcoreDone, htrace, hle, hnfuel, hsfuel,
    hworld, hfull, hbody, ?_⟩
  constructor
  · intro h0
    exact ⟨n, last, hfull.mp h0, hcoreDone⟩
  · rintro ⟨_, final, hsteps, hdone⟩
    have htr := (coreSteps_preserves_world_trace hsteps).2
    have hobsTr := (executeStep_done_preserves_world_trace
      (impl := impl) (s := final) (obs := obs) (by simp [executeStep, hdone])).2
    have hsz := congrArg Array.size (htrace.symm.trans (hobsTr.trans htr))
    simp only [Array.size_append, initialState] at hsz
    omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
