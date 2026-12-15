import FirBlueprint.Targets.NamedFirstStep
import FirBlueprint.Targets.NamedSteps
import FirBlueprint.Targets.SourceMeter
import FirBlueprint.Targets.UnifiedMeter

/-! Positive-fuel entry bridge at exact zero cost for arbitrary source meters
and charged paths, specialized to FIR's `localCharge?`, and `LocalCharge` on direct saturated positive-arity named invocations. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem executeStep_initialState_saturated
    {impl : ExternalImpl} {program : ImpureProgram} {name : Name}
    {decl : LCNF.Decl .impure} {body : LCNF.Code .impure}
    {args : Array Value} {runtime : RuntimeState} {env : Env}
    (found : program.findDecl? name = some decl)
    (code : decl.value = .code body)
    (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env) :
    executeStep impl (initialState program name args runtime) =
      .next { program, runtime, env, control := .code body } :=
  executeStep_of_coreStep_next _
    (coreStep_initialState_code_iff.mpr ⟨_, found, code, positive, bound⟩)

/-- A single advancing transition whose meter charge is `0` shifts
`SourceMeter.measure` by one unit of fuel with the exact same result,
including rejection, exhaustion with its full residual state, terminal
observations, and total bytes. -/
theorem measure_succ_of_zero_step
    {impl : ExternalImpl} {meter : SourceMeter.Meter}
    {start body : MachineState} {fuel : Nat}
    (step : executeStep impl start = .next body)
    (zero : meter start = some 0) :
    SourceMeter.measure impl meter (fuel + 1) start =
      SourceMeter.measure impl meter fuel body := by
  rw [SourceMeter.measure, step]
  simp only [Bind.bind, Option.bind, zero]
  cases SourceMeter.measure impl meter fuel body with
  | none => rfl
  | some result =>
    obtain ⟨out, rest⟩ := result
    simp [Pure.pure]

/-- When an advancing transition admits charge `0` and no other charge,
`SourceMeter.ChargedSteps` from `start` of length `count + 1` is equivalent
to `SourceMeter.ChargedSteps` from `body` of length `count` at the exact
same total cost `bytes`. -/
theorem chargedSteps_succ_iff_of_zero_step
    {impl : ExternalImpl} {charge : MachineState → Nat → Prop}
    {start body last : MachineState} {count bytes : Nat}
    (step : executeStep impl start = .next body)
    (zero : ∀ cost, charge start cost ↔ cost = 0) :
    SourceMeter.ChargedSteps impl charge (count + 1) bytes start last ↔
      SourceMeter.ChargedSteps impl charge count bytes body last := by
  constructor
  · intro steps
    cases steps with
    | step advance paid rest =>
      cases ExecResult.next.inj (step.symm.trans advance)
      have hc := (zero _).mp paid
      subst hc
      simpa using rest
  · intro rest
    rw [← Nat.zero_add bytes]
    exact .step step ((zero 0).mpr rfl) rest

/-- Exact-meter form of the `SourceMeter.ChargedSteps` entry bridge: exactness
at the advancing step turns `meter start = some 0` into uniqueness of the zero
charge. -/
theorem chargedSteps_succ_iff_of_exact_meter
    {impl : ExternalImpl} {meter : SourceMeter.Meter}
    {charge : MachineState → Nat → Prop}
    {start body last : MachineState} {count bytes : Nat}
    (exactMeter : SourceMeter.Exact impl meter charge)
    (step : executeStep impl start = .next body)
    (zero : meter start = some 0) :
    SourceMeter.ChargedSteps impl charge (count + 1) bytes start last ↔
      SourceMeter.ChargedSteps impl charge count bytes body last := by
  refine chargedSteps_succ_iff_of_zero_step step fun cost => ?_
  rw [← exactMeter step, zero]
  simp [eq_comm]

/-- FIR's executable meter charges `0` at every named invocation entry
(`control = .invokeName name args`). -/
theorem localCharge?_initialState
    (program : ImpureProgram) (name : Name) (args : Array Value)
    (runtime : RuntimeState := {}) :
    localCharge? (initialState program name args runtime) = some 0 :=
  rfl

/-- Direct saturated positive-arity named entry under FIR's `localCharge?`
agrees with body metering at one less unit of fuel for every external
implementation, preserving rejection, exhaustion, observations, and bytes. -/
theorem measure_localCharge?_saturated_succ
    {impl : ExternalImpl} {program : ImpureProgram} {name : Name}
    {decl : LCNF.Decl .impure} {body : LCNF.Code .impure}
    {args : Array Value} {runtime : RuntimeState} {env : Env} {fuel : Nat}
    (found : program.findDecl? name = some decl)
    (code : decl.value = .code body)
    (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env) :
    SourceMeter.measure impl localCharge? (fuel + 1) (initialState program name args runtime) =
      SourceMeter.measure impl localCharge? fuel
        { program, runtime, env, control := .code body } :=
  measure_succ_of_zero_step
    (executeStep_initialState_saturated found code positive bound)
    (localCharge?_initialState program name args runtime)

/-- Exact `SourceMeter.ChargedSteps` bridge for FIR's `LocalCharge` on a direct
saturated positive-arity named invocation, for every external implementation. -/
theorem chargedSteps_localCharge_saturated_succ_iff
    {impl : ExternalImpl} {program : ImpureProgram} {name : Name}
    {decl : LCNF.Decl .impure} {body : LCNF.Code .impure}
    {args : Array Value} {runtime : RuntimeState} {env : Env}
    {last : MachineState} {count bytes : Nat}
    (found : program.findDecl? name = some decl)
    (code : decl.value = .code body)
    (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env) :
    SourceMeter.ChargedSteps impl LocalCharge (count + 1) bytes
        (initialState program name args runtime) last ↔
      SourceMeter.ChargedSteps impl LocalCharge count bytes
        { program, runtime, env, control := .code body } last :=
  chargedSteps_succ_iff_of_zero_step
    (executeStep_initialState_saturated found code positive bound)
    (fun _ => Iff.rfl)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
