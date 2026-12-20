import FirBlueprint.Targets.NatFragmentConstant
import FirBlueprint.Targets.NatFragmentFuel

/-! Inspect the emitted constant export directly on arbitrary slots
and store. The immediate literal clears the failure flag only. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}


namespace Constant

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

attribute [local cbv_opaque] Wasm.runTail Wasm.execOne Wasm.run Wasm.exec
attribute [local cbv_eval] Wasm.run.eq_1 Wasm.exec.eq_1 Wasm.exec.eq_2 Wasm.execOne.eq_def

private def Check (sym : Fir.Wasm.Module) (st : Wasm.Store Host) (x y : Wasm.Value) : Prop :=
  match FirTalos.adapt sym, resolveHosts sym with
  | .ok target, .ok hosts =>
    target.wasmModule.findExport (`seven).toString = some 2 ∧
    Wasm.run 1 target.wasmModule 2 st [y,x] hosts.env = .Success [.i32 15] (clearFailure st)
  | _, _ => False

private theorem check (lower : lowerSupported prog = .ok sym)
    (valid : validateModule sym = .ok ()) (st : Wasm.Store Host) (x y : Wasm.Value) :
    Check sym st x y := by
  obtain ⟨k, rfl, compatible⟩ := layout lower
  simp only [Check, FirTalos.adapt, resolveHosts, valid, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases k <;> cases compatible <;> cbv


theorem invocation :
    ∃ sym target hosts,
      lowerSupported prog = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      target.wasmModule.findExport (`seven).toString = some 2 ∧
      ¬ ConcreteStructuredCurrentStepAddressSpaceSafety prog sym target hosts Provider.addOnly ∧
      ∀ (st : Wasm.Store Host) x y gas values last,
        Wasm.run gas target.wasmModule 2 st [y,x] hosts.env = .Success values last ↔
          0 < gas ∧ values = [.i32 15] ∧ last = clearFailure st := by
  obtain ⟨p, sym, target, hosts, lower, valid, adapt, resolve, _⟩ :=
    Provider.Generated.ofProgram source canonical
  have computed (st : Wasm.Store Host) (x y : Wasm.Value) :
      target.wasmModule.findExport (`seven).toString = some 2 ∧
      Wasm.run 1 target.wasmModule 2 st [y,x] hosts.env = .Success [.i32 15] (clearFailure st) := by
    have result := check lower valid st x y
    rwa [Check, adapt, resolve] at result
  have found := (computed (initialStore sym target.wasmModule) (.i32 0) (.i32 0)).1
  refine ⟨_, _, _, lower, valid, adapt, resolve, found,
    Provider.noUniform source canonical lower adapt resolve, ?_⟩
  rintro st x y (_ | gas) values last
  · exact iff_of_false ((p.oneFuel lower adapt found st [y,x] hosts.env 0).2 values last)
      (by simp)
  · rw [(p.oneFuel lower adapt found st [y,x] hosts.env gas).1, (computed st x y).2]
    simp [eq_comm]

end Constant

end FirBlueprint.Targets.NatFragment
