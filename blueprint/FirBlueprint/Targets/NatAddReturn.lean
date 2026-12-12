import FirBlueprint.Targets.NatAddPreservation
import FirBlueprint.Targets.SourceFuel

/-! A raw successful invocation of the retained Nat.add capture determines
the two mathematical operands, the exact fuel bound and the observation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatAddRun

variable {rt : RuntimeState} {u v value : Value} {fuel : Nat} {obs : Observation}

theorem recovered (evaluation : ExecEvaluates validationExternals
    (initialState natAddProgram natAddDeclaration.name #[u, v] rt) obs)
    (returned : obs.outcome = .returned value) :
    ∃ a b, NatArgument rt u a ∧ NatArgument rt v b := by
  let entered : MachineState := {
    program := natAddProgram
    control := .code (.let natAddCall (.return natAddCall.fvarId))
    env := bind (bind [] natAddLeftParameter.fvarId u) natAddRightParameter.fvarId v
    runtime := rt }
  let staged : MachineState :=
    { pushBindFrame entered natAddCall (.return natAddCall.fvarId) with
      control := .invokeName ``Nat.add #[u, v] }
  let request : ExternalRequest := {
    name := ``Nat.add
    paramTypes := natAddExternalDeclaration.params.map (·.type)
    resultType := natAddExternalDeclaration.type
    args := #[u, v] }
  let waiting : MachineState := { staged with
    env := bind (bind [] natAddExternalLeftParameter.fvarId u) natAddExternalRightParameter.fvarId v }
  have invoked : coreStep staged = .external request waiting := rfl
  obtain ⟨n, all⟩ := SourceFuel.evaluates_iff_eventually_done.mp evaluation
  have enough := all (n + 3) (by omega)
  simp only [run, natAddNamedEntryStep, natAddCapturedCallStage] at enough
  change run (n + 1) validationExternals staged = .done obs at enough
  cases called : validationExternals.call request waiting.runtime with
  | error err =>
    simp [run, executeStep, invoked, called] at enough
    subst obs
    contradiction
  | ok response =>
    obtain ⟨a, b, ⟨_, l, r, arguments, left, right⟩, _⟩ :=
      (validation_natAdd_iff (request := request) rfl).mp called
    change #[u, v] = #[l, r] at arguments
    simp at arguments
    obtain ⟨rfl, rfl⟩ := arguments
    exact ⟨a, b, left, right⟩

theorem named_iff (returned : obs.outcome = .returned value) :
    runProgram fuel validationExternals natAddProgram natAddDeclaration.name #[u, v] rt = .done obs ↔
      6 ≤ fuel ∧ ∃ a b, NatArgument rt u a ∧ NatArgument rt v b ∧
        obs = ReturnedObservation (natAddCapturedFinalRuntime rt u v a b)
          (natAddCapturedFinalValue rt a b) := by
  constructor
  · intro done
    obtain ⟨a, b, left, right⟩ := recovered (run_done_sound _ _ _ _ done) returned
    obtain ⟨steps, terminal, _⟩ := natAddCapturedExecution rt u v a b left right
    obtain ⟨enough, eq⟩ := (SourceFuel.result_iff steps terminal).mp done
    exact ⟨enough, a, b, left, right, eq⟩
  · rintro ⟨enough, a, b, left, right, rfl⟩
    obtain ⟨steps, terminal, _⟩ := natAddCapturedExecution rt u v a b left right
    exact (SourceFuel.result_iff steps terminal).mpr ⟨enough, rfl⟩

end FirBlueprint.Targets.NatAddRun
