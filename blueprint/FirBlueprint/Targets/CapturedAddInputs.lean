import FirBlueprint.Targets.CapturedLengthSpine

/-! Recover operands of a saturated addition from any returning continuation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open private validationExternals from Fir.Validation.LCNF
open private invokeSaturated from FirBlueprint.Targets.CoreFragmentExecution

namespace FirBlueprint.Targets.CapturedRealAlgorithms

theorem additionRequired {start : MachineState} {fuel obs result}
    {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure} {args left right}
    {target : LCNF.Decl .impure} {metadata : Lean.ExternAttrData} {env : Env}
    (source : start.control = .code (.let decl tail))
    (call : decl.value = .fap ``Nat.add args)
    (evaluated : evalArgs start.env args = .ok #[left, right])
    (found : start.program.findDecl? ``Nat.add = some target)
    (external : target.value = .extern metadata)
    (positive : 0 < target.params.size)
    (bound : bindParams target.params #[left, right] = .ok env)
    (done : run fuel validationExternals start = .done obs)
    (returned : obs.outcome = .returned result) :
    ∃ a b, NatArgument start.runtime left a ∧ NatArgument start.runtime right b := by
  let staged := { pushBindFrame start decl tail with control := .invokeName ``Nat.add #[left, right] }
  let waiting := { staged with env, joins := [] }
  let request : ExternalRequest := {
    name := ``Nat.add, args := #[left, right],
    paramTypes := target.params.map (·.type), resultType := target.type }
  have classified : coreStep staged = .external request waiting := by
    have enter := invokeSaturated (state := staged) rfl found positive bound
    rw [external] at enter
    exact enter
  have enough := SourceFuel.done_mono (more := 2 + fuel) done (by omega)
  rw [show 2 + fuel = fuel + 1 + 1 by omega, run,
    natAddSourceStage _ _ _ _ _ _ source call evaluated] at enough
  change run (fuel + 1) validationExternals staged = .done obs at enough
  rw [run, executeStep, classified] at enough
  cases called : validationExternals.call request waiting.runtime with
  | error =>
    simp only [called] at enough
    cases enough
    contradiction
  | ok response =>
    obtain ⟨a, b, ⟨_, l, r, eq, lhs, rhs⟩, _⟩ := (validation_natAdd_iff (request := request) rfl).mp called
    change #[left, right] = #[l, r] at eq
    cases eq
    exact ⟨a, b, lhs, rhs⟩

end FirBlueprint.Targets.CapturedRealAlgorithms
