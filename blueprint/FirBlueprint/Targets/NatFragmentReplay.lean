import FirBlueprint.Targets.NatFragmentSite
import FirBlueprint.Targets.SourceFuel

/-! Recover the exact two operands and the restored continuation of a
successful addition from the source run, without an entry typing premise. -/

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

variable {s t : MachineState}

def Returns (obs : Observation) (s : MachineState) : Prop :=
  ExecEvaluates validationExternals s obs ∧ ∃ value, obs.outcome = .returned value

theorem Returns.next (ok : Returns obs s) (step : executeStep validationExternals s = .next t) :
    Returns obs t := by
  obtain ⟨⟨n, last, steps, terminal⟩, returned⟩ := ok
  cases steps with
  | refl => rw [step] at terminal; contradiction
  | step h rest =>
    cases ExecResult.next.inj (h.symm.trans step)
    exact ⟨⟨_, _, rest, terminal⟩, returned⟩

theorem Returns.noFault (ok : Returns obs s) {other : MachineState} {fault : RuntimeFault}
    (failed : executeStep validationExternals s = .done (observe other (.fault fault))) : False := by
  obtain ⟨⟨n, last, steps, terminal⟩, _, returned⟩ := ok
  cases steps with
  | refl => rw [failed] at terminal; cases terminal; contradiction
  | step h _ => rw [failed] at h; contradiction

theorem EntryProfile.replayAdd (p : EntryProfile program entryName)
    {decl : LCNF.LetDecl .impure} {x y : FVarId}
    (op : decl.value = .fap ``Nat.add #[.fvar x, .fvar y])
    (ok : Returns obs (bodyState program rt env (.let decl code))) :
    ∃ u v a b staged resumed,
      evalArgs env #[.fvar x, .fvar y] = .ok #[u, v] ∧
      NatArgument rt u a ∧ NatArgument rt v b ∧
      executeStep validationExternals (bodyState program rt env (.let decl code)) = .next staged ∧
      staged.control = .invokeName ``Nat.add #[u, v] ∧
      executeStep validationExternals staged = .next resumed ∧
      resumed.control = .yielded (literal rt (.nat (a + b))).2 ∧
      executeStep validationExternals resumed = .next
        (bodyState program (additionRuntime rt u v (a + b))
          (bind env decl.fvarId (literal rt (.nat (a + b))).2) code) := by
  let before := bodyState program rt env (.let decl code)
  have both : ∃ u v, evalArgs env #[.fvar x, .fvar y] = .ok #[u, v] := by
    cases ex : lookup env x with
    | none =>
      exact False.elim (ok.noFault (other := before) (fault := .unknownVar x) (by
        simp [before, executeStep, coreStep, evalLetValue, bodyState, op, evalArgs, evalArg, ex,
          Bind.bind, Except.bind, fail]))
    | some u =>
      cases ey : lookup env y with
      | none =>
        exact False.elim (ok.noFault (other := before) (fault := .unknownVar y) (by
          simp [before, executeStep, coreStep, evalLetValue, bodyState, op, evalArgs, evalArg, ex, ey,
            Bind.bind, Except.bind, fail]))
      | some v =>
        exact ⟨u, v, by simp [evalArgs, evalArg, ex, ey, Bind.bind, Except.bind,
          pure, Except.pure, Functor.map, Except.map]⟩
  obtain ⟨u, v, args⟩ := both
  let staged := { pushBindFrame before decl code with control := .invokeName ``Nat.add #[u, v] }
  let waiting := { staged with env := bind (bind [] p.externalLeft.fvarId u) p.externalRight.fvarId v }
  let request := additionRequest u v
  have stage : executeStep validationExternals before = .next staged := by
    simp [before, staged, bodyState, executeStep, coreStep, evalLetValue, op, args,
      Bind.bind, Except.bind, pure, Except.pure]
  have invoke : coreStep staged = .external request waiting := by
    simp [staged, waiting, before, request, bodyState, coreStep, invokeDecl, p.findExternal,
      p.externalParams, p.externalValue, p.externalType, p.externalLeftType, p.externalRightType,
      bindParams, pushBindFrame, natAddExternalOperation, FirTalos.ExternalOperation.request]
  cases called : validationExternals.call request waiting.runtime with
  | error err =>
    exact False.elim ((ok.next stage).noFault (other := waiting) (fault := err)
      (by rw [executeStep, invoke]; simp only [called]))
  | ok response =>
    obtain ⟨a, b, ⟨_, l, r, eq, left, right⟩, responseEq⟩ :=
      (validation_natAdd_iff (request := request) rfl).mp called
    change #[u, v] = #[l, r] at eq
    simp at eq
    obtain ⟨rfl, rfl⟩ := eq
    subst response
    let resumed := resumeExternal request waiting (semanticNaturalExternalResponse rt (a + b))
    refine ⟨u, v, a, b, staged, resumed, args, left, right, stage, rfl, ?_, rfl, rfl⟩
    simp only [executeStep, invoke, called]
    rfl

end FirBlueprint.Targets.NatFragment
