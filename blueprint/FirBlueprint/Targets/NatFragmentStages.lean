import FirBlueprint.Targets.NatFragmentRealizes

/-! Inspect the actual transitions with arbitrary declaration types and
external metadata. The request keeps the original parameter and result types. -/

open FirBlueprint.Targets.UnifiedFragment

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


namespace Source

variable {q : Shape program entryName} {impl : ExternalImpl} {decl : LCNF.LetDecl .impure}
  {x y : FVarId} {u v : Value} {a b : Nat}

def stage (program : Fir.LeanIR.ImpureProgram) (rt : RuntimeState) (env : Env)
    (id : FVarId) (tail : LCNF.Code .impure) (u v : Value) : MachineState :=
  { program, runtime := rt, env, control := .invokeName ``Nat.add #[u, v]
    frames := [.bind id tail env []] }

def resume (program : Fir.LeanIR.ImpureProgram) (rt : RuntimeState) (env external : Env)
    (id : FVarId) (tail : LCNF.Code .impure) (value : Value) : MachineState :=
  { program, runtime := rt, env := external, control := .yielded value
    frames := [.bind id tail env []] }

def Shape.externalEnv (q : Shape program entryName) (u v : Value) : Env :=
  bind (bind [] q.x.fvarId u) q.y.fvarId v

theorem Shape.enter (q : Shape program entryName) :
    executeStep impl (initialState program entryName #[u, v] rt) =
      .next (bodyState program rt (bind (bind [] q.left.fvarId u) q.right.fvarId v) q.body) := by
  simp [executeStep, initialState, coreStep, invokeDecl, q.entryFound, q.params, q.code,
    bindParams, bodyState]

theorem materialize {n : Nat} (op : decl.value = .lit (.nat n)) :
    executeStep impl (bodyState program rt env (.let decl code)) =
      .next (bodyState program (literal rt (.nat n)).1
        (bind env decl.fvarId (literal rt (.nat n)).2) code) ∧
    localCharge? (bodyState program rt env (.let decl code)) = some (naturalAllocationBytes n) := by
  exact ⟨by simp [executeStep, coreStep, bodyState, evalLetValue, op, pure, Except.pure],
    by simp [localCharge?, bodyState, letCharge?, directCharge?, directLetAllocationCost, op]⟩

theorem operands (readX : lookup env x = some u) (readY : lookup env y = some v) :
    evalArgs env #[.fvar x, .fvar y] = .ok #[u, v] := by
  simp [evalArgs, evalArg, readX, readY, Bind.bind, Except.bind, pure, Except.pure,
    Functor.map, Except.map]

theorem Shape.prepare (q : Shape program entryName)
    (op : decl.value = .fap ``Nat.add #[.fvar x, .fvar y])
    (args : evalArgs env #[.fvar x, .fvar y] = .ok #[u, v])
    (left : NatArgument rt u a) (right : NatArgument rt v b) :
    executeStep impl (bodyState program rt env (.let decl code)) =
      .next (stage program rt env decl.fvarId code u v) ∧
    localCharge? (bodyState program rt env (.let decl code)) =
      some (naturalAllocationBytes (a + b)) := by
  constructor
  · simp [stage, bodyState, executeStep, coreStep, evalLetValue, op, args, pushBindFrame,
      Bind.bind, Except.bind, pure, Except.pure]
  · obtain ⟨_, handler⟩ := q.primitive
    simp only [localCharge?, bodyState, letCharge?, op, q.externalFound, handler, args]
    exact externalCharge?_iff.mpr (ExternalInputs.nat (op := .add) rfl left right)

theorem Shape.invoke (q : Shape program entryName) (provider : ProvidesAdd impl)
    (left : NatArgument rt u a) (right : NatArgument rt v b) :
    executeStep impl (stage program rt env x code u v) =
      .next (resume program (additionRuntime rt u v (a + b)) env (q.externalEnv u v)
        x code (literal rt (.nat (a + b))).2) := by
  let req : ExternalRequest := {
    name := ``Nat.add, paramTypes := q.external.params.map (·.type)
    resultType := q.external.type, args := #[u, v] }
  let waiting := { stage program rt env x code u v with env := q.externalEnv u v }
  have transition : coreStep (stage program rt env x code u v) = .external req waiting := by
    obtain ⟨_, handler⟩ := q.primitive
    simp [coreStep, invokeDecl, stage, req, waiting, externalEnv, q.externalFound,
      q.formals, handler, bindParams]
  have ok : impl.call req waiting.runtime = .ok (semanticNaturalExternalResponse rt (a + b)) :=
    provider (rt := rt) (a := a) (b := b) ⟨rfl, u, v, rfl, left, right⟩
  rw [executeStep, transition]
  simp only [ok]
  rfl

end Source

end FirBlueprint.Targets.NatFragment
