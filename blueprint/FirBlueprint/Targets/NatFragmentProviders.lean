import FirBlueprint.Targets.NatFragmentPrefixes

/-! Any two handlers realizing addition are interchangeable on this
fragment, down to the machine state exposed by fuel exhaustion. -/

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

variable {base : RuntimeState} {a b : Nat} {q : Shape program entryName}
  {steps cost : Nat} {s : MachineState} {impl other : ExternalImpl}

theorem Invariant.sameStep (h : Invariant q base a b steps cost s)
    (first : ProvidesAdd impl) (second : ProvidesAdd other) :
    executeStep impl s = executeStep other s := by
  cases h with
  | start bounded left right => rw [q.enter, q.enter]
  | staged pos bindings left right total prediction =>
    rw [q.invoke first left right, q.invoke second left right]
  | resumed | finish => rfl
  | @body produced code forms rt env pos bindings prediction =>
    cases pos.checked with
    | @ret _ id owned =>
      obtain ⟨v, read, arg⟩ := bindings.meaning.read id (List.mem_append_right _ owned)
      simp [executeStep, coreStep, bodyState, lookupValue, read]
    | literal op _ _ => rw [(materialize op).1, (materialize op).1]
    | @add _ decl tail x y op l r _ _ =>
      obtain ⟨u, readX, left⟩ := bindings.meaning.read x l
      obtain ⟨v, readY, right⟩ := bindings.meaning.read y r
      rw [(q.prepare op (operands readX readY) left right).1,
        (q.prepare op (operands readX readY) left right).1]

theorem Invariant.sameRun (h : Invariant q base a b steps cost s)
    (first : ProvidesAdd impl) (second : ProvidesAdd other) (fuel : Nat) :
    run fuel impl s = run fuel other s ∧
    SourceMeter.measure impl localCharge? fuel s = SourceMeter.measure other localCharge? fuel s := by
  induction fuel generalizing steps cost s with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    rw [run, run, SourceMeter.measure, SourceMeter.measure, h.sameStep first second]
    cases step : executeStep other s with
    | done => exact ⟨rfl, rfl⟩
    | next next =>
      obtain ⟨_, _, _, _, _, _, after⟩ := h.preserve second step
      obtain ⟨raw, measured⟩ := ih after
      simp only [raw, measured, and_self]

theorem providerIndependence (source : SourceProgram program entryName)
    (first : ProvidesAdd impl) (second : ProvidesAdd other)
    (bounded : Below rt) {u v} (left : NatArgument rt u a) (right : NatArgument rt v b)
    (fuel : Nat) :
    runProgram fuel impl program entryName #[u,v] rt = runProgram fuel other program entryName #[u,v] rt ∧
    SourceMeter.measure impl localCharge? fuel (initialState program entryName #[u,v] rt) =
      SourceMeter.measure other localCharge? fuel (initialState program entryName #[u,v] rt) := by
  obtain ⟨q⟩ := shape source
  exact (Invariant.start (q := q) bounded left right).sameRun first second fuel

end Source

end FirBlueprint.Targets.NatFragment
