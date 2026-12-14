import FirBlueprint.Targets.DispatchSourceEntry

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem execSteps_same_count
    {impl : ExternalImpl} {n : Nat} {start s₁ s₂ : MachineState}
    (h₁ : ExecSteps impl n start s₁) (h₂ : ExecSteps impl n start s₂) :
    s₁ = s₂ := by
  induction h₁ with
  | refl _ =>
      cases h₂
      rfl
  | step head₁ _ ih =>
      cases h₂ with
      | step head₂ tail₂ =>
          rw [head₁] at head₂
          cases head₂
          exact ih tail₂

/-- Exact four-step source execution for a resolved saturated closure call whose
callee body is a parameter projection `.return id`: two steps enter the callee
via `takeClosureApplication`, one step yields the value bound to `id` in
`r.calleeEnv`, and one step returns through the caller's bind frame to `.code k`
with `runtime := consumed`, `env := bind sourceEnv decl.fvarId value`, and
unchanged `callerJoins` and `callerFrames`. -/
theorem projection_source_four
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    {rt consumed : RuntimeState}
    (site : SaturatedClosureCallSite context decl sourceEnv)
    (r : SaturatedClosureCallResolution context rt site)
    (take : Fir.LeanIR.Impure.takeClosureApplication rt r.location =
      .ok (consumed, r.function, r.arity, r.captures))
    {id : FVarId} {value : Value}
    (body : r.calleeCode = .return id)
    (found : lookup r.calleeEnv id = some value)
    (impl : ExternalImpl) (k : LCNF.Code .impure)
    (callerJoins : JoinEnv) (callerFrames : List Frame) :
    ExecSteps impl 4
      { program := context.program
        control := .code (.let decl k)
        env := sourceEnv
        joins := callerJoins
        frames := callerFrames
        runtime := rt }
      { program := context.program
        control := .code k
        env := bind sourceEnv decl.fvarId value
        joins := callerJoins
        frames := callerFrames
        runtime := consumed } := by
  have callee :
      ExecSteps impl 1
        { program := context.program
          control := .code r.calleeCode
          env := r.calleeEnv
          joins := []
          frames := .bind decl.fvarId k sourceEnv callerJoins :: callerFrames
          runtime := consumed }
        { program := context.program
          control := .yielded value
          env := r.calleeEnv
          joins := []
          frames := .bind decl.fvarId k sourceEnv callerJoins :: callerFrames
          runtime := consumed } := by
    rw [body]
    exact .step (by simp [executeStep, coreStep, lookupValue, found]) (.refl _)
  exact saturated_source_bracket site r take callee

/-- Exact four-step characterization by determinism of `ExecSteps`: after
exactly four steps from the saturated projection call site, the reached machine
state is uniquely the continuation state at `.code k` with `consumed` runtime
and `decl.fvarId` bound to `value` in `sourceEnv`. -/
theorem projection_source_four_iff
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    {rt consumed : RuntimeState}
    (site : SaturatedClosureCallSite context decl sourceEnv)
    (r : SaturatedClosureCallResolution context rt site)
    (take : Fir.LeanIR.Impure.takeClosureApplication rt r.location =
      .ok (consumed, r.function, r.arity, r.captures))
    {id : FVarId} {value : Value}
    (body : r.calleeCode = .return id)
    (found : lookup r.calleeEnv id = some value)
    (impl : ExternalImpl) (k : LCNF.Code .impure)
    (callerJoins : JoinEnv) (callerFrames : List Frame)
    (final : MachineState) :
    ExecSteps impl 4
      { program := context.program
        control := .code (.let decl k)
        env := sourceEnv
        joins := callerJoins
        frames := callerFrames
        runtime := rt }
      final ↔
      final =
        { program := context.program
          control := .code k
          env := bind sourceEnv decl.fvarId value
          joins := callerJoins
          frames := callerFrames
          runtime := consumed } := by
  constructor
  · intro steps
    exact execSteps_same_count steps
      (projection_source_four site r take body found impl k callerJoins callerFrames)
  · rintro rfl
    exact projection_source_four site r take body found impl k callerJoins callerFrames

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
