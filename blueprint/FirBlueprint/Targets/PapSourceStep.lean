import FirTalos.Correctness.Semantics
import Fir.Wasm.Concrete.ClosureAllocationCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Source execution of a partial-application `let` binding (`decl.value = .pap fn args`).
In one `executeStep`, the impure interpreter evaluates the captured arguments,
allocates the closure at `runtime.nextLocation`, binds `decl.fvarId`, and
advances to `continuation`. -/
theorem papSource_one
    {context : Fir.Wasm.Context} {runtime : RuntimeState} {env : Env}
    {decl : LCNF.LetDecl .impure} {fn : Name} {args : Array (LCNF.Arg .impure)}
    {captures : Array Value} {target : LCNF.Decl .impure}
    (valueEq : decl.value = .pap fn args)
    (evaluated : evalArgs env args = .ok captures)
    (targetFound : context.program.findDecl? fn = some target)
    (under : captures.size < target.params.size)
    (externals : ExternalImpl) (continuation : LCNF.Code .impure) :
    ExecSteps externals 1
      { program := context.program, control := .code (.let decl continuation), env, runtime }
      { program := context.program, control := .code continuation
        env := bind env decl.fvarId (.object (.heap runtime.nextLocation))
        runtime := semanticClosureResult runtime fn target.params.size captures } := by
  have notFull : ¬ captures.size ≥ target.params.size := Nat.not_le.mpr under
  have step :
      executeStep externals {
          program := context.program, control := .code (.let decl continuation)
          env := env, runtime := runtime } =
        .next {
          program := context.program, control := .code continuation
          env := bind env decl.fvarId (.object (.heap runtime.nextLocation))
          runtime := semanticClosureResult runtime fn target.params.size captures } := by
    simp [executeStep, coreStep, evalLetValue, valueEq, evaluated, targetFound, notFull,
      Bind.bind, Except.bind, pure, Except.pure, alloc_closure_eq]
  exact .step step (.refl _)

/-- The single allocation step supplies the call-let simulation interface. -/
theorem papSource_step
    {context : Fir.Wasm.Context} {runtime : RuntimeState} {env : Env}
    {decl : LCNF.LetDecl .impure} {fn : Name} {args : Array (LCNF.Arg .impure)}
    {captures : Array Value} {target : LCNF.Decl .impure}
    (valueEq : decl.value = .pap fn args)
    (evaluated : evalArgs env args = .ok captures)
    (targetFound : context.program.findDecl? fn = some target)
    (under : captures.size < target.params.size)
    (externals : ExternalImpl) (continuation : LCNF.Code .impure) :
    FirTalos.Correctness.SourceCallLetResult context externals runtime env decl continuation
      (semanticClosureResult runtime fn target.params.size captures)
      (.object (.heap runtime.nextLocation)) := by
  exact ⟨1, papSource_one valueEq evaluated targetFound under externals continuation⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
