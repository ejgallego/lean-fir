import FirBlueprint.Targets.PairInvariant

/-! Invocation entry and closure-allocation steps for `PairProgram`. -/

open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

/-- Invoking `main` with `q.args` enters `body q.steps` with `u` and `p` bound
to `q.left` and `q.right`. -/
theorem start_step :
    coreStep q.start = .next q.initialBody := by
  simp [start, initialState, coreStep, args, invokeDecl, source, program,
    Fir.LeanIR.Program.findDecl?, project, entry, decl, bindParams, param,
    initialBody, parameters]

/-- Evaluating the initial partial application allocates the closure cell at
location `0` with reference count `1` and enters the count prefix. -/
theorem initialBody_step :
    coreStep q.initialBody = .next (q.counted 1 q.steps) := by
  have hLookup : lookup q.parameters u = some q.left := by
    simp [parameters, Fir.LeanIR.Impure.bind, lookup, u, p]
  have hArgs : evalArgs q.parameters #[.fvar u] = .ok #[q.left] := by
    simp [evalArgs, evalArg, hLookup]; rfl
  simp [initialBody, body, coreStep, evalLetValue, capture, letDecl, hArgs,
    source, program, Fir.LeanIR.Program.findDecl?, project, decl,
    alloc, counted, callerEnv, liveHeap, semanticClosureCell,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- For every external implementation, two steps take `q.start` to
`q.counted 1 q.steps`. -/
theorem invoke_execSteps (impl : ExternalImpl) :
    ExecSteps impl 2 q.start (q.counted 1 q.steps) := by
  have h1 : executeStep impl q.start = .next q.initialBody := by
    simp [executeStep, start_step]
  have h2 : executeStep impl q.initialBody = .next (q.counted 1 q.steps) := by
    simp [executeStep, initialBody_step]
  exact .step h1 (.step h2 (.refl _))

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
