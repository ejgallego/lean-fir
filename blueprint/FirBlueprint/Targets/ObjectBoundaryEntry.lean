import FirBlueprint.Targets.ObjectBoundary

/-! Invocation entry and closure-capture steps for `ObjectBoundary.Shape`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- Machine state immediately after entering `main` with `(pair a b).args`. -/
def entryBody (s : Shape) (a b : UInt64) : MachineState :=
  { program := s.source, control := .code s.code, env := (pair a b).parameters }

/-- Invoking `main` with `(pair a b).args` enters `s.code` with `u` and `p`
bound to `(pair a b).left` and `(pair a b).right`. -/
theorem start_step (s : Shape) (a b : UInt64) :
    coreStep (s.start a b) = .next (s.entryBody a b) := by
  simp [start, initialState, coreStep, PairProgram.Invocation.args, invokeDecl,
    source, target, caller, decl, bindParams, param, entryBody,
    PairProgram.Invocation.parameters, Fir.LeanIR.Program.findDecl?]

/-- Evaluating `capture` allocates the partial application of `project` at
location `0` with reference count `1` and reaches `s.atCall a b`. -/
theorem entryBody_step (s : Shape) (a b : UInt64) :
    coreStep (s.entryBody a b) = .next (s.atCall a b) := by
  have hLookup : lookup (pair a b).parameters u = some (pair a b).left := by
    simp [PairProgram.Invocation.parameters, Fir.LeanIR.Impure.bind, lookup, u, p]
  have hArgs : evalArgs (pair a b).parameters #[.fvar u] = .ok #[(pair a b).left] := by
    simp [evalArgs, evalArg, hLookup]
  simp [entryBody, code, coreStep, evalLetValue, capture, letDecl, hArgs,
    source, target, decl, alloc, atCall,
    PairProgram.Invocation.callerEnv, PairProgram.Invocation.liveHeap,
    semanticClosureCell, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Fir.LeanIR.Program.findDecl?]

/-- For every external implementation, two steps take `s.start a b` to
`s.atCall a b` via named `main` invocation and closure capture. -/
theorem reach_call (s : Shape) (a b : UInt64) (impl : ExternalImpl) :
    ExecSteps impl 2 (s.start a b) (s.atCall a b) := by
  have h1 : executeStep impl (s.start a b) = .next (s.entryBody a b) := by
    simp [executeStep, start_step]
  have h2 : executeStep impl (s.entryBody a b) = .next (s.atCall a b) := by
    simp [executeStep, entryBody_step]
  exact .step h1 (.step h2 (.refl _))

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
