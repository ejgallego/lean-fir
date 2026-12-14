import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteRuntime

/-! Direct `let`-step simulation upgrade for the initial partial-application
binding `capture` in `PairProgram`. -/

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

/-- Binding the captured closure variable in `q.parameters` is definitionally
`q.callerEnv`. -/
theorem callerEnv_eq_bind_capture :
    q.callerEnv = bind q.parameters capture.fvarId (.object (.heap 0)) :=
  rfl

/-- Allocating the captured `project` closure in the empty runtime yields
`q.liveHeap 1`. -/
theorem capture_semanticClosureResult :
    semanticClosureResult {} `project 2 #[q.left] = q.liveHeap 1 :=
  rfl

/-- Direct source evaluation of `capture` in the empty runtime with
`q.parameters` allocates location `0` with reference count `1`. -/
theorem capture_sourceLetResult
    {ctx : Fir.Wasm.Context}
    (hprog : ctx.program = q.source) :
    FirTalos.Correctness.SourceLetResult ctx {} q.parameters capture
      (q.liveHeap 1) (.object (.heap 0)) := by
  have hLookup : lookup q.parameters u = some q.left := by
    simp [parameters, Fir.LeanIR.Impure.bind, lookup, u, p]
  have hArgs : evalArgs q.parameters #[.fvar u] = .ok #[q.left] := by
    simp [evalArgs, evalArg, hLookup]
  simp [FirTalos.Correctness.SourceLetResult, hprog, evalLetValue, capture, letDecl, hArgs,
    source, program, Fir.LeanIR.Program.findDecl?, project, decl,
    alloc, liveHeap, semanticClosureCell,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Upgrade a `CallLetStepSimulates` witness for `capture` to a direct
`FirTalos.Concrete.LetStepSimulates` for the same states and bindings. -/
theorem capture_letStepSimulates
    {ctx : Fir.Wasm.Context}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {impl : ExternalImpl}
    {cont : LCNF.Code .impure}
    {tape : Wasm.Program}
    {initial next : Wasm.Store Host}
    {locals updated : Wasm.Locals}
    {idx : Nat}
    {w w' : RefinementWitness}
    (hprog : ctx.program = q.source)
    (hcall : CallLetStepSimulates ctx (entryRow q.steps) module hostEnv impl
      capture cont tape {} (q.liveHeap 1) q.parameters (.object (.heap 0))
      initial next locals updated idx w w') :
    FirTalos.Concrete.LetStepSimulates ctx (entryRow q.steps) module hostEnv
      capture tape {} (q.liveHeap 1) q.parameters (.object (.heap 0))
      initial next locals updated idx w w' :=
  ⟨q.capture_sourceLetResult hprog, hcall.2.1, hcall.2.2.1, hcall.2.2.2⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
