import FirBlueprint.Targets.ClosureExportNames
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairAdaptation
import FirBlueprint.Targets.CheckedProjectionPair

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open Fir.LeanIR.InterpreterExamples
open FirBlueprint.Targets.ClosureExportNames (mainPrinted)

private theorem answer_eq (q : Invocation) :
    Value.object (.tagged (if q.first then q.a else q.b)) = q.answer := by
  unfold answer left right
  cases q.first <;> rfl

/-- Any checked compilation of a balanced pair-schedule invocation terminates
at the exported `main` entry with a final state refining `q.consumed` and
`q.answer`, and matches exact source `runProgram` termination at fuel
`q.steps.length + 8`. -/
theorem checked_export_returns (q : Invocation) {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation q.source = .ok compiled)
    (size : compiled.symbolic.imports.size ≤ UInt32.size)
    (ha : q.a.toNat ≤ maxImmediatePayload) (hb : q.b.toNat ≤ maxImmediatePayload) :
    let inputs : List Wasm.Value :=
      [.i32 (UInt32.ofNat (q.b.toNat * 2 + 1)), .i32 (UInt32.ofNat (q.a.toNat * 2 + 1))]
    (∀ externals fuel obs,
      runProgram fuel externals q.source `main q.args = .done obs ↔
        q.steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation q.consumed q.answer) ∧
    (∀ externals fuel,
      (∃ state, runProgram fuel externals q.source `main q.args = .outOfFuel state) ↔
        fuel < q.steps.length + 8) ∧
    ∀ (provider : ConcreteExternalImpl) (callerTail : List Wasm.Value),
      ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule "main"
        (initialStore compiled.symbolic compiled.target.wasmModule provider) (inputs ++ callerTail)
        (RefinedReturnPost q.consumed q.answer .tobject callerTail) := by
  have entryFound : q.source.findDecl? (entry q.steps).name = some (entry q.steps) := rfl
  have targetFound : q.source.findDecl? (project q.first).name = some (project q.first) := rfl
  have hAnswer := answer_eq q
  let runPair (provider : ConcreteExternalImpl) :=
    checked_projection_pair (entry := entry q.steps) (target := project q.first)
      (pap := capture) (decl := applyPair) (p := param u ty) (q := param p ty)
      (x := param x ty) (y := param y ty) (steps := q.steps) (owners := q.owners)
      provider q.first checked (decls := rfl) (entryFound := entryFound) (params := rfl)
      (distinct := by decide) (pType := rfl) (qType := rfl)
      (entryCode := rfl) (entryType := rfl) (producer := rfl) (call := rfl)
      (papType := rfl) (declType := rfl) (targetFound := targetFound) (projection := rfl)
      (targetType := rfl) (targetParams := rfl) (separate := by decide)
      (xType := rfl) (yType := rfl) (balance := q.balanced) size q.a q.b ha hb
  obtain ⟨_, _, _, _, _, returned, cutoff, _⟩ := runPair rejectExternalImpl
  rw [hAnswer] at returned
  refine ⟨returned, cutoff, ?_⟩
  intro provider callerTail
  obtain ⟨next, witness, physical, state, relation, _, _, exported⟩ := runPair provider
  rw [hAnswer] at relation
  rw [← mainPrinted]
  obtain ⟨idx, found, threshold, runs⟩ := exported callerTail
  refine ⟨idx, found, threshold, ?_⟩
  intro fuel enough
  obtain ⟨results, finalStore, ran, same, stack⟩ := runs fuel enough
  subst finalStore
  exact ⟨results, next, ran, witness, physical, state.related, state.clear, relation, stack⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
