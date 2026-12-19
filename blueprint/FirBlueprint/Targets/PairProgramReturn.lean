import FirBlueprint.Targets.ClosureExportNames
import FirBlueprint.Targets.PairAcceptance
import FirBlueprint.Targets.PairProgram
import FirBlueprint.Targets.CheckedProjectionPair

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

open Fir.LeanIR.InterpreterExamples
open FirBlueprint.Targets.ClosureExportNames (mainPrinted)

/-- One successful compilation per projection serves every admissible pair
of immediate inputs and every caller stack. The increment and decrement
are balanced. Taking the closure releases its sole remaining reference. -/
theorem projection_program_returns (first : Bool) :
    ∃ compiled, checkUnifiedCompilation (program first schedule) = .ok compiled ∧
      compiled.symbolic = symbolic first ∧
      ∀ (provider : ConcreteExternalImpl) (a b : UInt64),
      a.toNat ≤ maxImmediatePayload → b.toNat ≤ maxImmediatePayload →
      let actuals : Array Value := #[.object (.tagged a), .object (.tagged b)]
      let inputs : List Wasm.Value :=
        [.i32 (UInt32.ofNat (b.toNat * 2 + 1)), .i32 (UInt32.ofNat (a.toNat * 2 + 1))]
      let value : Value := .object (.tagged (if first then a else b))
      let final : RuntimeState :=
        { heap := [(0, { semanticClosureCell `project 2 #[.object (.tagged a)] with
            rc := 0, live := false })]
          nextLocation := 1 }
      (∀ externals fuel obs,
        runProgram fuel externals (program first schedule) `main actuals = .done obs ↔
          10 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
      (∀ externals fuel,
        (∃ state, runProgram fuel externals (program first schedule) `main actuals =
          .outOfFuel state) ↔ fuel < 10) ∧
      ∀ callerTail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
          "main"
          (initialStore compiled.symbolic compiled.target.wasmModule provider) (inputs ++ callerTail)
          (RefinedReturnPost final value .tobject callerTail) := by
  obtain ⟨compiled, checked, sym, _⟩ := projection_accepted first
  refine ⟨compiled, checked, sym, ?_⟩
  intro provider a b ha hb
  have size : compiled.symbolic.imports.size ≤ UInt32.size := by
    rw [sym]
    change 10 ≤ UInt32.size
    decide
  obtain ⟨next, witness, physical, state, relation, returned, cutoff, exported⟩ :=
    checked_projection_pair (entry := entry schedule) (target := project first)
      (pap := capture) (decl := applyPair) (p := param u ty) (q := param p ty)
      (x := param x ty) (y := param y ty) (steps := schedule) (owners := 1)
      provider first checked (decls := rfl) (entryFound := rfl) (params := rfl)
      (distinct := by decide) (pType := rfl) (qType := rfl)
      (entryCode := rfl) (entryType := rfl) (producer := rfl) (call := rfl)
      (papType := rfl) (declType := rfl) (targetFound := rfl) (projection := rfl)
      (targetType := rfl) (targetParams := rfl) (separate := by decide)
      (xType := rfl) (yType := rfl) (balance := rfl) size a b ha hb
  refine ⟨returned, cutoff, ?_⟩
  rw [← mainPrinted]
  intro tail
  obtain ⟨idx, found, threshold, runs⟩ := exported tail
  refine ⟨idx, found, threshold, ?_⟩
  intro fuel enough
  obtain ⟨results, finalStore, ran, same, stack⟩ := runs fuel enough
  subst finalStore
  exact ⟨results, next, ran, witness, physical, state.related, state.clear, relation, stack⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
