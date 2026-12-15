import FirBlueprint.Targets.PairPhysicalCheck
import FirBlueprint.Targets.PairPhysicalLength
import FirBlueprint.Targets.PairPhysicalWidths

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation


/-- Compile once for every admissible pair of inputs. The width hypothesis
belongs to the export execution proof alone. The code and the host table
exist independently of that bound. -/
theorem projection_schedule_returns (first : Bool) (steps : List (Bool × Nat))
    {owners : Nat} (balance : rcBalance 1 steps = some owners) :
    ∃ compiled, checkUnifiedCompilation (program first steps) = .ok compiled ∧
      compiled.symbolic.imports.size = 8 + steps.eraseDups.length ∧
      compiled.hosts.hosts.map (·.key) = compiled.symbolic.imports.toList.map (·.key) ∧
      ∀ a b : UInt64, a.toNat ≤ maxImmediatePayload → b.toNat ≤ maxImmediatePayload →
      8 + steps.eraseDups.length ≤ UInt32.size →
      let q : Invocation := ⟨first, steps, a, b, owners, balance⟩
      (∀ externals fuel obs,
        runProgram fuel externals q.source `main q.args = .done obs ↔
          steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation q.consumed q.answer) ∧
      (∀ externals fuel,
        (∃ state, runProgram fuel externals q.source `main q.args = .outOfFuel state) ↔
          fuel < steps.length + 8) ∧
      ∀ (provider : ConcreteExternalImpl) (tail : List Wasm.Value),
        ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule "main"
          (initialStore compiled.symbolic compiled.target.wasmModule provider) (q.inputs ++ tail)
          (fun final results =>
            RefinedReturnPost q.consumed q.answer .tobject tail final results ∧
            ∃ word : Word32, results = .i32 (UInt32.ofNat word.value) :: tail ∧
              readTag final.host.runtime.heap word = .ok (if first then a else b)) := by
  let template : Invocation := ⟨first, steps, 0, 0, owners, balance⟩
  obtain ⟨compiled, checked, same, keys, _⟩ :=
    template.schedule_accepted template.physical_schedule_valid
  have count : compiled.symbolic.imports.size = 8 + steps.eraseDups.length := by
    rw [same, template.imports_size_eq]
  refine ⟨compiled, checked, count, by rw [same]; exact keys, ?_⟩
  intro a b ha hb bound
  let q : Invocation := ⟨first, steps, a, b, owners, balance⟩
  obtain ⟨returned, cutoff, exported⟩ :=
    q.checked_export_returns checked (by rw [count]; exact bound) ha hb
  refine ⟨returned, cutoff, ?_⟩
  intro provider tail
  obtain ⟨idx, found, threshold, runs⟩ := exported provider tail
  refine ⟨idx, found, threshold, ?_⟩
  intro fuel enough
  obtain ⟨results, final, run, post⟩ := runs fuel enough
  obtain ⟨_, word, stack, decoded, _⟩ := q.refinedReturnPost_answer post
  exact ⟨results, final, run, post, word, stack, decoded⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
