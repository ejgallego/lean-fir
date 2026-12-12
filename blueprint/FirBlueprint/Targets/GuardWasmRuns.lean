import FirBlueprint.Targets.GuardWasmKernel

/-! The first failed source guard, the prefix charge and the actual Wasm result. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples
open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

set_option maxRecDepth 8192

open private validationExternals from Fir.Validation.LCNF

theorem ready (sym : Fir.Wasm.Module) (wasm : Wasm.Module) :
    ExecutionState unifiedProvider {} (start sym wasm)
      (initialWitness (closureDispatch sym) (closureDescriptors sym)) 1024 := by
  let heap : MemoryState := { memory := Array.replicate (heapBase + 128) 0 }
  have empty : LiveHeapRel heap (initialWitness (closureDispatch sym) (closureDescriptors sym)) {} := by
    refine {
      frontier := ⟨by decide, by simp [heap], ?_⟩
      frontierBase := by simp [heap]
      witnessWellFormed := initialWitness_wellFormed _ _
      locationsBeforeNext := by intro _ _ h; cases h
      releaseFuelBound := by simp [heap, headerBytes]
      descriptorsOwned := by intro _ _ h; cases h
      descriptorRegion := by intro _ _ h; cases h
      descriptorDisjoint := by intro _ _ _ _ h; cases h
      semanticToConcrete := by intro _ _ h; cases h
      concreteToSemantic := by intro _ _ h; cases h
      promoted := by intro _ _ h; cases h }
    intro address _ bound
    simp [heap] at bound
    simp [heap, bound]
  exact ⟨ConcreteRuntimeRel.initial empty rfl rfl rfl (cacheDeclarations sym),
    by simp [FirBlueprint.Targets.CoreFragment.AllObjectFields], rfl, rfl, ⟨rfl, rfl⟩,
    ⟨show 0 < heapBase by decide, show heapBase + 1024 ≤ wordModulus by decide⟩⟩

theorem prefixCost (test : Scenario) (x : UInt64) :
    (measuredProgram (index test) (program test) entry (args x) {}).map Prod.snd =
      some (charged test) := by
  cases test <;> cbv

theorem lastReserve (test : Scenario) (x : UInt64) :
    ∀ reserve, SafeInvocation (index test) reserve (program test) entry (args x) {} ↔
      charged test ≤ reserve := by
  have hit := diagnostic test x (index test + 1)
  rw [ite_eq_left (Nat.lt_succ_self _)] at hit
  obtain ⟨_, _, _, read, _, _, least, _⟩ :=
    last_accepted (admitted test) (returns test x) (value := answer test x) rfl hit
  have cost := prefixCost test x
  rw [read, Option.map_some] at cost
  exact Option.some.inj cost ▸ least

theorem consequences (test : Scenario) :
    ∃ symbolic target hosts i,
      lowerSupported (program test) = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      target.wasmModule.findExport entry.toString = some i ∧
      let initial := start symbolic target.wasmModule
      let w := initialWitness (closureDispatch symbolic) (closureDescriptors symbolic)
      ExecutionState unifiedProvider {} initial w 1024 ∧
      ConstructorArgumentsRelated w [.uint64] [.i64 input] (args input).toList ∧
      runProgram (fuelNeeded test) validationExternals (program test) entry (args input) {} =
        .done (ReturnedObservation (final test input) (answer test input)) ∧
      (∀ fuel ≥ 64, Expected test
        (Wasm.run fuel target.wasmModule i initial [.i64 input] hosts.env)) ∧
      ¬ ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial [.i64 input]
        (fun store results => ∃ s v,
          ReturnedObservation (final test input) (answer test input) = ReturnedObservation s v ∧
            RefinedReturnPost s v (resultKind test) [] store results) := by
  obtain ⟨compiled, i, ok, exported, result⟩ := computed test
  obtain ⟨lower, valid, adapt, resolve⟩ := compilationEquations ok
  have stable : ∀ fuel ≥ 64, Expected test (Wasm.run fuel compiled.target.wasmModule i
      (start compiled.symbolic compiled.target.wasmModule) [.i64 input] compiled.hosts.env) := by
    intro fuel enough
    rw [Wasm.run_fuel_mono enough (by intro eq; rw [eq] at result; exact result.elim)]
    exact result
  refine ⟨_, _, _, _, lower, valid, adapt, resolve, exported, ready _ _,
    .cons (.word64 .uint64) .nil, returns test input, stable, ?_⟩
  rintro ⟨other, found, threshold, successes⟩
  cases Option.some.inj (exported.symm.trans found)
  obtain ⟨_, _, ran, s, v, same, post⟩ :=
    successes (max threshold 64) (Nat.le_max_left _ _)
  have out := stable _ (Nat.le_max_right threshold 64)
  rw [ran] at out
  exact impossible test input (by rw [out.1]; intro h; cases h) same _ _ post

end FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples
