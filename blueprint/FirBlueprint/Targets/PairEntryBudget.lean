import FirBlueprint.Contracts.SuccessfulExport
import FirBlueprint.Targets.PairValidatedFocus
import FirBlueprint.Targets.PairInitialWorld
import FirBlueprint.Targets.PairPapBoundary
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairProgramReturn
import FirTalos.ConcreteResumableWasm

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation


variable (q : Invocation)

open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

/-- Operand stacks store the last argument on top. -/
def inputs : List Wasm.Value :=
  [.i32 (UInt32.ofNat (q.b.toNat * 2 + 1)), .i32 (UInt32.ofNat (q.a.toNat * 2 + 1))]

def allocation : Nat := (ClosureLayout.ofCaptures #[.tobject]).allocationBytes

/-- An empty generated cache has no entries to validate. -/
theorem cache {sym : Fir.Wasm.Module} (lowered : lowerSupported q.source = .ok sym) :
    LazyCacheValidationFacts sym := by
  have empty := (LazyCacheGeneratedEnvironment.initializers_of_lower
    (LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered)).trans
      q.cachedDeclarationNames_source
  constructor
  · rw [empty]; rfl
  · intro _ h
    simp [empty] at h

/-- With one capture, the exact allocation is forty bytes. The entire
initial reserve is available and the cache, runtime and closure tables refer
to the same generated module. -/
theorem allocated_budget {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation q.source = .ok compiled) :
    let sym := compiled.symbolic
    let st := initialStore sym compiled.target.wasmModule
    let w := initialWitness (closureDispatch sym) (closureDescriptors sym)
    allocation = 40 ∧
    LazyCacheValidationFacts sym ∧
    ExecutionState rejectExternalImpl {} st w allocation ∧
    ClosureAllocationsAbiAligned q.source w := by
  have lower := (compilationEquations checked).1
  exact ⟨rfl, q.cache lower,
    papInitial_state compiled.symbolic compiled.target.wasmModule q.source
      rejectExternalImpl allocation (by decide)⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
