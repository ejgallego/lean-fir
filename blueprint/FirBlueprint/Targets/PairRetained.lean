import FirBlueprint.Targets.PairDescriptor
import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteStructuredValidation

/-! Resource-side inversion of a validated structured code focus.

Every `ConcreteStructuredValidatedCodeOutcome` exposes the live heap relation at
`source.runtime` together with `ClosureAllocationsPersistent entryWitness witness`
from the active scope's entry transports. When execution starts from an empty
`initialWitness`, that persistence transport forbids every closure descriptor in
`witness`, independently of the suspended frame stack. -/

open Lean
open Fir.LeanIR.Impure
open Fir.Wasm
open Fir.Wasm.Concrete
open FirTalos.Correctness
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Generic resource inversion of a validated structured code outcome:
extracts the live heap relation at `source.runtime` together with
`ClosureAllocationsPersistent entryWitness witness`, with no precondition on
suspended frames. -/
theorem validatedCodeOutcome_heapRel_and_closureAllocationsPersistent
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : FirTalos.LabelContext}
    {entryRuntime : RuntimeState}
    {entryStore : Wasm.Store Host}
    {entryWitness : RefinementWitness}
    {functionResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceRuntime : RuntimeState}
    {sourceEnv : Env}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {currentStore : Wasm.Store Host}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {witness : RefinementWitness}
    {source : MachineState}
    {target : StructuredWasmState Host}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec
      externals labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceCode currentStore targetLocals targetCode witness source target) :
    LiveHeapRel currentStore.host.runtime.heap witness source.runtime ∧
      ClosureAllocationsPersistent entryWitness witness := by
  refine ⟨?_, related.core.core.resources.current.transports.closureAllocationsPersistent⟩
  rw [related.core.core.focus.sourceRuntimeEq]
  exact related.core.core.focus.stateRelated.1.heap

/-- No compiler focus can represent the reached heap while retaining
the original allocation map of an empty witness. This also applies
while the remaining count operations keep the closure alive. -/
theorem counted_no_initial_outcome
    (q : Invocation) (n : Nat) (rest : List (Bool × Nat))
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : FirTalos.LabelContext}
    {entryRuntime : RuntimeState}
    {entryStore : Wasm.Store Host}
    {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    {functionResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceRuntime : RuntimeState}
    {sourceEnv : Env}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {currentStore : Wasm.Store Host}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {witness : RefinementWitness}
    {target : StructuredWasmState Host} :
    ¬ ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec
      externals labels entryRuntime entryStore (initialWitness dispatch descriptors)
      functionResult callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceCode currentStore targetLocals targetCode witness (q.counted n rest) target := by
  intro related
  obtain ⟨heapRel, persistent⟩ :=
    validatedCodeOutcome_heapRel_and_closureAllocationsPersistent related
  exact q.liveHeap_not_closureAllocationsPersistent n dispatch descriptors heapRel persistent

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
