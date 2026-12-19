import FirTalos.ConcreteCompilerCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Close the target-execution half of a generated export once a prefix
simulation has reached a terminal `.return id` with a related concrete state
and a `CodeWP` transformer back to the export entry point. -/
theorem generated_projection_export
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {body : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {label : String} {inputs : List Wasm.Value}
    {env finalEnv : Env} {initial final : RuntimeState}
    {initialStore next : Wasm.Store Host} {updated : Wasm.Locals}
    {initialWitness nextWitness : RefinementWitness}
    {id : FVarId} {rest : Wasm.Program} {value : Value} {kind : AbiKind}
    (spec : ConcreteSupportedExport program context body sm sf module hosts label)
    (inputSize : inputs.length = spec.targetFunction.numParams)
    (related : StateRelated sf final finalEnv next updated nextWitness)
    (returned : CodeAdapted context sm sf [] (.return id) rest)
    (foundValue : lookup finalEnv id = some value)
    (localCompiled : getLocal context id = .ok (.localGet id, kind))
    (lift : ∀ tail Q,
      CodeWP context sm sf [] module.wasmModule hosts.env
        final finalEnv (.return id) rest next updated nextWitness tail Q →
      CodeWP context sm sf [] module.wasmModule hosts.env
        initial env body spec.targetBody initialStore
        (spec.targetFunction.toLocals inputs.reverse) initialWitness tail Q) :
    ∃ physical,
      PhysicalValueRel nextWitness kind physical value ∧
      ∀ callerTail, ConcreteExportTerminatesWith hosts.env module.wasmModule label
        initialStore (inputs ++ callerTail)
        (ExactReturnPost next physical callerTail) := by
  obtain ⟨actualKind, _, localEq, found, kindAt, rfl⟩ :=
    CodeAdapted.return_eq spec.localsAligned returned
  obtain rfl : actualKind = kind :=
    (Prod.mk.inj (Except.ok.inj (localEq.symm.trans localCompiled))).2
  obtain ⟨physical, read, repr⟩ := related.resolve foundValue found kindAt
  refine ⟨physical, repr, ?_⟩
  intro callerTail
  refine ⟨_, spec.exported, ?_⟩
  apply spec.toConcreteSupportedFunction.terminatesWithExactCore inputSize
  exact lift [] _ (codeWP_return_to_exactControlPost
    localCompiled found kindAt foundValue related read)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
