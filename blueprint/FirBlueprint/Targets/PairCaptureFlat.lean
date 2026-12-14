import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PapAdaptation
import FirTalos.ConcreteStructuredSimulation

/-! Flatness and length of the adapted `PairProgram` closure-capture prefix. -/

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples
open Fir.Wasm FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Adapting the `PairProgram` capture sequence (`localGet u`, runtime
`partialOp `project` call) yields a 2-instruction Wasm fragment whose
extension by any `.localSet idx` is a flat structured Wasm program in
`target.wasmModule`, with import status derived from `spec.runtimeCallsAligned`. -/
theorem capture_flat
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {body : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {labels : LabelContext} {tape : Wasm.Program}
    (spec : ConcreteSupportedFunction program ctx body sm sf target hosts)
    (adapted :
      instructions sm sf labels
        [Fir.Wasm.Instruction.localGet u, .call (.runtime (partialOp `project))] = .ok tape)
    (idx : Nat) :
    StructuredWasmFlatProgram target.wasmModule (tape ++ [.localSet idx]) ∧
      tape.length = 2 := by
  obtain ⟨prefixCode, callId, prefixAdapted, callFound, rfl⟩ :=
    papAdapt_invert (argsCode := [Fir.Wasm.Instruction.localGet u]) adapted
  obtain ⟨_imp, imported, _⟩ := spec.runtimeCallsAligned callFound
  have prefixFlat : StructuredWasmFlatProgram target.wasmModule prefixCode :=
    structuredWasmFlatProgram_localGet_of_instructions prefixAdapted
  have callSetFlat :
      StructuredWasmFlatProgram target.wasmModule ([.call callId] ++ [.localSet idx]) :=
    structuredWasmFlatProgram_importCall_localSet (resultIndex := idx) imported
  refine ⟨?_, ?_⟩
  · simpa [List.append_assoc] using
      StructuredWasmFlatProgram.append prefixFlat callSetFlat
  · obtain ⟨head, rest, _headAdapted, restAdapted, rfl⟩ :=
      instructions_cons_eq_ok prefixAdapted
    have restEq : rest = [] := by
      have h : (Except.ok [] : Except AdapterError Wasm.Program) = .ok rest := by
        simpa [instructions, pure, Except.pure] using restAdapted
      exact (Except.ok.inj h).symm
    subst restEq
    rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
