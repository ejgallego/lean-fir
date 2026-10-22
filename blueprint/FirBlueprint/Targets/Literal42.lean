import FirTalos.ConcreteSupportedPipeline
import FirTalos.Correctness.FunctionExamples
import FirTalos.Correctness.Literal42ConcretePackage

namespace FirBlueprint.Targets

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Correctness

/-- The canonical empty body entry of the literal42 fixture has the concrete
runtime, clear failure channel and compiler-selected locals required by the
natural-literal theorem. Static pipeline construction remains a premise;
literal execution, arity and checked destination writes are separate obligations.
The selected source and target functions come from the same production package. -/
theorem literal42SelectedConcreteEntry
    {context : Fir.Wasm.Context}
    {sourceFunction : Fir.Wasm.Function}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : FirTalos.Concrete.ConcreteSupportedExport
      Fir.Wasm.abiLiteralProgram context abiLiteralCode
      abiLiteralSourceModule sourceFunction abiLiteralAdaptedModule hosts "main") :
    FirTalos.Concrete.StateRelated sourceFunction {} []
      (FirTalos.Concrete.initialStore abiLiteralSourceModule
        abiLiteralAdaptedModule.wasmModule)
      (spec.targetFunction.toLocals [])
      (initialWitness
        (FirTalos.Concrete.closureDispatch abiLiteralSourceModule)
        (FirTalos.Concrete.closureDescriptors abiLiteralSourceModule)) := by
  refine ⟨?_, rfl, ?_⟩
  · simpa [FirTalos.Concrete.initialStore, FirTalos.Concrete.initialHost,
      MemoryState.initial] using
      ConcreteRuntimeRel.moduleInitial
        (FirTalos.Concrete.closureDispatch abiLiteralSourceModule)
        (FirTalos.Concrete.closureDescriptors abiLiteralSourceModule)
        (FirTalos.Concrete.cacheDeclarations abiLiteralSourceModule)
  · intro fvar value found
    simp [lookup] at found

/-- The concrete production package and its canonical empty body entry exist
for the fixed literal42 fixture. The selected context, source function, cache
policy and source declaration are retained together with the actual state
relation. The package's native-decision assumptions remain in this composition;
arity, local writes and execution are separate obligations. -/
theorem literal42ConcreteEmptyEntry :
    ∃ context sourceFunction,
      ∃ spec : FirTalos.Concrete.ConcreteSupportedExport
          Fir.Wasm.abiLiteralProgram context abiLiteralCode
          abiLiteralSourceModule sourceFunction abiLiteralAdaptedModule
          FirTalos.Concrete.literal42ConcreteHosts "main",
        context.cachedDeclarations =
            Fir.Wasm.cachedDeclarationNames Fir.Wasm.abiLiteralProgram ∧
          spec.sourceDeclaration = FirTalos.Concrete.literal42SourceDeclaration ∧
          FirTalos.Concrete.StateRelated sourceFunction {} []
            (FirTalos.Concrete.initialStore abiLiteralSourceModule
              abiLiteralAdaptedModule.wasmModule)
            (spec.targetFunction.toLocals [])
            (initialWitness
              (FirTalos.Concrete.closureDispatch abiLiteralSourceModule)
              (FirTalos.Concrete.closureDescriptors abiLiteralSourceModule)) := by
  obtain ⟨context, sourceFunction, spec, caches, selected⟩ :=
    FirTalos.Concrete.literal42ConcreteSupportedExport
  exact ⟨context, sourceFunction, spec, caches, selected,
    literal42SelectedConcreteEntry spec⟩

end FirBlueprint.Targets
