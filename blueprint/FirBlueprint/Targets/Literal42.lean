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

private theorem literal42LetValueKind : Fir.Wasm.letValueKind abiLiteralDecl = .ok .tobject := by
  have compiled := abiLiteralCompileDecl
  unfold Fir.Wasm.compileLetValue at compiled
  cases kindEq : Fir.Wasm.letValueKind abiLiteralDecl with
  | error error =>
      rw [kindEq] at compiled
      simp [Bind.bind, Except.bind] at compiled
  | ok kind =>
      rw [kindEq] at compiled
      simp only [Bind.bind, Except.bind] at compiled
      have kindIs : kind = .tobject := by
        cases kind <;>
          simp [abiLiteralDecl,
            Fir.LeanIR.InterpreterExamples.letDecl, Fir.Wasm.compileLiteral,
            AbiKind.acceptsLiteral, Pure.pure, Except.pure] at compiled ⊢
      simp [kindIs]

/-- Exact local compilation, numeric lookup, zero arity and checked write
for the identical production-selected literal42 package. -/
theorem literal42SelectedExecutionFacts
    {context : Fir.Wasm.Context} {sourceFunction : Fir.Wasm.Function}
    (spec : FirTalos.Concrete.ConcreteSupportedExport
      abiLiteralProgram context abiLiteralCode abiLiteralSourceModule
      sourceFunction abiLiteralAdaptedModule
      FirTalos.Concrete.literal42ConcreteHosts "main") :
    Fir.Wasm.getLocal context abiLiteralDecl.fvarId =
      .ok (.localGet abiLiteralDecl.fvarId, .tobject) ∧
    FirTalos.findFVar? (functionBindings sourceFunction)
      abiLiteralDecl.fvarId = some 0 ∧
    spec.targetFunction.numParams = 0 ∧
    (spec.targetFunction.toLocals []).set? 0 (.i32 85) =
      some { locals := [.i32 85] } := by
  obtain ⟨kinds, params, locals⟩ :=
    FirTalos.Concrete.literal42ConcreteSelectedLayout spec
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fir.Wasm.getLocal, kinds, Fir.Wasm.findLocalKind?]
  · rw [← spec.localKindsExact, kinds]
    simp [FirTalos.findFVar?]
  · simp [Wasm.Function.numParams, params]
  · simp [Wasm.Function.toLocals, locals, Wasm.Locals.set?, Wasm.ValueType.zero]

/-- Literal 42 uses the concrete immediate representation, leaves any heap
unchanged and encodes the physical word 85. -/
theorem literal42ImmediateAllocation (heap : MemoryState) :
    allocateNatural heap 42 =
      .ok (heap, ⟨85, by decide⟩) := by
  simp [allocateNatural, maxTaggedPayload, encodeTagged, maxImmediatePayload,
    Word32.encodeImmediate]

/-- The complete body-entry instance for the fixed hand-authored literal42
fixture. Lowering, adaptation, concrete host resolution, empty source-body
evaluation and the actual named export are proved together. The concrete host
package is chosen before the arbitrary source external implementation. This
uses the package and layout theorems' native-decision assumptions; it does not
claim capture or named source invocation from an original Lean function. -/
theorem literal42ConcreteBodyExport :
    Fir.Wasm.lowerSupported abiLiteralProgram = .ok abiLiteralSourceModule ∧
    FirTalos.adapt abiLiteralSourceModule = .ok abiLiteralAdaptedModule ∧
    ∃ hosts : FirTalos.Concrete.ResolvedHosts,
      FirTalos.Concrete.resolveHosts abiLiteralSourceModule = .ok hosts ∧
      ∀ sourceExternals : ExternalImpl,
        ExecEvaluates sourceExternals
            (sourceCodeState abiLiteralContext {} [] abiLiteralCode)
            (ReturnedObservation {} (.object (.tagged (UInt64.ofNat 42)))) ∧
        FirTalos.Concrete.ConcreteExportTerminatesWith hosts.env
          abiLiteralAdaptedModule.wasmModule "main"
          (FirTalos.Concrete.initialStore abiLiteralSourceModule
            abiLiteralAdaptedModule.wasmModule) []
          (FirTalos.Concrete.RefinedReturnPost {}
            (.object (.tagged (UInt64.ofNat 42))) .tobject []) := by
  refine ⟨abiLiteralSourceModule_lowered, abiLiteralAdaptedModule_adapted,
    FirTalos.Concrete.literal42ConcreteHosts,
    FirTalos.Concrete.literal42ConcreteHosts_resolved, ?_⟩
  obtain ⟨context, sourceFunction, spec, _caches, _selected, entry⟩ :=
    literal42ConcreteEmptyEntry
  obtain ⟨localCompiled, resultFound, parameterCount, written⟩ :=
    literal42SelectedExecutionFacts spec
  intro sourceExternals
  have result := spec.correctNaturalLiteralReturn
    (decl := abiLiteralDecl) (value := 42)
    (sourceExternals := sourceExternals)
    (sourceRuntime := {}) (sourceEnv := [])
    (parameters := []) (callerTail := [])
    (by rfl) literal42LetValueKind localCompiled entry
    (by simpa using parameterCount.symm)
    (literal42ImmediateAllocation _)
    (by
      intro resultIndex found
      rw [resultFound] at found
      have indexEq : 0 = resultIndex := Option.some.inj found
      subst resultIndex
      exact ⟨_, by simpa using written⟩)
  simpa [sourceCodeState, spec.contextProgram, abiLiteralContext,
    abiLiteralCode, abiLiteralDecl, Fir.LeanIR.InterpreterExamples.letDecl,
    literal, maxTaggedPayload] using result

end FirBlueprint.Targets
