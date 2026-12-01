import Fir.Compiler.LCNF.Reify
import Fir.Validation.Corpus
import FirTalos.ConcreteSupportedPipeline
import FirTalos.ConcreteReturnOnlyPipeline
import Lean.Elab.Command

/-!
# Captured UInt64 identity: parameterized concrete ingress

The program below is constructor-quoted and kernel-checked from the actual
original source declaration. This establishes structural capture provenance,
not correctness of Lean's compilation to final LCNF. For the captured program,
successful lowering and adaptation together with exact parameter
classification imply named source return and concrete export return
for every UInt64 input. The source starts with the empty runtime; the target
starts with the actual compiled module's initial store.

The construction derives empty host resolution and retains a generated
parameter row and supported export at the same context and symbolic function.
The entry and body lemmas explain how these static facts support execution.
Public result classification follows from parameter classification because
the captured parameter and result have the same type. The three remaining
pipeline/classifier inputs are unproved for the fixed capture;
no unconditional compilation or general LCNF entry-frame theorem is asserted.
Production support and lowering are also derived from parameter classification
and the exact signature scope check. The scope check still calls Lean's partial
free-variable collector; lowering retains the actual cache-name table.
-/

open Lean Lean.Compiler Elab Command
open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Correctness
namespace FirBlueprint.Targets

run_cmd do
  let captured ← liftCoreM <| withoutModifyingEnv <|
    Fir.Compiler.Lcnf.compileEntry ``Fir.Validation.Corpus.Source.idUInt64
  let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact
    `FirBlueprint.Targets.uint64IdentityProgram captured
  liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations
    `FirBlueprint.Targets.uint64IdentityProgram
    ``Fir.Validation.Corpus.Source.idUInt64
    `FirBlueprint.Targets.uint64IdentityDeclaration
/-- The actual captured parameter, not a handwritten local identifier.
This proof-only projection is noncomputable because of the existing confirmed
retained-projection codegen issue; kernel reduction still checks its fields. -/
noncomputable def uint64IdentityParameter : LCNF.Param .impure :=
  uint64IdentityDeclaration.params[0]!

/-- Kernel-checked source selection, singleton parameter/type and return shape.
No semantic source-to-LCNF bridge or native decision is asserted here. -/
theorem uint64IdentityCaptureShape :
    uint64IdentityDeclaration.name = ``Fir.Validation.Corpus.Source.idUInt64 ∧
    uint64IdentityProgram.decls.size = 1 ∧
    uint64IdentityDeclaration.params = #[uint64IdentityParameter] ∧
    uint64IdentityParameter.type = LCNF.ImpureType.uint64 ∧
    uint64IdentityDeclaration.value =
      .code (.return uint64IdentityParameter.fvarId) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The actual captured singleton return body passes the production
closure-flow check through its verified program and return equations. The
declaration-array equality is checked locally against this stored capture. -/
theorem uint64IdentityClosureFlow :
    Fir.Wasm.closureFlowSafeProgram uint64IdentityProgram = true := by
  have declarations :
      uint64IdentityProgram.decls = #[uint64IdentityDeclaration] := by
    rfl
  have body : uint64IdentityDeclaration.value =
      .code (.return uint64IdentityParameter.fvarId) :=
    uint64IdentityCaptureShape.2.2.2.2
  rw [Fir.Wasm.closureFlowSafeProgram_singleton_code
    uint64IdentityProgram uint64IdentityDeclaration declarations
    (.return uint64IdentityParameter.fvarId) body]
  exact Fir.Wasm.closureFlowSafeCode_return _ _ _

/-- For the identical generated declaration row, a UInt64 parameter enters in
its exact i64 lane for every value. Runtime initialization, clear failure,
local representation and parameter count are conclusions. Static parameter
classification remains the stated premise; no dynamic entry relation, full
cache/reuse/ABI frame or future execution is supplied. -/
theorem uint64IdentitySelectedEntry
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {target : FirTalos.AdaptedModule}
    (row : FirTalos.Concrete.ConcreteGeneratedInternalDeclaration
      uint64IdentityProgram uint64IdentityDeclaration context
      (.return uint64IdentityParameter.fvarId) sourceModule sourceFunction target)
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64])
    (value : UInt64) :
    FirTalos.Concrete.StateRelated sourceFunction {}
      (bind [] uint64IdentityParameter.fvarId (.scalar (.uint64 value)))
      (FirTalos.Concrete.initialStore sourceModule target.wasmModule)
      (row.targetFunction.toLocals [.i64 value])
      (initialWitness (FirTalos.Concrete.closureDispatch sourceModule)
        (FirTalos.Concrete.closureDescriptors sourceModule)) ∧
    ([.i64 value] : List Wasm.Value).length = row.targetFunction.numParams := by
  have bound : bindParams uint64IdentityDeclaration.params
      #[.scalar (.uint64 value)] =
      .ok (bind [] uint64IdentityParameter.fvarId (.scalar (.uint64 value))) := by
    rfl
  have arguments : FirTalos.Concrete.ConstructorArgumentsRelated
      (initialWitness (FirTalos.Concrete.closureDispatch sourceModule)
        (FirTalos.Concrete.closureDescriptors sourceModule))
      [.uint64] [.i64 value] [.scalar (.uint64 value)] :=
    .cons (.word64 .uint64) .nil
  have locals : FirTalos.Concrete.EnvLocalsRelated
      (initialWitness (FirTalos.Concrete.closureDispatch sourceModule)
        (FirTalos.Concrete.closureDescriptors sourceModule))
      (functionBindings sourceFunction)
      (bind [] uint64IdentityParameter.fvarId (.scalar (.uint64 value)))
      (row.targetFunction.toLocals [.i64 value]) :=
    row.entryEnvLocalsRelatedOfBoundParameters classified bound arguments
  refine ⟨⟨?_, rfl, locals⟩, ?_⟩
  · simpa [FirTalos.Concrete.initialStore, FirTalos.Concrete.initialHost,
      MemoryState.initial] using
      ConcreteRuntimeRel.moduleInitial
        (FirTalos.Concrete.closureDispatch sourceModule)
        (FirTalos.Concrete.closureDescriptors sourceModule)
        (FirTalos.Concrete.cacheDeclarations sourceModule)
  · have parameterBindings : sourceFunction.params.toList =
        [(uint64IdentityParameter.fvarId, .uint64)] := by
      simpa [uint64IdentityCaptureShape.2.2.1] using
        row.sourceParameterBindings classified
    have signature := FirTalos.Correctness.function_preserves_signature row.functionAdapted
    simp [Wasm.Function.numParams, signature.1, parameterBindings]

/-- A returned UInt64 semantic scalar forces the existential return ABI to be
exactly uint64. The complete runtime, failure and result-stack postcondition
is retained, rather than replaced by an observation-only claim. -/
theorem uint64IdentityReturnPost
    (value : UInt64) {kind : AbiKind}
    {final : Wasm.Store FirTalos.Concrete.Host} {results : List Wasm.Value}
    (post : FirTalos.Concrete.RefinedReturnPost {}
      (.scalar (.uint64 value)) kind [] final results) :
    kind = .uint64 ∧
    FirTalos.Concrete.RefinedReturnPost {}
      (.scalar (.uint64 value)) .uint64 [] final results := by
  obtain ⟨witness, physical, runtime, failure, related, returned⟩ := post
  have typed := related.semanticValueAtAbi
  have sameKind : kind = .uint64 := by cases typed; rfl
  subst kind
  exact ⟨rfl, witness, physical, runtime, failure, related, returned⟩

/-- The captured return body evaluates from its actual bound parameter for
every UInt64 value and preserves the empty runtime exactly. CaptureShape
identifies this body with the original declaration's captured code. -/
theorem uint64IdentitySourceReturn
    (context : Fir.Wasm.Context) (value : UInt64) :
    CodeEvaluates context {}
      (bind [] uint64IdentityParameter.fvarId (.scalar (.uint64 value)))
      (.return uint64IdentityParameter.fvarId) {} (.scalar (.uint64 value)) := by
  exact .ret (lookup_bind_self _ _ _)

/-- The actual captured named call binds its one scalar argument and enters
the exact return body in one internal step. The complete initial runtime is
retained, even if its globals contain this name: a nonempty argument list does
not read the nullary cache, and this nonnullary declaration adds no cache frame.
No parameter-classifier, generated row or supported package is assumed. -/
theorem uint64IdentityNamedEntryStep
    (sourceExternals : ExternalImpl) (runtime : RuntimeState) (value : UInt64) :
    executeStep sourceExternals
      (initialState uint64IdentityProgram uint64IdentityDeclaration.name
        #[.scalar (.uint64 value)] runtime) =
      .next {
        program := uint64IdentityProgram
        control := .code (.return uint64IdentityParameter.fvarId)
        env := bind [] uint64IdentityParameter.fvarId (.scalar (.uint64 value))
        runtime } := by
  rfl

/-- Every named UInt64 input reaches its actual yielded value in two internal
next-steps, with the entire runtime unchanged and no continuation/cache frame.
The executable source runner therefore returns with any fuel of at least three
steps. This is a source-entry result, independent of the still-open compiler
classification and closed-package obligations. -/
theorem uint64IdentityNamedReturn
    (sourceExternals : ExternalImpl) (runtime : RuntimeState) (value : UInt64) :
    ExecSteps sourceExternals 2
      (initialState uint64IdentityProgram uint64IdentityDeclaration.name
        #[.scalar (.uint64 value)] runtime)
      { program := uint64IdentityProgram
        control := .yielded (.scalar (.uint64 value))
        env := bind [] uint64IdentityParameter.fvarId (.scalar (.uint64 value))
        runtime } ∧
    ∀ fuel,
      runProgram (fuel + 3) sourceExternals uint64IdentityProgram
        uint64IdentityDeclaration.name #[.scalar (.uint64 value)] runtime =
        .done (ReturnedObservation runtime (.scalar (.uint64 value))) := by
  refine ⟨?_, ?_⟩
  · exact .step (uint64IdentityNamedEntryStep sourceExternals runtime value)
      (.step (by rfl) (.refl _))
  · intro fuel
    rfl

/-- All-input correctness of the captured identity body and its canonical
target export, conditional only on the selected static row, supported package
and exact parameter-classifier equation. Canonical export lookup proves that
the row and package select the same target function. Entry, arity, source
evaluation and target termination are conclusions. Hosts are fixed before
arbitrary source externals and scalar inputs. This is body entry, not named
source invocation or correctness of Lean-to-LCNF capture. -/
theorem uint64IdentityConditionalBodyExport
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {target : FirTalos.AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (row : FirTalos.Concrete.ConcreteGeneratedInternalDeclaration
      uint64IdentityProgram uint64IdentityDeclaration context
      (.return uint64IdentityParameter.fvarId) sourceModule sourceFunction target)
    (spec : FirTalos.Concrete.ConcreteSupportedExport uint64IdentityProgram context
      (.return uint64IdentityParameter.fvarId) sourceModule sourceFunction target hosts
      uint64IdentityDeclaration.name.toString)
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64]) :
    ∀ (sourceExternals : ExternalImpl) (value : UInt64),
      ExecEvaluates sourceExternals
        ({ program := uint64IdentityProgram
           control := .code (.return uint64IdentityParameter.fvarId)
           env := bind [] uint64IdentityParameter.fvarId
             (.scalar (.uint64 value)) } : MachineState)
        (ReturnedObservation {} (.scalar (.uint64 value))) ∧
      FirTalos.Concrete.ConcreteExportTerminatesWith hosts.env target.wasmModule
        uint64IdentityDeclaration.name.toString
        (FirTalos.Concrete.initialStore sourceModule target.wasmModule) [.i64 value]
        (FirTalos.Concrete.RefinedReturnPost {} (.scalar (.uint64 value)) .uint64 []) := by
  have exported := row.canonicalExport spec.programNamesUnique spec.lowered spec.adapted
  have sameIndex : row.targetFunctionIndex = spec.targetFunctionIndex :=
    Option.some.inj (exported.symm.trans spec.exported)
  have selected := row.targetFunctionFound
  rw [sameIndex] at selected
  have sameTarget : row.targetFunction = spec.targetFunction :=
    Option.some.inj (selected.symm.trans spec.targetFunctionFound)
  intro sourceExternals value
  obtain ⟨entry, arity⟩ := uint64IdentitySelectedEntry row classified value
  rw [sameTarget] at entry arity
  have result := spec.correctReturn
    (sourceExternals := sourceExternals)
    (parameters := [.i64 value]) (callerTail := [])
    (uint64IdentitySourceReturn context value)
    (by simpa using entry) arity
  refine ⟨?_, ?_⟩
  · simpa [sourceCodeState, spec.contextProgram] using result.1
  · obtain ⟨kind, functionIndex, found, fuelBound, terminates⟩ := result.2
    refine ⟨functionIndex, found, fuelBound, ?_⟩
    intro fuel enough
    obtain ⟨results, final, executed, post⟩ := terminates fuel enough
    exact ⟨results, final, executed, (uint64IdentityReturnPost value post).2⟩

/-- Connect the actual named source invocation to the same canonical target
export under exactly the body theorem's static premises. Named entry preserves
the empty source runtime before returning; the complete exact-uint64 target
postcondition is retained. This neither constructs the static package nor
extends the concrete target guarantee to an arbitrary initial source runtime. -/
theorem uint64IdentityConditionalNamedExport
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {target : FirTalos.AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (row : FirTalos.Concrete.ConcreteGeneratedInternalDeclaration
      uint64IdentityProgram uint64IdentityDeclaration context
      (.return uint64IdentityParameter.fvarId) sourceModule sourceFunction target)
    (spec : FirTalos.Concrete.ConcreteSupportedExport uint64IdentityProgram context
      (.return uint64IdentityParameter.fvarId) sourceModule sourceFunction target hosts
      uint64IdentityDeclaration.name.toString)
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64]) :
    ∀ (sourceExternals : ExternalImpl) (value : UInt64),
      ExecEvaluates sourceExternals
        (initialState uint64IdentityProgram uint64IdentityDeclaration.name
          #[.scalar (.uint64 value)])
        (ReturnedObservation {} (.scalar (.uint64 value))) ∧
      FirTalos.Concrete.ConcreteExportTerminatesWith hosts.env target.wasmModule
        uint64IdentityDeclaration.name.toString
        (FirTalos.Concrete.initialStore sourceModule target.wasmModule) [.i64 value]
        (FirTalos.Concrete.RefinedReturnPost {} (.scalar (.uint64 value)) .uint64 []) := by
  intro sourceExternals value
  refine ⟨?_, (uint64IdentityConditionalBodyExport row spec classified
    sourceExternals value).2⟩
  exact run_done_sound sourceExternals _ 3 _
    ((uint64IdentityNamedReturn sourceExternals {} value).2 0)

/-- Construct the actual captured identity's supported export from its retained
production lowering, adaptation and public result-classification facts. The
actual source imports and host resolution are conclusions, so no independent
resolver certificate or cache-table assumption is supplied. The same output
module, adapted module, selected declaration and generated context are retained.
Parameter classification remains a separate premise of the dynamic endpoint;
this conditional construction does not prove either classifier or pipeline. -/
theorem uint64IdentitySupportedExportOfPipeline
    {sourceModule : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    {resultKind : AbiKind}
    (lowered : Fir.Wasm.lowerSupported uint64IdentityProgram = .ok sourceModule)
    (adapted : FirTalos.adapt sourceModule = .ok target)
    (resultClassified : Fir.Wasm.abiKind? uint64IdentityDeclaration.type =
      .ok (some resultKind)) :
    sourceModule.imports = #[] ∧
    FirTalos.Concrete.resolveHosts sourceModule = .ok { hosts := [] } ∧
    ∃ context sourceFunction,
      ∃ spec : FirTalos.Concrete.ConcreteSupportedExport uint64IdentityProgram
          context (.return uint64IdentityParameter.fvarId) sourceModule
          sourceFunction target { hosts := [] }
          uint64IdentityDeclaration.name.toString,
        context.cachedDeclarations = Fir.Wasm.cachedDeclarationNames uint64IdentityProgram ∧
        spec.sourceDeclaration = uint64IdentityDeclaration := by
  have declarations : uint64IdentityProgram.decls = #[uint64IdentityDeclaration] := by
    rfl
  have body : uint64IdentityDeclaration.value =
      .code (.return uint64IdentityParameter.fvarId) :=
    uint64IdentityCaptureShape.2.2.2.2
  have found : uint64IdentityProgram.findDecl? uint64IdentityDeclaration.name =
      some uint64IdentityDeclaration := by
    rw [uint64IdentityCaptureShape.1]
    exact uint64IdentityDeclaration.findDecl
  have imports := FirTalos.Concrete.lowerSupported_singletonReturn_imports_empty
    declarations body lowered
  have resolved := FirTalos.Concrete.resolveHosts_of_singletonReturnLowering
    declarations body lowered (FirTalos.Correctness.adapt_source_valid adapted)
  exact ⟨imports, resolved,
    FirTalos.Concrete.ConcreteSupportedExport.exists_ofSupportedPipeline
      uint64IdentityClosureFlow lowered adapted resolved found body resultClassified⟩

/-- Retain the production parameter row and supported export at the same
context and symbolic function. The root export supplies module-wide facts;
the selected row supplies the function-specific facts and canonical export.
No equality between independently chosen contexts is assumed. -/
theorem uint64IdentityGeneratedExportOfPipeline
    {sourceModule : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    {resultKind : AbiKind}
    (lowered : Fir.Wasm.lowerSupported uint64IdentityProgram = .ok sourceModule)
    (adapted : FirTalos.adapt sourceModule = .ok target)
    (resultClassified : Fir.Wasm.abiKind? uint64IdentityDeclaration.type =
      .ok (some resultKind)) :
    ∃ context sourceFunction,
      ∃ _row : FirTalos.Concrete.ConcreteGeneratedInternalDeclaration
          uint64IdentityProgram uint64IdentityDeclaration context
          (.return uint64IdentityParameter.fvarId) sourceModule sourceFunction target,
      ∃ spec : FirTalos.Concrete.ConcreteSupportedExport uint64IdentityProgram
          context (.return uint64IdentityParameter.fvarId) sourceModule
          sourceFunction target { hosts := [] }
          uint64IdentityDeclaration.name.toString,
        context.cachedDeclarations = Fir.Wasm.cachedDeclarationNames uint64IdentityProgram ∧
        spec.sourceDeclaration = uint64IdentityDeclaration := by
  obtain ⟨_, _, rootContext, rootFunction, rootSpec, rootCaches, rootDeclaration⟩ :=
    uint64IdentitySupportedExportOfPipeline lowered adapted resultClassified
  have found : uint64IdentityProgram.findDecl? uint64IdentityDeclaration.name =
      some uint64IdentityDeclaration := by
    simpa only [rootDeclaration] using rootSpec.sourceDeclarationFound
  obtain ⟨context, sourceFunction, _, ⟨row⟩⟩ :=
    FirTalos.Concrete.ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline
      (caller := rootContext) rootSpec.contextProgram rootCaches
      rootSpec.programNamesUnique lowered adapted found
      uint64IdentityCaptureShape.2.2.2.2 resultClassified
  let supported :=
    FirTalos.Concrete.ConcreteGeneratedInternalDeclaration.toSupportedFunction rootSpec row
  let spec : FirTalos.Concrete.ConcreteSupportedExport uint64IdentityProgram
      context (.return uint64IdentityParameter.fvarId) sourceModule
      sourceFunction target { hosts := [] }
      uint64IdentityDeclaration.name.toString := {
    supported with
    exported := row.canonicalExport rootSpec.programNamesUnique lowered adapted }
  exact ⟨context, sourceFunction, row, spec, row.contextCaches, rfl⟩

/-- Named source-to-export correctness for the actual compiler outputs.
Successful lowering/adaptation and the two public classifier equations are
the static inputs. Generated rows, supported exports, host resolution and
dynamic execution are no longer supplied by the caller. -/
theorem uint64IdentityConditionalPipelineExport
    {sourceModule : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    {resultKind : AbiKind}
    (lowered : Fir.Wasm.lowerSupported uint64IdentityProgram = .ok sourceModule)
    (adapted : FirTalos.adapt sourceModule = .ok target)
    (resultClassified : Fir.Wasm.abiKind? uint64IdentityDeclaration.type =
      .ok (some resultKind))
    (parametersClassified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64]) :
    ∀ (sourceExternals : ExternalImpl) (value : UInt64),
      ExecEvaluates sourceExternals
        (initialState uint64IdentityProgram uint64IdentityDeclaration.name
          #[.scalar (.uint64 value)])
        (ReturnedObservation {} (.scalar (.uint64 value))) ∧
      FirTalos.Concrete.ConcreteExportTerminatesWith
        ({ hosts := [] } : FirTalos.Concrete.ResolvedHosts).env target.wasmModule
        uint64IdentityDeclaration.name.toString
        (FirTalos.Concrete.initialStore sourceModule target.wasmModule) [.i64 value]
        (FirTalos.Concrete.RefinedReturnPost {} (.scalar (.uint64 value)) .uint64 []) := by
  obtain ⟨context, sourceFunction, row, spec, _⟩ :=
    uint64IdentityGeneratedExportOfPipeline lowered adapted resultClassified
  exact uint64IdentityConditionalNamedExport row spec parametersClassified

/-- For this captured identity, exact parameter classification also determines
public result classification because both annotations are the same type.
This is an implication from the retained classifier equation, not a closed
proof of the opaque type classifier. -/
theorem uint64IdentityResultClassifiedOfParameters
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64]) :
    Fir.Wasm.abiKind? uint64IdentityDeclaration.type = .ok (some .uint64) := by
  have parameters := uint64IdentityCaptureShape.2.2.1
  have sameType : uint64IdentityDeclaration.type = uint64IdentityParameter.type := by
    rfl
  rw [sameType]
  unfold Fir.Wasm.declarationParameterKinds? at classified
  rw [parameters] at classified
  cases selected : Fir.Wasm.abiKind? uint64IdentityParameter.type with
  | error error =>
    simp [Fir.Wasm.declarationParamKind?, selected] at classified
  | ok result =>
    cases result with
    | none =>
      simp [Fir.Wasm.declarationParamKind?, selected] at classified
    | some kind =>
      cases erased : Fir.Wasm.erasedOnlyParameter uint64IdentityProgram
          uint64IdentityDeclaration uint64IdentityParameter <;>
        simp_all [Fir.Wasm.declarationParamKind?]

/-- The captured identity needs only lowering success, adaptation success and
exact parameter classification at the public execution boundary. Result
classification follows from that parameter fact and the captured type identity. -/
theorem uint64IdentityExportOfClassifiedPipeline
    {sourceModule : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    (lowered : Fir.Wasm.lowerSupported uint64IdentityProgram = .ok sourceModule)
    (adapted : FirTalos.adapt sourceModule = .ok target)
    (parametersClassified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64]) :
    ∀ (sourceExternals : ExternalImpl) (value : UInt64),
      ExecEvaluates sourceExternals
        (initialState uint64IdentityProgram uint64IdentityDeclaration.name
          #[.scalar (.uint64 value)])
        (ReturnedObservation {} (.scalar (.uint64 value))) ∧
      FirTalos.Concrete.ConcreteExportTerminatesWith
        ({ hosts := [] } : FirTalos.Concrete.ResolvedHosts).env target.wasmModule
        uint64IdentityDeclaration.name.toString
        (FirTalos.Concrete.initialStore sourceModule target.wasmModule) [.i64 value]
        (FirTalos.Concrete.RefinedReturnPost {} (.scalar (.uint64 value)) .uint64 []) := by
  exact uint64IdentityConditionalPipelineExport lowered adapted
    (uint64IdentityResultClassifiedOfParameters parametersClassified) parametersClassified

private theorem uint64IdentityParameterFacts
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64]) :
    Fir.Wasm.abiKind? uint64IdentityParameter.type = .ok (some .uint64) ∧
    Fir.Wasm.erasedOnlyParameter uint64IdentityProgram
      uint64IdentityDeclaration uint64IdentityParameter = false := by
  have paramClassified := uint64IdentityResultClassifiedOfParameters classified
  have sameType : uint64IdentityDeclaration.type = uint64IdentityParameter.type := by rfl
  rw [sameType] at paramClassified
  refine ⟨paramClassified, ?_⟩
  have parameters := uint64IdentityCaptureShape.2.2.1
  cases erased : Fir.Wasm.erasedOnlyParameter uint64IdentityProgram
      uint64IdentityDeclaration uint64IdentityParameter <;>
    simp_all [Fir.Wasm.declarationParameterKinds?, Fir.Wasm.declarationParamKind?]

/-- The actual captured identity meets production support checking once its
parameter classifier and exact signature scope check are supplied. The latter
retains the production partial free-variable collector explicitly. -/
theorem uint64IdentitySupportedOfTypeScope
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64])
    (typeScope : Fir.LeanIR.ImpureHygiene.exprScoped [uint64IdentityParameter.fvarId]
      uint64IdentityParameter.type = true) :
    Fir.Wasm.WasmSupported uint64IdentityProgram := by
  obtain ⟨paramClassified, erased⟩ := uint64IdentityParameterFacts classified
  have result := uint64IdentityResultClassifiedOfParameters classified
  have declarations : uint64IdentityProgram.decls = #[uint64IdentityDeclaration] := by rfl
  have parameters := uint64IdentityCaptureShape.2.2.1
  have body := uint64IdentityCaptureShape.2.2.2.2
  have sameType : uint64IdentityDeclaration.type = uint64IdentityParameter.type := by rfl
  have hygiene : Fir.LeanIR.ImpureHygiene.declHygienic uint64IdentityDeclaration = true := by
    simp [Fir.LeanIR.ImpureHygiene.declHygienic, parameters, body,
      Fir.LeanIR.ImpureHygiene.paramIds, Fir.LeanIR.ImpureHygiene.codeBinders,
      Fir.LeanIR.ImpureHygiene.bindersUnique, Fir.LeanIR.ImpureHygiene.bindersUnique.go,
      typeScope, sameType, Fir.LeanIR.ImpureHygiene.codeScoped]
  have unique : Fir.Wasm.declarationParameterIdsUnique uint64IdentityDeclaration = true := by
    decide
  have supported : Fir.Wasm.supportedDecl uint64IdentityProgram uint64IdentityDeclaration = true := by
    simp [Fir.Wasm.supportedDecl, hygiene, unique, Fir.Wasm.abiTypeKnown, result,
      Fir.Wasm.addSupportedDeclarationParams?, parameters, paramClassified,
      Fir.Wasm.declarationParamKind?, erased, Fir.Wasm.insertLocal, body,
      Fir.Wasm.effectiveDeclarationResultKind?, Fir.Wasm.supportedCode,
      Fir.Wasm.supportedCodeWithJoins, Fir.Wasm.findLocalKind?, Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines]
  have allSupported : uint64IdentityProgram.decls.all (Fir.Wasm.supportedDecl uint64IdentityProgram) = true := by
    rw [Array.all_eq_true']
    intro declaration member
    rw [declarations] at member
    simp only [Array.mem_singleton] at member
    subst declaration
    exact supported
  have reuse : Fir.Wasm.reuseCapacitySafeProgram uint64IdentityProgram = true := by
    unfold Fir.Wasm.reuseCapacitySafeProgram
    rw [declarations]
    simp [body, Fir.Wasm.reuseCapacitySafeCode]
  simp [Fir.Wasm.WasmSupported, Fir.Wasm.supportedProgram,
    allSupported, uint64IdentityClosureFlow, reuse]

/-- Production supported lowering succeeds once the two captured static checks
are supplied. The actual cache table is retained, not assumed to be empty. -/
theorem uint64IdentityLoweringOfTypeScope
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64])
    (typeScope : Fir.LeanIR.ImpureHygiene.exprScoped [uint64IdentityParameter.fvarId]
      uint64IdentityParameter.type = true) :
    ∃ sourceModule, Fir.Wasm.lowerSupported uint64IdentityProgram = .ok sourceModule ∧
      sourceModule.initializers = Fir.Wasm.cachedDeclarationNames uint64IdentityProgram := by
  obtain ⟨paramClassified, erased⟩ := uint64IdentityParameterFacts classified
  have result := uint64IdentityResultClassifiedOfParameters classified
  have declarations : uint64IdentityProgram.decls = #[uint64IdentityDeclaration] := by rfl
  have parameters := uint64IdentityCaptureShape.2.2.1
  have body := uint64IdentityCaptureShape.2.2.2.2
  have accepted := uint64IdentitySupportedOfTypeScope classified typeScope
  simp only [Fir.Wasm.WasmSupported, Fir.Wasm.supportedProgram, Bool.and_eq_true] at accepted
  have supported : Fir.Wasm.supportedDecl uint64IdentityProgram uint64IdentityDeclaration = true :=
    (Array.all_eq_true'.mp accepted.1.1) _ (by simp [declarations])
  have validated : Fir.Wasm.validateSupported uint64IdentityProgram = .ok () := by
    unfold Fir.Wasm.validateSupported
    rw [declarations]
    simp [Fir.Wasm.validateSupportedDecl, body, supported, Fir.Wasm.reuseCapacitySafeCode]
    rfl
  have compiled : Fir.Wasm.compileCode
      { program := uint64IdentityProgram,
        localKinds := [(uint64IdentityParameter.fvarId, .uint64)],
        cachedDeclarations := Fir.Wasm.cachedDeclarationNames uint64IdentityProgram }
      (.return uint64IdentityParameter.fvarId) =
      .ok [.localGet uint64IdentityParameter.fvarId, .ret] := by
    apply Fir.Wasm.compileCode_return (kind := .uint64)
    simp [Fir.Wasm.getLocal, Fir.Wasm.findLocalKind?]
  unfold Fir.Wasm.lowerSupported
  rw [validated]
  unfold Fir.Wasm.lower Fir.Wasm.lowerWithClosureTargetFilter
  rw [declarations]
  simp [Fir.Wasm.lowerDeclWithClosureCandidates, body, Fir.Wasm.addDeclarationParams,
    parameters, Fir.Wasm.checkedDeclarationParamKind, Fir.Wasm.checkedAbiKind?,
    paramClassified, erased, Fir.Wasm.insertLocal,
    Fir.Wasm.collectLocals, Fir.Wasm.collectLocalKindInsertions,
    Fir.Wasm.applyLocalKindInsertions, Fir.Wasm.refineNamedCallLocalKinds,
    Fir.Wasm.collectEffectiveLocalKindUpdates, Fir.Wasm.applyEffectiveLocalKindUpdates,
    Fir.Wasm.effectiveDeclarationResultKind?, result, Bind.bind, pure, Except.bind, Except.pure, compiled,
    Fir.Wasm.collectRuntimeOps, Fir.Wasm.collectRuntimeOpsFrom,
    Fir.Wasm.collectRuntimeOpsFrom.collectInstruction,
    Fir.Wasm.collectClosureDispatch, Fir.Wasm.collectClosureDescriptors]

/-- The actual successful lowering output has one scalar return function and
retains the production cache table. This is a consequence of lowering, not
an independently supplied symbolic-module premise. -/
theorem uint64IdentityLoweredModuleShape
    {sourceModule : Fir.Wasm.Module}
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64])
    (lowered : Fir.Wasm.lowerSupported uint64IdentityProgram = .ok sourceModule) :
    sourceModule = {
      imports := #[]
      runtimeOperations := #[]
      functions := #[{
        name := uint64IdentityDeclaration.name
        params := #[(uint64IdentityParameter.fvarId, .uint64)]
        results := #[.uint64]
        locals := #[]
        body := [.localGet uint64IdentityParameter.fvarId, .ret] }]
      exports := #[uint64IdentityDeclaration.name]
      initializers := Fir.Wasm.cachedDeclarationNames uint64IdentityProgram } := by
  obtain ⟨paramClassified, erased⟩ := uint64IdentityParameterFacts classified
  have result := uint64IdentityResultClassifiedOfParameters classified
  have declarations : uint64IdentityProgram.decls = #[uint64IdentityDeclaration] := by rfl
  have parameters := uint64IdentityCaptureShape.2.2.1
  have body := uint64IdentityCaptureShape.2.2.2.2
  have ordinary := FirTalos.Concrete.LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered
  have compiled : Fir.Wasm.compileCode
      { program := uint64IdentityProgram,
        localKinds := [(uint64IdentityParameter.fvarId, .uint64)],
        cachedDeclarations := Fir.Wasm.cachedDeclarationNames uint64IdentityProgram }
      (.return uint64IdentityParameter.fvarId) =
      .ok [.localGet uint64IdentityParameter.fvarId, .ret] := by
    apply Fir.Wasm.compileCode_return (kind := .uint64)
    simp [Fir.Wasm.getLocal, Fir.Wasm.findLocalKind?]
  unfold Fir.Wasm.lower Fir.Wasm.lowerWithClosureTargetFilter at ordinary
  rw [declarations] at ordinary
  simpa [Fir.Wasm.lowerDeclWithClosureCandidates, body, Fir.Wasm.addDeclarationParams,
    parameters, Fir.Wasm.checkedDeclarationParamKind, Fir.Wasm.checkedAbiKind?,
    paramClassified, erased, Fir.Wasm.insertLocal,
    Fir.Wasm.collectLocals, Fir.Wasm.collectLocalKindInsertions,
    Fir.Wasm.applyLocalKindInsertions, Fir.Wasm.refineNamedCallLocalKinds,
    Fir.Wasm.collectEffectiveLocalKindUpdates, Fir.Wasm.applyEffectiveLocalKindUpdates,
    Fir.Wasm.effectiveDeclarationResultKind?, result, Bind.bind, pure, Except.bind, Except.pure, compiled,
    Fir.Wasm.collectRuntimeOps, Fir.Wasm.collectRuntimeOpsFrom,
    Fir.Wasm.collectRuntimeOpsFrom.collectInstruction,
    Fir.Wasm.collectClosureDispatch, Fir.Wasm.collectClosureDescriptors] using ordinary.symm

/-- Symbolic validation of the actual lowered one-parameter identity excludes
all lazy-cache initializers: its only function is nonnullary. -/
theorem uint64IdentityCacheNamesOfValidation
    {sourceModule : Fir.Wasm.Module}
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64])
    (lowered : Fir.Wasm.lowerSupported uint64IdentityProgram = .ok sourceModule)
    (validated : Fir.Wasm.validateModule sourceModule = .ok ()) :
    Fir.Wasm.cachedDeclarationNames uint64IdentityProgram = #[] := by
  have accepted := Fir.Wasm.lazyCacheInitializersValid_of_validateModule validated
  rw [uint64IdentityLoweredModuleShape classified lowered] at accepted
  simp [Fir.Wasm.Module.lazyCacheInitializersValid, Fir.Wasm.Module.callSignature?,
    Fir.Wasm.Function.signature] at accepted
  apply Array.eq_empty_of_size_eq_zero
  by_contra nonzero
  have first := accepted.2 0 (Nat.pos_of_ne_zero nonzero)
  split_ifs at first; simp_all

private theorem uint64IdentityReturnTerminal (sourceModule : Fir.Wasm.Module) :
    FirTalos.functionTerminal sourceModule {
      name := uint64IdentityDeclaration.name
      params := #[(uint64IdentityParameter.fvarId, .uint64)]
      results := #[.uint64]
      locals := #[]
      body := [.localGet uint64IdentityParameter.fvarId, .ret] } = [] := by
  unfold FirTalos.functionTerminal
  generalize checked : Fir.Wasm.checkInstructions
    { module := sourceModule
      function := {
        name := uint64IdentityDeclaration.name
        params := #[(uint64IdentityParameter.fvarId, .uint64)]
        results := #[.uint64]
        locals := #[]
        body := [.localGet uint64IdentityParameter.fvarId, .ret] }
      locals := [(uint64IdentityParameter.fvarId, .uint64)] }
    (some []) [.localGet uint64IdentityParameter.fvarId, .ret] = outcome
  cases outcome <;> simp [checked]

/-- For the actual captured scalar-return module, symbolic validation suffices
for successful production adaptation. -/
theorem uint64IdentityAdaptationOfValidation
    {sourceModule : Fir.Wasm.Module}
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64])
    (lowered : Fir.Wasm.lowerSupported uint64IdentityProgram = .ok sourceModule)
    (validated : Fir.Wasm.validateModule sourceModule = .ok ()) :
    ∃ target, FirTalos.adapt sourceModule = .ok target := by
  have targetValidated : ({
      funcs := [{ params := [.i64], results := [.i64], body := [.localGet 0, .ret] }]
      exports := [{ name := uint64IdentityDeclaration.name.toString, funcIdx := 0 }]
    } : Wasm.Module).validate = .ok () := by
    generalize uint64IdentityDeclaration.name.toString = exportName
    cbv
  have cacheEmpty := uint64IdentityCacheNamesOfValidation classified lowered validated
  have shape := uint64IdentityLoweredModuleShape classified lowered
  rw [shape, cacheEmpty] at validated ⊢
  simp [FirTalos.adapt, validated, FirTalos.function, FirTalos.instructions,
    FirTalos.instruction, FirTalos.findFVar?, uint64IdentityReturnTerminal,
    FirTalos.abiKind, FirTalos.valueType, Fir.Wasm.AbiKind.valueType, targetValidated,
    FirTalos.globalDecls, Fir.Wasm.Module.cacheGlobalKinds,
    Bind.bind, pure, Except.bind, Except.pure]

/-- The actual lowered identity needs no independently supplied adaptation
certificate: symbolic validation produces the target module used for every
input in the named-source and concrete-export correctness conclusion. -/
theorem uint64IdentityExportOfValidatedLowering
    {sourceModule : Fir.Wasm.Module}
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64])
    (lowered : Fir.Wasm.lowerSupported uint64IdentityProgram = .ok sourceModule)
    (validated : Fir.Wasm.validateModule sourceModule = .ok ()) :
    ∃ target, FirTalos.adapt sourceModule = .ok target ∧
      ∀ (sourceExternals : ExternalImpl) (value : UInt64),
        ExecEvaluates sourceExternals
          (initialState uint64IdentityProgram uint64IdentityDeclaration.name
            #[.scalar (.uint64 value)])
          (ReturnedObservation {} (.scalar (.uint64 value))) ∧
        FirTalos.Concrete.ConcreteExportTerminatesWith
          ({ hosts := [] } : FirTalos.Concrete.ResolvedHosts).env target.wasmModule
          uint64IdentityDeclaration.name.toString
          (FirTalos.Concrete.initialStore sourceModule target.wasmModule) [.i64 value]
          (FirTalos.Concrete.RefinedReturnPost {} (.scalar (.uint64 value)) .uint64 []) := by
  obtain ⟨target, adapted⟩ :=
    uint64IdentityAdaptationOfValidation classified lowered validated
  exact ⟨target, adapted,
    uint64IdentityExportOfClassifiedPipeline lowered adapted classified⟩

/-- The scalar identity's ABI row admits exactly one source UInt64 scalar and
its identical i64 word. This characterization is independent of the witness:
no address map or heap condition constrains these scalar arguments. -/
theorem uint64IdentityArgumentShape
    (witness : RefinementWitness)
    (parameters : List Wasm.Value) (arguments : List Value) :
    FirTalos.Concrete.ConstructorArgumentsRelated witness [.uint64]
      parameters arguments ↔
      ∃ value : UInt64,
        parameters = [.i64 value] ∧ arguments = [.scalar (.uint64 value)] := by
  constructor
  · intro related
    cases related with
    | cons head rest =>
      cases rest
      cases head with
      | word32 lane => cases lane
      | word64 lane => cases lane; exact ⟨_, rfl, rfl⟩
      | float32Bits lane => cases lane
      | float64Bits lane => cases lane
  · rintro ⟨value, rfl, rfl⟩
    exact .cons (.word64 .uint64) .nil

/-- Named source execution of the captured return body does not inspect the
argument's scalar constructor. Every single semantic argument reaches return;
ABI admissibility is a separate entry contract, not a source-machine guard. -/
theorem uint64IdentityNamedReturnOfSingleArgument
    (sourceExternals : ExternalImpl) (runtime : RuntimeState) (argument : Value) :
    ExecSteps sourceExternals 2
      (initialState uint64IdentityProgram uint64IdentityDeclaration.name
        #[argument] runtime)
      { program := uint64IdentityProgram
        control := .yielded argument
        env := bind [] uint64IdentityParameter.fvarId argument
        runtime } ∧
    ∀ fuel,
      runProgram (fuel + 3) sourceExternals uint64IdentityProgram
        uint64IdentityDeclaration.name #[argument] runtime =
        .done (ReturnedObservation runtime argument) := by
  refine ⟨?_, ?_⟩
  · exact .step (by rfl) (.step (by rfl) (.refl _))
  · intro fuel
    rfl

/-- The exact public argument relation suffices to construct source parameter
binding, full concrete entry and arity for the actual generated row. An
arbitrary scalar relation witness is enough: the initial store's own witness
is derived, not required as a caller certificate. -/
theorem uint64IdentityEntryOfRelatedArguments
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {target : FirTalos.AdaptedModule}
    (row : FirTalos.Concrete.ConcreteGeneratedInternalDeclaration
      uint64IdentityProgram uint64IdentityDeclaration context
      (.return uint64IdentityParameter.fvarId) sourceModule sourceFunction target)
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64])
    {witness : RefinementWitness}
    {parameters : List Wasm.Value} {arguments : Array Value}
    (related : FirTalos.Concrete.ConstructorArgumentsRelated witness [.uint64]
      parameters arguments.toList) :
    ∃ sourceEnv,
      bindParams uint64IdentityDeclaration.params arguments = .ok sourceEnv ∧
      FirTalos.Concrete.StateRelated sourceFunction {} sourceEnv
        (FirTalos.Concrete.initialStore sourceModule target.wasmModule)
        (row.targetFunction.toLocals parameters.reverse)
        (initialWitness (FirTalos.Concrete.closureDispatch sourceModule)
          (FirTalos.Concrete.closureDescriptors sourceModule)) ∧
      parameters.length = row.targetFunction.numParams := by
  obtain ⟨value, rfl, source⟩ :=
    (uint64IdentityArgumentShape witness parameters arguments.toList).mp related
  have sourceEq : arguments = #[.scalar (.uint64 value)] := by
    simpa using congrArg List.toArray source
  subst arguments
  obtain ⟨entry, arity⟩ := uint64IdentitySelectedEntry row classified value
  exact ⟨bind [] uint64IdentityParameter.fvarId (.scalar (.uint64 value)),
    rfl, by simpa using entry, arity⟩

/-- Source return alone does not establish the scalar export's entry contract.
A usize value is returned by the untyped source machine, although no physical
argument row represents that semantic constructor at the uint64 ABI. Both
scalar kinds use i64 carriers, so lane width alone cannot supply this fact. -/
theorem uint64IdentitySameCarrierIsNotEntry
    (sourceExternals : ExternalImpl) (runtime : RuntimeState) (value : UInt64) :
    runProgram 3 sourceExternals uint64IdentityProgram
      uint64IdentityDeclaration.name #[.usize value] runtime =
      .done (ReturnedObservation runtime (.usize value)) ∧
    ∀ (witness : RefinementWitness) (parameters : List Wasm.Value),
      ¬ FirTalos.Concrete.ConstructorArgumentsRelated witness [.uint64]
        parameters [.usize value] := by
  refine ⟨(uint64IdentityNamedReturnOfSingleArgument sourceExternals runtime
    (.usize value)).2 0, ?_⟩
  intro witness parameters related
  obtain ⟨_, _, impossible⟩ :=
    (uint64IdentityArgumentShape witness parameters [.usize value]).mp related
  cases impossible

/-- Successful production adaptation identifies the actual target module:
a single exported i64 identity, with no imports, memory or global declarations.
The shape is a consequence of the retained compiler equations, not a supplied
handwritten target-module premise. -/
theorem uint64IdentityAdaptedModuleShape
    {sourceModule : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64])
    (lowered : Fir.Wasm.lowerSupported uint64IdentityProgram = .ok sourceModule)
    (adapted : FirTalos.adapt sourceModule = .ok target) :
    target.wasmModule = {
      funcs := [{ params := [.i64], results := [.i64], body := [.localGet 0, .ret] }]
      exports := [{ name := uint64IdentityDeclaration.name.toString, funcIdx := 0 }] } := by
  have validated := FirTalos.Correctness.adapt_source_valid adapted
  have cacheEmpty := uint64IdentityCacheNamesOfValidation classified lowered validated
  have shape := uint64IdentityLoweredModuleShape classified lowered
  rw [shape, cacheEmpty] at validated adapted
  have targetValidated : ({
      funcs := [{ params := [.i64], results := [.i64], body := [.localGet 0, .ret] }]
      exports := [{ name := uint64IdentityDeclaration.name.toString, funcIdx := 0 }]
    } : Wasm.Module).validate = .ok () := by
    generalize uint64IdentityDeclaration.name.toString = exportName
    cbv
  simp [FirTalos.adapt, validated, FirTalos.function, FirTalos.instructions,
    FirTalos.instruction, FirTalos.findFVar?, uint64IdentityReturnTerminal,
    FirTalos.abiKind, FirTalos.valueType, Fir.Wasm.AbiKind.valueType, targetValidated,
    FirTalos.globalDecls, Fir.Wasm.Module.cacheGlobalKinds,
    Bind.bind, pure, Except.bind, Except.pure] at adapted
  cases adapted
  rfl

/-- The actual compiled target identity returns the same i64 word and leaves
its entire input store unchanged. Any positive interpreter fuel suffices.
This is a target-only statement for arbitrary stores and host environments;
it assumes no source-runtime relation. -/
theorem uint64IdentityTargetRun
    {sourceModule : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64])
    (lowered : Fir.Wasm.lowerSupported uint64IdentityProgram = .ok sourceModule)
    (adapted : FirTalos.adapt sourceModule = .ok target)
    {host : Type} (initial : Wasm.Store host) (hostEnv : Wasm.HostEnv host)
    (value : UInt64) :
    target.wasmModule.findExport uint64IdentityDeclaration.name.toString = some 0 ∧
    ∀ fuel, Wasm.run (fuel + 1) target.wasmModule 0 initial [.i64 value] hostEnv =
      .Success [.i64 value] initial := by
  rw [uint64IdentityAdaptedModuleShape classified lowered adapted]
  constructor
  · simp [Wasm.Module.findExport]
  · intro fuel
    simp [Wasm.run, Wasm.exec, Wasm.execOne.eq_def,
      Wasm.Function.toLocals, Wasm.Function.numParams, Wasm.Locals.get]

/-- Named source/concrete-export correctness extends to any initially related
runtime and clear concrete failure channel. The actual target returns the
argument without changing the store, so no empty-runtime restriction, heap
allocation bound or future-execution premise is needed for this identity.
Compilation and the target module are fixed before the runtime and input. -/
theorem uint64IdentityExportFromRelatedRuntime
    {sourceModule : Fir.Wasm.Module}
    (classified : Fir.Wasm.declarationParameterKinds? uint64IdentityProgram
      uint64IdentityDeclaration = some #[.uint64])
    (lowered : Fir.Wasm.lowerSupported uint64IdentityProgram = .ok sourceModule)
    (validated : Fir.Wasm.validateModule sourceModule = .ok ()) :
    ∃ target, FirTalos.adapt sourceModule = .ok target ∧
      ∀ (sourceExternals : ExternalImpl) (runtime : RuntimeState)
        (initial : Wasm.Store FirTalos.Concrete.Host)
        (witness : RefinementWitness) (value : UInt64),
        ConcreteRuntimeRel initial.host.runtime witness runtime →
        initial.host.failure? = none →
        ExecEvaluates sourceExternals
          (initialState uint64IdentityProgram uint64IdentityDeclaration.name
            #[.scalar (.uint64 value)] runtime)
          (ReturnedObservation runtime (.scalar (.uint64 value))) ∧
        FirTalos.Concrete.ConcreteExportTerminatesWith
          ({ hosts := [] } : FirTalos.Concrete.ResolvedHosts).env target.wasmModule
          uint64IdentityDeclaration.name.toString initial [.i64 value]
          (FirTalos.Concrete.RefinedReturnPost runtime (.scalar (.uint64 value))
            .uint64 []) := by
  obtain ⟨target, adapted⟩ :=
    uint64IdentityAdaptationOfValidation classified lowered validated
  refine ⟨target, adapted, ?_⟩
  intro sourceExternals runtime initial witness value related clear
  refine ⟨run_done_sound sourceExternals _ 3 _
    ((uint64IdentityNamedReturn sourceExternals runtime value).2 0), ?_⟩
  have targetRun := uint64IdentityTargetRun classified lowered adapted initial
    ({ hosts := [] } : FirTalos.Concrete.ResolvedHosts).env value
  refine ⟨0, targetRun.1,
    Wasm.TerminatesWith.of_run 1 [.i64 value] initial (targetRun.2 0) ?_⟩
  exact ⟨witness, .i64 value, related, clear, .word64 .uint64, rfl⟩

open private fvarForwardedToErasedParameterAux from Fir.Wasm.Lower

/-- The production classifier retains the single parameter used by the return. -/
theorem uint64IdentityParametersClassified :
    declarationParameterKinds? uint64IdentityProgram uint64IdentityDeclaration =
      some #[.uint64] := by
  have body := uint64IdentityCaptureShape.2.2.2.2
  have retained : erasedOnlyParameter uint64IdentityProgram uint64IdentityDeclaration
      uint64IdentityParameter = false := by
    have forwarded : fvarForwardedToErasedParameter uint64IdentityProgram
        uint64IdentityParameter.fvarId (.return uint64IdentityParameter.fvarId) = false := by
      simp only [fvarForwardedToErasedParameter, fvarForwardedToErasedParameterAux]
    simp only [erasedOnlyParameter, body, forwarded, Bool.and_false]
  simp [declarationParameterKinds?, uint64IdentityCaptureShape.2.2.1,
    declarationParamKind?, uint64IdentityCaptureShape.2.2.2.1, abiKind?_uint64, retained]

theorem uint64IdentityCacheEmpty : cachedDeclarationNames uint64IdentityProgram = #[] := by
  have declarations : uint64IdentityProgram.decls = #[uint64IdentityDeclaration] := rfl
  simp [cachedDeclarationNames, declarations, uint64IdentityCaptureShape.2.2.2.2,
    collectCachedCallsCode_return]

theorem uint64IdentityTypeScope :
    Fir.LeanIR.ImpureHygiene.exprScoped [uint64IdentityParameter.fvarId]
      uint64IdentityParameter.type = true := by
  rw [uint64IdentityCaptureShape.2.2.2.1]
  exact Fir.LeanIR.ImpureHygiene.exprScoped_const _ _ _

theorem uint64IdentityLowering :
    ∃ source, lowerSupported uint64IdentityProgram = .ok source := by
  obtain ⟨source, lowered, _⟩ :=
    uint64IdentityLoweringOfTypeScope uint64IdentityParametersClassified uint64IdentityTypeScope
  exact ⟨source, lowered⟩

theorem uint64IdentityValidated
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported uint64IdentityProgram = .ok source) :
    validateModule source = .ok () := by
  rw [uint64IdentityLoweredModuleShape uint64IdentityParametersClassified lowered,
    uint64IdentityCacheEmpty]
  cbv

theorem uint64IdentityAdaptation {source : Fir.Wasm.Module}
    (lowered : lowerSupported uint64IdentityProgram = .ok source) :
    ∃ target, FirTalos.adapt source = .ok target :=
  uint64IdentityAdaptationOfValidation uint64IdentityParametersClassified lowered
    (uint64IdentityValidated lowered)

/-- Compile the retained identity once, then run its source and target
for every UInt64 input from their initial states. -/
theorem uint64IdentityExportInstance :
    ∃ (source : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
      (hosts : FirTalos.Concrete.ResolvedHosts),
      lowerSupported uint64IdentityProgram = .ok source ∧
      FirTalos.adapt source = .ok target ∧
      FirTalos.Concrete.resolveHosts source = .ok hosts ∧
      ∀ (sourceExternals : ExternalImpl) (value : UInt64),
        ExecEvaluates sourceExternals
          (initialState uint64IdentityProgram uint64IdentityDeclaration.name
            #[.scalar (.uint64 value)])
          (ReturnedObservation {} (.scalar (.uint64 value))) ∧
        FirTalos.Concrete.ConcreteExportTerminatesWith hosts.env target.wasmModule
          uint64IdentityDeclaration.name.toString
          (FirTalos.Concrete.initialStore source target.wasmModule) [.i64 value]
          (FirTalos.Concrete.RefinedReturnPost {} (.scalar (.uint64 value)) .uint64 []) := by
  obtain ⟨source, lowered⟩ := uint64IdentityLowering
  have validated := uint64IdentityValidated lowered
  obtain ⟨target, adapted, executes⟩ :=
    uint64IdentityExportOfValidatedLowering uint64IdentityParametersClassified lowered validated
  have declarations : uint64IdentityProgram.decls = #[uint64IdentityDeclaration] := rfl
  have resolved := FirTalos.Concrete.resolveHosts_of_singletonReturnLowering declarations
    uint64IdentityCaptureShape.2.2.2.2 lowered validated
  exact ⟨source, target, { hosts := [] }, lowered, adapted, resolved, executes⟩

end FirBlueprint.Targets
