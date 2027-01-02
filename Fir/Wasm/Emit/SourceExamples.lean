module

public import Fir.Validation.WasmSource
public import Fir.Wasm.Emit.PrettyFormat
public import Fir.Wasm.Emit.ScalarBoxingExamples
public import Fir.Wasm.Emit.Source
public import Fir.Wasm.Emit.SourceArrayAppendFixture
public import Fir.Wasm.Emit.SourceClosedFixture
public import Fir.Wasm.Emit.SourceDependencyExamples
public import Fir.Wasm.Emit.SourceOwnershipFixture
public import Fir.Wasm.PrettyFormat
public import Lean.Elab.Command
meta import Fir.Validation.WasmSource
meta import Fir.Wasm.Emit.PrettyFormat
meta import Fir.Wasm.Emit.ScalarBoxingExamples
meta import Fir.Wasm.Emit.Source
meta import Fir.Wasm.Emit.SourceArrayAppendFixture
meta import Fir.Wasm.Emit.SourceClosedFixture
meta import Fir.Wasm.Emit.SourceDependencyExamples
meta import Fir.Wasm.Emit.SourceOwnershipFixture
meta import Fir.Wasm.PrettyFormat
meta import Lean.Elab.Command

@[expose] public section

namespace Fir.Wasm.Emit.SourceExamples

open Lean Elab Command
open Fir.Wasm.Emit.Source

def idFloat32Fixture (value : Float32) : Float32 := value

def idFloatFixture (value : Float) : Float := value

def preserveAliasedBytes (first second : ByteArray) : ByteArray × ByteArray :=
  (first, second)

def optionNatChangedFixture (prior next : Option Nat) : Bool :=
  prior != next

@[extern "fir_source_external_adapter_fixture"]
opaque externalAdapterFixture (value : UInt32) : UInt32

@[noinline] def invokeUInt32Fixture (function : UInt32 → UInt32)
    (value : UInt32) : UInt32 :=
  function value

def externalAdapterEntryFixture (value : UInt32) : UInt32 :=
  invokeUInt32Fixture externalAdapterFixture value

#guard Fir.Wasm.Emit.CompilerPrivate.specializationCallerCandidates
    `List.foldl._at_.Array.appendList.spec_0._redArg == #[`Array.appendList]

#guard Fir.Wasm.Emit.CompilerPrivate.specializationCallerCandidates
    `List.zipWith._at_.List.zip.spec_0._redArg == #[`List.zip]

#guard Fir.Wasm.Emit.CompilerPrivate.specializationCalleeCandidates
    `List.foldl._at_.Array.appendList.spec_0._redArg == #[`List.foldl]

#guard Fir.Wasm.Emit.CompilerPrivate.specializationCalleeCandidates
    `List.zipWith._at_.List.zip.spec_0._redArg == #[`List.zipWith]

#guard (Fir.Wasm.Emit.CompilerPrivate.specializationCallerCandidates
    `List.map._at_.Array.map._at_.Source.owner.spec_0.spec_1).size == 2

#guard Fir.Wasm.Emit.CompilerPrivate.privateNameModule?
    (Lean.mkPrivateNameCore `Verso.Doc `Verso.Doc.ListItem.toJson) ==
      some `Verso.Doc

#guard Fir.Wasm.Emit.CompilerPrivate.privateNameModule?
    `List.foldl._at_.Array.appendList.spec_0._redArg == none

run_cmd do
  let source ← liftCoreM <|
    compileEntryIndividuallyInternalized
      ``Fir.Wasm.Emit.SourceArrayAppendFixture.appendNestedArrays
  let source ← liftCoreM <| internalizeFinalDependencies source
  let stale := `List.foldl._at_.Array.appendList.spec_0._redArg
  if source.externalNames.contains stale then
    throwError
      "cross-module Array.appendList specialization remained external: {stale}"
  let some { value := .code _, .. } := source.program.findDecl? stale |
    throwError "cross-module Array.appendList specialization lost its recaptured body: {stale}"

run_cmd do
  let source ← liftCoreM <|
    compileEntryFinalCapturedInternalized
      ``Fir.Wasm.Emit.SourceClosedFixture.packedTable
  unless source.program.findDecl?
      ``Fir.Wasm.Emit.SourceClosedFixture.packedTable |>.isSome do
    throwError "closed-term source fixture disappeared from final-LCNF capture"

run_cmd do
  let source ← liftCoreM <|
    compileEntryFinalCapturedInternalized ``optionNatChangedFixture
  let leaked := source.externalNames.filter fun name =>
    name.toString.contains "Lean.PrettyPrinter"
  unless leaked.isEmpty do
    throwError "Option Nat specialization reused an imported pretty-printer helper: {leaked}"

run_cmd do
  let owned ← liftCoreM <|
    compileEntryIndividuallyInternalized
      ``Fir.Wasm.Emit.SourceOwnershipFixture.ownedEntry
  let some ownedEntry := owned.program.findDecl?
      ``Fir.Wasm.Emit.SourceOwnershipFixture.ownedEntry |
    throwError "isolated ownership fixture lost its exported root"
  unless ownedEntry.params.map (·.borrow) == #[false] do
    throwError
      "isolated capture lost exported-entry ownership: {repr <| ownedEntry.params.map (·.borrow)}"
  let borrowed ← liftCoreM <|
    compileEntryIndividuallyInternalized
      ``Fir.Wasm.Emit.SourceOwnershipFixture.borrowedEntry
  let some borrowedEntry := borrowed.program.findDecl?
      ``Fir.Wasm.Emit.SourceOwnershipFixture.borrowedEntry |
    throwError "isolated ownership fixture lost its borrowed root"
  unless borrowedEntry.params.map (·.borrow) == #[true] do
    throwError
      "isolated capture overrode an explicit source borrow: {repr <| borrowedEntry.params.map (·.borrow)}"

#guard validationSchemaAcceptsAbiKind .float32 .float32
#guard validationSchemaAcceptsAbiKind .float64 .float
#guard !validationSchemaAcceptsAbiKind .float32 .float
#guard !validationSchemaAcceptsAbiKind .float64 .float32

#fir_wasm_pretty_facade prettyRawFixture

private def prettyRuntimeImports : Array String := #[
  "Int.ofNat",
  "Int.decLt",
  "Int.natAbs",
  "String.Internal.pushn",
  "String.Internal.append",
  "Int.sub",
  "String.Internal.length",
  "Nat.add",
  "getObjTagNat",
  "Nat.decEq",
  "Nat.sub",
  "Int.add",
  "String.Internal.posOf",
  "String.Internal.offsetOfPos",
  "String.utf8ByteSize",
  "Nat.decLt",
  "Nat.decLe",
  "String.Internal.extract",
  "String.Internal.next",
  "panicCore"]

run_cmd do
  let artifact ← liftCoreM <| withoutModifyingEnv <|
    Fir.Validation.Lcnf.compileEntry ``prettyRawFixture
  let program := artifact.program
  let some entry := program.findDecl? ``prettyRawFixture
    | throwError "raw Format facade was absent from its compiler dependency closure"
  let paramKinds := entry.params.mapM fun param => Fir.Wasm.abiValueKind? param.type
  unless paramKinds ==
      some #[.tobject, .tobject, .tobject, .tobject] do
    throwError "raw Format facade parameter ABI changed: {repr paramKinds}"
  unless Fir.Wasm.abiValueKind? entry.type == some .object do
    throwError "raw Format facade result ABI changed: {repr entry.type}"
  unless artifact.externalNames.size == 23 do
    throwError "raw Format helper inventory changed size:\n{repr artifact.externalNames}"
  for required in #["String.Internal.append", "Nat.add", "panicCore",
      "instInhabitedOfMonad._redArg"] do
    unless artifact.externalNames.any fun name => name.toString == required do
      throwError "raw Format helper inventory lost {required}"
  let unsupported := program.decls.filter fun decl => !Fir.Wasm.supportedDecl program decl
  unless unsupported.isEmpty do
    throwError "upstream-compatible raw Format facade retained unsupported declarations: {unsupported.map (·.name)}"
  match Fir.Wasm.validateSupported program with
  | .error error =>
      throwError "upstream-compatible raw Format facade failed admission: {repr error}"
  | .ok _ => pure ()

run_cmd do
  let impureDeclsBefore ← liftCoreM Lean.Compiler.LCNF.getLocalImpureDecls
  let result ← liftCoreM <|
    Fir.Wasm.Emit.PrettyFormat.compileModule ``prettyRawFixture
  let impureDeclsAfter ← liftCoreM Lean.Compiler.LCNF.getLocalImpureDecls
  unless impureDeclsAfter == impureDeclsBefore do
    throwError "internalized Format capture polluted Lean's local final-LCNF environment"
  let artifact ← match result with
    | .ok artifact => pure artifact
    | .error error => throwError "internalized Format facade did not compile: {repr error}"
  unless artifact.source.externalNames.map (fun name => name.toString) ==
      #[Fir.Wasm.Emit.PrettyFormat.retainedPanicCoreName] do
    throwError "internalized Format facade retained unexpected declarations:\n{repr artifact.source.externalNames}"
  let some inhabited := artifact.source.program.findDecl?
      `instInhabitedOfMonad._redArg
    | throwError "internalized Format facade lost the inhabited-monad declaration"
  match inhabited.value with
  | .code _ => pure ()
  | .extern _ =>
      throwError "internalized Format facade retained an inhabited-monad import"
  let declarationImports := artifact.module.imports.filterMap (·.declaration?)
  unless declarationImports.map (fun name => name.toString) == prettyRuntimeImports do
    throwError "internalized Format facade retained declaration imports: {repr declarationImports}"
  unless artifact.module.exports == #[``prettyRawFixture] do
    throwError "internalized Format facade export changed: {repr artifact.module.exports}"
  unless artifact.bytes.size > Fir.Wasm.Emit.header.size do
    throwError "internalized Format facade did not encode a complete Wasm module"
  let closedResult ← liftCoreM <|
    compileClosedClosureModuleArtifact artifact.source
  let closed ← match closedResult with
    | .ok closed => pure closed
    | .error error =>
        throwError "closed-boundary Format facade did not compile: {repr error}"
  let targets := Fir.Wasm.Emit.ClosureDispatch.partialApplicationTargets
    artifact.source.program
  unless !targets.isEmpty && targets.size < artifact.module.closureDispatch.size do
    throwError
      "Format closure target pruning did not expose a strict finite target set: {repr targets}"
  let closedTargets := closed.module.runtimeOperations.filterMap
    Fir.Wasm.RuntimeOp.closureTarget?
  unless closedTargets.all targets.contains do
    throwError
      "closed-boundary Format facade retained a non-source closure target: {repr closedTargets}"
  unless closed.module.runtimeOperations.size < artifact.module.runtimeOperations.size do
    throwError "closed-boundary Format facade did not reduce runtime operations"
  unless closed.module.closureDispatch ==
      Fir.Wasm.collectClosureDispatch closed.module.runtimeOperations &&
      closed.module.closureDescriptors ==
        Fir.Wasm.collectClosureDescriptors closed.module.runtimeOperations do
    throwError "closed-boundary Format facade metadata does not match retained operations"
  unless closed.module.closureDispatch.size < artifact.module.closureDispatch.size &&
      closed.module.closureDescriptors.size < artifact.module.closureDescriptors.size do
    throwError "closed-boundary Format facade did not reduce closure metadata"
  let pruned ← match
      Fir.Wasm.Emit.ClosureDispatch.pruneClosedProgram artifact.source.program artifact.module with
    | .ok (module, _) => pure module
    | .error error =>
        throwError "generic Format closure post-pruning failed: {repr error}"
  let normalizedClosed := {
    closed.module with
    closureDispatch := pruned.closureDispatch
    closureDescriptors := pruned.closureDescriptors }
  unless normalizedClosed == pruned do
    throwError "early closed-boundary lowering changed the executable symbolic module"

run_cmd do
  unless validationSchemaAcceptsAbiKind .bool .uint8 do
    throwError "validation Bool schema rejected Lean's scalar result ABI"
  unless validationSchemaAcceptsAbiKind .bool .tagged do
    throwError "validation Bool schema rejected its tagged object ABI"
  if validationSchemaAcceptsAbiKind .bool .uint16 then
    throwError "validation Bool schema accepted an unrelated scalar ABI"
  match validationArgumentForAbi .bool .uint8 (.object (.tagged 1)) with
  | .ok (.scalar (.uint8 value)) =>
      unless value == 1 do
        throwError "validation Bool argument normalized to {value}, expected one"
  | .ok value =>
      throwError "validation Bool argument normalized to wrong kind: {repr value}"
  | .error message =>
      throwError "validation Bool argument normalization failed: {message}"
  match validationArgumentForAbi .bool .uint8 (.object (.tagged 2)) with
  | .error message =>
      unless message.contains "zero or one" do
        throwError "unexpected invalid Bool tag error: {message}"
  | .ok value =>
      throwError "validation Bool argument accepted invalid tag as {repr value}"

run_cmd do
  let result ← liftCoreM <|
    compileClosed ``Fir.Validation.Corpus.Source.litNat
  let artifact ← match result with
    | .ok artifact => pure artifact
    | .error error => throwError "source Nat literal did not compile: {repr error}"
  unless artifact.source.externalNames.isEmpty do
    throwError "source Nat literal unexpectedly retained externals"
  unless artifact.module.exports == #[``Fir.Validation.Corpus.Source.litNat] do
    throwError "source Nat literal export mismatch: {repr artifact.module.exports}"
  unless artifact.bytes.size > Fir.Wasm.Emit.header.size do
    throwError "source Nat literal did not produce a complete Wasm module"

run_cmd do
  let result ← liftCoreM <|
    compileClosed ``Fir.Validation.Corpus.Source.maxUInt64
  let artifact ← match result with
    | .ok artifact => pure artifact
    | .error error => throwError "source UInt64 literal did not compile: {repr error}"
  unless artifact.source.externalNames.isEmpty do
    throwError "source UInt64 literal unexpectedly retained externals"
  unless artifact.module.exports == #[``Fir.Validation.Corpus.Source.maxUInt64] do
    throwError "source UInt64 literal export mismatch: {repr artifact.module.exports}"
  unless artifact.bytes.size > Fir.Wasm.Emit.header.size do
    throwError "source UInt64 literal did not produce a complete Wasm module"

run_cmd do
  let result ← liftCoreM <|
    compileModule ``idFloat32Fixture
  let artifact ← match result with
    | .ok artifact => pure artifact
    | .error error => throwError "Float32 source facade did not compile: {repr error}"
  let facade := Fir.Wasm.Emit.BitExactFloat.facadeName
    ``idFloat32Fixture
  unless artifact.module.exports ==
      #[``idFloat32Fixture, facade] do
    throwError "Float32 source facade export mismatch: {repr artifact.module.exports}"
  let descriptor ← match artifact.moduleManifest with
    | .ok descriptor => pure descriptor
    | .error error => throwError "Float32 module descriptor failed: {repr error}"
  let text := descriptor.compress
  unless text.contains "\"bitExactFloatTransport\":" &&
      text.contains "\"encoding\":\"wasm-reinterpret-i32-i64\"" &&
      text.contains s!"\"entry\":\"{facade}\"" &&
      text.contains "\"params\":[\"uint32\"]" &&
      text.contains "\"result\":\"uint32\"" do
    throwError "Float32 module descriptor lost its exact-bit facade: {text}"

run_cmd do
  let result ← liftCoreM <|
    compileModule ``idFloatFixture
  let artifact ← match result with
    | .ok artifact => pure artifact
    | .error error => throwError "Float source facade did not compile: {repr error}"
  let facade := Fir.Wasm.Emit.BitExactFloat.facadeName
    ``idFloatFixture
  unless artifact.module.exports ==
      #[``idFloatFixture, facade] do
    throwError "Float source facade export mismatch: {repr artifact.module.exports}"
  let descriptor ← match artifact.moduleManifest with
    | .ok descriptor => pure descriptor
    | .error error => throwError "Float module descriptor failed: {repr error}"
  let text := descriptor.compress
  unless text.contains "\"bitExactFloatTransport\":" &&
      text.contains "\"params\":[\"uint64\"]" &&
      text.contains "\"result\":\"uint64\"" do
    throwError "Float module descriptor lost its exact-bit facade: {text}"

run_cmd do
  let env ← getEnv
  let classical ← liftCoreM <|
    sourceDeclarationIsCompilable env ``Classical.ofNonempty
  if classical then
    throwError "final source discovery accepted noncomputable Classical.ofNonempty"
  let fixture ← liftCoreM <|
    sourceDeclarationIsCompilable env ``idFloatFixture
  unless fixture do
    throwError "final source discovery rejected a computable source fixture"

run_cmd do
  let source ← liftCoreM <|
    compileEntryIndividuallyInternalized `Float.ofNat
  for root in #[`Float.ofNat, `Float.ofScientific,
      `Float.Model.ofScientific] do
    unless (source.program.findDecl? root).isSome &&
        !source.externalNames.contains root do
      throwError "individual source-unit capture did not internalize {root}"
  let specializationFragment :=
    "._at_.Float.Model.UnpackedFloat.shiftToExponent.spec_"
  unless source.program.decls.any fun declaration =>
      declaration.name.toString.contains specializationFragment &&
        !source.externalNames.contains declaration.name do
    throwError "individual source-unit capture lost the shift specialization"
  if source.externalNames.any fun name =>
      name.toString.contains specializationFragment then
    throwError "individual source-unit capture left the shift specialization external"
  match Fir.Wasm.validateSupported source.program with
  | .error error =>
      throwError "individual source-unit capture failed Wasm admission: {repr error}"
  | .ok _ => pure ()
  let lowered ← liftCoreM <| compileModuleArtifact source
  match lowered with
  | .ok _ => pure ()
  | .error error =>
      throwError "individual source-unit capture failed Wasm lowering: {repr error}"

run_cmd do
  let entries := #[``idFloatFixture, ``optionNatChangedFixture]
  let source ← liftCoreM <|
    compileEntriesIndividuallyInternalized entries
  for entry in entries do
    unless (source.program.findDecl? entry).isSome &&
        !source.externalNames.contains entry do
      throwError "individual-source multi-entry capture lost {entry}"

run_cmd do
  let entries := #[``idFloat32Fixture, ``idFloatFixture]
  let source ← liftCoreM <|
    compileEntriesFinalCapturedInternalized entries
  unless source.entry == ``idFloat32Fixture do
    throwError "multi-entry capture changed its canonical entry: {source.entry}"
  for entry in entries do
    unless ((source.program.findDecl? entry).isSome &&
        !source.externalNames.contains entry) do
      throwError "multi-entry capture did not retain local root {entry}"
  let result ← liftCoreM <|
    compileModuleArtifactWithExports source entries .ok
  let artifact ← match result with
    | .ok artifact => pure artifact
    | .error error => throwError "multi-entry Float source did not compile: {repr error}"
  let facade32 := Fir.Wasm.Emit.BitExactFloat.facadeName ``idFloat32Fixture
  let facade64 := Fir.Wasm.Emit.BitExactFloat.facadeName ``idFloatFixture
  unless artifact.module.exports ==
      #[``idFloat32Fixture, ``idFloatFixture, facade32, facade64] do
    throwError "multi-entry Float export mismatch: {repr artifact.module.exports}"
  let unavailable := ``Fir.Validation.Corpus.Source.litNat
  let unavailableResult ← liftCoreM <|
    compileModuleArtifactWithExports source
      #[``idFloat32Fixture, unavailable] .ok
  match unavailableResult with
  | .error (.manifest message) =>
      unless message.contains "not a lowered source function" do
        throwError "unavailable multi-entry export reported the wrong error: {message}"
  | .error error =>
      throwError "unavailable multi-entry export reported the wrong error kind: {repr error}"
  | .ok _ =>
      throwError "unavailable multi-entry export did not fail closed"

run_cmd do
  let raw := ``externalAdapterFixture
  let boxed := raw.str "_boxed"
  let source ← liftCoreM <|
    compileEntryIndividuallyInternalized ``externalAdapterEntryFixture
      #[raw.toString, boxed.toString]
  unless source.externalNames.contains raw && !source.externalNames.contains boxed do
    throwError
      "external-adapter fixture did not retain its raw frontier and local boxed adapter: {source.externalNames}"
  let some boxedDeclaration := source.program.findDecl? boxed |
    throwError "external-adapter fixture did not generate {boxed}"
  match boxedDeclaration.value with
  | .code _ => pure ()
  | .extern _ => throwError "external-adapter fixture generated {boxed} as an import"
  let deferredDecls := source.program.decls.map fun declaration =>
    if declaration.name == boxed then
      { declaration with value := .extern { entries := [.opaque] }, inlineAttr? := none }
    else
      declaration
  let deferredProgram : Fir.LeanIR.ImpureProgram := { decls := deferredDecls }
  let deferred := { source with
    program := deferredProgram
    externalNames := source.externalNames.push boxed
    forms := Fir.Validation.Lcnf.collectForms deferredProgram }
  let internalized ← liftCoreM <| internalizeExternalBoxedAdapters deferred #[raw]
  unless internalized.externalNames.contains raw do
    throwError "external-adapter internalization consumed raw host declaration {raw}"
  if internalized.externalNames.contains boxed then
    throwError "external-adapter internalization retained generated adapter import {boxed}"
  let some boxedDeclaration := internalized.program.findDecl? boxed |
    throwError "external-adapter internalization lost generated declaration {boxed}"
  match boxedDeclaration.value with
  | .code _ => pure ()
  | .extern _ =>
      throwError "external-adapter internalization did not install code for {boxed}"
  match Fir.Wasm.validateSupported internalized.program with
  | .ok _ => pure ()
  | .error error =>
      throwError "internalized external adapter failed Wasm admission: {repr error}"

run_cmd do
  let result ← liftCoreM <|
    compileModule ``idFloat32Fixture
  let artifact ← match result with
    | .ok artifact => pure artifact
    | .error error =>
        throwError "Float facade fail-closed fixture did not compile: {repr error}"
  let facade := Fir.Wasm.Emit.BitExactFloat.facadeName
    ``idFloat32Fixture
  let missingExport := {
    artifact with
    module := { artifact.module with exports := #[``idFloat32Fixture] } }
  match missingExport.moduleManifest with
  | .error (.manifest message) =>
      unless message.contains "is not exported" do
        throwError "missing Float facade reported the wrong error: {message}"
  | .error error =>
      throwError "missing Float facade reported the wrong error kind: {repr error}"
  | .ok descriptor =>
      throwError "missing Float facade emitted a descriptor: {descriptor.compress}"
  let malformedBody := {
    artifact with
    module := {
      artifact.module with
      functions := artifact.module.functions.map fun
          (function : Fir.Wasm.Function) =>
        if function.name == facade then
          { function with body := [Fir.Wasm.Instruction.ret] }
        else
          function } }
  match malformedBody.moduleManifest with
  | .error (.manifest message) =>
      unless message.contains "does not match its source signature" do
        throwError "malformed Float facade reported the wrong error: {message}"
  | .error error =>
      throwError "malformed Float facade reported the wrong error kind: {repr error}"
  | .ok descriptor =>
      throwError "malformed Float facade emitted a descriptor: {descriptor.compress}"
  match Fir.Wasm.Emit.BitExactFloat.install artifact.module
      ``idFloat32Fixture with
  | .error message =>
      unless message.contains "already reserved" do
        throwError "duplicate Float facade reported the wrong error: {message}"
  | .ok _ =>
      throwError "duplicate Float facade installation did not fail closed"

run_cmd do
  let result ← liftCoreM <|
    compileModule ``Fir.Validation.Corpus.Source.boxedUInt32
      #[``Fir.Validation.Corpus.Source.polyId]
  let artifact ← match result with
    | .ok artifact => pure artifact
    | .error error => throwError "source dependency export regression did not compile: {repr error}"
  unless artifact.module.exports == #[``Fir.Validation.Corpus.Source.boxedUInt32] do
    throwError "source dependency escaped the artifact export surface: {repr artifact.module.exports}"
  unless artifact.module.functions.any
      (fun function => function.name == ``Fir.Validation.Corpus.Source.polyId) do
    throwError "source dependency was not retained as an internal function"

run_cmd do
  let result ← liftCoreM <|
    compileModule ``Fir.Validation.Corpus.Source.idUSize
  let moduleArtifact ← match result with
    | .ok artifact => pure artifact
    | .error error => throwError "parameterized source did not compile: {repr error}"
  let moduleManifest ← match moduleArtifact.moduleManifest with
    | .ok manifest => pure manifest
    | .error error => throwError "parameterized module descriptor failed: {repr error}"
  let moduleManifestText := moduleManifest.compress
  unless moduleManifestText.contains
      "\"entry\":\"Fir.Validation.Corpus.Source.idUSize\"" &&
      moduleManifestText.contains "\"params\":[\"usize\"]" &&
      moduleManifestText.contains "\"result\":\"usize\"" do
    throwError "parameterized module descriptor lost its raw ABI: {moduleManifestText}"
  for invocationField in #["\"fixture\"", "\"arguments\"", "\"initialRuntime\""] do
    if moduleManifestText.contains invocationField then
      throwError "module descriptor retained invocation field {invocationField}"
  let artifact ← match moduleArtifact.withInvocation
      "id-usize-42" ``Fir.Validation.Corpus.Source.idUSize
      ``Fir.Validation.Corpus.Source.idUSize #[.usize 42] with
    | .ok artifact => pure artifact
    | .error error => throwError "parameterized invocation was rejected: {repr error}"
  let function ← match Fir.Wasm.Emit.Manifest.entryFunction artifact.module
      ``Fir.Validation.Corpus.Source.idUSize with
    | .ok function => pure function
    | .error error => throwError "parameterized source export failure: {error}"
  unless function.params.map (·.snd) == #[.usize] do
    throwError "parameterized source schema mismatch: {repr function.params}"
  unless artifact.manifest.compress.contains
      "\"arguments\":[{\"kind\":\"usize\",\"value\":\"42\"}]" do
    throwError "parameterized source manifest did not retain the invocation"
  let secondArtifact ← match moduleArtifact.withInvocation
      "id-usize-7" ``Fir.Validation.Corpus.Source.idUSize
      ``Fir.Validation.Corpus.Source.idUSize #[.usize 7] with
    | .ok artifact => pure artifact
    | .error error => throwError "second parameterized invocation was rejected: {repr error}"
  unless artifact.bytes == secondArtifact.bytes &&
      artifact.formattedLcnf == secondArtifact.formattedLcnf do
    throwError "invocation data changed the reusable source artifact"
  if artifact.manifest.compress == secondArtifact.manifest.compress then
    throwError "distinct parameterized invocations produced the same manifest"
  match moduleArtifact.withInvocation
      "id-usize-wrong-kind" ``Fir.Validation.Corpus.Source.idUSize
      ``Fir.Validation.Corpus.Source.idUSize #[.scalar (.uint64 42)] with
  | .error (.manifest message) =>
      unless message.contains "does not match ABI kind" do
        throwError "unexpected argument-schema rejection: {message}"
  | .error error => throwError "unexpected parameterized source failure: {repr error}"
  | .ok _ => throwError "parameterized source accepted the wrong semantic argument kind"
  match moduleArtifact.withValidationInvocation
      "id-usize-wrong-result" ``Fir.Validation.Corpus.Source.idUSize
      ``Fir.Validation.Corpus.Source.idUSize #[.usize] #[.usize 42] (.bits 64) with
  | .error (.manifest message) =>
      unless message.contains "result schema" do
        throwError "unexpected result-schema rejection: {message}"
  | .error error => throwError "unexpected validation invocation failure: {repr error}"
  | .ok _ => throwError "validation invocation accepted the wrong result schema"

run_cmd do
  let result ← liftCoreM <|
    compileValidationInvocation "aliased-byte-array-invocation"
      ``preserveAliasedBytes #[.bytes, .bytes]
      #[.bytes #[0, 127, 255], .bytes #[0, 127, 255]]
      (.ctor "Prod.mk" 0 #[.bytes, .bytes]) #[]
      #[{ source := 0, target := 1 }]
  let artifact ← match result with
    | .ok artifact => pure artifact
    | .error error => throwError "aliased validation invocation failed: {repr error}"
  let manifest := artifact.manifest.compress
  unless manifest.contains
      "\"arguments\":[{\"kind\":\"heap\",\"location\":0},{\"kind\":\"heap\",\"location\":0}]" do
    throwError "aliased invocation did not reuse one manifest location: {manifest}"
  unless manifest.contains
      "\"live\":true,\"location\":0,\"object\":{\"kind\":\"byteArray\",\"value\":[0,127,255]},\"persistent\":false,\"rc\":2" do
    throwError "aliased invocation did not retain exact root multiplicity: {manifest}"

run_cmd do
  let inputSchema := Fir.Validation.ValidationSchema.ctor
    "NestedAliasedByteArrays.mk" 0 #[.bytes, .bytes]
  let input := Fir.Validation.ValidationDatum.ctor
    "NestedAliasedByteArrays.mk" 0
    #[.bytes #[0, 127, 255], .bytes #[0, 127, 255]]
  let nestedAliases : Array Fir.Validation.NestedArgumentAlias := #[{
    source := { argument := 0, children := #[0] }
    target := { argument := 0, children := #[1] } }]
  let result ← liftCoreM <|
    compileValidationInvocation "nested-aliased-byte-array-invocation"
      ``Fir.Validation.Corpus.Source.recordNestedAliasedByteArrayLayout
      #[inputSchema] #[input] (.ctor "Prod.mk" 0 #[.bytes, .bytes])
      #[] #[] nestedAliases
  let artifact ← match result with
    | .ok artifact => pure artifact
    | .error error =>
        throwError "nested-aliased validation invocation failed: {repr error}"
  let manifest := artifact.manifest.compress
  unless manifest.contains
      "\"objectFields\":[{\"kind\":\"object\",\"reference\":{\"kind\":\"heap\",\"location\":0}},{\"kind\":\"object\",\"reference\":{\"kind\":\"heap\",\"location\":0}}" do
    throwError "nested-aliased invocation did not reuse one child location: {manifest}"
  unless manifest.contains
      "\"live\":true,\"location\":0,\"object\":{\"kind\":\"byteArray\",\"value\":[0,127,255]},\"persistent\":false,\"rc\":2" do
    throwError "nested-aliased invocation did not retain exact child multiplicity: {manifest}"

end Fir.Wasm.Emit.SourceExamples
