import FirBlueprint.Targets.NatAddCapture
import FirBlueprint.Targets.NatAddProvider
import FirBlueprint.Targets.NatAddImmediateEntry
import FirBlueprint.Targets.NatAddPreservation
import FirBlueprint.Targets.NatAddGeneratedModule
import FirBlueprint.Targets.NatAddValidationStack
import FirBlueprint.Targets.NatAddValidationMetadata
import FirBlueprint.Targets.NatAddValidationCache
import FirBlueprint.Targets.NatAddValidationShape
import FirBlueprint.Targets.NatAddValidationFunction
import FirBlueprint.Targets.NatAddValidatedBody
import FirBlueprint.Targets.NatAddValidatedModule
import FirTalos.Adapter
import FirTalos.ConcreteResolver
import FirTalos.TrustAuditCore
import Lean.Elab.Command

/-!
# Executable and trust regressions for the retained Nat-add capture

From `blueprint`, run `lake lean Tests/NatAddPipeline.lean` with the
repository's worktree-local Lake cache and TMPDIR settings.

The executable oracle reads the existing checked `natAddProgram` definition
and checks actual production stage success and export selection. It does not
compile the source again or construct a substitute program. It also checks
indexed validator flows, module shape and the actual cache table; rejected
mutations remove a call argument, export an unknown function or install a
binary external as a lazy initializer.
A separate trust assertion checks the compiled output, cache and validator
endpoints' exact axiom inventories. Value agreement
alone cannot detect a new proof dependency.
Execution checks call the selected export with an installed addition provider
and inspect the result and ordered arguments recorded in its trace. A separate
call exercises the default store's rejection. This test remains outside the
proof library.
-/

open Lean Lean.Compiler Lean.Elab.Command
open Fir.Wasm

private def requirePipeline (label : String) (accepted : Bool) : CoreM Unit := do
  unless accepted do throwError "NatAddPipeline: {label}"

open Fir.Wasm.Concrete FirTalos.Concrete in
private def checkAdditionRun (source : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (hosts : ResolvedHosts) (index left right : Nat) : CoreM Unit := do
  let store := initialStore source target.wasmModule FirBlueprint.Targets.natAddProvider
  let .ok (heap, leftWord) := allocateNatural store.host.runtime.heap left
    | throwError "NatAddPipeline: could not encode left operand {left}"
  let .ok (heap, rightWord) := allocateNatural heap right
    | throwError "NatAddPipeline: could not encode right operand {right}"
  let store := { store with host.runtime.heap := heap }
  -- The Talos entry point takes an operand stack, with the last argument on top.
  let stack := [Wasm.Value.i32 (UInt32.ofNat rightWord.value), .i32 (UInt32.ofNat leftWord.value)]
  let .Success [.i32 result] final := Wasm.run 3 target.wasmModule index store stack hosts.env
    | throwError "NatAddPipeline: generated export failed on {left} + {right}"
  let word := Word32.ofUInt32 result
  let sum := left + right
  let decoded := if sum ≤ Fir.LeanIR.Impure.maxTaggedPayload then
      UInt64.toNat <$> readTag final.host.runtime.heap word
    else readNatural final.host.runtime.heap word
  let .ok actual := decoded
    | throwError "NatAddPipeline: returned word could not be decoded on {left} + {right}"
  requirePipeline s!"incorrect result on {left} + {right}" (actual == sum)
  let [event] := final.host.runtime.trace.toList
    | throwError "NatAddPipeline: expected one external call on {left} + {right}"
  let #[.word32 first, .word32 second] := event.args
    | throwError "NatAddPipeline: expected two word32 operands in the call trace"
  let .word32 returned := event.result
    | throwError "NatAddPipeline: expected a word32 result in the call trace"
  requirePipeline "call trace differs from the exported invocation"
    (event.name == ``Nat.add && first == leftWord && second == rightWord && returned == word)
  requirePipeline "addition changed the world or left a failure"
    (final.host.runtime.world == store.host.runtime.world && final.host.failure?.isNone)

-- Executable oracle: evaluate the retained capture independently of its theorem.
run_cmd do
  let program ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition
    ``FirBlueprint.Targets.natAddProgram
  let some entry := program.findDecl? ``FirBlueprint.Targets.sourceNatAdd
    | throwError "NatAddPipeline: retained source entry missing"
  let some external := program.findDecl? ``Nat.add
    | throwError "NatAddPipeline: retained Nat.add declaration missing"
  let [left, right] := entry.params.toList
    | throwError "NatAddPipeline: retained source arity changed"
  let .code (.let call (.return result)) := entry.value
    | throwError "NatAddPipeline: retained source call/return shape changed"
  liftCoreM <| requirePipeline "production support guard rejected the capture"
    (supportedProgram program)
  for declaration in #[entry, external] do
    liftCoreM <| requirePipeline s!"parameter ABI changed for {declaration.name}"
      (declarationParameterKinds? program declaration == some #[.tobject, .tobject])
    liftCoreM <| requirePipeline s!"result ABI changed for {declaration.name}"
      (effectiveDeclarationResultKind? declaration == some .tobject)
  let source ← match lowerSupported program with
    | .ok source => pure source
    | .error error => throwError "NatAddPipeline: lowering failed: {repr error}"
  let [imp] := source.imports.toList
    | throwError "NatAddPipeline: expected exactly the Nat.add import"
  liftCoreM <| requirePipeline "actual Nat.add import identity or ABI changed"
    (imp.key == .external ``Nat.add && imp.moduleName == "lean.extern" &&
      imp.itemName == "Nat.add" && imp.signature.params == #[.tobject, .tobject] &&
      imp.signature.results == #[.tobject])
  let [function] := source.functions.toList
    | throwError "NatAddPipeline: expected exactly the captured entry function"
  let expectedBody := [Instruction.localGet left.fvarId, .localGet right.fvarId,
    .call (.declaration ``Nat.add), .localSet call.fvarId, .localGet result, .ret]
  liftCoreM <| requirePipeline "captured symbolic function identity, ABI or body changed"
    (function.name == entry.name && function.results == #[.tobject] &&
      function.body == expectedBody)
  liftCoreM <| requirePipeline "captured function unexpectedly needs a runtime helper"
    ((collectRuntimeOps source.functions).isEmpty && source.runtimeOperations.isEmpty)
  liftCoreM <| requirePipeline "symbolic export set differs from the captured entry"
    (source.exports == #[entry.name])

  -- Independent module-shape and cache oracles on the actual emitted output.
  match validateModuleShape source with
  | .ok () => pure ()
  | .error error => throwError "NatAddPipeline: module shape failed: {repr error}"
  liftCoreM <| requirePipeline "actual lazy-cache initializer summary rejected"
    source.lazyCacheInitializersValid
  liftCoreM <| requirePipeline "emitted cache table changed from the actual empty collection"
    (source.initializers == cachedDeclarationNames program && source.initializers.isEmpty)
  let wrongExport := Name.str function.name "missing"
  match validateModuleShape { source with exports := #[wrongExport] } with
  | .error (.unknownExport name) =>
      liftCoreM <| requirePipeline "wrong export gave an unrelated shape error"
        (name == wrongExport)
  | result => throwError "NatAddPipeline: wrong export was not rejected: {repr result}"
  let invalidCache := { source with initializers := #[external.name] }
  liftCoreM <| requirePipeline "binary external was accepted as a lazy initializer"
    (!invalidCache.lazyCacheInitializersValid)
  match validateModule invalidCache with
  | .error (.invalidInitializer name) =>
      liftCoreM <| requirePipeline "invalid cache gave an unrelated validator error"
        (name == external.name)
  | result => throwError "NatAddPipeline: invalid cache was not rejected: {repr result}"

  -- Validator oracle: use the actual generated rows and the production indexes.
  let locals := function.params ++ function.locals
  liftCoreM <| requirePipeline "generated validator local row changed"
    (locals == #[(left.fvarId, .tobject), (right.fvarId, .tobject),
      (call.fvarId, .tobject)])
  let context : CheckContext := {
    module := source
    function
    locals := locals.toList
    localIndex? := some <| locals.foldl
      (init := Std.HashMap.emptyWithCapacity locals.size)
      fun localIndex (fvarId, kind) => localIndex.insert fvarId.name kind
    index? := some source.checkIndex }
  liftCoreM <| requirePipeline "indexed Nat.add semantic signature changed"
    (context.callSignature? (.declaration ``Nat.add) ==
      some { params := #[.tobject, .tobject], results := #[.tobject] })
  liftCoreM <| requirePipeline "generated body unexpectedly defines a label"
    (collectLabels function.body).isEmpty
  let prefixStacks : Array (Option OperandStack) := #[
    some [], some [.tobject], some [.tobject, .tobject], some [.tobject],
    some [], some [.tobject], none]
  for (expectedStack, length) in prefixStacks.toList.zipIdx do
    match checkInstructions context (some []) (function.body.take length) with
    | .ok flow =>
        liftCoreM <| requirePipeline s!"validator flow changed after {length} instructions"
          (flow.fallthrough == expectedStack && flow.branches.isEmpty)
    | .error error =>
        throwError "NatAddPipeline: validator rejected prefix {length}: {repr error}"
  match validateModule source with
  | .ok () => pure ()
  | .error error => throwError "NatAddPipeline: symbolic validation failed: {repr error}"

  -- Rejected mutation: omit only the right argument read from the actual body.
  let missingArgument := { function with body := function.body.take 1 ++ function.body.drop 2 }
  let malformed := { source with functions := #[missingArgument] }
  match validateModule malformed with
  | .error (.stackUnderflow name expected) =>
      liftCoreM <| requirePipeline "missing call argument gave the wrong underflow"
        (name == function.name && expected == [.tobject, .tobject])
  | result =>
      throwError "NatAddPipeline: missing call argument was not rejected: {repr result}"

  let target ← match FirTalos.adapt source with
    | .ok target => pure target
    | .error error => throwError "NatAddPipeline: adaptation failed: {repr error}"
  let hosts ← match FirTalos.Concrete.resolveHosts source with
    | .ok hosts => pure hosts
    | .error _ => throwError "NatAddPipeline: concrete host resolution failed"
  let some index := target.wasmModule.findExport entry.name.toString
    | throwError "NatAddPipeline: selected generated export missing"
  liftCoreM <| requirePipeline "selected export resolves to an import"
    (target.wasmModule.imports[index]?.isNone)
  let some selected := target.wasmModule.funcs[index - target.wasmModule.imports.length]?
    | throwError "NatAddPipeline: selected generated function missing"
  liftCoreM <| requirePipeline "selected physical parameter ABI changed"
    (selected.params == [.i32, .i32])
  liftCoreM <| requirePipeline "selected physical result ABI changed"
    (selected.results == [.i32])
  liftCoreM <| requirePipeline "resolved hosts and adapted imports are misaligned"
    (hosts.hosts.length == target.wasmModule.imports.length)

  -- Exercise immediate, promoted and multi-limb inputs and results, including
  -- the boundary where two immediate inputs require allocating the result.
  for (left, right) in [(2, 7), (2^31 - 1, 1), (2^31 + 5, 2^65 + 7), (2^66 + 5, 2^67 + 3)] do
    liftCoreM <| checkAdditionRun source target hosts index left right
  let defaultStore := FirTalos.Concrete.initialStore source target.wasmModule
  match Wasm.run 3 target.wasmModule index defaultStore [.i32 15, .i32 5] hosts.env with
  | .Trap final _ =>
    let some (.runtime (.source (.runtime (.externalFailure name _)))) := final.host.failure?
      | throwError "NatAddPipeline: default store trapped for an unrelated reason"
    liftCoreM <| requirePipeline "default store trapped on an unexpected import" (name == ``Nat.add)
  | _ => throwError "NatAddPipeline: expected the unconfigured store to reject Nat.add"

-- Compare the compiled proofs with their exact expected axiom inventories.
run_cmd do
  FirTalos.TrustAudit.check
    ``FirBlueprint.Targets.natAddGeneratedModuleOfLowerSupported
    FirTalos.TrustAudit.standardAxioms
  FirTalos.TrustAudit.check
    ``FirBlueprint.Targets.natAddGeneratedValidationStackOfCanonicalAbi
    FirTalos.TrustAudit.standardAxioms
  FirTalos.TrustAudit.check
    ``FirBlueprint.Targets.natAddLoweringMetadataOfLowerSupported
    FirTalos.TrustAudit.standardAxioms
  FirTalos.TrustAudit.check
    ``FirBlueprint.Targets.natAddLazyCacheValidIffCollectorEmpty
    FirTalos.TrustAudit.standardAxioms
  FirTalos.TrustAudit.check
    ``FirBlueprint.Targets.natAddCachedDeclarationNamesEmptyOfCollectorEquations
    #["propext", "Quot.sound"]
  FirTalos.TrustAudit.check
    ``FirBlueprint.Targets.natAddModuleShapeOfLowerSupportedAndCacheEmpty
    FirTalos.TrustAudit.standardAxioms
  FirTalos.TrustAudit.check
    ``FirBlueprint.Targets.natAddModuleValidationIffCacheEmptyAndFunction
    FirTalos.TrustAudit.standardAxioms
  FirTalos.TrustAudit.check
    ``FirBlueprint.Targets.natAddValidateFunctionOfBodyTraversal
    FirTalos.TrustAudit.standardAxioms
  FirTalos.TrustAudit.check
    ``FirBlueprint.Targets.natAddSymbolicBodyLabelFree
    #["propext", "Quot.sound"]
  FirTalos.TrustAudit.check
    ``FirBlueprint.Targets.natAddSymbolicBodyCheckedOfLowerSupported
    FirTalos.TrustAudit.standardAxioms
  FirTalos.TrustAudit.check
    ``FirBlueprint.Targets.natAddValidateFunctionOfCanonicalAbi
    FirTalos.TrustAudit.standardAxioms
  FirTalos.TrustAudit.check
    ``FirBlueprint.Targets.natAddValidateModuleIffCacheEmptyOfCanonicalAbi
    FirTalos.TrustAudit.standardAxioms

run_cmd do
  let standard := FirTalos.TrustAudit.standardAxioms
  for endpoint in #[``FirBlueprint.Contracts.BinaryImportReturn.body_wp,
      ``FirBlueprint.Contracts.BinaryImportReturn.export_terminatesWith,
      ``FirBlueprint.Targets.binaryNaturalProvider_handlerAt,
      ``FirBlueprint.Targets.natAddProvider_handlerAt,
      ``FirBlueprint.Targets.natAddAdaptationOfCanonicalAbiAndCacheEmpty,
      ``FirBlueprint.Targets.natAddAdaptedModuleShape,
      ``FirBlueprint.Targets.natAddResolvedHostsOfCanonicalAbiAndCacheEmpty,
      ``FirBlueprint.Targets.natAddTargetExportOfPrimitiveCall,
      ``FirBlueprint.Targets.natAddImmediateEntry] do
    FirTalos.TrustAudit.check endpoint standard
  FirTalos.TrustAudit.check ``FirBlueprint.Targets.binaryImportReturnInstructions
    #["propext", "Quot.sound"]
  -- These proofs use the production lemma that reassembles a memory word.
  let withByteAssembly := standard ++
    #["_private.Fir.Wasm.Concrete.Memory.0.Fir.Wasm.Concrete.LinearMemory.assembleByte32._native.bv_decide.ax_1_6"]
  for endpoint in #[``FirBlueprint.Contracts.NaturalImport.externalStep_of_budget,
      ``FirBlueprint.Targets.natAddPrimitiveReturnOfRelatedInputs,
      ``FirBlueprint.Targets.natAddExportPreservationOfCanonicalAbiAndCacheEmpty] do
    FirTalos.TrustAudit.check endpoint withByteAssembly
