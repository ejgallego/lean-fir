import FirBlueprint.Targets.UnifiedCapacity
import FirBlueprint.Targets.UnifiedPushDomain
import FirTalos.ConcreteFaultCorrectness

/-! At zero capacity, the first host call creates a real empty resident Array.
The next request is the exact `Array.push` import used by `Capacity.program`.
The installed in-place-only provider rejects that reachable request. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF
open private emptyDecl pushDecl sizeDecl arrayDecl param arrayOperation arrayRequest
  from FirBlueprint.Targets.ArrayFragmentPreservation
open private emptyStore from FirBlueprint.Targets.CoreFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.Capacity

private def emptyOperation := arrayOperation ``Array.emptyWithCapacity emptyDecl
private def pushOperation := arrayOperation ``Array.push pushDecl

private def zeroPayloadWord : Word32 :=
  Word32.encodeImmediate (0 : UInt64).toNat (by decide)

private def emptySourceRequest : ExternalRequest :=
  { name := emptyOperation.name
    paramTypes := emptyOperation.paramTypes
    resultType := emptyOperation.resultType
    args := #[.erased, .object (.tagged 0)] }

private def emptyConcreteRequest : ConcreteExternalRequest :=
  { name := ``Array.emptyWithCapacity
    paramTypes := emptyOperation.paramTypes
    resultType := emptyOperation.resultType
    paramKinds := #[.erased, .tobject]
    resultKind := .tobject
    args := #[.word32 Word32.zero, .word32 zeroPayloadWord] }

private def pushConcreteRequest (receiver : Word32) : ConcreteExternalRequest :=
  { name := ``Array.push
    paramTypes := pushOperation.paramTypes
    resultType := pushOperation.resultType
    paramKinds := #[.erased, .tobject, .tobject]
    resultKind := .tobject
    args := #[.word32 Word32.zero, .word32 receiver, .word32 zeroPayloadWord] }

private theorem emptyKinds :
    emptyOperation.signature.params = #[.erased, .tobject] := by
  have typed : FirBlueprint.Contracts.ArrayFragment.CanonicalArrayDecl emptyDecl := by decide
  have shape := arrayImportLaneShape (decl := emptyDecl) typed
  change (arrayImport emptyDecl).signature.params = _
  apply Array.toList_inj.mp
  simpa [emptyDecl, arrayDecl, param, FirBlueprint.Contracts.ArrayFragment.arrayArity?] using shape

private theorem pushKinds :
    pushOperation.signature.params = #[.erased, .tobject, .tobject] := by
  have typed : FirBlueprint.Contracts.ArrayFragment.CanonicalArrayDecl pushDecl := by decide
  have shape := arrayImportLaneShape (decl := pushDecl) typed
  change (arrayImport pushDecl).signature.params = _
  apply Array.toList_inj.mp
  simpa [pushDecl, arrayDecl, param, FirBlueprint.Contracts.ArrayFragment.arrayArity?] using shape

private theorem initialRelated :
    ConcreteRuntimeRel initial.host.runtime (initialWitness #[] #[]) ({} : RuntimeState) :=
  ConcreteRuntimeRel.moduleInitial #[] #[] []

private theorem zeroAllocationBudget :
    initial.host.runtime.heap.AddressSpaceBudget (residentArrayAllocationBytes 0) := by
  exact (budget_iff 0).mpr (by omega)

private theorem zeroArrayArguments :
    ArrayArguments (initialWitness #[] #[]) true
      [LaneValue.word32 Word32.zero, LaneValue.word32 zeroPayloadWord]
      [Value.erased, Value.object (.tagged 0)] := by
  have fits : (0 : UInt64).toNat ≤ maxImmediatePayload := by decide
  exact .erased (.cons (.tobject (.tagged (.immediate 0 fits))) .nil)

/-- The successful first call leaves the empty capacity-zero object at the
frontier selected by the concrete allocator. Its response relation gives the
actual host heap and the address that the next imported call receives. -/
theorem zeroPushProviderRejects :
    runProgram 12 validationExternals program entry (args 0) {} =
        .done (ReturnedObservation grown (.object (.tagged 1))) ∧
    ∃ (emptyResponse : ConcreteExternalResponse) (afterWitness : RefinementWitness)
      (receiver : Word32),
      unifiedProvider.call emptyConcreteRequest initial.host.runtime = .ok emptyResponse ∧
      emptyResponse.value = .word32 receiver ∧
      emptyConcreteRequest.paramKinds = emptyOperation.signature.params ∧
      (pushConcreteRequest receiver).paramKinds = pushOperation.signature.params ∧
      ConcreteExternalResponseRel (initialWitness #[] #[]) afterWitness
        emptySourceRequest {} .tobject emptyResponse (semanticEmptyArrayResponse {} 0) ∧
      emptyResponse.heap.heapCursor = heapBase + residentArrayAllocationBytes 0 ∧
      unifiedProvider.call (pushConcreteRequest receiver)
        (initial.host.runtime.applyExternalResponse emptyConcreteRequest emptyResponse) =
          .error (.source (.objectFieldOutOfBounds 0 0)) := by
  refine ⟨zeroReturns, ?_⟩
  have concreteBudget : initial.host.runtime.heap.AddressSpaceBudget
      (residentArrayAllocationBytes 0) := zeroAllocationBudget
  obtain ⟨emptyResponse, afterWitness, receiver, _, concreteCall,
      responseRelated, receiverEq, _⟩ :=
    ArrayExternalBudget.refines
      (step := .empty (.tagged 0))
      (related := initialRelated)
      (arguments := zeroArrayArguments)
      (types := emptyOperation.paramTypes)
      (type := emptyOperation.resultType)
      (kinds := #[.erased, .tobject])
      (natKinds := by intro name; contradiction)
      (budget := concreteBudget)
      (fits := Nat.le_refl _)
  have fitsWord : (0 : Nat) < UInt32.size := by decide
  obtain ⟨_, allocatedHeap, address, allocated, _⟩ :=
    emptyArrayAllocation_of_budget initialRelated.heap.frontier 0
      (residentArrayAllocationBytes 0) concreteBudget (Nat.le_refl _)
  have decodedCapacity : decodeNaturalLane initial.host.runtime.heap
      (.word32 zeroPayloadWord) = .ok 0 := by
    have fits : (0 : UInt64).toNat ≤ maxImmediatePayload := by decide
    simpa [zeroPayloadWord] using
      (decodeNaturalLane_refines initialRelated.heap
        (.tobject (.tagged (.immediate 0 fits))) (.tagged 0))
  let exactResponse := concreteEmptyArrayResponse initial.host.runtime allocatedHeap address
  have exactCall : arrayExternalProvider.call
      (arrayRequest ``Array.emptyWithCapacity emptyOperation.paramTypes
        emptyOperation.resultType #[.erased, .tobject]
        [.word32 Word32.zero, .word32 zeroPayloadWord]) initial.host.runtime =
      .ok exactResponse := by
    simp [arrayExternalProvider, arrayRequest, decodedCapacity, allocated,
      exactResponse, emptyOperation, arrayOperation, emptyDecl, param, arrayDecl,
      Word32.zero, Word32.ofUInt32, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have responseEq : exactResponse = emptyResponse := by
    exact Except.ok.inj (exactCall.symm.trans concreteCall)
  have cursorEq : allocatedHeap.heapCursor = heapBase + residentArrayAllocationBytes 0 := by
    obtain ⟨middle, objectAllocated, _, cursor⟩ :=
      allocateResidentArray_decompose initial.host.runtime.heap allocatedHeap #[] 0 address
        (by simp) (by decide) fitsWord allocated
    have addressEq := initialRelated.heap.frontier.allocateObject_address objectAllocated
    have initialCursor : initial.host.runtime.heap.heapCursor = heapBase := by
      simp [initial, emptyStore]
    rw [cursor, MemoryState.allocateObject_extent objectAllocated, addressEq, initialCursor]
    simp [residentArrayAllocationBytes, align8, headerBytes, target, heapBase]
  have installedCall : unifiedProvider.call emptyConcreteRequest initial.host.runtime =
      .ok emptyResponse := by
    simpa [unifiedProvider, NatOperation.ofName, emptyConcreteRequest, arrayRequest,
      emptyOperation, arrayOperation, emptyDecl] using concreteCall
  have actualEmptyImport : emptyConcreteRequest.paramKinds = emptyOperation.signature.params := by
    simp [emptyConcreteRequest, emptyKinds]
  have actualPushImport : (pushConcreteRequest receiver).paramKinds = pushOperation.signature.params := by
    simp [pushConcreteRequest, pushKinds]
  have responseRelated' : ConcreteExternalResponseRel (initialWitness #[] #[]) afterWitness
      emptySourceRequest {} .tobject emptyResponse (semanticEmptyArrayResponse {} 0) := by
    simpa [emptySourceRequest, emptyOperation, arrayOperation, emptyDecl,
      semanticEmptyArrayResponse, semanticEmptyArrayResponse, arrayExternalResponse,
      semanticArrayResult] using responseRelated
  let sourceAfter : RuntimeState :=
    semanticExternalRuntimeAfter emptySourceRequest {} (semanticEmptyArrayResponse {} 0)
  have emptyArray : LiveArray sourceAfter 0 (semanticArrayCell #[] 0) #[] 0 := by
    refine ⟨?_, rfl, rfl, ?_⟩
    · simp [sourceAfter, emptySourceRequest, semanticExternalRuntimeAfter,
        semanticEmptyArrayResponse, arrayExternalResponse, semanticArrayResult,
        semanticArrayCell, findCell?]
    · simp
  have receiverRelated :
      ValueRel afterWitness .tobject (.word32 receiver) (.object (.heap 0)) := by
    simpa [receiverEq, semanticEmptyArrayResponse, arrayExternalResponse,
      semanticArrayResult] using responseRelated'.value
  have rejected := Diagnostic.pushCapacityFault
      (request := pushConcreteRequest receiver)
      (before := initial.host.runtime.applyExternalResponse emptyConcreteRequest emptyResponse)
      (receiver := receiver) (word := zeroPayloadWord)
      responseRelated'.heap receiverRelated emptyArray rfl rfl rfl rfl rfl rfl
  have responseCursor : emptyResponse.heap.heapCursor =
      heapBase + residentArrayAllocationBytes 0 := by
    rw [← responseEq]
    exact cursorEq
  refine ⟨emptyResponse, afterWitness, receiver, installedCall, receiverEq,
    actualEmptyImport, actualPushImport, responseRelated', responseCursor, ?_⟩
  simpa [pushConcreteRequest, pushOperation, arrayOperation, pushDecl,
    arrayRequest, unifiedProvider, NatOperation.ofName] using rejected

def zeroCapacityPushFailure : HostFailure :=
  .runtime (.source (.runtime (.objectFieldOutOfBounds 0 0)))

set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

private def generated : { symbolic : Fir.Wasm.Module // lowerSupported program = .ok symbolic } := by
  exact ⟨_, by conv_lhs => cbv⟩

private theorem generatedStages :
    ∃ target hosts, FirTalos.adapt generated.val = .ok target ∧
      resolveHosts generated.val = .ok hosts := by
  obtain ⟨_, _, _, _, symbolic, target, hosts, lowered, _, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly admitted
  have symbolEq : symbolic = generated.val := Except.ok.inj (lowered.symm.trans generated.property)
  cases symbolEq
  exact ⟨target, hosts, adapted, resolved⟩

private def compiledTarget : FirTalos.AdaptedModule :=
  match FirTalos.adapt generated.val with
  | .ok target => target
  | .error _ => FirTalos.AdaptedModule.mk
      ({ funcs := [], imports := [], exports := [] } : Wasm.Module)
      ⟨#[]⟩

private theorem compiledTarget_ok : FirTalos.adapt generated.val = .ok compiledTarget := by
  obtain ⟨target, _, adapted, _⟩ := generatedStages
  cases h : FirTalos.adapt generated.val with
  | error error => simp [h] at adapted
  | ok result =>
    have same : target = result := Except.ok.inj (adapted.symm.trans h)
    subst target
    simp [compiledTarget, h]

private def compiledHosts : ResolvedHosts :=
  match resolveHosts generated.val with
  | .ok hosts => hosts
  | .error _ => ⟨[]⟩

private theorem compiledHosts_ok : resolveHosts generated.val = .ok compiledHosts := by
  obtain ⟨_, hosts, _, resolved⟩ := generatedStages
  cases h : resolveHosts generated.val with
  | error error => simp [h] at resolved
  | ok result =>
    have same : hosts = result := Except.ok.inj (resolved.symm.trans h)
    subst hosts
    simp [compiledHosts, h]

private def compiled : UnifiedCompilation :=
  ⟨generated.val, compiledTarget, compiledHosts⟩

private theorem compiled_ok : checkUnifiedCompilation program = .ok compiled := by
  simp [checkUnifiedCompilation, generated.property, compiledTarget_ok, compiledHosts_ok,
    compiled, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

private def symbolicFunction : Fir.Wasm.Function :=
  { name := entry
    params := #[(⟨`capacity⟩, .tobject)]
    locals := #[(⟨`empty⟩, .tobject), (⟨`pushed⟩, .tobject), (⟨`length⟩, .tobject)]
    results := #[.tobject]
    body := [.i32Const .erased 0, .localGet ⟨`capacity⟩,
      .call (.declaration ``Array.emptyWithCapacity), .localSet ⟨`empty⟩,
      .i32Const .erased 0, .localGet ⟨`empty⟩, .localGet ⟨`capacity⟩,
      .call (.declaration ``Array.push), .localSet ⟨`pushed⟩,
      .i32Const .erased 0, .localGet ⟨`pushed⟩,
      .call (.declaration ``Array.size), .localSet ⟨`length⟩,
      .localGet ⟨`length⟩, .ret] }

private def compiledFunction : Wasm.Function :=
  { params := [.i32]
    locals := [.i32, .i32, .i32]
    body := [.const 0, .localGet 0, .call 0, .localSet 1,
      .const 0, .localGet 1, .localGet 0, .call 1, .localSet 2,
      .const 0, .localGet 2, .call 2, .localSet 3, .localGet 3, .ret]
    results := [.i32] }

private def compiledImports : List Wasm.ImportDecl := [
  { module := "lean.extern", name := "Array.emptyWithCapacity",
    params := [.i32, .i32], results := [.i32] },
  { module := "lean.extern", name := "Array.push",
    params := [.i32, .i32, .i32], results := [.i32] },
  { module := "lean.extern", name := "Array.size",
    params := [.i32, .i32], results := [.i32] }]

private theorem generatedFunctionsExact :
    generated.val.functions.toList = [symbolicFunction] := by
  conv_lhs => cbv
  rfl

private theorem generatedExportsExact : generated.val.exports = #[entry] := by
  conv_lhs => cbv
  rfl

private theorem emptyCallIndex :
    FirTalos.callIndex? generated.val (.declaration ``Array.emptyWithCapacity) = some 0 := by
  conv_lhs => cbv

private theorem pushCallIndex :
    FirTalos.callIndex? generated.val (.declaration ``Array.push) = some 1 := by
  conv_lhs => cbv

private theorem sizeCallIndex :
    FirTalos.callIndex? generated.val (.declaration ``Array.size) = some 2 := by
  conv_lhs => cbv

private theorem symbolicInstructions :
    FirTalos.instructions generated.val symbolicFunction [] symbolicFunction.body =
      .ok compiledFunction.body := by
  simp [FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?,
    emptyCallIndex, pushCallIndex,
    sizeCallIndex, symbolicFunction, compiledFunction, Bind.bind, Except.bind,
    Pure.pure, Except.pure, pure]

private theorem symbolicFunctionTerminal :
    FirTalos.functionTerminal generated.val symbolicFunction = [] := by
  simp only [FirTalos.functionTerminal]
  split <;> simp [symbolicFunction]

private theorem symbolicFunctionAdapted :
    FirTalos.function generated.val symbolicFunction = .ok compiledFunction := by
  unfold FirTalos.function
  rw [symbolicInstructions]
  simp [FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType, symbolicFunction,
    compiledFunction, Bind.bind, Except.bind, Pure.pure, Except.pure]
  simpa [symbolicFunction] using symbolicFunctionTerminal

private theorem adaptedFunctionsExact :
    generated.val.functions.toList.mapM (FirTalos.function generated.val) =
      .ok [compiledFunction] := by
  rw [generatedFunctionsExact]
  simp [symbolicFunctionAdapted, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem compiledTargetFunctionAt :
    compiledTarget.wasmModule.funcs[0]? = some compiledFunction := by
  obtain ⟨functions, functionsAdapted, layout⟩ :=
    FirTalos.Correctness.adapt_preserves_module_layout compiledTarget_ok
  have functionsEq : functions = [compiledFunction] :=
    Except.ok.inj (functionsAdapted.symm.trans adaptedFunctionsExact)
  rw [layout, functionsEq]
  rfl

private theorem compiledTargetImportArity :
    compiledTarget.wasmModule.imports.map (fun import_ => import_.params.length) = [2, 3, 2] := by
  obtain ⟨_, _, layout⟩ :=
    FirTalos.Correctness.adapt_preserves_module_layout compiledTarget_ok
  rw [layout]
  conv_lhs => cbv

private theorem compiledTargetImportShape :
    compiledTarget.wasmModule.imports.map
      (fun import_ => (import_.params.length, import_.results.length)) =
      [(2, 1), (3, 1), (2, 1)] := by
  obtain ⟨_, _, layout⟩ :=
    FirTalos.Correctness.adapt_preserves_module_layout compiledTarget_ok
  rw [layout]
  conv_lhs => cbv

private theorem generatedImportCount : generated.val.imports.size = 3 := by
  conv_lhs => cbv

private def emptySourceImport : Fir.Wasm.Import :=
  generated.val.imports[0]'(by rw [generatedImportCount]; omega)

private def pushSourceImport : Fir.Wasm.Import :=
  generated.val.imports[1]'(by rw [generatedImportCount]; omega)

private theorem emptySourceImportAt :
    generated.val.imports[0]? = some emptySourceImport := by
  exact Array.getElem?_eq_getElem (by rw [generatedImportCount]; omega)

private theorem pushSourceImportAt :
    generated.val.imports[1]? = some pushSourceImport := by
  exact Array.getElem?_eq_getElem (by rw [generatedImportCount]; omega)

private theorem emptySourceImportKey :
    emptySourceImport.key = .external ``Array.emptyWithCapacity := by
  conv_lhs => cbv

private theorem pushSourceImportKey :
    pushSourceImport.key = .external ``Array.push := by
  conv_lhs => cbv

private theorem emptyHostAt :
    compiledHosts.env.funcs[0]? = some (externalFn emptyOperation .tobject) := by
  obtain ⟨types, kind, host, typesEq, resultEq, _, hostAt, functionEq⟩ :=
    resolveHosts_external_at (index := 0) (sourceImport := emptySourceImport)
      compiledHosts_ok emptySourceImportAt emptySourceImportKey
  have metadata : types = (⟨emptyOperation.paramTypes, emptyOperation.resultType⟩ : ExternalTypes) := by
    have typesExact : emptySourceImport.externalTypes? =
        some ⟨emptyOperation.paramTypes, emptyOperation.resultType⟩ := by
      conv_lhs => cbv
      simp [emptyOperation, arrayOperation, emptyDecl, param, arrayDecl,
        LCNF.ImpureType.erased, LCNF.ImpureType.tobject]
    exact Option.some.inj (typesEq.symm.trans typesExact)
  have resultKind : kind = .tobject := by
    have resultsExact : emptySourceImport.signature.results = #[.tobject] := by
      conv_lhs => cbv
    have singleton := resultEq.symm.trans resultsExact
    exact Array.singleton_inj.mp singleton
  have signatureExact : emptySourceImport.signature = emptyOperation.signature := by
    have params : emptySourceImport.signature.params = emptyOperation.signature.params := by
      conv_lhs => cbv
      simpa [emptyOperation, arrayOperation] using emptyKinds.symm
    have results : emptySourceImport.signature.results = emptyOperation.signature.results := by
      conv_lhs => cbv
      simp [emptyOperation, arrayOperation, arrayImport]
    cases h₁ : emptySourceImport.signature with
    | mk sourceParams sourceResults =>
      cases h₂ : emptyOperation.signature with
      | mk operationParams operationResults =>
        simp_all
  subst types
  subst kind
  simp [ResolvedHosts.env, List.getElem?_map, hostAt, functionEq,
    signatureExact, emptyOperation, arrayOperation]

private theorem pushHostAt :
    compiledHosts.env.funcs[1]? = some (externalFn pushOperation .tobject) := by
  obtain ⟨types, kind, host, typesEq, resultEq, _, hostAt, functionEq⟩ :=
    resolveHosts_external_at (index := 1) (sourceImport := pushSourceImport)
      compiledHosts_ok pushSourceImportAt pushSourceImportKey
  have metadata : types = (⟨pushOperation.paramTypes, pushOperation.resultType⟩ : ExternalTypes) := by
    have typesExact : pushSourceImport.externalTypes? =
        some ⟨pushOperation.paramTypes, pushOperation.resultType⟩ := by
      conv_lhs => cbv
      simp [pushOperation, arrayOperation, pushDecl, param, arrayDecl,
        LCNF.ImpureType.erased, LCNF.ImpureType.tobject]
    exact Option.some.inj (typesEq.symm.trans typesExact)
  have resultKind : kind = .tobject := by
    have resultsExact : pushSourceImport.signature.results = #[.tobject] := by
      conv_lhs => cbv
    have singleton := resultEq.symm.trans resultsExact
    exact Array.singleton_inj.mp singleton
  have signatureExact : pushSourceImport.signature = pushOperation.signature := by
    have params : pushSourceImport.signature.params = pushOperation.signature.params := by
      conv_lhs => cbv
      simpa [pushOperation, arrayOperation] using pushKinds.symm
    have results : pushSourceImport.signature.results = pushOperation.signature.results := by
      conv_lhs => cbv
      simp [pushOperation, arrayOperation, arrayImport]
    cases h₁ : pushSourceImport.signature with
    | mk sourceParams sourceResults =>
      cases h₂ : pushOperation.signature with
      | mk operationParams operationResults =>
        simp_all
  subst types
  subst kind
  simp [ResolvedHosts.env, List.getElem?_map, hostAt, functionEq,
    signatureExact, pushOperation, arrayOperation]

private def compiledStart : Wasm.Store Host :=
  initialStore generated.val compiledTarget.wasmModule unifiedProvider

private theorem compiledStartHeap : compiledStart.host.runtime.heap = initial.host.runtime.heap := by
  simp [compiledStart, FirTalos.Concrete.initialStore, FirTalos.Concrete.initialHost,
    initial, emptyStore]

private theorem compiledStartWorld : compiledStart.host.runtime.world = initial.host.runtime.world := by
  simp [compiledStart, FirTalos.Concrete.initialStore, FirTalos.Concrete.initialHost,
    initial, emptyStore]

private theorem unifiedProvider_globalsIrrelevant
    (request : ConcreteExternalRequest) (left right : ConcreteRuntimeState)
    (heapEq : left.heap = right.heap) (worldEq : left.world = right.world) :
    unifiedProvider.call request left = unifiedProvider.call request right := by
  cases left with
  | mk leftHeap leftGlobals leftWorld leftTrace =>
    cases right with
    | mk rightHeap rightGlobals rightWorld rightTrace =>
      have hHeap : leftHeap = rightHeap := heapEq
      have hWorld : leftWorld = rightWorld := worldEq
      subst rightHeap
      subst rightWorld
      rfl

private theorem compiledTargetImportCount : compiledTarget.wasmModule.imports.length = 3 := by
  have lengths := congrArg List.length compiledTargetImportArity
  simpa using lengths

private theorem emptyTargetImportAt :
    compiledTarget.wasmModule.imports[0]? =
      some (FirTalos.importDecl emptySourceImport) :=
  FirTalos.Concrete.adaptedImport_at compiledTarget_ok emptySourceImportAt

private theorem pushTargetImportAt :
    compiledTarget.wasmModule.imports[1]? =
      some (FirTalos.importDecl pushSourceImport) :=
  FirTalos.Concrete.adaptedImport_at compiledTarget_ok pushSourceImportAt

private theorem emptySourceImportParameters :
    emptySourceImport.signature.params = #[.erased, .tobject] := by
  conv_lhs => cbv

private theorem pushSourceImportParameters :
    pushSourceImport.signature.params = #[.erased, .tobject, .tobject] := by
  conv_lhs => cbv

private theorem emptyTargetImportArity :
    (FirTalos.importDecl emptySourceImport).params.length = 2 := by
  simp [FirTalos.importDecl, emptySourceImportParameters, FirTalos.abiKind]

private theorem pushTargetImportArity :
    (FirTalos.importDecl pushSourceImport).params.length = 3 := by
  simp [FirTalos.importDecl, pushSourceImportParameters, FirTalos.abiKind]

private theorem emptyTargetImportResults :
    (FirTalos.importDecl emptySourceImport).results.length = 1 := by
  simp [FirTalos.importDecl, emptySourceImport, generated, FirTalos.abiKind]

private theorem importedRunReturn {fuel : Nat} {module : Wasm.Module} {env : Wasm.HostEnv Host}
    {index : Nat} {import_ : Wasm.ImportDecl} {host : Wasm.HostFn Host}
    {store final : Wasm.Store Host} {args : List Wasm.Value} {value : Wasm.Value}
    (imported : module.imports[index]? = some import_)
    (installed : env.funcs[index]? = some host)
    (arity : import_.params.length = args.length)
    (resultArity : import_.results.length = 1)
    (invoked : host.invoke store args.reverse = .Return [value] final) :
    Wasm.run fuel module index store args env = .Success [value] final := by
  simp only [Wasm.run.eq_def, imported, installed, arity, List.take_length,
    invoked, resultArity, List.drop_length, List.append_nil]
  rfl

private theorem importedRunTrap {fuel : Nat} {module : Wasm.Module} {env : Wasm.HostEnv Host}
    {index : Nat} {import_ : Wasm.ImportDecl} {host : Wasm.HostFn Host}
    {store final : Wasm.Store Host} {args : List Wasm.Value} {message : String}
    (imported : module.imports[index]? = some import_)
    (installed : env.funcs[index]? = some host)
    (arity : import_.params.length = args.length)
    (invoked : host.invoke store args.reverse = .Trap final message) :
    Wasm.run fuel module index store args env = .Trap final message := by
  simp only [Wasm.run.eq_def, imported, installed, arity, List.take_length,
    invoked]

private def afterEmpty (response : ConcreteExternalResponse) : Wasm.Store Host :=
  replaceRuntime compiledStart
    (compiledStart.host.runtime.applyExternalResponse emptyConcreteRequest response)

private theorem emptyImportInvocation {response : ConcreteExternalResponse} {receiver : Word32}
    (called : unifiedProvider.call emptyConcreteRequest initial.host.runtime = .ok response)
    (receiverEq : response.value = .word32 receiver) :
    (externalFn emptyOperation .tobject).invoke compiledStart [.i32 0, .i32 1] =
      .Return [physicalOfLane (.word32 receiver)] (afterEmpty response) := by
  have providerAtStart : unifiedProvider.call emptyConcreteRequest compiledStart.host.runtime =
      .ok response := by
    exact (unifiedProvider_globalsIrrelevant emptyConcreteRequest compiledStart.host.runtime
      initial.host.runtime compiledStartHeap compiledStartWorld).trans called
  have requestEq : concreteExternalRequest emptyOperation .tobject
      [.word32 Word32.zero, .word32 zeroPayloadWord].toArray = emptyConcreteRequest := by
    simp only [concreteExternalRequest, ConcreteExternalRequest.mk.injEq]
    simp [emptyConcreteRequest, emptyOperation, arrayOperation]
    exact emptyKinds
  have decoded : decodePhysicalLanes 0 emptyOperation.signature.params.toList
      [.i32 0, .i32 1] =
      .ok [.word32 Word32.zero, .word32 zeroPayloadWord] := by
    have params : emptyOperation.signature.params.toList = [.erased, .tobject] := by
      simpa using congrArg Array.toList emptyKinds
    rw [params]
    simp [decodePhysicalLanes, decodePhysicalLane, Word32.zero, zeroPayloadWord,
      Word32.encodeImmediate, Word32.ofUInt32, AbiKind.valueType, FirTalos.abiKind,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have invoked : compiledStart.host.externals.invoke emptyConcreteRequest
      compiledStart.host.runtime =
      .ok (compiledStart.host.runtime.applyExternalResponse emptyConcreteRequest response,
        response.value) := by
    change (do
      let actual ← unifiedProvider.call emptyConcreteRequest compiledStart.host.runtime
      return (compiledStart.host.runtime.applyExternalResponse emptyConcreteRequest actual,
        actual.value)) = _
    simp [providerAtStart]
  change externalStep emptyOperation .tobject compiledStart [.i32 0, .i32 1] = _
  have kindMatches : (ValueType.i32 == ValueType.i32) = true := by decide
  simp only [externalStep, decoded, requestEq, invoked, receiverEq, afterEmpty,
    FirTalos.abiKind, AbiKind.valueType, LaneValue.valueType]
  simp [kindMatches]

private theorem emptyImportRun {fuel : Nat} {response : ConcreteExternalResponse} {receiver : Word32}
    (called : unifiedProvider.call emptyConcreteRequest initial.host.runtime = .ok response)
    (receiverEq : response.value = .word32 receiver) :
    Wasm.run fuel compiledTarget.wasmModule 0 compiledStart [.i32 1, .i32 0]
      compiledHosts.env =
      .Success [physicalOfLane (.word32 receiver)] (afterEmpty response) := by
  apply importedRunReturn (imported := emptyTargetImportAt) (installed := emptyHostAt)
    (arity := by simpa using emptyTargetImportArity)
    (resultArity := emptyTargetImportResults)
  simpa [List.reverse_cons] using emptyImportInvocation called receiverEq

private def failedAfterEmpty (response : ConcreteExternalResponse) : Wasm.Store Host :=
  { clearFailure (afterEmpty response) with
      host := { (clearFailure (afterEmpty response)).host with
        failure? := some zeroCapacityPushFailure } }

private def zeroCapacityFailureMessage : String :=
  s!"FIR concrete host failure: {repr zeroCapacityPushFailure}"

private theorem pushImportInvocation {response : ConcreteExternalResponse} {receiver : Word32}
    (called : unifiedProvider.call emptyConcreteRequest initial.host.runtime = .ok response)
    (receiverEq : response.value = .word32 receiver)
    (rejected : unifiedProvider.call (pushConcreteRequest receiver)
      (initial.host.runtime.applyExternalResponse emptyConcreteRequest response) =
        .error (.source (.objectFieldOutOfBounds 0 0))) :
    (externalFn pushOperation .tobject).invoke (afterEmpty response)
      [.i32 0, physicalOfLane (.word32 receiver), .i32 1] =
        .Trap (failedAfterEmpty response) zeroCapacityFailureMessage := by
  have afterHeap : (afterEmpty response).host.runtime.heap =
      (initial.host.runtime.applyExternalResponse emptyConcreteRequest response).heap := by
    simp [afterEmpty, replaceRuntime, clearFailure,
      ConcreteRuntimeState.applyExternalResponse]
  have afterWorld : (afterEmpty response).host.runtime.world =
      (initial.host.runtime.applyExternalResponse emptyConcreteRequest response).world := by
    simp [afterEmpty, replaceRuntime, clearFailure,
      ConcreteRuntimeState.applyExternalResponse]
  have rejectedAfter : unifiedProvider.call (pushConcreteRequest receiver)
      (afterEmpty response).host.runtime =
        .error (.source (.objectFieldOutOfBounds 0 0)) := by
    exact (unifiedProvider_globalsIrrelevant (pushConcreteRequest receiver)
      (afterEmpty response).host.runtime
      (initial.host.runtime.applyExternalResponse emptyConcreteRequest response)
      afterHeap afterWorld).trans rejected
  have requestEq : concreteExternalRequest pushOperation .tobject
      [.word32 Word32.zero, .word32 receiver, .word32 zeroPayloadWord].toArray =
        pushConcreteRequest receiver := by
    simp only [concreteExternalRequest, ConcreteExternalRequest.mk.injEq]
    simp [pushConcreteRequest, pushOperation, arrayOperation]
    exact pushKinds
  have params : pushOperation.signature.params.toList = [.erased, .tobject, .tobject] := by
    simpa using congrArg Array.toList pushKinds
  have decoded : decodePhysicalLanes 0 pushOperation.signature.params.toList
      [.i32 0, physicalOfLane (.word32 receiver), .i32 1] =
      .ok [.word32 Word32.zero, .word32 receiver, .word32 zeroPayloadWord] := by
    rw [params]
    simp only [decodePhysicalLanes, decodePhysicalLane, physicalOfLane,
      Word32.ofUInt32_ofNat_value, AbiKind.valueType, FirTalos.abiKind,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp [Word32.zero, zeroPayloadWord, Word32.encodeImmediate, Word32.ofUInt32]
  have concreteCalled : (afterEmpty response).host.externals.call
      (concreteExternalRequest pushOperation .tobject
        [.word32 Word32.zero, .word32 receiver, .word32 zeroPayloadWord].toArray)
      (afterEmpty response).host.runtime =
        .error (.source (.objectFieldOutOfBounds 0 0)) := by
    change unifiedProvider.call _ _ = _
    rw [requestEq]
    exact rejectedAfter
  have operationStep := externalStep_sourceFailure pushOperation .tobject
    (afterEmpty response)
    [.i32 0, physicalOfLane (.word32 receiver), .i32 1]
    [.word32 Word32.zero, .word32 receiver, .word32 zeroPayloadWord]
    (.objectFieldOutOfBounds 0 0) decoded concreteCalled
  have failureEq :
      (.runtime ((.source (.objectFieldOutOfBounds 0 0) : ConcreteError).toTrap)) =
        zeroCapacityPushFailure := by
    simp [ConcreteError.toTrap, zeroCapacityPushFailure]
  change externalStep pushOperation .tobject (afterEmpty response)
    [.i32 0, physicalOfLane (.word32 receiver), .i32 1] = _
  rw [operationStep]
  simp [externalFn, trap, clearFailure, failedAfterEmpty,
    zeroCapacityFailureMessage, failureEq]

private theorem pushImportRun {fuel : Nat} {response : ConcreteExternalResponse} {receiver : Word32}
    (called : unifiedProvider.call emptyConcreteRequest initial.host.runtime = .ok response)
    (receiverEq : response.value = .word32 receiver)
    (rejected : unifiedProvider.call (pushConcreteRequest receiver)
      (initial.host.runtime.applyExternalResponse emptyConcreteRequest response) =
        .error (.source (.objectFieldOutOfBounds 0 0))) :
    Wasm.run fuel compiledTarget.wasmModule 1 (afterEmpty response)
      [.i32 1, physicalOfLane (.word32 receiver), .i32 0] compiledHosts.env =
        .Trap (failedAfterEmpty response) zeroCapacityFailureMessage := by
  apply importedRunTrap (imported := pushTargetImportAt) (installed := pushHostAt)
    (arity := by simpa using pushTargetImportArity)
  simpa [List.reverse_cons] using pushImportInvocation called receiverEq rejected

private theorem execFallthroughStep {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store Host}
    {locals : Wasm.Locals} {inst : Wasm.Instruction} {rest : Wasm.Program}
    {env : Wasm.HostEnv Host} {st' : Wasm.Store Host} {locals' : Wasm.Locals}
    (step : Wasm.execOne fuel m st locals inst env = .Fallthrough st' locals') :
    Wasm.exec fuel m st locals (inst :: rest) env = Wasm.exec fuel m st' locals' rest env := by
  conv_lhs => rw [Wasm.exec.eq_2]
  rw [step]

private theorem execTrapStep {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store Host}
    {locals : Wasm.Locals} {inst : Wasm.Instruction} {rest : Wasm.Program}
    {env : Wasm.HostEnv Host} {final : Wasm.Store Host} {message : String}
    (step : Wasm.execOne fuel m st locals inst env = .Trap final message) :
    Wasm.exec fuel m st locals (inst :: rest) env = .Trap final message := by
  conv_lhs => rw [Wasm.exec.eq_2]
  rw [step]

set_option maxHeartbeats 4500000 in
private theorem compiledRunTrap {response : ConcreteExternalResponse} {receiver : Word32}
    (called : unifiedProvider.call emptyConcreteRequest initial.host.runtime = .ok response)
    (receiverEq : response.value = .word32 receiver)
    (rejected : unifiedProvider.call (pushConcreteRequest receiver)
      (initial.host.runtime.applyExternalResponse emptyConcreteRequest response) =
        .error (.source (.objectFieldOutOfBounds 0 0))) :
    Wasm.run 64 compiledTarget.wasmModule 3 compiledStart
      [physicalOfLane (.word32 zeroPayloadWord)] compiledHosts.env =
        .Trap (failedAfterEmpty response) zeroCapacityFailureMessage := by
  have noImport : compiledTarget.wasmModule.imports[3]? = none := by
    apply List.getElem?_eq_none
    rw [compiledTargetImportCount]
  have emptyRun := emptyImportRun (fuel := 63) called receiverEq
  have pushRun := pushImportRun (fuel := 63) called receiverEq rejected
  let startLocals : Wasm.Locals :=
    { params := [.i32 1], locals := [.i32 0, .i32 0, .i32 0], values := [] }
  have localEq : compiledFunction.toLocals
      (([physicalOfLane (.word32 zeroPayloadWord)] : List Wasm.Value).take
        compiledFunction.numParams).reverse = startLocals := by
    simp [compiledFunction, startLocals, Wasm.Function.numParams, Wasm.Function.toLocals,
      Wasm.ValueType.zero, physicalOfLane, zeroPayloadWord, Word32.encodeImmediate]
  have bodyTrap : Wasm.exec 64 compiledTarget.wasmModule compiledStart startLocals
      compiledFunction.body compiledHosts.env =
        .Trap (failedAfterEmpty response) zeroCapacityFailureMessage := by
    change Wasm.exec 64 compiledTarget.wasmModule compiledStart startLocals
      [.const 0, .localGet 0, .call 0, .localSet 1,
        .const 0, .localGet 1, .localGet 0, .call 1,
        .localSet 2, .const 0, .localGet 2, .call 2,
        .localSet 3, .localGet 3, .ret] compiledHosts.env = _
    let afterConst : Wasm.Locals := { startLocals with values := [.i32 0] }
    let firstArgs : Wasm.Locals := { startLocals with values := [.i32 1, .i32 0] }
    let afterEmptyCall : Wasm.Locals :=
      { startLocals with values := [physicalOfLane (.word32 receiver)] }
    let afterSet : Wasm.Locals := { startLocals with
      locals := [physicalOfLane (.word32 receiver), .i32 0, .i32 0], values := [] }
    let afterSecondConst : Wasm.Locals := { afterSet with values := [.i32 0] }
    let secondArgs : Wasm.Locals :=
      { afterSet with values := [physicalOfLane (.word32 receiver), .i32 0] }
    let pushArgs : Wasm.Locals :=
      { afterSet with values := [.i32 1, physicalOfLane (.word32 receiver), .i32 0] }
    rw [execFallthroughStep (st' := compiledStart) (locals' := afterConst)
      (step := by rw [Wasm.execOne.eq_def])]
    rw [execFallthroughStep (st' := compiledStart) (locals' := firstArgs)
      (step := by
        rw [Wasm.execOne.eq_def]
        simp [Wasm.Locals.get, firstArgs, afterConst, startLocals])]
    rw [execFallthroughStep (st' := afterEmpty response) (locals' := afterEmptyCall)
      (step := by
        simp only [Wasm.execOne.eq_def, firstArgs, startLocals, emptyRun, afterEmptyCall])]
    rw [execFallthroughStep (st' := afterEmpty response) (locals' := afterSet)
      (step := by
        rw [Wasm.execOne.eq_def]
        simp [Wasm.Locals.set?, afterSet, afterEmptyCall, startLocals])]
    rw [execFallthroughStep (st' := afterEmpty response) (locals' := afterSecondConst)
      (step := by rw [Wasm.execOne.eq_def])]
    rw [execFallthroughStep (st' := afterEmpty response) (locals' := secondArgs)
      (step := by
        rw [Wasm.execOne.eq_def]
        simp [Wasm.Locals.get, secondArgs, afterSecondConst, afterSet, startLocals])]
    rw [execFallthroughStep (st' := afterEmpty response) (locals' := pushArgs)
      (step := by
        rw [Wasm.execOne.eq_def]
        simp [Wasm.Locals.get, pushArgs, secondArgs, afterSet, startLocals])]
    rw [execTrapStep (final := failedAfterEmpty response)
      (message := zeroCapacityFailureMessage)
      (step := by
        simp only [Wasm.execOne.eq_def, pushArgs, afterSet, startLocals,
          pushRun, zeroCapacityFailureMessage])]
  simp only [Wasm.run.eq_def, noImport, compiledTargetImportCount, Nat.sub_self,
    compiledTargetFunctionAt]
  rw [localEq]
  rw [bodyTrap]

private theorem compiledExportExact :
    compiledTarget.wasmModule.findExport entry.toString = some 3 := by
  obtain ⟨_, _, layout⟩ :=
    FirTalos.Correctness.adapt_preserves_module_layout compiledTarget_ok
  rw [layout]
  conv_lhs => cbv

/-- The production-compiled zero-capacity entry reaches its installed Array
provider and traps with the same bounds failure as the explicit push request.
The run starts from Talos's exact `initialStore`, without a replacement heap. -/
theorem zeroCapacityCompiledExportTraps :
    ∃ compiled index after message,
      checkUnifiedCompilation program = .ok compiled ∧
      compiled.target.wasmModule.findExport entry.toString = some index ∧
      Wasm.run 64 compiled.target.wasmModule index
        (initialStore compiled.symbolic compiled.target.wasmModule unifiedProvider)
        [physicalOfLane (.word32 zeroPayloadWord)] compiled.hosts.env =
          .Trap after message ∧
      (after.host.failure? == some zeroCapacityPushFailure) = true ∧
      after.host.runtime.heap.heapCursor = heapBase + residentArrayAllocationBytes 0 := by
  rcases zeroPushProviderRejects with
    ⟨_, response, _, receiver, called, receiverEq, _, _, _, cursorEq, rejected⟩
  have ran := compiledRunTrap called receiverEq rejected
  refine ⟨compiled, 3, failedAfterEmpty response, zeroCapacityFailureMessage,
    compiled_ok, compiledExportExact, ?_, ?_, ?_⟩
  · simpa [compiled, compiledStart] using ran
  · rfl
  · simpa [failedAfterEmpty, afterEmpty, replaceRuntime, clearFailure,
      ConcreteRuntimeState.applyExternalResponse] using cursorEq

end FirBlueprint.Targets.UnifiedFragment.Capacity
