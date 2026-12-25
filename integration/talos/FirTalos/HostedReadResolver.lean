import Batteries.Tactic.OpenPrivate
import FirTalos.ConcreteResolver
import Fir.Wasm.Examples
import Fir.Wasm.RuntimeOpLaws

/-!
# Host resolution for validated read modules

Successful symbolic validation fixes the runtime import prefix and validates
external import metadata. Concrete host availability remains an explicit
per-operation premise because the resolver intentionally supports a strict
runtime subset.
-/

namespace FirTalos.Concrete

open Lean Lean.Compiler Fir.Wasm
open private resolveImports from FirTalos.ConcreteResolver
open private validateModuleShapeWithIndex from Fir.Wasm.Validate

deriving instance ReflBEq, LawfulBEq for Wasm.GcHeapType
deriving instance ReflBEq, LawfulBEq for Wasm.ValueType

deriving instance ReflBEq, LawfulBEq for ImportKey

/-- A runtime operation selects a concrete host with exactly its declared
physical ABI. This is the residual per-operation premise for read modules. -/
def ConcreteRuntimeImportResolves (operation : RuntimeOp) : Prop :=
  ∃ function : Wasm.HostFn Host,
    hostFn? operation = some function ∧
    function.params = operation.signature.params.toList.map FirTalos.abiKind ∧
    function.results = operation.signature.results.toList.map FirTalos.abiKind

/-- The resolver supports both zero-result (`void`) and single-result external
imports, which covers every signature produced by `ExternalTypes.signature`. -/
def ExternalImportResolverShape (sourceImport : Fir.Wasm.Import) : Prop :=
  match sourceImport.key with
  | .runtime _ => True
  | .external _ => sourceImport.signature.results.size ≤ 1

def RuntimeImportResolverShape (sourceImport : Fir.Wasm.Import) : Prop :=
  match sourceImport.key with
  | .runtime operation =>
      sourceImport.signature = operation.signature ∧
      operation.abiWellFormed ∧ ConcreteRuntimeImportResolves operation
  | .external _ => True

def ExternalImportResolverMetadata (sourceImport : Fir.Wasm.Import) : Prop :=
  match sourceImport.key with
  | .runtime _ => True
  | .external _ =>
      ∃ types, sourceImport.externalTypes? = some types ∧
        types.params.size = sourceImport.signature.params.size

private theorem validator_bind_ok {ε α β : Type}
    {act : Except ε α}
    {k : α → Except ε β} {result : β}
    (ok : (act >>= k) = .ok result) :
    ∃ value, act = .ok value ∧ k value = .ok result := by
  cases act with
  | error => cases ok
  | ok value => exact ⟨value, rfl, ok⟩

private theorem shape_throw {α β : Type} (error : Fir.Wasm.SymbolicError)
    (continuation : α → Except Fir.Wasm.SymbolicError β) :
    ((throw error : Except Fir.Wasm.SymbolicError α) >>= continuation) =
      .error error := rfl

private def externalParamStep (params : Array AbiKind) (type : Expr) :
    Except AbiError (Array AbiKind) := do
  match ← abiKind? type with
  | some kind => return params.push kind
  | none => return params.push .erased

private theorem externalParamStep_size (params : Array AbiKind) (type : Expr)
    (result : Array AbiKind)
    (valid : externalParamStep params type = .ok result) :
    result.size = params.size + 1 := by
  unfold externalParamStep at valid
  obtain ⟨kind?, kindValid, pushed⟩ := validator_bind_ok valid
  cases kind? with
  | some kind =>
      change Except.ok (params.push kind) = Except.ok result at pushed
      have resultEq : result = params.push kind := by
        exact (Except.ok.inj pushed).symm
      rw [resultEq, Array.size_push]
  | none =>
      change Except.ok (params.push .erased) = Except.ok result at pushed
      have resultEq : result = params.push .erased := by
        exact (Except.ok.inj pushed).symm
      rw [resultEq, Array.size_push]

private theorem externalParamFold_size (types : List Expr)
    (params : Array AbiKind) :
    ∀ result, types.foldlM externalParamStep params = .ok result →
      result.size = params.size + types.length := by
  induction types generalizing params with
  | nil =>
      intro result folded
      change Except.ok params = Except.ok result at folded
      have equal : params = result := by injection folded
      subst result
      simp
  | cons type rest ih =>
      intro result folded
      simp only [List.foldlM_cons] at folded
      obtain ⟨intermediate, stepValid, restValid⟩ :=
        validator_bind_ok folded
      have stepSize := externalParamStep_size params type intermediate stepValid
      have restSize := ih intermediate result restValid
      rw [List.length_cons]
      omega

private theorem externalTypes_signature_results_size_le_one
    (types : Fir.Wasm.ExternalTypes) {signature : Fir.Wasm.Signature}
    (valid : types.signature = .ok signature) :
    signature.results.size ≤ 1 := by
  unfold Fir.Wasm.ExternalTypes.signature at valid
  obtain ⟨params, _, afterParams⟩ := validator_bind_ok valid
  obtain ⟨results, resultsOk, finished⟩ := validator_bind_ok afterParams
  have signatureResults : signature.results = results := by
    cases finished
    rfl
  rw [signatureResults]
  unfold Fir.Wasm.resultKinds at resultsOk
  obtain ⟨kind?, _, okEq⟩ := validator_bind_ok resultsOk
  cases kind? with
  | none =>
      change Except.ok #[] = Except.ok results at okEq
      cases okEq
      simp
  | some kind =>
      change Except.ok #[kind] = Except.ok results at okEq
      cases okEq
      simp

private theorem externalTypes_signature_params_size
    (types : Fir.Wasm.ExternalTypes) {signature : Fir.Wasm.Signature}
    (valid : types.signature = .ok signature) :
    types.params.size = signature.params.size := by
  unfold Fir.Wasm.ExternalTypes.signature at valid
  obtain ⟨params, paramsFolded, afterParams⟩ := validator_bind_ok valid
  obtain ⟨results, resultsFolded, finished⟩ := validator_bind_ok afterParams
  have signatureParams : signature.params = params := by
    cases finished
    rfl
  have listFolded : types.params.toList.foldlM externalParamStep #[] =
      .ok params := by
    rw [Array.foldlM_toList]
    change types.params.foldlM externalParamStep #[] = .ok params at paramsFolded
    exact paramsFolded
  have size := externalParamFold_size types.params.toList #[] params listFolded
  have paramsSize : params.size = types.params.size := by
    simpa using size
  calc
    types.params.size = params.size := paramsSize.symm
    _ = signature.params.size := by rw [← signatureParams]

private theorem import_beq_key_signature
    {actual expected : Fir.Wasm.Import}
    (equal : (actual == expected) = true) :
    actual.key = expected.key ∧ actual.signature = expected.signature := by
  cases actual with
  | mk actualKey actualModule actualItem actualSignature actualTypes =>
      cases expected with
      | mk expectedKey expectedModule expectedItem expectedSignature expectedTypes =>
          change (actualKey == expectedKey &&
            (actualModule == expectedModule &&
              (actualItem == expectedItem &&
                (actualSignature == expectedSignature &&
                  actualTypes == expectedTypes)))) = true at equal
          have parts₁ := Bool.and_eq_true_iff.mp equal
          have parts₂ := Bool.and_eq_true_iff.mp parts₁.2
          have parts₃ := Bool.and_eq_true_iff.mp parts₂.2
          have parts₄ := Bool.and_eq_true_iff.mp parts₃.2
          exact ⟨beq_iff_eq.mp parts₁.1, beq_iff_eq.mp parts₄.1⟩

private theorem validateImportPrefix_ok_of_validateModule
    {source : Fir.Wasm.Module}
    (validated : Fir.Wasm.validateModule source = .ok ()) :
    Fir.Wasm.validateImportPrefix
      (source.runtimeOperations.mapIdx Fir.Wasm.runtimeImport).toList
      source.imports.toList 0 = .ok () := by
  unfold Fir.Wasm.validateModule at validated
  obtain ⟨_, shape, _⟩ := validator_bind_ok validated
  cases hprefix : Fir.Wasm.validateImportPrefix
      (source.runtimeOperations.mapIdx Fir.Wasm.runtimeImport).toList
      source.imports.toList 0 with
  | error error =>
      simp only [validateModuleShapeWithIndex, hprefix, shape_throw] at shape
      repeat' first
        | contradiction
        | obtain ⟨_, _, shape⟩ := validator_bind_ok shape
        | split at shape
  | ok value => cases value; rfl

private theorem validateOperations_ok_of_validateModule
    {source : Fir.Wasm.Module}
    (validated : Fir.Wasm.validateModule source = .ok ()) :
    Fir.Wasm.validateOperations source.runtimeOperations.toList 0 = .ok () := by
  unfold Fir.Wasm.validateModule at validated
  obtain ⟨_, shape, _⟩ := validator_bind_ok validated
  cases operations : Fir.Wasm.validateOperations source.runtimeOperations.toList 0 with
  | error error =>
      simp only [validateModuleShapeWithIndex, operations, shape_throw] at shape
      repeat' first
        | contradiction
        | obtain ⟨_, _, shape⟩ := validator_bind_ok shape
        | split at shape
  | ok value => cases value; rfl

private theorem validateOperations_abiWellFormed
    (operations : List RuntimeOp) (index : Nat)
    (valid : Fir.Wasm.validateOperations operations index = .ok ()) :
    ∀ operation ∈ operations, operation.abiWellFormed := by
  induction operations generalizing index with
  | nil => intro operation member; cases member
  | cons head tail ih =>
      cases abi : head.abiWellFormed with
      | false => simp [Fir.Wasm.validateOperations, abi, shape_throw] at valid
      | true =>
          cases closure : head.isClosure with
          | true => simp [Fir.Wasm.validateOperations, abi, closure,
              shape_throw] at valid
          | false =>
              have tailValid : Fir.Wasm.validateOperations tail (index + 1) =
                  .ok () := by
                simpa [Fir.Wasm.validateOperations, abi, closure] using valid
              intro operation member
              rcases List.mem_cons.mp member with same | member
              · subst operation
                exact abi
              · exact ih (index + 1) tailValid operation member

private theorem validateImportPrefix_runtime_head
    {index : Nat} {operation : RuntimeOp} {expected : Fir.Wasm.Import}
    {rest : List Fir.Wasm.Import} {sourceImport : Fir.Wasm.Import}
    {actualRest : List Fir.Wasm.Import}
    (expectedKey : expected.key = .runtime operation)
    (expectedSignature : expected.signature = operation.signature)
    (valid : Fir.Wasm.validateImportPrefix
      (expected :: rest)
      (sourceImport :: actualRest) index = .ok ()) :
    sourceImport.key = .runtime operation ∧
      sourceImport.signature = operation.signature ∧
      Fir.Wasm.validateImportPrefix rest actualRest (index + 1) = .ok () := by
  unfold Fir.Wasm.validateImportPrefix at valid
  cases equal : (sourceImport == expected) with
  | false => simp [equal, shape_throw] at valid
  | true =>
      have fields := import_beq_key_signature equal
      have tailValid : Fir.Wasm.validateImportPrefix rest actualRest (index + 1) = .ok () := by
        simpa [equal] using valid
      exact ⟨fields.1.trans expectedKey,
        fields.2.trans expectedSignature, tailValid⟩

private theorem validateImportPrefix_empty_externalFacts
    {index : Nat} {imports : List Fir.Wasm.Import}
    (valid : Fir.Wasm.validateImportPrefix [] imports index = .ok ()) :
    ∀ sourceImport ∈ imports,
      ∃ declaration types,
        sourceImport.key = .external declaration ∧
        sourceImport.externalTypes? = some types ∧
        types.signature = .ok sourceImport.signature := by
  induction imports generalizing index with
  | nil => intro sourceImport member; cases member
  | cons head tail ih =>
      simp only [Fir.Wasm.validateImportPrefix,
        Fir.Wasm.validateImportPrefix.go] at valid
      cases key : head.key with
      | runtime operation =>
          simp [key, shape_throw] at valid
      | external declaration =>
          cases types : head.externalTypes? with
          | none => simp [key, types, shape_throw] at valid
          | some externalTypes =>
              cases signature : externalTypes.signature with
              | error error =>
                  simp [key, types, signature, shape_throw] at valid
              | ok computedSignature =>
                  cases sameSignature : computedSignature == head.signature with
                  | false =>
                      simp [key, types, signature, sameSignature,
                        shape_throw] at valid
                  | true =>
                      have tailValid : Fir.Wasm.validateImportPrefix [] tail
                          (index + 1) = .ok () := by
                        simpa [Fir.Wasm.validateImportPrefix, key, types,
                          signature, sameSignature] using valid
                      intro sourceImport member
                      rcases List.mem_cons.mp member with headEq | tailMember
                      · subst sourceImport
                        have signatureEq : computedSignature = head.signature :=
                          beq_iff_eq.mp sameSignature
                        exact ⟨declaration, externalTypes, key, types, by
                          rw [signature, signatureEq]⟩
                      · exact ih tailValid sourceImport tailMember

private theorem validateImportPrefix_runtime_decompose
    {index : Nat} {expected actual : List Fir.Wasm.Import}
    (runtimeExpected : ∀ sourceImport ∈ expected,
      ∃ operation, sourceImport.key = .runtime operation ∧
        sourceImport.signature = operation.signature)
    (valid : Fir.Wasm.validateImportPrefix expected actual index = .ok ()) :
    ∃ (rows : List (RuntimeOp × Fir.Wasm.Import))
      (suffix : List Fir.Wasm.Import),
      actual = rows.map (fun row => row.2) ++ suffix ∧
      expected.map (fun sourceImport => sourceImport.operation?) =
        rows.map (fun row => some row.1) ∧
      (∀ row ∈ rows, row.2.key = .runtime row.1 ∧
        row.2.signature = row.1.signature) ∧
      (∀ sourceImport ∈ suffix,
        ∃ declaration types,
          sourceImport.key = .external declaration ∧
          sourceImport.externalTypes? = some types ∧
          types.signature = .ok sourceImport.signature) := by
  induction expected generalizing actual index with
  | nil =>
      refine ⟨[], actual, ?_, ?_, ?_, ?_⟩
      · simp
      · rfl
      · intro row member
        cases member
      · exact validateImportPrefix_empty_externalFacts valid
  | cons expectedHead expectedTail ih =>
      rcases runtimeExpected expectedHead (by simp) with
        ⟨operation, expectedKey, expectedSignature⟩
      cases actual with
      | nil => simp [Fir.Wasm.validateImportPrefix] at valid
      | cons actualHead actualTail =>
          obtain ⟨keyEq, signatureEq, tailValid⟩ :=
            validateImportPrefix_runtime_head expectedKey expectedSignature valid
          have runtimeTail : ∀ sourceImport ∈ expectedTail,
              ∃ operation, sourceImport.key = .runtime operation ∧
                sourceImport.signature = operation.signature := by
            intro sourceImport member
            exact runtimeExpected sourceImport (by simp [member])
          obtain ⟨rows, suffix, actualEq, operationsEq, rowFacts,
              externalFacts⟩ := ih runtimeTail tailValid
          have expectedOperation : expectedHead.operation? = some operation := by
            unfold Fir.Wasm.Import.operation?
            rw [expectedKey]
          refine ⟨(operation, actualHead) :: rows, suffix,
            ?_, ?_, ?_, ?_⟩
          · simp [actualEq]
          · simpa [expectedOperation] using operationsEq
          · intro row member
            rcases List.mem_cons.mp member with same | member
            · cases same
              exact ⟨keyEq, signatureEq⟩
            · exact rowFacts row member
          · exact externalFacts

private theorem list_map_some_injective {α : Type} {left right : List α}
    (equal : left.map some = right.map some) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons head tail ih =>
      cases right with
      | nil => simp at equal
      | cons otherHead otherTail =>
          injection equal with headEqual tailEqual
          have headEq : head = otherHead := Option.some.inj headEqual
          subst otherHead
          exact congrArg (List.cons head) (ih tailEqual)

theorem validatedResolverShapes_unconditional
    (source : Fir.Wasm.Module)
    (validated : Fir.Wasm.validateModule source = .ok ())
    (runtimeHosts : ∀ operation ∈ source.runtimeOperations.toList,
      ConcreteRuntimeImportResolves operation) :
    (∀ sourceImport ∈ source.imports.toList,
      RuntimeImportResolverShape sourceImport) ∧
    (∀ sourceImport ∈ source.imports.toList,
      ExternalImportResolverShape sourceImport) ∧
    (∀ sourceImport ∈ source.imports.toList,
      ExternalImportResolverMetadata sourceImport) := by
  have prefixValid := validateImportPrefix_ok_of_validateModule validated
  let expected := (source.runtimeOperations.mapIdx Fir.Wasm.runtimeImport).toList
  have expectedRuntime : ∀ sourceImport ∈ expected,
      ∃ operation, sourceImport.key = .runtime operation ∧
        sourceImport.signature = operation.signature := by
    intro sourceImport member
    have member' : sourceImport ∈
        source.runtimeOperations.toList.mapIdx
          (fun index operation => Fir.Wasm.runtimeImport index operation) := by
      simpa [expected, Array.toList_mapIdx] using member
    rcases List.mem_mapIdx.mp member' with ⟨index, inBounds, sourceImportEq⟩
    subst sourceImport
    refine ⟨source.runtimeOperations.toList[index]'inBounds, ?_, ?_⟩
    · simp [Fir.Wasm.runtimeImport]
    · simp [Fir.Wasm.runtimeImport]
  obtain ⟨rows, suffix, importsEq, operationsEq, rowFacts, externalFacts⟩ :=
    validateImportPrefix_runtime_decompose expectedRuntime prefixValid
  have expectedOperations : expected.map (fun import_ => import_.operation?) =
      source.runtimeOperations.toList.map some := by
    simp only [expected, Array.toList_mapIdx, List.mapIdx_eq_zipIdx_map,
      List.map_map]
    apply List.ext_getElem?
    intro index
    simp [Function.comp_def, Fir.Wasm.runtimeImport,
      Fir.Wasm.Import.operation?]
  have rowsOperationsSome : rows.map (fun row => some row.1) =
      source.runtimeOperations.toList.map some :=
    operationsEq.symm.trans expectedOperations
  have rowsOperationsSome' : (rows.map (fun row => row.1)).map some =
      source.runtimeOperations.toList.map some := by
    calc
      (rows.map (fun row => row.1)).map some =
          rows.map (some ∘ fun row => row.1) := by rw [List.map_map]
      _ = source.runtimeOperations.toList.map some := by
        exact rowsOperationsSome
  have rowsOperations : rows.map (fun row => row.1) =
      source.runtimeOperations.toList := list_map_some_injective rowsOperationsSome'
  have operationsValid := validateOperations_ok_of_validateModule validated
  have operationsWellFormed :=
    validateOperations_abiWellFormed source.runtimeOperations.toList 0 operationsValid
  constructor
  · intro sourceImport member
    have member' : sourceImport ∈ rows.map (fun row => row.2) ++ suffix := by
      simpa [importsEq] using member
    rcases List.mem_append.mp member' with runtimeMember | externalMember
    · obtain ⟨row, rowMember, sourceImportEq⟩ := List.mem_map.mp runtimeMember
      subst sourceImport
      have ⟨keyEq, signatureEq⟩ := rowFacts row rowMember
      have operationMember : row.1 ∈ source.runtimeOperations.toList := by
        have rowMember' : row.1 ∈ rows.map (fun row => row.1) :=
          List.mem_map.mpr ⟨row, rowMember, rfl⟩
        rw [rowsOperations] at rowMember'
        exact rowMember'
      have wellFormed := operationsWellFormed row.1 operationMember
      have concrete := runtimeHosts row.1 operationMember
      unfold RuntimeImportResolverShape
      rw [keyEq]
      exact ⟨signatureEq, wellFormed, concrete⟩
    · have ⟨_, _, keyEq, _, _⟩ := externalFacts sourceImport externalMember
      simp [RuntimeImportResolverShape, keyEq]
  constructor
  · intro sourceImport member
    have member' : sourceImport ∈ rows.map (fun row => row.2) ++ suffix := by
      simpa [importsEq] using member
    rcases List.mem_append.mp member' with runtimeMember | externalMember
    · obtain ⟨row, rowMember, sourceImportEq⟩ := List.mem_map.mp runtimeMember
      subst sourceImport
      have keyEq := (rowFacts row rowMember).1
      simp [ExternalImportResolverShape, keyEq]
    · obtain ⟨_, types, keyEq, _, signatureEq⟩ :=
        externalFacts sourceImport externalMember
      have resultsLe := externalTypes_signature_results_size_le_one types signatureEq
      simp [ExternalImportResolverShape, keyEq, resultsLe]
  · intro sourceImport member
    have member' : sourceImport ∈ rows.map (fun row => row.2) ++ suffix := by
      simpa [importsEq] using member
    rcases List.mem_append.mp member' with runtimeMember | externalMember
    · obtain ⟨row, rowMember, sourceImportEq⟩ := List.mem_map.mp runtimeMember
      subst sourceImport
      have keyEq := (rowFacts row rowMember).1
      simp [ExternalImportResolverMetadata, keyEq]
    · obtain ⟨declaration, types, keyEq, typesEq, signatureEq⟩ :=
        externalFacts sourceImport externalMember
      have paramsSize := externalTypes_signature_params_size types signatureEq
      simp [ExternalImportResolverMetadata, keyEq, typesEq, paramsSize]

theorem validatedResolverShapes
    (source : Fir.Wasm.Module)
    (validated : Fir.Wasm.validateModule source = .ok ())
    (runtimeHosts : ∀ operation ∈ source.runtimeOperations.toList,
      ConcreteRuntimeImportResolves operation)
    (_externalOneResult : ∀ sourceImport ∈ source.imports.toList,
      ExternalImportResolverShape sourceImport) :
    (∀ sourceImport ∈ source.imports.toList,
      RuntimeImportResolverShape sourceImport) ∧
    (∀ sourceImport ∈ source.imports.toList,
      ExternalImportResolverShape sourceImport) ∧
    (∀ sourceImport ∈ source.imports.toList,
      ExternalImportResolverMetadata sourceImport) :=
  validatedResolverShapes_unconditional source validated runtimeHosts

private theorem resolveImports_ok_of_resolverShapes
    {index : Nat} {imports : List Fir.Wasm.Import}
    (runtimeShape : ∀ sourceImport ∈ imports,
      RuntimeImportResolverShape sourceImport)
    (externalShape : ∀ sourceImport ∈ imports,
      ExternalImportResolverShape sourceImport)
    (externalMetadata : ∀ sourceImport ∈ imports,
      ExternalImportResolverMetadata sourceImport) :
    ∃ hosts, resolveImports .frontier index imports = .ok hosts := by
  induction imports generalizing index with
  | nil => exact ⟨[], rfl⟩
  | cons sourceImport imports ih =>
      have runtimeHead := runtimeShape sourceImport (by simp)
      have externalHead := externalShape sourceImport (by simp)
      have metadataHead := externalMetadata sourceImport (by simp)
      have runtimeTail : ∀ item ∈ imports, RuntimeImportResolverShape item := by
        intro item member
        exact runtimeShape item (by simp [member])
      have externalTail : ∀ item ∈ imports, ExternalImportResolverShape item := by
        intro item member
        exact externalShape item (by simp [member])
      have metadataTail : ∀ item ∈ imports, ExternalImportResolverMetadata item := by
        intro item member
        exact externalMetadata item (by simp [member])
      obtain ⟨tailHosts, tailResolved⟩ :=
        ih (index := index + 1) runtimeTail externalTail metadataTail
      cases key : sourceImport.key with
      | runtime operation =>
          have runtimeHead' : sourceImport.signature = operation.signature ∧
              operation.abiWellFormed ∧ ConcreteRuntimeImportResolves operation := by
            simpa [RuntimeImportResolverShape, key] using runtimeHead
          rcases runtimeHead' with ⟨signatureEq, abiWellFormed, concrete⟩
          rcases concrete with ⟨function, hostFn, paramsEq, resultsEq⟩
          refine ⟨({ key := sourceImport.key, function } : ResolvedHost) :: tailHosts, ?_⟩
          simp [resolveImports, key, signatureEq, abiWellFormed, hostFn,
            paramsEq, resultsEq, tailResolved]
      | external declaration =>
          have externalHead' : sourceImport.signature.results.size ≤ 1 := by
            simpa [ExternalImportResolverShape, key] using externalHead
          have metadataHead' : ∃ types,
              sourceImport.externalTypes? = some types ∧
                types.params.size = sourceImport.signature.params.size := by
            simpa [ExternalImportResolverMetadata, key] using metadataHead
          rcases metadataHead' with ⟨types, typesEq, paramsSize⟩
          let operation : ExternalOperation := {
            name := declaration
            paramTypes := types.params
            resultType := types.result
            signature := sourceImport.signature
            isPanicCore := types.isPanicCore }
          cases hres : sourceImport.signature.results.toList with
          | nil =>
              let resolvedHead : ResolvedHost := {
                key := sourceImport.key
                function := externalVoidFn operation }
              refine ⟨resolvedHead :: tailHosts, ?_⟩
              simp [resolveImports, key, typesEq, paramsSize, hres,
                tailResolved, resolvedHead, operation]
          | cons resultKind rest =>
              cases rest with
              | nil =>
                  let resolvedHead : ResolvedHost := {
                    key := sourceImport.key
                    function := externalFn operation resultKind }
                  refine ⟨resolvedHead :: tailHosts, ?_⟩
                  simp [resolveImports, key, typesEq, paramsSize, hres,
                    tailResolved, resolvedHead, operation]
              | cons _ _ =>
                  have : sourceImport.signature.results.toList.length ≤ 1 := by
                    simpa using externalHead'
                  rw [hres] at this
                  simp at this

theorem resolveHosts_ok_of_validated_resolverShapes
    (source : Fir.Wasm.Module)
    (validated : Fir.Wasm.validateModule source = .ok ())
    (runtimeShape : ∀ sourceImport ∈ source.imports.toList,
      RuntimeImportResolverShape sourceImport)
    (externalShape : ∀ sourceImport ∈ source.imports.toList,
      ExternalImportResolverShape sourceImport)
    (externalMetadata : ∀ sourceImport ∈ source.imports.toList,
      ExternalImportResolverMetadata sourceImport) :
    ∃ hosts, resolveHosts source = .ok hosts := by
  unfold resolveHosts resolveHostsIn
  rw [validated]
  obtain ⟨hosts, resolved⟩ := resolveImports_ok_of_resolverShapes (index := 0)
    runtimeShape externalShape externalMetadata
  refine ⟨{ hosts }, ?_⟩
  simp [resolved]

/-- Every validated module whose declared runtime operations have concrete
hosts resolves unconditionally, including zero-result (`void`) external imports. -/
theorem resolveHosts_ok_of_validated
    (source : Fir.Wasm.Module)
    (validated : Fir.Wasm.validateModule source = .ok ())
    (runtimeHosts : ∀ operation ∈ source.runtimeOperations.toList,
      ConcreteRuntimeImportResolves operation) :
    ∃ hosts, resolveHosts source = .ok hosts := by
  obtain ⟨runtimeShape, externalShape, externalMetadata⟩ :=
    validatedResolverShapes_unconditional source validated runtimeHosts
  exact resolveHosts_ok_of_validated_resolverShapes source validated
    runtimeShape externalShape externalMetadata

/-- A validated module has the runtime/external import shapes needed by the
concrete resolver, given host availability for each declared runtime
operation. -/
theorem resolveHosts_ok_of_validated_readShapes
    (source : Fir.Wasm.Module)
    (validated : Fir.Wasm.validateModule source = .ok ())
    (runtimeHosts : ∀ operation ∈ source.runtimeOperations.toList,
      ConcreteRuntimeImportResolves operation)
    (_externalOneResult : ∀ sourceImport ∈ source.imports.toList,
      ExternalImportResolverShape sourceImport) :
    ∃ hosts, resolveHosts source = .ok hosts :=
  resolveHosts_ok_of_validated source validated runtimeHosts

end FirTalos.Concrete

namespace FirTalos.ReadResolverProbe

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR.InterpreterExamples

def voidExternalDecl : LCNF.Decl .impure :=
  decl `voidExternal #[] LCNF.ImpureType.void (.extern { entries := [] })

def readWithVoidExternalProgram : Fir.LeanIR.ImpureProgram :=
  { Fir.Wasm.supportedScalarProjectionProgram with
    decls := Fir.Wasm.supportedScalarProjectionProgram.decls.push voidExternalDecl }

def readWithVoidExternalModule? : Option Fir.Wasm.Module :=
  match Fir.Wasm.lower readWithVoidExternalProgram with
  | .ok module => some module
  | .error _ => none

/- Regression for FIR-BUG-wasm-none-hosted-void-import-resolution: production lowering
emits a validator-accepted zero-result external that the concrete resolver now
resolves to a zero-result host function after the scalar projection import. -/
#guard Fir.Wasm.supportedProgram readWithVoidExternalProgram
#guard readWithVoidExternalModule?.any fun module =>
  module.runtimeOperations.size == 1 &&
  module.runtimeOperations.all fun operation =>
    (match operation with
     | .scalarProj .. => true
     | _ => false) && (FirTalos.Concrete.hostFn? operation).isSome &&
  module.imports.size == 2 &&
  module.imports[1]?.any fun import_ =>
    import_.key == .external `voidExternal &&
    import_.signature == { params := #[], results := #[] } &&
    import_.externalTypes?.any fun types =>
      types.params.isEmpty && types.result == LCNF.ImpureType.void &&
      (match types.signature with
       | .ok signature => signature == import_.signature
       | .error _ => false) &&
  (Fir.Wasm.validateModule module).isOk
#guard readWithVoidExternalModule?.any fun module =>
  match FirTalos.Concrete.resolveHosts module with
  | .ok hosts =>
      hosts.hosts.length == 2 &&
      hosts.hosts[1]?.any fun host =>
        host.key == .external `voidExternal &&
        host.function.params.isEmpty &&
        host.function.results.isEmpty
  | .error _ => false

end FirTalos.ReadResolverProbe
