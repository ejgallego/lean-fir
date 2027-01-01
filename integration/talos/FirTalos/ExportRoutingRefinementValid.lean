module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.ExportRoutingRefinementPlan
public import FirTalos.HostedReadResolver
import all Fir.Wasm.Validate
import all FirTalos.HostedReadResolver

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport
open private validateImportPrefix_ok_of_validateModule
  validateImportPrefix_runtime_decompose from FirTalos.HostedReadResolver
open private declarationNames_nodup from Fir.Wasm.Validate

private theorem findIdx?_exists_of_find?
    {α : Type} {values : Array α} {predicate : α → Bool} {item : α}
    (found : values.find? predicate = some item) :
    ∃ i, values.findIdx? predicate = some i := by
  have selected : predicate item = true :=
    (Array.find?_eq_some_iff_getElem.mp found).1
  exact ⟨values.findIdx predicate,
    Array.findIdx?_eq_some_of_exists ⟨item,
      Array.mem_of_find?_eq_some found, selected⟩⟩

private theorem callSignatureTarget
    {m : Fir.Wasm.Module} {name : Name} {signature : Signature}
    (found : m.callSignature? (.declaration name) = some signature) :
    (∃ i, m.functions.findIdx? (·.name == name) = some i) ∨
      (∃ i, FirTalos.findImportTarget? m (.declaration name) = some i) := by
  unfold Fir.Wasm.Module.callSignature? at found
  cases imported : m.imports.find? (·.declaration? == some name) with
  | some import_ =>
      obtain ⟨i, indexed⟩ := findIdx?_exists_of_find? imported
      exact Or.inr ⟨i, by
        simpa [FirTalos.findImportTarget?, imported] using indexed⟩
  | none =>
      cases function : m.functions.find? (·.name == name) with
      | none => simp [imported, function] at found
      | some _ =>
          obtain ⟨i, indexed⟩ := findIdx?_exists_of_find? function
          exact Or.inl ⟨i, indexed⟩

/-- A valid module installs an import index for every declared runtime
operation. -/
theorem valid_runtime {m : Fir.Wasm.Module} {op : Fir.Wasm.RuntimeOp}
    (valid : Fir.Wasm.validateModule m = .ok ())
    (member : op ∈ m.runtimeOperations) :
    ∃ i, FirTalos.callIndex? m (.runtime op) = some i := by
  have prefixValid := validateImportPrefix_ok_of_validateModule valid
  let expected := (m.runtimeOperations.mapIdx Fir.Wasm.runtimeImport).toList
  have expectedRuntime : ∀ sourceImport ∈ expected,
      ∃ operation, sourceImport.key = .runtime operation ∧
        sourceImport.signature = operation.signature := by
    intro sourceImport sourceMember
    have indexedMember : sourceImport ∈ m.runtimeOperations.toList.mapIdx
        (fun index operation => Fir.Wasm.runtimeImport index operation) := by
      simpa [expected, Array.toList_mapIdx] using sourceMember
    obtain ⟨index, inside, sourceImportEq⟩ := List.mem_mapIdx.mp indexedMember
    subst sourceImport
    refine ⟨m.runtimeOperations[index], ?_, ?_⟩
    · simp [Fir.Wasm.runtimeImport]
    · simp [Fir.Wasm.runtimeImport]
  obtain ⟨rows, suffix, importsEq, operationsEq, rowFacts, _⟩ :=
    validateImportPrefix_runtime_decompose expectedRuntime prefixValid
  obtain ⟨index, inside, operationAt⟩ := Array.mem_iff_getElem.mp member
  have expectedMember :
      Fir.Wasm.runtimeImport index m.runtimeOperations[index] ∈ expected := by
    apply Array.mem_toList_iff.mpr
    apply Array.mem_iff_getElem.mpr
    exact ⟨index, by simpa using inside, by simp⟩
  have expectedOperation :
      (Fir.Wasm.runtimeImport index m.runtimeOperations[index]).operation? =
        some m.runtimeOperations[index] := by
    simp [Fir.Wasm.runtimeImport, Fir.Wasm.Import.operation?]
  have operationMember :
      some m.runtimeOperations[index] ∈ expected.map (·.operation?) :=
    List.mem_map.mpr ⟨_, expectedMember, expectedOperation⟩
  rw [operationsEq] at operationMember
  obtain ⟨row, rowMember, rowOperation⟩ := List.mem_map.mp operationMember
  have rowOp : row.1 = m.runtimeOperations[index] := Option.some.inj rowOperation
  have sourceMember : row.2 ∈ m.imports.toList := by
    rw [importsEq]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨row, rowMember, rfl⟩)
  have sourceOperation : row.2.operation? = some op := by
    unfold Fir.Wasm.Import.operation?
    rw [(rowFacts row rowMember).1, rowOp, operationAt]
  have sourceMemberArray : row.2 ∈ m.imports := by
    rw [Array.mem_iff_getElem]
    obtain ⟨j, below, atEq⟩ := List.mem_iff_getElem.mp sourceMember
    exact ⟨j, by simpa using below, by simpa using atEq⟩
  let predicate := fun sourceImport : Fir.Wasm.Import =>
    sourceImport.operation? == some op
  have selectedImport : predicate row.2 = true := by
    dsimp [predicate]
    rw [sourceOperation]
    exact beq_self_eq_true _
  have indexed : m.imports.findIdx? predicate =
      some (m.imports.findIdx predicate) :=
    Array.findIdx?_eq_some_of_exists ⟨row.2, sourceMemberArray, selectedImport⟩
  refine ⟨m.imports.findIdx predicate, ?_⟩
  change FirTalos.findImportTarget? m (.runtime op) = some (m.imports.findIdx predicate)
  simpa [FirTalos.findImportTarget?, predicate] using indexed

/-- Initializer validation guarantees that an initializer resolves through
the module's declaration import or function table. -/
theorem valid_initializer_covered {m : Fir.Wasm.Module} {name : Name}
    (valid : Fir.Wasm.validateModule m = .ok ())
    (member : name ∈ m.initializers) :
    (∃ i, m.functions.findIdx? (·.name == name) = some i) ∨
      ∃ i, FirTalos.findImportTarget? m (.declaration name) = some i := by
  have summary := Fir.Wasm.lazyCacheInitializersValid_of_validateModule valid
  simp only [Fir.Wasm.Module.lazyCacheInitializersValid, Bool.and_eq_true] at summary
  have initializerValid :
      (match m.callSignature? (.declaration name) with
      | some signature => signature.params.isEmpty && signature.results.size == 1
      | none => false) = true :=
    (Array.all_eq_true'.mp summary.2) name member
  cases signature : m.callSignature? (.declaration name) with
  | none => simp [signature] at initializerValid
  | some signature => exact callSignatureTarget signature

/-- A validated initializer's actual definition row has the accepted
nullary singleton-result signature. -/
theorem valid_initializer {m : Fir.Wasm.Module} {name : Lean.Name} {i : Nat}
    (valid : Fir.Wasm.validateModule m = .ok ())
    (member : name ∈ m.initializers)
    (found : m.functions.findIdx? (·.name == name) = some i) :
    m.functions[i]!.params = #[] ∧ m.functions[i]!.results.size = 1 := by
  have summary := Fir.Wasm.lazyCacheInitializersValid_of_validateModule valid
  simp only [Fir.Wasm.Module.lazyCacheInitializersValid, Bool.and_eq_true] at summary
  have initializerValid :
      (match m.callSignature? (.declaration name) with
      | some signature => signature.params.isEmpty && signature.results.size == 1
      | none => false) = true :=
    (Array.all_eq_true'.mp summary.2) name member
  have foundFacts := Array.findIdx?_eq_some_iff_getElem.mp found
  obtain ⟨indexBound, selected, earlier⟩ := foundFacts
  have indexedFunctionName : m.functions[i].name = name := beq_iff_eq.mp selected
  have functionMember : m.functions[i] ∈ m.functions :=
    Array.mem_iff_getElem.mpr ⟨i, indexBound, rfl⟩
  have functionNamesMember : name ∈ (m.functions.map (·.name)).toList := by
    apply Array.mem_toList_iff.mpr
    rw [← indexedFunctionName]
    exact Array.mem_map_of_mem functionMember
  have namesUnique :
      ((m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)).toList).Nodup :=
    declarationNames_nodup valid
  have namesDisjoint := (List.nodup_append.mp (by
    simpa only [Array.toList_append] using namesUnique)).2.2
  have noMatchingImport :
      m.imports.find? (·.declaration? == some name) = none := by
    cases imported : m.imports.find? (·.declaration? == some name) with
    | none => rfl
    | some import_ =>
        have predicate := (Array.find?_eq_some_iff_getElem.mp imported).1
        have importName : import_.declaration? = some name := beq_iff_eq.mp predicate
        have importNameMember :
            name ∈ (m.imports.filterMap (·.declaration?)).toList := by
          apply Array.mem_toList_iff.mpr
          apply Array.mem_filterMap.mpr
          exact ⟨import_, Array.mem_of_find?_eq_some imported, importName⟩
        have different := namesDisjoint name importNameMember name functionNamesMember
        exact False.elim (different rfl)
  have functionFind :
      m.functions.find? (·.name == name) = some m.functions[i]! := by
    apply Array.find?_eq_some_iff_getElem.mpr
    refine ⟨?_, ?_⟩
    · simp [indexedFunctionName, indexBound]
    · refine ⟨i, indexBound, ?_, ?_⟩
      · simp [indexBound]
      · intro j before
        have absent := earlier j before
        simpa using absent
  have functionSignature :
      m.callSignature? (.declaration name) = some m.functions[i]!.signature := by
    unfold Fir.Wasm.Module.callSignature?
    simp [noMatchingImport, functionFind]
  have validSignature :
      (m.functions[i]!.signature.params.isEmpty &&
        m.functions[i]!.signature.results.size == 1) = true := by
    rw [functionSignature] at initializerValid
    simpa using initializerValid
  have fields := Bool.and_eq_true_iff.mp validSignature
  have paramsEmpty : m.functions[i]!.params.isEmpty = true := by
    have mappedEmpty : m.functions[i]!.signature.params = #[] :=
      Array.isEmpty_iff.mp fields.1
    have sizeMapped : m.functions[i]!.signature.params.size =
        m.functions[i]!.params.size := by simp [Fir.Wasm.Function.signature]
    have paramsSize : m.functions[i]!.params.size = 0 := by
      calc
        m.functions[i]!.params.size = m.functions[i]!.signature.params.size :=
          sizeMapped.symm
        _ = 0 := by simp [mappedEmpty]
    exact Array.isEmpty_iff_size_eq_zero.mpr paramsSize
  have paramsNil : m.functions[i]!.params = #[] := Array.isEmpty_iff.mp paramsEmpty
  have resultsOne : m.functions[i]!.results.size = 1 := by
    have resultBeq : (m.functions[i]!.results.size == 1) = true := by
      simpa [Fir.Wasm.Function.signature] using fields.2
    exact beq_iff_eq.mp resultBeq
  exact ⟨paramsNil, resultsOne⟩

end FirTalos.ExportRoutingRefinement
