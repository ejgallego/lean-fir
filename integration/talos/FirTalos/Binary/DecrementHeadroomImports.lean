module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.RuntimeDecrementBridge
import all Fir.Wasm.Emit.ResidentRelease
import all FirTalos.Binary.RuntimeDecrementBridge

/-!
# Source runtime imports after the decrement front end

The source-side decrement specialization and optional tail-call rewrite preserve
runtime import identity. These lemmas let the headroom proof align a post-front
source runtime import with its renamed slot before the resident linker runs.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Headroom

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Renaming
open FirTalos.Linking (RuntimeOnly)

open private collectRuntimeOps_specialize_sub from FirTalos.Binary.RuntimeDecrementBridge

/-- The optional second tail-call pass used after decrement specialization. -/
def tailModule (m : Fir.Wasm.Module) (rewritten : Bool) : Fir.Wasm.Module :=
  if rewritten then
    { m with functions := m.functions.map fun f => (TailCall.rewriteFunction f).1 }
  else m

/-- The source names immediately before resident linking. -/
def postSource (policy : ResidentLinker.Policy) (m : Fir.Wasm.Module)
    (rewritten : Bool) : Fir.Wasm.Module :=
  tailModule (FirTalos.Binary.RuntimeDecrementBridge.srcFrontBase policy m) rewritten

/-- The renamed counterpart immediately before resident linking. -/
def postBefore (policy : ResidentLinker.Policy) (m : Fir.Wasm.Module)
    (rewritten : Bool) : Fir.Wasm.Module :=
  tailModule
    (Renaming.renMod
      (FirTalos.Binary.RuntimeDecrementBridge.srcFrontBase policy m)
      (Fir.Wasm.Emit.BinaryNames.reference m))
    rewritten

private theorem tailModule_imports (m : Fir.Wasm.Module) (rewritten : Bool) :
    (tailModule m rewritten).imports = m.imports := by
  cases rewritten <;> rfl

private theorem tailModule_runtimeOnly {m : Fir.Wasm.Module} {rewritten : Bool}
    (runtime : RuntimeOnly m) : RuntimeOnly (tailModule m rewritten) := by
  cases rewritten <;> simpa [tailModule, FirTalos.Linking.RuntimeOnly] using runtime

private theorem tailModule_valid {m : Fir.Wasm.Module} {rewritten : Bool}
    (valid : validateModule m = .ok ()) :
    validateModule (tailModule m rewritten) = .ok () := by
  cases rewritten with
  | false => exact valid
  | true =>
    unfold tailModule
    apply Fir.Wasm.validateModule_replaceFunctions m _ valid
      (TailCall.rewriteFunctions_preservesNames m.functions)
      (TailCall.collectRuntimeOps_rewriteFunctions m.functions)
      (TailCall.rewriteFunctions_preservesCheckIndex m)
      (TailCall.rewriteFunctions_preservesLazyCacheInitializersValid m)
    intro f member
    rw [Array.toList_map] at member
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp member
    exact TailCall.validateFunction_rewriteFunction m old oldMem valid

theorem postSource_runtimeOnly {policy : ResidentLinker.Policy} {m : Fir.Wasm.Module}
    {rewritten : Bool} (runtime : RuntimeOnly m) :
    RuntimeOnly (postSource policy m rewritten) := by
  exact tailModule_runtimeOnly
    (FirTalos.Binary.RuntimeDecrementBridge.srcFrontBase_runtimeOnly runtime)

theorem postSource_valid {policy : ResidentLinker.Policy} {m : Fir.Wasm.Module}
    {rewritten : Bool}
    (valid : validateModule (FirTalos.Binary.RuntimeDecrementBridge.srcFrontBase policy m) = .ok ()) :
    validateModule (postSource policy m rewritten) = .ok () :=
  tailModule_valid valid

private theorem tailModule_separate {m : Fir.Wasm.Module} {ρ : Name → Name}
    (separate : Renaming.Separate m ρ) (rewritten : Bool) :
    Renaming.Separate (tailModule m rewritten) ρ := by
  cases rewritten with
  | false => exact separate
  | true =>
    have names : Renaming.defined (tailModule m true) = Renaming.defined m := by
      simp [tailModule, Renaming.defined, Array.toList_map, List.map_map,
        TailCall.rewriteFunction_preservesHeader]
    refine ⟨?_, separate.dispatch, separate.memory⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [tailModule, Renaming.externals] using separate.toApart.fixed
    · rw [Renaming.externals, names]
      exact separate.toApart.names
    · simpa [tailModule] using separate.toApart.keys

theorem postSource_separate {policy : ResidentLinker.Policy} {m : Fir.Wasm.Module}
    {rewritten : Bool} (runtime : RuntimeOnly m)
    (separate : Renaming.Separate m (Fir.Wasm.Emit.BinaryNames.reference m))
    (valid : validateModule m = .ok ()) :
    Renaming.Separate (postSource policy m rewritten)
      (Fir.Wasm.Emit.BinaryNames.reference m) := by
  apply tailModule_separate
  exact FirTalos.Binary.RuntimeDecrementBridge.separate_srcFrontBase runtime separate valid

theorem postSource_metadata {policy : ResidentLinker.Policy} {m : Fir.Wasm.Module}
    {rewritten : Bool} :
    (postSource policy m rewritten).functions.map (·.name) = m.functions.map (·.name) ∧
    (postSource policy m rewritten).closureDispatch = m.closureDispatch ∧
    (postSource policy m rewritten).closureDescriptors = m.closureDescriptors := by
  unfold postSource tailModule FirTalos.Binary.RuntimeDecrementBridge.srcFrontBase
  split <;> split <;>
    simp [ResidentRelease.specializeCheckedDecrements,
      ResidentRelease.specializeCheckedDecrementFunction,
      TailCall.rewriteFunction_preservesHeader]

private theorem runtimeOperation_has_import {m : Fir.Wasm.Module}
    (valid : validateModule m = .ok ()) {op : RuntimeOp}
    (member : op ∈ m.runtimeOperations) :
    ∃ old ∈ m.imports, old.key = .runtime op := by
  have shape := Renaming.valid_shape valid
  obtain ⟨_, _, prefixOk, _, _, _⟩ := (Renaming.imports_iff m).mp shape.2.1
  have keyPrefix := Renaming.prefix_keys _ _ 0 prefixOk
  obtain ⟨suffix, prefixEq⟩ := keyPrefix
  obtain ⟨index, indexLt, operationEq⟩ := Array.mem_iff_getElem.mp member
  have mapIndexLt : index < (m.runtimeOperations.mapIdx runtimeImport).size := by simpa using indexLt
  have expectedAt : (m.runtimeOperations.mapIdx runtimeImport)[index] =
      runtimeImport index op := by simp [operationEq]
  have expectedMember : runtimeImport index op ∈ m.runtimeOperations.mapIdx runtimeImport :=
    Array.mem_iff_getElem.mpr ⟨index, mapIndexLt, expectedAt⟩
  have expectedKeyMember : (ImportKey.runtime op) ∈
      (m.runtimeOperations.mapIdx runtimeImport).toList.map (·.key) := by
    apply List.mem_map.mpr
    exact ⟨runtimeImport index op, Array.mem_toList_iff.mpr expectedMember, by simp [runtimeImport]⟩
  have sourceKeyMember : (ImportKey.runtime op) ∈ m.imports.toList.map (·.key) := by
    rw [← prefixEq]
    exact List.mem_append_left _ expectedKeyMember
  obtain ⟨old, oldMember, oldKey⟩ := List.mem_map.mp sourceKeyMember
  exact ⟨old, Array.mem_toList_iff.mp oldMember, oldKey⟩

/-- A runtime operation retained by decrement specialization came from a source
runtime import. Tail-call rewriting changes only function bodies. -/
theorem postSource_runtime_import_sub {policy : ResidentLinker.Policy}
    {m : Fir.Wasm.Module} {rewritten : Bool}
    (runtime : RuntimeOnly m) (valid : validateModule m = .ok ())
    {imp : Fir.Wasm.Import} {op : RuntimeOp}
    (member : imp ∈ (postSource policy m rewritten).imports)
    (key : imp.key = .runtime op) :
    ∃ old ∈ m.imports, old.key = .runtime op := by
  have baseMember : imp ∈
      (FirTalos.Binary.RuntimeDecrementBridge.srcFrontBase policy m).imports := by
    change imp ∈ (tailModule
      (FirTalos.Binary.RuntimeDecrementBridge.srcFrontBase policy m) rewritten).imports at member
    rw [tailModule_imports] at member
    exact member
  cases releases : policy.steps.contains .releases
  · unfold FirTalos.Binary.RuntimeDecrementBridge.srcFrontBase at baseMember
    rw [releases] at baseMember
    exact ⟨imp, baseMember, key⟩
  · unfold FirTalos.Binary.RuntimeDecrementBridge.srcFrontBase at baseMember
    rw [releases] at baseMember
    simp only [ResidentRelease.specializeCheckedDecrements] at baseMember
    rcases Array.mem_append.mp baseMember with generated | external
    · obtain ⟨index, indexLt, generatedEq⟩ := Array.mem_iff_getElem.mp generated
      let generatedOps := collectRuntimeOps (m.functions.map ResidentRelease.specializeCheckedDecrementFunction)
      have generatedOpsLt : index < generatedOps.size := by simpa using indexLt
      have generatedAt :
          (generatedOps.mapIdx runtimeImport)[index] = runtimeImport index generatedOps[index] := by simp
      rw [generatedAt] at generatedEq
      have operationEq :
          generatedOps[index] = op := by
        have generatedKey :
            (runtimeImport index generatedOps[index]).key = .runtime op := by
          rw [generatedEq, key]
        simpa [runtimeImport] using generatedKey
      have operationMember :
          generatedOps[index] ∈ generatedOps := Array.mem_iff_getElem.mpr ⟨index, generatedOpsLt, rfl⟩
      have originalMember : op ∈ m.runtimeOperations := by
        rw [← operationEq]
        exact collectRuntimeOps_specialize_sub valid _ operationMember
      obtain ⟨old, oldMember, oldKey⟩ := runtimeOperation_has_import valid originalMember
      exact ⟨old, oldMember, oldKey⟩
    · obtain ⟨oldMember, isExternal⟩ := Array.mem_filter.mp external
      obtain ⟨oldOp, oldKey⟩ := runtime _ oldMember
      simp [Import.operation?, oldKey] at isExternal

/-- On a validated module, a runtime import's index is its call index. -/
theorem source_runtime_index_of_import
    {m : Fir.Wasm.Module} {index : Nat} {imp : Fir.Wasm.Import} {op : RuntimeOp}
    (valid : validateModule m = .ok ()) (found : m.imports[index]? = some imp)
    (key : imp.key = .runtime op) :
    FirTalos.callIndex? m (.runtime op) = some index := by
  have lt : index < m.imports.size := (Array.getElem?_eq_some_iff.mp found).1
  have impAt : m.imports[index] = imp := (Array.getElem?_eq_some_iff.mp found).2
  obtain ⟨_, _, _, keys, _, _⟩ :=
    (Renaming.imports_iff m).mp ((Renaming.valid_shape valid).2.1)
  have lookup : m.imports.findIdx? (fun sourceImport => sourceImport.operation? == some op) = some index := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨lt, ?_, ?_⟩
    · have operation : imp.operation? = some op := by
        cases hKey : imp.key with
        | runtime actual =>
            have actualEq : actual = op := by simpa [hKey] using key
            subst actual
            simp [Import.operation?, hKey]
        | external name => simp [hKey] at key
      simp [impAt, operation]
    · intro other otherLt same
      have operation : m.imports[other].operation? = some op := beq_iff_eq.mp same
      have otherArrayLt : other < m.imports.size := by omega
      have keyOther : m.imports[other].key = .runtime op := by
        cases hKey : (m.imports[other]'otherArrayLt).key with
        | runtime actual =>
            have actualEq : actual = op := by simpa [Import.operation?, hKey] using operation
            subst actual
            rfl
        | external name => simp [Import.operation?, hKey] at operation
      have otherList : other < m.imports.toList.length := by simpa using otherArrayLt
      have indexList : index < m.imports.toList.length := by simpa using lt
      have otherKeys : other < (m.imports.toList.map (·.key)).length := by simpa using otherList
      have indexKeys : index < (m.imports.toList.map (·.key)).length := by simpa using indexList
      have keyEq : (m.imports.toList.map (·.key))[other]'otherKeys =
          (m.imports.toList.map (·.key))[index]'indexKeys := by
        simp only [List.getElem_map]
        change (m.imports[other]'otherArrayLt).key = (m.imports[index]'lt).key
        rw [keyOther, impAt, key]
      have eq := (List.nodup_iff_eq_of_getElem_eq.mp keys) other index otherKeys indexKeys keyEq
      omega
  simpa only [FirTalos.callIndex?, FirTalos.findImportTarget?] using lookup

private theorem postBefore_imports_eq {policy : ResidentLinker.Policy}
    (m : Fir.Wasm.Module) (rewritten : Bool) :
    (postBefore policy m rewritten).imports =
      (Renaming.renMod (postSource policy m rewritten)
        (Fir.Wasm.Emit.BinaryNames.reference m)).imports := by
  cases rewritten <;> rfl

/-- A post-front source runtime import keeps its slot after name preparation. -/
theorem postBefore_runtime_import_index {policy : ResidentLinker.Policy}
    {m : Fir.Wasm.Module} {rewritten : Bool} {index : Nat}
    {imp : Fir.Wasm.Import} {op : RuntimeOp}
    (runtime : RuntimeOnly m)
    (separate : Renaming.Separate m (Fir.Wasm.Emit.BinaryNames.reference m))
    (valid : validateModule m = .ok ())
    (baseValid : validateModule
      (FirTalos.Binary.RuntimeDecrementBridge.srcFrontBase policy m) = .ok ())
    (found : (postSource policy m rewritten).imports[index]? = some imp)
    (key : imp.key = .runtime op) :
    FirTalos.callIndex? (postBefore policy m rewritten)
      (.runtime (Renaming.renOp (Fir.Wasm.Emit.BinaryNames.reference m) op)) = some index := by
  let ρ := Fir.Wasm.Emit.BinaryNames.reference m
  have postSeparate : Renaming.Separate (postSource policy m rewritten) ρ := by
    simpa [ρ] using postSource_separate runtime separate valid
  have postValid : validateModule (postSource policy m rewritten) = .ok () :=
    postSource_valid baseValid
  have sourceIndex := source_runtime_index_of_import postValid found key
  have renamedIndex : FirTalos.callIndex? (Renaming.renMod (postSource policy m rewritten) ρ)
      (.runtime (Renaming.renOp ρ op)) = some index := by
    simpa [ρ, Renaming.renTarget] using
      Renaming.callIndex_ren postSeparate.toApart sourceIndex
  have importsEq : (postBefore policy m rewritten).imports =
      (Renaming.renMod (postSource policy m rewritten) ρ).imports := by
    simpa [ρ] using postBefore_imports_eq (policy := policy) m rewritten
  have callIndexEq : FirTalos.callIndex? (postBefore policy m rewritten)
        (.runtime (Renaming.renOp ρ op)) =
      FirTalos.callIndex? (Renaming.renMod (postSource policy m rewritten) ρ)
        (.runtime (Renaming.renOp ρ op)) := by
    unfold FirTalos.callIndex? FirTalos.findImportTarget?
    rw [importsEq]
  exact callIndexEq.trans renamedIndex

end FirTalos.Linking.Headroom
