module

public import FirTalos.Binary.BinaryNamesValid
public import FirTalos.Binary.RoutedOperationSet
import all Fir.Wasm.Emit.CachedExport

@[expose] public section

set_option autoImplicit false

namespace FirTalos.RoutedOps

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.CachedExport
open FirTalos.Renaming
open FirTalos.ExportRoutingRefinement
open Fir.Wasm (firstDuplicateIndexed? validateLazyCacheInitializers validateModuleShapeWithIndex)
open private freshEvaluator_not_used from Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (freshEvaluator)

/-- Replacing one routed function preserves the module shape and lazy
initializer checks. The caller supplies the changed import-order check. -/
theorem replace_shape {m : Fir.Wasm.Module} {i : Nat} {s : Slot}
    (valid : validateModule m = .ok ())
    (imports : shapeImports (replace m i s) = .ok ()) :
    let n := replace m i s
    validateModuleShapeWithIndex n.checkIndex n = .ok () ∧
      validateLazyCacheInitializers n = .ok () := by
  let n := replace m i s
  obtain ⟨namesM, _, exportsM, memoryM, dataM, globalsM⟩ := valid_shape valid
  have nameFacts := (names_iff m).mp namesM
  have defs : defined n = defined m ++ [freshEvaluator m s.name] := by
    unfold defined
    rw [← Array.toList_map, replace_names, Array.toList_push, Array.toList_map]
  have freshOld : freshEvaluator m s.name ∉ defined m := by
    intro member
    apply freshEvaluator_not_used m s.name
    apply Array.mem_append.mpr
    left
    have mapped : freshEvaluator m s.name ∈ (m.functions.map (·.name)).toList := by
      simpa [defined] using member
    exact Array.mem_toList_iff.mp mapped
  have definedNodup : (defined n).Nodup := by
    rw [defs, List.nodup_append]
    refine ⟨nameFacts.1, by simp, ?_⟩
    intro x old y new
    have same : y = freshEvaluator m s.name := by simpa using new
    subst y
    intro eq
    subst x
    exact freshOld old
  have namesN : shapeNames n = .ok () := by
    apply (names_iff n).mpr
    refine ⟨definedNodup, nameFacts.2.1, nameFacts.2.2.1, ?_⟩
    intro op member
    have oldMember : op ∈ m.runtimeOperations.toList := by simpa [n, replace] using member
    simpa [Listed, n, replace] using nameFacts.2.2.2 op oldMember
  have defsN := (exports_iff m).mp exportsM
  have exportsN : shapeExports n = .ok () := by
    apply (exports_iff n).mpr
    refine ⟨defsN.1, ?_⟩
    intro name member
    rw [defs]
    exact List.mem_append_left _ (defsN.2 name member)
  have memoryN : shapeMemory n = .ok () := by
    change shapeMemory m = .ok ()
    exact memoryM
  have dataFacts := (data_iff m.checkIndex m).mp dataM
  have dataN : shapeData n.checkIndex n = .ok () := by
    apply (data_iff n.checkIndex n).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro memory hMemory segment hSegment
      have hMemory' : m.memory = some memory := by simpa [n, replace] using hMemory
      have hSegment' : segment ∈ m.dataSegments.toList.zipIdx := by
        simpa [n, replace] using hSegment
      exact dataFacts.1 memory hMemory' segment hSegment'
    · simpa [n, replace] using dataFacts.2.1
    · intro name member
      have oldMember : name ∈ m.initializers.toList := by
        simpa [n, replace] using member
      obtain ⟨signature, oldSignature, constant⟩ := dataFacts.2.2 name oldMember
      have publicOld : m.callSignature? (.declaration name) = some signature := by
        simpa only [checkIndex_signature] using oldSignature
      have unchanged := (replace_extends m i s).known
        (name := name) (by rw [publicOld]; simp)
      have publicNew : n.callSignature? (.declaration name) = some signature :=
        unchanged.symm.trans publicOld
      exact ⟨signature, by simpa only [checkIndex_signature] using publicNew, constant⟩
  have globalsN : shapeGlobals n = .ok () := by
    change shapeGlobals m = .ok ()
    exact globalsM
  have shapeN : validateModuleShapeWithIndex n.checkIndex n = .ok () := by
    have hImp : shapeImportsWith n.checkIndex n = .ok () := imports
    rw [shape_eq, namesN, hImp, exportsN, memoryN, dataN, globalsN]
    rfl
  have lazyN : validateLazyCacheInitializers n = .ok () := by
    have validInits := dataFacts.2.1
    have knownN : ∀ name ∈ n.initializers.toList,
        ∃ signature, n.checkIndex.callSignature? (.declaration name) = some signature ∧
          Constant signature := by
      intro name member
      have oldMember : name ∈ m.initializers.toList := by simpa [n, replace] using member
      obtain ⟨signature, oldSignature, constant⟩ := dataFacts.2.2 name oldMember
      have publicOld : m.callSignature? (.declaration name) = some signature := by
        simpa only [checkIndex_signature] using oldSignature
      have unchanged := (replace_extends m i s).known
        (name := name) (by rw [publicOld]; simp)
      have publicNew : n.callSignature? (.declaration name) = some signature :=
        unchanged.symm.trans publicOld
      exact ⟨signature, by simpa only [checkIndex_signature] using publicNew, constant⟩
    have lazyValid : n.lazyCacheInitializersValid = true := by
      unfold Module.lazyCacheInitializersValid
      rw [Bool.and_eq_true, allUnique_iff, Array.all_eq_true']
      refine ⟨by simpa [n, replace] using validInits, ?_⟩
      intro name member
      obtain ⟨signature, signatureEq, constant⟩ := knownN name (by simpa using member)
      have publicSignature : n.callSignature? (.declaration name) = some signature := by
        rw [← checkIndex_signature]
        exact signatureEq
      rw [publicSignature]
      exact constant
    unfold validateLazyCacheInitializers
    rw [lazyValid]
    rfl
  exact ⟨shapeN, lazyN⟩

end FirTalos.RoutedOps
