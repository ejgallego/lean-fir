import FirTalos.Binary.AllocOpsPlaced

/-!
# Prepared external import slots

Binary name preparation renames runtime keys but leaves external declaration
keys alone.  This module records the import slot and connects a singleton
external helper rewrite to the linked call index used by the operation proof.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Renaming

/-- A declaration import keeps its import slot in the prepared binary source. -/
theorem compiled_prepared_external_import_index
    {p : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    {srcImp : Fir.Wasm.Import} {name : Name} {l : Nat}
    (compiled : Fir.Compiler.Contract.compileBinaryArtifact p entries = .ok art)
    (found : art.source.imports[l]? = some srcImp)
    (key : srcImp.key = .external name) :
    FirTalos.findImportTarget? (Fir.Wasm.Emit.BinaryNames.prepare art.source)
      (.declaration name) = some l := by
  have sourceValid : Fir.Wasm.validateModule art.source = .ok () :=
    Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success
      (Fir.Compiler.Contract.compileBinaryArtifact_source compiled)
  have lt : l < art.source.imports.size := (Array.getElem?_eq_some_iff.mp found).1
  have impAt : art.source.imports[l] = srcImp := (Array.getElem?_eq_some_iff.mp found).2
  obtain ⟨_, _, _, keys, _, _⟩ :=
    (Renaming.imports_iff art.source).mp ((Renaming.valid_shape sourceValid).2.1)
  have sourceIndex :
      art.source.imports.findIdx? (fun imp => imp.declaration? == some name) = some l := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨lt, ?_, ?_⟩
    · have declaration : srcImp.declaration? = some name := by
        simp [Import.declaration?, key]
      simp [impAt, declaration]
    · intro other otherLt same
      have declaration : art.source.imports[other].declaration? = some name :=
        eq_of_beq same
      have otherKey : art.source.imports[other].key = .external name := by
        cases hKey : art.source.imports[other].key with
        | runtime op => simp [Import.declaration?, hKey] at declaration
        | external n => have eq : n = name := by simpa [Import.declaration?, hKey] using declaration
                        subst n
                        rfl
      have otherArrayLt : other < art.source.imports.size := by omega
      have otherList : other < art.source.imports.toList.length := by simpa using otherArrayLt
      have indexList : l < art.source.imports.toList.length := by simpa using lt
      have otherKeys : other < (art.source.imports.toList.map (·.key)).length := by simpa using otherList
      have indexKeys : l < (art.source.imports.toList.map (·.key)).length := by simpa using indexList
      have keyEq : (art.source.imports.toList.map (·.key))[other]'otherKeys =
          (art.source.imports.toList.map (·.key))[l]'indexKeys := by
        simp only [List.getElem_map]
        change (art.source.imports[other]'otherArrayLt).key = (art.source.imports[l]'lt).key
        rw [otherKey, impAt, key]
      have equal := (List.nodup_iff_eq_of_getElem_eq.mp keys)
        other l otherKeys indexKeys keyEq
      omega
  have lowerIndex :
      (art.source.imports.map (Renaming.renImport (BinaryNames.reference art.source))).findIdx?
        (fun imp => imp.declaration? == some name) = some l := by
    rw [FirTalos.TailCallRefinement.findIdx_map_eq
      art.source.imports (Renaming.renImport (BinaryNames.reference art.source))
      (fun imp => imp.declaration? == some name)
      (fun imp => imp.declaration? == some name)
      (by intro imp; simp [Renaming.renImport_declaration])]
    exact sourceIndex
  rw [Renaming.prepare_eq, Renaming.renMod_eq]
  exact lowerIndex

/-- Prepared declaration import slots depend only on the source import array.
Runtime renaming leaves declaration imports at the same index. -/
private theorem prepared_external_import_target_same_imports
    {left right : Fir.Wasm.Module} {name : Name}
    (same : left.imports = right.imports) :
    FirTalos.findImportTarget? (BinaryNames.prepare left) (.declaration name) =
      FirTalos.findImportTarget? (BinaryNames.prepare right) (.declaration name) := by
  change
    (BinaryNames.prepare left).imports.findIdx? (fun imp => imp.declaration? == some name) =
      (BinaryNames.prepare right).imports.findIdx? (fun imp => imp.declaration? == some name)
  rw [Renaming.prepare_eq, Renaming.prepare_eq, Renaming.renMod_eq, Renaming.renMod_eq]
  rw [FirTalos.TailCallRefinement.findIdx_map_eq left.imports
    (Renaming.renImport (BinaryNames.reference left))
    (fun imp => imp.declaration? == some name) (fun imp => imp.declaration? == some name)
    (by intro imp; simp [Renaming.renImport_declaration])]
  rw [FirTalos.TailCallRefinement.findIdx_map_eq right.imports
    (Renaming.renImport (BinaryNames.reference right))
    (fun imp => imp.declaration? == some name) (fun imp => imp.declaration? == some name)
    (by intro imp; simp [Renaming.renImport_declaration])]
  rw [same]

/-- Compilation fixes the source declaration slot; an equal hosted import
array therefore has that same slot after binary name preparation. -/
theorem compiled_prepared_external_import_index_same_imports
    {p : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact} {source : Fir.Wasm.Module}
    {srcImp : Fir.Wasm.Import} {name : Name} {l : Nat}
    (compiled : Fir.Compiler.Contract.compileBinaryArtifact p entries = .ok art)
    (sameImports : source.imports = art.source.imports)
    (found : source.imports[l]? = some srcImp)
    (key : srcImp.key = .external name) :
    FirTalos.findImportTarget? (BinaryNames.prepare source) (.declaration name) = some l := by
  have sourceFound : art.source.imports[l]? = some srcImp := by
    simpa [sameImports] using found
  rw [prepared_external_import_target_same_imports sameImports]
  exact compiled_prepared_external_import_index compiled sourceFound key

/-- Two imported call targets with the same slot name the same import. -/
private theorem same_import_target
    {m : Fir.Wasm.Module} {left right : Fir.Wasm.CallTarget} {l : Nat}
    (leftAt : FirTalos.findImportTarget? m left = some l)
    (rightAt : FirTalos.findImportTarget? m right = some l) :
    left = right := by
  have slot : l < m.imports.size := by
    cases left with
    | runtime op =>
        obtain ⟨lt, _, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (by
          simpa [FirTalos.findImportTarget?] using leftAt)
        exact lt
    | declaration name =>
        obtain ⟨lt, _, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (by
          simpa [FirTalos.findImportTarget?] using leftAt)
        exact lt
  cases left with
  | runtime leftOp =>
      have leftMatch : m.imports[l].operation? == some leftOp := by
        obtain ⟨_, matched, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (by
          simpa [FirTalos.findImportTarget?] using leftAt)
        exact matched
      cases right with
      | runtime rightOp =>
          have rightMatch : m.imports[l].operation? == some rightOp := by
            obtain ⟨_, matched, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (by
              simpa [FirTalos.findImportTarget?] using rightAt)
            exact matched
          cases hKey : m.imports[l].key with
          | runtime actual =>
              have lEq : actual = leftOp := by
                apply Option.some.inj
                exact eq_of_beq (by simpa [Import.operation?, hKey] using leftMatch)
              have rEq : actual = rightOp := by
                apply Option.some.inj
                exact eq_of_beq (by simpa [Import.operation?, hKey] using rightMatch)
              have eq : leftOp = rightOp := lEq.symm.trans rEq
              cases eq
              rfl
          | external name => simp [Import.operation?, hKey] at leftMatch
      | declaration rightName =>
          have rightMatch : m.imports[l].declaration? == some rightName := by
            obtain ⟨_, matched, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (by
              simpa [FirTalos.findImportTarget?] using rightAt)
            exact matched
          cases hKey : m.imports[l].key with
          | runtime actual => simp [Import.declaration?, hKey] at rightMatch
          | external name => simp [Import.operation?, hKey] at leftMatch
  | declaration leftName =>
      have leftMatch : m.imports[l].declaration? == some leftName := by
        obtain ⟨_, matched, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (by
          simpa [FirTalos.findImportTarget?] using leftAt)
        exact matched
      cases right with
      | runtime rightOp =>
          have rightMatch : m.imports[l].operation? == some rightOp := by
            obtain ⟨_, matched, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (by
              simpa [FirTalos.findImportTarget?] using rightAt)
            exact matched
          cases hKey : m.imports[l].key with
          | runtime actual => simp [Import.declaration?, hKey] at leftMatch
          | external name => simp [Import.operation?, hKey] at rightMatch
      | declaration rightName =>
          have rightMatch : m.imports[l].declaration? == some rightName := by
            obtain ⟨_, matched, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (by
              simpa [FirTalos.findImportTarget?] using rightAt)
            exact matched
          cases hKey : m.imports[l].key with
          | runtime actual => simp [Import.declaration?, hKey] at leftMatch
          | external actual =>
              have lEq : actual = leftName := by
                apply Option.some.inj
                exact eq_of_beq (by simpa [Import.declaration?, hKey] using leftMatch)
              have rEq : actual = rightName := by
                apply Option.some.inj
                exact eq_of_beq (by simpa [Import.declaration?, hKey] using rightMatch)
              have eq : leftName = rightName := lEq.symm.trans rEq
              cases eq
              rfl

/-- If an import slot names an external declaration, every source target at
that slot is that declaration. -/
private theorem target_of_external_slot
    {m : Fir.Wasm.Module} {name : Name} {t : Fir.Wasm.CallTarget} {l : Nat}
    (external : FirTalos.findImportTarget? m (.declaration name) = some l)
    (target : FirTalos.callIndex? m t = some l) :
    t = .declaration name := by
  cases t with
  | runtime op =>
      have eq := same_import_target external (by simpa [FirTalos.callIndex?] using target)
      cases eq
  | declaration other =>
      simp only [FirTalos.callIndex?] at target
      cases h : FirTalos.findImportTarget? m (.declaration other) with
      | some index =>
          have indexEq : index = l := by simpa [h] using target
          subst index
          have eq := same_import_target external h
          cases eq
          rfl
      | none =>
          have index : FirTalos.findFunctionTarget? m other = some l := by simpa [h] using target
          have ge : m.imports.size ≤ l := by
            rw [FirTalos.findFunctionTarget?] at index
            obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp index
            omega
          have lt : l < m.imports.size := by
            obtain ⟨lt, _, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (by
              simpa [FirTalos.findImportTarget?] using external)
            exact lt
          omega

/-- A table row at an external import slot calls the helper named by that
external's singleton rewrite. -/
theorem compiled_prepared_external_call_hit_at
    {p : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact} {before : Fir.Wasm.Module}
    {code : FirTalos.Linker.Code}
    {ρ : Nat → Nat} {srcImp : Fir.Wasm.Import} {name : Name} {l j : Nat}
    {q : Wasm.Program} {targetName : Name}
    (compiled : Fir.Compiler.Contract.compileBinaryArtifact p entries = .ok art)
    (base : before.imports = (BinaryNames.prepare art.source).imports)
    (found : art.source.imports[l]? = some srcImp)
    (key : srcImp.key = .external name)
    (hit : (FirTalos.Linker.table before art.linked code ρ).code j l q)
    (single : code (.declaration name) = [.call (.declaration targetName)]) :
    ∃ i, q = [.call i] ∧ FirTalos.callIndex? art.linked (.declaration targetName) = some i := by
  obtain ⟨src, g, target, labels, _, _, _, targetAt, _, rowCode⟩ := hit
  have extAt : FirTalos.findImportTarget? before (.declaration name) = some l := by
    have preparedAt := compiled_prepared_external_import_index compiled found key
    unfold FirTalos.findImportTarget? at preparedAt ⊢
    rw [base]
    exact preparedAt
  cases target_of_external_slot extAt targetAt
  rw [single] at rowCode
  simp only [FirTalos.Linker.regl, FirTalos.Linker.reglOne] at rowCode
  obtain ⟨one, rest, callCode, restCode, resultEq⟩ := FirTalos.Linker.instructions_cons rowCode
  rw [FirTalos.instructions] at restCode
  cases restCode
  rw [FirTalos.instruction] at callCode
  split at callCode
  · next index indexAt =>
      cases callCode
      exact ⟨index, resultEq, indexAt⟩
  · cases callCode

/-- Backwards-compatible form at the ordinary prepared source module. -/
theorem compiled_prepared_external_call_hit
    {p : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact} {code : FirTalos.Linker.Code}
    {ρ : Nat → Nat} {srcImp : Fir.Wasm.Import} {name : Name} {l j : Nat}
    {q : Wasm.Program} {targetName : Name}
    (compiled : Fir.Compiler.Contract.compileBinaryArtifact p entries = .ok art)
    (found : art.source.imports[l]? = some srcImp)
    (key : srcImp.key = .external name)
    (hit : (FirTalos.Linker.table (BinaryNames.prepare art.source)
      art.linked code ρ).code j l q)
    (single : code (.declaration name) = [.call (.declaration targetName)]) :
    ∃ i, q = [.call i] ∧ FirTalos.callIndex? art.linked (.declaration targetName) = some i := by
  exact compiled_prepared_external_call_hit_at compiled rfl found key hit single

end FirTalos.Linking
