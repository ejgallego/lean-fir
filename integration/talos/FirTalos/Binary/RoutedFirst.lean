module

public import FirTalos.Binary.BinaryNamesValid
public import FirTalos.Binary.CompiledAbi

/-!
# The source definition is the first matching prepared row

The binary-name preparation pass keeps function order and result types. A
routed installation extends that prepared table only by a suffix, so a
source definition remains the first row with its binary name.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.RoutedOps

open Lean Fir.Wasm Fir.Wasm.Emit
open Fir.Wasm.Emit.BinaryNames

private theorem nodup_index_eq {α : Type} {xs : List α} (nodup : xs.Nodup)
    {i j : Nat} (iLt : i < xs.length) (jLt : j < xs.length)
    (same : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => simp at iLt
  | cons head tail ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have jLt' : j < tail.length := by simpa using jLt
        have same' : head = tail[j] := by simpa using same
        exact False.elim ((List.nodup_cons.mp nodup).1
          (same'.symm ▸ List.getElem_mem jLt'))
    | succ i =>
      cases j with
      | zero =>
        have iLt' : i < tail.length := by simpa using iLt
        have same' : tail[i] = head := by simpa using same
        exact False.elim ((List.nodup_cons.mp nodup).1
          (same' ▸ List.getElem_mem iLt'))
      | succ j =>
        have iLt' : i < tail.length := by simpa using iLt
        have jLt' : j < tail.length := by simpa using jLt
        have same' : tail[i] = tail[j] := by simpa using same
        have indices := ih (List.nodup_cons.mp nodup).2 iLt' jLt' same'
        omega

/-- An installed module whose function table has a prepared prefix preserves
the source function's first binary-name row and result type. -/
theorem first_prepared {m n : Fir.Wasm.Module} {extra : List Fir.Wasm.Function}
    {f : Fir.Wasm.Function}
    (valid : validateModule m = .ok ())
    (rows : n.functions.toList = (BinaryNames.prepare m).functions.toList ++ extra)
    (member : f ∈ m.functions) :
    ∃ i g, n.functions.findIdx? (·.name == Fir.Wasm.Symbol.binaryName f.name) = some i ∧
      n.functions[i]? = some g ∧ g.results = f.results := by
  have sourceNamesNodup : (m.functions.toList.map Fir.Wasm.Function.name).Nodup := by
    have unique := (FirTalos.Renaming.valid_names valid).2.1
    have definedUnique := (List.nodup_append.mp unique).2.1
    simpa [FirTalos.Renaming.defined] using definedUnique
  have preparedNamesNodup :
      ((BinaryNames.prepare m).functions.toList.map Fir.Wasm.Function.name).Nodup := by
    rw [BinaryNames.prepare_definitions]
    exact FirTalos.Renaming.nodup_map sourceNamesNodup
      (fun a _ b _ same => FirTalos.Renaming.binaryName_injective same)
  obtain ⟨sourceIndex, sourceIndexLt, sourceAt⟩ := Array.mem_iff_getElem.mp member
  have sourceAt? : m.functions[sourceIndex]? = some f := by
    simpa [sourceAt] using (Array.getElem?_eq_getElem sourceIndexLt)
  obtain ⟨g, preparedAt, preparedName, _, results⟩ :=
    FirTalos.Binary.CompiledAbi.prepare_at sourceAt?
  have preparedIndexLt : sourceIndex < (BinaryNames.prepare m).functions.size :=
    (Array.getElem?_eq_some_iff.mp preparedAt).1
  have preparedAtList : (BinaryNames.prepare m).functions.toList[sourceIndex]? = some g := by
    simpa using preparedAt
  have installedAtList : n.functions.toList[sourceIndex]? = some g := by
    rw [rows, List.getElem?_append_left (by simpa using preparedIndexLt)]
    exact preparedAtList
  have installedAt : n.functions[sourceIndex]? = some g := by simpa using installedAtList
  obtain ⟨installedIndexLt, installedValue⟩ := Array.getElem?_eq_some_iff.mp installedAt
  have lookup :
      n.functions.findIdx? (·.name == Fir.Wasm.Symbol.binaryName f.name) = some sourceIndex := by
    apply (Array.findIdx?_eq_some_iff_getElem).2
    refine ⟨installedIndexLt, ?_, ?_⟩
    · simp [installedValue, preparedName]
    · intro prior priorLt priorMatch
      have priorPreparedLt : prior < (BinaryNames.prepare m).functions.size := by
        omega
      have priorPreparedAt : (BinaryNames.prepare m).functions[prior]? =
          some (BinaryNames.prepare m).functions[prior] :=
        Array.getElem?_eq_getElem priorPreparedLt
      have priorAtList : n.functions.toList[prior]? =
          (BinaryNames.prepare m).functions.toList[prior]? := by
        rw [rows, List.getElem?_append_left (by simpa using priorPreparedLt)]
      have priorInstalledAt : n.functions[prior]? = some (BinaryNames.prepare m).functions[prior] := by
        rw [← Array.getElem?_toList, priorAtList]
        simp
      have priorInstalledLt := (Array.getElem?_eq_some_iff.mp priorInstalledAt).1
      have priorInstalledValue : n.functions[prior] = (BinaryNames.prepare m).functions[prior] :=
        Option.some.inj (by rw [← Array.getElem?_eq_getElem priorInstalledLt]; exact priorInstalledAt)
      have priorName : (BinaryNames.prepare m).functions[prior].name =
          Fir.Wasm.Symbol.binaryName f.name := by
        have same : n.functions[prior].name = Fir.Wasm.Symbol.binaryName f.name :=
          beq_iff_eq.mp priorMatch
        simpa [priorInstalledValue] using same
      have priorNameAt :
          ((BinaryNames.prepare m).functions.toList.map Fir.Wasm.Function.name)[prior]? =
            some (Fir.Wasm.Symbol.binaryName f.name) := by
        rw [List.getElem?_map]
        have atList : (BinaryNames.prepare m).functions.toList[prior]? =
            some (BinaryNames.prepare m).functions[prior] := by
          simp
        rw [atList]
        simp [priorName]
      have preparedNameAt :
          ((BinaryNames.prepare m).functions.toList.map Fir.Wasm.Function.name)[sourceIndex]? =
            some (Fir.Wasm.Symbol.binaryName f.name) := by
        rw [List.getElem?_map, preparedAtList]
        simp [preparedName]
      have priorNamesLt : prior <
          ((BinaryNames.prepare m).functions.toList.map Fir.Wasm.Function.name).length := by
        simpa using priorPreparedLt
      have preparedNamesLt : sourceIndex <
          ((BinaryNames.prepare m).functions.toList.map Fir.Wasm.Function.name).length := by
        simpa using preparedIndexLt
      have priorNameValue := (List.getElem?_eq_some_iff.mp priorNameAt).2
      have preparedNameValue := (List.getElem?_eq_some_iff.mp preparedNameAt).2
      have sameIndex := nodup_index_eq preparedNamesNodup priorNamesLt preparedNamesLt
        (priorNameValue.trans preparedNameValue.symm)
      omega
  exact ⟨sourceIndex, g, lookup, installedAt, results⟩

end FirTalos.RoutedOps
