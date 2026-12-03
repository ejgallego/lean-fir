import FirBlueprint.Targets.UnifiedFragmentBodyAcceptance
import FirBlueprint.Targets.CoreFragmentAcceptance

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Contracts.CoreFragment (isCodeDecl)
open private validateModuleShapeWithIndex firstDuplicateIndexed? hashSetOfArray from Fir.Wasm.Validate
open private noDuplicate from FirBlueprint.Targets.NatFragmentAcceptance
open private FirBlueprint.Targets.CoreFragment.forIn_ok from FirBlueprint.Targets.CoreFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment

open private emitExternal from FirBlueprint.Targets.UnifiedFragmentAcceptance

private theorem externalRows {program : ImpureProgram} {entry : Name} (source : UnifiedProgram program entry)
    {exts : Array Fir.Wasm.Import} (emitted : program.decls.filterMapM emitExternal = .ok exts) :
    List.Forall₂ (fun d i => externalImport d = .ok i)
      (program.decls.toList.filter (fun d => !isCodeDecl d)) exts.toList := by
  have go (ds : List (LCNF.Decl .impure)) (members : ∀ d ∈ ds, d ∈ program.decls.toList) :
      ∃ imps, ds.filterMapM emitExternal = .ok imps ∧ List.Forall₂ (fun d i => externalImport d = .ok i)
        (ds.filter fun d => !isCodeDecl d) imps := by
    induction ds with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons d ds ih =>
      obtain ⟨imps, tail, rows⟩ := ih (fun x h => members x (.tail _ h))
      cases val : d.value with
      | code =>
        exact ⟨imps, by simpa [List.filterMapM_cons, emitExternal, val, Bind.bind, Except.bind,
          pure, Except.pure] using tail, by simpa [isCodeDecl, val] using rows⟩
      | extern =>
        obtain ⟨_, imp, _, lowered, _, _⟩ := unifiedExternalImport source (members d (.head _)) val
        exact ⟨imp :: imps, by simp [List.filterMapM_cons, emitExternal, val, lowered, tail,
          Bind.bind, Except.bind, pure, Except.pure],
          by simp only [List.filter_cons, isCodeDecl, val, Bool.not_false, ↓reduceIte]; exact .cons lowered rows⟩
  obtain ⟨imps, compiled, rows⟩ := go program.decls.toList (fun _ h => h)
  rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray, compiled] at emitted
  cases emitted
  simpa using rows

private theorem importPresentation {d i} (row : externalImport d = .ok i) :
    (i.moduleName, i.itemName) = ("lean.extern", d.name.toString) := by
  have sig := (externalImport_metadata row).2.2
  unfold externalImport at row
  simp only [sig, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at row
  exact congrArg (fun x : Fir.Wasm.Import => (x.moduleName, x.itemName)) row.symm

private theorem externalColumns {ds is}
    (rows : List.Forall₂ (fun d i => externalImport d = .ok i) ds is) :
    is.map (·.key) = (ds.map (·.name)).map ImportKey.external ∧
    is.map (fun i => (i.moduleName, i.itemName)) = (ds.map (·.name.toString)).map (fun n => ("lean.extern", n)) ∧
    is.filterMap (·.declaration?) = ds.map (·.name) ∧
    ∀ offset, validateImportPrefix.go is offset = .ok () := by
  induction rows with
  | nil => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | cons row _ ih =>
    obtain ⟨key, metadata, sig⟩ := externalImport_metadata row
    obtain ⟨ks, ns, decls, valid⟩ := ih
    refine ⟨by simp [key, ks], by simp [importPresentation row, ns],
      by simp only [List.filterMap_cons, List.map_cons, decls]; simp [Import.declaration?, key], ?_⟩
    intro offset
    simp [validateImportPrefix.go, key, metadata, sig, valid]

/-- The suffix after the last underscore recovers the first-use ordinal for
every runtime operation, including stems which themselves contain underscores. -/
private theorem importOrdinal (stem : String) (index : Nat) :
    ((stem ++ "_" ++ toString index).toList.reverse.takeWhile Char.isDigit).reverse = index.repr.toList := by
  have digits : ∀ c ∈ index.repr.toList.reverse, c.isDigit = true := by
    intro c h
    apply Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide)
    simpa using h
  simp only [String.toList_append, Nat.toString_eq_repr, List.reverse_append]
  rw [List.takeWhile_append_of_pos digits]
  simp

private theorem runtimeNames (ops : Array RuntimeOp) :
    ((ops.mapIdx runtimeImport).toList.map (fun imp => (imp.moduleName, imp.itemName))).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj same
  have hi' : i < ops.size := by simpa using hi
  have hj' : j < ops.size := by simpa using hj
  have eq : (runtimeImport i ops[i]).itemName = (runtimeImport j ops[j]).itemName := by
    simpa only [List.getElem_map, Array.getElem_toList, Array.getElem_mapIdx] using congrArg Prod.snd same
  have parsed := congrArg (fun s : String => (s.toList.reverse.takeWhile Char.isDigit).reverse) eq
  change ((ops[i].stem ++ "_" ++ toString i).toList.reverse.takeWhile Char.isDigit).reverse =
    ((ops[j].stem ++ "_" ++ toString j).toList.reverse.takeWhile Char.isDigit).reverse at parsed
  simpa only [importOrdinal, String.toList_inj, Nat.repr_inj] using parsed

private theorem validOperations (ops : List RuntimeOp) (good : ∀ op ∈ ops, RuntimeImportReady op)
    (start : Nat) : validateOperations ops start = .ok () := by
  induction ops generalizing start with
  | nil => rfl
  | cons op rest ih =>
    have h := good op (.head _)
    simp [validateOperations, h.wellFormed, h.ordinary, ih (fun x hx => good x (.tail _ hx))]

private theorem validPrefix (ops : List RuntimeOp) (exts : List Fir.Wasm.Import)
    (valid : ∀ offset, validateImportPrefix.go exts offset = .ok ()) (start offset : Nat) :
    let rows := (ops.zipIdx start).map fun (op,i) => runtimeImport i op
    validateImportPrefix rows (rows ++ exts) offset = .ok () := by
  induction ops generalizing start offset with
  | nil => exact valid offset
  | cons op rest ih =>
    have selfEq : (runtimeImport start op == runtimeImport start op) = true := by
      let row := runtimeImport start op
      change ((row.key == row.key) && ((row.moduleName == row.moduleName) &&
        ((row.itemName == row.itemName) && ((row.signature == row.signature) &&
          ((none : Option ExternalTypes) == none))))) = true
      simp
    simp only [List.zipIdx_cons, List.map_cons, List.cons_append, validateImportPrefix, selfEq, ↓reduceIte]
    exact ih _ _

theorem UnifiedModule.validateShape {program entry symbolic} (mod : UnifiedModule program symbolic)
    (source : UnifiedProgram program entry) : validateModuleShape symbolic = .ok () := by
  obtain ⟨exts, emitted, shape⟩ := mod.shape
  let ops := symbolic.runtimeOperations
  let fns := symbolic.functions
  let code := program.decls.toList.filter isCodeDecl
  let externs := program.decls.toList.filter (fun d => !isCodeDecl d)
  let prefixRows := ops.mapIdx runtimeImport
  have imports : symbolic.imports = prefixRows ++ exts := by
    have h := congrArg Fir.Wasm.Module.imports shape
    have opsEq := congrArg Fir.Wasm.Module.runtimeOperations shape
    change symbolic.imports = symbolic.runtimeOperations.mapIdx runtimeImport ++ exts
    rw [opsEq]
    exact h
  have exportEq : symbolic.exports = fns.map Function.name := congrArg Fir.Wasm.Module.exports shape
  have fnNames : (fns.map Function.name).toList = code.map (·.name) := by simpa [code, fns] using mod.names
  have ⟨keys, namesEq, decls, extValid⟩ := externalColumns (externalRows source emitted)
  have nodup : (program.decls.toList.map (·.name)).Nodup := by
    simpa only [List.nodup_iff_pairwise_ne, List.pairwise_map, Fir.LeanIR.Program.NamesUnique] using source.namesUnique
  have allNames : ((externs.map (·.name)) ++ code.map (·.name)).Nodup := by
    have perm := ((List.filter_append_perm isCodeDecl program.decls.toList).map (·.name))
    simpa only [List.map_append, List.nodup_append_comm] using perm.nodup_iff.mpr nodup
  have fnDup := noDuplicate (fns.map Function.name) (fnNames ▸ (List.nodup_append.mp allNames).2.1)
  have extKeys := (List.nodup_append.mp allNames).1.map (f := ImportKey.external) (fun _ _ h => ImportKey.external.inj h)
  have rtKeys := mod.operationsUnique.map (f := ImportKey.runtime) (fun _ _ h => ImportKey.runtime.inj h)
  have keyColumn : (prefixRows.map (·.key)).toList = ops.toList.map ImportKey.runtime := by
    apply List.ext_getElem <;> simp [prefixRows, runtimeImport]
  have keyDup := noDuplicate (symbolic.imports.map (·.key)) (by
    rw [imports, Array.map_append, Array.toList_append, keyColumn, Array.toList_map, keys, List.nodup_append]
    refine ⟨rtKeys, extKeys, ?_⟩
    rintro a ma b mb eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ma
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mb
    contradiction)
  have extNames := (unifiedExternalNamesUnique source).map (f := fun n => ("lean.extern", n))
    (fun _ _ h => congrArg Prod.snd h)
  have rtNames := runtimeNames ops
  have importDup := noDuplicate (symbolic.imports.map fun i => (i.moduleName, i.itemName)) (by
    rw [imports, Array.map_append, Array.toList_append, Array.toList_map, Array.toList_map, namesEq, List.nodup_append]
    refine ⟨rtNames, extNames, ?_⟩
    intro a ma b mb eq
    obtain ⟨row, mem, rfl⟩ := List.mem_map.mp ma
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mb
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
    simp [prefixRows, runtimeImport] at eq)
  have rtDecls : prefixRows.toList.filterMap (·.declaration?) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro n h
    obtain ⟨i, hi, sel⟩ := List.mem_filterMap.mp h
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hi)
    simp [prefixRows, runtimeImport, Import.declaration?] at sel
  have declDup := noDuplicate (symbolic.imports.filterMap (·.declaration?) ++ fns.map Function.name) (by
    simpa only [imports, Array.toList_append, Array.toList_filterMap, List.filterMap_append, rtDecls,
      List.nil_append, decls, fnNames] using allNames)
  have prefixOrder : prefixRows.toList = ops.toList.zipIdx.map (fun (op,i) => runtimeImport i op) := by
    apply List.ext_getElem <;> simp [prefixRows, List.getElem_zipIdx]
  have prefixOk : validateImportPrefix prefixRows.toList symbolic.imports.toList 0 = .ok () := by
    rw [imports, Array.toList_append, prefixOrder]
    exact validPrefix _ _ extValid 0 0
  have opChecks := validOperations ops.toList (fun o h => mod.operations o (Array.mem_toList_iff.mp h)) 0
  have ordered := congrArg Fir.Wasm.Module.runtimeOperations shape
  have dispatch := congrArg Fir.Wasm.Module.closureDispatch shape
  have descriptors := congrArg Fir.Wasm.Module.closureDescriptors shape
  have mem := congrArg Fir.Wasm.Module.memory shape
  have seg := congrArg Fir.Wasm.Module.dataSegments shape
  have globals := congrArg Fir.Wasm.Module.globals shape
  have init := congrArg Fir.Wasm.Module.initializers shape
  simp only [unifiedSymbolicModule] at ordered dispatch descriptors mem seg globals init
  have own (name : Name) (h : name ∈ fns.map Function.name) : (hashSetOfArray (fns.map Function.name)).contains name = true := by
    unfold hashSetOfArray
    rw [← Array.foldl_toList]
    have go (xs : List Name) (seen : Std.HashSet Name) (found : name ∈ xs ∨ seen.contains name = true) :
        (xs.foldl (fun s n => s.insert n) seen).contains name = true := by
      induction xs generalizing seen with
      | nil => simpa using found
      | cons hd tl ih =>
        apply ih
        rcases found with h | h
        · rcases List.mem_cons.mp h with rfl | m
          · exact Or.inr (by simp)
          · exact Or.inl m
        · exact Or.inr (by simp [Std.HashSet.contains_insert, h])
    exact go _ _ (Or.inl (Array.mem_toList_iff.mpr h))
  dsimp only [ops, prefixRows, fns] at fnDup declDup prefixOk opChecks exportEq own
  simp only [validateModuleShape, validateModuleShapeWithIndex, dispatch, descriptors, mem, seg, globals, init,
    exportEq, fnDup, declDup, keyDup, importDup, show (symbolic.runtimeOperations == collectRuntimeOps symbolic.functions) = true from ordered ▸ BEq.rfl,
    opChecks, prefixOk, show firstDuplicateIndexed? (#[] : Array Name) = none from rfl,
    show firstDuplicateIndexed? (#[] : Array (Array AbiKind)) = none from rfl, Option.isSome_none,
    Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern (forIn symbolic.runtimeOperations PUnit.unit _ : Except SymbolicError PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      rw [← Array.forIn_toList]
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro op hop
      have valid := mod.operations op (Array.mem_toList_iff.mp hop)
      simp only [valid.noTarget, valid.noDescriptor]
  simp only []
  conv_lhs =>
    pattern (forIn (symbolic.functions.map Function.name) PUnit.unit _ : Except SymbolicError PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      rw [← Array.forIn_toList]
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro n hn
      exact ite_eq_left (own n (Array.mem_toList_iff.mp hn))
  rfl

end FirBlueprint.Targets.UnifiedFragment
