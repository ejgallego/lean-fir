import FirBlueprint.Targets.CoreFragmentLowering
import FirBlueprint.Targets.NatFragmentAcceptance

/-! Universal symbolic validation, Talos adaptation, and host resolution for Tier 2. -/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (paramIds)
open FirBlueprint.Contracts.CoreFragment
open private firstDuplicateIndexed? hashSetOfArray insertDeclarationCall
  validateModuleShapeWithIndex validateLazyCacheInitializers validateFunctionWithIndex
  checkBinaryPhysical representativeKind from Fir.Wasm.Validate
open private resolveImports from FirTalos.ConcreteResolver
open private noDuplicate foldRuntimeIndex foldLocalIndex importKeysNodup from FirBlueprint.Targets.NatFragmentAcceptance
open private callTarget arrayForM_ok objectKindFacts from FirBlueprint.Targets.CoreFragmentLowering

namespace FirBlueprint.Targets.CoreFragment

open NatFragment (additionImport objectRows)

variable {program : ImpureProgram} {entryName : Name} {symbolic : Fir.Wasm.Module}

private theorem coreNamesNodup (source : CoreProgram program entryName) :
    (program.decls.toList.map (·.name)).Nodup := by
  simpa only [List.nodup_iff_pairwise_ne, List.pairwise_map, Fir.LeanIR.Program.NamesUnique] using source.namesUnique

private theorem sameDeclaration (source : CoreProgram program entryName)
    {left right : LCNF.Decl .impure} (leftMem : left ∈ program.decls.toList)
    (rightMem : right ∈ program.decls.toList) (nameEq : left.name = right.name) : left = right := by
  have go (decls : List (LCNF.Decl .impure)) (unique : (decls.map (·.name)).Nodup)
      (leftMem : left ∈ decls) (rightMem : right ∈ decls) : left = right := by
    induction decls with
    | nil => simp at leftMem
    | cons h t ih =>
      rw [List.map_cons, List.nodup_cons] at unique
      rcases List.mem_cons.mp leftMem with rfl | l <;> rcases List.mem_cons.mp rightMem with rfl | r
      · rfl
      · exact False.elim (unique.1 (List.mem_map.mpr ⟨right, r, nameEq.symm⟩))
      · exact False.elim (unique.1 (List.mem_map.mpr ⟨left, l, nameEq⟩))
      · exact ih unique.2 l r
  exact go _ (coreNamesNodup source) leftMem rightMem

private theorem externalName (source : CoreProgram program entryName) {d : LCNF.Decl .impure}
    (member : d ∈ program.decls.toList) (ext : isCodeDecl d = false) :
    d.name = ``Nat.add ∧ d.params.size = 2 := by
  cases val : d.value with
  | code _ => simp [isCodeDecl, val] at ext
  | extern _ => simpa only [val] using (source.declarations d member).2.2

private theorem externalRows (source : CoreProgram program entryName) :
    coreExternalImports program = #[] ∨ coreExternalImports program = #[additionImport] := by
  let ds := program.decls.toList.filter (fun d => !isCodeDecl d)
  have names : ∀ d ∈ ds, (d : LCNF.Decl .impure).name = ``Nat.add := by
    intro d mem
    simp only [ds, List.mem_filter] at mem
    exact (externalName source mem.1 (by simpa using mem.2)).1
  have nodup : (ds.map (·.name)).Nodup :=
    ((List.filter_sublist ..).map _).nodup (coreNamesNodup source)
  have entries : (coreExternalImports program).toList = ds.map (fun _ => additionImport) := by
    simp [coreExternalImports, ds]
  cases eq : ds with
  | nil => exact Or.inl (Array.toList_inj.mp (by simpa [eq] using entries))
  | cons d rest =>
    cases rest with
    | nil => exact Or.inr (Array.toList_inj.mp (by simpa [eq] using entries))
    | cons e rest =>
      rw [eq, List.map_cons, List.nodup_cons] at nodup
      have dName := names d (by simp [eq])
      have eName := names e (by simp [eq])
      exact False.elim (nodup.1 (by simp [dName, eName]))

private theorem layoutImports (profile : CoreModule program symbolic) :
    symbolic.imports = symbolic.runtimeOperations.mapIdx runtimeImport ++ coreExternalImports program := by
  have ops := congrArg Fir.Wasm.Module.runtimeOperations profile.shape
  have imports := congrArg Fir.Wasm.Module.imports profile.shape
  rw [ops]
  exact imports

private theorem layoutExports (profile : CoreModule program symbolic) :
    symbolic.exports = symbolic.functions.map (·.name) :=
  congrArg Fir.Wasm.Module.exports profile.shape

private theorem importedRuntime (profile : CoreModule program symbolic) {op : RuntimeOp}
    (member : op ∈ symbolic.runtimeOperations) :
    ∃ i, symbolic.imports[i]? = some (runtimeImport i op) := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  refine ⟨i, ?_⟩
  simp [layoutImports profile, Array.getElem?_append_left, hi]

private theorem runtimeKeyMember {ops : Array RuntimeOp} {row : Fir.Wasm.Import}
    (member : row ∈ ops.mapIdx runtimeImport) : ∃ (i : Nat) (hi : i < ops.size), row = runtimeImport i ops[i] := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  exact ⟨i, by simpa using hi, by simp⟩

private theorem runtimeImportName (a b : RuntimeOp) (ha : CoreRuntimeOp a) (hb : CoreRuntimeOp b)
    {i j : Nat} (name : (runtimeImport i a).itemName = (runtimeImport j b).itemName) : i = j := by
  cases ha <;> cases hb <;>
    first
    | simpa [runtimeImport, RuntimeOp.stem, String.append_assoc, Nat.toString_eq_repr, Nat.repr_inj] using name
    | have firstChar := congrArg (fun s : String => s.toList.head?) name
      simp [runtimeImport, RuntimeOp.stem, String.toList_append, toString] at firstChar

private theorem runtimeNamesNodup (ops : Array RuntimeOp) (valid : ∀ op ∈ ops, CoreRuntimeOp op) :
    ((ops.mapIdx runtimeImport).toList.map (fun imp => (imp.moduleName, imp.itemName))).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj same
  have hi' : i < ops.size := by simpa using hi
  have hj' : j < ops.size := by simpa using hj
  apply runtimeImportName ops[i] ops[j] (valid _ (Array.getElem_mem hi')) (valid _ (Array.getElem_mem hj'))
  simpa only [List.getElem_map, Array.getElem_toList, Array.getElem_mapIdx] using congrArg Prod.snd same

private theorem shapeDeclNames (source : CoreProgram program entryName) (profile : CoreModule program symbolic) :
    ((symbolic.imports.filterMap (·.declaration?)) ++ symbolic.functions.map (·.name)).toList.Nodup := by
  have names : (coreExternalImports program).toList.filterMap (·.declaration?) =
      (program.decls.toList.filter (fun d => !isCodeDecl d)).map (·.name) := by
    simp only [coreExternalImports, Array.toList_map, Array.toList_filter,
      List.filterMap_map, Function.comp_def]
    rw [← List.filterMap_eq_map']
    apply List.filterMap_congr rfl
    intro d member
    have ext := List.mem_filter.mp member
    rw [(externalName source ext.1 (by simpa using ext.2)).1]
    rfl
  have runtime : (symbolic.runtimeOperations.mapIdx runtimeImport).toList.filterMap (·.declaration?) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro imp member
    obtain ⟨i, _, rfl⟩ := runtimeKeyMember (Array.mem_toList_iff.mp member)
    rfl
  simp only [layoutImports profile, Array.toList_append, Array.toList_filterMap,
    List.filterMap_append, Array.toList_map, runtime, List.nil_append, names, profile.names]
  rw [List.nodup_append]
  have unique := coreNamesNodup source
  refine ⟨((List.filter_sublist ..).map _).nodup unique, ((List.filter_sublist ..).map _).nodup unique, ?_⟩
  intro x hx y hy eq
  obtain ⟨d, md, dx⟩ := List.mem_map.mp hx
  obtain ⟨e, me, ey⟩ := List.mem_map.mp hy
  have head := List.mem_filter.mp md
  have tail := List.mem_filter.mp me
  have same := sameDeclaration source head.1 tail.1 (dx.trans (eq.trans ey.symm))
  simp [same, tail.2] at head

private theorem checkedImportPrefix (ops : List RuntimeOp) (exts : List Fir.Wasm.Import)
    (external : exts = [] ∨ exts = [additionImport]) (start offset : Nat) :
    let rows := (ops.zipIdx start).map fun (op, i) => runtimeImport i op
    validateImportPrefix rows (rows ++ exts) offset = .ok () := by
  induction ops generalizing start offset with
  | nil => rcases external with rfl | rfl <;> rfl
  | cons op rest ih =>
    have reflexive : (runtimeImport start op == runtimeImport start op) = true := by
      let row := runtimeImport start op
      change ((row.key == row.key) && ((row.moduleName == row.moduleName) &&
        ((row.itemName == row.itemName) && ((row.signature == row.signature) &&
          ((none : Option ExternalTypes) == none))))) = true
      simp
    simp only [List.zipIdx_cons, List.map_cons, List.cons_append, validateImportPrefix,
      reflexive, ↓reduceIte]
    exact ih _ _

private theorem validateCoreOperations (ops : List RuntimeOp) (typed : ∀ op ∈ ops, CoreRuntimeOp op)
    (offset : Nat) : validateOperations ops offset = .ok () := by
  induction ops generalizing offset with
  | nil => rfl
  | cons op rest ih =>
    have noClosure : op.isClosure = false := by cases typed op (by simp) <;> rfl
    simp only [validateOperations, (typed op (by simp)).wellFormed, noClosure,
      Bool.false_eq_true, ↓reduceIte]
    exact ih (fun op mem => typed op (List.mem_cons_of_mem _ mem)) _

private theorem forIn_ok {α β ε : Type} (xs : List α) (init : β)
    (step : α → β → Except ε (ForInStep β))
    (ok : ∀ a ∈ xs, step a init = .ok (.yield init)) : forIn xs init step = .ok init := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.forIn_cons, ok hd (by simp), Bind.bind, Except.bind]
    exact ih fun a mem => ok a (List.mem_cons_of_mem _ mem)

private theorem coreShape (source : CoreProgram program entryName) (profile : CoreModule program symbolic) :
    validateModuleShapeWithIndex symbolic.checkIndex symbolic = .ok () := by
  let ops := symbolic.runtimeOperations
  let funcs := symbolic.functions
  have ext := externalRows source
  have keys : (symbolic.imports.map (·.key)).toList.Nodup := by
    rw [layoutImports profile]
    rcases ext with ext | ext
    · rw [ext, Array.append_empty]
      have extended := importKeysNodup ops profile.operationsUnique
      simpa only [Array.map_append, Array.toList_append, List.nodup_append] using
        (List.nodup_append.mp (by simpa only [Array.map_append, Array.toList_append] using extended)).1
    · rw [ext]
      exact importKeysNodup ops profile.operationsUnique
  have names : (symbolic.imports.map (fun imp => (imp.moduleName, imp.itemName))).toList.Nodup := by
    rw [layoutImports profile]
    rcases ext with ext | ext
    · rw [ext, Array.append_empty, Array.toList_map]
      exact runtimeNamesNodup ops profile.operations
    · rw [ext]
      simp only [Array.map_append, Array.toList_append, Array.toList_map, List.nodup_append]
      refine ⟨runtimeNamesNodup ops profile.operations, by simp, ?_⟩
      intro name member other otherMem eq
      obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp member
      obtain ⟨i, _, rfl⟩ := runtimeKeyMember (Array.mem_toList_iff.mp rowMem)
      have extName : other = (additionImport.moduleName, additionImport.itemName) := by simpa using otherMem
      have impossible : "fir" = "lean.extern" := congrArg Prod.fst (eq.trans extName)
      exact (by decide : "fir" ≠ "lean.extern") impossible
  have functionsUnique : (funcs.map Function.name).toList.Nodup := by
    rw [Array.toList_map, profile.names]
    exact ((List.filter_sublist ..).map _).nodup (coreNamesNodup source)
  have moduleDecls := noDuplicate _ (shapeDeclNames source profile)
  have importsUnique := noDuplicate _ keys
  have importNames := noDuplicate _ names
  have fnUnique := noDuplicate _ functionsUnique
  have prefixCheck : validateImportPrefix (ops.mapIdx runtimeImport).toList symbolic.imports.toList 0 = .ok () := by
    have eq : (ops.mapIdx runtimeImport).toList =
        ops.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
      apply List.ext_getElem <;> simp [List.getElem_zipIdx]
    rw [layoutImports profile, Array.toList_append, eq]
    exact checkedImportPrefix _ _ (ext.imp (congrArg Array.toList) (congrArg Array.toList)) 0 0
  have opChecks := validateCoreOperations ops.toList (fun op mem => profile.operations op (Array.mem_toList_iff.mp mem)) 0
  have collected : symbolic.runtimeOperations = collectRuntimeOps symbolic.functions :=
    congrArg Fir.Wasm.Module.runtimeOperations profile.shape
  have dispatch : symbolic.closureDispatch = #[] := congrArg Fir.Wasm.Module.closureDispatch profile.shape
  have descriptors : symbolic.closureDescriptors = #[] := congrArg Fir.Wasm.Module.closureDescriptors profile.shape
  have memory : symbolic.memory = none := congrArg Fir.Wasm.Module.memory profile.shape
  have segments : symbolic.dataSegments = #[] := congrArg Fir.Wasm.Module.dataSegments profile.shape
  have globals : symbolic.globals = #[] := congrArg Fir.Wasm.Module.globals profile.shape
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers profile.shape
  have ownExports : ∀ name ∈ funcs.map Function.name, (hashSetOfArray (funcs.map Function.name)).contains name = true := by
    intro name mem
    unfold hashSetOfArray
    rw [← Array.foldl_toList]
    have go (xs : List Name) (seen : Std.HashSet Name)
        (found : name ∈ xs ∨ seen.contains name = true) :
        (xs.foldl (fun seen name => seen.insert name) seen).contains name = true := by
      induction xs generalizing seen with
      | nil => simpa using found
      | cons hd tail ih =>
        apply ih
        rcases found with member | present
        · rcases List.mem_cons.mp member with rfl | tailMember
          · exact Or.inr (by simp)
          · exact Or.inl tailMember
        · exact Or.inr (by simp [Std.HashSet.contains_insert, present])
    exact go _ _ (Or.inl (Array.mem_toList_iff.mpr mem))
  have ordered : (symbolic.runtimeOperations == collectRuntimeOps symbolic.functions) = true := by rw [← collected]; simp
  dsimp only [ops, funcs] at fnUnique opChecks prefixCheck
  simp only [validateModuleShapeWithIndex, dispatch, descriptors, memory, segments, globals, init,
    layoutExports profile, fnUnique, moduleDecls, importsUnique, importNames, ordered, opChecks, prefixCheck,
    show firstDuplicateIndexed? (#[] : Array Name) = none from rfl,
    show firstDuplicateIndexed? (#[] : Array (Array AbiKind)) = none from rfl,
    Option.isSome_none, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern (forIn symbolic.runtimeOperations PUnit.unit _ : Except SymbolicError PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      rw [← Array.forIn_toList]
      apply forIn_ok
      intro op mem
      have valid := profile.operations op (Array.mem_toList_iff.mp mem)
      simp only [valid.noClosureTarget, valid.noClosureDescriptor]
  simp only []
  conv_lhs =>
    pattern (forIn (symbolic.functions.map Function.name) PUnit.unit _ : Except SymbolicError PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      rw [← Array.forIn_toList]
      apply forIn_ok
      intro name mem
      have known := ownExports name (Array.mem_toList_iff.mp mem)
      exact ite_eq_left known
  rfl

private theorem foldNamedIndex {α : Type} (rows : List α) (entry : α → Option (Name × Signature))
    (seed : Std.HashMap Name Signature) (name : Name) :
    (rows.foldl (fun map row => match entry row with
      | some (n, sig) => insertDeclarationCall map n sig
      | none => map) seed)[name]? =
      seed[name]?.or (rows.findSome? fun row => (entry row).bind fun (n, sig) =>
        if n == name then some sig else none) := by
  induction rows generalizing seed with
  | nil => simp
  | cons row rest ih =>
    simp only [List.foldl_cons, List.findSome?_cons]
    rw [ih]
    cases eq : entry row with
    | none => simp
    | some row =>
      obtain ⟨n, sig⟩ := row
      simp only [Option.bind_some]
      by_cases same : n = name
      · subst n
        cases found : seed[name]? <;>
          simp [insertDeclarationCall, Std.HashMap.contains_eq_isSome_getElem?, found]
      · by_cases present : seed.contains n <;>
          simp [insertDeclarationCall, present, Std.HashMap.getElem?_insert, same]

private theorem indexDeclarationLookup (module : Fir.Wasm.Module) (name : Name) :
    module.checkIndex.callSignature? (.declaration name) = module.callSignature? (.declaration name) := by
  have table := foldNamedIndex module.functions.toList (fun fn => some (fn.name, fn.signature))
  have imports := foldNamedIndex module.imports.toList (fun row => row.declaration?.map (·, row.signature))
  simp only [Module.checkIndex, CheckIndex.callSignature?, Std.HashMap.get?_eq_getElem?, ← Array.foldl_toList]
  have same : (fun calls (row : Fir.Wasm.Import) => match row.declaration? with
      | some name => insertDeclarationCall calls name row.signature
      | none => calls) = (fun calls (row : Fir.Wasm.Import) => match row.declaration?.map (·, row.signature) with
      | some (name, signature) => insertDeclarationCall calls name signature
      | none => calls) := by
    funext calls row
    cases row.declaration? <;> rfl
  rw [table]
  erw [same, imports]
  simp only [Std.HashMap.getElem?_emptyWithCapacity, Option.none_or]
  have imp : (module.imports.findSome? fun row => (row.declaration?.map (·, row.signature)).bind
      (fun (n, sig) => if n == name then some sig else none)) =
      (module.imports.find? (·.declaration? == some name)).map (·.signature) := by
    rw [Array.find?_eq_findSome?_guard, Array.map_findSome?]
    apply congrArg (fun f => module.imports.findSome? f)
    funext row
    cases val : row.declaration? <;> simp [val, Option.guard]
  have localFns : (module.functions.findSome? fun fn => (some (fn.name, fn.signature)).bind
      (fun (n, sig) => if n == name then some sig else none)) =
      (module.functions.find? (·.name == name)).map Function.signature := by
    rw [Array.find?_eq_findSome?_guard, Array.map_findSome?]
    apply congrArg (fun f => module.functions.findSome? f)
    funext fn
    simp [Option.guard]
  simp only [← Array.findSome?_toList] at imp localFns
  erw [imp, localFns]
  cases eq : module.imports.find? (·.declaration? == some name) <;> simp [Module.callSignature?, eq]

private theorem declNameOfLookup {name : Name} {d : LCNF.Decl .impure}
    (found : program.findDecl? name = some d) : d.name = name :=
  beq_iff_eq.mp (Array.find?_some (p := fun (d : LCNF.Decl .impure) => d.name == name) found)

private theorem importOfExtern (profile : CoreModule program symbolic) {d : LCNF.Decl .impure}
    (member : d ∈ program.decls.toList) (isExtern : isCodeDecl d = false) :
    additionImport ∈ symbolic.imports := by
  rw [layoutImports profile]
  apply Array.mem_append.mpr
  right
  apply Array.mem_map.mpr
  exact ⟨d, Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp member, by simp [isExtern]⟩, rfl⟩

private theorem importedDecl (profile : CoreModule program symbolic) {row : Fir.Wasm.Import} {name : Name}
    (member : row ∈ symbolic.imports) (named : row.declaration? = some name) :
    row = additionImport ∧ name = ``Nat.add ∧
      ∃ d ∈ program.decls.toList, !isCodeDecl d = true := by
  rw [layoutImports profile, Array.mem_append] at member
  rcases member with rowMem | external
  · obtain ⟨i, _, rfl⟩ := runtimeKeyMember rowMem
    cases named
  · obtain ⟨d, member, rfl⟩ := Array.mem_map.mp external
    obtain ⟨member, ext⟩ := Array.mem_filter.mp member
    exact ⟨rfl, (Option.some.inj named).symm, d, Array.mem_toList_iff.mpr member, ext⟩

private theorem objectParams {d : LCNF.Decl .impure} {fn : Function} (info : CoreFunction program d fn) :
    fn.signature.params = Array.replicate d.params.size .tobject := by
  rw [Function.signature, info.params]
  apply Array.toList_inj.mp
  simp [objectRows, paramIds, List.map_map, Function.comp_def]

private theorem executableFunction (profile : CoreModule program symbolic)
    {d : LCNF.Decl .impure} (member : d ∈ program.decls.toList) (hasCode : isCodeDecl d = true) :
    ∃ fn ∈ symbolic.functions, fn.name = d.name := by
  have memberName : d.name ∈ symbolic.functions.toList.map Function.name := by
    rw [profile.names]
    exact List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨member, hasCode⟩, rfl⟩
  obtain ⟨fn, mem, named⟩ := List.mem_map.mp memberName
  exact ⟨fn, Array.mem_toList_iff.mp mem, named⟩

private theorem noImportForCode (source : CoreProgram program entryName) (profile : CoreModule program symbolic)
    {d : LCNF.Decl .impure} (member : d ∈ program.decls.toList) (hasCode : isCodeDecl d = true) :
    symbolic.imports.find? (·.declaration? == some d.name) = none := by
  apply Array.find?_eq_none.mpr
  intro row occurs hit
  obtain ⟨_, name, ext, extMem, isExt⟩ := importedDecl profile occurs (beq_iff_eq.mp hit)
  have extName := (externalName source extMem (by simpa using isExt)).1
  have eq := sameDeclaration source member extMem (name.trans extName.symm)
  simp [← eq, hasCode] at isExt

private def ObjectSignature (signature : Signature) (arity : Nat) : Prop :=
  signature.params.size = arity ∧ signature.params.all AbiKind.isObjectLike = true ∧
    ∃ result, signature.results = #[result] ∧ result.isObjectLike = true

private theorem linkedNamedSignature (source : CoreProgram program entryName) (profile : CoreModule program symbolic)
    {name : Name} {arity : Nat} (valid : CoreCall program name arity) :
    ∃ signature, symbolic.callSignature? (.declaration name) = some signature ∧ ObjectSignature signature arity := by
  obtain ⟨d, found, _, sized⟩ := callTarget valid
  have member := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
  have named := declNameOfLookup found
  subst name
  cases hasCode : isCodeDecl d with
  | false =>
    have natAdd := externalName source member hasCode
    have imported := importOfExtern profile member hasCode
    let pred := fun row : Fir.Wasm.Import => row.declaration? == some d.name
    have present : (symbolic.imports.find? pred).isSome = true := by
      apply Array.find?_isSome.mpr
      exact ⟨additionImport, imported, by simp [pred, natAdd.1, additionImport, Import.declaration?]⟩
    cases rowEq : symbolic.imports.find? pred with
    | none => simp [rowEq] at present
    | some row =>
      have occurs := Array.mem_of_find?_eq_some rowEq
      have hit : row.declaration? = some d.name := beq_iff_eq.mp (Array.find?_some (p := pred) rowEq)
      obtain ⟨rfl, _, _⟩ := importedDecl profile occurs hit
      have bound : symbolic.imports.find? (fun row => row.declaration? == some d.name) = some additionImport := rowEq
      exact ⟨additionImport.signature, by simp only [Module.callSignature?, bound],
        by simpa only [sized, natAdd.2] using
          (show ObjectSignature additionImport.signature 2 from ⟨rfl, by simp [additionImport, AbiKind.isObjectLike], .tobject, rfl, rfl⟩)⟩
  | true =>
    have absent := noImportForCode source profile member hasCode
    obtain ⟨fn, fnMem, fnName⟩ := executableFunction profile member hasCode
    have present : (symbolic.functions.find? (·.name == d.name)).isSome = true := by
      exact Array.find?_isSome.mpr ⟨fn, fnMem, by simp [fnName]⟩
    cases fnEq : symbolic.functions.find? (·.name == d.name) with
    | none => simp [fnEq] at present
    | some selected =>
      have selectedName : selected.name = d.name := beq_iff_eq.mp (Array.find?_some (p := fun (fn : Function) => fn.name == d.name) fnEq)
      obtain ⟨src, srcMem, _, info⟩ := profile.functions selected (Array.mem_of_find?_eq_some fnEq)
      have eq := sameDeclaration source srcMem member (info.name.symm.trans selectedName)
      subst src
      obtain ⟨result, _, kinds, object⟩ := info.result
      have allObjects : (Array.replicate d.params.size AbiKind.tobject).all AbiKind.isObjectLike = true := by
        apply Array.all_eq_true'.mpr
        intro k member
        have eq : k = AbiKind.tobject := (by simpa using member : d.params ≠ #[] ∧ k = AbiKind.tobject).2
        rw [eq]; rfl
      exact ⟨selected.signature, by simp [Module.callSignature?, absent, fnEq],
        by refine ⟨by rw [objectParams info, Array.size_replicate, sized], ?_, result, kinds, object⟩
           exact (objectParams info).symm ▸ allObjects⟩

private theorem linkedRuntimeSignature (profile : CoreModule program symbolic) {op : RuntimeOp}
    (available : op ∈ symbolic.runtimeOperations) :
    symbolic.checkIndex.callSignature? (.runtime op) = some op.signature := by
  obtain ⟨i, found⟩ := importedRuntime profile available
  have member := Array.mem_of_getElem? found
  have indexed := foldRuntimeIndex symbolic.imports.toList
    (Std.HashSet.emptyWithCapacity symbolic.runtimeOperations.size) op
    (Or.inr ⟨_, Array.mem_toList_iff.mpr member, rfl⟩)
  simp only [CheckIndex.callSignature?, Module.checkIndex, ← Array.foldl_toList]
  exact ite_eq_left indexed

private theorem runtimeObjectParams {op : RuntimeOp} (valid : CoreRuntimeOp op) :
    op.signature.params.all AbiKind.isObjectLike = true := by
  cases valid with
  | ctor _ kinds => exact kinds
  | _ => simp [RuntimeOp.signature, AbiKind.isObjectLike]

private theorem linkedValueSignature (source : CoreProgram program entryName) (profile : CoreModule program symbolic)
    {target : CallTarget} {arity : Nat} (call : CoreValueCall program target arity)
    (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
    ∃ sig, symbolic.checkIndex.callSignature? target = some sig ∧ ObjectSignature sig arity := by
  cases call with
  | runtime op sized result => exact ⟨_, linkedRuntimeSignature profile available,
      sized, runtimeObjectParams op, .tobject, result, rfl⟩
  | named called =>
    rw [indexDeclarationLookup]
    exact linkedNamedSignature source profile called

private theorem objectStackMatches (actual expected : List AbiKind)
    (size : actual.length = expected.length)
    (aObj : ∀ k ∈ actual, k.isObjectLike = true) (eObj : ∀ k ∈ expected, k.isObjectLike = true) :
    stackMatches actual expected = true := by
  simp only [stackMatches, size, beq_self_eq_true, Bool.true_and, List.all_eq_true]
  intro pair mem
  obtain ⟨first, second⟩ := List.of_mem_zip mem
  exact coreObjectCompatible (aObj _ first) (eObj _ second)

private theorem popObjectStack (name : Name) (actual expected : List AbiKind) (size : actual.length = expected.length)
    (aObj : ∀ k ∈ actual, k.isObjectLike = true) (eObj : ∀ k ∈ expected, k.isObjectLike = true) :
    popKinds name actual expected = .ok [] := by
  simp [popKinds, size, objectStackMatches actual expected size aObj eObj, pure, Except.pure]

private theorem symbolicStep {ctx : CheckContext} {start stop : Option OperandStack} {inst : Instruction}
    (ok : checkInstruction ctx start inst = .ok { fallthrough := stop }) (rest : List Instruction) :
    checkInstructions ctx start (inst :: rest) = checkInstructions ctx stop rest := by
  simp only [checkInstructions_cons, ok, Bind.bind, Except.bind]
  cases checkInstructions ctx stop rest with
  | error _ => rfl
  | ok flow => cases flow; rfl

private theorem symbolicReadPrefix (context : CheckContext) (rows : LocalKinds)
    (read : ∀ row ∈ rows, context.localKind? row.1 = some row.2)
    (stack : OperandStack) (rest : List Instruction) :
    checkInstructions context (some stack) (readInstructions rows ++ rest) =
      checkInstructions context (some (stack ++ rows.map Prod.snd)) rest := by
  induction rows generalizing stack with
  | nil => simp [readInstructions]
  | cons row tl ih =>
    have readOne : checkInstruction context (some stack) (.localGet row.1) =
        .ok { fallthrough := some (stack ++ [row.2]) } := by
      rw [FirBlueprint.Targets.symbolicValidatorLocalGet, read row (by simp)]
      rfl
    simp only [readInstructions, List.map_cons, List.cons_append, symbolicStep readOne]
    simpa only [readInstructions, List.append_assoc, List.singleton_append] using
      ih (fun row mem => read row (List.mem_cons_of_mem _ mem)) (stack ++ [row.2])

private theorem objectSingleton (kind : AbiKind) (valid : kind.isObjectLike = true) :
    ∀ k ∈ [kind], AbiKind.isObjectLike k = true := by simp [valid]

private theorem coreBodyChecked (source : CoreProgram program entryName) (profile : CoreModule program symbolic)
    {locals : LocalKinds} {body : List Instruction}
    (valid : CoreBody program locals (· ∈ symbolic.runtimeOperations) body)
    (ctx : CheckContext) (localKind : ∀ row, ObjectLocal locals row → ctx.localKind? row.1 = some row.2)
    (calls : ∀ target, CallAvailable (· ∈ symbolic.runtimeOperations) target →
      ctx.callSignature? target = symbolic.checkIndex.callSignature? target)
    {resultKind : AbiKind} (result : resultKind.isObjectLike = true)
    (results : ctx.function.results = #[resultKind]) :
    checkInstructions ctx (some []) body = .ok { fallthrough := none } := by
  induction valid with
  | @ret row read =>
    have found := localKind row read
    have rel := coreObjectCompatible read.2 result
    simp [checkInstructions_cons, checkInstructions_nil, FirBlueprint.Targets.symbolicValidatorLocalGet,
      FirBlueprint.Targets.symbolicValidatorReturn, found, results, stackMatches, rel,
      Bind.bind, Except.bind, pure, Except.pure]
  | unreachable => simp [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      Bind.bind, Except.bind, pure, Except.pure]
  | @letCall inputs target storeRow tail reads call available store _ ih =>
    obtain ⟨sig, found, size, kinds, out, outKind, outObject⟩ := linkedValueSignature source profile call available
    have aObj : ∀ k ∈ inputs.map Prod.snd, k.isObjectLike = true := by
      intro kind mem
      obtain ⟨row, member, rfl⟩ := List.mem_map.mp mem
      exact (reads row member).2
    have eObj : ∀ k ∈ sig.params.toList, k.isObjectLike = true :=
      fun k mem => Array.all_eq_true'.mp kinds k (Array.mem_toList_iff.mp mem)
    have pop := popObjectStack ctx.function.name (inputs.map Prod.snd) sig.params.toList
      (by simp [size]) aObj eObj
    have setPop := popObjectStack ctx.function.name [out] [storeRow.2] rfl
      (objectSingleton _ outObject) (objectSingleton _ store.2)
    have called : checkInstruction ctx (some (inputs.map Prod.snd)) (.call target) =
        .ok { fallthrough := some [out] } := by
      rw [FirBlueprint.Targets.symbolicValidatorCall, calls target available, found]
      simp only [Option.mapM_some, pop, outKind, List.nil_append, Bind.bind, Except.bind,
        pure, Except.pure]
      rfl
    have stored : checkInstruction ctx (some [out]) (.localSet storeRow.1) =
        .ok { fallthrough := some [] } := by
      rw [FirBlueprint.Targets.symbolicValidatorLocalSet, localKind storeRow store]
      simp only [Option.mapM_some, setPop, Bind.bind, Except.bind, pure, Except.pure]
      rfl
    rw [List.append_assoc, symbolicReadPrefix ctx inputs (fun row mem => localKind row (reads row mem))]
    simp only [List.nil_append, List.cons_append, symbolicStep called, symbolicStep stored, ih]
  | @branch row read tag linked yes no _ _ ihYes ihNo =>
    have tagSig : ctx.callSignature? (.runtime .getTag) = some (RuntimeOp.getTag.signature) :=
      (calls (.runtime .getTag) linked).trans (linkedRuntimeSignature profile linked)
    have readOne : checkInstruction ctx (some []) (.localGet row.1) =
        .ok { fallthrough := some [row.2] } := by
      rw [FirBlueprint.Targets.symbolicValidatorLocalGet, localKind row read]
      rfl
    have pop := popObjectStack ctx.function.name [row.2] [.tobject] rfl
      (objectSingleton _ read.2) (objectSingleton _ rfl)
    have readTag : checkInstruction ctx (some [row.2]) (.call (.runtime .getTag)) =
        .ok { fallthrough := some [.uint64] } := by
      rw [FirBlueprint.Targets.symbolicValidatorCall, tagSig]
      simp only [Option.mapM_some, RuntimeOp.signature, pop, Bind.bind, Except.bind, pure, Except.pure]
      rfl
    have comparison : checkInstruction ctx (some [.uint64, .uint64]) .i64Eq =
        .ok { fallthrough := some [.uint32] } := by
      simp only [checkInstruction, checkBinaryPhysical, representativeKind]
      rfl
    have constant : checkInstruction ctx (some [.uint64]) (.i64Const .uint64 tag) =
        .ok { fallthrough := some [.uint64, .uint64] } := by rw [checkInstruction]; rfl
    have branch : checkInstruction ctx (some [.uint32]) (.ifElse yes no) =
        .ok { fallthrough := none } := by
      rw [checkInstruction]
      have popCondition : popKinds ctx.function.name [.uint32] [.uint32] = .ok [] := rfl
      simp only [Option.mapM_some, popCondition, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
        ihYes, ihNo, mergeFallthrough]
      rfl
    simp only [symbolicStep readOne, symbolicStep readTag, symbolicStep constant,
      symbolicStep comparison, symbolicStep branch, checkInstructions_nil]

private theorem coreBodyNoLabels {locals : LocalKinds} {available : RuntimeOp → Prop} {body : List Instruction}
    (valid : CoreBody program locals available body) : collectLabels body = [] := by
  have reads (rows : LocalKinds) : (readInstructions rows).flatMap collectLabelsInstruction = [] := by
    induction rows with
    | nil => rfl
    | cons _ rest ih => simpa [readInstructions, collectLabelsInstruction] using ih
  induction valid with
  | ret => simp [collectLabels_eq_flatMap, collectLabelsInstruction]
  | unreachable => simp [collectLabels_eq_flatMap, collectLabelsInstruction]
  | letCall read call linked store next ih =>
    simp only [collectLabels_eq_flatMap] at ih ⊢
    simp [List.flatMap_append, reads, collectLabelsInstruction, ih]
  | branch read tag linked _ _ hy hn =>
    rw [collectLabels_eq_flatMap]
    simp [collectLabelsInstruction, hy, hn]

private theorem indexedObjectLocal (rows : LocalKinds)
    (unique : (rows.map (·.fst.name)).Nodup) {row : FVarId × AbiKind} (localRow : ObjectLocal rows row)
    (idx : Std.HashMap Name AbiKind) :
    (rows.foldl (fun index row => index.insert row.1.name row.2) idx)[row.1.name]? = some row.2 := by
  have go (id : FVarId) (rows : LocalKinds) (distinct : (rows.map (·.fst.name)).Nodup)
      (idx : Std.HashMap Name AbiKind) :
      (rows.foldl (fun (index : Std.HashMap Name AbiKind) row => index.insert row.1.name row.2) idx)[id.name]? =
        (findLocalKind? rows id).or idx[id.name]? := by
    induction rows generalizing idx with
    | nil => rfl
    | cons hd tl ih =>
      have unique := List.nodup_cons.mp distinct
      simp only [List.foldl_cons, ih unique.2, findLocalKind?]
      by_cases named : hd.1.name = id.name
      · have absent : findLocalKind? tl id = none := by
          have missing : ∀ row ∈ tl, row.1.name ≠ id.name := fun r mem eq =>
            unique.1 (List.mem_map.mpr ⟨r, mem, eq.trans named.symm⟩)
          clear ih distinct unique
          induction tl with
          | nil => rfl
          | cons r rs tail =>
            simp [findLocalKind?, missing r (by simp), tail
              (fun row mem => missing row (List.mem_cons_of_mem _ mem))]
        simp [absent, named]
      · simp [named, Std.HashMap.getElem?_insert]
  simp [go row.1 rows unique idx, localRow.1]

private theorem coreValidatedFunction (source : CoreProgram program entryName) (profile : CoreModule program symbolic)
    (fn : Function) (member : fn ∈ symbolic.functions) :
    validateFunctionWithIndex symbolic.checkIndex symbolic fn = .ok () := by
  obtain ⟨d, _, _, info⟩ := profile.functions fn member
  obtain ⟨kind, _, result, object⟩ := info.result
  let rows := fn.params ++ fn.locals
  let idx := rows.toList.foldl (fun map (id, kind) => map.insert id.name kind)
    (Std.HashMap.emptyWithCapacity rows.size)
  let ctx : CheckContext := {
    module := symbolic, function := fn, locals := rows.toList, localIndex? := some idx, index? := some symbolic.checkIndex }
  have indexed : ∀ row, ObjectLocal rows.toList row → ctx.localKind? row.1 = some row.2 := by
    intro row read
    exact indexedObjectLocal _ info.distinctLocals read _
  have checked := coreBodyChecked source profile (profile.bodies fn member) ctx indexed (fun _ _ => rfl) object result
  have unique : (rows.map (·.fst)).toList.Nodup := by
    exact (by simpa only [Array.toList_map, List.map_map, Function.comp_def] using info.distinctLocals :
      ((rows.map (·.fst)).toList.map FVarId.name).Nodup).of_map _
  have labels := coreBodyNoLabels (profile.bodies fn member)
  dsimp only [ctx, rows, idx] at checked unique
  simp only [validateFunctionWithIndex, noDuplicate _ unique, labels,
    show firstDuplicateIndexed? (([] : List FVarId).toArray) = none from rfl,
    ← Array.foldl_toList, pure, Except.pure, Bind.bind, Except.bind]
  erw [checked]
  rfl

theorem coreFragmentValidated (source : CoreProgram program entryName) (profile : CoreModule program symbolic) :
    validateModule symbolic = .ok () := by
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers profile.shape
  have lazy : validateLazyCacheInitializers symbolic = .ok () := by
    simp [validateLazyCacheInitializers, Fir.Wasm.Module.lazyCacheInitializersValid, init, listAllUnique,
      pure, Except.pure]
  simp only [validateModule, coreShape source profile, lazy, Bind.bind, Except.bind]
  exact arrayForM_ok _ _ (coreValidatedFunction source profile)

private def physicalSignature (s : Signature) : Wasm.FuncType := {
  params := s.params.toList.map FirTalos.abiKind
  results := s.results.toList.map FirTalos.abiKind }

private def physicalSignatureAt (symbolic : Fir.Wasm.Module) (i : Nat) : Option Wasm.FuncType :=
  match symbolic.imports[i]? with
  | some row => some (physicalSignature row.signature)
  | none => symbolic.functions[i - symbolic.imports.size]?.map (physicalSignature ∘ Function.signature)

private theorem indexOfFound {α : Type} {xs : Array α} {p : α → Bool} {a : α}
    (found : xs.find? p = some a) : ∃ i, xs.findIdx? p = some i ∧ xs[i]? = some a := by
  rw [Array.find?_eq_bind_findIdx?_getElem?] at found
  cases idx : xs.findIdx? p with
  | none => simp [idx] at found
  | some i => exact ⟨i, rfl, by simpa [idx] using found⟩

private theorem numericNamedSlot {name : Name} {s : Signature}
    (found : symbolic.callSignature? (.declaration name) = some s) :
    ∃ i, FirTalos.callIndex? symbolic (.declaration name) = some i ∧
      physicalSignatureAt symbolic i = some (physicalSignature s) := by
  cases eq : symbolic.imports.find? (·.declaration? == some name) with
  | some row =>
    obtain ⟨i, idx, slot⟩ := indexOfFound eq
    have sig : row.signature = s := by simpa [Module.callSignature?, eq] using found
    refine ⟨i, ?_, by simp [physicalSignatureAt, slot, sig]⟩
    simp [FirTalos.callIndex?, FirTalos.findImportTarget?, idx]
  | none =>
    have absent : symbolic.imports.findIdx? (·.declaration? == some name) = none := by
      apply Array.findIdx?_eq_none_iff.mpr
      intro row mem
      exact Bool.eq_false_iff.mpr (Array.find?_eq_none.mp eq row mem)
    cases localFn : symbolic.functions.find? (·.name == name) with
    | none => simp [Module.callSignature?, eq, localFn] at found
    | some fn =>
      obtain ⟨i, idx, slot⟩ := indexOfFound localFn
      have sig : fn.signature = s := by simpa [Module.callSignature?, eq, localFn] using found
      refine ⟨symbolic.imports.size + i, ?_, by simp [physicalSignatureAt, slot, sig]⟩
      simp [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?, idx, absent]

private theorem numericRuntimeSlot (profile : CoreModule program symbolic) {op : RuntimeOp}
    (member : op ∈ symbolic.runtimeOperations) :
    ∃ i, FirTalos.callIndex? symbolic (.runtime op) = some i ∧
      physicalSignatureAt symbolic i = some (physicalSignature op.signature) := by
  obtain ⟨i, imp⟩ := importedRuntime profile member
  let pred := fun row : Fir.Wasm.Import => row.operation? == some op
  have found := Array.findIdx?_eq_some_of_exists (p := pred)
    ⟨_, Array.mem_of_getElem? imp, by simp [pred, runtimeImport, Import.operation?]⟩
  let slot := symbolic.imports.findIdx pred
  have tested := Array.of_findIdx?_eq_some found
  cases eq : symbolic.imports[slot]? with
  | none =>
    have absent : symbolic.imports[symbolic.imports.findIdx pred]? = none := eq
    rw [absent] at tested
    cases tested
  | some row =>
    have selects : row.operation? = some op := by
      have hit : symbolic.imports[symbolic.imports.findIdx pred]? = some row := eq
      rw [hit] at tested
      have h : pred row = true := tested
      exact beq_iff_eq.mp h
    have good : row.signature = op.signature := by
      have rowMem := Array.mem_of_getElem? eq
      rw [layoutImports profile, Array.mem_append] at rowMem
      rcases rowMem with runtime | external
      · obtain ⟨j, _, rfl⟩ := runtimeKeyMember runtime
        simp [runtimeImport, Import.operation?] at selects
        simp [runtimeImport, selects]
      · obtain ⟨_, _, rfl⟩ := Array.mem_map.mp external
        cases selects
    exact ⟨slot, by simpa [FirTalos.callIndex?, FirTalos.findImportTarget?, pred, slot] using found,
      by simp [physicalSignatureAt, eq, good]⟩

private theorem objectPhysicalSignature {sig : Signature} {n : Nat} (object : ObjectSignature sig n) :
    physicalSignature sig = { params := List.replicate n .i32, results := [.i32] } := by
  obtain ⟨arity, params, result, out, resultObject⟩ := object
  have mapped : (sig.params.toList.map FirTalos.abiKind) = List.replicate sig.params.toList.length .i32 :=
    List.map_eq_replicate_iff.mpr fun k mem =>
      (objectKindFacts (Array.all_eq_true'.mp params k (Array.mem_toList_iff.mp mem))).2.2
  simp [physicalSignature, mapped, arity, out, (objectKindFacts resultObject).2.2]

private theorem physicalValueCall (source : CoreProgram program entryName) (profile : CoreModule program symbolic)
    {target : CallTarget} {arity : Nat} (call : CoreValueCall program target arity)
    (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
    ∃ i, FirTalos.callIndex? symbolic target = some i ∧
      physicalSignatureAt symbolic i = some { params := List.replicate arity .i32, results := [.i32] } := by
  cases call with
  | runtime op n result =>
    obtain ⟨i, index, sig⟩ := numericRuntimeSlot profile available
    exact ⟨i, index, sig.trans (congrArg some (objectPhysicalSignature
      ⟨n, runtimeObjectParams op, .tobject, result, rfl⟩))⟩
  | named called =>
    obtain ⟨sig, found, object⟩ := linkedNamedSignature source profile called
    obtain ⟨i, index, eq⟩ := numericNamedSlot found
    exact ⟨i, index, eq.trans (congrArg some (objectPhysicalSignature object))⟩

private theorem physicalLocalSlot {ls : LocalKinds} {id : FVarId} {kind : AbiKind}
    (found : findLocalKind? ls id = some kind) : ∃ i, FirTalos.findFVar? ls id = some i ∧ i < ls.length := by
  induction ls with
  | nil => cases found
  | cons hd tl ih =>
    obtain ⟨candidate, lane⟩ := hd
    by_cases same : candidate.name = id.name
    · exact ⟨0, by simp [FirTalos.findFVar?, same], by simp⟩
    · have next : findLocalKind? tl id = some kind := by simpa [findLocalKind?, same] using found
      obtain ⟨i, idx, bound⟩ := ih next
      exact ⟨i + 1, by simp [FirTalos.findFVar?, same, idx], by simp; omega⟩

private def explicitTerminal (body : List Instruction) : Bool :=
  match body.getLast? with
  | some .ret | some .unreachable | some (.br _) => true
  | _ => false

/-- The adapted bodies use positional locals and the same unified function
indices as Talos. The Boolean records a physical terminal instruction. -/
private inductive PhysicalBody (signatureAt : Nat → Option Wasm.FuncType) (locals : Nat) :
    Wasm.Program → Bool → Prop where
  | ret {slot : Nat} (inBounds : slot < locals) : PhysicalBody signatureAt locals [.localGet slot, .ret] true
  | letCall {inputs : List Nat} {callee output : Nat} {tail : Wasm.Program} {ends : Bool}
      (reads : ∀ i ∈ inputs, i < locals)
      (call : signatureAt callee = some { params := List.replicate inputs.length .i32, results := [.i32] })
      (store : output < locals) (next : PhysicalBody signatureAt locals tail ends) :
      PhysicalBody signatureAt locals (inputs.map Wasm.Instruction.localGet ++ [.call callee, .localSet output] ++ tail) ends
  | branch {discr callee : Nat} {tag : UInt64} {yes no : Wasm.Program} {yEnds nEnds : Bool}
      (read : discr < locals) (call : signatureAt callee = some { params := [.i32], results := [.i64] })
      (onTag : PhysicalBody signatureAt locals yes yEnds) (otherwise : PhysicalBody signatureAt locals no nEnds) :
      PhysicalBody signatureAt locals [.localGet discr, .call callee, .constI64 tag, .eqI64, .iff 0 0 yes no] false
  | unreachable : PhysicalBody signatureAt locals [.unreachable] true

private theorem adaptObjectReads {fn : Function} (rows : LocalKinds) (labels : FirTalos.LabelContext)
    (read : ∀ row ∈ rows, ObjectLocal (fn.params ++ fn.locals).toList row) :
    ∃ (slots : List Nat), slots.length = rows.length ∧ (∀ i ∈ slots, i < fn.params.size + fn.locals.size) ∧
      FirTalos.instructions symbolic fn labels (readInstructions rows) =
        .ok (slots.map Wasm.Instruction.localGet) := by
  induction rows with
  | nil => exact ⟨[], rfl, by simp, by simp [readInstructions, FirTalos.instructions, pure, Except.pure]⟩
  | cons row rest ih =>
    obtain ⟨i, slot, bound⟩ := physicalLocalSlot (read row (by simp)).1
    have slot' : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) row.1 = some i := by
      simpa only [Array.toList_append] using slot
    obtain ⟨slots, count, inBounds, encoded⟩ := ih fun row member => read row (List.mem_cons_of_mem _ member)
    refine ⟨i :: slots, by simp [count], ?_, ?_⟩
    · intro s member
      rcases List.mem_cons.mp member with rfl | restMem
      · simpa using bound
      · exact inBounds s restMem
    · have get := FirTalos.Correctness.instruction_localGet
        (sourceModule := symbolic) (source := fn) (labels := labels) slot'
      change FirTalos.instructions symbolic fn labels (.localGet row.1 :: readInstructions rest) = _
      simp only [FirTalos.instructions, get, encoded, List.map_cons, Bind.bind, Except.bind,
        pure, Except.pure]

private theorem coreBodyNonempty {locals : LocalKinds} {available : RuntimeOp → Prop} {body : List Instruction}
    (valid : CoreBody program locals available body) : body ≠ [] := by cases valid <;> simp

private theorem adaptCoreBody (source : CoreProgram program entryName) (profile : CoreModule program symbolic)
    {fn : Function} {body : List Instruction} (valid : CoreBody program (fn.params ++ fn.locals).toList
      (· ∈ symbolic.runtimeOperations) body) (labels : FirTalos.LabelContext) :
    ∃ out, FirTalos.instructions symbolic fn labels body = .ok out ∧
      PhysicalBody (physicalSignatureAt symbolic) (fn.params.size + fn.locals.size) out (explicitTerminal body) := by
  induction valid generalizing labels with
  | @ret row read =>
    obtain ⟨idx, slot, bound⟩ := physicalLocalSlot read.1
    have get := FirTalos.Correctness.instruction_localGet
      (sourceModule := symbolic) (labels := labels) (source := fn) (by simpa only [Array.toList_append] using slot)
    refine ⟨[.localGet idx, .ret], ?_, .ret (by simpa using bound)⟩
    simp only [FirTalos.instructions, get, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
  | unreachable => exact ⟨_, by simp [FirTalos.instructions, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure], .unreachable⟩
  | @letCall inputs target output tail reads call available store next ih =>
    obtain ⟨slots, size, bounds, args⟩ := adaptObjectReads inputs labels reads
    obtain ⟨callee, linked, signature⟩ := physicalValueCall source profile call available
    obtain ⟨dst, storeSlot, storeBound⟩ := physicalLocalSlot store.1
    obtain ⟨body, adapted, valid⟩ := ih labels
    have encodedCall := FirTalos.Correctness.instruction_call (source := fn) (labels := labels) linked
    have encodedSet := FirTalos.Correctness.instruction_localSet
      (sourceModule := symbolic) (source := fn) (labels := labels) (by simpa only [Array.toList_append] using storeSlot)
    have head : FirTalos.instructions symbolic fn labels ([.call target, .localSet output.1] ++ tail) =
        .ok ([.call callee, .localSet dst] ++ body) := by
      simp only [List.cons_append, List.nil_append, FirTalos.instructions, encodedCall, encodedSet, adapted,
        Bind.bind, Except.bind, pure, Except.pure]
    have same : explicitTerminal (readInstructions inputs ++ [.call target, .localSet output.1] ++ tail) =
        explicitTerminal tail := by
      cases last : tail.getLast? with
      | none => exact False.elim (coreBodyNonempty next (List.getLast?_eq_none_iff.mp last))
      | some i =>
        have endOfTail : (Instruction.localSet output.1 :: tail).getLast? = some i := by
          rw [show Instruction.localSet output.1 :: tail = [Instruction.localSet output.1] ++ tail from rfl, List.getLast?_append, last]
          rfl
        simp [explicitTerminal, List.getLast?_append, List.append_assoc, last, endOfTail]
    refine ⟨slots.map Wasm.Instruction.localGet ++ [.call callee, .localSet dst] ++ body, ?_, ?_⟩
    · rw [List.append_assoc, List.append_assoc]
      exact FirTalos.Correctness.instructions_append_of_success args head
    · rw [same]
      exact .letCall bounds (by simpa [size] using signature) (by simpa using storeBound) valid
  | @branch row read tag linked yes no _ _ ihYes ihNo =>
    obtain ⟨discr, slot, bound⟩ := physicalLocalSlot read.1
    obtain ⟨callee, call, sig⟩ := numericRuntimeSlot profile linked
    obtain ⟨y, thenAdapt, thenBody⟩ := ihYes (none :: labels)
    obtain ⟨n, elseAdapt, elseBody⟩ := ihNo (none :: labels)
    have get := FirTalos.Correctness.instruction_localGet
      (sourceModule := symbolic) (labels := labels) (source := fn) (by simpa only [Array.toList_append] using slot)
    have encodedCall := FirTalos.Correctness.instruction_call (source := fn) (labels := labels) call
    have arms := FirTalos.Correctness.instruction_ifElse thenAdapt elseAdapt
    refine ⟨[.localGet discr, .call callee, .constI64 tag, .eqI64, .iff 0 0 y n], ?_,
      .branch (by simpa using bound) (by simpa [physicalSignature, RuntimeOp.signature,
        FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType] using sig) thenBody elseBody⟩
    simp only [FirTalos.instructions, get, encodedCall, arms, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure]

private theorem numericReads (m : Wasm.Module) (locals : Nat) (slots : List Nat)
    (bounded : ∀ i ∈ slots, i < locals) (labels : List Wasm.LabelType) (rest : Wasm.Program)
    (state : Wasm.CheckState) :
    Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] labels
        (slots.map Wasm.Instruction.localGet ++ rest) state =
      Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] labels rest
        { state with stack := List.replicate slots.length (some .i32) ++ state.stack } := by
  induction slots generalizing state with
  | nil => cases state; rfl
  | cons i slots ih =>
    have bounds := bounded i (by simp)
    have hit : (List.replicate locals Wasm.ValueType.i32)[i]? = some .i32 := by simp [bounds]
    simp only [List.map_cons, List.cons_append]
    rw [Wasm.Program.checkTypes]
    simp only [hit, Wasm.ValueType.isDefaultable, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Wasm.CheckState.applySig, List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure,
      Functor.map, Except.map]
    have next := ih (fun idx mem => bounded idx (List.mem_cons_of_mem _ mem))
      { state with stack := some .i32 :: state.stack }
    simpa only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append, List.reverse_singleton,
      List.map_cons, List.map_nil, List.nil_append, List.cons_append] using next

private theorem applyObjectCall (m : Wasm.Module) (arity : Nat) (state : Wasm.CheckState) :
    ({ state with stack := List.replicate arity (some .i32) } : Wasm.CheckState).applySig m
      (List.replicate arity .i32, [.i32]) = .ok { state with stack := [some .i32] } := by
  let pop (expected : Wasm.ValueType) (s : Wasm.CheckState) : Except String (ForInStep Wasm.CheckState) := do
    pure (.yield (← s.popExpected m expected))
  have dropped (n : Nat) :
      (forIn (List.replicate n Wasm.ValueType.i32) { state with stack := List.replicate n (some .i32) } pop) =
        .ok { state with stack := [] } := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have first : pop .i32 { state with stack := List.replicate (n + 1) (some .i32) } =
          .ok (.yield { state with stack := List.replicate n (some .i32) }) := by
        simp [pop, List.replicate_succ, Wasm.CheckState.popExpected, Wasm.checkedCompat,
          Wasm.Module.vtCompat, Bind.bind, Except.bind, pure, Except.pure]
      rw (occs := [1]) [List.replicate_succ]
      simp only [List.forIn_cons, first, Bind.bind, Except.bind]
      exact ih
  unfold Wasm.CheckState.applySig
  change (do
    let out ← forIn (List.replicate arity Wasm.ValueType.i32)
      { state with stack := List.replicate arity (some .i32) } pop
    pure { out with stack := [some Wasm.ValueType.i32] ++ out.stack }) = _
  rw [dropped]
  rfl

private theorem emptyResultTypes (m : Wasm.Module) (state : Wasm.CheckState) (empty : state.stack = []) :
    state.requireTypes m [] = .ok [] := by
  cases h : state.unreachable <;>
    simp [Wasm.CheckState.requireTypes, Wasm.CheckState.requireArity, h, empty,
      Bind.bind, Except.bind, pure, Except.pure]

private theorem physicalTypes {m : Wasm.Module} {locals : Nat} {body : Wasm.Program} {ends : Bool}
    (valid : PhysicalBody m.funcSig? locals body ends) (labels : List Wasm.LabelType)
    (initialized transfers : List Nat) :
    ∃ final : Wasm.CheckState, final.stack = [] ∧ final.unreachable = ends ∧ ∀ rest,
      Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] labels (body ++ rest)
        { stack := [], initialized, transfers } =
      Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] labels rest final := by
  induction valid generalizing labels initialized transfers with
  | @ret idx bound =>
    have hit : (List.replicate locals Wasm.ValueType.i32)[idx]? = some .i32 := by simp [bound]
    refine ⟨{ stack := [], initialized, transfers := 0 :: transfers, unreachable := true }, rfl, rfl, ?_⟩
    intro rest
    simp [Wasm.Program.checkTypes, hit, Wasm.ValueType.isDefaultable, Wasm.CheckState.applySig,
      Wasm.CheckState.popExpected, Wasm.checkedCompat, Wasm.Module.vtCompat,
      Bind.bind, Except.bind, pure, Except.pure]
  | unreachable =>
    refine ⟨{ stack := [], initialized, transfers, unreachable := true }, rfl, rfl, ?_⟩
    intro rest
    rw [List.cons_append, List.nil_append, Wasm.Program.checkTypes]
    rfl
  | @letCall inputs callee output tail ends reads call store _ ih =>
    let next : Wasm.CheckState := ({ stack := [], initialized, transfers } : Wasm.CheckState).initialize output
    obtain ⟨final, empty, terminal, checked⟩ := ih labels next.initialized transfers
    refine ⟨final, empty, terminal, ?_⟩
    intro rest
    have hit : (List.replicate locals Wasm.ValueType.i32)[output]? = some .i32 := by simp [store]
    simp only [List.append_assoc, numericReads m locals inputs reads, List.append_nil, List.cons_append, List.nil_append]
    rw [Wasm.Program.checkTypes.eq_def]
    let start : Wasm.CheckState := { stack := [], initialized, transfers }
    have applied := applyObjectCall m inputs.length start
    dsimp only [start] at applied
    simp only [Wasm.Instruction.straightSig, call, Option.map_some, List.reverse_replicate,
      applied, Functor.map, Except.map, Bind.bind, Except.bind]
    rw [Wasm.Program.checkTypes.eq_def]
    simp only [hit, Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat,
      Wasm.Module.vtCompat, List.forIn_cons, List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure,
      ↓reduceIte]
    by_cases wasInitialized : output ∈ initialized <;>
      simpa [next, Wasm.CheckState.initialize, wasInitialized] using checked rest
  | @branch discr callee tag yes no yEnds nEnds read call _ _ ihYes ihNo =>
    obtain ⟨y, yEmpty, _, yChecked⟩ := ihYes ((0, some []) :: labels) initialized []
    obtain ⟨n, nEmpty, _, nChecked⟩ := ihNo ((0, some []) :: labels) initialized []
    have yBody : Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] ((0, some []) :: labels)
        yes { stack := [], initialized } = .ok (some y) := by
      simpa [Wasm.Program.checkTypes, pure, Except.pure] using yChecked []
    have nBody : Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] ((0, some []) :: labels)
        no { stack := [], initialized } = .ok (some n) := by
      simpa [Wasm.Program.checkTypes, pure, Except.pure] using nChecked []
    refine ⟨{ stack := [], initialized, transfers := Wasm.lowerTransfers y.transfers ++
      Wasm.lowerTransfers n.transfers ++ transfers }, rfl, rfl, ?_⟩
    intro rest
    have hit : (List.replicate locals Wasm.ValueType.i32)[discr]? = some .i32 := by simp [read]
    simp [Wasm.Program.checkTypes, Wasm.Instruction.straightSig, hit, call, Wasm.ValueType.isDefaultable,
      Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat, Wasm.Module.vtCompat,
      Wasm.declaredTypes?, yBody, nBody, emptyResultTypes _ _ yEmpty, emptyResultTypes _ _ nEmpty,
      Bind.bind, Except.bind, pure, Except.pure]

private theorem numericTape (body : Wasm.Program) : body.allInstrs = body.flatMap (fun i => i :: match i with
      | .block _ _ code _ _ | .loop _ _ code _ _ => Wasm.Program.allInstrs code
      | .iff _ _ yes no _ _ => Wasm.Program.allInstrs yes ++ Wasm.Program.allInstrs no
      | .tryTable _ _ _ code _ _ => Wasm.Program.allInstrs code
      | _ => []) := by
  rw [Wasm.Program.allInstrs.eq_def]
  have noProof (f : Wasm.Instruction → List Wasm.Instruction) :
      body.attach.flatMap (fun a => f a.val) = body.flatMap f := by
    simpa only [List.unattach_attach, binderNameHint, wfParam] using (List.flatMap_unattach (xs := body.attach) (f := f)).symm
  rw [← noProof]
  apply List.flatMap_congr
  intro a _
  obtain ⟨i, member⟩ := a
  cases i <;> rfl

private inductive PhysicalRef (m : Wasm.Module) (locals : Nat) : Wasm.Instruction → Prop where
  | get {i : Nat} (ok : i < locals) : PhysicalRef m locals (.localGet i)
  | set {i : Nat} (ok : i < locals) : PhysicalRef m locals (.localSet i)
  | call {i : Nat} {sig : Wasm.FuncType} (ok : m.funcSig? i = some sig) : PhysicalRef m locals (.call i)
  | const (n : UInt64) : PhysicalRef m locals (.constI64 n)
  | eq : PhysicalRef m locals .eqI64
  | iff (yes no : Wasm.Program) : PhysicalRef m locals (.iff 0 0 yes no)
  | ret : PhysicalRef m locals .ret
  | unreachable : PhysicalRef m locals .unreachable

private theorem physicalRefs {m : Wasm.Module} {locals : Nat} {body : Wasm.Program} {ends : Bool}
    (valid : PhysicalBody m.funcSig? locals body ends) : ∀ i ∈ body.allInstrs, PhysicalRef m locals i := by
  induction valid with
  | ret inBounds =>
    rw [numericTape]
    intro i member
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .get inBounds
    · exact .ret
  | unreachable =>
    rw [numericTape]
    have only : ∀ i ∈ ([.unreachable] : Wasm.Program), PhysicalRef m locals i := by
      intro i member
      have eq : i = Wasm.Instruction.unreachable := by simpa using member
      rw [eq]
      exact .unreachable
    exact only
  | @letCall inputs callee output tail ends reads call store _ ih =>
    rw [numericTape, List.flatMap_append, List.flatMap_append, ← numericTape (body := tail),
      ← numericTape (body := inputs.map Wasm.Instruction.localGet)]
    have head : ∀ i ∈ (Wasm.Program.allInstrs (inputs.map Wasm.Instruction.localGet)), PhysicalRef m locals i := by
      rw [numericTape, List.flatMap_map]
      intro i member
      obtain ⟨idx, mem, one⟩ := List.mem_flatMap.mp member
      have equal : i = Wasm.Instruction.localGet idx := by simpa using one
      rw [equal]
      exact .get (reads idx mem)
    intro i member
    simp only [List.mem_append, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (args | (rfl | rfl)) | tailMem
    · exact head i args
    · exact .call call
    · exact .set store
    · exact ih i tailMem
  | @branch discr callee tag yes no _ _ read call _ _ ihYes ihNo =>
    rw [numericTape]
    intro i member
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.mem_append] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | onTag | otherwise
    · exact .get read
    · exact .call call
    · exact .const tag
    · exact .eq
    · exact .iff yes no
    · exact ihYes i onTag
    · exact ihNo i otherwise

private theorem depthOfReads (depth : Nat) (args : List Nat) (rest : Wasm.Program)
    (checked : rest.checkBranchDepth depth = .ok ()) :
    Wasm.Program.checkBranchDepth depth (args.map Wasm.Instruction.localGet ++ rest) = .ok () := by
  induction args with
  | nil => exact checked
  | cons i args ih =>
    rw [List.map_cons, List.cons_append, Wasm.Program.checkBranchDepth.eq_def]
    simp only [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure]
    rw [Wasm.Program.checkBranchDepth.eq_def] at ih
    exact ih

private theorem physicalDepth {signatureAt : Nat → Option Wasm.FuncType} {locals : Nat} {body : Wasm.Program}
    {ends : Bool} (valid : PhysicalBody signatureAt locals body ends) (depth : Nat) (extra : Wasm.Program)
    (rest : extra.checkBranchDepth depth = .ok ()) : Wasm.Program.checkBranchDepth depth (body ++ extra) = .ok () := by
  induction valid generalizing depth extra with
  | ret _ =>
    rw [Wasm.Program.checkBranchDepth.eq_def] at rest
    rw [Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.cons_append, List.nil_append, List.forIn'_cons, Bind.bind, Except.bind,
      pure, Except.pure] using rest
  | unreachable =>
    rw [Wasm.Program.checkBranchDepth.eq_def] at rest
    rw [Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.cons_append, List.nil_append, List.forIn'_cons, Bind.bind, Except.bind,
      pure, Except.pure] using rest
  | @letCall args callee output tail ends _ _ _ _ ih =>
    have checked := ih depth extra rest
    rw [List.append_assoc, List.append_assoc]
    apply depthOfReads
    rw [Wasm.Program.checkBranchDepth.eq_def] at checked
    rw [Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.cons_append, List.nil_append, List.forIn'_cons, Bind.bind, Except.bind,
      pure, Except.pure] using checked
  | @branch discr callee tag yes no _ _ _ _ _ _ yCheck nCheck =>
    have hy : Wasm.Program.checkBranchDepth (depth + 1) yes = .ok () := by
      simpa only [List.append_nil] using yCheck (depth + 1) [] (by rw [Wasm.Program.checkBranchDepth.eq_def]; rfl)
    have hn : Wasm.Program.checkBranchDepth (depth + 1) no = .ok () := by
      simpa only [List.append_nil] using nCheck (depth + 1) [] (by rw [Wasm.Program.checkBranchDepth.eq_def]; rfl)
    rw [Wasm.Program.checkBranchDepth.eq_def] at rest
    rw [Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.cons_append, List.nil_append, List.forIn'_cons, hy, hn, Bind.bind,
      Except.bind, pure, Except.pure] using rest

private def terminalMarker (ends : Bool) : Wasm.Program := if ends then [] else [.unreachable]

private structure AdaptedCoreFunction (symbolic : Fir.Wasm.Module) (fn : Function) (target : Wasm.Function) : Prop where
  signature : { params := target.params, results := target.results : Wasm.FuncType } = physicalSignature fn.signature
  params : target.params = List.replicate fn.params.size .i32
  locals : target.locals = List.replicate fn.locals.size .i32
  results : target.results = [.i32]
  body : ∃ code ends, PhysicalBody (physicalSignatureAt symbolic) (fn.params.size + fn.locals.size) code ends ∧
    target.body = code ++ terminalMarker ends

private theorem coreAdaptedFunction (source : CoreProgram program entryName) (profile : CoreModule program symbolic)
    (fn : Function) (member : fn ∈ symbolic.functions) :
    ∃ target, FirTalos.function symbolic fn = .ok target ∧ AdaptedCoreFunction symbolic fn target := by
  obtain ⟨declaration, _, _, info⟩ := profile.functions fn member
  obtain ⟨kind, _, result, object⟩ := info.result
  obtain ⟨body, adapted, coreBody⟩ := adaptCoreBody source profile (profile.bodies fn member) []
  let ctx : CheckContext := { module := symbolic, function := fn, locals := (fn.params ++ fn.locals).toList }
  have callLookup (target : CallTarget) (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
      ctx.callSignature? target = symbolic.checkIndex.callSignature? target := by
    cases target with
    | declaration name => exact (indexDeclarationLookup symbolic name).symm
    | runtime op =>
      obtain ⟨index, imported⟩ := importedRuntime profile available
      rw [linkedRuntimeSignature profile available]
      have hit : symbolic.imports.any (·.key == .runtime op) = true := Array.any_eq_true'.mpr
        ⟨_, Array.mem_of_getElem? imported, by simp [runtimeImport]⟩
      change symbolic.callSignature? (.runtime op) = _
      simp only [Module.callSignature?, hit, ↓reduceIte]
  have checked := coreBodyChecked source profile (profile.bodies fn member) ctx (fun row h => h.1)
    callLookup object result
  have terminal : FirTalos.functionTerminal symbolic fn = terminalMarker (explicitTerminal fn.body) := by
    unfold FirTalos.functionTerminal
    dsimp only
    dsimp only [ctx] at checked
    rw [checked]
    unfold terminalMarker explicitTerminal
    cases h : fn.body.getLast? with
    | none => rfl
    | some i => cases i <;> rfl
  let target : Wasm.Function := {
    params := fn.params.toList.map fun row => FirTalos.abiKind row.2
    locals := fn.locals.toList.map fun row => FirTalos.abiKind row.2
    results := fn.results.toList.map FirTalos.abiKind
    body := body ++ terminalMarker (explicitTerminal fn.body) }
  have signature : { params := target.params, results := target.results : Wasm.FuncType } =
      physicalSignature fn.signature := by
    simp [target, physicalSignature, Function.signature, List.map_map, Function.comp_def]
  have paramTypes : target.params = List.replicate fn.params.size .i32 := by
    apply List.map_eq_replicate_iff.mpr
    intro row mem
    exact (objectKindFacts (info.objectLocals row (by simp [Array.toList_append, List.mem_append_left _ mem]))).2.2
  have localTypes : target.locals = List.replicate fn.locals.size .i32 := by
    apply List.map_eq_replicate_iff.mpr
    intro row mem
    exact (objectKindFacts (info.objectLocals row (by simp [Array.toList_append, List.mem_append_right _ mem]))).2.2
  exact ⟨target, by simp [FirTalos.function, adapted, terminal, target, Bind.bind, Except.bind,
      pure, Except.pure],
    signature, paramTypes, localTypes, by simp [target, result, (objectKindFacts object).2.2], _, _, coreBody, rfl⟩

private theorem coreAdaptedFunctions (source : CoreProgram program entryName) (profile : CoreModule program symbolic) :
    ∃ fns, symbolic.functions.toList.mapM (FirTalos.function symbolic) = .ok fns ∧
      List.Forall₂ (AdaptedCoreFunction symbolic) symbolic.functions.toList fns := by
  have go (fns : List Function) (mem : ∀ fn ∈ fns, fn ∈ symbolic.functions) :
      ∃ target, fns.mapM (FirTalos.function symbolic) = .ok target ∧
        List.Forall₂ (AdaptedCoreFunction symbolic) fns target := by
    induction fns with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons hd tl ih =>
      obtain ⟨f, adapted, verified⟩ := coreAdaptedFunction source profile hd (mem hd (by simp))
      obtain ⟨fs, rest, others⟩ := ih fun f member => mem f (List.mem_cons_of_mem _ member)
      exact ⟨f :: fs, by simp [adapted, rest, Bind.bind, Except.bind, pure, Except.pure], .cons verified others⟩
  exact go _ fun fn h => Array.mem_toList_iff.mp h

private def physicalModule (symbolic : Fir.Wasm.Module) (functions : List Wasm.Function) : Wasm.Module := {
  funcs := functions
  imports := symbolic.imports.toList.map FirTalos.importDecl
  exports := symbolic.exports.toList.filterMap fun name =>
    (symbolic.functions.findIdx? (·.name == name)).map fun index =>
      { name := name.toString, funcIdx := symbolic.imports.size + index } }

private theorem alignedSignatures {fns : List Wasm.Function}
    (aligned : List.Forall₂ (AdaptedCoreFunction symbolic) symbolic.functions.toList fns) :
    (physicalModule symbolic fns).funcSig? = physicalSignatureAt symbolic := by
  have sigs : fns.map (fun f => { params := f.params, results := f.results : Wasm.FuncType }) =
      symbolic.functions.toList.map (physicalSignature ∘ Function.signature) := by
    generalize symbolic.functions.toList = fs at aligned ⊢
    induction aligned with
    | nil => rfl
    | cons row _ ih => simp only [List.map_cons, row.signature, Function.comp_apply, ih]
  funext i
  unfold Wasm.Module.funcSig? physicalSignatureAt
  simp only [physicalModule, List.getElem?_map, List.length_map, Array.length_toList, Array.getElem?_toList]
  cases imported : symbolic.imports[i]? with
  | some row => rfl
  | none =>
    have eq := congrArg (fun rows : List Wasm.FuncType => rows[i - symbolic.imports.size]?) sigs
    simp only [List.getElem?_map, Array.getElem?_toList] at eq
    cases bound : fns[i - symbolic.imports.size]? <;> simpa only [imported, Option.map, bound] using eq

private theorem exportIndex (profile : CoreModule program symbolic) {name : Name}
    (member : name ∈ symbolic.exports.toList) :
    ∃ i, symbolic.functions.findIdx? (·.name == name) = some i ∧ i < symbolic.functions.size := by
  rw [layoutExports profile, Array.toList_map] at member
  obtain ⟨fn, mem, named⟩ := List.mem_map.mp member
  have existsFn := Array.findIdx?_eq_some_of_exists (p := fun (f : Function) => f.name == name)
    ⟨fn, Array.mem_toList_iff.mp mem, by simp [named]⟩
  exact ⟨_, existsFn, (Array.findIdx?_eq_some_iff_getElem.mp existsFn).choose⟩

private theorem physicalInterface (source : CoreProgram program entryName) (profile : CoreModule program symbolic)
    {fns : List Wasm.Function}
    (sig : (physicalModule symbolic fns).funcSig? = physicalSignatureAt symbolic) :
    (physicalModule symbolic fns).checkInterface = .ok () := by
  let target := physicalModule symbolic fns
  have names : (target.exports.map (·.name)) = symbolic.exports.toList.map Name.toString := by
    simp only [target, physicalModule, List.map_filterMap]
    rw [← List.filterMap_eq_map']
    apply List.filterMap_congr rfl
    intro name mem
    obtain ⟨i, idx, _⟩ := exportIndex profile mem
    simp [idx]
  have unique : (target.exports.map (·.name)).Nodup := by
    rw [names, layoutExports profile, Array.toList_map, List.map_map]
    rw [← List.map_map, profile.names, List.map_map]
    exact source.exportsUnique
  have exported : ∀ exp ∈ target.exports, ∃ s, target.funcSig? exp.funcIdx = some s := by
    intro exp mem
    obtain ⟨name, _, exported⟩ := List.mem_filterMap.mp mem
    cases eq : symbolic.functions.findIdx? (·.name == name) with
    | none => simp [eq] at exported
    | some i =>
      simp only [eq, Option.map_some, Option.some.injEq] at exported
      have bound := (Array.findIdx?_eq_some_iff_getElem.mp eq).choose
      have noImp : symbolic.imports[symbolic.imports.size + i]? = none := Array.getElem?_eq_none (by omega)
      rw [← exported, sig, physicalSignatureAt, noImp, Nat.add_sub_cancel_left, Array.getElem?_eq_getElem bound]
      exact ⟨_, rfl⟩
  change target.checkInterface = _
  have checks : (forIn target.exports PUnit.unit fun exp _ => do
      if (target.funcSig? exp.funcIdx).isNone then throw "unknown function"
      pure (.yield PUnit.unit) : Except String PUnit) = .ok PUnit.unit := by
    apply forIn_ok
    intro exp mem
    obtain ⟨s, found⟩ := exported exp mem
    simp [found, pure, Except.pure]
  simp only [Wasm.Module.checkInterface, show target.globalExports = [] from rfl,
    show target.tableExports = [] from rfl, show target.memoryExports = [] from rfl,
    List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure]
  simp only [Bind.bind, Except.bind, pure, Except.pure] at checks
  erw [checks]
  simp [unique, show target.startFunc = none from rfl, Wasm.Module.checkStart]

private theorem checkCoreFunctionTypes {symbolic : Fir.Wasm.Module} {fn : Function} {f : Wasm.Function}
    {m : Wasm.Module} (expected : m.funcSig? = physicalSignatureAt symbolic)
    (info : AdaptedCoreFunction symbolic fn f) : m.checkFuncStraight f = .ok () := by
  obtain ⟨body, ends, valid, terminal⟩ := info.body
  have typed : PhysicalBody m.funcSig? (fn.params.size + fn.locals.size) body ends := expected ▸ valid
  have localTypes : f.params ++ f.locals = List.replicate (fn.params.size + fn.locals.size) .i32 := by
    rw [info.params, info.locals]
    exact (List.replicate_add ..).symm
  obtain ⟨last, empty, unreach, checked⟩ := physicalTypes typed [(1, some [.i32])] (List.range f.params.length) []
  have evaluation : ∃ final,
      Wasm.Program.checkTypes m (f.params ++ f.locals) f.results [(1, some [.i32])] f.body
        { stack := [], initialized := List.range f.params.length } = .ok (some final) ∧
      final.stack = [] ∧ final.unreachable = true := by
    rw [localTypes, info.results, terminal, checked]
    cases ends with
    | true => exact ⟨last, by simp [terminalMarker, Wasm.Program.checkTypes, pure, Except.pure], empty, unreach⟩
    | false => exact ⟨{ last with stack := [], unreachable := true },
        by simp [terminalMarker, Wasm.Program.checkTypes, Bind.bind, Except.bind, pure, Except.pure], rfl, rfl⟩
  obtain ⟨final, checked, empty, noFallthrough⟩ := evaluation
  unfold Wasm.Module.checkFuncStraight
  rw [info.results]
  simp only [List.length_singleton, info.results] at checked ⊢
  rw [checked]
  simp [Wasm.CheckState.requireArity, noFallthrough, empty, Wasm.checkedCompat,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem corePhysicalValidated (source : CoreProgram program entryName) (profile : CoreModule program symbolic)
    {fns : List Wasm.Function} (aligned : List.Forall₂ (AdaptedCoreFunction symbolic) symbolic.functions.toList fns) :
    (physicalModule symbolic fns).validate = .ok () := by
  have memberInfo (f : Wasm.Function) (member : f ∈ fns) : ∃ fn, AdaptedCoreFunction symbolic fn f := by
    generalize symbolic.functions.toList = fs at aligned
    induction aligned with
    | nil => simp at member
    | @cons hd f' tl ts info _ ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨hd, info⟩
      · exact ih member
  let target := physicalModule symbolic fns
  have signatureEq : target.funcSig? = physicalSignatureAt symbolic := alignedSignatures aligned
  have interface : target.checkInterface = .ok () := physicalInterface source profile signatureEq
  have bound {fn : Function} {f : Wasm.Function} (info : AdaptedCoreFunction symbolic fn f) :
      f.params.length + f.locals.length = fn.params.size + fn.locals.size := by
    simp [info.params, info.locals]
  have refs (f : Wasm.Function) (member : f ∈ fns) :
      ∀ i ∈ f.body.allInstrs, PhysicalRef target (f.params.length + f.locals.length) i := by
    obtain ⟨fn, info⟩ := memberInfo f member
    obtain ⟨body, ends, valid, eq⟩ := info.body
    have known : PhysicalBody target.funcSig? _ _ _ := signatureEq ▸ valid
    rw [bound info, eq, numericTape, List.flatMap_append, ← numericTape (body := body)]
    intro i mem
    rcases List.mem_append.mp mem with earlier | marker
    · exact physicalRefs known i earlier
    · cases ends <;> simp [terminalMarker] at marker
      subst i
      exact .unreachable
  have control (f : Wasm.Function) (member : f ∈ fns) : f.body.checkBranchDepth 0 = .ok () := by
    obtain ⟨fn, info⟩ := memberInfo f member
    obtain ⟨body, ends, valid, eq⟩ := info.body
    rw [eq]
    apply physicalDepth valid
    cases ends <;> rw [terminalMarker, Wasm.Program.checkBranchDepth.eq_def] <;> rfl
  have typecheck (f : Wasm.Function) (member : f ∈ fns) : target.checkFuncStraight f = .ok () := by
    obtain ⟨_, info⟩ := memberInfo f member
    exact checkCoreFunctionTypes signatureEq info
  change target.validate = _
  simp only [Wasm.Module.validate, interface, show target.tables = [] from rfl,
    show target.memory = none from rfl, show target.elements = [] from rfl,
    show target.globals = [] from rfl, show target.gcTypes = [] from rfl,
    show target.dataWithoutMemory = false from rfl, show target.funcs = fns from rfl,
    List.zipIdx_nil, List.forIn_nil, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern (forIn fns PUnit.unit _ : Except String PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      apply forIn_ok
      intro f member
      conv_lhs =>
        pattern (forIn f.body.allInstrs PUnit.unit _ : Except String PUnit)
        tactic =>
          refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
          apply forIn_ok
          intro i mem
          have admissible := refs f member i mem
          cases admissible
          all_goals
            try have outside := Nat.not_le.mpr (‹_ < _› : _ < f.params.length + f.locals.length)
          all_goals
            simp [Wasm.Instruction.gcTypeRefs, Wasm.Instruction.checkBulkMemoryRefs,
              Wasm.Instruction.checkTableSegmentRefs, Wasm.Instruction.checkGlobalRefs,
              Wasm.Instruction.checkLocalRefs, Wasm.Instruction.checkFunctionRefs,
              Wasm.Instruction.checkSimdImmediates, Wasm.Instruction.checkSelectAnnotation,
              Wasm.Instruction.isScalarMemoryAccess, Wasm.Instruction.isSimdMemoryAccess,
              pure, Except.pure, *]
  conv_lhs =>
    pattern (forIn fns PUnit.unit _ : Except String PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      apply forIn_ok
      intro f member
      simp [control f member, typecheck f member]

/-- The production Talos adapter resolves every index and accepts its physical
module, including case chains and direct recursive edges. -/
theorem coreFragmentAdapted (source : CoreProgram program entryName) (profile : CoreModule program symbolic) :
    ∃ target, FirTalos.adapt symbolic = .ok target := by
  obtain ⟨functions, adapted, aligned⟩ := coreAdaptedFunctions source profile
  have targetValid := corePhysicalValidated source profile aligned
  have memory : symbolic.memory = none := congrArg Fir.Wasm.Module.memory profile.shape
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers profile.shape
  have globals : symbolic.globals = #[] := congrArg Fir.Wasm.Module.globals profile.shape
  have noGlobals : FirTalos.globalDecls symbolic = [] := by
    simp [FirTalos.globalDecls, Module.cacheGlobalKinds, init, globals]
  let target : FirTalos.AdaptedModule := {
    wasmModule := physicalModule symbolic functions
    sourceMap := { functionOrigins := symbolic.imports.map (FirTalos.FunctionOrigin.import ·.key) ++
      symbolic.functions.map (FirTalos.FunctionOrigin.definition ·.name) } }
  refine ⟨target, ?_⟩
  simp only [FirTalos.adapt, coreFragmentValidated source profile, adapted, memory, noGlobals,
    Option.map_none, Option.toList_none, List.filterMap_nil, pure, Except.pure, Bind.bind, Except.bind]
  change (match (physicalModule symbolic functions).validate with
    | .ok _ => _
    | .error error => throw (FirTalos.AdapterError.targetValidation error)) = _
  rw [targetValid]
  rfl

private theorem resolveCoreImports (ops : List RuntimeOp) (typed : ∀ op ∈ ops, CoreRuntimeOp op)
    (exts : List Fir.Wasm.Import) (ext : exts = [] ∨ exts = [additionImport]) (start index : Nat) :
    ∃ hosts, resolveImports index ((ops.zipIdx start).map (fun (op, i) => runtimeImport i op) ++ exts) = .ok hosts := by
  induction ops generalizing index start with
  | nil => rcases ext with rfl | rfl <;> exact ⟨_, rfl⟩
  | cons op rest ih =>
    obtain ⟨hosts, resolved⟩ := ih (fun op mem => typed op (List.mem_cons_of_mem _ mem)) (start + 1) (index + 1)
    have checked := typed op (by simp)
    have good := checked.wellFormed
    simp only [List.zipIdx_cons, List.map_cons, List.cons_append, resolveImports]
    have resolveHead : ∃ hostFn,
        hostFn? op = some hostFn ∧ hostFn.params = op.signature.params.toList.map FirTalos.abiKind ∧
          hostFn.results = op.signature.results.toList.map FirTalos.abiKind := by
      cases checked <;> exact ⟨_, rfl, rfl, rfl⟩
    obtain ⟨hostFn, host, params, results⟩ := resolveHead
    have mapped : (op.signature.params.toList.map FirTalos.abiKind) =
        List.replicate op.signature.params.toList.length .i32 :=
      List.map_eq_replicate_iff.mpr fun k mem =>
        (objectKindFacts (Array.all_eq_true'.mp (runtimeObjectParams checked) k (Array.mem_toList_iff.mp mem))).2.2
    have laneList (n : Nat) : ((List.replicate n Wasm.ValueType.i32) == (List.replicate n .i32)) = true := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ]
        change ((Wasm.ValueType.i32 == .i32) && (List.replicate n Wasm.ValueType.i32 == List.replicate n Wasm.ValueType.i32)) = true
        rw [ih]
        rfl
    have resultBEq : ((op.signature.results.toList.map FirTalos.abiKind) ==
        (op.signature.results.toList.map FirTalos.abiKind)) = true := by cases checked <;> rfl
    have paramBEq : ((op.signature.params.toList.map FirTalos.abiKind) ==
        (op.signature.params.toList.map FirTalos.abiKind)) = true := by rw [mapped]; exact laneList _
    simp only [runtimeImport, good, host, params, results, beq_self_eq_true,
      bne, paramBEq, resultBEq, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, pure, Except.pure]
    refine ⟨{ key := .runtime op, function := hostFn } :: hosts, ?_⟩
    erw [resolved]

/-- The adapter's runtime and `Nat.add` imports resolve in the production host
order. Actual external responses are supplied by the execution contract. -/
theorem coreFragmentResolved (source : CoreProgram program entryName) (profile : CoreModule program symbolic) :
    ∃ hosts, resolveHosts symbolic = .ok hosts := by
  let ops := symbolic.runtimeOperations
  have ordering : (ops.mapIdx runtimeImport).toList = ops.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
    apply List.ext_getElem <;> simp [List.getElem_zipIdx]
  obtain ⟨hosts, resolved⟩ := resolveCoreImports ops.toList
    (fun op mem => profile.operations op (Array.mem_toList_iff.mp mem)) (coreExternalImports program).toList
    ((externalRows source).imp (congrArg Array.toList) (congrArg Array.toList)) 0 0
  dsimp only [ops] at ordering resolved
  refine ⟨{ hosts }, ?_⟩
  simp only [resolveHosts, coreFragmentValidated source profile, layoutImports profile,
    Array.toList_append, ordering, resolved, Bind.bind, Except.bind, pure, Except.pure]

/-- Every Tier 2 program with canonical annotations is accepted by the exact
production lowering, symbolic validator, Talos adapter, and host resolver. -/
theorem coreFragmentCompilerAcceptance
    (source : CoreProgram program entryName) (canonical : CanonicalCoreProgram program) :
    program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧
    cachedDeclarationNames program = #[] ∧
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts := by
  have supported := coreWasmSupported source canonical
  obtain ⟨symbolic, lowered, profile⟩ := coreFragmentLowering source canonical
  obtain ⟨target, adapted⟩ := coreFragmentAdapted source profile
  obtain ⟨hosts, resolved⟩ := coreFragmentResolved source profile
  exact ⟨source.namesUnique, supported.impureHygienic, supported, coreCacheEmpty source,
    symbolic, target, hosts, lowered, coreFragmentValidated source profile, adapted, resolved⟩

namespace Examples

private abbrev obj := LCNF.ImpureType.tobject

private def param (name : Name) : LCNF.Param .impure :=
  { fvarId := ⟨name⟩, binderName := name, type := obj, borrow := true }

private def bind (name : Name) (value : LCNF.LetValue .impure) (next : LCNF.Code .impure) : LCNF.Code .impure :=
  .let { fvarId := ⟨name⟩, binderName := name, type := obj, value } next

private def declaration (name : Name) (params : Array (LCNF.Param .impure))
    (value : LCNF.DeclValue .impure) (recursive := false) : LCNF.Decl .impure :=
  { name, params, type := obj, levelParams := [], value, recursive, inlineAttr? := none }

private def ctor (name : Name) (tag fields : Nat) : LCNF.CtorInfo :=
  { name, cidx := tag, size := fields, usize := 0, ssize := 0 }

/-- Name of the option-match entry in the example declaration group. -/
def optionPairEntry : Name := .num .anonymous 1

private def makePairName : Name := .num .anonymous 2

/-- An option match reads its field and calls the helper that constructs a pair. -/
def optionPairProgram : ImpureProgram :=
  let input : FVarId := ⟨`input⟩
  let value : FVarId := ⟨`value⟩
  let zero : FVarId := ⟨`zero⟩
  let helper := declaration makePairName #[param `value] (.code <|
    bind `zero (.lit (.nat 0)) <|
    bind `pair (.ctor (ctor ``Prod.mk 0 2) #[.fvar value, .fvar zero]) <|
    .return ⟨`pair⟩)
  let inspect := declaration optionPairEntry #[param `input] (.code <| .cases
    ⟨``Option, obj, input, #[
      .ctorAlt (ctor ``Option.some 1 1) (bind `item (.oproj 0 input) <|
        bind `somePair (.fap makePairName #[.fvar ⟨`item⟩]) <| .return ⟨`somePair⟩),
      .default (bind `fallback (.lit (.nat 0)) <|
        bind `nonePair (.fap makePairName #[.fvar ⟨`fallback⟩]) <| .return ⟨`nonePair⟩)]⟩)
  ⟨#[inspect, helper]⟩

/-- Length of a list, with a direct self-call on the projected tail and a
binary `Nat.add` call after it returns. -/
def recursiveLengthProgram : ImpureProgram :=
  let input : FVarId := ⟨`input⟩
  let length := declaration `listLength #[param `input] (.code <| .cases
    ⟨``List, obj, input, #[
      .ctorAlt (ctor ``List.cons 1 2) (bind `tail (.oproj 1 input) <|
        bind `rest (.fap `listLength #[.fvar ⟨`tail⟩]) <|
        bind `one (.lit (.nat 1)) <|
        bind `total (.fap ``Nat.add #[.fvar ⟨`rest⟩, .fvar ⟨`one⟩]) <| .return ⟨`total⟩),
      .default (bind `zero (.lit (.nat 0)) <| .return ⟨`zero⟩)]⟩) true
  let addition := declaration ``Nat.add #[param `left, param `right]
    (.extern { entries := [.standard `all "lean_nat_add"] })
  ⟨#[length, addition]⟩

theorem optionPairCompilerAcceptance :
    optionPairProgram.NamesUnique ∧ optionPairProgram.ImpureHygienic ∧ WasmSupported optionPairProgram ∧
    cachedDeclarationNames optionPairProgram = #[] ∧
    ∃ symbolic target hosts,
      lowerSupported optionPairProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts :=
  coreFragmentCompilerAcceptance (program := optionPairProgram) (entryName := optionPairEntry)
    (by decide +kernel) (by decide +kernel)

theorem recursiveLengthCompilerAcceptance :
    recursiveLengthProgram.NamesUnique ∧ recursiveLengthProgram.ImpureHygienic ∧ WasmSupported recursiveLengthProgram ∧
    cachedDeclarationNames recursiveLengthProgram = #[] ∧
    ∃ symbolic target hosts,
      lowerSupported recursiveLengthProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts :=
  coreFragmentCompilerAcceptance (program := recursiveLengthProgram) (entryName := `listLength)
    (by decide +kernel) (by decide +kernel)

end Examples
end FirBlueprint.Targets.CoreFragment
