import FirBlueprint.Targets.ArrayFragmentLowering
import FirBlueprint.Targets.CoreFragmentAcceptance
import FirBlueprint.Targets.NatFragmentAcceptance

/-! Universal symbolic validation, Talos adaptation, and host resolution for the array fragment. -/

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

open FirBlueprint.Contracts.ArrayFragment
open FirBlueprint.Targets.CoreFragment (ObjectLocal CoreRuntimeOp CallAvailable coreObjectCompatible)
open private FirBlueprint.Targets.CoreFragment.runtimeKeyMember
  FirBlueprint.Targets.CoreFragment.runtimeNamesNodup
  FirBlueprint.Targets.CoreFragment.validateCoreOperations
  FirBlueprint.Targets.CoreFragment.forIn_ok
  FirBlueprint.Targets.CoreFragment.indexDeclarationLookup
  FirBlueprint.Targets.CoreFragment.declNameOfLookup
  FirBlueprint.Targets.CoreFragment.symbolicStep
  FirBlueprint.Targets.CoreFragment.objectSingleton
  FirBlueprint.Targets.CoreFragment.popObjectStack
  FirBlueprint.Targets.CoreFragment.indexedObjectLocal
  FirBlueprint.Targets.CoreFragment.physicalSignature
  FirBlueprint.Targets.CoreFragment.physicalSignatureAt
  FirBlueprint.Targets.CoreFragment.numericNamedSlot
  FirBlueprint.Targets.CoreFragment.physicalLocalSlot
  FirBlueprint.Targets.CoreFragment.explicitTerminal
  FirBlueprint.Targets.CoreFragment.applyObjectCall
  FirBlueprint.Targets.CoreFragment.emptyResultTypes
  FirBlueprint.Targets.CoreFragment.numericTape
  FirBlueprint.Targets.CoreFragment.terminalMarker
  FirBlueprint.Targets.CoreFragment.physicalModule
  from FirBlueprint.Targets.CoreFragmentAcceptance
open private Lean.Name.escape Lean.Name.toStringWithSep.maybeEscape
  Lean.Name.toStringWithToken.maybePseudoSyntax from Init.Data.ToString.Name
open private FirBlueprint.Targets.CoreFragment.parameterKinds from FirBlueprint.Targets.CoreFragmentLowering

namespace FirBlueprint.Targets.ArrayFragment

open NatFragment (additionImport objectRows)

variable {program : ImpureProgram} {entryName : Name} {symbolic : Fir.Wasm.Module}

theorem arrayNamesNodup (source : ArrayProgram program entryName) :
    (program.decls.toList.map (·.name)).Nodup := by
  simpa only [List.nodup_iff_pairwise_ne, List.pairwise_map, Fir.LeanIR.Program.NamesUnique] using source.namesUnique

theorem sameDeclaration (source : ArrayProgram program entryName)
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
  exact go _ (arrayNamesNodup source) leftMem rightMem

private theorem layoutImports (profile : ArrayModule program symbolic) :
    symbolic.imports = symbolic.runtimeOperations.mapIdx runtimeImport ++ arrayExternalImports program := by
  have ops := congrArg Fir.Wasm.Module.runtimeOperations profile.shape
  have imports := congrArg Fir.Wasm.Module.imports profile.shape
  rw [ops]
  exact imports

theorem layoutExports (profile : ArrayModule program symbolic) :
    symbolic.exports = symbolic.functions.map (·.name) :=
  congrArg Fir.Wasm.Module.exports profile.shape

private theorem importedRuntime (profile : ArrayModule program symbolic) {op : RuntimeOp}
    (member : op ∈ symbolic.runtimeOperations) :
    ∃ i, symbolic.imports[i]? = some (runtimeImport i op) := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  refine ⟨i, ?_⟩
  simp [layoutImports profile, Array.getElem?_append_left, hi]

private theorem shapeDeclNames (source : ArrayProgram program entryName) (profile : ArrayModule program symbolic) :
    ((symbolic.imports.filterMap (·.declaration?)) ++ symbolic.functions.map (·.name)).toList.Nodup := by
  have names : (arrayExternalImports program).toList.filterMap (·.declaration?) =
      (program.decls.toList.filter (fun d => !isCodeDecl d)).map (·.name) := by
    simp only [arrayExternalImports, Array.toList_map, Array.toList_filter,
      List.filterMap_map, Function.comp_def]
    rw [← List.filterMap_eq_map']
    apply List.filterMap_congr rfl
    intro d member
    rfl
  have runtime : (symbolic.runtimeOperations.mapIdx runtimeImport).toList.filterMap (·.declaration?) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro imp member
    obtain ⟨i, _, rfl⟩ := FirBlueprint.Targets.CoreFragment.runtimeKeyMember (Array.mem_toList_iff.mp member)
    rfl
  simp only [layoutImports profile, Array.toList_append, Array.toList_filterMap,
    List.filterMap_append, Array.toList_map, runtime, List.nil_append, names, profile.names]
  rw [List.nodup_append]
  have unique := arrayNamesNodup source
  refine ⟨((List.filter_sublist ..).map _).nodup unique, ((List.filter_sublist ..).map _).nodup unique, ?_⟩
  intro x hx y hy eq
  obtain ⟨d, md, dx⟩ := List.mem_map.mp hx
  obtain ⟨e, me, ey⟩ := List.mem_map.mp hy
  have head := List.mem_filter.mp md
  have tail := List.mem_filter.mp me
  have same := sameDeclaration source head.1 tail.1 (dx.trans (eq.trans ey.symm))
  simp [same, tail.2] at head

private theorem checkedImportPrefix (ops : List RuntimeOp) (exts : List Fir.Wasm.Import)
    (start offset : Nat)
    (external : ∀ i, validateImportPrefix [] exts i = .ok ()) :
    let rows := (ops.zipIdx start).map fun (op, i) => runtimeImport i op
    validateImportPrefix rows (rows ++ exts) offset = .ok () := by
  induction ops generalizing start offset with
  | nil => exact external offset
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


private theorem allowedExternal (source : ArrayProgram program entryName)
    {d : LCNF.Decl .impure} (member : d ∈ program.decls.toList) (ext : isCodeDecl d = false) :
    d.name = ``Nat.add ∨ d.name = ``Array.emptyWithCapacity ∨ d.name = ``Array.push ∨
      d.name = ``Array.size ∨ d.name = ``Array.get!Internal := by
  cases value : d.value with
  | code _ => simp [isCodeDecl, value] at ext
  | extern _ =>
    have h := (source.declarations d member).2.2
    rw [value] at h
    rcases h with nat | arr
    · exact .inl nat.1
    · unfold arrayArity? at arr
      split at arr
      · simp only [Bool.or_eq_true, beq_iff_eq] at *
        aesop
      · split at arr
        · exact .inr (.inr (.inl (beq_iff_eq.mp (by assumption))))
        · split at arr
          · exact .inr (.inr (.inr (.inr (beq_iff_eq.mp (by assumption)))))
          · contradiction

private theorem externalKeys (source : ArrayProgram program entryName) :
    ((arrayExternalImports program).toList.map (·.key)).Nodup := by
  have unique := ((List.filter_sublist (p := fun d : LCNF.Decl .impure => !isCodeDecl d)).map
    (fun d => d.name)).nodup (arrayNamesNodup source)
  simp only [arrayExternalImports, Array.toList_map, Array.toList_filter, List.map_map, arrayImport,
    Function.comp_def]
  simpa only [List.map_map, Function.comp_def] using unique.map (fun _ _ h => ImportKey.external.inj h)

private def unquote (s : String) : List Char :=
  s.toList.filter (fun c => c != '«' && c != '»')

private theorem unquoteAppend (a b : String) : unquote (a ++ b) = unquote a ++ unquote b := by
  simp [unquote, String.toList_append]

private theorem unquoteEscaped (s : String) : unquote (Lean.Name.escape s) = unquote s := by
  simp [Lean.Name.escape, unquoteAppend, unquote, idBeginEscape, idEndEscape,
    String.toList_append, List.filter_append]

private theorem unquotePart (s : String) : unquote ((Name.escapePart s false).getD s) = unquote s := by
  unfold Name.escapePart
  split <;> try exact unquoteEscaped s
  split <;> try rfl
  split <;> first | rfl | exact unquoteEscaped s

private theorem unquoteRenderedPair (head tail : String) :
    unquote ((Name.str (.str .anonymous head) tail).toString) = unquote (head ++ "." ++ tail) := by
  unfold Name.toString Name.toStringWithToken
  generalize he : (true && !(Name.str (.str .anonymous head) tail).isInaccessibleUserName &&
    !(Name.str (.str .anonymous head) tail).hasMacroScopes &&
    !Lean.Name.toStringWithToken.maybePseudoSyntax (Name.str (.str .anonymous head) tail)) = flag
  cases flag <;>
    simp [Name.toStringWithSep, Lean.Name.toStringWithSep.maybeEscape, unquoteAppend, unquotePart]

private theorem externalNames (source : ArrayProgram program entryName) :
    ((arrayExternalImports program).toList.map (fun imp => (imp.moduleName, imp.itemName))).Nodup := by
  have unique := ((List.filter_sublist (p := fun d : LCNF.Decl .impure => !isCodeDecl d)).map
    (fun d => d.name)).nodup (arrayNamesNodup source)
  rw [List.nodup_iff_eq_of_getElem_eq] at unique ⊢
  intro i j hi hj eq
  let ds := program.decls.toList.filter (fun d => !isCodeDecl d)
  have size : (arrayExternalImports program).toList.length = ds.length := by simp [arrayExternalImports, ds]
  have hi' : i < ds.length := by simpa [size] using hi
  have hj' : j < ds.length := by simpa [size] using hj
  apply unique (i := i) (j := j) (by simpa using hi') (by simpa using hj')
  have named : ds[i].name.toString = ds[j].name.toString := by
    simpa [arrayExternalImports, arrayImport, ds] using congrArg Prod.snd eq
  simp only [List.getElem_map]
  have mi := List.mem_filter.mp (List.getElem_mem (l := ds) hi')
  have mj := List.mem_filter.mp (List.getElem_mem (l := ds) hj')
  have li := allowedExternal source mi.1 (by simpa using mi.2)
  have lj := allowedExternal source mj.1 (by simpa using mj.2)
  generalize ds[i].name = left at *
  generalize ds[j].name = right at *
  rcases li with rfl | rfl | rfl | rfl | rfl <;>
    rcases lj with rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exfalso
      have same := congrArg unquote named
      rw [unquoteRenderedPair, unquoteRenderedPair] at same
      exact (by decide : _ ≠ _) same

private theorem validateExternalImports (canonical : CanonicalArrayProgram program) (index : Nat) :
    validateImportPrefix [] (arrayExternalImports program).toList index = .ok () := by
  simp only [arrayExternalImports, Array.toList_map, Array.toList_filter]
  have go (ds : List (LCNF.Decl .impure)) (members : ∀ d ∈ ds, d ∈ program.decls.toList) (index : Nat) :
      validateImportPrefix [] (ds.map arrayImport) index = .ok () := by
    induction ds generalizing index with
    | nil => rfl
    | cons hd rest ih =>
      have signature := externalSignature (canonical hd (members hd (by simp)))
      have next := ih (fun d h => members d (List.mem_cons_of_mem _ h)) (index + 1)
      have signatureEq : ((arrayImport hd).signature == (arrayImport hd).signature) = true := by simp
      rw [List.map_cons, validateImportPrefix]
      change (match (ExternalTypes.mk (hd.params.map (·.type)) hd.type).signature with
        | .error _ => throw (SymbolicError.invalidExternalImport index)
        | .ok sig => if (sig == (arrayImport hd).signature) = true then
            validateImportPrefix [] (rest.map arrayImport) (index + 1)
          else throw (SymbolicError.invalidExternalImport index)) = _
      rw [signature]
      simpa only [signatureEq, ↓reduceIte] using next
  exact go _ (fun d mem => (List.mem_filter.mp mem).1) index

private theorem arrayShape (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic) :
    validateModuleShapeWithIndex symbolic.checkIndex symbolic = .ok () := by
  let ops := symbolic.runtimeOperations
  let funcs := symbolic.functions
  have keys : (symbolic.imports.map (·.key)).toList.Nodup := by
    rw [layoutImports profile]
    simp only [Array.map_append, Array.toList_append, Array.toList_map, List.nodup_append]
    refine ⟨?_, externalKeys source, ?_⟩
    · have extended := importKeysNodup ops profile.operationsUnique
      exact (List.nodup_append.mp (by simpa only [Array.map_append, Array.toList_append, Array.toList_map] using extended)).1
    · intro a ha b hb eq
      obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, _, rfl⟩ := FirBlueprint.Targets.CoreFragment.runtimeKeyMember (Array.mem_toList_iff.mp rowMem)
      obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp hb
      obtain ⟨d, _, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp rowMem)
      cases eq
  have names : (symbolic.imports.map (fun imp => (imp.moduleName, imp.itemName))).toList.Nodup := by
    rw [layoutImports profile]
    simp only [Array.map_append, Array.toList_append, Array.toList_map, List.nodup_append]
    refine ⟨FirBlueprint.Targets.CoreFragment.runtimeNamesNodup ops profile.operations, externalNames source, ?_⟩
    intro name member other otherMem eq
    obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, _, rfl⟩ := FirBlueprint.Targets.CoreFragment.runtimeKeyMember (Array.mem_toList_iff.mp rowMem)
    obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp otherMem
    obtain ⟨d, _, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp rowMem)
    exact (by decide : "fir" ≠ "lean.extern") (congrArg Prod.fst eq)
  have functionsUnique : (funcs.map Function.name).toList.Nodup := by
    rw [Array.toList_map, profile.names]
    exact ((List.filter_sublist ..).map _).nodup (arrayNamesNodup source)
  have moduleDecls := noDuplicate _ (shapeDeclNames source profile)
  have importsUnique := noDuplicate _ keys
  have importNames := noDuplicate _ names
  have fnUnique := noDuplicate _ functionsUnique
  have prefixCheck : validateImportPrefix (ops.mapIdx runtimeImport).toList symbolic.imports.toList 0 = .ok () := by
    have eq : (ops.mapIdx runtimeImport).toList =
        ops.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
      apply List.ext_getElem <;> simp [List.getElem_zipIdx]
    rw [layoutImports profile, Array.toList_append, eq]
    exact checkedImportPrefix _ _ 0 0 (validateExternalImports canonical)
  have opChecks := FirBlueprint.Targets.CoreFragment.validateCoreOperations ops.toList (fun op mem => profile.operations op (Array.mem_toList_iff.mp mem)) 0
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
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro op mem
      have valid := profile.operations op (Array.mem_toList_iff.mp mem)
      simp only [valid.noClosureTarget, valid.noClosureDescriptor]
  simp only []
  conv_lhs =>
    pattern (forIn (symbolic.functions.map Function.name) PUnit.unit _ : Except SymbolicError PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      rw [← Array.forIn_toList]
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro name mem
      have known := ownExports name (Array.mem_toList_iff.mp mem)
      exact ite_eq_left known
  rfl

theorem importOfExtern (profile : ArrayModule program symbolic) {d : LCNF.Decl .impure}
    (member : d ∈ program.decls.toList) (isExtern : isCodeDecl d = false) :
    arrayImport d ∈ symbolic.imports := by
  rw [layoutImports profile]
  apply Array.mem_append.mpr
  right
  apply Array.mem_map.mpr
  exact ⟨d, Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp member, by simp [isExtern]⟩, rfl⟩

theorem importedDecl (profile : ArrayModule program symbolic) {row : Fir.Wasm.Import} {name : Name}
    (member : row ∈ symbolic.imports) (named : row.declaration? = some name) :
    ∃ d ∈ program.decls.toList, !isCodeDecl d = true ∧ row = arrayImport d ∧ name = d.name := by
  rw [layoutImports profile, Array.mem_append] at member
  rcases member with rowMem | external
  · obtain ⟨i, _, rfl⟩ := FirBlueprint.Targets.CoreFragment.runtimeKeyMember rowMem
    cases named
  · obtain ⟨d, member, rfl⟩ := Array.mem_map.mp external
    obtain ⟨member, ext⟩ := Array.mem_filter.mp member
    exact ⟨d, Array.mem_toList_iff.mpr member, ext, rfl, (Option.some.inj named).symm⟩

private theorem objectParams {d : LCNF.Decl .impure} {fn : Function} (info : ArrayFunction program d fn) :
    fn.signature.params = Array.replicate d.params.size .tobject := by
  rw [Function.signature, info.params]
  apply Array.toList_inj.mp
  simp [objectRows, paramIds, List.map_map, Function.comp_def]

private theorem executableFunction (profile : ArrayModule program symbolic)
    {d : LCNF.Decl .impure} (member : d ∈ program.decls.toList) (hasCode : isCodeDecl d = true) :
    ∃ fn ∈ symbolic.functions, fn.name = d.name := by
  have memberName : d.name ∈ symbolic.functions.toList.map Function.name := by
    rw [profile.names]
    exact List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨member, hasCode⟩, rfl⟩
  obtain ⟨fn, mem, named⟩ := List.mem_map.mp memberName
  exact ⟨fn, Array.mem_toList_iff.mp mem, named⟩

theorem noImportForCode (source : ArrayProgram program entryName) (profile : ArrayModule program symbolic)
    {d : LCNF.Decl .impure} (member : d ∈ program.decls.toList) (hasCode : isCodeDecl d = true) :
    symbolic.imports.find? (·.declaration? == some d.name) = none := by
  apply Array.find?_eq_none.mpr
  intro row occurs hit
  obtain ⟨ext, extMem, isExt, _, name⟩ := importedDecl profile occurs (beq_iff_eq.mp hit)
  have eq := sameDeclaration source member extMem name
  simp [← eq, hasCode] at isExt


theorem linkedNamedSignature (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic)
    {name : Name} {d : LCNF.Decl .impure} {params : Array AbiKind}
    (found : program.findDecl? name = some d)
    (kinds : declarationParameterKinds? program d = some params) :
    ∃ sig out, symbolic.callSignature? (.declaration name) = some sig ∧
      sig.params = params ∧ sig.results = #[out] ∧ out.isObjectLike = true := by
  have member := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
  have named := FirBlueprint.Targets.CoreFragment.declNameOfLookup found
  subst name
  cases hasCode : d.value with
  | extern data =>
    have imported := importOfExtern profile member (by simp [isCodeDecl, hasCode])
    let pred := fun row : Fir.Wasm.Import => row.declaration? == some d.name
    have present : (symbolic.imports.find? pred).isSome = true := by
      exact Array.find?_isSome.mpr ⟨arrayImport d, imported, by simp [pred, arrayImport, Import.declaration?]⟩
    cases rowEq : symbolic.imports.find? pred with
    | none => simp [rowEq] at present
    | some row =>
      have occurs := Array.mem_of_find?_eq_some rowEq
      have hit : row.declaration? = some d.name := beq_iff_eq.mp (Array.find?_some (p := pred) rowEq)
      obtain ⟨ext, extMem, _, eq, name⟩ := importedDecl profile occurs hit
      have same := sameDeclaration source member extMem name
      subst ext
      subst row
      have absolute := externalParameterKinds (program := program) (canonical d member) hasCode
      rw [kinds] at absolute
      exact ⟨_, .tobject, by simpa only [Module.callSignature?, pred, rowEq], (Option.some.inj absolute).symm, rfl, rfl⟩
  | code body =>
    have yes : isCodeDecl d = true := by simp [isCodeDecl, hasCode]
    have absent := noImportForCode source profile member yes
    obtain ⟨fn, fnMem, fnName⟩ := executableFunction profile member yes
    have present : (symbolic.functions.find? (·.name == d.name)).isSome = true :=
      Array.find?_isSome.mpr ⟨fn, fnMem, by simp [fnName]⟩
    cases fnEq : symbolic.functions.find? (·.name == d.name) with
    | none => simp [fnEq] at present
    | some selected =>
      have selectedName : selected.name = d.name :=
        beq_iff_eq.mp (Array.find?_some (p := fun (fn : Function) => fn.name == d.name) fnEq)
      obtain ⟨src, srcMem, _, info⟩ := profile.functions selected (Array.mem_of_find?_eq_some fnEq)
      have eq := sameDeclaration source srcMem member (info.name.symm.trans selectedName)
      subst src
      obtain ⟨result, _, out, object⟩ := info.result
      have parameters := FirBlueprint.Targets.CoreFragment.parameterKinds (codeParameterABI source canonical member hasCode)
      rw [kinds] at parameters
      exact ⟨selected.signature, result, by simp [Module.callSignature?, absent, fnEq],
        (objectParams info).trans (Option.some.inj parameters).symm, out, object⟩

private theorem linkedRuntimeSignature (profile : ArrayModule program symbolic) {op : RuntimeOp}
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


private theorem linkedValueSignature (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic)
    {target : CallTarget} {inputs : List OperandRead} (call : ArrayValueCall program target inputs)
    (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
    ∃ sig out, symbolic.checkIndex.callSignature? target = some sig ∧
      List.Forall₂ OperandRead.Matches inputs sig.params.toList ∧
      sig.results = #[out] ∧ out.isObjectLike = true := by
  cases call with
  | runtime op paired result =>
    exact ⟨_, .tobject, linkedRuntimeSignature profile available, paired, result, rfl⟩
  | named found kinds paired =>
    obtain ⟨sig, out, linked, params, result, object⟩ := linkedNamedSignature source canonical profile found kinds
    exact ⟨sig, out, (FirBlueprint.Targets.CoreFragment.indexDeclarationLookup _ _).trans linked, by simpa [params] using paired, result, object⟩

private theorem popMatching (name : Name) {reads : List OperandRead} {expected : List AbiKind}
    (paired : List.Forall₂ OperandRead.Matches reads expected) :
    popKinds name (reads.map OperandRead.kind) expected = .ok [] := by
  have size : (reads.map OperandRead.kind).length = expected.length := by simpa using paired.length_eq
  have valid : ((reads.map OperandRead.kind).zip expected).all
      (fun (actual, expected) => actual.leanCompatible expected) = true := by
    clear size
    induction paired with
    | nil => rfl
    | cons head _ ih =>
      change (_ && _) = true
      exact Bool.and_eq_true_iff.mpr ⟨head, ih⟩
  simp [popKinds, size, stackMatches, valid, Bind.bind, Except.bind, pure, Except.pure]

private theorem symbolicReadPrefix (context : CheckContext) (rows : List OperandRead)
    (read : ∀ row ∈ rows, match row with
      | .object r => context.localKind? r.1 = some r.2
      | .erased => True)
    (stack : OperandStack) (rest : List Instruction) :
    checkInstructions context (some stack) (readOperands rows ++ rest) =
      checkInstructions context (some (stack ++ rows.map OperandRead.kind)) rest := by
  induction rows generalizing stack with
  | nil => simp [readOperands]
  | cons row tl ih =>
    have readOne : checkInstruction context (some stack) row.instruction =
        .ok { fallthrough := some (stack ++ [row.kind]) } := by
      have item := read row (by simp)
      cases row with
      | object r =>
        rw [OperandRead.instruction, FirBlueprint.Targets.symbolicValidatorLocalGet, item]
        rfl
      | erased =>
        rw [OperandRead.instruction, checkInstruction]
        rfl
    simp only [readOperands, List.map_cons, List.cons_append, FirBlueprint.Targets.CoreFragment.symbolicStep readOne]
    simpa only [readOperands, List.append_assoc, List.singleton_append] using
      ih (fun row mem => read row (List.mem_cons_of_mem _ mem)) (stack ++ [row.kind])

private theorem arrayBodyChecked (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic)
    {locals : LocalKinds} {body : List Instruction}
    (valid : ArrayBody program locals (· ∈ symbolic.runtimeOperations) body)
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
    obtain ⟨sig, out, found, matching, outKind, outObject⟩ := linkedValueSignature source canonical profile call available
    have pop := popMatching ctx.function.name matching
    have setPop := FirBlueprint.Targets.CoreFragment.popObjectStack ctx.function.name [out] [storeRow.2] rfl
      (FirBlueprint.Targets.CoreFragment.objectSingleton _ outObject) (FirBlueprint.Targets.CoreFragment.objectSingleton _ store.2)
    have called : checkInstruction ctx (some (inputs.map OperandRead.kind)) (.call target) =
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
    have loaded : ∀ row ∈ inputs, match row with
        | .object r => ctx.localKind? r.1 = some r.2
        | .erased => True := by
      intro row mem
      cases row with
      | object r => exact localKind r (reads _ mem)
      | erased => trivial
    rw [List.append_assoc, symbolicReadPrefix ctx inputs loaded]
    simp only [List.nil_append, List.cons_append, FirBlueprint.Targets.CoreFragment.symbolicStep called, FirBlueprint.Targets.CoreFragment.symbolicStep stored, ih]
  | @branch row read tag linked yes no _ _ ihYes ihNo =>
    have tagSig : ctx.callSignature? (.runtime .getTag) = some (RuntimeOp.getTag.signature) :=
      (calls (.runtime .getTag) linked).trans (linkedRuntimeSignature profile linked)
    have readOne : checkInstruction ctx (some []) (.localGet row.1) =
        .ok { fallthrough := some [row.2] } := by
      rw [FirBlueprint.Targets.symbolicValidatorLocalGet, localKind row read]
      rfl
    have pop := FirBlueprint.Targets.CoreFragment.popObjectStack ctx.function.name [row.2] [.tobject] rfl
      (FirBlueprint.Targets.CoreFragment.objectSingleton _ read.2) (FirBlueprint.Targets.CoreFragment.objectSingleton _ rfl)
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
    simp only [FirBlueprint.Targets.CoreFragment.symbolicStep readOne, FirBlueprint.Targets.CoreFragment.symbolicStep readTag, FirBlueprint.Targets.CoreFragment.symbolicStep constant,
      FirBlueprint.Targets.CoreFragment.symbolicStep comparison, FirBlueprint.Targets.CoreFragment.symbolicStep branch, checkInstructions_nil]

private theorem arrayBodyNoLabels {locals : LocalKinds} {available : RuntimeOp → Prop} {body : List Instruction}
    (valid : ArrayBody program locals available body) : collectLabels body = [] := by
  have reads (rows : List OperandRead) : (readOperands rows).flatMap collectLabelsInstruction = [] := by
    induction rows with
    | nil => rfl
    | cons row rest ih => cases row <;> simpa [readOperands, OperandRead.instruction, collectLabelsInstruction] using ih
  induction valid with
  | ret => simp [collectLabels_eq_flatMap, collectLabelsInstruction]
  | unreachable => simp [collectLabels_eq_flatMap, collectLabelsInstruction]
  | letCall read call linked store next ih =>
    simp only [collectLabels_eq_flatMap] at ih ⊢
    simp [List.flatMap_append, reads, collectLabelsInstruction, ih]
  | branch read tag linked _ _ hy hn =>
    rw [collectLabels_eq_flatMap]
    simp [collectLabelsInstruction, hy, hn]

private theorem coreValidatedFunction (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic)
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
    exact FirBlueprint.Targets.CoreFragment.indexedObjectLocal _ info.distinctLocals read _
  have checked := arrayBodyChecked source canonical profile (profile.bodies fn member) ctx indexed (fun _ _ => rfl) object result
  have unique : (rows.map (·.fst)).toList.Nodup := by
    exact (by simpa only [Array.toList_map, List.map_map, Function.comp_def] using info.distinctLocals :
      ((rows.map (·.fst)).toList.map FVarId.name).Nodup).of_map _
  have labels := arrayBodyNoLabels (profile.bodies fn member)
  dsimp only [ctx, rows, idx] at checked unique
  simp only [validateFunctionWithIndex, noDuplicate _ unique, labels,
    show firstDuplicateIndexed? (([] : List FVarId).toArray) = none from rfl,
    ← Array.foldl_toList, pure, Except.pure, Bind.bind, Except.bind]
  erw [checked]
  rfl

theorem arrayFragmentValidated (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic) :
    validateModule symbolic = .ok () := by
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers profile.shape
  have lazy : validateLazyCacheInitializers symbolic = .ok () := by
    simp [validateLazyCacheInitializers, Fir.Wasm.Module.lazyCacheInitializersValid, init, listAllUnique,
      pure, Except.pure]
  simp only [validateModule, arrayShape source canonical profile, lazy, Bind.bind, Except.bind]
  exact arrayForM_ok _ _ (coreValidatedFunction source canonical profile)

private theorem numericRuntimeSlot (profile : ArrayModule program symbolic) {op : RuntimeOp}
    (member : op ∈ symbolic.runtimeOperations) :
    ∃ i, FirTalos.callIndex? symbolic (.runtime op) = some i ∧
      FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic i = some (FirBlueprint.Targets.CoreFragment.physicalSignature op.signature) := by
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
      · obtain ⟨j, _, rfl⟩ := FirBlueprint.Targets.CoreFragment.runtimeKeyMember runtime
        simp [runtimeImport, Import.operation?] at selects
        simp [runtimeImport, selects]
      · obtain ⟨_, _, rfl⟩ := Array.mem_map.mp external
        cases selects
    exact ⟨slot, by simpa [FirTalos.callIndex?, FirTalos.findImportTarget?, pred, slot] using found,
      by simp [FirBlueprint.Targets.CoreFragment.physicalSignatureAt, eq, good]⟩


private theorem physicalExpected {locals : LocalKinds} {read : OperandRead} {kind : AbiKind}
    (good : read.Valid locals) (matching : read.Matches kind) :
    FirTalos.abiKind kind = .i32 := by
  cases read with
  | erased =>
    cases kind <;> first | rfl | cases matching
  | object row =>
    have object : row.2.isObjectLike = true := good.2
    obtain ⟨id, actual⟩ := row
    change actual.isObjectLike = true at object
    change actual.leanCompatible kind = true at matching
    cases actual <;> cases kind <;> first | rfl | contradiction

private theorem physicalCallSignature {locals : LocalKinds} {reads : List OperandRead}
    {sig : Signature} {out : AbiKind}
    (valid : ∀ r ∈ reads, r.Valid locals)
    (paired : List.Forall₂ OperandRead.Matches reads sig.params.toList)
    (result : sig.results = #[out]) (object : out.isObjectLike = true) :
    FirBlueprint.Targets.CoreFragment.physicalSignature sig = { params := List.replicate reads.length .i32, results := [.i32] } := by
  have mapped : sig.params.toList.map FirTalos.abiKind = List.replicate reads.length .i32 := by
    have go {reads : List OperandRead} {kinds : List AbiKind}
        (paired : List.Forall₂ OperandRead.Matches reads kinds)
        (valid : ∀ r ∈ reads, r.Valid locals) :
        kinds.map FirTalos.abiKind = List.replicate reads.length .i32 := by
      induction paired with
      | nil => rfl
      | @cons r k rs ks matching _ ih =>
        rw [List.length_cons, List.replicate_succ, List.map_cons, physicalExpected (valid r (by simp)) matching]
        exact congrArg _ (ih (fun r mem => valid r (List.mem_cons_of_mem _ mem)))
    exact go paired valid
  simp [FirBlueprint.Targets.CoreFragment.physicalSignature, mapped, result, (objectKindFacts object).2.2]

private theorem physicalValueCall (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic)
    {locals : LocalKinds} {target : CallTarget} {inputs : List OperandRead}
    (reads : ∀ r ∈ inputs, r.Valid locals) (call : ArrayValueCall program target inputs)
    (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
    ∃ i, FirTalos.callIndex? symbolic target = some i ∧
      FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic i = some { params := List.replicate inputs.length .i32, results := [.i32] } := by
  cases call with
  | runtime op parameters result =>
    obtain ⟨i, index, sig⟩ := numericRuntimeSlot profile available
    exact ⟨i, index, sig.trans (congrArg some (physicalCallSignature reads parameters result rfl))⟩
  | named found kinds paired =>
    obtain ⟨sig, out, linked, params, result, object⟩ := linkedNamedSignature source canonical profile found kinds
    obtain ⟨i, index, eq⟩ := FirBlueprint.Targets.CoreFragment.numericNamedSlot linked
    exact ⟨i, index, eq.trans (congrArg some (physicalCallSignature reads (by simpa [params] using paired) result object))⟩

/-- An empty slot denotes the canonical zero word for an erased argument. -/
def physicalOperand : Option Nat → Wasm.Instruction
  | some i => .localGet i
  | none => .const 0

def OperandSlotValid (locals : Nat) : Option Nat → Prop
  | some i => i < locals
  | none => True

inductive PhysicalBody (signatureAt : Nat → Option Wasm.FuncType) (locals : Nat) :
    Wasm.Program → Bool → Prop where
  | ret {slot : Nat} (inBounds : slot < locals) : PhysicalBody signatureAt locals [.localGet slot, .ret] true
  | letCall {inputs : List (Option Nat)} {callee output : Nat} {tail : Wasm.Program} {ends : Bool}
      (reads : ∀ i ∈ inputs, OperandSlotValid locals i)
      (call : signatureAt callee = some { params := List.replicate inputs.length .i32, results := [.i32] })
      (store : output < locals) (next : PhysicalBody signatureAt locals tail ends) :
      PhysicalBody signatureAt locals (inputs.map physicalOperand ++ [.call callee, .localSet output] ++ tail) ends
  | branch {discr callee : Nat} {tag : UInt64} {yes no : Wasm.Program} {yEnds nEnds : Bool}
      (read : discr < locals) (call : signatureAt callee = some { params := [.i32], results := [.i64] })
      (onTag : PhysicalBody signatureAt locals yes yEnds) (otherwise : PhysicalBody signatureAt locals no nEnds) :
      PhysicalBody signatureAt locals [.localGet discr, .call callee, .constI64 tag, .eqI64, .iff 0 0 yes no] false
  | unreachable : PhysicalBody signatureAt locals [.unreachable] true


theorem adaptOperandReads {fn : Function} (rows : List OperandRead) (labels : FirTalos.LabelContext)
    (reads : ∀ row ∈ rows, row.Valid (fn.params ++ fn.locals).toList) :
    ∃ slots : List (Option Nat), slots.length = rows.length ∧
      (∀ i ∈ slots, OperandSlotValid (fn.params.size + fn.locals.size) i) ∧
      FirTalos.instructions symbolic fn labels (readOperands rows) = .ok (slots.map physicalOperand) := by
  induction rows with
  | nil => exact ⟨[], rfl, by simp, by simp [FirTalos.instructions, readOperands, pure, Except.pure]⟩
  | cons head rest ih =>
    obtain ⟨slots, count, bounds, more⟩ := ih (fun r m => reads r (List.mem_cons_of_mem _ m))
    have valid := reads head (by simp)
    have one : ∃ slot, OperandSlotValid (fn.params.size + fn.locals.size) slot ∧
        FirTalos.instruction symbolic fn labels head.instruction = .ok (physicalOperand slot) := by
      cases head with
      | erased => exact ⟨none, trivial, by simp [OperandRead.instruction, physicalOperand, FirTalos.instruction, pure, Except.pure]⟩
      | object r =>
        obtain ⟨index, slot, bound⟩ := FirBlueprint.Targets.CoreFragment.physicalLocalSlot (show ObjectLocal _ r from valid).1
        exact ⟨some index, by simpa [OperandSlotValid] using bound,
          FirTalos.Correctness.instruction_localGet (by simpa only [Array.toList_append] using slot)⟩
    obtain ⟨slot, inside, headAdapt⟩ := one
    exact ⟨slot :: slots, by simp [count], by simpa using And.intro inside bounds, by
      simp only [readOperands] at more ⊢
      simp [FirTalos.instructions, headAdapt, more, Bind.bind, Except.bind, pure, Except.pure]⟩

private theorem arrayBodyNonempty {locals : LocalKinds} {available : RuntimeOp → Prop} {body : List Instruction}
    (valid : ArrayBody program locals available body) : body ≠ [] := by cases valid <;> simp

theorem adaptArrayBody (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic)
    {fn : Function} {body : List Instruction} (valid : ArrayBody program (fn.params ++ fn.locals).toList
      (· ∈ symbolic.runtimeOperations) body) (labels : FirTalos.LabelContext) :
    ∃ out, FirTalos.instructions symbolic fn labels body = .ok out ∧
      PhysicalBody (FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic) (fn.params.size + fn.locals.size) out (FirBlueprint.Targets.CoreFragment.explicitTerminal body) := by
  induction valid generalizing labels with
  | @ret row read =>
    obtain ⟨idx, slot, bound⟩ := FirBlueprint.Targets.CoreFragment.physicalLocalSlot read.1
    have get := FirTalos.Correctness.instruction_localGet
      (sourceModule := symbolic) (labels := labels) (source := fn) (by simpa only [Array.toList_append] using slot)
    refine ⟨[.localGet idx, .ret], ?_, .ret (by simpa using bound)⟩
    simp only [FirTalos.instructions, get, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
  | unreachable => exact ⟨_, by simp [FirTalos.instructions, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure], .unreachable⟩
  | @letCall inputs target output tail reads call available store next ih =>
    obtain ⟨slots, size, bounds, args⟩ := adaptOperandReads inputs labels reads
    obtain ⟨callee, linked, signature⟩ := physicalValueCall source canonical profile reads call available
    obtain ⟨dst, storeSlot, storeBound⟩ := FirBlueprint.Targets.CoreFragment.physicalLocalSlot store.1
    obtain ⟨body, adapted, valid⟩ := ih labels
    have encodedCall := FirTalos.Correctness.instruction_call (source := fn) (labels := labels) linked
    have encodedSet := FirTalos.Correctness.instruction_localSet
      (sourceModule := symbolic) (source := fn) (labels := labels) (by simpa only [Array.toList_append] using storeSlot)
    have head : FirTalos.instructions symbolic fn labels ([.call target, .localSet output.1] ++ tail) =
        .ok ([.call callee, .localSet dst] ++ body) := by
      simp only [List.cons_append, List.nil_append, FirTalos.instructions, encodedCall, encodedSet, adapted,
        Bind.bind, Except.bind, pure, Except.pure]
    have same : FirBlueprint.Targets.CoreFragment.explicitTerminal (readOperands inputs ++ [.call target, .localSet output.1] ++ tail) =
        FirBlueprint.Targets.CoreFragment.explicitTerminal tail := by
      cases last : tail.getLast? with
      | none => exact False.elim (arrayBodyNonempty next (List.getLast?_eq_none_iff.mp last))
      | some i =>
        have endOfTail : (Instruction.localSet output.1 :: tail).getLast? = some i := by
          rw [show Instruction.localSet output.1 :: tail = [Instruction.localSet output.1] ++ tail from rfl, List.getLast?_append, last]
          rfl
        simp [FirBlueprint.Targets.CoreFragment.explicitTerminal, List.getLast?_append, List.append_assoc, last, endOfTail]
    refine ⟨slots.map physicalOperand ++ [.call callee, .localSet dst] ++ body, ?_, ?_⟩
    · rw [List.append_assoc, List.append_assoc]
      exact FirTalos.Correctness.instructions_append_of_success args head
    · rw [same]
      exact .letCall bounds (by simpa [size] using signature) (by simpa using storeBound) valid
  | @branch row read tag linked yes no _ _ ihYes ihNo =>
    obtain ⟨discr, slot, bound⟩ := FirBlueprint.Targets.CoreFragment.physicalLocalSlot read.1
    obtain ⟨callee, call, sig⟩ := numericRuntimeSlot profile linked
    obtain ⟨y, thenAdapt, thenBody⟩ := ihYes (none :: labels)
    obtain ⟨n, elseAdapt, elseBody⟩ := ihNo (none :: labels)
    have get := FirTalos.Correctness.instruction_localGet
      (sourceModule := symbolic) (labels := labels) (source := fn) (by simpa only [Array.toList_append] using slot)
    have encodedCall := FirTalos.Correctness.instruction_call (source := fn) (labels := labels) call
    have arms := FirTalos.Correctness.instruction_ifElse thenAdapt elseAdapt
    refine ⟨[.localGet discr, .call callee, .constI64 tag, .eqI64, .iff 0 0 y n], ?_,
      .branch (by simpa using bound) (by simpa [FirBlueprint.Targets.CoreFragment.physicalSignature, RuntimeOp.signature,
        FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType] using sig) thenBody elseBody⟩
    simp only [FirTalos.instructions, get, encodedCall, arms, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure]

private theorem numericReads (m : Wasm.Module) (locals : Nat) (slots : List (Option Nat))
    (bounded : ∀ i ∈ slots, OperandSlotValid locals i) (labels : List Wasm.LabelType) (rest : Wasm.Program)
    (state : Wasm.CheckState) :
    Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] labels
        (slots.map physicalOperand ++ rest) state =
      Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] labels rest
        { state with stack := List.replicate slots.length (some .i32) ++ state.stack } := by
  induction slots generalizing state with
  | nil => cases state; rfl
  | cons slot slots ih =>
    have next := ih (fun idx mem => bounded idx (List.mem_cons_of_mem _ mem))
      { state with stack := some .i32 :: state.stack }
    have bounds := bounded slot (by simp)
    simp only [List.map_cons, List.cons_append]
    cases slot with
    | none =>
      rw [physicalOperand, Wasm.Program.checkTypes.eq_def]
      simp only [Wasm.Instruction.straightSig, Wasm.CheckState.applySig, List.forIn_nil,
        Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      simpa only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append,
        List.reverse_singleton, List.map_cons, List.map_nil, List.nil_append, List.cons_append] using next
    | some i =>
      have hit : (List.replicate locals Wasm.ValueType.i32)[i]? = some .i32 := by
        have h : i < locals := bounds
        simp [h]
      rw [physicalOperand, Wasm.Program.checkTypes]
      simp only [hit, Wasm.ValueType.isDefaultable, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Wasm.CheckState.applySig, List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure,
        Functor.map, Except.map]
      simpa only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append,
        List.reverse_singleton, List.map_cons, List.map_nil, List.nil_append, List.cons_append] using next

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
    have applied := FirBlueprint.Targets.CoreFragment.applyObjectCall m inputs.length start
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
      Wasm.declaredTypes?, yBody, nBody, FirBlueprint.Targets.CoreFragment.emptyResultTypes _ _ yEmpty, FirBlueprint.Targets.CoreFragment.emptyResultTypes _ _ nEmpty,
      Bind.bind, Except.bind, pure, Except.pure]

private inductive PhysicalRef (m : Wasm.Module) (locals : Nat) : Wasm.Instruction → Prop where
  | get {i : Nat} (ok : i < locals) : PhysicalRef m locals (.localGet i)
  | set {i : Nat} (ok : i < locals) : PhysicalRef m locals (.localSet i)
  | call {i : Nat} {sig : Wasm.FuncType} (ok : m.funcSig? i = some sig) : PhysicalRef m locals (.call i)
  | zero : PhysicalRef m locals (.const 0)
  | const (n : UInt64) : PhysicalRef m locals (.constI64 n)
  | eq : PhysicalRef m locals .eqI64
  | iff (yes no : Wasm.Program) : PhysicalRef m locals (.iff 0 0 yes no)
  | ret : PhysicalRef m locals .ret
  | unreachable : PhysicalRef m locals .unreachable

private theorem physicalRefs {m : Wasm.Module} {locals : Nat} {body : Wasm.Program} {ends : Bool}
    (valid : PhysicalBody m.funcSig? locals body ends) : ∀ i ∈ body.allInstrs, PhysicalRef m locals i := by
  induction valid with
  | ret inBounds =>
    rw [FirBlueprint.Targets.CoreFragment.numericTape]
    intro i member
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .get inBounds
    · exact .ret
  | unreachable =>
    rw [FirBlueprint.Targets.CoreFragment.numericTape]
    have only : ∀ i ∈ ([.unreachable] : Wasm.Program), PhysicalRef m locals i := by
      intro i member
      have eq : i = Wasm.Instruction.unreachable := by simpa using member
      rw [eq]
      exact .unreachable
    exact only
  | @letCall inputs callee output tail ends reads call store _ ih =>
    rw [FirBlueprint.Targets.CoreFragment.numericTape, List.flatMap_append, List.flatMap_append, ← FirBlueprint.Targets.CoreFragment.numericTape (body := tail),
      ← FirBlueprint.Targets.CoreFragment.numericTape (body := inputs.map physicalOperand)]
    have head : ∀ i ∈ (Wasm.Program.allInstrs (inputs.map physicalOperand)), PhysicalRef m locals i := by
      rw [FirBlueprint.Targets.CoreFragment.numericTape, List.flatMap_map]
      intro i member
      obtain ⟨slot, mem, one⟩ := List.mem_flatMap.mp member
      have bound := reads slot mem
      cases slot with
      | none =>
        have equal : i = Wasm.Instruction.const 0 := by simpa [physicalOperand] using one
        rw [equal]
        exact .zero
      | some idx =>
        have equal : i = Wasm.Instruction.localGet idx := by simpa [physicalOperand] using one
        rw [equal]
        exact .get bound
    intro i member
    simp only [List.mem_append, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (args | (rfl | rfl)) | tailMem
    · exact head i args
    · exact .call call
    · exact .set store
    · exact ih i tailMem
  | @branch discr callee tag yes no _ _ read call _ _ ihYes ihNo =>
    rw [FirBlueprint.Targets.CoreFragment.numericTape]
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

private theorem depthOfReads (depth : Nat) (args : List (Option Nat)) (rest : Wasm.Program)
    (checked : rest.checkBranchDepth depth = .ok ()) :
    Wasm.Program.checkBranchDepth depth (args.map physicalOperand ++ rest) = .ok () := by
  induction args with
  | nil => exact checked
  | cons i args ih =>
    rw [List.map_cons, List.cons_append, Wasm.Program.checkBranchDepth.eq_def]
    simp only [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure]
    rw [Wasm.Program.checkBranchDepth.eq_def] at ih
    cases i <;> exact ih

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

structure AdaptedArrayFunction (symbolic : Fir.Wasm.Module) (fn : Function) (target : Wasm.Function) : Prop where
  signature : { params := target.params, results := target.results : Wasm.FuncType } = FirBlueprint.Targets.CoreFragment.physicalSignature fn.signature
  params : target.params = List.replicate fn.params.size .i32
  locals : target.locals = List.replicate fn.locals.size .i32
  results : target.results = [.i32]
  body : ∃ code ends, PhysicalBody (FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic) (fn.params.size + fn.locals.size) code ends ∧
    target.body = code ++ FirBlueprint.Targets.CoreFragment.terminalMarker ends

theorem arrayAdaptedFunction (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic)
    (fn : Function) (member : fn ∈ symbolic.functions) :
    ∃ target, FirTalos.function symbolic fn = .ok target ∧ AdaptedArrayFunction symbolic fn target := by
  obtain ⟨declaration, _, _, info⟩ := profile.functions fn member
  obtain ⟨kind, _, result, object⟩ := info.result
  obtain ⟨body, adapted, arrayBody⟩ := adaptArrayBody source canonical profile (profile.bodies fn member) []
  let ctx : CheckContext := { module := symbolic, function := fn, locals := (fn.params ++ fn.locals).toList }
  have callLookup (target : CallTarget) (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
      ctx.callSignature? target = symbolic.checkIndex.callSignature? target := by
    cases target with
    | declaration name => exact (FirBlueprint.Targets.CoreFragment.indexDeclarationLookup symbolic name).symm
    | runtime op =>
      obtain ⟨index, imported⟩ := importedRuntime profile available
      rw [linkedRuntimeSignature profile available]
      have hit : symbolic.imports.any (·.key == .runtime op) = true := Array.any_eq_true'.mpr
        ⟨_, Array.mem_of_getElem? imported, by simp [runtimeImport]⟩
      change symbolic.callSignature? (.runtime op) = _
      simp only [Module.callSignature?, hit, ↓reduceIte]
  have checked := arrayBodyChecked source canonical profile (profile.bodies fn member) ctx (fun row h => h.1)
    callLookup object result
  have terminal : FirTalos.functionTerminal symbolic fn = FirBlueprint.Targets.CoreFragment.terminalMarker (FirBlueprint.Targets.CoreFragment.explicitTerminal fn.body) := by
    unfold FirTalos.functionTerminal
    dsimp only
    dsimp only [ctx] at checked
    rw [checked]
    unfold FirBlueprint.Targets.CoreFragment.terminalMarker FirBlueprint.Targets.CoreFragment.explicitTerminal
    cases h : fn.body.getLast? with
    | none => rfl
    | some i => cases i <;> rfl
  let target : Wasm.Function := {
    params := fn.params.toList.map fun row => FirTalos.abiKind row.2
    locals := fn.locals.toList.map fun row => FirTalos.abiKind row.2
    results := fn.results.toList.map FirTalos.abiKind
    body := body ++ FirBlueprint.Targets.CoreFragment.terminalMarker (FirBlueprint.Targets.CoreFragment.explicitTerminal fn.body) }
  have signature : { params := target.params, results := target.results : Wasm.FuncType } =
      FirBlueprint.Targets.CoreFragment.physicalSignature fn.signature := by
    simp [target, FirBlueprint.Targets.CoreFragment.physicalSignature, Function.signature, List.map_map, Function.comp_def]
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
    signature, paramTypes, localTypes, by simp [target, result, (objectKindFacts object).2.2], _, _, arrayBody, rfl⟩

theorem arrayAdaptedFunctions (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic) :
    ∃ fns, symbolic.functions.toList.mapM (FirTalos.function symbolic) = .ok fns ∧
      List.Forall₂ (AdaptedArrayFunction symbolic) symbolic.functions.toList fns := by
  have go (fns : List Function) (mem : ∀ fn ∈ fns, fn ∈ symbolic.functions) :
      ∃ target, fns.mapM (FirTalos.function symbolic) = .ok target ∧
        List.Forall₂ (AdaptedArrayFunction symbolic) fns target := by
    induction fns with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons hd tl ih =>
      obtain ⟨f, adapted, verified⟩ := arrayAdaptedFunction source canonical profile hd (mem hd (by simp))
      obtain ⟨fs, rest, others⟩ := ih fun f member => mem f (List.mem_cons_of_mem _ member)
      exact ⟨f :: fs, by simp [adapted, rest, Bind.bind, Except.bind, pure, Except.pure], .cons verified others⟩
  exact go _ fun fn h => Array.mem_toList_iff.mp h

private theorem alignedSignatures {fns : List Wasm.Function}
    (aligned : List.Forall₂ (AdaptedArrayFunction symbolic) symbolic.functions.toList fns) :
    (FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns).funcSig? = FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic := by
  have sigs : fns.map (fun f => { params := f.params, results := f.results : Wasm.FuncType }) =
      symbolic.functions.toList.map (FirBlueprint.Targets.CoreFragment.physicalSignature ∘ Function.signature) := by
    generalize symbolic.functions.toList = fs at aligned ⊢
    induction aligned with
    | nil => rfl
    | cons row _ ih => simp only [List.map_cons, row.signature, Function.comp_apply, ih]
  funext i
  unfold Wasm.Module.funcSig? FirBlueprint.Targets.CoreFragment.physicalSignatureAt
  simp only [FirBlueprint.Targets.CoreFragment.physicalModule, List.getElem?_map, List.length_map, Array.length_toList, Array.getElem?_toList]
  cases imported : symbolic.imports[i]? with
  | some row => rfl
  | none =>
    have eq := congrArg (fun rows : List Wasm.FuncType => rows[i - symbolic.imports.size]?) sigs
    simp only [List.getElem?_map, Array.getElem?_toList] at eq
    cases bound : fns[i - symbolic.imports.size]? <;> simpa only [imported, Option.map, bound] using eq

private theorem exportIndex (profile : ArrayModule program symbolic) {name : Name}
    (member : name ∈ symbolic.exports.toList) :
    ∃ i, symbolic.functions.findIdx? (·.name == name) = some i ∧ i < symbolic.functions.size := by
  rw [layoutExports profile, Array.toList_map] at member
  obtain ⟨fn, mem, named⟩ := List.mem_map.mp member
  have existsFn := Array.findIdx?_eq_some_of_exists (p := fun (f : Function) => f.name == name)
    ⟨fn, Array.mem_toList_iff.mp mem, by simp [named]⟩
  exact ⟨_, existsFn, (Array.findIdx?_eq_some_iff_getElem.mp existsFn).choose⟩

private theorem physicalInterface (source : ArrayProgram program entryName) (profile : ArrayModule program symbolic)
    {fns : List Wasm.Function}
    (sig : (FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns).funcSig? = FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic) :
    (FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns).checkInterface = .ok () := by
  let target := FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns
  have names : (target.exports.map (·.name)) = symbolic.exports.toList.map Name.toString := by
    simp only [target, FirBlueprint.Targets.CoreFragment.physicalModule, List.map_filterMap]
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
      rw [← exported, sig, FirBlueprint.Targets.CoreFragment.physicalSignatureAt, noImp, Nat.add_sub_cancel_left, Array.getElem?_eq_getElem bound]
      exact ⟨_, rfl⟩
  change target.checkInterface = _
  have checks : (forIn target.exports PUnit.unit fun exp _ => do
      if (target.funcSig? exp.funcIdx).isNone then throw "unknown function"
      pure (.yield PUnit.unit) : Except String PUnit) = .ok PUnit.unit := by
    apply FirBlueprint.Targets.CoreFragment.forIn_ok
    intro exp mem
    obtain ⟨s, found⟩ := exported exp mem
    simp [found, pure, Except.pure]
  simp only [Wasm.Module.checkInterface, show target.globalExports = [] from rfl,
    show target.tableExports = [] from rfl, show target.memoryExports = [] from rfl,
    List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure]
  simp only [Bind.bind, Except.bind, pure, Except.pure] at checks
  erw [checks]
  simp [unique, show target.startFunc = none from rfl, Wasm.Module.checkStart]

private theorem checkArrayFunctionTypes {symbolic : Fir.Wasm.Module} {fn : Function} {f : Wasm.Function}
    {m : Wasm.Module} (expected : m.funcSig? = FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic)
    (info : AdaptedArrayFunction symbolic fn f) : m.checkFuncStraight f = .ok () := by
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
    | true => exact ⟨last, by simp [FirBlueprint.Targets.CoreFragment.terminalMarker, Wasm.Program.checkTypes, pure, Except.pure], empty, unreach⟩
    | false => exact ⟨{ last with stack := [], unreachable := true },
        by simp [FirBlueprint.Targets.CoreFragment.terminalMarker, Wasm.Program.checkTypes, Bind.bind, Except.bind, pure, Except.pure], rfl, rfl⟩
  obtain ⟨final, checked, empty, noFallthrough⟩ := evaluation
  unfold Wasm.Module.checkFuncStraight
  rw [info.results]
  simp only [List.length_singleton, info.results] at checked ⊢
  rw [checked]
  simp [Wasm.CheckState.requireArity, noFallthrough, empty, Wasm.checkedCompat,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem corePhysicalValidated (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic)
    {fns : List Wasm.Function} (aligned : List.Forall₂ (AdaptedArrayFunction symbolic) symbolic.functions.toList fns) :
    (FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns).validate = .ok () := by
  have memberInfo (f : Wasm.Function) (member : f ∈ fns) : ∃ fn, AdaptedArrayFunction symbolic fn f := by
    generalize symbolic.functions.toList = fs at aligned
    induction aligned with
    | nil => simp at member
    | @cons hd f' tl ts info _ ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨hd, info⟩
      · exact ih member
  let target := FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns
  have signatureEq : target.funcSig? = FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic := alignedSignatures aligned
  have interface : target.checkInterface = .ok () := physicalInterface source profile signatureEq
  have bound {fn : Function} {f : Wasm.Function} (info : AdaptedArrayFunction symbolic fn f) :
      f.params.length + f.locals.length = fn.params.size + fn.locals.size := by
    simp [info.params, info.locals]
  have refs (f : Wasm.Function) (member : f ∈ fns) :
      ∀ i ∈ f.body.allInstrs, PhysicalRef target (f.params.length + f.locals.length) i := by
    obtain ⟨fn, info⟩ := memberInfo f member
    obtain ⟨body, ends, valid, eq⟩ := info.body
    have known : PhysicalBody target.funcSig? _ _ _ := signatureEq ▸ valid
    rw [bound info, eq, FirBlueprint.Targets.CoreFragment.numericTape, List.flatMap_append, ← FirBlueprint.Targets.CoreFragment.numericTape (body := body)]
    intro i mem
    rcases List.mem_append.mp mem with earlier | marker
    · exact physicalRefs known i earlier
    · cases ends <;> simp [FirBlueprint.Targets.CoreFragment.terminalMarker] at marker
      subst i
      exact .unreachable
  have control (f : Wasm.Function) (member : f ∈ fns) : f.body.checkBranchDepth 0 = .ok () := by
    obtain ⟨fn, info⟩ := memberInfo f member
    obtain ⟨body, ends, valid, eq⟩ := info.body
    rw [eq]
    apply physicalDepth valid
    cases ends <;> rw [FirBlueprint.Targets.CoreFragment.terminalMarker, Wasm.Program.checkBranchDepth.eq_def] <;> rfl
  have typecheck (f : Wasm.Function) (member : f ∈ fns) : target.checkFuncStraight f = .ok () := by
    obtain ⟨_, info⟩ := memberInfo f member
    exact checkArrayFunctionTypes signatureEq info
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
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro f member
      conv_lhs =>
        pattern (forIn f.body.allInstrs PUnit.unit _ : Except String PUnit)
        tactic =>
          refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
          apply FirBlueprint.Targets.CoreFragment.forIn_ok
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
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro f member
      simp [control f member, typecheck f member]

/-- The production Talos adapter resolves every index and accepts its physical
module, including case chains and direct recursive edges. -/
theorem arrayFragmentAdapted (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic) :
    ∃ target, FirTalos.adapt symbolic = .ok target := by
  obtain ⟨functions, adapted, aligned⟩ := arrayAdaptedFunctions source canonical profile
  have targetValid := corePhysicalValidated source canonical profile aligned
  have memory : symbolic.memory = none := congrArg Fir.Wasm.Module.memory profile.shape
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers profile.shape
  have globals : symbolic.globals = #[] := congrArg Fir.Wasm.Module.globals profile.shape
  have noGlobals : FirTalos.globalDecls symbolic = [] := by
    simp [FirTalos.globalDecls, Module.cacheGlobalKinds, init, globals]
  let target : FirTalos.AdaptedModule := {
    wasmModule := FirBlueprint.Targets.CoreFragment.physicalModule symbolic functions
    sourceMap := { functionOrigins := symbolic.imports.map (FirTalos.FunctionOrigin.import ·.key) ++
      symbolic.functions.map (FirTalos.FunctionOrigin.definition ·.name) } }
  refine ⟨target, ?_⟩
  simp only [FirTalos.adapt, arrayFragmentValidated source canonical profile, adapted, memory, noGlobals,
    Option.map_none, Option.toList_none, List.filterMap_nil, pure, Except.pure, Bind.bind, Except.bind]
  change (match (FirBlueprint.Targets.CoreFragment.physicalModule symbolic functions).validate with
    | .ok _ => _
    | .error error => throw (FirTalos.AdapterError.targetValidation error)) = _
  rw [targetValid]
  rfl

private theorem resolveArrayImports (ops : List RuntimeOp) (typed : ∀ op ∈ ops, CoreRuntimeOp op)
    (exts : List Fir.Wasm.Import) (start index : Nat)
    (ext : ∀ index, ∃ hosts, resolveImports index exts = .ok hosts) :
    ∃ hosts, resolveImports index ((ops.zipIdx start).map (fun (op, i) => runtimeImport i op) ++ exts) = .ok hosts := by
  induction ops generalizing index start with
  | nil => exact ext index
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

private theorem resolveExternalImports (program : ImpureProgram) (index : Nat) :
    ∃ hosts, resolveImports index (arrayExternalImports program).toList = .ok hosts := by
  simp only [arrayExternalImports, Array.toList_map, Array.toList_filter]
  generalize program.decls.toList.filter (fun d => !isCodeDecl d) = ds
  induction ds generalizing index with
  | nil => exact ⟨[], rfl⟩
  | cons d rest ih =>
    obtain ⟨hosts, tail⟩ := ih (index + 1)
    let op : FirTalos.ExternalOperation := {
      name := d.name, paramTypes := d.params.map (·.type), resultType := d.type,
      signature := (arrayImport d).signature }
    refine ⟨{ key := .external d.name, function := externalFn op .tobject } :: hosts, ?_⟩
    simp only [List.map_cons, resolveImports, arrayImport, show (#[AbiKind.tobject] : Array AbiKind)[0]? = some .tobject from rfl,
      Array.size_map, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Array.size_singleton,
      Bind.bind, Except.bind, pure, Except.pure, Bool.false_or]
    erw [tail]
    rfl

/-- The adapter's runtime and declared external imports resolve in the production host
order. Actual external responses are supplied by the execution contract. -/
theorem arrayFragmentResolved (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic) :
    ∃ hosts, resolveHosts symbolic = .ok hosts := by
  let ops := symbolic.runtimeOperations
  have ordering : (ops.mapIdx runtimeImport).toList = ops.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
    apply List.ext_getElem <;> simp [List.getElem_zipIdx]
  obtain ⟨hosts, resolved⟩ := resolveArrayImports ops.toList
    (fun op mem => profile.operations op (Array.mem_toList_iff.mp mem)) (arrayExternalImports program).toList
    0 0 (resolveExternalImports program)
  dsimp only [ops] at ordering resolved
  refine ⟨{ hosts }, ?_⟩
  simp only [resolveHosts, arrayFragmentValidated source canonical profile, layoutImports profile,
    Array.toList_append, ordering, resolved, Bind.bind, Except.bind, pure, Except.pure]

/-- Every array fragment program with canonical annotations is accepted by the exact
production lowering, symbolic validator, Talos adapter, and host resolver. -/
theorem arrayFragmentCompilerAcceptance
    (source : ArrayProgram program entryName) (canonical : CanonicalArrayProgram program) :
    program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧
    cachedDeclarationNames program = #[] ∧
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts := by
  have supported := arrayWasmSupported source canonical
  obtain ⟨symbolic, lowered, profile⟩ := arrayFragmentLowering source canonical
  obtain ⟨target, adapted⟩ := arrayFragmentAdapted source canonical profile
  obtain ⟨hosts, resolved⟩ := arrayFragmentResolved source canonical profile
  exact ⟨source.namesUnique, supported.impureHygienic, supported, arrayCacheEmpty source,
    symbolic, target, hosts, lowered, arrayFragmentValidated source canonical profile, adapted, resolved⟩

end FirBlueprint.Targets.ArrayFragment
