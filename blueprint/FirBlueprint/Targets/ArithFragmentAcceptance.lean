import FirBlueprint.Targets.ArithFragmentLowering
import FirBlueprint.Targets.CoreFragmentAcceptance

/-! Universal symbolic validation, Talos adaptation, and host resolution. -/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (paramIds)
open FirBlueprint.Contracts.CoreFragment FirBlueprint.Contracts.ArithFragment
open FirBlueprint.Targets.CoreFragment
  (ObjectLocal CoreRuntimeOp CoreValueCall CallAvailable readInstructions coreObjectCompatible)
open private firstDuplicateIndexed? hashSetOfArray
  validateModuleShapeWithIndex validateLazyCacheInitializers validateFunctionWithIndex
  checkBinaryPhysical representativeKind from Fir.Wasm.Validate
open private resolveImports from FirTalos.ConcreteResolver
open private noDuplicate foldRuntimeIndex importKeysNodup from FirBlueprint.Targets.NatFragmentAcceptance
open private callTarget arrayForM_ok objectKindFacts from FirBlueprint.Targets.CoreFragmentLowering
open private externalType from FirBlueprint.Targets.ArithFragmentLowering
open private runtimeKeyMember runtimeNamesNodup validateCoreOperations forIn_ok
  indexDeclarationLookup declNameOfLookup runtimeObjectParams
  popObjectStack symbolicStep symbolicReadPrefix objectSingleton
  physicalSignature physicalSignatureAt numericNamedSlot physicalLocalSlot explicitTerminal
  adaptObjectReads numericReads applyObjectCall emptyResultTypes numericTape depthOfReads
  terminalMarker physicalModule
  from FirBlueprint.Targets.CoreFragmentAcceptance

open private Lean.Name.toStringWithToken.maybePseudoSyntax Lean.Name.escape Lean.Name.toStringWithSep.maybeEscape from Init.Data.ToString.Name

namespace FirBlueprint.Targets.ArithFragment

open NatFragment (objectRows)

variable {program : ImpureProgram} {entryName : Name} {symbolic : Fir.Wasm.Module}

private theorem arithNamesNodup (source : ArithProgram program entryName) :
    (program.decls.toList.map (·.name)).Nodup := by
  simpa only [List.nodup_iff_pairwise_ne, List.pairwise_map, Fir.LeanIR.Program.NamesUnique] using source.namesUnique

private theorem sameDeclaration (source : ArithProgram program entryName)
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
  exact go _ (arithNamesNodup source) leftMem rightMem

private theorem externalName (source : ArithProgram program entryName) {d : LCNF.Decl .impure}
    (member : d ∈ program.decls.toList) (ext : isCodeDecl d = false) :
    ∃ op, NatOperation.ofName d.name = some op ∧ op.name = d.name ∧ d.params.size = 2 := by
  cases val : d.value with
  | code _ => simp [isCodeDecl, val] at ext
  | extern _ =>
    have h := (source.declarations d member).2.2
    rw [val] at h
    cases found : NatOperation.ofName d.name with
    | none => simp [found] at h
    | some op => exact ⟨op, rfl, NatOperation.name_of_ofName found, h.2⟩

private theorem externalRows (source : ArithProgram program entryName) :
    ∃ ops : List NatOperation, (arithExternalImports program).toList = ops.map arithImport ∧
      (ops.map NatOperation.name).Nodup := by
  let ds := program.decls.toList.filter (fun d => !isCodeDecl d)
  let ops := ds.map fun d => (NatOperation.ofName d.name).getD .add
  have names : ops.map NatOperation.name = ds.map (·.name) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro d mem
    obtain ⟨programMem, isExternal⟩ := List.mem_filter.mp mem
    obtain ⟨op, found, name, _⟩ := externalName source programMem (by simpa using isExternal)
    simp [found, name]
  exact ⟨ops, by simp [arithExternalImports, ops, ds],
    names ▸ ((List.filter_sublist ..).map _).nodup (arithNamesNodup source)⟩

private theorem layoutImports (profile : ArithModule program symbolic) :
    symbolic.imports = symbolic.runtimeOperations.mapIdx runtimeImport ++ arithExternalImports program := by
  have ops := congrArg Fir.Wasm.Module.runtimeOperations profile.shape
  have imports := congrArg Fir.Wasm.Module.imports profile.shape
  rw [ops]
  exact imports

private theorem layoutExports (profile : ArithModule program symbolic) :
    symbolic.exports = symbolic.functions.map (·.name) :=
  congrArg Fir.Wasm.Module.exports profile.shape

private theorem importedRuntime (profile : ArithModule program symbolic) {op : RuntimeOp}
    (member : op ∈ symbolic.runtimeOperations) :
    ∃ i, symbolic.imports[i]? = some (runtimeImport i op) := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  refine ⟨i, ?_⟩
  simp [layoutImports profile, Array.getElem?_append_left, hi]

private theorem shapeDeclNames (source : ArithProgram program entryName) (profile : ArithModule program symbolic) :
    ((symbolic.imports.filterMap (·.declaration?)) ++ symbolic.functions.map (·.name)).toList.Nodup := by
  have names : (arithExternalImports program).toList.filterMap (·.declaration?) =
      (program.decls.toList.filter (fun d => !isCodeDecl d)).map (·.name) := by
    simp only [arithExternalImports, Array.toList_map, Array.toList_filter,
      List.filterMap_map, Function.comp_def]
    rw [← List.filterMap_eq_map']
    apply List.filterMap_congr rfl
    intro d member
    have ext := List.mem_filter.mp member
    obtain ⟨op, found, name, _⟩ := externalName source ext.1 (by simpa using ext.2)
    simp [found, arithImport, Import.declaration?, name]
  have runtime : (symbolic.runtimeOperations.mapIdx runtimeImport).toList.filterMap (·.declaration?) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro imp member
    obtain ⟨i, _, rfl⟩ := runtimeKeyMember (Array.mem_toList_iff.mp member)
    rfl
  simp only [layoutImports profile, Array.toList_append, Array.toList_filterMap,
    List.filterMap_append, Array.toList_map, runtime, List.nil_append, names, profile.names]
  rw [List.nodup_append]
  have unique := arithNamesNodup source
  refine ⟨((List.filter_sublist ..).map _).nodup unique, ((List.filter_sublist ..).map _).nodup unique, ?_⟩
  intro x hx y hy eq
  obtain ⟨d, md, dx⟩ := List.mem_map.mp hx
  obtain ⟨e, me, ey⟩ := List.mem_map.mp hy
  have head := List.mem_filter.mp md
  have tail := List.mem_filter.mp me
  have same := sameDeclaration source head.1 tail.1 (dx.trans (eq.trans ey.symm))
  simp [same, tail.2] at head

private theorem checkedImportPrefix (ops : List RuntimeOp) (exts : List Fir.Wasm.Import)
    (external : ∀ row ∈ exts, ∃ op, row = arithImport op) (start offset : Nat) :
    let rows := (ops.zipIdx start).map fun (op, i) => runtimeImport i op
    validateImportPrefix rows (rows ++ exts) offset = .ok () := by
  induction ops generalizing start offset with
  | nil =>
    simp only [List.zipIdx_nil, List.map_nil, List.nil_append, validateImportPrefix]
    induction exts generalizing offset with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨op, rfl⟩ := external row (by simp)
      have next := ih (fun row mem => external row (List.mem_cons_of_mem _ mem)) (offset + 1)
      cases op <;> exact next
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

private theorem escapePartCases (s : String) :
    (Name.escapePart s false).getD s = s ∨
      (Name.escapePart s false).getD s = Lean.Name.escape s := by
  unfold Name.escapePart
  split
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl
  · exact Or.inr rfl

private theorem renderCases (s : String) :
    ∃ pre suffix, (pre = "Nat" ∨ pre = Lean.Name.escape "Nat") ∧
      (suffix = s ∨ suffix = Lean.Name.escape s) ∧
      (Name.str `Nat s).toString = pre ++ "." ++ suffix := by
  unfold Name.toString Name.toStringWithToken
  generalize (true && !(Name.str `Nat s).isInaccessibleUserName && !(Name.str `Nat s).hasMacroScopes &&
    !Lean.Name.toStringWithToken.maybePseudoSyntax (Name.str `Nat s)) = esc
  cases esc with
  | false => exact ⟨_, _, Or.inl rfl, Or.inl rfl, rfl⟩
  | true =>
    exact ⟨_, _, escapePartCases "Nat", escapePartCases s, rfl⟩

private theorem operationNameOfRendered (a b : NatOperation) (same : a.name.toString = b.name.toString) : a = b := by
  cases a <;> cases b <;> try rfl
  all_goals
    change (Name.str `Nat _).toString = (Name.str `Nat _).toString at same
    have opposite {s t : String} (eq : (Name.str `Nat s).toString = (Name.str `Nat t).toString)
        (different : ∀ a b c d,
          (a = "Nat" ∨ a = Lean.Name.escape "Nat") → (b = "Nat" ∨ b = Lean.Name.escape "Nat") →
          (c = s ∨ c = Lean.Name.escape s) → (d = t ∨ d = Lean.Name.escape t) →
          a ++ "." ++ c ≠ b ++ "." ++ d) : False := by
      obtain ⟨p, x, hp, hx, e₁⟩ := renderCases s
      obtain ⟨q, y, hq, hy, e₂⟩ := renderCases t
      exact different p q x y hp hq hx hy (e₁.symm.trans (eq.trans e₂))
    exact (opposite same (by
      rintro a b c d (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> decide +kernel)).elim

private theorem arithShape (source : ArithProgram program entryName) (profile : ArithModule program symbolic) :
    validateModuleShapeWithIndex symbolic.checkIndex symbolic = .ok () := by
  let ops := symbolic.runtimeOperations
  let funcs := symbolic.functions
  obtain ⟨external, ext, extUnique⟩ := externalRows source
  have keys : (symbolic.imports.map (·.key)).toList.Nodup := by
    rw [layoutImports profile]
    simp only [Array.map_append, Array.toList_append, Array.toList_map, ext, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · have extended := importKeysNodup ops profile.operationsUnique
      exact (List.nodup_append.mp (by simpa only [Array.map_append, Array.toList_append, Array.toList_map] using extended)).1
    · rw [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at extUnique
      exact extUnique.imp (fun distinct equal => distinct (ImportKey.external.inj equal))
    · intro a ha b hb equal
      obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, _, rfl⟩ := runtimeKeyMember (Array.mem_toList_iff.mp rowMem)
      obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp hb
      obtain ⟨op, _, rfl⟩ := List.mem_map.mp rowMem
      cases equal
  have names : (symbolic.imports.map (fun imp => (imp.moduleName, imp.itemName))).toList.Nodup := by
    rw [layoutImports profile]
    simp only [Array.map_append, Array.toList_append, Array.toList_map, ext, List.nodup_append]
    refine ⟨runtimeNamesNodup ops profile.operations, ?_, ?_⟩
    · rw [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at extUnique
      apply List.Pairwise.imp_of_mem _ extUnique
      intro a b _ _ distinct same
      apply distinct
      have names := congrArg Prod.snd same
      rw [operationNameOfRendered a b names]
    · intro name member other otherMem eq
      obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp member
      obtain ⟨i, _, rfl⟩ := runtimeKeyMember (Array.mem_toList_iff.mp rowMem)
      obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp otherMem
      obtain ⟨op, _, rfl⟩ := List.mem_map.mp rowMem
      exact (by decide : "fir" ≠ "lean.extern") (congrArg Prod.fst eq)
  have functionsUnique : (funcs.map Function.name).toList.Nodup := by
    rw [Array.toList_map, profile.names]
    exact ((List.filter_sublist ..).map _).nodup (arithNamesNodup source)
  have moduleDecls := noDuplicate _ (shapeDeclNames source profile)
  have importsUnique := noDuplicate _ keys
  have importNames := noDuplicate _ names
  have fnUnique := noDuplicate _ functionsUnique
  have prefixCheck : validateImportPrefix (ops.mapIdx runtimeImport).toList symbolic.imports.toList 0 = .ok () := by
    have eq : (ops.mapIdx runtimeImport).toList =
        ops.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
      apply List.ext_getElem <;> simp [List.getElem_zipIdx]
    rw [layoutImports profile, Array.toList_append, eq]
    apply checkedImportPrefix _ _ _ 0 0
    intro row mem
    rw [ext] at mem
    obtain ⟨op, _, eq⟩ := List.mem_map.mp mem
    exact ⟨op, eq.symm⟩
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

private theorem importOfExtern (profile : ArithModule program symbolic) {d : LCNF.Decl .impure}
    (member : d ∈ program.decls.toList) (isExtern : isCodeDecl d = false)
    {op : NatOperation} (found : NatOperation.ofName d.name = some op) :
    arithImport op ∈ symbolic.imports := by
  rw [layoutImports profile]
  apply Array.mem_append.mpr
  right
  apply Array.mem_map.mpr
  exact ⟨d, Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp member, by simp [isExtern]⟩, by simp [found]⟩

private theorem importedDecl (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    {row : Fir.Wasm.Import} {name : Name}
    (member : row ∈ symbolic.imports) (named : row.declaration? = some name) :
    ∃ d ∈ program.decls.toList, ∃ op, isCodeDecl d = false ∧ d.name = name ∧
      NatOperation.ofName d.name = some op ∧ row = arithImport op := by
  rw [layoutImports profile, Array.mem_append] at member
  rcases member with rowMem | external
  · obtain ⟨i, _, rfl⟩ := runtimeKeyMember rowMem
    cases named
  · obtain ⟨d, member, rfl⟩ := Array.mem_map.mp external
    obtain ⟨member, ext⟩ := Array.mem_filter.mp member
    have mem := Array.mem_toList_iff.mpr member
    have isExternal : isCodeDecl d = false := by simpa using ext
    obtain ⟨op, found, nameEq, _⟩ := externalName source mem isExternal
    have targetName : d.name = name := by
      simpa [found, arithImport, Import.declaration?, nameEq] using named
    exact ⟨d, mem, op, isExternal, targetName, found, by simp [found]⟩

private theorem objectParams {d : LCNF.Decl .impure} {fn : Function} (info : ArithFunction program d fn) :
    fn.signature.params = Array.replicate d.params.size .tobject := by
  rw [Function.signature, info.params]
  apply Array.toList_inj.mp
  simp [objectRows, paramIds, List.map_map, Function.comp_def]

private theorem executableFunction (profile : ArithModule program symbolic)
    {d : LCNF.Decl .impure} (member : d ∈ program.decls.toList) (hasCode : isCodeDecl d = true) :
    ∃ fn ∈ symbolic.functions, fn.name = d.name := by
  have memberName : d.name ∈ symbolic.functions.toList.map Function.name := by
    rw [profile.names]
    exact List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨member, hasCode⟩, rfl⟩
  obtain ⟨fn, mem, named⟩ := List.mem_map.mp memberName
  exact ⟨fn, Array.mem_toList_iff.mp mem, named⟩

private theorem noImportForCode (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    {d : LCNF.Decl .impure} (member : d ∈ program.decls.toList) (hasCode : isCodeDecl d = true) :
    symbolic.imports.find? (·.declaration? == some d.name) = none := by
  apply Array.find?_eq_none.mpr
  intro row occurs hit
  obtain ⟨ext, extMem, _, isExt, sameName, _, _⟩ :=
    importedDecl source profile occurs (beq_iff_eq.mp hit)
  have eq := sameDeclaration source member extMem sameName.symm
  simp [← eq, hasCode] at isExt

private def ArithSignature (signature : Signature) (arity : Nat) (result : AbiKind) : Prop :=
  signature.params.size = arity ∧ signature.params.all AbiKind.isObjectLike = true ∧
    signature.results = #[result] ∧ FirTalos.abiKind result = .i32

private theorem linkedNamedSignature (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    (canonical : CanonicalArithProgram program)
    {name : Name} {arity : Nat} {result : AbiKind} (valid : CoreCall program name arity)
    (out : ArithCallResult program (.declaration name) result) :
    ∃ signature, symbolic.callSignature? (.declaration name) = some signature ∧ ArithSignature signature arity result := by
  obtain ⟨d, found, _, sized⟩ := callTarget valid
  have member := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
  have named := declNameOfLookup found
  obtain ⟨target, same, selectedKind⟩ := out
  cases same.symm.trans found
  subst name
  cases hasCode : isCodeDecl d with
  | false =>
    obtain ⟨op, opFound, opName, arityEq⟩ := externalName source member hasCode
    have imported := importOfExtern profile member hasCode opFound
    have kind : result = op.resultKind := by
      cases eq : d.value with
      | code _ => simp [isCodeDecl, eq] at hasCode
      | extern data =>
        obtain ⟨actual, actualFound, typed⟩ :=
          externalType (canonical d member) eq
        have same := Option.some.inj (actualFound.symm.trans opFound)
        subst actual
        have effective : effectiveDeclarationResultKind? d = some op.resultKind := by
          cases op <;> simp [effectiveDeclarationResultKind?, eq, typed, NatOperation.resultType,
            abiKind?_tobject, abiKind?_uint8, Bind.bind, Option.bind, pure, Pure.pure, NatOperation.resultKind]
        exact Option.some.inj (selectedKind.symm.trans effective)
    let pred := fun row : Fir.Wasm.Import => row.declaration? == some d.name
    have present : (symbolic.imports.find? pred).isSome = true := by
      apply Array.find?_isSome.mpr
      exact ⟨arithImport op, imported, by simp [pred, opName, arithImport, Import.declaration?]⟩
    cases rowEq : symbolic.imports.find? pred with
    | none => simp [rowEq] at present
    | some row =>
      have occurs := Array.mem_of_find?_eq_some rowEq
      have hit : row.declaration? = some d.name := beq_iff_eq.mp (Array.find?_some (p := pred) rowEq)
      obtain ⟨ext, extMem, operation, _, sameName, foundOp, rfl⟩ :=
        importedDecl source profile occurs hit
      have eq := sameDeclaration source extMem member sameName
      subst ext
      have eq := Option.some.inj (foundOp.symm.trans opFound)
      subst operation
      have bound : symbolic.imports.find? (fun row => row.declaration? == some d.name) = some (arithImport op) := rowEq
      refine ⟨(arithImport op).signature, by simp only [Module.callSignature?, bound], ?_⟩
      rw [sized, arityEq, kind]
      have params : (arithImport op).signature.params.all AbiKind.isObjectLike = true := by
        apply Array.all_eq_true'.mpr
        intro k member
        have eq : k = .tobject := by simpa [arithImport] using member
        rw [eq]; rfl
      exact ⟨rfl, params, rfl, by cases op <;> rfl⟩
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
      obtain ⟨actual, kind, kinds, object⟩ := info.result
      have same := Option.some.inj (kind.symm.trans selectedKind)
      subst actual
      have allObjects : (Array.replicate d.params.size AbiKind.tobject).all AbiKind.isObjectLike = true := by
        apply Array.all_eq_true'.mpr
        intro k member
        have eq : k = AbiKind.tobject := (by simpa using member : d.params ≠ #[] ∧ k = AbiKind.tobject).2
        rw [eq]; rfl
      exact ⟨selected.signature, by simp [Module.callSignature?, absent, fnEq],
        by refine ⟨by rw [objectParams info, Array.size_replicate, sized], ?_, kinds, (objectKindFacts object).2.2⟩
           exact (objectParams info).symm ▸ allObjects⟩

private theorem linkedRuntimeSignature (profile : ArithModule program symbolic) {op : RuntimeOp}
    (available : op ∈ symbolic.runtimeOperations) :
    symbolic.checkIndex.callSignature? (.runtime op) = some op.signature := by
  obtain ⟨i, found⟩ := importedRuntime profile available
  have member := Array.mem_of_getElem? found
  have indexed := foldRuntimeIndex symbolic.imports.toList
    (Std.HashSet.emptyWithCapacity symbolic.runtimeOperations.size) op
    (Or.inr ⟨_, Array.mem_toList_iff.mpr member, rfl⟩)
  simp only [CheckIndex.callSignature?, Module.checkIndex, ← Array.foldl_toList]
  exact ite_eq_left indexed

private theorem linkedValueSignature (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    (canonical : CanonicalArithProgram program)
    {target : CallTarget} {arity : Nat} {result : AbiKind} (call : CoreValueCall program target arity)
    (out : ArithCallResult program target result)
    (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
    ∃ sig, symbolic.checkIndex.callSignature? target = some sig ∧ ArithSignature sig arity result := by
  cases call with
  | runtime op sized objects =>
    have eq := congrArg (fun (xs : Array AbiKind) => xs[0]?) (objects.symm.trans out)
    change some AbiKind.tobject = some result at eq
    rw [← Option.some.inj eq]
    exact ⟨_, linkedRuntimeSignature profile available, sized, runtimeObjectParams op, objects, rfl⟩
  | named called =>
    rw [indexDeclarationLookup]
    exact linkedNamedSignature source profile canonical called out

private theorem arithBodyChecked (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    (canonical : CanonicalArithProgram program)
    {locals : LocalKinds} {body : List Instruction}
    (valid : ArithBody program locals (· ∈ symbolic.runtimeOperations) body)
    (ctx : CheckContext) (localKind : ∀ (row : FVarId × AbiKind), findLocalKind? locals row.1 = some row.2 → ctx.localKind? row.1 = some row.2)
    (calls : ∀ target, CallAvailable (· ∈ symbolic.runtimeOperations) target →
      ctx.callSignature? target = symbolic.checkIndex.callSignature? target)
    {resultKind : AbiKind} (result : resultKind.isObjectLike = true)
    (results : ctx.function.results = #[resultKind]) :
    checkInstructions ctx (some []) body = .ok { fallthrough := none } := by
  induction valid with
  | @ret row read =>
    have found := localKind row read.1
    have rel := coreObjectCompatible read.2 result
    simp [checkInstructions_cons, checkInstructions_nil, FirBlueprint.Targets.symbolicValidatorLocalGet,
      FirBlueprint.Targets.symbolicValidatorReturn, found, results, stackMatches, rel,
      Bind.bind, Except.bind, pure, Except.pure]
  | unreachable => simp [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      Bind.bind, Except.bind, pure, Except.pure]
  | @letCall inputs target storeRow tail reads call available store signature _ ih =>
    obtain ⟨sig, found, size, kinds, outKind, _⟩ := linkedValueSignature source profile canonical call signature available
    have aObj : ∀ k ∈ inputs.map Prod.snd, k.isObjectLike = true := by
      intro kind mem
      obtain ⟨row, member, rfl⟩ := List.mem_map.mp mem
      exact (reads row member).2
    have eObj : ∀ k ∈ sig.params.toList, k.isObjectLike = true :=
      fun k mem => Array.all_eq_true'.mp kinds k (Array.mem_toList_iff.mp mem)
    have pop := popObjectStack ctx.function.name (inputs.map Prod.snd) sig.params.toList
      (by simp [size]) aObj eObj
    have setPop : popKinds ctx.function.name [storeRow.2] [storeRow.2] = .ok [] := by
      have compatible : storeRow.2.leanCompatible storeRow.2 = true := by cases storeRow.2 <;> rfl
      simp [popKinds, stackMatches, compatible, pure, Except.pure]
    have called : checkInstruction ctx (some (inputs.map Prod.snd)) (.call target) =
        .ok { fallthrough := some [storeRow.2] } := by
      rw [FirBlueprint.Targets.symbolicValidatorCall, calls target available, found]
      simp only [Option.mapM_some, pop, outKind, List.nil_append, Bind.bind, Except.bind,
        pure, Except.pure]
      rfl
    have stored : checkInstruction ctx (some [storeRow.2]) (.localSet storeRow.1) =
        .ok { fallthrough := some [] } := by
      rw [FirBlueprint.Targets.symbolicValidatorLocalSet, localKind storeRow store]
      simp only [Option.mapM_some, setPop, Bind.bind, Except.bind, pure, Except.pure]
      rfl
    rw [List.append_assoc, symbolicReadPrefix ctx inputs (fun row mem => localKind row (reads row mem).1)]
    simp only [List.nil_append, List.cons_append, symbolicStep called, symbolicStep stored, ih]
  | @objectBranch row read tag linked yes no _ _ ihYes ihNo =>
    have tagSig : ctx.callSignature? (.runtime .getTag) = some (RuntimeOp.getTag.signature) :=
      (calls (.runtime .getTag) linked).trans (linkedRuntimeSignature profile linked)
    have readOne : checkInstruction ctx (some []) (.localGet row.1) =
        .ok { fallthrough := some [row.2] } := by
      rw [FirBlueprint.Targets.symbolicValidatorLocalGet, localKind row read.1]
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

  | @scalarBranch id read tag fits yes no _ _ ihYes ihNo =>
    have readOne : checkInstruction ctx (some []) (.localGet id) =
        .ok { fallthrough := some [.uint8] } := by
      rw [FirBlueprint.Targets.symbolicValidatorLocalGet, localKind (id, .uint8) read]
      rfl
    have constant : checkInstruction ctx (some [.uint8]) (.i32Const .uint8 tag) =
        .ok { fallthrough := some [.uint8, .uint8] } := by
      rw [checkInstruction]
      rfl
    have comparison : checkInstruction ctx (some [.uint8, .uint8]) .i32Eq =
        .ok { fallthrough := some [.uint32] } := by
      rw [checkInstruction]
      rfl
    have branch : checkInstruction ctx (some [.uint32]) (.ifElse yes no) =
        .ok { fallthrough := none } := by
      rw [checkInstruction]
      have popCondition : popKinds ctx.function.name [.uint32] [.uint32] = .ok [] := rfl
      simp only [Option.mapM_some, popCondition, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
        ihYes, ihNo, mergeFallthrough]
      rfl
    simp only [symbolicStep readOne, symbolicStep constant, symbolicStep comparison,
      symbolicStep branch, checkInstructions_nil]

private theorem arithBodyNoLabels {locals : LocalKinds} {available : RuntimeOp → Prop} {body : List Instruction}
    (valid : ArithBody program locals available body) : collectLabels body = [] := by
  have reads (rows : LocalKinds) : (readInstructions rows).flatMap collectLabelsInstruction = [] := by
    induction rows with
    | nil => rfl
    | cons _ rest ih => simpa [readInstructions, collectLabelsInstruction] using ih
  induction valid with
  | ret => simp [collectLabels_eq_flatMap, collectLabelsInstruction]
  | unreachable => simp [collectLabels_eq_flatMap, collectLabelsInstruction]
  | letCall read call linked store signature next ih =>
    simp only [collectLabels_eq_flatMap] at ih ⊢
    simp [List.flatMap_append, reads, collectLabelsInstruction, ih]
  | objectBranch read tag linked _ _ hy hn =>
    rw [collectLabels_eq_flatMap]
    simp [collectLabelsInstruction, hy, hn]

  | scalarBranch read tag fits _ _ hy hn =>
    rw [collectLabels_eq_flatMap]
    simp [collectLabelsInstruction, hy, hn]

private theorem indexedLocal (rows : LocalKinds)
    (unique : (rows.map (·.fst.name)).Nodup) {row : FVarId × AbiKind} (localRow : findLocalKind? rows row.1 = some row.2)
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
  simp [go row.1 rows unique idx, localRow]

private theorem arithValidatedFunction (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    (canonical : CanonicalArithProgram program) (fn : Function) (member : fn ∈ symbolic.functions) :
    validateFunctionWithIndex symbolic.checkIndex symbolic fn = .ok () := by
  obtain ⟨d, _, _, info⟩ := profile.functions fn member
  obtain ⟨kind, _, result, object⟩ := info.result
  let rows := fn.params ++ fn.locals
  let idx := rows.toList.foldl (fun map (id, kind) => map.insert id.name kind)
    (Std.HashMap.emptyWithCapacity rows.size)
  let ctx : CheckContext := {
    module := symbolic, function := fn, locals := rows.toList, localIndex? := some idx, index? := some symbolic.checkIndex }
  have indexed : ∀ (row : FVarId × AbiKind), findLocalKind? rows.toList row.1 = some row.2 → ctx.localKind? row.1 = some row.2 := by
    intro row read
    exact indexedLocal _ info.distinctLocals read _
  have checked := arithBodyChecked source profile canonical (profile.bodies fn member) ctx indexed (fun _ _ => rfl) object result
  have unique : (rows.map (·.fst)).toList.Nodup := by
    exact (by simpa only [Array.toList_map, List.map_map, Function.comp_def] using info.distinctLocals :
      ((rows.map (·.fst)).toList.map FVarId.name).Nodup).of_map _
  have labels := arithBodyNoLabels (profile.bodies fn member)
  dsimp only [ctx, rows, idx] at checked unique
  simp only [validateFunctionWithIndex, noDuplicate _ unique, labels,
    show firstDuplicateIndexed? (([] : List FVarId).toArray) = none from rfl,
    ← Array.foldl_toList, pure, Except.pure, Bind.bind, Except.bind]
  erw [checked]
  rfl

theorem arithFragmentValidated (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    (canonical : CanonicalArithProgram program) :
    validateModule symbolic = .ok () := by
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers profile.shape
  have lazy : validateLazyCacheInitializers symbolic = .ok () := by
    simp [validateLazyCacheInitializers, Fir.Wasm.Module.lazyCacheInitializersValid, init, listAllUnique,
      pure, Except.pure]
  simp only [validateModule, arithShape source profile, lazy, Bind.bind, Except.bind]
  exact arrayForM_ok _ _ (arithValidatedFunction source profile canonical)

private theorem numericRuntimeSlot (profile : ArithModule program symbolic) {op : RuntimeOp}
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
        generalize (NatOperation.ofName _).getD .add = op' at selects
        cases op' <;> cases selects
    exact ⟨slot, by simpa [FirTalos.callIndex?, FirTalos.findImportTarget?, pred, slot] using found,
      by simp [physicalSignatureAt, eq, good]⟩

private theorem arithPhysicalSignature {sig : Signature} {n : Nat} {result : AbiKind}
    (typed : ArithSignature sig n result) :
    physicalSignature sig = { params := List.replicate n .i32, results := [.i32] } := by
  obtain ⟨arity, params, out, resultPhysical⟩ := typed
  have mapped : (sig.params.toList.map FirTalos.abiKind) = List.replicate sig.params.toList.length .i32 :=
    List.map_eq_replicate_iff.mpr fun k mem =>
      (objectKindFacts (Array.all_eq_true'.mp params k (Array.mem_toList_iff.mp mem))).2.2
  simp [physicalSignature, mapped, arity, out, resultPhysical]

private theorem physicalValueCall (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    (canonical : CanonicalArithProgram program)
    {target : CallTarget} {arity : Nat} {result : AbiKind} (call : CoreValueCall program target arity)
    (out : ArithCallResult program target result)
    (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
    ∃ i, FirTalos.callIndex? symbolic target = some i ∧
      physicalSignatureAt symbolic i = some { params := List.replicate arity .i32, results := [.i32] } := by
  cases call with
  | runtime op sized natural =>
    obtain ⟨i, index, sig⟩ := numericRuntimeSlot profile available
    exact ⟨i, index, sig.trans (congrArg some (arithPhysicalSignature
      (result := .tobject) ⟨sized, runtimeObjectParams op, natural, rfl⟩))⟩
  | named called =>
    obtain ⟨sig, found, typed⟩ := linkedNamedSignature source profile canonical called out
    obtain ⟨i, index, eq⟩ := numericNamedSlot found
    exact ⟨i, index, eq.trans (congrArg some (arithPhysicalSignature typed))⟩

/-- The adapted bodies use positional locals and the same unified function
indices as Talos. The Boolean records a physical terminal instruction. -/
private inductive ArithPhysicalBody (signatureAt : Nat → Option Wasm.FuncType) (locals : Nat) :
    Wasm.Program → Bool → Prop where
  | ret {slot : Nat} (inBounds : slot < locals) : ArithPhysicalBody signatureAt locals [.localGet slot, .ret] true
  | letCall {inputs : List Nat} {callee output : Nat} {tail : Wasm.Program} {ends : Bool}
      (reads : ∀ i ∈ inputs, i < locals)
      (call : signatureAt callee = some { params := List.replicate inputs.length .i32, results := [.i32] })
      (store : output < locals) (next : ArithPhysicalBody signatureAt locals tail ends) :
      ArithPhysicalBody signatureAt locals (inputs.map Wasm.Instruction.localGet ++ [.call callee, .localSet output] ++ tail) ends
  | objectBranch {discr callee : Nat} {tag : UInt64} {yes no : Wasm.Program} {yEnds nEnds : Bool}
      (read : discr < locals) (call : signatureAt callee = some { params := [.i32], results := [.i64] })
      (onTag : ArithPhysicalBody signatureAt locals yes yEnds) (otherwise : ArithPhysicalBody signatureAt locals no nEnds) :
      ArithPhysicalBody signatureAt locals [.localGet discr, .call callee, .constI64 tag, .eqI64, .iff 0 0 yes no] false
  | scalarBranch {discr : Nat} {tag : UInt32} {yes no : Wasm.Program} {yEnds nEnds : Bool}
      (read : discr < locals)
      (onTag : ArithPhysicalBody signatureAt locals yes yEnds)
      (otherwise : ArithPhysicalBody signatureAt locals no nEnds) :
      ArithPhysicalBody signatureAt locals [.localGet discr, .const tag, .eq, .iff 0 0 yes no] false
  | unreachable : ArithPhysicalBody signatureAt locals [.unreachable] true

private theorem arithBodyNonempty {locals : LocalKinds} {available : RuntimeOp → Prop} {body : List Instruction}
    (valid : ArithBody program locals available body) : body ≠ [] := by cases valid <;> simp

private theorem adaptArithBody (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    (canonical : CanonicalArithProgram program)
    {fn : Function} {body : List Instruction} (valid : ArithBody program (fn.params ++ fn.locals).toList
      (· ∈ symbolic.runtimeOperations) body) (labels : FirTalos.LabelContext) :
    ∃ out, FirTalos.instructions symbolic fn labels body = .ok out ∧
      ArithPhysicalBody (physicalSignatureAt symbolic) (fn.params.size + fn.locals.size) out (explicitTerminal body) := by
  induction valid generalizing labels with
  | @ret row read =>
    obtain ⟨idx, slot, bound⟩ := physicalLocalSlot read.1
    have get := FirTalos.Correctness.instruction_localGet
      (sourceModule := symbolic) (labels := labels) (source := fn) (by simpa only [Array.toList_append] using slot)
    refine ⟨[.localGet idx, .ret], ?_, .ret (by simpa using bound)⟩
    simp only [FirTalos.instructions, get, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
  | unreachable => exact ⟨_, by simp [FirTalos.instructions, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure], .unreachable⟩
  | @letCall inputs target output tail reads call available store signature next ih =>
    obtain ⟨slots, size, bounds, args⟩ := adaptObjectReads inputs labels reads
    obtain ⟨callee, linked, signature⟩ := physicalValueCall source profile canonical call signature available
    obtain ⟨dst, storeSlot, storeBound⟩ := physicalLocalSlot store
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
      | none => exact False.elim (arithBodyNonempty next (List.getLast?_eq_none_iff.mp last))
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
  | @objectBranch row read tag linked yes no _ _ ihYes ihNo =>
    obtain ⟨discr, slot, bound⟩ := physicalLocalSlot read.1
    obtain ⟨callee, call, sig⟩ := numericRuntimeSlot profile linked
    obtain ⟨y, thenAdapt, thenBody⟩ := ihYes (none :: labels)
    obtain ⟨n, elseAdapt, elseBody⟩ := ihNo (none :: labels)
    have get := FirTalos.Correctness.instruction_localGet
      (sourceModule := symbolic) (labels := labels) (source := fn) (by simpa only [Array.toList_append] using slot)
    have encodedCall := FirTalos.Correctness.instruction_call (source := fn) (labels := labels) call
    have arms := FirTalos.Correctness.instruction_ifElse thenAdapt elseAdapt
    refine ⟨[.localGet discr, .call callee, .constI64 tag, .eqI64, .iff 0 0 y n], ?_,
      .objectBranch (by simpa using bound) (by simpa [physicalSignature, RuntimeOp.signature,
        FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType] using sig) thenBody elseBody⟩
    simp only [FirTalos.instructions, get, encodedCall, arms, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure]

  | @scalarBranch id read tag fits yes no _ _ ihYes ihNo =>
    obtain ⟨discr, slot, bound⟩ := physicalLocalSlot read
    obtain ⟨y, thenAdapt, thenBody⟩ := ihYes (none :: labels)
    obtain ⟨n, elseAdapt, elseBody⟩ := ihNo (none :: labels)
    have get := FirTalos.Correctness.instruction_localGet
      (sourceModule := symbolic) (labels := labels) (source := fn) (by simpa only [Array.toList_append] using slot)
    have arms := FirTalos.Correctness.instruction_ifElse thenAdapt elseAdapt
    refine ⟨[.localGet discr, .const tag, .eq, .iff 0 0 y n], ?_,
      .scalarBranch (by simpa using bound) thenBody elseBody⟩
    simp only [FirTalos.instructions, get, arms, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure]

private theorem physicalTypes {m : Wasm.Module} {locals : Nat} {body : Wasm.Program} {ends : Bool}
    (valid : ArithPhysicalBody m.funcSig? locals body ends) (labels : List Wasm.LabelType)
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
  | @objectBranch discr callee tag yes no yEnds nEnds read call _ _ ihYes ihNo =>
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

  | @scalarBranch discr tag yes no yEnds nEnds read _ _ ihYes ihNo =>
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
    simp [Wasm.Program.checkTypes, Wasm.Instruction.straightSig, hit, Wasm.ValueType.isDefaultable,
      Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat, Wasm.Module.vtCompat,
      Wasm.declaredTypes?, yBody, nBody, emptyResultTypes _ _ yEmpty, emptyResultTypes _ _ nEmpty,
      Bind.bind, Except.bind, pure, Except.pure]

private inductive ArithPhysicalRef (m : Wasm.Module) (locals : Nat) : Wasm.Instruction → Prop where
  | get {i : Nat} (ok : i < locals) : ArithPhysicalRef m locals (.localGet i)
  | set {i : Nat} (ok : i < locals) : ArithPhysicalRef m locals (.localSet i)
  | call {i : Nat} {sig : Wasm.FuncType} (ok : m.funcSig? i = some sig) : ArithPhysicalRef m locals (.call i)
  | const (n : UInt64) : ArithPhysicalRef m locals (.constI64 n)
  | const32 (n : UInt32) : ArithPhysicalRef m locals (.const n)
  | eq32 : ArithPhysicalRef m locals .eq
  | eq : ArithPhysicalRef m locals .eqI64
  | iff (yes no : Wasm.Program) : ArithPhysicalRef m locals (.iff 0 0 yes no)
  | ret : ArithPhysicalRef m locals .ret
  | unreachable : ArithPhysicalRef m locals .unreachable

private theorem physicalRefs {m : Wasm.Module} {locals : Nat} {body : Wasm.Program} {ends : Bool}
    (valid : ArithPhysicalBody m.funcSig? locals body ends) : ∀ i ∈ body.allInstrs, ArithPhysicalRef m locals i := by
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
    have only : ∀ i ∈ ([.unreachable] : Wasm.Program), ArithPhysicalRef m locals i := by
      intro i member
      have eq : i = Wasm.Instruction.unreachable := by simpa using member
      rw [eq]
      exact .unreachable
    exact only
  | @letCall inputs callee output tail ends reads call store _ ih =>
    rw [numericTape, List.flatMap_append, List.flatMap_append, ← numericTape (body := tail),
      ← numericTape (body := inputs.map Wasm.Instruction.localGet)]
    have head : ∀ i ∈ (Wasm.Program.allInstrs (inputs.map Wasm.Instruction.localGet)), ArithPhysicalRef m locals i := by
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
  | @objectBranch discr callee tag yes no _ _ read call _ _ ihYes ihNo =>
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

  | @scalarBranch discr tag yes no _ _ read _ _ ihYes ihNo =>
    rw [numericTape]
    intro i member
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.mem_append] at member
    rcases member with rfl | rfl | rfl | rfl | onTag | otherwise
    · exact .get read
    · exact .const32 tag
    · exact .eq32
    · exact .iff yes no
    · exact ihYes i onTag
    · exact ihNo i otherwise

private theorem physicalDepth {signatureAt : Nat → Option Wasm.FuncType} {locals : Nat} {body : Wasm.Program}
    {ends : Bool} (valid : ArithPhysicalBody signatureAt locals body ends) (depth : Nat) (extra : Wasm.Program)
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
  | @objectBranch discr callee tag yes no _ _ _ _ _ _ yCheck nCheck =>
    have hy : Wasm.Program.checkBranchDepth (depth + 1) yes = .ok () := by
      simpa only [List.append_nil] using yCheck (depth + 1) [] (by rw [Wasm.Program.checkBranchDepth.eq_def]; rfl)
    have hn : Wasm.Program.checkBranchDepth (depth + 1) no = .ok () := by
      simpa only [List.append_nil] using nCheck (depth + 1) [] (by rw [Wasm.Program.checkBranchDepth.eq_def]; rfl)
    rw [Wasm.Program.checkBranchDepth.eq_def] at rest
    rw [Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.cons_append, List.nil_append, List.forIn'_cons, hy, hn, Bind.bind,
      Except.bind, pure, Except.pure] using rest

  | @scalarBranch discr tag yes no _ _ _ _ _ yCheck nCheck =>
    have hy : Wasm.Program.checkBranchDepth (depth + 1) yes = .ok () := by
      simpa only [List.append_nil] using yCheck (depth + 1) [] (by rw [Wasm.Program.checkBranchDepth.eq_def]; rfl)
    have hn : Wasm.Program.checkBranchDepth (depth + 1) no = .ok () := by
      simpa only [List.append_nil] using nCheck (depth + 1) [] (by rw [Wasm.Program.checkBranchDepth.eq_def]; rfl)
    rw [Wasm.Program.checkBranchDepth.eq_def] at rest
    rw [Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.cons_append, List.nil_append, List.forIn'_cons, hy, hn, Bind.bind,
      Except.bind, pure, Except.pure] using rest

private structure AdaptedArithFunction (symbolic : Fir.Wasm.Module) (fn : Function) (target : Wasm.Function) : Prop where
  signature : { params := target.params, results := target.results : Wasm.FuncType } = physicalSignature fn.signature
  params : target.params = List.replicate fn.params.size .i32
  locals : target.locals = List.replicate fn.locals.size .i32
  results : target.results = [.i32]
  body : ∃ code ends, ArithPhysicalBody (physicalSignatureAt symbolic) (fn.params.size + fn.locals.size) code ends ∧
    target.body = code ++ terminalMarker ends

private theorem coreAdaptedFunction (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    (canonical : CanonicalArithProgram program) (fn : Function) (member : fn ∈ symbolic.functions) :
    ∃ target, FirTalos.function symbolic fn = .ok target ∧ AdaptedArithFunction symbolic fn target := by
  obtain ⟨declaration, _, _, info⟩ := profile.functions fn member
  obtain ⟨kind, _, result, object⟩ := info.result
  obtain ⟨body, adapted, coreBody⟩ := adaptArithBody source profile canonical (profile.bodies fn member) []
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
  have checked := arithBodyChecked source profile canonical (profile.bodies fn member) ctx (fun _ h => h)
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
    exact info.lanes row (by simp [Array.toList_append, List.mem_append_left _ mem])
  have localTypes : target.locals = List.replicate fn.locals.size .i32 := by
    apply List.map_eq_replicate_iff.mpr
    intro row mem
    exact info.lanes row (by simp [Array.toList_append, List.mem_append_right _ mem])
  exact ⟨target, by simp [FirTalos.function, adapted, terminal, target, Bind.bind, Except.bind,
      pure, Except.pure],
    signature, paramTypes, localTypes, by simp [target, result, (objectKindFacts object).2.2], _, _, coreBody, rfl⟩

private theorem coreAdaptedFunctions (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    (canonical : CanonicalArithProgram program) :
    ∃ fns, symbolic.functions.toList.mapM (FirTalos.function symbolic) = .ok fns ∧
      List.Forall₂ (AdaptedArithFunction symbolic) symbolic.functions.toList fns := by
  have go (fns : List Function) (mem : ∀ fn ∈ fns, fn ∈ symbolic.functions) :
      ∃ target, fns.mapM (FirTalos.function symbolic) = .ok target ∧
        List.Forall₂ (AdaptedArithFunction symbolic) fns target := by
    induction fns with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons hd tl ih =>
      obtain ⟨f, adapted, verified⟩ := coreAdaptedFunction source profile canonical hd (mem hd (by simp))
      obtain ⟨fs, rest, others⟩ := ih fun f member => mem f (List.mem_cons_of_mem _ member)
      exact ⟨f :: fs, by simp [adapted, rest, Bind.bind, Except.bind, pure, Except.pure], .cons verified others⟩
  exact go _ fun fn h => Array.mem_toList_iff.mp h

private theorem alignedSignatures {fns : List Wasm.Function}
    (aligned : List.Forall₂ (AdaptedArithFunction symbolic) symbolic.functions.toList fns) :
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

private theorem exportIndex (profile : ArithModule program symbolic) {name : Name}
    (member : name ∈ symbolic.exports.toList) :
    ∃ i, symbolic.functions.findIdx? (·.name == name) = some i ∧ i < symbolic.functions.size := by
  rw [layoutExports profile, Array.toList_map] at member
  obtain ⟨fn, mem, named⟩ := List.mem_map.mp member
  have existsFn := Array.findIdx?_eq_some_of_exists (p := fun (f : Function) => f.name == name)
    ⟨fn, Array.mem_toList_iff.mp mem, by simp [named]⟩
  exact ⟨_, existsFn, (Array.findIdx?_eq_some_iff_getElem.mp existsFn).choose⟩

private theorem physicalInterface (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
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

private theorem checkArithFunctionTypes {symbolic : Fir.Wasm.Module} {fn : Function} {f : Wasm.Function}
    {m : Wasm.Module} (expected : m.funcSig? = physicalSignatureAt symbolic)
    (info : AdaptedArithFunction symbolic fn f) : m.checkFuncStraight f = .ok () := by
  obtain ⟨body, ends, valid, terminal⟩ := info.body
  have typed : ArithPhysicalBody m.funcSig? (fn.params.size + fn.locals.size) body ends := expected ▸ valid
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

private theorem arithPhysicalValidated (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    {fns : List Wasm.Function} (aligned : List.Forall₂ (AdaptedArithFunction symbolic) symbolic.functions.toList fns) :
    (physicalModule symbolic fns).validate = .ok () := by
  have memberInfo (f : Wasm.Function) (member : f ∈ fns) : ∃ fn, AdaptedArithFunction symbolic fn f := by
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
  have bound {fn : Function} {f : Wasm.Function} (info : AdaptedArithFunction symbolic fn f) :
      f.params.length + f.locals.length = fn.params.size + fn.locals.size := by
    simp [info.params, info.locals]
  have refs (f : Wasm.Function) (member : f ∈ fns) :
      ∀ i ∈ f.body.allInstrs, ArithPhysicalRef target (f.params.length + f.locals.length) i := by
    obtain ⟨fn, info⟩ := memberInfo f member
    obtain ⟨body, ends, valid, eq⟩ := info.body
    have known : ArithPhysicalBody target.funcSig? _ _ _ := signatureEq ▸ valid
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
    exact checkArithFunctionTypes signatureEq info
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
theorem arithFragmentAdapted (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    (canonical : CanonicalArithProgram program) :
    ∃ target, FirTalos.adapt symbolic = .ok target := by
  obtain ⟨functions, adapted, aligned⟩ := coreAdaptedFunctions source profile canonical
  have targetValid := arithPhysicalValidated source profile aligned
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
  simp only [FirTalos.adapt, arithFragmentValidated source profile canonical, adapted, memory, noGlobals,
    Option.map_none, Option.toList_none, List.filterMap_nil, pure, Except.pure, Bind.bind, Except.bind]
  change (match (physicalModule symbolic functions).validate with
    | .ok _ => _
    | .error error => throw (FirTalos.AdapterError.targetValidation error)) = _
  rw [targetValid]
  rfl

private theorem resolveArithImports (ops : List RuntimeOp) (typed : ∀ op ∈ ops, CoreRuntimeOp op)
    (exts : List Fir.Wasm.Import) (ext : ∀ row ∈ exts, ∃ op, row = arithImport op) (start index : Nat) :
    ∃ hosts, resolveImports index ((ops.zipIdx start).map (fun (op, i) => runtimeImport i op) ++ exts) = .ok hosts := by
  induction ops generalizing index start with
  | nil =>
    simp only [List.zipIdx_nil, List.map_nil, List.nil_append]
    induction exts generalizing index with
    | nil => exact ⟨[], rfl⟩
    | cons row rest ih =>
      obtain ⟨op, rfl⟩ := ext row (by simp)
      obtain ⟨tail, resolved⟩ := ih (fun row mem => ext row (List.mem_cons_of_mem _ mem)) (index + 1)
      cases op <;> exact ⟨_ :: tail, by
        unfold resolveImports
        dsimp [arithImport, NatOperation.resultKind, NatOperation.resultType]
        rw [resolved]
        rfl⟩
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

/-- The adapter's runtime and arithmetic imports resolve in the production host
order. Actual external responses are supplied by the execution contract. -/
theorem arithFragmentResolved (source : ArithProgram program entryName) (profile : ArithModule program symbolic)
    (canonical : CanonicalArithProgram program) :
    ∃ hosts, resolveHosts symbolic = .ok hosts := by
  let ops := symbolic.runtimeOperations
  have ordering : (ops.mapIdx runtimeImport).toList = ops.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
    apply List.ext_getElem <;> simp [List.getElem_zipIdx]
  have externals : ∀ row ∈ (arithExternalImports program).toList, ∃ op, row = arithImport op := by
    obtain ⟨ext, rows, _⟩ := externalRows source
    intro row mem
    rw [rows] at mem
    obtain ⟨op, _, eq⟩ := List.mem_map.mp mem
    exact ⟨op, eq.symm⟩
  obtain ⟨hosts, resolved⟩ := resolveArithImports ops.toList
    (fun op mem => profile.operations op (Array.mem_toList_iff.mp mem)) (arithExternalImports program).toList
    externals 0 0
  dsimp only [ops] at ordering resolved
  refine ⟨{ hosts }, ?_⟩
  simp only [resolveHosts, arithFragmentValidated source profile canonical, layoutImports profile,
    Array.toList_append, ordering, resolved, Bind.bind, Except.bind, pure, Except.pure]

/-- Each canonical arithmetic-fragment program passes the original lowering,
symbolic validator, Talos adapter, and concrete host resolver. -/
theorem arithFragmentCompilerAcceptance
    (source : ArithProgram program entryName) :
    program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧
    cachedDeclarationNames program = #[] ∧ validateSupported program = .ok () ∧
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts := by
  let canonical := source.canonical
  have supported := arithWasmSupported source canonical
  obtain ⟨symbolic, lowered, profile⟩ := arithFragmentLowering source canonical
  obtain ⟨target, adapted⟩ := arithFragmentAdapted source profile canonical
  obtain ⟨hosts, resolved⟩ := arithFragmentResolved source profile canonical
  exact ⟨source.namesUnique, supported.impureHygienic, supported, arithCacheEmpty source,
    arithValidateSupported source canonical, symbolic, target, hosts, lowered, arithFragmentValidated source profile canonical, adapted, resolved⟩

namespace Examples

private abbrev obj := LCNF.ImpureType.tobject
private abbrev byte := LCNF.ImpureType.uint8

private def param (name : Name) : LCNF.Param .impure :=
  { fvarId := ⟨name⟩, binderName := name, type := obj, borrow := false }

private def arg (name : Name) : LCNF.Arg .impure := .fvar ⟨name⟩

private def letDecl (name : Name) (type : Expr) (value : LCNF.LetValue .impure) :
    LCNF.LetDecl .impure :=
  { fvarId := ⟨name⟩, binderName := name, type, value }

private def boolTrue : LCNF.CtorInfo :=
  { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }

private def externDecl (operation : NatOperation) : LCNF.Decl .impure :=
  { name := operation.name, levelParams := [], inlineAttr? := none,
    params := #[param `left, param `right], type := operation.resultType, value := .extern { entries := [] } }

def factorialEntry : Name := `arithFactorial

def triangularSumEntry : Name := `arithTriangularSum

private def recursiveDecl (name : Name) (decision combine : NatOperation)
    (test base : Nat) : LCNF.Decl .impure :=
  let baseCase : LCNF.Code .impure :=
    .let (letDecl `base obj (.lit (.nat base))) (.return ⟨`base⟩)
  let stepCase : LCNF.Code .impure :=
    .let (letDecl `one obj (.lit (.nat 1))) <|
    .let (letDecl `predecessor obj (.fap ``Nat.sub #[arg `input, arg `one])) <|
    .let (letDecl `recursive obj (.fap name #[arg `predecessor])) <|
    .let (letDecl `result obj (.fap combine.name #[arg `input, arg `recursive])) <|
    .return ⟨`result⟩
  let body := .let (letDecl `threshold obj (.lit (.nat test))) <|
    .let (letDecl `done byte (.fap decision.name #[arg `input, arg `threshold])) <|
    .cases ⟨``Bool, obj, ⟨`done⟩, #[.ctorAlt boolTrue baseCase, .default stepCase]⟩
  { name, levelParams := [], inlineAttr? := none, params := #[param `input],
    type := obj, value := .code body }

def factorialProgram : ImpureProgram :=
  ⟨#[recursiveDecl factorialEntry .eq .mul 0 1, externDecl .eq, externDecl .sub, externDecl .mul]⟩

def triangularSumProgram : ImpureProgram :=
  ⟨#[recursiveDecl triangularSumEntry .lt .add 1 0, externDecl .lt, externDecl .sub, externDecl .add]⟩

theorem factorialArithProgram :
    ArithProgram factorialProgram factorialEntry := by decide +kernel

theorem triangularSumArithProgram :
    ArithProgram triangularSumProgram triangularSumEntry := by decide +kernel


end Examples

end FirBlueprint.Targets.ArithFragment
