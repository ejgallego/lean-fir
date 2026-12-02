import FirBlueprint.Targets.JoinFragmentLowering
import FirBlueprint.Targets.CoreFragmentAcceptance
import FirBlueprint.Targets.NatFragmentAcceptance

/-! Symbolic validation, Talos adaptation, and host resolution for Tier 3. -/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (paramIds)
open FirBlueprint.Contracts.CoreFragment FirBlueprint.Contracts.JoinFragment
open FirBlueprint.Targets.CoreFragment (ObjectLocal CoreRuntimeOp CoreValueCall CallAvailable
  readInstructions coreObjectCompatible coreExternalImports coreSymbolicModule)
open private firstDuplicateIndexed? hashSetOfArray insertDeclarationCall
  validateModuleShapeWithIndex validateLazyCacheInitializers validateFunctionWithIndex
  checkBinaryPhysical representativeKind from Fir.Wasm.Validate
open private resolveImports from FirTalos.ConcreteResolver
open private noDuplicate foldRuntimeIndex foldLocalIndex importKeysNodup from FirBlueprint.Targets.NatFragmentAcceptance
open private FirBlueprint.Targets.CoreFragment.callTarget
  FirBlueprint.Targets.CoreFragment.arrayForM_ok
  FirBlueprint.Targets.CoreFragment.objectKindFacts from FirBlueprint.Targets.CoreFragmentLowering

open private FirBlueprint.Targets.CoreFragment.runtimeKeyMember
  FirBlueprint.Targets.CoreFragment.runtimeImportName
  FirBlueprint.Targets.CoreFragment.runtimeNamesNodup
  FirBlueprint.Targets.CoreFragment.checkedImportPrefix
  FirBlueprint.Targets.CoreFragment.validateCoreOperations
  FirBlueprint.Targets.CoreFragment.forIn_ok
  FirBlueprint.Targets.CoreFragment.foldNamedIndex
  FirBlueprint.Targets.CoreFragment.indexDeclarationLookup
  FirBlueprint.Targets.CoreFragment.declNameOfLookup
  FirBlueprint.Targets.CoreFragment.runtimeObjectParams
  FirBlueprint.Targets.CoreFragment.objectStackMatches
  FirBlueprint.Targets.CoreFragment.popObjectStack
  FirBlueprint.Targets.CoreFragment.symbolicStep
  FirBlueprint.Targets.CoreFragment.symbolicReadPrefix
  FirBlueprint.Targets.CoreFragment.objectSingleton
  FirBlueprint.Targets.CoreFragment.indexedObjectLocal
  FirBlueprint.Targets.CoreFragment.physicalSignature
  FirBlueprint.Targets.CoreFragment.physicalSignatureAt
  FirBlueprint.Targets.CoreFragment.indexOfFound
  FirBlueprint.Targets.CoreFragment.numericNamedSlot
  FirBlueprint.Targets.CoreFragment.objectPhysicalSignature
  FirBlueprint.Targets.CoreFragment.physicalLocalSlot
  FirBlueprint.Targets.CoreFragment.explicitTerminal
  FirBlueprint.Targets.CoreFragment.adaptObjectReads
  FirBlueprint.Targets.CoreFragment.numericReads
  FirBlueprint.Targets.CoreFragment.applyObjectCall
  FirBlueprint.Targets.CoreFragment.emptyResultTypes
  FirBlueprint.Targets.CoreFragment.numericTape
  FirBlueprint.Targets.CoreFragment.depthOfReads
  FirBlueprint.Targets.CoreFragment.terminalMarker
  FirBlueprint.Targets.CoreFragment.physicalModule
  FirBlueprint.Targets.CoreFragment.alignedSignatures
  FirBlueprint.Targets.CoreFragment.resolveCoreImports
  from FirBlueprint.Targets.CoreFragmentAcceptance

namespace FirBlueprint.Targets.JoinFragment

open NatFragment (additionImport objectRows)

variable {program : ImpureProgram} {entryName : Name} {symbolic : Fir.Wasm.Module}

private theorem coreNamesNodup (source : JoinProgram program entryName) :
    (program.decls.toList.map (·.name)).Nodup := by
  simpa only [List.nodup_iff_pairwise_ne, List.pairwise_map, Fir.LeanIR.Program.NamesUnique] using source.namesUnique

private theorem sameDeclaration (source : JoinProgram program entryName)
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

private theorem externalName (source : JoinProgram program entryName) {d : LCNF.Decl .impure}
    (member : d ∈ program.decls.toList) (ext : isCodeDecl d = false) :
    d.name = ``Nat.add ∧ d.params.size = 2 := by
  cases val : d.value with
  | code _ => simp [isCodeDecl, val] at ext
  | extern _ => simpa only [val] using (source.declarations d member).2.2

private theorem externalRows (source : JoinProgram program entryName) :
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

private theorem layoutImports (profile : JoinModule program symbolic) :
    symbolic.imports = symbolic.runtimeOperations.mapIdx runtimeImport ++ coreExternalImports program := by
  have ops := congrArg Fir.Wasm.Module.runtimeOperations profile.shape
  have imports := congrArg Fir.Wasm.Module.imports profile.shape
  rw [ops]
  exact imports

private theorem layoutExports (profile : JoinModule program symbolic) :
    symbolic.exports = symbolic.functions.map (·.name) :=
  congrArg Fir.Wasm.Module.exports profile.shape

private theorem importedRuntime (profile : JoinModule program symbolic) {op : RuntimeOp}
    (member : op ∈ symbolic.runtimeOperations) :
    ∃ i, symbolic.imports[i]? = some (runtimeImport i op) := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  refine ⟨i, ?_⟩
  simp [layoutImports profile, Array.getElem?_append_left, hi]

private theorem shapeDeclNames (source : JoinProgram program entryName) (profile : JoinModule program symbolic) :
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
    obtain ⟨i, _, rfl⟩ := FirBlueprint.Targets.CoreFragment.runtimeKeyMember (Array.mem_toList_iff.mp member)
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

private theorem coreShape (source : JoinProgram program entryName) (profile : JoinModule program symbolic) :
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
      exact FirBlueprint.Targets.CoreFragment.runtimeNamesNodup ops profile.operations
    · rw [ext]
      simp only [Array.map_append, Array.toList_append, Array.toList_map, List.nodup_append]
      refine ⟨FirBlueprint.Targets.CoreFragment.runtimeNamesNodup ops profile.operations, by simp, ?_⟩
      intro name member other otherMem eq
      obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp member
      obtain ⟨i, _, rfl⟩ := FirBlueprint.Targets.CoreFragment.runtimeKeyMember (Array.mem_toList_iff.mp rowMem)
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
    exact FirBlueprint.Targets.CoreFragment.checkedImportPrefix _ _ (ext.imp (congrArg Array.toList) (congrArg Array.toList)) 0 0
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

private theorem importOfExtern (profile : JoinModule program symbolic) {d : LCNF.Decl .impure}
    (member : d ∈ program.decls.toList) (isExtern : isCodeDecl d = false) :
    additionImport ∈ symbolic.imports := by
  rw [layoutImports profile]
  apply Array.mem_append.mpr
  right
  apply Array.mem_map.mpr
  exact ⟨d, Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp member, by simp [isExtern]⟩, rfl⟩

private theorem importedDecl (profile : JoinModule program symbolic) {row : Fir.Wasm.Import} {name : Name}
    (member : row ∈ symbolic.imports) (named : row.declaration? = some name) :
    row = additionImport ∧ name = ``Nat.add ∧
      ∃ d ∈ program.decls.toList, !isCodeDecl d = true := by
  rw [layoutImports profile, Array.mem_append] at member
  rcases member with rowMem | external
  · obtain ⟨i, _, rfl⟩ := FirBlueprint.Targets.CoreFragment.runtimeKeyMember rowMem
    cases named
  · obtain ⟨d, member, rfl⟩ := Array.mem_map.mp external
    obtain ⟨member, ext⟩ := Array.mem_filter.mp member
    exact ⟨rfl, (Option.some.inj named).symm, d, Array.mem_toList_iff.mpr member, ext⟩

private theorem objectParams {d : LCNF.Decl .impure} {fn : Function} (info : JoinFunction program d fn) :
    fn.signature.params = Array.replicate d.params.size .tobject := by
  rw [Function.signature, info.params]
  apply Array.toList_inj.mp
  simp [objectRows, paramIds, List.map_map, Function.comp_def]

private theorem executableFunction (profile : JoinModule program symbolic)
    {d : LCNF.Decl .impure} (member : d ∈ program.decls.toList) (hasCode : isCodeDecl d = true) :
    ∃ fn ∈ symbolic.functions, fn.name = d.name := by
  have memberName : d.name ∈ symbolic.functions.toList.map Function.name := by
    rw [profile.names]
    exact List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨member, hasCode⟩, rfl⟩
  obtain ⟨fn, mem, named⟩ := List.mem_map.mp memberName
  exact ⟨fn, Array.mem_toList_iff.mp mem, named⟩

private theorem noImportForCode (source : JoinProgram program entryName) (profile : JoinModule program symbolic)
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

private theorem linkedNamedSignature (source : JoinProgram program entryName) (profile : JoinModule program symbolic)
    {name : Name} {arity : Nat} (valid : CoreCall program name arity) :
    ∃ signature, symbolic.callSignature? (.declaration name) = some signature ∧ ObjectSignature signature arity := by
  obtain ⟨d, found, _, sized⟩ := FirBlueprint.Targets.CoreFragment.callTarget valid
  have member := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
  have named := FirBlueprint.Targets.CoreFragment.declNameOfLookup found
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

private theorem linkedRuntimeSignature (profile : JoinModule program symbolic) {op : RuntimeOp}
    (available : op ∈ symbolic.runtimeOperations) :
    symbolic.checkIndex.callSignature? (.runtime op) = some op.signature := by
  obtain ⟨i, found⟩ := importedRuntime profile available
  have member := Array.mem_of_getElem? found
  have indexed := foldRuntimeIndex symbolic.imports.toList
    (Std.HashSet.emptyWithCapacity symbolic.runtimeOperations.size) op
    (Or.inr ⟨_, Array.mem_toList_iff.mpr member, rfl⟩)
  simp only [CheckIndex.callSignature?, Module.checkIndex, ← Array.foldl_toList]
  exact ite_eq_left indexed

private theorem linkedValueSignature (source : JoinProgram program entryName) (profile : JoinModule program symbolic)
    {target : CallTarget} {arity : Nat} (call : CoreValueCall program target arity)
    (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
    ∃ sig, symbolic.checkIndex.callSignature? target = some sig ∧ ObjectSignature sig arity := by
  cases call with
  | runtime op sized result => exact ⟨_, linkedRuntimeSignature profile available,
      sized, FirBlueprint.Targets.CoreFragment.runtimeObjectParams op, .tobject, result, rfl⟩
  | named called =>
    rw [FirBlueprint.Targets.CoreFragment.indexDeclarationLookup]
    exact linkedNamedSignature source profile called



private def LabelSlots (ctx : CheckContext) (labels : List FVarId)
    (start : Option OperandStack) : Prop :=
  ∀ label ∈ labels, ∃ target, ctx.findLabel? label = some target ∧
    (start.isSome = true → target.stack? = some [])

private theorem readsChecked (ctx : CheckContext) {locals : LocalKinds}
    (localKind : ∀ row, ObjectLocal locals row → ctx.localKind? row.1 = some row.2)
    (gets : List Instruction) (reads : ∀ inst ∈ gets, JoinRead locals inst) :
    ∃ kinds : List AbiKind, kinds.length = gets.length ∧
      (∀ kind ∈ kinds, kind.isObjectLike = true) ∧
      ∀ start rest, checkInstructions ctx start (gets ++ rest) =
        checkInstructions ctx (start.map (· ++ kinds)) rest := by
  induction gets with
  | nil => exact ⟨[], rfl, by simp, fun start _ => by cases start <;> simp⟩
  | cons inst tail ih =>
    obtain ⟨kinds, count, objects, checked⟩ :=
      ih (fun i member => reads i (List.mem_cons_of_mem _ member))
    have pushRead {kind : AbiKind} (obj : kind.isObjectLike = true)
        (head : ∀ start, checkInstruction ctx start inst =
          .ok { fallthrough := start.map (· ++ [kind]) }) :
        ∃ out : List AbiKind, out.length = (inst :: tail).length ∧
          (∀ kind ∈ out, kind.isObjectLike = true) ∧
          ∀ start rest, checkInstructions ctx start ((inst :: tail) ++ rest) =
            checkInstructions ctx (start.map (· ++ out)) rest := by
      refine ⟨kind :: kinds, by simp [count], ?_, ?_⟩
      · intro k member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact obj
        · exact objects k inTail
      · intro start rest
        simp only [List.cons_append, FirBlueprint.Targets.CoreFragment.symbolicStep (head _), checked]
        cases start <;> simp [List.append_assoc]
    cases reads inst (by simp) with
    | ordinary read =>
      apply pushRead read.2
      intro start
      rw [FirBlueprint.Targets.symbolicValidatorLocalGet, localKind _ read]
    | object read =>
      apply pushRead (rfl : AbiKind.object.isObjectLike = true)
      intro start
      rw [checkInstruction, localKind (⟨_, .tobject⟩ : FVarId × AbiKind) ⟨read, rfl⟩]
      rfl

private theorem writesChecked (ctx : CheckContext) {locals : LocalKinds}
    (localKind : ∀ row, ObjectLocal locals row → ctx.localKind? row.1 = some row.2)
    (sets : LocalKinds) (writes : ∀ row ∈ sets, ObjectLocal locals row)
    (kinds : List AbiKind) (object : ∀ kind ∈ kinds, kind.isObjectLike = true)
    (arity : kinds.length = sets.length) (start : Option OperandStack) (rest : List Instruction) :
    checkInstructions ctx (start.map (· ++ kinds)) (sets.map (fun row => .localSet row.1) ++ rest) =
      checkInstructions ctx start rest := by
  induction sets generalizing kinds with
  | nil =>
    have : kinds = [] := List.length_eq_zero_iff.mp arity
    subst kinds
    cases start <;> simp
  | cons row tail ih =>
    have nonempty : kinds ≠ [] := by intro eq; simp [eq] at arity
    have splitLast : ∃ ks k, kinds = ks ++ [k] :=
      ⟨_, _, (List.dropLast_concat_getLast nonempty).symm⟩
    obtain ⟨ks, k, rfl⟩ := splitLast
    have read := writes row (by simp)
    have objectLast : k.isObjectLike = true := object _ (by simp)
    have compatible := coreObjectCompatible objectLast read.2
    have step : checkInstruction ctx (start.map (· ++ (ks ++ [k]))) (.localSet row.1) =
        .ok { fallthrough := start.map (· ++ ks) } := by
      rw [FirBlueprint.Targets.symbolicValidatorLocalSet, localKind row read]
      cases start <;>
        simp [popKinds, stackMatches, compatible, Bind.bind, Except.bind, pure, Except.pure]
      rw [← List.append_assoc]
      exact List.take_left' (by simp)
    simp only [List.map_cons, List.cons_append, FirBlueprint.Targets.CoreFragment.symbolicStep step]
    exact ih (fun r mem => writes r (List.mem_cons_of_mem _ mem)) ks
      (fun a mem => object a (List.mem_append_left _ mem)) (by simp at arity; omega)

private theorem joinBodyChecked (source : JoinProgram program entryName) (profile : JoinModule program symbolic)
    {locals : LocalKinds} {body : List Instruction} {labels : List FVarId}
    (valid : JoinBody program locals (· ∈ symbolic.runtimeOperations) labels body)
    (ctx : CheckContext) (localKind : ∀ row, ObjectLocal locals row → ctx.localKind? row.1 = some row.2)
    (calls : ∀ target, CallAvailable (· ∈ symbolic.runtimeOperations) target →
      ctx.callSignature? target = symbolic.checkIndex.callSignature? target)
    {resultKind : AbiKind} (result : resultKind.isObjectLike = true)
    (results : ctx.function.results = #[resultKind])
    (start : Option OperandStack) (initial : start = none ∨ start = some [])
    (slots : LabelSlots ctx labels start) :
    ∃ branches, checkInstructions ctx start body = .ok { fallthrough := none, branches } ∧
      (∀ label ∈ branches, label ∈ labels) ∧ (start = none → branches = []) := by
  induction valid generalizing ctx start with
  | @ret labels row read =>
    refine ⟨[], ?_, by simp, fun _ => rfl⟩
    rcases initial with rfl | rfl <;>
      simp [checkInstructions_cons, checkInstructions_nil, FirBlueprint.Targets.symbolicValidatorLocalGet,
        FirBlueprint.Targets.symbolicValidatorReturn, localKind row read, results, stackMatches,
        coreObjectCompatible read.2 result, Bind.bind, Except.bind, pure, Except.pure]
  | unreachable =>
    exact ⟨[], by simp [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      Bind.bind, Except.bind, pure, Except.pure], by simp, fun _ => rfl⟩
  | @letCall labels inputs target storeRow tail reads call available store _ ih =>
    obtain ⟨sig, found, size, kinds, out, outKind, outObject⟩ := linkedValueSignature source profile call available
    have aObj : ∀ k ∈ inputs.map Prod.snd, k.isObjectLike = true := by
      intro kind mem
      obtain ⟨row, member, rfl⟩ := List.mem_map.mp mem
      exact (reads row member).2
    have eObj : ∀ k ∈ sig.params.toList, k.isObjectLike = true :=
      fun k mem => Array.all_eq_true'.mp kinds k (Array.mem_toList_iff.mp mem)
    have pop := FirBlueprint.Targets.CoreFragment.popObjectStack ctx.function.name
      (inputs.map Prod.snd) sig.params.toList (by simp [size]) aObj eObj
    have setPop := FirBlueprint.Targets.CoreFragment.popObjectStack ctx.function.name [out] [storeRow.2] rfl
      (FirBlueprint.Targets.CoreFragment.objectSingleton _ outObject)
      (FirBlueprint.Targets.CoreFragment.objectSingleton _ store.2)
    have called : checkInstruction ctx (start.map (· ++ inputs.map Prod.snd)) (.call target) =
        .ok { fallthrough := start.map (· ++ [out]) } := by
      rw [FirBlueprint.Targets.symbolicValidatorCall, calls target available, found]
      rcases initial with rfl | rfl <;>
        simp [pop, outKind, Bind.bind, Except.bind, pure, Except.pure]
    have stored : checkInstruction ctx (start.map (· ++ [out])) (.localSet storeRow.1) =
        .ok { fallthrough := start } := by
      rw [FirBlueprint.Targets.symbolicValidatorLocalSet, localKind storeRow store]
      rcases initial with rfl | rfl <;>
        simp [setPop, Bind.bind, Except.bind, pure, Except.pure]
    have args : checkInstructions ctx start (readInstructions inputs ++
        ([.call target, .localSet storeRow.1] ++ tail)) =
        checkInstructions ctx (start.map (· ++ inputs.map Prod.snd)) ([.call target, .localSet storeRow.1] ++ tail) := by
      rcases initial with rfl | rfl
      · have generic := readsChecked ctx localKind (readInstructions inputs) (by
          intro inst member
          obtain ⟨row, mem, rfl⟩ := List.mem_map.mp member
          exact .ordinary (reads row mem))
        obtain ⟨_, _, _, eq⟩ := generic
        exact eq none _
      · exact FirBlueprint.Targets.CoreFragment.symbolicReadPrefix ctx inputs
          (fun row member => localKind row (reads row member)) [] _
    obtain ⟨branches, checked, exits, disabled⟩ := ih ctx localKind calls results start initial slots
    refine ⟨branches, ?_, exits, disabled⟩
    rw [List.append_assoc, args]
    simpa only [List.cons_append, List.nil_append,
      FirBlueprint.Targets.CoreFragment.symbolicStep called,
      FirBlueprint.Targets.CoreFragment.symbolicStep stored] using checked
  | @branch labels row read tag linked yes no _ _ ihYes ihNo =>
    obtain ⟨yesBr, yesChecked, yesExits, yesDead⟩ := ihYes ctx localKind calls results start initial slots
    obtain ⟨noBr, noChecked, noExits, noDead⟩ := ihNo ctx localKind calls results start initial slots
    refine ⟨yesBr ++ noBr, ?_, fun label mem => (List.mem_append.mp mem).elim
      (yesExits label) (noExits label), fun dead => by simp [yesDead dead, noDead dead]⟩
    have tagSig : ctx.callSignature? (.runtime .getTag) = some (RuntimeOp.getTag.signature) :=
      (calls (.runtime .getTag) linked).trans (linkedRuntimeSignature profile linked)
    have readOne : checkInstruction ctx start (.localGet row.1) =
        .ok { fallthrough := start.map (· ++ [row.2]) } := by
      rw [FirBlueprint.Targets.symbolicValidatorLocalGet, localKind row read]
    have pop := FirBlueprint.Targets.CoreFragment.popObjectStack ctx.function.name [row.2] [.tobject] rfl
      (FirBlueprint.Targets.CoreFragment.objectSingleton _ read.2)
      (FirBlueprint.Targets.CoreFragment.objectSingleton _ rfl)
    have readTag : checkInstruction ctx (start.map (· ++ [row.2])) (.call (.runtime .getTag)) =
        .ok { fallthrough := start.map (· ++ [.uint64]) } := by
      rw [FirBlueprint.Targets.symbolicValidatorCall, tagSig]
      rcases initial with rfl | rfl <;>
        simp [RuntimeOp.signature, pop, Bind.bind, Except.bind, pure, Except.pure]
    have comparison : checkInstruction ctx (start.map (· ++ [.uint64, .uint64])) .i64Eq =
        .ok { fallthrough := start.map (· ++ [.uint32]) } := by
      rcases initial with rfl | rfl <;> rw [checkInstruction] <;> rfl
    have constant : checkInstruction ctx (start.map (· ++ [.uint64])) (.i64Const .uint64 tag) =
        .ok { fallthrough := start.map (· ++ [.uint64, .uint64]) } := by
      rcases initial with rfl | rfl <;> rw [checkInstruction] <;> rfl
    simp only [FirBlueprint.Targets.CoreFragment.symbolicStep readOne,
      FirBlueprint.Targets.CoreFragment.symbolicStep readTag,
      FirBlueprint.Targets.CoreFragment.symbolicStep constant,
      FirBlueprint.Targets.CoreFragment.symbolicStep comparison,
      checkInstructions_cons, checkInstructions_nil]
    rw [checkInstruction]
    have popCondition : popKinds ctx.function.name [.uint32] [.uint32] = .ok [] := rfl
    rcases initial with rfl | rfl <;>
      simp [popCondition, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
        yesChecked, noChecked, mergeFallthrough]
  | @join labels label entry body _ _ inside after =>
    let nested := { ctx with labels := { fvarId := label, stack? := start } :: ctx.labels }
    have nestedSlots : LabelSlots nested (label :: labels) start := by
      intro child member
      by_cases same : label.name = child.name
      · refine ⟨{ fvarId := label, stack? := start }, ?_, ?_⟩
        · simp [nested, CheckContext.findLabel?, same]
        · intro reachable
          rcases initial with rfl | rfl
          · cases reachable
          · rfl
      · have old := (List.mem_cons.mp member).resolve_left (fun eq => same (congrArg FVarId.name eq.symm))
        obtain ⟨target, found, stack⟩ := slots child old
        exact ⟨target, by simpa [nested, CheckContext.findLabel?, same] using found, stack⟩
    obtain ⟨entryBr, entryChecked, entryExits, entryDead⟩ :=
      inside nested localKind calls results start initial nestedSlots
    let outgoing := if entryBr.any (·.name == label.name) then start else none
    have outgoingStart : outgoing = none ∨ outgoing = some [] := by
      unfold outgoing
      split
      · exact initial
      · exact .inl rfl
    have outgoingSlots : LabelSlots ctx labels outgoing := by
      intro k mem
      obtain ⟨target, found, stack⟩ := slots k mem
      refine ⟨target, found, fun active => stack ?_⟩
      unfold outgoing at active
      split at active
      · exact active
      · cases active
    obtain ⟨bodyBr, bodyChecked, bodyExits, bodyDead⟩ :=
      after ctx localKind calls results outgoing outgoingStart outgoingSlots
    refine ⟨entryBr.filter (·.name != label.name) ++ bodyBr, ?_, ?_, ?_⟩
    · have entryCheck : checkInstructions
          { ctx with labels := { fvarId := label, stack? := start } :: ctx.labels } start entry =
            .ok { fallthrough := none, branches := entryBr } := entryChecked
      rw [checkInstructions_cons, checkInstruction]
      simp only [entryCheck, Bind.bind, Except.bind, pure, Except.pure, Bool.false_or]
      cases start <;> simp [outgoing] at bodyChecked ⊢ <;>
        simp [bodyChecked]
    · intro k mem
      rcases List.mem_append.mp mem with entryMem | bodyMem
      · obtain ⟨joined, different⟩ := List.mem_filter.mp entryMem
        exact (List.mem_cons.mp (entryExits k joined)).resolve_left (by
          intro eq
          simp [eq] at different)
      · exact bodyExits k bodyMem
    · intro dead
      simp [entryDead dead, bodyDead (by simp [outgoing, dead])]
  | @jump labels label gets sets active reads writes arity =>
    obtain ⟨target, found, stack⟩ := slots label active
    obtain ⟨values, count, objects, args⟩ := readsChecked ctx localKind gets reads
    refine ⟨if start.isSome then [label] else [], ?_, ?_, ?_⟩
    · rw [List.append_assoc, args, writesChecked ctx localKind sets writes values objects (count.trans arity)]
      rw [checkInstructions_cons, checkInstruction, found]
      rcases initial with rfl | rfl <;>
        simp [stack, stackEquivalent, stackMatches, checkInstructions_nil, Bind.bind, Except.bind,
          pure, Except.pure]
    · cases start <;> simp [active]
    · intro dead
      simp [dead]

private theorem joinValidatedFunction (source : JoinProgram program entryName) (profile : JoinModule program symbolic)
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
  obtain ⟨branches, checked, escapes, _⟩ := joinBodyChecked source profile (profile.bodies fn member)
    ctx indexed (fun _ _ => rfl) object result (some []) (.inr rfl) (by simp [LabelSlots])
  have noEscapes : branches = [] := by
    cases branches with
    | nil => rfl
    | cons hd tl => exact False.elim (List.not_mem_nil (escapes hd (by simp)))
  subst branches
  have unique : (rows.map (·.fst)).toList.Nodup := by
    exact (by simpa only [Array.toList_map, List.map_map, Function.comp_def] using info.distinctLocals :
      ((rows.map (·.fst)).toList.map FVarId.name).Nodup).of_map _
  have labels : (collectLabels fn.body).toArray.toList.Nodup :=
    by simpa only [List.toList_toArray] using info.distinctLabels.of_map FVarId.name
  dsimp only [ctx, rows, idx] at checked unique
  simp only [validateFunctionWithIndex, noDuplicate _ unique, noDuplicate _ labels,
    ← Array.foldl_toList, pure, Except.pure, Bind.bind, Except.bind]
  erw [checked]
  rfl

theorem joinFragmentValidated (source : JoinProgram program entryName) (profile : JoinModule program symbolic) :
    validateModule symbolic = .ok () := by
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers profile.shape
  have lazy : validateLazyCacheInitializers symbolic = .ok () := by
    simp [validateLazyCacheInitializers, Fir.Wasm.Module.lazyCacheInitializersValid, init, listAllUnique,
      pure, Except.pure]
  simp only [validateModule, coreShape source profile, lazy, Bind.bind, Except.bind]
  exact FirBlueprint.Targets.CoreFragment.arrayForM_ok _ _ (joinValidatedFunction source profile)

private theorem numericRuntimeSlot (profile : JoinModule program symbolic) {op : RuntimeOp}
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
      · obtain ⟨j, _, rfl⟩  := FirBlueprint.Targets.CoreFragment.runtimeKeyMember runtime
        simp [runtimeImport, Import.operation?] at selects
        simp [runtimeImport, selects]
      · obtain ⟨_, _, rfl⟩ := Array.mem_map.mp external
        cases selects
    exact ⟨slot, by simpa [FirTalos.callIndex?, FirTalos.findImportTarget?, pred, slot] using found,
      by simp [FirBlueprint.Targets.CoreFragment.physicalSignatureAt, eq, good]⟩

private theorem physicalValueCall (source : JoinProgram program entryName) (profile : JoinModule program symbolic)
    {target : CallTarget} {arity : Nat} (call : CoreValueCall program target arity)
    (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
    ∃ i, FirTalos.callIndex? symbolic target = some i ∧
      FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic i = some { params := List.replicate arity .i32, results := [.i32] } := by
  cases call with
  | runtime op n result =>
    obtain ⟨i, index, sig⟩ := numericRuntimeSlot profile available
    exact ⟨i, index, sig.trans (congrArg some (FirBlueprint.Targets.CoreFragment.objectPhysicalSignature
      ⟨n, FirBlueprint.Targets.CoreFragment.runtimeObjectParams op, .tobject, result, rfl⟩))⟩
  | named called =>
    obtain ⟨sig, found, object⟩ := linkedNamedSignature source profile called
    obtain ⟨i, index, eq⟩ := FirBlueprint.Targets.CoreFragment.numericNamedSlot found
    exact ⟨i, index, eq.trans (congrArg some (FirBlueprint.Targets.CoreFragment.objectPhysicalSignature object))⟩

/-- The adapted bodies use positional locals and the same unified function
indices as Talos. The Boolean records a physical terminal instruction. -/
private inductive PhysicalBody (signatureAt : Nat → Option Wasm.FuncType) (locals : Nat) :
    Nat → Wasm.Program → Bool → Prop where
  | ret {slot : Nat} (inBounds : slot < locals) : PhysicalBody signatureAt locals depth [.localGet slot, .ret] true
  | letCall {inputs : List Nat} {callee output : Nat} {tail : Wasm.Program} {ends : Bool}
      (reads : ∀ i ∈ inputs, i < locals)
      (call : signatureAt callee = some { params := List.replicate inputs.length .i32, results := [.i32] })
      (store : output < locals) (next : PhysicalBody signatureAt locals depth tail ends) :
      PhysicalBody signatureAt locals depth (inputs.map Wasm.Instruction.localGet ++ [.call callee, .localSet output] ++ tail) ends
  | branch {discr callee : Nat} {tag : UInt64} {yes no : Wasm.Program} {yEnds nEnds : Bool}
      (read : discr < locals) (call : signatureAt callee = some { params := [.i32], results := [.i64] })
      (onTag : PhysicalBody signatureAt locals (depth + 1) yes yEnds) (otherwise : PhysicalBody signatureAt locals (depth + 1) no nEnds) :
      PhysicalBody signatureAt locals depth [.localGet discr, .call callee, .constI64 tag, .eqI64, .iff 0 0 yes no] false
  | unreachable : PhysicalBody signatureAt locals depth [.unreachable] true

  | join {entry body : Wasm.Program} {insideEnds ends : Bool}
      (within : PhysicalBody signatureAt locals (depth + 1) entry insideEnds)
      (after : PhysicalBody signatureAt locals depth body ends) :
      PhysicalBody signatureAt locals depth (.block 0 0 entry :: body) ends
  | jump {gets sets : List Nat} {index : Nat}
      (reads : ∀ i ∈ gets, i < locals) (writes : ∀ i ∈ sets, i < locals)
      (arity : gets.length = sets.length) (branch : index < depth) :
      PhysicalBody signatureAt locals depth
        (gets.map Wasm.Instruction.localGet ++ sets.map Wasm.Instruction.localSet ++ [.br index]) true

private theorem joinBodyNonempty {locals : LocalKinds} {labels : List FVarId} {available : RuntimeOp → Prop} {body : List Instruction}
    (valid : JoinBody program locals available labels body) : body ≠ [] := by cases valid <;> simp

private theorem adaptJoinReads {fn : Function} (labels : FirTalos.LabelContext)
    (gets : List Instruction) (reads : ∀ inst ∈ gets, JoinRead (fn.params ++ fn.locals).toList inst) :
    ∃ slots : List Nat, slots.length = gets.length ∧ (∀ i ∈ slots, i < fn.params.size + fn.locals.size) ∧
      FirTalos.instructions symbolic fn labels gets = .ok (slots.map Wasm.Instruction.localGet) := by
  induction gets with
  | nil => exact ⟨[], rfl, by simp, by simp [FirTalos.instructions, pure, Except.pure]⟩
  | cons inst tail ih =>
    obtain ⟨slots, count, bound, adapted⟩ := ih fun i mem => reads i (List.mem_cons_of_mem _ mem)
    have liftRead {id : FVarId} {kind : AbiKind}
        (row : findLocalKind? (fn.params ++ fn.locals).toList id = some kind)
        (adapt : ∀ i, FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) id = some i →
          FirTalos.instruction symbolic fn labels inst = .ok (.localGet i)) :
        ∃ slots : List Nat, slots.length = (inst :: tail).length ∧
          (∀ i ∈ slots, i < fn.params.size + fn.locals.size) ∧
          FirTalos.instructions symbolic fn labels (inst :: tail) =
            .ok (slots.map Wasm.Instruction.localGet) := by
      obtain ⟨i, slot, range⟩ := FirBlueprint.Targets.CoreFragment.physicalLocalSlot row
      have slot' : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) id = some i := by
        simpa only [Array.toList_append] using slot
      refine ⟨i :: slots, by simp [count], ?_, ?_⟩
      · intro j member
        rcases List.mem_cons.mp member with rfl | rest
        · simpa using range
        · exact bound j rest
      · simp [FirTalos.instructions, adapt _ slot', adapted, Bind.bind, Except.bind, pure, Except.pure]
    cases reads inst (by simp) with
    | ordinary read => exact liftRead read.1 fun _ found => FirTalos.Correctness.instruction_localGet found
    | object read =>
      apply liftRead read
      intro i found
      rw [FirTalos.instruction]
      dsimp only
      rw [found]
      rfl

private theorem adaptJoinWrites {fn : Function} (labels : FirTalos.LabelContext) (sets : LocalKinds)
    (writes : ∀ row ∈ sets, ObjectLocal (fn.params ++ fn.locals).toList row) :
    ∃ slots : List Nat, slots.length = sets.length ∧ (∀ i ∈ slots, i < fn.params.size + fn.locals.size) ∧
      FirTalos.instructions symbolic fn labels (sets.map (fun row => .localSet row.1)) =
        .ok (slots.map Wasm.Instruction.localSet) := by
  induction sets with
  | nil => exact ⟨[], rfl, by simp, by simp [FirTalos.instructions, pure, Except.pure]⟩
  | cons row rest ih =>
    obtain ⟨i, index, range⟩ := FirBlueprint.Targets.CoreFragment.physicalLocalSlot (writes row (by simp)).1
    obtain ⟨slots, count, bound, adapted⟩ := ih fun r mem => writes r (List.mem_cons_of_mem _ mem)
    have index' : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) row.1 = some i := by
      simpa only [Array.toList_append] using index
    have set := FirTalos.Correctness.instruction_localSet (sourceModule := symbolic)
      (source := fn) (labels := labels) index'
    refine ⟨i :: slots, by simp [count], ?_, ?_⟩
    · intro j member
      rcases List.mem_cons.mp member with rfl | rest
      · simpa using range
      · exact bound j rest
    · simp [FirTalos.instructions, set, adapted, Bind.bind, Except.bind, pure, Except.pure]

private theorem adaptJoinBody (source : JoinProgram program entryName) (profile : JoinModule program symbolic)
    {fn : Function} {body : List Instruction} {active : List FVarId} (valid : JoinBody program (fn.params ++ fn.locals).toList
      (· ∈ symbolic.runtimeOperations) active body) (labels : FirTalos.LabelContext)
    (visible : ∀ label ∈ active, ∃ i, FirTalos.findLabel? labels label = some i ∧ i < labels.length) :
    ∃ out, FirTalos.instructions symbolic fn labels body = .ok out ∧
      PhysicalBody (FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic) (fn.params.size + fn.locals.size) labels.length out (FirBlueprint.Targets.CoreFragment.explicitTerminal body) := by
  induction valid generalizing labels with
  | @ret active row read =>
    obtain ⟨idx, slot, bound⟩ := FirBlueprint.Targets.CoreFragment.physicalLocalSlot read.1
    have get := FirTalos.Correctness.instruction_localGet
      (sourceModule := symbolic) (labels := labels) (source := fn) (by simpa only [Array.toList_append] using slot)
    refine ⟨[.localGet idx, .ret], ?_, .ret (by simpa using bound)⟩
    simp only [FirTalos.instructions, get, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
  | unreachable => exact ⟨_, by simp [FirTalos.instructions, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure], .unreachable⟩
  | @letCall active inputs target output tail reads call available store next ih =>
    obtain ⟨slots, size, bounds, args⟩ := FirBlueprint.Targets.CoreFragment.adaptObjectReads inputs labels reads
    obtain ⟨callee, linked, signature⟩ := physicalValueCall source profile call available
    obtain ⟨dst, storeSlot, storeBound⟩ := FirBlueprint.Targets.CoreFragment.physicalLocalSlot store.1
    obtain ⟨body, adapted, valid⟩ := ih labels visible
    have encodedCall := FirTalos.Correctness.instruction_call (source := fn) (labels := labels) linked
    have encodedSet := FirTalos.Correctness.instruction_localSet
      (sourceModule := symbolic) (source := fn) (labels := labels) (by simpa only [Array.toList_append] using storeSlot)
    have head : FirTalos.instructions symbolic fn labels ([.call target, .localSet output.1] ++ tail) =
        .ok ([.call callee, .localSet dst] ++ body) := by
      simp only [List.cons_append, List.nil_append, FirTalos.instructions, encodedCall, encodedSet, adapted,
        Bind.bind, Except.bind, pure, Except.pure]
    have same : FirBlueprint.Targets.CoreFragment.explicitTerminal (readInstructions inputs ++ [.call target, .localSet output.1] ++ tail) =
        FirBlueprint.Targets.CoreFragment.explicitTerminal tail := by
      cases last : tail.getLast? with
      | none => exact False.elim (joinBodyNonempty next (List.getLast?_eq_none_iff.mp last))
      | some i =>
        have endOfTail : (Instruction.localSet output.1 :: tail).getLast? = some i := by
          rw [show Instruction.localSet output.1 :: tail = [Instruction.localSet output.1] ++ tail from rfl, List.getLast?_append, last]
          rfl
        simp [FirBlueprint.Targets.CoreFragment.explicitTerminal, List.getLast?_append, List.append_assoc, last, endOfTail]
    refine ⟨slots.map Wasm.Instruction.localGet ++ [.call callee, .localSet dst] ++ body, ?_, ?_⟩
    · rw [List.append_assoc, List.append_assoc]
      exact FirTalos.Correctness.instructions_append_of_success args head
    · rw [same]
      exact .letCall bounds (by simpa [size] using signature) (by simpa using storeBound) valid
  | @branch active row read tag linked yes no _ _ ihYes ihNo =>
    obtain ⟨discr, slot, bound⟩ := FirBlueprint.Targets.CoreFragment.physicalLocalSlot read.1
    obtain ⟨callee, call, sig⟩ := numericRuntimeSlot profile linked
    have underIf : ∀ label ∈ active, ∃ i, FirTalos.findLabel? (none :: labels) label = some i ∧
        i < (none :: labels).length := by
      intro label member
      obtain ⟨i, found, bound⟩ := visible label member
      exact ⟨i + 1, by simp [FirTalos.findLabel?, found], by simpa using bound⟩
    obtain ⟨y, thenAdapt, thenBody⟩ := ihYes (none :: labels) underIf
    obtain ⟨n, elseAdapt, elseBody⟩ := ihNo (none :: labels) underIf
    have get := FirTalos.Correctness.instruction_localGet
      (sourceModule := symbolic) (labels := labels) (source := fn) (by simpa only [Array.toList_append] using slot)
    have encodedCall := FirTalos.Correctness.instruction_call (source := fn) (labels := labels) call
    have arms := FirTalos.Correctness.instruction_ifElse thenAdapt elseAdapt
    refine ⟨[.localGet discr, .call callee, .constI64 tag, .eqI64, .iff 0 0 y n], ?_,
      .branch (by simpa using bound) (by simpa [FirBlueprint.Targets.CoreFragment.physicalSignature, RuntimeOp.signature,
        FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType] using sig) thenBody elseBody⟩
    simp only [FirTalos.instructions, get, encodedCall, arms, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure]

  | @join active label entry body _ bodyProof inside after =>
    have underBlock : ∀ id ∈ label :: active, ∃ i,
        FirTalos.findLabel? (some label :: labels) id = some i ∧ i < (some label :: labels).length := by
      intro id member
      by_cases same : label.name = id.name
      · exact ⟨0, by simp [FirTalos.findLabel?, same], by simp⟩
      · have enclosing := (List.mem_cons.mp member).resolve_left (fun eq => same (congrArg FVarId.name eq.symm))
        obtain ⟨i, found, bound⟩ := visible id enclosing
        exact ⟨i + 1, by simp [FirTalos.findLabel?, same, found], by simpa using bound⟩
    obtain ⟨numericEntry, entryEq, entryOK⟩ := inside (some label :: labels) underBlock
    obtain ⟨numericBody, bodyEq, bodyOK⟩ := after labels visible
    have blockEq := FirTalos.Correctness.instruction_block entryEq
    have last : FirBlueprint.Targets.CoreFragment.explicitTerminal (.block label entry :: body) =
        FirBlueprint.Targets.CoreFragment.explicitTerminal body := by
      unfold FirBlueprint.Targets.CoreFragment.explicitTerminal
      cases body with
      | nil => exact False.elim (joinBodyNonempty bodyProof rfl)
      | cons hd tl => rfl
    refine ⟨.block 0 0 numericEntry :: numericBody, ?_, ?_⟩
    · simp [FirTalos.instructions, blockEq, bodyEq, Bind.bind, Except.bind, pure, Except.pure]
    · rw [last]
      exact .join entryOK bodyOK
  | @jump active label gets sets live reads writes arity =>
    obtain ⟨index, found, bounded⟩ := visible label live
    obtain ⟨getSlots, readsLength, readsBound, getAdapted⟩ := adaptJoinReads (fn := fn) labels gets reads
    obtain ⟨setSlots, writesLength, writesBound, setAdapted⟩ := adaptJoinWrites (fn := fn) labels sets writes
    have branch : FirTalos.instructions symbolic fn labels [.br label] = .ok [.br index] := by
      simp [FirTalos.instructions, FirTalos.Correctness.instruction_br found,
        Bind.bind, Except.bind, pure, Except.pure]
    refine ⟨getSlots.map Wasm.Instruction.localGet ++ setSlots.map Wasm.Instruction.localSet ++ [.br index],
      ?_, ?_⟩
    · exact FirTalos.Correctness.instructions_append_of_success
        (FirTalos.Correctness.instructions_append_of_success getAdapted setAdapted) branch
    · simp only [FirBlueprint.Targets.CoreFragment.explicitTerminal, List.getLast?_append, List.getLast?_singleton,
        Option.some_or]
      exact .jump readsBound writesBound (readsLength.trans (arity.trans writesLength.symm)) bounded

private theorem physicalTypes {m : Wasm.Module} {locals : Nat} {body : Wasm.Program} {ends : Bool} {depth : Nat}
    (valid : PhysicalBody m.funcSig? locals depth body ends) (labels : List Wasm.LabelType)
    (initialized transfers : List Nat)
    (labelTypes : labels.take depth = List.replicate depth (0, some [])) :
    ∃ final : Wasm.CheckState, final.stack = [] ∧ final.unreachable = ends ∧ ∀ rest,
      Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] labels (body ++ rest)
        { stack := [], initialized, transfers } =
      Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] labels rest final := by
  induction valid generalizing labels initialized transfers with
  | @ret depth idx bound =>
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
  | @letCall depth inputs callee output tail ends reads call store _ ih =>
    let next : Wasm.CheckState := ({ stack := [], initialized, transfers } : Wasm.CheckState).initialize output
    obtain ⟨final, empty, terminal, checked⟩ := ih labels next.initialized transfers labelTypes
    refine ⟨final, empty, terminal, ?_⟩
    intro rest
    have hit : (List.replicate locals Wasm.ValueType.i32)[output]? = some .i32 := by simp [store]
    simp only [List.append_assoc, FirBlueprint.Targets.CoreFragment.numericReads m locals inputs reads, List.append_nil, List.cons_append, List.nil_append]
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
  | @branch depth discr callee tag yes no yEnds nEnds read call _ _ ihYes ihNo =>
    have nested : (((0, some []) :: labels).take (depth + 1)) =
        List.replicate (depth + 1) (0, some []) := by simp [labelTypes, List.replicate_succ]
    obtain ⟨y, yEmpty, _, yChecked⟩ := ihYes ((0, some []) :: labels) initialized [] nested
    obtain ⟨n, nEmpty, _, nChecked⟩ := ihNo ((0, some []) :: labels) initialized [] nested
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

  | @join depth entry body innerEnds ends _ _ inside after =>
    have nested : (((0, some []) :: labels).take (depth + 1)) =
        List.replicate (depth + 1) (0, some []) := by simp [labelTypes, List.replicate_succ]
    obtain ⟨inner, innerEmpty, _, innerCheck⟩ := inside ((0, some []) :: labels) initialized [] nested
    have checkedEntry : Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32]
        ((0, some []) :: labels) entry { stack := [], initialized } = .ok (some inner) := by
      simpa [Wasm.Program.checkTypes, pure, Except.pure] using innerCheck []
    obtain ⟨last, empty, unreach, checked⟩ :=
      after labels initialized (Wasm.lowerTransfers inner.transfers ++ transfers) labelTypes
    refine ⟨last, empty, unreach, ?_⟩
    intro rest
    rw [List.cons_append, Wasm.Program.checkTypes.eq_def]
    simpa [Wasm.declaredTypes?, Wasm.CheckState.applySig, checkedEntry,
      FirBlueprint.Targets.CoreFragment.emptyResultTypes _ _ innerEmpty,
      Bind.bind, Except.bind, pure, Except.pure] using checked rest
  | @jump depth gets sets index reads writes arity branch =>
    have target : labels[index]? = some (0, some []) := by
      have atDepth := congrArg (fun (ts : List Wasm.LabelType) => ts[index]?) labelTypes
      simpa [List.getElem?_take, branch] using atDepth
    have stores (sets : List Nat) (bounded : ∀ slot ∈ sets, slot < locals) (state : Wasm.CheckState)
        (stack : state.stack = List.replicate sets.length (some Wasm.ValueType.i32)) :
        ∃ final : Wasm.CheckState, final.stack = [] ∧ final.transfers = state.transfers ∧
          ∀ rest, Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] labels
            (sets.map Wasm.Instruction.localSet ++ rest) state =
          Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] labels rest final := by
      induction sets generalizing state with
      | nil => exact ⟨state, stack, rfl, fun _ => rfl⟩
      | cons slot tail ih =>
        have hit : (List.replicate locals Wasm.ValueType.i32)[slot]? = some .i32 := by
          simp [bounded slot (by simp)]
        let next := ({ state with stack := List.replicate tail.length (some .i32) } : Wasm.CheckState).initialize slot
        have nextStack : next.stack = List.replicate tail.length (some Wasm.ValueType.i32) := by
          by_cases h : slot ∈ state.initialized <;> simp [next, Wasm.CheckState.initialize, h]
        obtain ⟨final, empty, transfer, checked⟩ :=
          ih (fun i mem => bounded i (List.mem_cons_of_mem _ mem)) next nextStack
        refine ⟨final, empty, ?_, ?_⟩
        · by_cases h : slot ∈ state.initialized <;>
            simpa [next, Wasm.CheckState.initialize, h] using transfer
        · intro rest
          rw [List.map_cons, List.cons_append, Wasm.Program.checkTypes.eq_def]
          simpa [hit, Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat,
            Wasm.Module.vtCompat, next, stack, List.replicate_succ, Bind.bind, Except.bind, pure, Except.pure]
            using checked rest
    let withArgs : Wasm.CheckState := { stack := List.replicate sets.length (some .i32), initialized, transfers }
    obtain ⟨stored, outs, moved, storesEq⟩ := stores sets writes withArgs rfl
    let final := { stored with stack := [], unreachable := true, transfers := index :: transfers }
    refine ⟨final, rfl, rfl, ?_⟩
    intro rest
    rw [List.append_assoc, List.append_assoc,
      FirBlueprint.Targets.CoreFragment.numericReads m locals gets reads]
    simp only [List.append_nil, List.singleton_append, arity]
    change Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] labels
        (sets.map Wasm.Instruction.localSet ++ .br index :: rest) withArgs = _
    rw [storesEq _, Wasm.Program.checkTypes.eq_def]
    simp [Wasm.CheckState.branchTo, target, Wasm.CheckState.applySig, moved, withArgs, final,
      Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

private inductive PhysicalRef (m : Wasm.Module) (locals : Nat) : Wasm.Instruction → Prop where
  | get {i : Nat} (ok : i < locals) : PhysicalRef m locals (.localGet i)
  | set {i : Nat} (ok : i < locals) : PhysicalRef m locals (.localSet i)
  | call {i : Nat} {sig : Wasm.FuncType} (ok : m.funcSig? i = some sig) : PhysicalRef m locals (.call i)
  | const (n : UInt64) : PhysicalRef m locals (.constI64 n)
  | eq : PhysicalRef m locals .eqI64
  | iff (yes no : Wasm.Program) : PhysicalRef m locals (.iff 0 0 yes no)
  | block (body : Wasm.Program) : PhysicalRef m locals (.block 0 0 body)
  | br (index : Nat) : PhysicalRef m locals (.br index)
  | ret : PhysicalRef m locals .ret
  | unreachable : PhysicalRef m locals .unreachable

private theorem physicalRefs {m : Wasm.Module} {locals : Nat} {body : Wasm.Program} {ends : Bool} {depth : Nat}
    (valid : PhysicalBody m.funcSig? locals depth body ends) : ∀ i ∈ body.allInstrs, PhysicalRef m locals i := by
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
  | @letCall depth inputs callee output tail ends reads call store _ ih =>
    rw [FirBlueprint.Targets.CoreFragment.numericTape, List.flatMap_append, List.flatMap_append, ← FirBlueprint.Targets.CoreFragment.numericTape (body := tail),
      ← FirBlueprint.Targets.CoreFragment.numericTape (body := inputs.map Wasm.Instruction.localGet)]
    have head : ∀ i ∈ (Wasm.Program.allInstrs (inputs.map Wasm.Instruction.localGet)), PhysicalRef m locals i := by
      rw [FirBlueprint.Targets.CoreFragment.numericTape, List.flatMap_map]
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
  | @branch depth discr callee tag yes no _ _ read call _ _ ihYes ihNo =>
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


  | @join depth entry body _ _ _ _ inEntry inBody =>
    rw [FirBlueprint.Targets.CoreFragment.numericTape]
    intro i member
    simp only [List.flatMap_cons, List.mem_cons, List.mem_append] at member
    rcases member with (rfl | inside) | after
    · exact .block entry
    · exact inEntry i inside
    · exact inBody i ((FirBlueprint.Targets.CoreFragment.numericTape body).symm ▸ after)
  | @jump depth gets sets index reads writes _ _ =>
    rw [FirBlueprint.Targets.CoreFragment.numericTape, List.flatMap_append, List.flatMap_append]
    intro i member
    simp only [List.flatMap_map, List.mem_append, List.mem_flatMap, List.mem_singleton,
      List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append] at member
    rcases member with (⟨j, inGets, rfl⟩ | ⟨j, inSets, rfl⟩) | rfl
    · exact .get (reads _ inGets)
    · exact .set (writes _ inSets)
    · exact .br index

private theorem physicalDepth {signatureAt : Nat → Option Wasm.FuncType} {locals : Nat} {body : Wasm.Program}
    {ends : Bool} {active : Nat} (valid : PhysicalBody signatureAt locals active body ends) (depth : Nat) (extra : Wasm.Program)
    (bound : active ≤ depth) (rest : extra.checkBranchDepth depth = .ok ()) : Wasm.Program.checkBranchDepth depth (body ++ extra) = .ok () := by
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
  | @letCall active args callee output tail ends _ _ _ _ ih =>
    have checked := ih depth extra bound rest
    rw [List.append_assoc, List.append_assoc]
    apply FirBlueprint.Targets.CoreFragment.depthOfReads
    rw [Wasm.Program.checkBranchDepth.eq_def] at checked
    rw [Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.cons_append, List.nil_append, List.forIn'_cons, Bind.bind, Except.bind,
      pure, Except.pure] using checked
  | @branch active discr callee tag yes no _ _ _ _ _ _ yCheck nCheck =>
    have hy : Wasm.Program.checkBranchDepth (depth + 1) yes = .ok () := by
      simpa only [List.append_nil] using yCheck (depth + 1) [] (by omega) (by rw [Wasm.Program.checkBranchDepth.eq_def]; rfl)
    have hn : Wasm.Program.checkBranchDepth (depth + 1) no = .ok () := by
      simpa only [List.append_nil] using nCheck (depth + 1) [] (by omega) (by rw [Wasm.Program.checkBranchDepth.eq_def]; rfl)
    rw [Wasm.Program.checkBranchDepth.eq_def] at rest
    rw [Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.cons_append, List.nil_append, List.forIn'_cons, hy, hn, Bind.bind,
      Except.bind, pure, Except.pure] using rest


  | @join active entry body _ _ _ _ inEntry inBody =>
    have checkedEntry : Wasm.Program.checkBranchDepth (depth + 1) entry = .ok () := by
      simpa only [List.append_nil] using inEntry (depth + 1) [] (by omega)
        (by rw [Wasm.Program.checkBranchDepth.eq_def]; rfl)
    have checkedTail := inBody depth extra bound rest
    rw [Wasm.Program.checkBranchDepth.eq_def] at checkedTail
    rw [List.cons_append, Wasm.Program.checkBranchDepth.eq_def]
    simpa [List.forIn'_cons, checkedEntry, Bind.bind, Except.bind, pure, Except.pure] using checkedTail
  | @jump active gets sets index _ _ _ branch =>
    rw [List.append_assoc, List.append_assoc]
    apply FirBlueprint.Targets.CoreFragment.depthOfReads
    have br : Wasm.Program.checkBranchDepth depth (.br index :: extra) = .ok () := by
      rw [Wasm.Program.checkBranchDepth.eq_def] at rest
      rw [Wasm.Program.checkBranchDepth.eq_def]
      have allowed : ¬ depth < index := by omega
      simpa [List.forIn'_cons, allowed, Bind.bind, Except.bind, pure, Except.pure] using rest
    simp only [List.singleton_append] at br ⊢
    clear * - br
    induction sets with
    | nil => exact br
    | cons slot sets ih =>
      rw [List.map_cons, List.cons_append, Wasm.Program.checkBranchDepth.eq_def]
      simp only [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure]
      rw [Wasm.Program.checkBranchDepth.eq_def] at ih
      exact ih

private structure AdaptedJoinFunction (symbolic : Fir.Wasm.Module) (fn : Function) (target : Wasm.Function) : Prop where
  signature : { params := target.params, results := target.results : Wasm.FuncType } = FirBlueprint.Targets.CoreFragment.physicalSignature fn.signature
  params : target.params = List.replicate fn.params.size .i32
  locals : target.locals = List.replicate fn.locals.size .i32
  results : target.results = [.i32]
  body : ∃ code ends, PhysicalBody (FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic) (fn.params.size + fn.locals.size) 0 code ends ∧
    target.body = code ++ FirBlueprint.Targets.CoreFragment.terminalMarker ends

private theorem joinAdaptedFunction (source : JoinProgram program entryName) (profile : JoinModule program symbolic)
    (fn : Function) (member : fn ∈ symbolic.functions) :
    ∃ target, FirTalos.function symbolic fn = .ok target ∧ AdaptedJoinFunction symbolic fn target := by
  obtain ⟨declaration, _, _, info⟩ := profile.functions fn member
  obtain ⟨kind, _, result, object⟩ := info.result
  obtain ⟨body, adapted, coreBody⟩ := adaptJoinBody source profile (profile.bodies fn member) [] (by simp)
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
  obtain ⟨branches, checked, _, _⟩ := joinBodyChecked source profile (profile.bodies fn member)
    ctx (fun row h => h.1) callLookup object result (some []) (.inr rfl) (by simp [LabelSlots])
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
    exact (FirBlueprint.Targets.CoreFragment.objectKindFacts (info.objectLocals row (by simp [Array.toList_append, List.mem_append_left _ mem]))).2.2
  have localTypes : target.locals = List.replicate fn.locals.size .i32 := by
    apply List.map_eq_replicate_iff.mpr
    intro row mem
    exact (FirBlueprint.Targets.CoreFragment.objectKindFacts (info.objectLocals row (by simp [Array.toList_append, List.mem_append_right _ mem]))).2.2
  exact ⟨target, by simp [FirTalos.function, adapted, terminal, target, Bind.bind, Except.bind,
      pure, Except.pure],
    signature, paramTypes, localTypes, by simp [target, result, (FirBlueprint.Targets.CoreFragment.objectKindFacts object).2.2], _, _, coreBody, rfl⟩

private theorem joinAdaptedFunctions (source : JoinProgram program entryName) (profile : JoinModule program symbolic) :
    ∃ fns, symbolic.functions.toList.mapM (FirTalos.function symbolic) = .ok fns ∧
      List.Forall₂ (AdaptedJoinFunction symbolic) symbolic.functions.toList fns := by
  have go (fns : List Function) (mem : ∀ fn ∈ fns, fn ∈ symbolic.functions) :
      ∃ target, fns.mapM (FirTalos.function symbolic) = .ok target ∧
        List.Forall₂ (AdaptedJoinFunction symbolic) fns target := by
    induction fns with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons hd tl ih =>
      obtain ⟨f, adapted, verified⟩ := joinAdaptedFunction source profile hd (mem hd (by simp))
      obtain ⟨fs, rest, others⟩ := ih fun f member => mem f (List.mem_cons_of_mem _ member)
      exact ⟨f :: fs, by simp [adapted, rest, Bind.bind, Except.bind, pure, Except.pure], .cons verified others⟩
  exact go _ fun fn h => Array.mem_toList_iff.mp h

private theorem alignedSignatures {fns : List Wasm.Function}
    (aligned : List.Forall₂ (AdaptedJoinFunction symbolic) symbolic.functions.toList fns) :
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

private theorem exportIndex (profile : JoinModule program symbolic) {name : Name}
    (member : name ∈ symbolic.exports.toList) :
    ∃ i, symbolic.functions.findIdx? (·.name == name) = some i ∧ i < symbolic.functions.size := by
  rw [layoutExports profile, Array.toList_map] at member
  obtain ⟨fn, mem, named⟩ := List.mem_map.mp member
  have existsFn := Array.findIdx?_eq_some_of_exists (p := fun (f : Function) => f.name == name)
    ⟨fn, Array.mem_toList_iff.mp mem, by simp [named]⟩
  exact ⟨_, existsFn, (Array.findIdx?_eq_some_iff_getElem.mp existsFn).choose⟩

private theorem physicalInterface (source : JoinProgram program entryName) (profile : JoinModule program symbolic)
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

private theorem checkJoinFunctionTypes {symbolic : Fir.Wasm.Module} {fn : Function} {f : Wasm.Function}
    {m : Wasm.Module} (expected : m.funcSig? = FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic)
    (info : AdaptedJoinFunction symbolic fn f) : m.checkFuncStraight f = .ok () := by
  obtain ⟨body, ends, valid, terminal⟩ := info.body
  have typed : PhysicalBody m.funcSig? (fn.params.size + fn.locals.size) 0 body ends := expected ▸ valid
  have localTypes : f.params ++ f.locals = List.replicate (fn.params.size + fn.locals.size) .i32 := by
    rw [info.params, info.locals]
    exact (List.replicate_add ..).symm
  obtain ⟨last, empty, unreach, checked⟩ := physicalTypes typed [(1, some [.i32])] (List.range f.params.length) [] (by simp)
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

private theorem joinPhysicalValidated (source : JoinProgram program entryName) (profile : JoinModule program symbolic)
    {fns : List Wasm.Function} (aligned : List.Forall₂ (AdaptedJoinFunction symbolic) symbolic.functions.toList fns) :
    (FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns).validate = .ok () := by
  have memberInfo (f : Wasm.Function) (member : f ∈ fns) : ∃ fn, AdaptedJoinFunction symbolic fn f := by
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
  have bound {fn : Function} {f : Wasm.Function} (info : AdaptedJoinFunction symbolic fn f) :
      f.params.length + f.locals.length = fn.params.size + fn.locals.size := by
    simp [info.params, info.locals]
  have refs (f : Wasm.Function) (member : f ∈ fns) :
      ∀ i ∈ f.body.allInstrs, PhysicalRef target (f.params.length + f.locals.length) i := by
    obtain ⟨fn, info⟩ := memberInfo f member
    obtain ⟨body, ends, valid, eq⟩ := info.body
    have known : PhysicalBody target.funcSig? _ _ _ _ := signatureEq ▸ valid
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
    apply physicalDepth valid _ _ (by simp)
    cases ends <;> rw [FirBlueprint.Targets.CoreFragment.terminalMarker, Wasm.Program.checkBranchDepth.eq_def] <;> rfl
  have typecheck (f : Wasm.Function) (member : f ∈ fns) : target.checkFuncStraight f = .ok () := by
    obtain ⟨_, info⟩ := memberInfo f member
    exact checkJoinFunctionTypes signatureEq info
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
theorem joinFragmentAdapted (source : JoinProgram program entryName) (profile : JoinModule program symbolic) :
    ∃ target, FirTalos.adapt symbolic = .ok target := by
  obtain ⟨functions, adapted, aligned⟩ := joinAdaptedFunctions source profile
  have targetValid := joinPhysicalValidated source profile aligned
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
  simp only [FirTalos.adapt, joinFragmentValidated source profile, adapted, memory, noGlobals,
    Option.map_none, Option.toList_none, List.filterMap_nil, pure, Except.pure, Bind.bind, Except.bind]
  change (match (FirBlueprint.Targets.CoreFragment.physicalModule symbolic functions).validate with
    | .ok _ => _
    | .error error => throw (FirTalos.AdapterError.targetValidation error)) = _
  rw [targetValid]
  rfl

theorem joinFragmentResolved (source : JoinProgram program entryName) (profile : JoinModule program symbolic) :
    ∃ hosts, resolveHosts symbolic = .ok hosts := by
  let ops := symbolic.runtimeOperations
  have ordering : (ops.mapIdx runtimeImport).toList = ops.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
    apply List.ext_getElem <;> simp [List.getElem_zipIdx]
  obtain ⟨hosts, resolved⟩ := FirBlueprint.Targets.CoreFragment.resolveCoreImports ops.toList
    (fun op mem => profile.operations op (Array.mem_toList_iff.mp mem)) (coreExternalImports program).toList
    ((externalRows source).imp (congrArg Array.toList) (congrArg Array.toList)) 0 0
  dsimp only [ops] at ordering resolved
  refine ⟨{ hosts }, ?_⟩
  simp only [resolveHosts, joinFragmentValidated source profile, layoutImports profile,
    Array.toList_append, ordering, resolved, Bind.bind, Except.bind, pure, Except.pure]

/-- Every Tier 3 program with canonical annotations is accepted by the exact
production lowering, symbolic validator, Talos adapter, and host resolver. -/
theorem joinFragmentCompilerAcceptance
    (source : JoinProgram program entryName) (canonical : CanonicalJoinProgram program) :
    program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧
    cachedDeclarationNames program = #[] ∧
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts := by
  have supported := joinWasmSupported source canonical
  obtain ⟨symbolic, lowered, profile⟩ := joinFragmentLowering source canonical
  obtain ⟨target, adapted⟩ := joinFragmentAdapted source profile
  obtain ⟨hosts, resolved⟩ := joinFragmentResolved source profile
  exact ⟨source.namesUnique, supported.impureHygienic, supported, joinCacheEmpty source,
    symbolic, target, hosts, lowered, joinFragmentValidated source profile, adapted, resolved⟩

end FirBlueprint.Targets.JoinFragment

namespace FirBlueprint.Targets.JoinFragment.Examples

private abbrev obj := LCNF.ImpureType.tobject

private def param (name : Name) : LCNF.Param .impure :=
  { fvarId := ⟨name⟩, binderName := name, type := obj, borrow := true }

private def bind (name : Name) (value : LCNF.LetValue .impure)
    (next : LCNF.Code .impure) : LCNF.Code .impure :=
  .let { fvarId := ⟨name⟩, binderName := name, type := obj, value } next

private def declaration (name : Name) (params : Array (LCNF.Param .impure))
    (value : LCNF.DeclValue .impure) : LCNF.Decl .impure :=
  { name, params, type := obj, levelParams := [], value, recursive := false, inlineAttr? := none }

private def someInfo : LCNF.CtorInfo :=
  { name := ``Option.some, cidx := 1, size := 1, usize := 0, ssize := 0 }

def optionJoinAddOneEntry : Name := `optionJoinAddOne

/-- Both branches transfer one value to the same continuation. -/
def optionJoinAddOneProgram : ImpureProgram :=
  let input : FVarId := ⟨`input⟩
  let joinId : FVarId := ⟨`merge⟩
  let joinDecl : LCNF.FunDecl .impure :=
    .mk joinId joinId.name #[param `selected] obj
      (bind `one (.lit (.nat 1)) <|
        bind `sum (.fap ``Nat.add #[.fvar ⟨`selected⟩, .fvar ⟨`one⟩]) <|
        .return ⟨`sum⟩)
  let entry := declaration optionJoinAddOneEntry #[param `input] (.code <|
    .jp joinDecl (.cases ⟨``Option, obj, input, #[
      .ctorAlt someInfo
        (bind `item (.oproj 0 input) <| .jmp joinId #[.fvar ⟨`item⟩]),
      .default (bind `zero (.lit (.nat 0)) <| .jmp joinId #[.fvar ⟨`zero⟩])]⟩))
  let addition := declaration ``Nat.add #[param `left, param `right]
    (.extern { entries := [.standard `all "lean_nat_add"] })
  ⟨#[entry, addition]⟩

theorem optionJoinAddOneSource :
    JoinProgram optionJoinAddOneProgram optionJoinAddOneEntry ∧
      CanonicalJoinProgram optionJoinAddOneProgram :=
  ⟨by decide +kernel, by decide +kernel⟩

end FirBlueprint.Targets.JoinFragment.Examples
