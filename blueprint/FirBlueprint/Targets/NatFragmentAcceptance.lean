import FirBlueprint.Targets.NatFragmentLowering
import FirBlueprint.Targets.NatAddValidationStack
import FirTalos.ConcreteResolver
import FirTalos.Adapter
import FirBlueprint.Targets.SymbolicValidatorEquations
import FirTalos.Correctness.Locals
import Std.Data.String.ToNat

/-! Validation, adaptation, and host resolution for the production Nat fragment. -/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open FirBlueprint.Contracts.NatFragment
open private firstDuplicateIndexed? hashSetOfArray insertDeclarationCall
  validateModuleShapeWithIndex validateLazyCacheInitializers validateFunctionWithIndex
  from Fir.Wasm.Validate
open private resolveImports from FirTalos.ConcreteResolver

namespace FirBlueprint.Targets.NatFragment

deriving instance ReflBEq, LawfulBEq for ImportKey

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
variable {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
variable {code : LCNF.Code .impure}

abbrev EntryProfile.bindings (profile : EntryProfile program entryName) : LocalKinds :=
  objectRows ([profile.left.fvarId, profile.right.fvarId] ++
    Fir.LeanIR.ImpureHygiene.codeBinders profile.code)

abbrev EntryProfile.symbolic (profile : EntryProfile program entryName) (result : AbiKind) :=
  symbolicModule (profile.symbolicFunction result)

private theorem EntryProfile.bindingRows (profile : EntryProfile program entryName) (result : AbiKind) :
    (profile.symbolicFunction result).params ++ (profile.symbolicFunction result).locals =
      profile.bindings.toArray := by
  simp [EntryProfile.symbolicFunction, objectRows]

private theorem noDuplicate [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (values : Array α) (unique : values.toList.Nodup) :
    firstDuplicateIndexed? values = none := by
  let step (a : α) (state : Std.HashSet α × Std.HashSet α) : Id (ForInStep _) :=
    if state.1.contains a then pure (.yield (state.1, state.2.insert a))
    else pure (.yield (state.1.insert a, state.2))
  have scan (list : List α) (seen duplicates : Std.HashSet α)
      (unique : list.Nodup) (fresh : ∀ a ∈ list, a ∉ seen) :
      ((forIn list (seen, duplicates) step : Id _).run).2 = duplicates := by
    induction list generalizing seen with
    | nil => rfl
    | cons a rest ih =>
      have absent : seen.contains a = false := Std.HashSet.contains_eq_false_iff_not_mem.mpr
        (fresh a (by simp))
      have newFresh : ∀ b ∈ rest, b ∉ seen.insert a := by
        intro b member
        have different : a ≠ b := fun e => (List.nodup_cons.mp unique).1 (e ▸ member)
        simp only [Std.HashSet.mem_insert, not_or]
        exact ⟨fun e => different (LawfulBEq.eq_of_beq e), fresh b (List.mem_cons_of_mem _ member)⟩
      simp only [List.forIn_cons, step, absent, Bool.false_eq_true, ↓reduceIte,
        Id.run_bind, Id.run_pure]
      exact ih (seen.insert a) (List.nodup_cons.mp unique).2 newFresh
  let empty : Std.HashSet α := Std.HashSet.emptyWithCapacity values.size
  have scanned : ((forIn values (empty, empty) step : Id _).run).2 = empty := by
    rw [← Array.forIn_toList]
    exact scan _ _ _ unique (by simp [empty])
  unfold firstDuplicateIndexed?
  simp only [Id.run_bind]
  dsimp only [step, empty] at scanned
  rw [scanned, ← Array.forIn_toList]
  simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_eq_true, ↓reduceIte]
  have noHit (list : List α) :
      (forIn list ((none : Option (Option α)), ()) (fun _ _ =>
        pure (.yield (none, ()))) : Id _) = (none, ()) := by
    induction list with
    | nil => rfl
    | cons a rest ih => simpa only [List.forIn_cons, pure_bind] using ih
  rw [noHit]
  rfl

private theorem bindingsNodup (profile : EntryProfile program entryName) :
    (profile.bindings.map Prod.fst).Nodup := by
  let vars := [profile.left.fvarId, profile.right.fvarId] ++
    Fir.LeanIR.ImpureHygiene.codeBinders profile.code
  have fstRows : (profile.bindings.map Prod.fst) = vars := by
    simp [objectRows, vars, List.map_map, Function.comp_def]
  rw [fstRows]
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj equal
  apply List.nodup_iff_eq_of_getElem_eq.mp profile.binders i j
  change (vars.map (·.name))[i]'(by simpa using hi) =
    (vars.map (·.name))[j]'(by simpa using hj)
  simpa only [List.getElem_map] using congrArg FVarId.name equal

private theorem foldLocalIndex (vars : List FVarId)
    (index : Std.HashMap Name AbiKind) (name : Name)
    (known : name ∈ vars.map (·.name) ∨ index[name]? = some .tobject) :
    ((objectRows vars).foldl (fun map row => map.insert row.1.name row.2) index)[name]? =
      some .tobject := by
  induction vars generalizing index with
  | nil => simpa [objectRows] using known
  | cons id rest ih =>
    change ((objectRows rest).foldl _ (index.insert id.name .tobject))[name]? = _
    apply ih
    by_cases same : id.name = name
    · exact Or.inr (by simp [same])
    · simpa [same, Ne.symm same, Std.HashMap.getElem?_insert] using known

private theorem coversBody (profile : EntryProfile program entryName) :
    ∀ name ∈ ([profile.left.fvarId.name, profile.right.fvarId.name] ++ []) ++
        localNames profile.code,
      name ∈ ([profile.left.fvarId, profile.right.fvarId] ++
        Fir.LeanIR.ImpureHygiene.codeBinders profile.code).map (·.name) := by
  simp [codeBinderNames profile.sourceCode]

private theorem EntryProfile.checkLocal (profile : EntryProfile program entryName)
    (result : AbiKind) (id : FVarId)
    (member : id.name ∈ ([profile.left.fvarId, profile.right.fvarId] ++
      Fir.LeanIR.ImpureHygiene.codeBinders profile.code).map (·.name)) :
    (natAddValidatorContext (profile.symbolic result) (profile.symbolicFunction result)).localKind?
      id = some .tobject := by
  simp only [natAddValidatorContext, CheckContext.localKind?, profile.bindingRows, ← Array.foldl_toList,
    List.toList_toArray, Std.HashMap.get?_eq_getElem?]
  exact foldLocalIndex _ _ _ (Or.inl member)

private theorem importedRuntime (profile : EntryProfile program entryName) (result : AbiKind)
    {natural : Nat}
    (member : .literal (.nat natural) .tobject ∈ (profile.symbolic result).runtimeOperations) :
    ∃ index, (profile.symbolic result).imports[index]? =
      some (runtimeImport index (.literal (.nat natural) .tobject)) := by
  obtain ⟨index, bounded, found⟩ := Array.mem_iff_getElem.mp member
  refine ⟨index, ?_⟩
  change ((Array.mapIdx runtimeImport (profile.symbolic result).runtimeOperations) ++
    #[additionImport])[index]? = _
  rw [Array.getElem?_append_left (by simpa using bounded), Array.getElem?_mapIdx]
  simp [getElem?_pos, bounded, found]

private theorem importedAddition (profile : EntryProfile program entryName) (result : AbiKind) :
    (profile.symbolic result).imports[(profile.symbolic result).runtimeOperations.size]? =
      some additionImport := by
  change ((Array.mapIdx runtimeImport (profile.symbolic result).runtimeOperations).push
    additionImport)[(profile.symbolic result).runtimeOperations.size]? = _
  rw [← Array.size_mapIdx (f := runtimeImport)]
  exact Array.getElem?_push_size

private theorem foldRuntimeIndex (rows : List Fir.Wasm.Import)
    (index : Std.HashSet RuntimeOp) (op : RuntimeOp)
    (known : index.contains op = true ∨ ∃ imp ∈ rows, imp.operation? = some op) :
    (rows.foldl (fun calls imp =>
      match imp.operation? with
      | some runtime => calls.insert runtime
      | none => calls) index).contains op = true := by
  induction rows generalizing index with
  | nil => simpa using known
  | cons imp rest ih =>
    simp only [List.foldl_cons]
    cases kind : imp.operation? with
    | none =>
      apply ih
      simpa [kind] using known
    | some runtime =>
      apply ih
      rcases known with present | ⟨row, member, selected⟩
      · exact Or.inl (by simp [Std.HashSet.contains_insert, present])
      · rcases List.mem_cons.mp member with rfl | member
        · rw [kind] at selected
          cases selected
          exact Or.inl (by simp)
        · exact Or.inr ⟨row, member, selected⟩

private theorem EntryProfile.checkLiteral (profile : EntryProfile program entryName)
    (result : AbiKind) (natural : Nat)
    (member : .literal (.nat natural) .tobject ∈ (profile.symbolic result).runtimeOperations) :
    (natAddValidatorContext (profile.symbolic result) (profile.symbolicFunction result)).callSignature?
      (.runtime (.literal (.nat natural) .tobject)) = some { params := #[], results := #[.tobject] } := by
  obtain ⟨index, found⟩ := importedRuntime profile result member
  have indexed := foldRuntimeIndex (profile.symbolic result).imports.toList
    (Std.HashSet.emptyWithCapacity (profile.symbolic result).runtimeOperations.size)
    (.literal (.nat natural) .tobject)
    (Or.inr ⟨_, by simpa using Array.mem_of_getElem? found, rfl⟩)
  simp only [natAddValidatorContext, CheckContext.callSignature?, Module.checkIndex,
    CheckIndex.callSignature?, ← Array.foldl_toList]
  split
  · rfl
  · rename_i missing
    exact False.elim (missing indexed)

private theorem runtimeDeclFold (rows : List Fir.Wasm.Import)
    (index : Std.HashMap Name Signature)
    (runtime : ∀ row ∈ rows, row.declaration? = none) :
    rows.foldl (fun calls imp =>
      match imp.declaration? with
      | some name => insertDeclarationCall calls name imp.signature
      | none => calls) index = index := by
  induction rows with
  | nil => rfl
  | cons imp rest ih =>
    simp only [List.foldl_cons, runtime imp (by simp)]
    exact ih fun row member => runtime _ (by simp [member])

private theorem EntryProfile.checkAddition (profile : EntryProfile program entryName) (result : AbiKind) :
    (natAddValidatorContext (profile.symbolic result) (profile.symbolicFunction result)).callSignature?
      (.declaration ``Nat.add) = some additionImport.signature := by
  let ops := collectRuntimeOps #[profile.symbolicFunction result]
  have runtime : ∀ row ∈ (ops.mapIdx runtimeImport).toList, row.declaration? = none := by
    intro row member
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
    simp [runtimeImport, Fir.Wasm.Import.declaration?]
  have declaration : additionImport.declaration? = some ``Nat.add := rfl
  have name : (profile.symbolicFunction result).name = entryName := rfl
  simp only [natAddValidatorContext, CheckContext.callSignature?, Module.checkIndex,
    CheckIndex.callSignature?, ← Array.foldl_toList, symbolicModule, Array.toList_append,
    List.foldl_append, List.foldl_cons, List.foldl_nil, declaration, name]
  dsimp only [ops] at runtime
  erw [runtimeDeclFold _ _ runtime]
  simp [insertDeclarationCall, profile.distinct, Ne.symm profile.distinct,
    Std.HashMap.getElem_insert, Std.HashMap.getElem_insert_self, Std.HashMap.get?_eq_getElem?]

private theorem symbolicLabels (valid : SourceCode borrowed produced code) :
    collectLabels (symbolicBody code) = [] := by
  induction valid with
  | ret => simp [symbolicBody, collectLabels_eq_flatMap, collectLabelsInstruction]
  | literal value _ _ ih =>
    simpa [symbolicBody, value, collectLabels_eq_flatMap, collectLabelsInstruction] using ih
  | add value _ _ _ _ ih =>
    simpa [symbolicBody, value, collectLabels_eq_flatMap, collectLabelsInstruction] using ih

private theorem checkBody (valid : SourceCode borrowed produced code)
    (context : CheckContext) (result : AbiKind)
    (returns : context.function.results = #[result])
    (compatible : AbiKind.tobject.leanCompatible result = true)
    (locals : ∀ id, id.name ∈ (borrowed ++ produced) ++ localNames code →
      context.localKind? id = some .tobject)
    (addition : context.callSignature? (.declaration ``Nat.add) = some additionImport.signature)
    (literals : ∀ natural, .call (.runtime (.literal (.nat natural) .tobject)) ∈ symbolicBody code →
      context.callSignature? (.runtime (.literal (.nat natural) .tobject)) =
        some { params := #[], results := #[.tobject] }) :
    checkInstructions context (some []) (symbolicBody code) =
      .ok { fallthrough := none, branches := [] } := by
  induction valid with
  | @ret produced id owned =>
    have localKind := locals id (by simp [localNames, owned])
    simp [symbolicBody, checkInstructions_cons, symbolicValidatorLocalGet, localKind,
      symbolicValidatorReturn, returns, stackMatches, compatible, checkInstructions_nil,
      Bind.bind, Except.bind, pure, Except.pure]
  | @literal produced decl tail natural value fresh next ih =>
    have localKind := locals decl.fvarId (by simp [localNames])
    have imported := literals natural (by simp [symbolicBody, value])
    have rest := ih
      (fun id member => locals id (by simpa [localNames, List.mem_append, or_assoc, or_left_comm] using member))
      (fun n member => literals n (by simp [symbolicBody, value, member]))
    simp [symbolicBody, value, checkInstructions_cons, symbolicValidatorCall, imported,
      symbolicValidatorLocalSet, localKind, Option.mapM, popKinds, stackMatches, AbiKind.leanCompatible, AbiKind.refines, rest, Bind.bind, Except.bind, pure, Except.pure]
  | @add produced decl tail left right value leftScoped rightScoped fresh next ih =>
    have leftKind := locals left (List.mem_append_left _ leftScoped)
    have rightKind := locals right (List.mem_append_left _ rightScoped)
    have localKind := locals decl.fvarId (by simp [localNames])
    have rest := ih
      (fun id member => locals id (by simpa [localNames, List.mem_append, or_assoc, or_left_comm] using member))
      (fun n member => literals n (by simp [symbolicBody, value, member]))
    simp [symbolicBody, value, checkInstructions_cons, symbolicValidatorLocalGet, leftKind,
      rightKind, symbolicValidatorCall, addition, additionImport, symbolicValidatorLocalSet,
      localKind, Option.mapM, popKinds, stackMatches, AbiKind.leanCompatible, AbiKind.refines, rest, Bind.bind, Except.bind,
      pure, Except.pure]

private theorem EntryProfile.validateFunction (profile : EntryProfile program entryName)
    (result : AbiKind) (compatible : AbiKind.tobject.leanCompatible result = true) :
    Fir.Wasm.validateFunction (profile.symbolic result) (profile.symbolicFunction result) = .ok () := by
  have unique := noDuplicate _ (show ((profile.bindings.toArray.map Prod.fst).toList).Nodup from
    by simpa using bindingsNodup profile)
  have body := checkBody profile.sourceCode
    (natAddValidatorContext (profile.symbolic result) (profile.symbolicFunction result))
    result rfl compatible (fun id member => profile.checkLocal result id (coversBody profile _ member))
    (profile.checkAddition result)
    (fun n member => profile.checkLiteral result n ((profile.runtimeOperations result).2.2 n member))
  have noLabels : firstDuplicateIndexed? ((collectLabels (profile.symbolicFunction result).body).toArray) =
      none := by
    change firstDuplicateIndexed? (collectLabels (symbolicBody profile.code)).toArray = _
    rw [symbolicLabels profile.sourceCode]
    rfl
  have uniqueRows : firstDuplicateIndexed? (((profile.symbolicFunction result).params ++
      (profile.symbolicFunction result).locals).map (·.fst)) = none := by
    rw [profile.bindingRows]
    exact unique
  unfold Fir.Wasm.validateFunction validateFunctionWithIndex
  simp only [uniqueRows, noLabels]
  change ((do
    let flow ← checkInstructions
      (natAddValidatorContext (profile.symbolic result) (profile.symbolicFunction result))
      (some []) (symbolicBody profile.code)
    if let some label := flow.branches.head? then
      throw (.escapingBranch entryName label)
    if let some actual := flow.fallthrough then
      unless stackMatches actual [result] do
        throw (.stackMismatch entryName [result] actual)) : Except SymbolicError Unit) = .ok ()
  rw [body]
  rfl

private theorem validateLiteralOperations (ops : List RuntimeOp)
    (typed : ∀ op ∈ ops, LiteralOperation op) (index : Nat) :
    validateOperations ops index = .ok () := by
  induction ops generalizing index with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨natural, rfl⟩ := typed op (by simp)
    exact ih (fun other member => typed other (by simp [member])) (index + 1)

private theorem validateLiteralImports (ops : List RuntimeOp)
    (typed : ∀ op ∈ ops, LiteralOperation op) (start index : Nat) :
    validateImportPrefix (ops.zipIdx start |>.map fun (op, i) => runtimeImport i op)
      ((ops.zipIdx start |>.map fun (op, i) => runtimeImport i op) ++ [additionImport])
      index = .ok () := by
  induction ops generalizing start index with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨natural, rfl⟩ := typed op (by simp)
    simp only [List.zipIdx_cons, List.map_cons, List.cons_append, validateImportPrefix]
    have itself : (runtimeImport start (.literal (.nat natural) .tobject) ==
        runtimeImport start (.literal (.nat natural) .tobject)) = true := by
      let imp := runtimeImport start (.literal (.nat natural) .tobject)
      change ((imp.key == imp.key) && ((imp.moduleName == imp.moduleName) &&
        ((imp.itemName == imp.itemName) && ((imp.signature == imp.signature) &&
          ((none : Option ExternalTypes) == none))))) = true
      simp
    simp [itself]
    exact ih (fun op member => typed op (by simp [member])) _ _

private theorem importKeysNodup (ops : Array RuntimeOp) (unique : ops.toList.Nodup) :
    (((ops.mapIdx runtimeImport) ++ #[additionImport]).map (·.key)).toList.Nodup := by
  have keys : ((ops.mapIdx runtimeImport).map (·.key)).toList =
      ops.toList.map ImportKey.runtime := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [runtimeImport]
  rw [Array.map_append, Array.toList_append, keys]
  have noRepeat : (ops.toList.map ImportKey.runtime).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj equal
    apply List.nodup_iff_eq_of_getElem_eq.mp unique i j
    exact ImportKey.runtime.inj (by simpa only [List.getElem_map] using equal)
  simp [List.nodup_append, noRepeat, additionImport]

private theorem importNamesNodup (ops : Array RuntimeOp)
    (typed : ∀ op ∈ ops, LiteralOperation op) :
    (((ops.mapIdx runtimeImport) ++ #[additionImport]).map
      (fun imp => (imp.moduleName, imp.itemName))).toList.Nodup := by
  have names : ((ops.mapIdx runtimeImport).map
      (fun imp => (imp.moduleName, imp.itemName))).toList =
      (List.range ops.size).map (fun i => ("fir", "literal_" ++ toString i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have bounded : i < ops.size := by simpa using hi
      obtain ⟨natural, value⟩ := typed ops[i] (Array.getElem_mem bounded)
      simp [runtimeImport, value, RuntimeOp.stem, String.append_assoc]
      rfl
  rw [Array.map_append, Array.toList_append, names]
  have noRepeat : ((List.range ops.size).map
      (fun i => ("fir", "literal_" ++ toString i))).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj equal
    simp only [List.getElem_map, List.getElem_range, Prod.mk.injEq, true_and,
      String.append_right_inj, Nat.toString_eq_repr, Nat.repr_inj] at equal
    exact equal
  rw [List.nodup_append]
  refine ⟨noRepeat, by simp, ?_⟩
  intro row member ext externalMember
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  simp [additionImport] at externalMember
  subst ext
  simp

private theorem externalNames (ops : Array RuntimeOp) :
    ((ops.mapIdx runtimeImport ++ #[additionImport]).filterMap (·.declaration?)) = #[``Nat.add] := by
  have empty : ((ops.mapIdx runtimeImport).filterMap (·.declaration?)) = #[] := by
    apply Array.eq_empty_iff_forall_not_mem.mpr
    intro name member
    obtain ⟨row, inRows, selected⟩ := Array.mem_filterMap.mp member
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp inRows
    simp [Array.getElem_mapIdx, runtimeImport, Fir.Wasm.Import.declaration?] at selected
  apply Array.toList_inj.mp
  rw [Array.toList_filterMap, Array.toList_append, List.filterMap_append]
  rw [← Array.toList_filterMap, empty]
  rfl

private theorem EntryProfile.validateShape (profile : EntryProfile program entryName)
    (result : AbiKind) : validateModuleShape (profile.symbolic result) = .ok () := by
  let ops := (profile.symbolic result).runtimeOperations
  have unique := (profile.runtimeOperations result).1
  have typed := (profile.runtimeOperations result).2.1
  have typedList : ∀ op ∈ ops.toList, LiteralOperation op :=
    fun op member => typed op (Array.mem_toList_iff.mp member)
  have prefixChecked := validateLiteralImports ops.toList typedList 0 0
  have prefixEq : (ops.mapIdx runtimeImport).toList =
      ops.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
    apply List.ext_getElem <;> simp [List.getElem_zipIdx]
  have imported : validateImportPrefix (ops.mapIdx runtimeImport).toList
      ((ops.mapIdx runtimeImport) ++ #[additionImport]).toList 0 = .ok () := by
    simpa only [Array.toList_append, show (#[additionImport] : Array Fir.Wasm.Import).toList =
      [additionImport] from rfl, prefixEq] using prefixChecked
  have declarationNames : (#[``Nat.add, entryName] : Array Name).toList.Nodup :=
    by simp [Ne.symm profile.distinct]
  change validateModuleShape (symbolicModule (profile.symbolicFunction result)) = .ok ()
  let f := profile.symbolicFunction result
  change validateModuleShape (symbolicModule f) = .ok ()
  change (collectRuntimeOps #[f]).toList.Nodup at unique
  change (∀ op ∈ collectRuntimeOps #[f], LiteralOperation op) at typed
  have localName : f.name = entryName := rfl
  have noImports := noDuplicate _ (importKeysNodup (collectRuntimeOps #[f]) unique)
  have noImportNames := noDuplicate _ (importNamesNodup (collectRuntimeOps #[f]) typed)
  have noDecls := noDuplicate _ declarationNames
  have single := noDuplicate _ (by simp : (#[entryName] : Array Name).toList.Nodup)
  have closureTargets := noDuplicate _ (List.nodup_nil (α := Name))
  have closureDescriptors := noDuplicate _ (List.nodup_nil (α := Array AbiKind))
  change (validateImportPrefix (Array.mapIdx runtimeImport (collectRuntimeOps #[f])).toList
      (Array.mapIdx runtimeImport (collectRuntimeOps #[f]) ++ #[additionImport]).toList 0 = .ok ()) at imported
  have checks := validateLiteralOperations (collectRuntimeOps #[f]).toList typedList 0
  simp only [validateModuleShape, validateModuleShapeWithIndex, symbolicModule, Array.map_singleton,
    localName, single, closureTargets, closureDescriptors, noImports, noImportNames,
    externalNames, show (#[``Nat.add] : Array Name) ++ #[entryName] = #[``Nat.add, entryName] from rfl,
    noDecls, checks, imported, beq_self_eq_true,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  simp [hashSetOfArray, ← Array.forIn_toList, List.forIn_cons, Bind.bind, Except.bind,
    pure, Pure.pure, Except.pure]
  change ∀ op ∈ (collectRuntimeOps #[f]).toList, LiteralOperation op at typedList
  generalize (collectRuntimeOps #[f]).toList = list at typedList ⊢
  induction list with
  | nil => simp [List.forIn_nil, pure, Except.pure]
  | cons op rest ih =>
    obtain ⟨_, rfl⟩ := typedList op (by simp)
    simpa [List.forIn_cons, RuntimeOp.closureTarget?, RuntimeOp.closureDescriptor?,
      Bind.bind, Except.bind, pure, Except.pure] using
      ih (fun other member => typedList other (List.mem_cons_of_mem _ member))

theorem EntryProfile.validated (profile : EntryProfile program entryName)
    (result : AbiKind) (compatible : AbiKind.tobject.leanCompatible result = true) :
    validateModule (profile.symbolic result) = .ok () := by
  have checked := profile.validateFunction result compatible
  have cache : validateLazyCacheInitializers (profile.symbolic result) = .ok () := by
    simp [validateLazyCacheInitializers, symbolicModule, Module.lazyCacheInitializersValid,
      listAllUnique, pure, Except.pure]
  change ((do
    validateModuleShape (profile.symbolic result)
    validateLazyCacheInitializers (profile.symbolic result)
    (#[profile.symbolicFunction result] : Array Function).forM
      (Fir.Wasm.validateFunction (profile.symbolic result))) : Except SymbolicError Unit) = .ok ()
  rw [profile.validateShape result, cache]
  change (Fir.Wasm.validateFunction (profile.symbolic result) (profile.symbolicFunction result) >>=
    fun _ => Except.ok ()) = Except.ok ()
  rw [checked]
  rfl

/-- The actual numeric instructions, with the layout choices needed to use
them in both the Talos validator and the runtime proof. -/
inductive CodeLayout (bindings : LocalKinds) (source : Fir.Wasm.Module)
    (borrowed : FirBlueprint.Contracts.NatFragment.Scope) :
    FirBlueprint.Contracts.NatFragment.Scope → LCNF.Code .impure → Wasm.Program → Prop where
  | ret {produced : FirBlueprint.Contracts.NatFragment.Scope} {id : FVarId} {slot : Nat}
      (owned : id.name ∈ produced)
      (localSlot : FirTalos.findFVar? bindings id = some slot) :
      CodeLayout bindings source borrowed produced (.return id) [.localGet slot, .ret]
  | literal {produced : FirBlueprint.Contracts.NatFragment.Scope} {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
      {body : Wasm.Program} {natural slot index : Nat}
      (value : decl.value = .lit (.nat natural))
      (resultSlot : FirTalos.findFVar? bindings decl.fvarId = some slot)
      (imported : source.imports[index]? =
        some (runtimeImport index (.literal (.nat natural) .tobject)))
      (next : CodeLayout bindings source borrowed (decl.fvarId.name :: produced) tail body) :
      CodeLayout bindings source borrowed produced (.let decl tail)
        (.call index :: .localSet slot :: body)
  | add {produced : FirBlueprint.Contracts.NatFragment.Scope} {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
      {body : Wasm.Program} {left right : FVarId} {leftSlot rightSlot slot index : Nat}
      (value : decl.value = .fap ``Nat.add #[.fvar left, .fvar right])
      (leftScoped : left.name ∈ borrowed ++ produced)
      (rightScoped : right.name ∈ borrowed ++ produced)
      (leftFound : FirTalos.findFVar? bindings left = some leftSlot)
      (rightFound : FirTalos.findFVar? bindings right = some rightSlot)
      (resultSlot : FirTalos.findFVar? bindings decl.fvarId = some slot)
      (imported : source.imports[index]? = some additionImport)
      (next : CodeLayout bindings source borrowed (decl.fvarId.name :: produced) tail body) :
      CodeLayout bindings source borrowed produced (.let decl tail)
        (.localGet leftSlot :: .localGet rightSlot :: .call index :: .localSet slot :: body)

private theorem findObjectSlot (vars : List FVarId) (id : FVarId)
    (member : id.name ∈ vars.map (·.name)) :
    ∃ slot, FirTalos.findFVar? (objectRows vars) id = some slot := by
  induction vars with
  | nil => simp at member
  | cons head rest ih =>
    by_cases same : head.name = id.name
    · exact ⟨0, by simp [objectRows, FirTalos.findFVar?, same]⟩
    · obtain ⟨slot, found⟩ := ih (by simpa [same, Ne.symm same] using member)
      refine ⟨slot + 1, ?_⟩
      change (if head.name == id.name then some 0
        else (FirTalos.findFVar? (objectRows rest) id).map (· + 1)) = _
      simp [same, found]

private theorem literalCallIndex (profile : EntryProfile program entryName) (result : AbiKind)
    (natural : Nat)
    (member : .literal (.nat natural) .tobject ∈ (profile.symbolic result).runtimeOperations) :
    ∃ index,
      FirTalos.callIndex? (profile.symbolic result)
        (.runtime (.literal (.nat natural) .tobject)) = some index ∧
      (profile.symbolic result).imports[index]? =
        some (runtimeImport index (.literal (.nat natural) .tobject)) := by
  let op : RuntimeOp := .literal (.nat natural) .tobject
  let imports := (profile.symbolic result).imports
  obtain ⟨witness, found⟩ := importedRuntime profile result member
  have matching : ∃ imp ∈ imports, imp.operation? == some op :=
    ⟨_, Array.mem_of_getElem? found, by simp [op, runtimeImport, Fir.Wasm.Import.operation?]⟩
  have present : (imports.findIdx? (fun imp => imp.operation? == some op)).isSome = true := by
    rw [Array.findIdx?_isSome]
    exact Array.any_eq_true'.mpr matching
  cases selected : imports.findIdx? (fun imp => imp.operation? == some op) with
  | none => simp [selected] at present
  | some index =>
    obtain ⟨bounded, foundOp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp selected
    have inPrefix : index < (profile.symbolic result).runtimeOperations.size := by
      by_contra outside
      have atEnd : index = (profile.symbolic result).runtimeOperations.size := by
        have size : imports.size = (profile.symbolic result).runtimeOperations.size + 1 := by
          simp [imports, symbolicModule]
        omega
      have atIndex : imports[index]? = some additionImport := by
        rw [atEnd]
        exact importedAddition profile result
      have row : imports[index] = additionImport := by
        simpa [getElem?_pos, bounded] using atIndex
      simp [row, additionImport, Fir.Wasm.Import.operation?] at foundOp
    have row : imports[index]? = some (runtimeImport index
        ((profile.symbolic result).runtimeOperations[index])) := by
      change ((Array.mapIdx runtimeImport (profile.symbolic result).runtimeOperations) ++
        #[additionImport])[index]? = _
      rw [Array.getElem?_append_left (by simpa using inPrefix), Array.getElem?_mapIdx]
      simp [getElem?_pos, inPrefix]
    have same : (profile.symbolic result).runtimeOperations[index] = op := by
      have row' : imports[index] = runtimeImport index
          ((profile.symbolic result).runtimeOperations[index]) := by
        simpa [getElem?_pos, bounded] using row
      simpa [row', runtimeImport, Fir.Wasm.Import.operation?] using foundOp
    refine ⟨index, selected, ?_⟩
    rw [same] at row
    exact row

private theorem additionCallIndex (profile : EntryProfile program entryName) (result : AbiKind) :
    FirTalos.callIndex? (profile.symbolic result) (.declaration ``Nat.add) =
      some (profile.symbolic result).runtimeOperations.size := by
  let ops := (profile.symbolic result).runtimeOperations
  have noMatch : ((ops.mapIdx runtimeImport).findIdx?
      (fun imp => imp.declaration? == some ``Nat.add)) = none := by
    apply Array.findIdx?_eq_none_iff.mpr
    intro imp member
    obtain ⟨i, bounded, rfl⟩ := Array.mem_iff_getElem.mp member
    simp [Array.getElem_mapIdx, runtimeImport, Fir.Wasm.Import.declaration?]
  have first : ((ops.mapIdx runtimeImport ++ #[additionImport]).findIdx?
      (fun imp => imp.declaration? == some ``Nat.add)) = some ops.size := by
    rw [Array.findIdx?_append, noMatch]
    simp [additionImport, Fir.Wasm.Import.declaration?]
  change ((ops.mapIdx runtimeImport ++ #[additionImport]).findIdx? _ <|> _) = _
  rw [first]
  rfl

private theorem adaptBody (profile : EntryProfile program entryName) (result : AbiKind)
    (valid : SourceCode borrowed produced code)
    (locals : ∀ id, id.name ∈ (borrowed ++ produced) ++ localNames code →
      ∃ slot, FirTalos.findFVar? profile.bindings id = some slot)
    (literals : ∀ natural, .call (.runtime (.literal (.nat natural) .tobject)) ∈ symbolicBody code →
      .literal (.nat natural) .tobject ∈ (profile.symbolic result).runtimeOperations) :
    ∃ body, FirTalos.instructions (profile.symbolic result) (profile.symbolicFunction result)
      [] (symbolicBody code) = .ok body ∧ CodeLayout profile.bindings (profile.symbolic result) borrowed produced code body := by
  have addIndex := additionCallIndex profile result
  have ordered := profile.bindingRows result
  have rows : (profile.symbolicFunction result).params.toList ++
      (profile.symbolicFunction result).locals.toList = profile.bindings := by
    simpa only [Array.toList_append, List.toList_toArray] using congrArg Array.toList ordered
  induction valid with
  | @ret produced id owned =>
    obtain ⟨slot, found⟩ := locals id (by simp [localNames, owned])
    exact ⟨_, by simp [symbolicBody, FirTalos.instructions, FirTalos.instruction,
      rows, found, Bind.bind, Except.bind, pure, Except.pure], .ret owned found⟩
  | @literal produced decl tail natural value fresh next ih =>
    obtain ⟨slot, found⟩ := locals decl.fvarId (by simp [localNames])
    obtain ⟨index, indexed, imported⟩ := literalCallIndex profile result natural
      (literals natural (by simp [symbolicBody, value]))
    obtain ⟨body, adapted, layout⟩ := ih
      (fun id member => locals id (by simpa [localNames, List.mem_append, or_assoc, or_left_comm] using member))
      (fun n member => literals n (by simp [symbolicBody, value, member]))
    refine ⟨_, ?_, .literal value found imported layout⟩
    simp [symbolicBody, value, FirTalos.instructions, FirTalos.instruction, rows, found,
      indexed, adapted, Bind.bind, Except.bind, pure, Except.pure]
  | @add produced decl tail left right value leftScoped rightScoped fresh next ih =>
    obtain ⟨leftSlot, leftFound⟩ := locals left (List.mem_append_left _ leftScoped)
    obtain ⟨rightSlot, rightFound⟩ := locals right (List.mem_append_left _ rightScoped)
    obtain ⟨slot, found⟩ := locals decl.fvarId (by simp [localNames])
    obtain ⟨body, adapted, layout⟩ := ih
      (fun id member => locals id (by simpa [localNames, List.mem_append, or_assoc, or_left_comm] using member))
      (fun n member => literals n (by simp [symbolicBody, value, member]))
    refine ⟨_, ?_, .add value leftScoped rightScoped leftFound rightFound found (importedAddition profile result) layout⟩
    simp [symbolicBody, value, FirTalos.instructions, FirTalos.instruction, rows, leftFound,
      rightFound, found, addIndex, adapted, Bind.bind, Except.bind, pure, Except.pure]

private theorem symbolicLast (valid : SourceCode borrowed produced code) :
    (symbolicBody code).getLast? = some .ret := by
  induction valid with
  | ret => rfl
  | literal value _ _ ih => simp [symbolicBody, value, List.getLast?_cons, ih]
  | add value _ _ _ _ ih => simp [symbolicBody, value, List.getLast?_cons, ih]

def EntryProfile.physicalFunction (profile : EntryProfile program entryName)
    (body : Wasm.Program) : Wasm.Function :=
  { params := [.i32, .i32]
    locals := List.replicate (Fir.LeanIR.ImpureHygiene.codeBinders profile.code).length .i32
    results := [.i32]
    body }

def EntryProfile.physicalModule (profile : EntryProfile program entryName)
    (result : AbiKind) (body : Wasm.Program) : Wasm.Module :=
  { funcs := [profile.physicalFunction body]
    imports := (profile.symbolic result).imports.toList.map FirTalos.importDecl
    exports := [{ name := entryName.toString, funcIdx := (profile.symbolic result).imports.size }] }

private theorem EntryProfile.adaptFunction (profile : EntryProfile program entryName)
    (result : AbiKind) (compatible : AbiKind.tobject.leanCompatible result = true) :
    ∃ body, FirTalos.function (profile.symbolic result) (profile.symbolicFunction result) =
      .ok (profile.physicalFunction body) ∧ CodeLayout profile.bindings (profile.symbolic result)
        [profile.left.fvarId.name, profile.right.fvarId.name] [] profile.code body := by
  obtain ⟨body, adapted, layout⟩ := adaptBody profile result profile.sourceCode
    (fun id member => findObjectSlot _ id (coversBody profile _ member)) (profile.runtimeOperations result).2.2
  have terminal : FirTalos.functionTerminal (profile.symbolic result) (profile.symbolicFunction result) = [] := by
    unfold FirTalos.functionTerminal
    simp only [show (profile.symbolicFunction result).body = symbolicBody profile.code from rfl,
      symbolicLast profile.sourceCode]
    split <;> simp
  have carrier : FirTalos.abiKind result = .i32 := by
    cases result <;> first | rfl | cases compatible
  refine ⟨body, ?_, layout⟩
  simp only [FirTalos.function, show (profile.symbolicFunction result).body = symbolicBody profile.code from rfl,
    adapted, terminal, Bind.bind, Except.bind, pure, Except.pure, List.append_nil]
  simp [EntryProfile.symbolicFunction, EntryProfile.physicalFunction, objectRows,
    List.map_map, Function.comp_def, carrier, show FirTalos.abiKind .tobject = .i32 from rfl]

theorem EntryProfile.physicalImport (profile : EntryProfile program entryName)
    (result : AbiKind) (body : Wasm.Program) {index : Nat} {imp : Fir.Wasm.Import}
    (found : (profile.symbolic result).imports[index]? = some imp) :
    (profile.physicalModule result body).imports[index]? = some (FirTalos.importDecl imp) := by
  simp [EntryProfile.physicalModule, List.getElem?_map, found]

private inductive PhysicalInstruction (target : Wasm.Module) (locals : Nat) :
    Wasm.Instruction → Prop where
  | get {slot : Nat} (bounded : slot < locals) : PhysicalInstruction target locals (.localGet slot)
  | set {slot : Nat} (bounded : slot < locals) : PhysicalInstruction target locals (.localSet slot)
  | call {index : Nat} {params : List Wasm.ValueType}
      (signature : target.funcSig? index = some { params, results := [.i32] }) :
      PhysicalInstruction target locals (.call index)
  | ret : PhysicalInstruction target locals .ret

private theorem physicalBodyFacts {bindings : LocalKinds} {source : Fir.Wasm.Module}
    {code : LCNF.Code .impure} {body : Wasm.Program}
    (layout : CodeLayout bindings source borrowed produced code body) (target : Wasm.Module)
    (imports : ∀ {index : Nat} {imp : Fir.Wasm.Import}, source.imports[index]? = some imp →
      target.imports[index]? = some (FirTalos.importDecl imp)) :
    ∀ instruction ∈ body, PhysicalInstruction target bindings.length instruction := by
  induction layout with
  | ret owned found =>
    intro i member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .get (FirTalos.Correctness.findFVar?_lt_length found)
    · exact .ret
  | literal value found imported next ih =>
    intro i member
    rcases List.mem_cons.mp member with rfl | member
    · exact .call (params := []) (by simp [Wasm.Module.funcSig?, imports imported,
        FirTalos.importDecl, runtimeImport, RuntimeOp.signature, FirTalos.abiKind, AbiKind.valueType, FirTalos.valueType])
    · rcases List.mem_cons.mp member with rfl | member
      · exact .set (FirTalos.Correctness.findFVar?_lt_length found)
      · exact ih i member
  | add value leftScoped rightScoped left right found imported next ih =>
    intro i member
    rcases List.mem_cons.mp member with rfl | member
    · exact .get (FirTalos.Correctness.findFVar?_lt_length left)
    rcases List.mem_cons.mp member with rfl | member
    · exact .get (FirTalos.Correctness.findFVar?_lt_length right)
    rcases List.mem_cons.mp member with rfl | member
    · exact .call (params := [.i32, .i32]) (by simp [Wasm.Module.funcSig?, imports imported,
        FirTalos.importDecl, additionImport, FirTalos.abiKind, AbiKind.valueType, FirTalos.valueType])
    rcases List.mem_cons.mp member with rfl | member
    · exact .set (FirTalos.Correctness.findFVar?_lt_length found)
    · exact ih i member

private theorem physicalFlatten {target : Wasm.Module} {locals : Nat} {body : Wasm.Program}
    (plain : ∀ i ∈ body, PhysicalInstruction target locals i) :
    body.allInstrs = body := by
  rw [Wasm.Program.allInstrs.eq_def]
  calc
    _ = body.attach.flatMap (fun a => [a.val]) := by
      apply List.flatMap_congr
      intro a _
      obtain ⟨i, member⟩ := a
      cases plain i member <;> rfl
    _ = body := by rw [← List.map_eq_flatMap, List.attach_map_subtype_val]

private theorem physicalDepth {target : Wasm.Module} {locals : Nat} {body : Wasm.Program}
    (plain : ∀ i ∈ body, PhysicalInstruction target locals i) :
    body.checkBranchDepth 0 = .ok () := by
  rw [Wasm.Program.checkBranchDepth.eq_def]
  induction body with
  | nil => rfl
  | cons i rest ih =>
    have tail := ih (fun j member => plain j (List.mem_cons_of_mem _ member))
    have head := plain i (List.mem_cons_self ..)
    cases head <;> simpa [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure] using tail

private theorem physicalTypes {bindings : LocalKinds} {source : Fir.Wasm.Module}
    {code : LCNF.Code .impure} {body : Wasm.Program}
    (layout : CodeLayout bindings source borrowed produced code body) (target : Wasm.Module)
    (imports : ∀ {index : Nat} {imp : Fir.Wasm.Import}, source.imports[index]? = some imp →
      target.imports[index]? = some (FirTalos.importDecl imp))
    (initialized transfers : List Nat) :
    ∃ final : Wasm.CheckState, body.checkTypes target
      (List.replicate bindings.length .i32) [.i32] [(1, some [.i32])]
      { stack := [], initialized, transfers } = .ok (some final) ∧
      final.stack = [] ∧ final.unreachable = true := by
  have localType {id : FVarId} {slot : Nat} (found : FirTalos.findFVar? bindings id = some slot) :
      (List.replicate bindings.length Wasm.ValueType.i32)[slot]? = some .i32 := by
    have bounded := FirTalos.Correctness.findFVar?_lt_length found
    simp [bounded]
  induction layout generalizing initialized with
  | ret owned found =>
    refine ⟨{ stack := [], initialized, transfers := 0 :: transfers, unreachable := true },
      ?_, rfl, rfl⟩
    simp [Wasm.Program.checkTypes, localType found, Wasm.ValueType.isDefaultable,
      Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat,
      Wasm.Module.vtCompat, List.forIn_cons, Bind.bind, Except.bind, pure, Except.pure]
  | literal value found imported next ih =>
    rename_i slot index
    have signature : target.funcSig? index = some { params := [], results := [.i32] } := by
      simp [Wasm.Module.funcSig?, imports imported, FirTalos.importDecl, runtimeImport,
        RuntimeOp.signature, FirTalos.abiKind, AbiKind.valueType, FirTalos.valueType]
    obtain ⟨final, checked, empty, terminal⟩ := ih
      (if initialized.contains slot then initialized else slot :: initialized)
    refine ⟨final, ?_, empty, terminal⟩
    simp [Wasm.Program.checkTypes, Wasm.Instruction.straightSig, signature, localType found,
      Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat,
      Wasm.Module.vtCompat, Wasm.CheckState.initialize, List.forIn_cons, Bind.bind,
      Except.bind, pure, Except.pure]
    by_cases initializedSlot : slot ∈ initialized <;>
      simpa [initializedSlot] using checked
  | add value leftScoped rightScoped left right found imported next ih =>
    rename_i slot index
    have signature : target.funcSig? index = some { params := [.i32, .i32], results := [.i32] } := by
      simp [Wasm.Module.funcSig?, imports imported, FirTalos.importDecl, additionImport,
        FirTalos.abiKind, AbiKind.valueType, FirTalos.valueType]
    obtain ⟨final, checked, empty, terminal⟩ := ih
      (if initialized.contains slot then initialized else slot :: initialized)
    refine ⟨final, ?_, empty, terminal⟩
    simp [Wasm.Program.checkTypes, Wasm.Instruction.straightSig, signature, localType left,
      localType right, localType found, Wasm.ValueType.isDefaultable, Wasm.CheckState.applySig,
      Wasm.CheckState.popExpected, Wasm.checkedCompat, Wasm.Module.vtCompat,
      Wasm.CheckState.initialize, List.forIn_cons, Bind.bind, Except.bind, pure, Except.pure]
    by_cases initializedSlot : slot ∈ initialized <;>
      simpa [initializedSlot] using checked

private theorem EntryProfile.validatePhysical (profile : EntryProfile program entryName)
    (result : AbiKind) {body : Wasm.Program}
    (layout : CodeLayout profile.bindings (profile.symbolic result)
        [profile.left.fvarId.name, profile.right.fvarId.name] [] profile.code body) :
    (profile.physicalModule result body).validate = .ok () := by
  let target := profile.physicalModule result body
  let fn := profile.physicalFunction body
  have size : fn.params.length + fn.locals.length = profile.bindings.length := by
    simp [fn, EntryProfile.physicalFunction, objectRows]
    omega
  have types : fn.params ++ fn.locals = List.replicate profile.bindings.length .i32 := by
    simp [fn, EntryProfile.physicalFunction, objectRows, List.replicate_succ]
  have plain := physicalBodyFacts layout target (profile.physicalImport result body)
  have flattened := physicalFlatten plain
  have depth := physicalDepth plain
  have straight : target.checkFuncStraight fn = .ok () := by
    obtain ⟨final, checked, empty, terminal⟩ := physicalTypes layout target
      (profile.physicalImport result body) [0, 1] []
    rw [Wasm.Module.checkFuncStraight, types]
    simp only [show fn.body = body from rfl, show fn.results = [Wasm.ValueType.i32] from rfl,
      show fn.params.length = 2 from rfl, show List.range 2 = [0, 1] from rfl,
      List.length_singleton, checked, Bind.bind, Except.bind]
    simp [Wasm.CheckState.requireArity, terminal, empty, Wasm.checkedCompat,
      List.forIn_cons, Bind.bind, Except.bind, pure, Except.pure]
  have interface : target.checkInterface = .ok () := by
    let index := (profile.symbolic result).imports.size
    have absent : target.imports[index]? = none := by
      apply List.getElem?_eq_none
      simp [target, EntryProfile.physicalModule, index]
    have signature : target.funcSig? index =
        some { params := fn.params, results := fn.results } := by
      rw [Wasm.Module.funcSig?, absent]
      have length : target.imports.length = index := by simp [target, EntryProfile.physicalModule, index]
      rw [length, Nat.sub_self]
      rfl
    simp only [Wasm.Module.checkInterface,
      show target.exports = [{ name := entryName.toString, funcIdx := index }] from rfl,
      show target.globalExports = [] from rfl, show target.tableExports = [] from rfl,
      show target.memoryExports = [] from rfl, List.forIn_cons, List.forIn_nil, signature,
      Option.isNone_some, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      List.append_nil, List.nodup_singleton, Wasm.Module.checkStart,
      show target.startFunc = none from rfl, Bind.bind, Except.bind, pure, Except.pure,
      dite_true]
  change target.validate = _
  unfold Wasm.Module.validate
  rw [interface]
  simp only [show target.funcs = [fn] from rfl, show target.tables = [] from rfl,
    show target.memory = none from rfl, show target.elements = [] from rfl,
    show target.globals = [] from rfl, show target.gcTypes = [] from rfl,
    show target.dataWithoutMemory = false from rfl, List.zipIdx_nil, List.forIn_nil,
    List.forIn_cons, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  have depth' : fn.body.checkBranchDepth 0 = .ok () := depth
  rw [depth', straight]
  simp only [size]
  generalize equation : fn.body.allInstrs = tape
  have checked : ∀ i ∈ tape, PhysicalInstruction target profile.bindings.length i := by
    have same : tape = body := equation.symm.trans flattened
    exact same ▸ plain
  clear equation plain flattened depth depth' straight layout
  induction tape with
  | nil => rfl
  | cons i rest ih =>
    have tail := ih (fun j member => checked j (List.mem_cons_of_mem _ member))
    have head := checked i (List.mem_cons_self ..)
    cases head
    all_goals
      try have outOfRange := Nat.not_le.mpr (‹_ < _› : _ < profile.bindings.length)
    all_goals
      simpa [List.forIn_cons, Wasm.Instruction.gcTypeRefs,
      Wasm.Instruction.checkBulkMemoryRefs, Wasm.Instruction.checkTableSegmentRefs,
      Wasm.Instruction.checkGlobalRefs, Wasm.Instruction.checkLocalRefs,
      Wasm.Instruction.checkFunctionRefs, Wasm.Instruction.checkSimdImmediates,
      Wasm.Instruction.checkSelectAnnotation, Wasm.Instruction.isScalarMemoryAccess,
      Wasm.Instruction.isSimdMemoryAccess, Nat.not_le, Bind.bind, Except.bind, pure, Except.pure, *]
      using tail

theorem EntryProfile.adapted (profile : EntryProfile program entryName)
    (result : AbiKind) (compatible : AbiKind.tobject.leanCompatible result = true) :
    ∃ target body, FirTalos.adapt (profile.symbolic result) = .ok target ∧
      target.wasmModule = profile.physicalModule result body ∧
      CodeLayout profile.bindings (profile.symbolic result)
        [profile.left.fvarId.name, profile.right.fvarId.name] [] profile.code body := by
  obtain ⟨body, function, layout⟩ := profile.adaptFunction result compatible
  have validated := profile.validated result compatible
  have physical := profile.validatePhysical result layout
  let target : FirTalos.AdaptedModule := {
    wasmModule := profile.physicalModule result body
    sourceMap := { functionOrigins :=
      (profile.symbolic result).imports.map (FirTalos.FunctionOrigin.import ·.key) ++
      (profile.symbolic result).functions.map (FirTalos.FunctionOrigin.definition ·.name) } }
  refine ⟨target, body, ?_, rfl, layout⟩
  have singleton : (profile.symbolic result).functions.toList = [profile.symbolicFunction result] := rfl
  have functions : (profile.symbolic result).functions.toList.mapM
      (FirTalos.function (profile.symbolic result)) = .ok [profile.physicalFunction body] := by
    rw [singleton]
    simp [List.mapM, List.mapM.loop, function, Bind.bind, Except.bind, pure, Except.pure]
  unfold FirTalos.adapt
  simp only [validated, functions, Bind.bind, Except.bind, Pure.pure, Except.pure]
  let candidate : Wasm.Module := {
    funcs := [profile.physicalFunction body]
    imports := (profile.symbolic result).imports.toList.map FirTalos.importDecl
    exports := (profile.symbolic result).exports.toList.filterMap fun name =>
      ((profile.symbolic result).functions.findIdx? (·.name == name)).map fun index =>
        { name := name.toString, funcIdx := (profile.symbolic result).imports.size + index }
    memory := (profile.symbolic result).memory.map fun memory =>
      { pagesMin := memory.pagesMin
        pagesMax := memory.pagesMax
        data := (profile.symbolic result).dataSegments.toList.map FirTalos.dataSegment }
    memoryExports := (profile.symbolic result).memory.toList.filterMap fun memory =>
      memory.exportName.map fun name => (name, 0)
    globals := FirTalos.globalDecls (profile.symbolic result) }
  have physical' : candidate = profile.physicalModule result body := by
    simp [candidate, EntryProfile.physicalModule, symbolicModule,
      EntryProfile.symbolicFunction, FirTalos.globalDecls, Module.cacheGlobalKinds]
  have checkedCandidate : candidate.validate = .ok () := physical' ▸ physical
  dsimp only [candidate] at checkedCandidate
  rw [checkedCandidate]
  change Except.ok ({ target with wasmModule := candidate }) = Except.ok target
  rw [physical']

private theorem resolveLiteralImports (ops : List RuntimeOp)
    (typed : ∀ op ∈ ops, LiteralOperation op) (start index : Nat) :
    ∃ hosts, resolveImports index
      ((ops.zipIdx start |>.map fun (op, i) => runtimeImport i op) ++ [additionImport]) =
      .ok hosts := by
  induction ops generalizing index start with
  | nil => exact ⟨_, rfl⟩
  | cons op rest ih =>
    obtain ⟨natural, rfl⟩ := typed op (by simp)
    obtain ⟨hosts, resolved⟩ := ih (fun op member => typed op (by simp [member]))
      (start + 1) (index + 1)
    let host : ResolvedHost := {
      key := .runtime (.literal (.nat natural) .tobject)
      function := naturalLiteralFn natural }
    refine ⟨host :: hosts, ?_⟩
    simp only [List.zipIdx_cons, List.map_cons, List.cons_append, resolveImports]
    rw [resolved]
    rfl

theorem EntryProfile.resolved (profile : EntryProfile program entryName)
    (result : AbiKind) (compatible : AbiKind.tobject.leanCompatible result = true) :
    ∃ hosts, resolveHosts (profile.symbolic result) = .ok hosts := by
  let ops := (profile.symbolic result).runtimeOperations
  have typed : ∀ op ∈ ops.toList, LiteralOperation op :=
    fun op member => (profile.runtimeOperations result).2.1 op (Array.mem_toList_iff.mp member)
  obtain ⟨hosts, resolved⟩ := resolveLiteralImports ops.toList typed 0 0
  have prefixEq : (ops.mapIdx runtimeImport).toList =
      ops.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
    apply List.ext_getElem <;> simp [List.getElem_zipIdx]
  have imports : (profile.symbolic result).imports.toList =
      (ops.mapIdx runtimeImport).toList ++ [additionImport] := by
    exact Array.toList_append
  refine ⟨⟨hosts⟩, ?_⟩
  simp only [resolveHosts, profile.validated result compatible, imports, prefixEq, resolved,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Every independently described canonical Nat-fragment program passes
production admission, lowering, symbolic validation, and Talos adaptation. -/
theorem natFragmentCompilerAcceptance
    {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    (source : SourceProgram program entryName) (canonical : CanonicalTObjectProgram program) :
    program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧
    cachedDeclarationNames program = #[] ∧
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts := by
  obtain ⟨profile⟩ := entryProfile source canonical
  obtain ⟨result, compatible, lowered⟩ := profile.lowered
  obtain ⟨target, body, adapted, _, _⟩ := profile.adapted result compatible
  obtain ⟨hosts, resolved⟩ := profile.resolved result compatible
  exact ⟨profile.namesUnique, profile.hygienic, profile.wasmSupported source, profile.cacheEmpty,
    _, target, hosts, lowered, profile.validated result compatible, adapted, resolved⟩

end FirBlueprint.Targets.NatFragment
