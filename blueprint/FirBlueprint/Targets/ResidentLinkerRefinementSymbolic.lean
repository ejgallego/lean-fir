import FirBlueprint.Targets.ResidentLinkerRefinementPass

open Lean Lean.Compiler Fir.Wasm
open FirBlueprint.Contracts.NatFragment
open private firstDuplicateIndexed? hashSetOfArray insertDeclarationCall
  validateModuleShapeWithIndex validateLazyCacheInitializers validateFunctionWithIndex from Fir.Wasm.Validate
open private noDuplicate bindingsNodup EntryProfile.bindingRows coversBody EntryProfile.checkLocal
  from FirBlueprint.Targets.NatFragmentAcceptance

namespace FirBlueprint.Targets.NatFragment.Resident

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
variable {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope} {code : LCNF.Code .impure}

abbrev user (p : EntryProfile program entryName) (k : AbiKind) :=
  rewriteUser (p.symbolicFunction k)

abbrev linked (p : EntryProfile program entryName) (k : AbiKind) :=
  link (p.symbolic k)

theorem functionRows (p : EntryProfile program entryName) (k : AbiKind) :
    (linked p k).functions = #[user p k, addHelper] := by simp [linked, link, symbolicModule, user]

private theorem addSignature (p : EntryProfile program entryName) (k : AbiKind) :
    (natAddValidatorContext (linked p k) (user p k)).callSignature? (.declaration ``Nat.add) =
      some additionImport.signature := by
  simp only [natAddValidatorContext, CheckContext.callSignature?, Module.checkIndex,
    CheckIndex.callSignature?, functionRows, show (linked p k).imports = #[] from rfl,
    ← Array.foldl_toList, List.foldl_cons, List.foldl_nil,
    show (user p k).name = entryName from rfl, show addHelper.name = ``Nat.add from rfl]
  simp [insertDeclarationCall, p.distinct, Std.HashMap.get?_eq_getElem?]
  change { params := Array.map Prod.snd (#[(⟨`a⟩, .tobject), (⟨`b⟩, .tobject)] : Array (FVarId × AbiKind)),
           results := #[.tobject] : Signature } = additionImport.signature
  cbv

private theorem noLabelsBody (valid : SourceCode borrowed produced code) :
    collectLabels ((symbolicBody code).map replaceLiteral) = [] := by
  induction valid with
  | ret => simp [symbolicBody, replaceLiteral, collectLabels_eq_flatMap, collectLabelsInstruction]
  | literal value _ _ ih => simpa [symbolicBody, value, replaceLiteral, collectLabels_eq_flatMap,
      collectLabelsInstruction] using ih
  | add value _ _ _ _ ih => simpa [symbolicBody, value, replaceLiteral, collectLabels_eq_flatMap,
      collectLabelsInstruction] using ih

private theorem checkInstruction_i32Const (ctx : CheckContext) (n : UInt32) :
    checkInstruction ctx (some []) (.i32Const .tobject n) =
      .ok { fallthrough := some [.tobject] } := by simp [checkInstruction]; rfl

private theorem checkBody (valid : SourceCode borrowed produced code)
    (context : CheckContext) (result : AbiKind)
    (returns : context.function.results = #[result])
    (compatible : AbiKind.tobject.leanCompatible result = true)
    (locals : ∀ id, id.name ∈ (borrowed ++ produced) ++ localNames code →
      context.localKind? id = some .tobject)
    (addition : context.callSignature? (.declaration ``Nat.add) = some additionImport.signature) :
    checkInstructions context (some []) ((symbolicBody code).map replaceLiteral) =
      .ok { fallthrough := none, branches := [] } := by
  induction valid with
  | @ret produced id owned =>
    have localKind := locals id (by simp [localNames, owned])
    simp [replaceLiteral, symbolicBody, checkInstructions_cons, symbolicValidatorLocalGet, localKind,
      symbolicValidatorReturn, returns, stackMatches, compatible, checkInstructions_nil,
      Bind.bind, Except.bind, pure, Except.pure]
  | @literal produced decl tail natural value fresh next ih =>
    have localKind := locals decl.fvarId (by simp [localNames])
    have rest := ih
      (fun id member => locals id (by simpa [localNames, List.mem_append, or_assoc, or_left_comm] using member))
    simp [replaceLiteral, symbolicBody, value, checkInstructions_cons, checkInstruction_i32Const,
      symbolicValidatorLocalSet, localKind, Option.mapM, popKinds, stackMatches, AbiKind.leanCompatible, AbiKind.refines, rest, Bind.bind, Except.bind, pure, Except.pure]
  | @add produced decl tail left right value leftScoped rightScoped fresh next ih =>
    have leftKind := locals left (List.mem_append_left _ leftScoped)
    have rightKind := locals right (List.mem_append_left _ rightScoped)
    have localKind := locals decl.fvarId (by simp [localNames])
    have rest := ih
      (fun id member => locals id (by simpa [localNames, List.mem_append, or_assoc, or_left_comm] using member))
    simp [replaceLiteral, symbolicBody, value, checkInstructions_cons, symbolicValidatorLocalGet, leftKind,
      rightKind, symbolicValidatorCall, addition, additionImport, symbolicValidatorLocalSet,
      localKind, Option.mapM, popKinds, stackMatches, AbiKind.leanCompatible, AbiKind.refines, rest, Bind.bind, Except.bind,
      pure, Except.pure]

private theorem validateUser (profile : EntryProfile program entryName)
    (result : AbiKind) (compatible : AbiKind.tobject.leanCompatible result = true) :
    Fir.Wasm.validateFunction (linked profile result) (user profile result) = .ok () := by
  have unique := noDuplicate _ (show ((profile.bindings.toArray.map Prod.fst).toList).Nodup from
    by simpa using bindingsNodup profile)
  have body := checkBody profile.sourceCode
    (natAddValidatorContext (linked profile result) (user profile result))
    result rfl compatible (fun id member => EntryProfile.checkLocal profile result id (coversBody profile _ member))
    (addSignature profile result)
  have noLabels : firstDuplicateIndexed? ((collectLabels (user profile result).body).toArray) =
      none := by
    change firstDuplicateIndexed? (collectLabels ((symbolicBody profile.code).map replaceLiteral)).toArray = _
    rw [noLabelsBody profile.sourceCode]
    rfl
  have uniqueRows : firstDuplicateIndexed? (((user profile result).params ++
      (user profile result).locals).map (·.fst)) = none := by
    change firstDuplicateIndexed? (((profile.symbolicFunction result).params ++
      (profile.symbolicFunction result).locals).map (·.fst)) = none
    rw [EntryProfile.bindingRows]
    exact unique
  unfold Fir.Wasm.validateFunction validateFunctionWithIndex
  simp only [uniqueRows, noLabels]
  change ((do
    let flow ← checkInstructions
      (natAddValidatorContext (linked profile result) (user profile result))
      (some []) ((symbolicBody profile.code).map replaceLiteral)
    if let some label := flow.branches.head? then
      throw (.escapingBranch entryName label)
    if let some actual := flow.fallthrough then
      unless stackMatches actual [result] do
        throw (.stackMismatch entryName [result] actual)) : Except SymbolicError Unit) = .ok ()
  rw [body]
  rfl


open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

private theorem collectsNone (valid : SourceCode borrowed produced code)
    (s : Array RuntimeOp × Std.HashSet RuntimeOp) :
    ((symbolicBody code).map replaceLiteral).foldl collectInstruction s = s := by
  induction valid with
  | ret => simp [symbolicBody, replaceLiteral, collectInstruction]
  | literal value _ _ ih => simpa [symbolicBody, value, replaceLiteral, collectInstruction] using ih
  | add value _ _ _ _ ih => simpa [symbolicBody, value, replaceLiteral, collectInstruction] using ih

private theorem validShape (p : EntryProfile program entryName) (k : AbiKind) :
    validateModuleShape (linked p k) = .ok () := by
  have ops : collectRuntimeOps (linked p k).functions = #[] := by
    rw [functionRows]
    simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil]
    change (addHelper.body.foldl collectInstruction
      (((symbolicBody p.code).map replaceLiteral).foldl collectInstruction
        (#[], Std.HashSet.emptyWithCapacity 2))).1 = _
    rw [collectsNone p.sourceCode, helperCollectsNone]
  have names : (linked p k).functions.map (·.name) = #[entryName, ``Nat.add] := by
    rw [functionRows]
    simp [user, rewriteUser, EntryProfile.symbolicFunction,
      show addHelper.name = ``Nat.add from rfl]
  have decls := noDuplicate (#[entryName, ``Nat.add] : Array Name) (by simp [p.distinct])
  have single := noDuplicate (#[entryName] : Array Name) (by simp)
  simp only [validateModuleShape, validateModuleShapeWithIndex, names, ops, decls,
    show (linked p k).imports = #[] from rfl, show (linked p k).exports = #[entryName] from rfl,
    show (linked p k).runtimeOperations = #[] from rfl, single]
  have noDupEmpty {α : Type} [BEq α] [Hashable α] : firstDuplicateIndexed? (#[] : Array α) = none := rfl
  simp [show (linked p k).closureDispatch = #[] from rfl,
    show (linked p k).closureDescriptors = #[] from rfl, show (linked p k).memory = none from rfl,
    show (linked p k).initializers = #[] from rfl, show (linked p k).globals = #[] from rfl,
    show (linked p k).dataSegments = #[] from rfl, validateOperations, validateImportPrefix, noDupEmpty,
    hashSetOfArray, ← Array.forIn_toList, List.forIn_cons, Bind.bind, Except.bind,
    pure, Pure.pure, Except.pure, decls]
  rfl

theorem validated (p : EntryProfile program entryName) (k : AbiKind)
    (compatible : AbiKind.tobject.leanCompatible k = true) :
    validateModule (linked p k) = .ok () := by
  let m := linked p k
  have cache : validateLazyCacheInitializers m = .ok () := by
    simp [m, link, symbolicModule, validateLazyCacheInitializers,
      Module.lazyCacheInitializersValid, listAllUnique, pure, Except.pure]
  change ((do
    validateModuleShape m
    validateLazyCacheInitializers m
    m.functions.forM (validateFunction m)) : Except SymbolicError Unit) = .ok ()
  rw [validShape, cache, functionRows]
  change (validateFunction m (user p k) >>= fun _ => validateFunction m addHelper >>=
    fun _ => Except.ok ()) = Except.ok ()
  rw [validateUser p k compatible, helperValid]
  rfl

end FirBlueprint.Targets.NatFragment.Resident
