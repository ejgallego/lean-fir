import FirBlueprint.Targets.JoinFragmentAcceptance
import FirBlueprint.Targets.CoreFragmentUniversal

/-! Dynamic preservation for the Tier 3 fragment with object-valued fields. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR.ImpureHygiene (codeBinders paramIds declBinders)
open FirBlueprint.Contracts.CoreFragment FirBlueprint.Contracts.JoinFragment
open FirBlueprint.Targets.CoreFragment (ObjectLocal CoreReads AllObjectFields readInstructions
  compileCoreLiteral compileCoreCtor compileCoreProj compileCoreCall compileCoreReturn compileCoreCaseArm
  coreLocalSlot literalHostStep constructorHostStep objectProjectionHostStep)
open FirBlueprint.Targets.NatFragment (additionImport objectRows)

open private FirBlueprint.Targets.CoreFragment.targetMember
  FirBlueprint.Targets.CoreFragment.lookupObjectRow
  FirBlueprint.Targets.CoreFragment.objectArgRows
  FirBlueprint.Targets.CoreFragment.compileArgsFromRows
  FirBlueprint.Targets.CoreFragment.compileNamedArgs
  FirBlueprint.Targets.CoreFragment.altBindersSublist
  FirBlueprint.Targets.CoreFragment.compilerCaseMode from FirBlueprint.Targets.CoreFragmentLowering
open private FirBlueprint.Targets.CoreFragment.declNameOfLookup from FirBlueprint.Targets.CoreFragmentAcceptance
open private FirBlueprint.Targets.CoreFragment.filterMapM_member
  FirBlueprint.Targets.CoreFragment.adaptRows
  FirBlueprint.Targets.CoreFragment.chooseAlt_ctor from FirBlueprint.Targets.CoreFragmentUniversalLayout
open private FirBlueprint.Targets.JoinFragment.lowerJoinDeclaration
  FirBlueprint.Targets.JoinFragment.CanonicalJoinEnv
  FirBlueprint.Targets.JoinFragment.VisibleJoins
  FirBlueprint.Targets.JoinFragment.VisibleJoins.extend
  FirBlueprint.Targets.JoinFragment.activeParameters
  FirBlueprint.Targets.JoinFragment.compileJoinBody
  FirBlueprint.Targets.JoinFragment.storageAltSublist
  FirBlueprint.Targets.JoinFragment.joinNames
  FirBlueprint.Targets.JoinFragment.parameterABI
  FirBlueprint.Targets.JoinFragment.compileJoinCaseTable
  FirBlueprint.Targets.JoinFragment.joinTargetMember
  FirBlueprint.Targets.JoinFragment.compileJoinArguments
  FirBlueprint.Targets.JoinFragment.transferParameters from FirBlueprint.Targets.JoinFragmentLowering
open private FirBlueprint.Targets.JoinFragment.layoutExports
  FirBlueprint.Targets.JoinFragment.coreNamesNodup
  FirBlueprint.Targets.JoinFragment.noImportForCode
  FirBlueprint.Targets.JoinFragment.importOfExtern
  FirBlueprint.Targets.JoinFragment.importedDecl
  FirBlueprint.Targets.JoinFragment.joinAdaptedFunctions
  FirBlueprint.Targets.JoinFragment.adaptJoinBody from FirBlueprint.Targets.JoinFragmentAcceptance

open private FirBlueprint.Targets.CoreFragment.CoreState
  FirBlueprint.Targets.CoreFragment.CoreFrame
  FirBlueprint.Targets.CoreFragment.CoreFrame.write
  FirBlueprint.Targets.CoreFragment.CoreLocals.read
  FirBlueprint.Targets.CoreFragment.CoreReads.evaluate
  FirBlueprint.Targets.CoreFragment.ObjectWords
  FirBlueprint.Targets.CoreFragment.ObjectWords.objects
  FirBlueprint.Targets.CoreFragment.AllObjectFields.literal
  FirBlueprint.Targets.CoreFragment.AllObjectFields.constructor
  FirBlueprint.Targets.CoreFragment.AllObjectFields.projection
  FirBlueprint.Targets.CoreFragment.AllObjectFields.addition
  FirBlueprint.Targets.CoreFragment.physical
  FirBlueprint.Targets.CoreFragment.clearFailure_eq
  FirBlueprint.Targets.CoreFragment.wpDirectLet
  FirBlueprint.Targets.CoreFragment.CoreState.mk
  FirBlueprint.Targets.CoreFragment.CoreState.related
  FirBlueprint.Targets.CoreFragment.CoreState.objects
  FirBlueprint.Targets.CoreFragment.CoreState.installed
  FirBlueprint.Targets.CoreFragment.CoreState.clear
  FirBlueprint.Targets.CoreFragment.CoreState.budget
  FirBlueprint.Targets.CoreFragment.CoreFrame.mk
  FirBlueprint.Targets.CoreFragment.CoreFrame.state
  FirBlueprint.Targets.CoreFragment.CoreFrame.related
  FirBlueprint.Targets.CoreFragment.CoreFrame.slots
  FirBlueprint.Targets.CoreFragment.CoreFrame.empty from FirBlueprint.Targets.CoreFragmentUniversal
open private FirBlueprint.Targets.CoreFragment.relatedWord
  FirBlueprint.Targets.CoreFragment.wpHostLet FirBlueprint.Targets.CoreFragment.resolvedContracts
  from FirBlueprint.Targets.CoreFragmentPreservation
open private FirBlueprint.Targets.CoreFragment.bindParams_arity from FirBlueprint.Targets.CoreFragmentExecution
open private FirTalos.Concrete.lookup_eq_some_mem FirTalos.Concrete.bindParamPairsFold_eq
  FirTalos.Concrete.findFVar?_append_eq_some_of_getElem?
  from FirTalos.ConcreteReuseCapacityCacheCorrectness

namespace FirBlueprint.Targets.JoinFragment

variable {program : Fir.LeanIR.ImpureProgram} {entry : Name} {symbolic : Fir.Wasm.Module}
variable {target : FirTalos.AdaptedModule}

private theorem lowerFunctions (source : JoinProgram program entry)
    (lowered : lowerSupported program = .ok symbolic) :
    program.decls.filterMapM (lowerDecl program #[]) = .ok symbolic.functions := by
  have lowering : lower program = .ok symbolic := by
    cases checked : validateSupported program <;> cases ran : lower program <;>
      simp_all [lowerSupported, Bind.bind, Except.bind, pure, Except.pure]
  unfold lower lowerWithClosureTargetFilter at lowering
  simp only [joinCacheEmpty source, Option.map_none, ← show
    lowerDecl program #[] = lowerDeclWithClosureCandidates program #[] none from rfl,
    Bind.bind, Except.bind, pure, Except.pure] at lowering
  split at lowering <;> try contradiction
  rename_i fns collected
  split at lowering <;> try contradiction
  split at lowering <;> try contradiction
  cases lowering
  exact collected

private theorem loweredMember (source : JoinProgram program entry)
    (lowered : lowerSupported program = .ok symbolic)
    {decl : LCNF.Decl .impure} {fn : Function}
    (member : decl ∈ program.decls.toList)
    (emitted : lowerDecl program #[] decl = .ok (some fn)) :
    fn ∈ symbolic.functions := by
  have ran := lowerFunctions source lowered
  rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray] at ran
  cases eq : program.decls.toList.filterMapM (lowerDecl program #[]) with
  | error e => simp [eq] at ran
  | ok fns =>
    simp [eq] at ran
    rw [← ran]
    simpa using FirBlueprint.Targets.CoreFragment.filterMapM_member eq member emitted

private theorem functionNamesUnique (source : JoinProgram program entry)
    (profile : JoinModule program symbolic) :
    (symbolic.functions.toList.map (·.name)).Nodup := by
  rw [profile.names]
  exact ((List.filter_sublist ..).map _).nodup (FirBlueprint.Targets.JoinFragment.coreNamesNodup source)

private theorem findFunction_exact (source : JoinProgram program entry)
    (profile : JoinModule program symbolic) {fn : Function} (member : fn ∈ symbolic.functions) :
    ∃ i, symbolic.functions.findIdx? (·.name == fn.name) = some i ∧
      symbolic.functions[i]? = some fn := by
  obtain ⟨index, inBounds, atIndex⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr member)
  have bound : index < symbolic.functions.size := by simpa using inBounds
  have atIndex' : symbolic.functions[index] = fn := atIndex
  have idx : symbolic.functions.findIdx? (·.name == fn.name) = some index := by
    refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨bound, by simp [atIndex'], ?_⟩
    intro j lt
    have inRange : j < symbolic.functions.size := Nat.lt_trans lt bound
    have names := functionNamesUnique source profile
    by_contra same
    have eq : symbolic.functions[j].name = fn.name := by simpa using same
    have sameIndex : j = index := List.nodup_iff_eq_of_getElem_eq.mp names j index
      (by simpa using inRange) (by simpa using bound) (by simpa [atIndex'] using eq)
    exact (Nat.ne_of_lt lt) sameIndex
  exact ⟨index, idx, (Array.getElem?_eq_getElem bound).trans (congrArg some atIndex')⟩

private theorem codeImportAbsent (source : JoinProgram program entry)
    (profile : JoinModule program symbolic) {name : Name} {decl : LCNF.Decl .impure}
    (found : program.findDecl? name = some decl) {body : LCNF.Code .impure}
    (code : decl.value = .code body) :
    findImportTarget? symbolic (.declaration name) = none := by
  have absent := FirBlueprint.Targets.JoinFragment.noImportForCode source profile (FirBlueprint.Targets.CoreFragment.targetMember found) (by simp [isCodeDecl, code])
  rw [FirBlueprint.Targets.CoreFragment.declNameOfLookup found] at absent
  exact Array.findIdx?_eq_none_iff.mpr fun imp mem =>
    Bool.eq_false_iff.mpr (Array.find?_eq_none.mp absent imp mem)

/-- The compiler and adapter equations at one internal declaration, including
the numeric index used for direct calls and for its public export. -/
private structure JoinDeclarationLayout (program : Fir.LeanIR.ImpureProgram)
    (symbolic : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (name : Name) (decl : LCNF.Decl .impure) (code : LCNF.Code .impure)
    (fn : Function) (wasm : Wasm.Function) (index : Nat) : Prop where
  profile : JoinFunction program decl fn
  compiled : compileCode { program, localKinds := functionBindings fn } code = .ok fn.body
  adapted : ∃ body, instructions symbolic fn [] fn.body = .ok body ∧
    wasm.body = body ++ functionTerminal symbolic fn
  params : wasm.params = List.replicate fn.params.size .i32
  locals : wasm.locals = List.replicate fn.locals.size .i32
  results : wasm.results = [.i32]
  called : callIndex? symbolic (.declaration name) = some index
  defined : target.wasmModule.imports[index]? = none
  found : target.wasmModule.funcs[index - target.wasmModule.imports.length]? = some wasm
  exported : target.wasmModule.findExport name.toString = some index

private theorem joinDeclarationLayout (source : JoinProgram program entry)
    (canonical : CanonicalJoinProgram program) (profile : JoinModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic) (adapted : adapt symbolic = .ok target)
    {name : Name} {decl : LCNF.Decl .impure} (found : program.findDecl? name = some decl)
    {code : LCNF.Code .impure} (bodyEq : decl.value = .code code) :
    ∃ fn wasm index, JoinDeclarationLayout program symbolic target name decl code fn wasm index := by
  have member := FirBlueprint.Targets.CoreFragment.targetMember found
  obtain ⟨fn, loweredDecl, fnProfile⟩ :=
    FirBlueprint.Targets.JoinFragment.lowerJoinDeclaration source canonical member bodyEq
  have present := loweredMember source lowered member loweredDecl
  obtain ⟨i, idx, atIndex⟩ := findFunction_exact source profile present
  obtain ⟨row⟩ := LoweredInternalDeclaration.exists_of_lowerDecl bodyEq loweredDecl
  have compiled : compileCode { program, localKinds := functionBindings fn } code = .ok fn.body := by
    have eq := row.bodyCompiled
    change compileCode row.context code = .ok row.symbolicBody at eq
    rw [show row.symbolicBody = fn.body from (congrArg Function.body row.sourceFunctionEq).symm] at eq
    change compileCode { program, localKinds := row.localKinds } code = .ok fn.body at eq
    rwa [show row.localKinds = functionBindings fn from row.localKindsExact] at eq
  have named : fn.name = name := fnProfile.name.trans (FirBlueprint.Targets.CoreFragment.declNameOfLookup found)
  rw [named] at idx
  obtain ⟨fns, adaptedFns, targetEq⟩ := adapt_preserves_module_layout adapted
  obtain ⟨fs, selected, aligned⟩ := FirBlueprint.Targets.JoinFragment.joinAdaptedFunctions source profile
  have sameFns := Except.ok.inj (selected.symm.trans adaptedFns)
  subst fs
  have bound : i < symbolic.functions.toList.length := by
    simpa using (Array.getElem?_eq_some_iff.mp atIndex).choose
  have wasmBound : i < fns.length := by rwa [← aligned.length_eq]
  let wasm := fns[i]
  obtain ⟨tape, success, _⟩ := FirBlueprint.Targets.JoinFragment.adaptJoinBody source profile
    (profile.bodies fn present) [] (by simp)
  have actualFn : FirTalos.function symbolic fn = .ok wasm := by
    have mapAt : ∀ {xs : List Function} {ys : List Wasm.Function} {n : Nat} {f : Function} {g : Wasm.Function},
        xs.mapM (FirTalos.function symbolic) = .ok ys →
        xs[n]? = some f → ys[n]? = some g → FirTalos.function symbolic f = .ok g := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ _ eq; simp at eq
      | cons hd tl ih =>
        intro ys n f g eq atF atG
        cases step : FirTalos.function symbolic hd <;> cases next : tl.mapM (FirTalos.function symbolic) <;>
          simp [List.mapM_cons, step, next, Bind.bind, Except.bind, pure, Except.pure] at eq
        subst ys
        cases n with
        | zero => simpa [Option.some.inj (by simpa using atF : some hd = some f),
            Option.some.inj (by simpa using atG : some _ = some g)] using step
        | succ n => exact ih next (by simpa using atF) (by simpa using atG)
    apply mapAt (n := i) adaptedFns
    · simpa using atIndex
    · exact List.getElem?_eq_getElem wasmBound
  simp [FirTalos.function, success, Bind.bind, Except.bind, pure, Except.pure] at actualFn
  have lane (row : FVarId × AbiKind) (member : row ∈ (fn.params ++ fn.locals).toList) :
      abiKind row.2 = .i32 := by
    have obj := fnProfile.objectLocals row member
    rcases row with ⟨id, kind⟩
    cases kind <;> first | rfl | cases obj
  have params : wasm.params = List.replicate fn.params.size .i32 := by
    rw [← actualFn]
    apply List.map_eq_replicate_iff.mpr
    intro row member
    exact lane row (by simp [Array.toList_append, member])
  have locals : wasm.locals = List.replicate fn.locals.size .i32 := by
    rw [← actualFn]
    apply List.map_eq_replicate_iff.mpr
    intro row member
    exact lane row (by simp [Array.toList_append, member])
  have results : wasm.results = [.i32] := by
    obtain ⟨kind, _, resultEq, object⟩ := fnProfile.result
    have lane : abiKind kind = .i32 := by cases kind <;> first | rfl | cases object
    rw [← actualFn]
    simp [resultEq, lane]
  have body : wasm.body = tape ++ functionTerminal symbolic fn :=
    (congrArg Wasm.Function.body actualFn).symm
  let index := symbolic.imports.size + i
  have lengthImp := adapt_preserves_import_count adapted
  refine ⟨fn, wasm, index, fnProfile, compiled, ⟨tape, success, body⟩,
    params, locals, results, ?_, ?_, ?_, ?_⟩
  · simp [callIndex?, findFunctionTarget?, codeImportAbsent source profile found bodyEq, idx, index]
  · apply List.getElem?_eq_none
    simp [index, lengthImp]
  · rw [lengthImp, show index - symbolic.imports.size = i by simp [index], targetEq]
    exact List.getElem?_eq_getElem wasmBound
  · apply adapt_findExport_of_sourceExport adapted _ idx
    rw [FirBlueprint.Targets.JoinFragment.layoutExports profile]
    exact Array.mem_map.mpr ⟨fn, present, named⟩

private theorem joinAdditionImport (profile : JoinModule program symbolic)
    {hosts : FirTalos.Concrete.ResolvedHosts} (adapted : adapt symbolic = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts symbolic = .ok hosts) {index : Nat}
    (called : callIndex? symbolic (.declaration ``Nat.add) = some index)
    {decl : LCNF.Decl .impure} (found : program.findDecl? ``Nat.add = some decl)
    {data : Lean.ExternAttrData} (external : decl.value = .extern data) :
    ∃ imp, target.wasmModule.imports[index]? = some imp ∧
      hosts.spec.contracts[index]? = some
        (fun s a r => r = (externalFn natAddExternalOperation .tobject).invoke s a) ∧
      imp.params.length = 2 ∧ imp.results.length = 1 := by
  have mem := FirBlueprint.Targets.CoreFragment.targetMember found
  have ext := FirBlueprint.Targets.JoinFragment.importOfExtern profile mem (by simp [isCodeDecl, external])
  let pred := fun row : Fir.Wasm.Import => row.declaration? == some ``Nat.add
  let i := symbolic.imports.findIdx pred
  have hi : symbolic.imports.findIdx? pred = some i :=
    Array.findIdx?_eq_some_of_exists ⟨additionImport, ext, rfl⟩
  have callEq : callIndex? symbolic (.declaration ``Nat.add) = some i := by
    change (symbolic.imports.findIdx? pred <|> findFunctionTarget? symbolic ``Nat.add) = some i
    rw [hi]
    rfl
  have iEq := Option.some.inj (called.symm.trans callEq)
  rw [← iEq] at hi
  obtain ⟨inRange, matching, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
  obtain ⟨rowEq, _, _⟩ := FirBlueprint.Targets.JoinFragment.importedDecl profile
    (Array.getElem_mem inRange) (beq_iff_eq.mp matching)
  have impAt : symbolic.imports[index]? = some additionImport :=
    (Array.getElem?_eq_getElem inRange).trans (congrArg some rowEq)
  obtain ⟨types, kind, host, typesEq, resultEq, _, hostAt, functionEq⟩ :=
    resolveHosts_external_at resolved impAt (show additionImport.key = .external ``Nat.add from rfl)
  have typesMatch : types = (⟨#[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject],
      LCNF.ImpureType.tobject⟩ : ExternalTypes) := (Option.some.inj typesEq).symm
  have kindMatch : kind = .tobject := by simpa [additionImport] using resultEq.symm
  subst types kind
  refine ⟨_, adaptedImport_at adapted impAt, ?_, rfl, rfl⟩
  simp only [FirTalos.Concrete.ResolvedHosts.spec, List.getElem?_map, hostAt, Option.map_some,
    Option.some.injEq]
  change (fun s a r => r = host.function.invoke s a) = _
  rw [functionEq]
  rfl

private def compilerContext (program : Fir.LeanIR.ImpureProgram) (fn : Function)
    (backend : JoinEnv) : Context :=
  { program, localKinds := functionBindings fn, joins := backend }

/-- Source scope and compiler slots at the next code node. -/
private structure JoinPrepared (program : Fir.LeanIR.ImpureProgram) (fn : Function)
    (scope : Scope) (joins backend : JoinEnv) (code : LCNF.Code .impure) : Prop where
  valid : JoinCode program scope joins code
  typed : checkJoinAnnotations code = true
  joinTypes : FirBlueprint.Targets.JoinFragment.CanonicalJoinEnv joins
  visible : FirBlueprint.Targets.JoinFragment.VisibleJoins joins backend
  distinctParameters : ∀ pair ∈ joins, ((paramIds pair.2.params).map (·.name)).Nodup
  unique : (((joins.map Prod.fst) ++ codeBinders code).map (·.name)).Nodup
  covers : ∀ id, id.name ∈ scope.vars ++ FirBlueprint.Targets.JoinFragment.activeParameters joins ++ (storageBinders code).map (·.name) →
    ∃ kind, ObjectLocal (functionBindings fn) (id, kind)

private theorem JoinDeclarationLayout.prepared {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : JoinDeclarationLayout program symbolic target name decl code fn wasm index)
    (source : JoinProgram program entry) (canonical : CanonicalJoinProgram program)
    (found : program.findDecl? name = some decl) (bodyEq : decl.value = .code code) :
    JoinPrepared program fn { vars := (paramIds decl.params).map (·.name) } [] [] code := by
  have member := FirBlueprint.Targets.CoreFragment.targetMember found
  have declaration := source.declarations decl member
  have typed := (canonical decl member).2.2
  have names : (functionBindings fn).map (·.fst.name) =
      (paramIds decl.params).map (·.name) ++ (storageBinders code).map (·.name) := by
    simp [functionBindings, layout.profile.params, objectRows, List.map_map, Function.comp_def,
      show (fn.locals.toList.map (·.fst.name)) = (storageBinders code).map (·.name) by
        simpa [bodyEq] using layout.profile.localNames]
  refine ⟨by simpa [bodyEq] using declaration.2.2, by simpa [bodyEq] using typed,
    by simp [FirBlueprint.Targets.JoinFragment.CanonicalJoinEnv], by simp [FirBlueprint.Targets.JoinFragment.VisibleJoins, Fir.LeanIR.Impure.findJoinPoint?],
    by simp, ?_, ?_⟩
  · have allUnique := declaration.2.1
    simp only [declBinders, bodyEq, List.map_append, List.nodup_append] at allUnique
    exact allUnique.2.1
  · intro id mem
    apply FirBlueprint.Targets.CoreFragment.lookupObjectRow
    · simpa only [functionBindings, Array.toList_append] using layout.profile.objectLocals
    · simpa [names, FirBlueprint.Targets.JoinFragment.activeParameters] using mem

private theorem JoinPrepared.compiles {scope : Scope} {code : LCNF.Code .impure} {fn : Function}
    {joins backend : JoinEnv} (prepared : JoinPrepared program fn scope joins backend code)
    (source : JoinProgram program entry) (canonical : CanonicalJoinProgram program) :
    ∃ body, compileCode (compilerContext program fn backend) code = .ok body ∧
      JoinBody program (functionBindings fn) (fun _ => True) (joins.map Prod.fst) body ∧
      (collectLabels body).Subperm (codeBinders code) :=
  FirBlueprint.Targets.JoinFragment.compileJoinBody source canonical (context := compilerContext program fn backend)
    rfl prepared.valid prepared.typed prepared.joinTypes prepared.visible prepared.unique prepared.covers

private theorem JoinPrepared.read {scope : Scope} {code : LCNF.Code .impure} {fn : Function}
    {joins backend : JoinEnv} (prepared : JoinPrepared program fn scope joins backend code)
    {id : FVarId} (inScope : id.name ∈ scope.vars) :
    ∃ kind, ObjectLocal (functionBindings fn) (id, kind) :=
  prepared.covers id (List.mem_append_left _ (List.mem_append_left _ inScope))

private theorem JoinPrepared.letParts {scope : Scope} {fn : Function} {binder : LCNF.LetDecl .impure}
    {joins backend : JoinEnv} {tail : LCNF.Code .impure}
    (prepared : JoinPrepared program fn scope joins backend (.let binder tail)) :
    CoreLet program scope binder.value ∧ binder.type = LCNF.ImpureType.tobject ∧
    JoinPrepared program fn (scope.bind program binder) joins backend tail := by
  obtain ⟨typed, annotated⟩ := joinAnnotations_let prepared.typed
  cases prepared.valid with
  | letBind val next =>
    refine ⟨val, typed, next, annotated, prepared.joinTypes, prepared.visible, prepared.distinctParameters, ?_, ?_⟩
    · exact (((List.sublist_cons_self binder.fvarId (codeBinders tail)).append_left _).map FVarId.name).nodup
        (by simpa only [codeBinders] using prepared.unique)
    · intro id mem
      exact prepared.covers id (by simpa [Scope.bind, storageBinders, or_comm, or_left_comm] using mem)

private theorem JoinPrepared.caseArms {scope : Scope} {fn : Function} {cases : LCNF.Cases .impure}
    {joins backend : JoinEnv} (prepared : JoinPrepared program fn scope joins backend (.cases cases)) :
    cases.discr.name ∈ scope.vars ∧ CoreCaseTable cases.alts.toList ∧
      ∀ alt ∈ cases.alts.toList, JoinPrepared program fn scope joins backend alt.getCode := by
  obtain ⟨_, annotated⟩ := joinAnnotations_cases prepared.typed
  cases prepared.valid with
  | cases discr table branches =>
    refine ⟨discr, table, fun alt mem =>
      ⟨branches alt mem, annotated alt mem, prepared.joinTypes, prepared.visible, prepared.distinctParameters, ?_, ?_⟩⟩
    · exact (((FirBlueprint.Targets.CoreFragment.altBindersSublist mem).append_left _).map FVarId.name).nodup
        (by simpa only [codeBinders] using prepared.unique)
    · intro id occurs
      apply prepared.covers id
      rw [storageBinders]
      rcases List.mem_append.mp occurs with old | new
      · exact List.mem_append_left _ old
      · exact List.mem_append_right _ (((FirBlueprint.Targets.JoinFragment.storageAltSublist mem).map FVarId.name).subset new)

private theorem JoinPrepared.joinParts {scope : Scope} {fn : Function} {decl : LCNF.FunDecl .impure}
    {joins backend : JoinEnv} {continuation : LCNF.Code .impure}
    (prepared : JoinPrepared program fn scope joins backend (.jp decl continuation)) :
    JoinPrepared program fn (joinBodyScope scope decl) joins ((decl.fvarId, decl) :: backend) decl.value ∧
      JoinPrepared program fn scope ((decl.fvarId, decl) :: joins) ((decl.fvarId, decl) :: backend)
        continuation := by
  obtain ⟨annotation, paramTypes, typedBody, typedNext⟩ := joinAnnotations_join prepared.typed
  obtain ⟨fresh, nextUnique, bodyUnique⟩ := FirBlueprint.Targets.JoinFragment.joinNames prepared.unique
  obtain ⟨bodyVisible, nextVisible⟩ := FirBlueprint.Targets.JoinFragment.VisibleJoins.extend prepared.visible fresh
  cases prepared.valid with
  | join body next =>
    refine ⟨⟨body, typedBody, prepared.joinTypes, bodyVisible, prepared.distinctParameters, bodyUnique, ?_⟩,
      ⟨next, typedNext, ?_, nextVisible, ?_, nextUnique, ?_⟩⟩
    · intro id member
      apply prepared.covers id
      simp only [joinBodyScope, storageBinders, List.map_append, List.mem_append] at member ⊢
      tauto
    · intro pair member
      rcases List.mem_cons.mp member with rfl | old
      · exact ⟨annotation, paramTypes⟩
      · exact prepared.joinTypes pair old
    · intro pair member
      rcases List.mem_cons.mp member with rfl | old
      · have unique := prepared.unique
        simp only [codeBinders, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at unique
        exact unique.2.1.2.1.1
      · exact prepared.distinctParameters pair old
    · intro id member
      apply prepared.covers id
      simp only [FirBlueprint.Targets.JoinFragment.activeParameters, List.flatMap_cons, storageBinders, List.map_append,
        List.mem_append] at member ⊢
      tauto

/-- A let prefix uses the named operands and the same call target and result
local as its symbolic instructions. Successful adaptation resolves the
call index and the numeric destination before exposing the continuation. -/
private theorem joinLetNumeric {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {scope : Scope} {joins backend : JoinEnv} {labels : LabelContext}
    {tape : List Instruction} {body : Wasm.Program} {targetCall : CallTarget}
    {args : List (LCNF.Arg .impure)} {rows : LocalKinds}
    (prepared : JoinPrepared program fn scope joins backend (.let binder tail))
    (source : JoinProgram program entry) (canonical : CanonicalJoinProgram program)
    (argRows : args = rows.map (fun row => .fvar row.1))
    (reads : ∀ row ∈ rows, ObjectLocal (functionBindings fn) row)
    (head : compileLetValue (compilerContext program fn backend) binder =
      .ok (readInstructions rows ++ [.call targetCall]))
    (compiled : compileCode (compilerContext program fn backend) (.let binder tail) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ∃ slots callee dest tailTape tailBody,
      CoreReads fn args slots ∧ callIndex? symbolic targetCall = some callee ∧
      findFVar? (functionBindings fn) binder.fvarId = some dest ∧
      compileCode (compilerContext program fn backend) tail = .ok tailTape ∧
      instructions symbolic fn labels tailTape = .ok tailBody ∧
      body = slots.map Wasm.Instruction.localGet ++ .call callee :: .localSet dest :: tailBody := by
  obtain ⟨tailTape, compiledTail, _⟩ := prepared.letParts.2.2.compiles source canonical
  have same := Except.ok.inj (compiled.symm.trans (compileCode_let head compiledTail))
  have expression : tape = readInstructions rows ++ .call targetCall :: .localSet binder.fvarId :: tailTape := by
    simpa [List.append_assoc] using same
  rw [expression, instructions_append] at adapted
  obtain ⟨slots, linked, numeric⟩ := FirBlueprint.Targets.CoreFragment.adaptRows (symbolic := symbolic) rows labels reads
  rw [numeric] at adapted
  obtain ⟨kind, read⟩ := prepared.covers binder.fvarId (by simp [storageBinders])
  obtain ⟨dest, setSlot⟩ := coreLocalSlot read
  have localSet : instruction symbolic fn labels (.localSet binder.fvarId) = .ok (.localSet dest) :=
    instruction_localSet setSlot
  cases called : callIndex? symbolic targetCall with
  | none => simp [instructions, instruction, called, Bind.bind, Except.bind] at adapted
  | some callee =>
    cases adaptedTail : instructions symbolic fn labels tailTape with
    | error err =>
      simp [instructions, instruction, called, localSet, adaptedTail, Bind.bind, Except.bind,
        pure, Except.pure] at adapted
    | ok tailBody =>
      refine ⟨slots, callee, dest, tailTape, tailBody, argRows ▸ linked, rfl, setSlot, compiledTail,
        adaptedTail, ?_⟩
      simpa [instructions, instruction, called, localSet, adaptedTail, Bind.bind, Except.bind,
        pure, Except.pure] using adapted.symm

private theorem joinConstructorRows {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {scope : Scope} {joins backend : JoinEnv} {info : LCNF.CtorInfo} {args : Array (LCNF.Arg .impure)}
    (prepared : JoinPrepared program fn scope joins backend (.let binder tail)) (eq : binder.value = .ctor info args) :
    ∃ rows : LocalKinds, args.toList = rows.map (fun row => .fvar row.1) ∧
      (∀ row ∈ rows, ObjectLocal (functionBindings fn) row) ∧ ObjectConstructor info args.size ∧
      compileLetValue (compilerContext program fn backend) binder =
        .ok (readInstructions rows ++ [.call (.runtime (.allocCtor info (rows.map Prod.snd).toArray .tobject))]) := by
  obtain ⟨valid, typed, _⟩ := prepared.letParts
  rw [eq] at valid
  cases valid with
  | ctor layout operands =>
    obtain ⟨rows, argRows, reads⟩ := FirBlueprint.Targets.CoreFragment.objectArgRows operands
      (fun _ mem => prepared.read mem)
    exact ⟨rows, argRows, reads, layout, compileCoreCtor typed eq layout
      (FirBlueprint.Targets.CoreFragment.compileArgsFromRows argRows reads)⟩

private theorem joinCallRows {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {scope : Scope} {joins backend : JoinEnv} {name : Name} {args : Array (LCNF.Arg .impure)}
    (prepared : JoinPrepared program fn scope joins backend (.let binder tail)) (source : JoinProgram program entry)
    (canonical : CanonicalJoinProgram program) (eq : binder.value = .fap name args)
    {decl : LCNF.Decl .impure} (found : program.findDecl? name = some decl) :
    ∃ rows : LocalKinds, args.toList = rows.map (fun row => .fvar row.1) ∧
      (∀ row ∈ rows, ObjectLocal (functionBindings fn) row) ∧
      compileLetValue (compilerContext program fn backend) binder =
        .ok (readInstructions rows ++ [.call (.declaration name)]) := by
  obtain ⟨valid, typed, _⟩ := prepared.letParts
  rw [eq] at valid
  cases valid with
  | call call operands =>
    have arity : 0 < args.size ∧ args.size = decl.params.size := by simpa [CoreCall, found] using call
    obtain ⟨rows, argRows, reads⟩ := FirBlueprint.Targets.CoreFragment.objectArgRows operands
      (fun _ mem => prepared.read mem)
    have abi := FirBlueprint.Targets.JoinFragment.parameterABI source canonical
      (FirBlueprint.Targets.CoreFragment.targetMember found)
    exact ⟨rows, argRows, reads, compileCoreCall typed eq found arity.1
      (FirBlueprint.Targets.CoreFragment.compileNamedArgs abi argRows reads arity.2)⟩

/-- The selected numeric case path, ending at the exact adapted arm. -/
private inductive JoinCasePath (program : Fir.LeanIR.ImpureProgram) (symbolic : Fir.Wasm.Module)
    (fn : Function) (backend : JoinEnv) (id : FVarId) (tag : Nat) (arm : LCNF.Code .impure) :
    LabelContext → Wasm.Program → Prop where
  | arm {labels tape body}
      (compiled : compileCode (compilerContext program fn backend) arm = .ok tape)
      (adapted : instructions symbolic fn labels tape = .ok body) :
      JoinCasePath program symbolic fn backend id tag arm labels body
  | test {labels slot callee expected yes no}
      (read : findFVar? (functionBindings fn) id = some slot)
      (called : callIndex? symbolic (.runtime .getTag) = some callee)
      (fits : expected < UInt64.size)
      (next : JoinCasePath program symbolic fn backend id tag arm (none :: labels)
        (if tag = expected then yes else no)) :
      JoinCasePath program symbolic fn backend id tag arm labels
        [.localGet slot, .call callee, .constI64 (UInt64.ofNat expected), .eqI64, .iff 0 0 yes no]

private theorem joinCaseNumeric {fn : Function} {scope : Scope} {joins backend : JoinEnv} {cases : LCNF.Cases .impure}
    {arm : LCNF.Code .impure} {tag : Nat} {labels : LabelContext}
    {tape : List Instruction} {body : Wasm.Program}
    (prepared : JoinPrepared program fn scope joins backend (.cases cases))
    (source : JoinProgram program entry) (canonical : CanonicalJoinProgram program)
    (chosen : chooseAlt tag cases.alts.toList = some arm)
    (compiled : compileCode (compilerContext program fn backend) (.cases cases) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    JoinPrepared program fn scope joins backend arm ∧
      JoinCasePath program symbolic fn backend cases.discr tag arm labels body := by
  obtain ⟨discr, table, branches⟩ := prepared.caseArms
  obtain ⟨kind, read⟩ := prepared.read discr
  let context := compilerContext program fn backend
  have compileArms (alts : List (LCNF.Alt .impure))
      (ready : ∀ alt ∈ alts, JoinPrepared program fn scope joins backend alt.getCode) :
      ∀ alt ∈ alts, ∃ code, compileCode context alt.getCode = .ok code ∧
        JoinBody program (functionBindings fn) (fun _ => True) (joins.map Prod.fst) code ∧
        (collectLabels code).Subperm (codeBinders alt.getCode) :=
    fun alt mem => (ready alt mem).compiles source canonical
  obtain ⟨fallback, code, fallbackEq, chainEq, _⟩ :=
    FirBlueprint.Targets.JoinFragment.compileJoinCaseTable (context := context) read table
      (compileArms _ branches)
  have actual := Except.ok.inj (compiled.symm.trans (compileCode_cases fallbackEq chainEq))
  subst tape
  suffices path : ∀ (alts : List (LCNF.Alt .impure)), CoreCaseTable alts →
      (∀ alt ∈ alts, JoinPrepared program fn scope joins backend alt.getCode) →
      ∀ {fallback code : List Instruction} {labels : LabelContext} {body : Wasm.Program},
      compileCaseFallback context alts = .ok fallback →
      compileCaseChain context cases.discr alts fallback = .ok code →
      instructions symbolic fn labels code = .ok body →
      chooseAlt tag alts = some arm →
      JoinPrepared program fn scope joins backend arm ∧ JoinCasePath program symbolic fn backend cases.discr tag arm labels body by
    exact path _ table branches fallbackEq chainEq adapted chosen
  clear fallbackEq chainEq adapted chosen compiled
  intro alts table ready fallback code labels body fallbackEq chainEq adapted chosen
  induction alts generalizing labels code body fallback with
  | nil => simp [chooseAlt, findCtorAlt, findDefaultAlt] at chosen
  | cons alt rest ih =>
    have head := ready alt (by simp)
    cases alt with
    | default defaultArm =>
      simp only [CoreCaseTable] at table
      subst rest
      have selection : defaultArm = arm := Option.some.inj chosen
      subst defaultArm
      have result : code = fallback := by
        simpa [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure]
          using chainEq.symm
      subst code
      exact ⟨head, .arm (by
        simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt, LCNF.Alt.getCode]
          using fallbackEq) adapted⟩
    | ctorAlt info armCode =>
      obtain ⟨fits, tailTable⟩ := table
      have restReady : ∀ alt ∈ rest, JoinPrepared program fn scope joins backend alt.getCode :=
        fun other mem => ready other (List.mem_cons_of_mem _ mem)
      have restFallback : compileCaseFallback context rest = .ok fallback := by
        simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt] using fallbackEq
      obtain ⟨newFallback, noTape, newFallbackEq, noChain, _⟩ :=
        FirBlueprint.Targets.JoinFragment.compileJoinCaseTable (context := context) read tailTable
          (compileArms rest restReady)
      have sameFallback := Except.ok.inj (newFallbackEq.symm.trans restFallback)
      subst newFallback
      obtain ⟨yesTape, yesCode, _⟩ := head.compiles source canonical
      have expectedCode := compileCoreCaseArm (FirBlueprint.Targets.CoreFragment.compilerCaseMode
        (context := context) read) fits yesCode noChain
      have expression := Except.ok.inj (chainEq.symm.trans expectedCode)
      subst code
      obtain ⟨slot, indexed⟩ := coreLocalSlot read
      have get : instruction symbolic fn labels (.localGet cases.discr) = .ok (.localGet slot) :=
        instruction_localGet indexed
      cases called : callIndex? symbolic (.runtime .getTag) with
      | none => simp [instructions, get, instruction, called, Bind.bind, Except.bind] at adapted
      | some callee =>
        cases yesAdapted : instructions symbolic fn (none :: labels) yesTape <;>
          cases noAdapted : instructions symbolic fn (none :: labels) noTape <;>
          simp [instructions, get, instruction, called, yesAdapted, noAdapted,
            Bind.bind, Except.bind, pure, Except.pure] at adapted
        rename_i yes no
        subst body
        rw [FirBlueprint.Targets.CoreFragment.chooseAlt_ctor] at chosen
        by_cases hit : tag = info.cidx
        · rw [ite_eq_left hit] at chosen
          have selected := Option.some.inj chosen
          subst armCode
          refine ⟨head, .test indexed called fits ?_⟩
          rw [ite_eq_left hit]
          exact .arm yesCode yesAdapted
        · rw [ite_eq_right hit] at chosen
          obtain ⟨armReady, path⟩ := ih tailTable restReady restFallback noChain noAdapted chosen
          refine ⟨armReady, .test indexed called fits ?_⟩
          rwa [ite_eq_right hit]
    | alt _ _ _ impossible => nomatch impossible

private abbrev CoreState := FirBlueprint.Targets.CoreFragment.CoreState
private abbrev CoreFrame := FirBlueprint.Targets.CoreFragment.CoreFrame
private abbrev ObjectWords := FirBlueprint.Targets.CoreFragment.ObjectWords
private abbrev physical := FirBlueprint.Targets.CoreFragment.physical

/-- A body returns from the declaration or transfers to an enclosing join
with the environment after its parameter assignments. -/
inductive JoinOutcome where
  | returned (value : Value)
  | transfer (label : FVarId) (env : Env)

/-- A finite successful source derivation and its exact allocation charge.
Calls start with an empty join environment. Join entry catches its own
transfer and propagates returns and transfers to enclosing joins. -/
inductive JoinExecutionBudget (program : Fir.LeanIR.ImpureProgram) :
    JoinEnv → RuntimeState → Env → LCNF.Code .impure → RuntimeState → JoinOutcome → Nat → Prop where
  | ret {id : FVarId} (found : lookup env id = some value) :
      JoinExecutionBudget program joins runtime env (.return id) runtime (.returned value) 0
  | literal (source : decl.value = .lit (.nat n))
      (next : JoinExecutionBudget program joins (literal runtime (.nat n)).1
        (bind env decl.fvarId (literal runtime (.nat n)).2) tail final outcome bytes) :
      JoinExecutionBudget program joins runtime env (.let decl tail) final outcome
        (naturalAllocationBytes n + bytes)
  | ctor (source : decl.value = .ctor info args)
      (operands : evalArgs env args = .ok fields)
      (allocated : allocCtor runtime info fields = .ok (middle, value))
      (next : JoinExecutionBudget program joins middle (bind env decl.fvarId value)
        tail final outcome bytes) :
      JoinExecutionBudget program joins runtime env (.let decl tail) final outcome
        (constructorAllocationBytes info + bytes)
  | proj {id : FVarId} (source : decl.value = .oproj index id)
      (found : lookup env id = some object)
      (projected : getObjectField runtime object index = .ok value)
      (next : JoinExecutionBudget program joins runtime (bind env decl.fvarId value)
        tail final outcome bytes) :
      JoinExecutionBudget program joins runtime env (.let decl tail) final outcome bytes
  | caseOf (selected : SourceCaseResult runtime env cases arm)
      (next : JoinExecutionBudget program joins runtime env arm final outcome bytes) :
      JoinExecutionBudget program joins runtime env (.cases cases) final outcome bytes
  | call {target : LCNF.Decl .impure} (source : decl.value = .fap name args)
      (operands : evalArgs env args = .ok values)
      (found : program.findDecl? name = some target)
      (code : target.value = .code body)
      (nonempty : 0 < target.params.size)
      (bound : bindParams target.params values = .ok calleeEnv)
      (callee : JoinExecutionBudget program [] runtime calleeEnv body middle (.returned value) calleeBytes)
      (next : JoinExecutionBudget program joins middle (bind env decl.fvarId value)
        tail final outcome bytes) :
      JoinExecutionBudget program joins runtime env (.let decl tail) final outcome (calleeBytes + bytes)
  | add {target : LCNF.Decl .impure} (source : decl.value = .fap ``Nat.add args)
      (operands : evalArgs env args = .ok #[leftValue, rightValue])
      (found : program.findDecl? ``Nat.add = some target)
      (external : target.value = .extern metadata)
      (bound : bindParams target.params #[leftValue, rightValue] = .ok calleeEnv)
      (leftArg : NatArgument runtime leftValue left)
      (rightArg : NatArgument runtime rightValue right)
      (next : JoinExecutionBudget program joins
        (NatFragment.additionRuntime runtime leftValue rightValue (left + right))
        (bind env decl.fvarId (literal runtime (.nat (left + right))).2)
        tail final outcome bytes) :
      JoinExecutionBudget program joins runtime env (.let decl tail) final outcome
        (naturalAllocationBytes (left + right) + bytes)
  | jump (target : Fir.LeanIR.Impure.findJoinPoint? joins label = some decl)
      (operands : evalArgs env args = .ok values)
      (bound : bindParamsOver env decl.params values = .ok destEnv) :
      JoinExecutionBudget program joins runtime env (.jmp label args) runtime (.transfer label destEnv) 0
  | pass (entry : JoinExecutionBudget program ((decl.fvarId, decl) :: joins)
      runtime env continuation final outcome bytes)
      (outward : ∀ destEnv, outcome ≠ .transfer decl.fvarId destEnv) :
      JoinExecutionBudget program joins runtime env (.jp decl continuation) final outcome bytes
  | catch (entry : JoinExecutionBudget program ((decl.fvarId, decl) :: joins)
      runtime env continuation middle (.transfer decl.fvarId destEnv) entryBytes)
      (body : JoinExecutionBudget program joins middle destEnv decl.value final outcome bodyBytes) :
      JoinExecutionBudget program joins runtime env (.jp decl continuation) final outcome (entryBytes + bodyBytes)

private inductive JoinControl (fn : Function) (labels : LabelContext) (final : RuntimeState)
    (witness : RefinementWitness) (reserve : Nat) :
    JoinOutcome → Wasm.Continuation Host → Prop where
  | returned {after : Wasm.Store Host} {word : Word32} {value : Value}
      (state : CoreState final after witness reserve)
      (result : ValueRel witness .tobject (.word32 word) value) :
      JoinControl fn labels final witness reserve (.returned value) (.Return after [physical word])
  | transfer {label : FVarId} {env : Env} {index : Nat} {after : Wasm.Store Host} {locals : Wasm.Locals}
      (depth : FirTalos.findLabel? labels label = some index)
      (frame : CoreFrame fn final after witness reserve env locals) :
      JoinControl fn labels final witness reserve (.transfer label env) (.Break index after locals)

private def JoinRun (module : Wasm.Module) (hosts : FirTalos.Concrete.ResolvedHosts) (fn : Function) (labels : LabelContext)
    (code : Wasm.Program) (initial : Wasm.Store Host) (locals : Wasm.Locals) (witness : RefinementWitness)
    (final : RuntimeState) (outcome : JoinOutcome) (reserve : Nat) : Prop :=
  ∃ nextWitness control, witness.Extends nextWitness ∧
    JoinControl fn labels final nextWitness reserve outcome control ∧
    Wasm.wp module code (· = control) initial locals hosts.env

private theorem emptyFrameStack (locals : Wasm.Locals) (empty : locals.values = []) :
    { locals with values := [] } = locals := by
  cases locals
  cases empty
  rfl

private theorem joinEntryFrame {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : JoinDeclarationLayout program symbolic target name decl code fn wasm index)
    {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {bytes : Nat} {args : Array Value} {words : List Word32} {env : Env}
    (state : CoreState runtime initial witness bytes)
    (bound : bindParams decl.params args = .ok env)
    (related : ObjectWords witness words args.toList) :
    CoreFrame fn runtime initial witness bytes env (wasm.toLocals (words.map physical)) := by
  have arity := FirBlueprint.Targets.CoreFragment.bindParams_arity bound
  have wordsSize : words.length = args.size := by simpa using related.length_eq
  have paramsSize : fn.params.size = decl.params.size := by simp [layout.profile.params, objectRows, paramIds]
  have envEq : env = ((decl.params.toList.zip args.toList).map
      (fun pair => (pair.fst.fvarId, pair.snd))).reverse := by
    simp only [bindParams, arity, beq_self_eq_true, ↓reduceIte,
      FirTalos.Concrete.bindParamPairsFold_eq, List.append_nil, Except.ok.injEq] at bound
    exact bound.symm
  refine FirBlueprint.Targets.CoreFragment.CoreFrame.mk state ?_
    (by simp [Wasm.Function.toLocals, functionBindings, layout.locals, paramsSize, wordsSize, arity]) rfl
  intro id value found
  rw [envEq] at found
  obtain ⟨candidate, mem, named⟩ := FirTalos.Concrete.lookup_eq_some_mem found
  rw [List.mem_reverse] at mem
  obtain ⟨i, inBounds, atRow⟩ := List.mem_iff_getElem.mp mem
  have zipBound : i < min decl.params.toList.length args.toList.length := by
    simpa only [List.length_map, List.length_zip] using inBounds
  have paramBound := Nat.lt_of_lt_of_le zipBound (Nat.min_le_left ..)
  have semanticBound := Nat.lt_of_lt_of_le zipBound (Nat.min_le_right ..)
  have wordBound : i < words.length := by simpa [wordsSize] using semanticBound
  rw [List.getElem_map, List.getElem_zip] at atRow
  have candidateEq : decl.params.toList[i].fvarId = candidate := congrArg Prod.fst atRow
  have valueEq : args.toList[i] = value := congrArg Prod.snd atRow
  have bindingBound : i < fn.params.toList.length := by simpa [paramsSize] using paramBound
  have binding : fn.params.toList[i]? = some (candidate, .tobject) := by
    rw [List.getElem?_eq_getElem bindingBound]
    simpa [layout.profile.params, objectRows, paramIds] using congrArg (fun id => (id, AbiKind.tobject)) candidateEq
  have unique : (fn.params.toList.map (·.fst.name)).Nodup := by
    simpa [Array.toList_append] using (List.nodup_append.mp
      (by simpa [Array.toList_append, List.map_append] using layout.profile.distinctLocals :
        ((fn.params.toList.map (·.fst.name)) ++ fn.locals.toList.map (·.fst.name)).Nodup)).1
  refine ⟨i, words[i], FirTalos.Concrete.findFVar?_append_eq_some_of_getElem? unique binding named, ?_, ?_⟩
  · simp [Wasm.Function.toLocals, Wasm.Locals.get, wordBound]
  · rw [← valueEq]
    exact related.get wordBound semanticBound

private theorem joinFunctionReturns {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : JoinDeclarationLayout program symbolic target name decl code fn wasm index)
    {env : Wasm.HostEnv Host} {initial final : Wasm.Store Host}
    {args : List Wasm.Value} {result : Wasm.Value}
    (arity : args.length = decl.params.size)
    (body : Wasm.wp target.wasmModule wasm.body (ExactReturnControlPost final result)
      initial (wasm.toLocals args) env) :
    Wasm.TerminatesWith env target.wasmModule index initial args.reverse
      (ExactReturnPost final result []) := by
  have arityEq : wasm.numParams = args.reverse.length := by
    simp [Wasm.Function.numParams, layout.params, layout.profile.params, objectRows, paramIds, arity]
  apply terminatesWith_of_wp_body_at layout.defined layout.found
  rw [arityEq, List.take_length, List.reverse_reverse]
  apply Wasm.wp.conseq _ body
  intro continuation returned
  change continuation = .Return final [result] at returned
  subst continuation
  simp [FunctionBodyPost, layout.results, ExactReturnPost, arityEq]

private theorem joinHostLet {module : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    {fn : Function} {runtime middle final : RuntimeState}
    {initial after : Wasm.Store Host} {witness nextWitness : RefinementWitness}
    {bytes pending reserve dest index : Nat} {env : Env} {locals : Wasm.Locals}
    {id : FVarId} {boundValue : Value} {outcome : JoinOutcome} {labels : LabelContext} {word : Word32} {words : List Word32}
    {slots : List Nat} {rest : Wasm.Program} {imp : Wasm.ImportDecl}
    {step : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    (satisfies : hosts.env.Satisfies module hosts.spec)
    (frame : CoreFrame fn runtime initial witness bytes env locals)
    (storedAt : findFVar? (functionBindings fn) id = some dest)
    (extension : witness.Extends nextWitness)
    (state : CoreState middle after nextWitness pending)
    (represented : ValueRel nextWitness .tobject (.word32 word) boundValue)
    (imported : module.imports[index]? = some imp)
    (contract : hosts.spec.contracts[index]? = some (fun s a r => r = step s a))
    (paramCount : imp.params.length = words.length) (resultCount : imp.results.length = 1)
    (loaded : List.Forall₂ (fun i v => locals.get i = some v) slots (words.map physical))
    (invoked : step initial (words.map physical) = .Return [physical word] after)
    (next : ∀ updated, CoreFrame fn middle after nextWitness pending (bind env id boundValue) updated →
      JoinRun module hosts fn labels rest after updated nextWitness final outcome reserve) :
    JoinRun module hosts fn labels (slots.map Wasm.Instruction.localGet ++ .call index :: .localSet dest :: rest)
      initial locals witness final outcome reserve := by
  obtain ⟨updated, stored, nextFrame⟩ := FirBlueprint.Targets.CoreFragment.CoreFrame.write frame storedAt extension state represented
  obtain ⟨lastWitness, control, growth, output, continued⟩ := next updated nextFrame
  exact ⟨lastWitness, control, extension.trans growth, output,
    FirBlueprint.Targets.CoreFragment.wpHostLet imported satisfies contract
      (by simpa using paramCount) resultCount loaded
      (FirBlueprint.Targets.CoreFragment.CoreFrame.empty frame)
      (FirBlueprint.Targets.CoreFragment.CoreFrame.empty nextFrame) invoked stored continued⟩


private theorem joinIntroductionNumeric {fn : Function} {scope : Scope} {joins backend : JoinEnv}
    {decl : LCNF.FunDecl .impure} {continuation : LCNF.Code .impure} {labels : LabelContext}
    {tape : List Instruction} {body : Wasm.Program}
    (prepared : JoinPrepared program fn scope joins backend (.jp decl continuation))
    (source : JoinProgram program entry) (canonical : CanonicalJoinProgram program)
    (compiled : compileCode (compilerContext program fn backend) (.jp decl continuation) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ∃ entryTape bodyTape numericEntry numericBody,
      compileCode (compilerContext program fn ((decl.fvarId, decl) :: backend)) continuation = .ok entryTape ∧
      compileCode (compilerContext program fn ((decl.fvarId, decl) :: backend)) decl.value = .ok bodyTape ∧
      instructions symbolic fn (some decl.fvarId :: labels) entryTape = .ok numericEntry ∧
      instructions symbolic fn labels bodyTape = .ok numericBody ∧
      body = .block 0 0 numericEntry :: numericBody := by
  obtain ⟨entryTape, compiledEntry, _⟩ := prepared.joinParts.2.compiles source canonical
  obtain ⟨bodyTape, compiledBody, _⟩ := prepared.joinParts.1.compiles source canonical
  have equation := compileJoinIntroduction (context := compilerContext program fn backend)
    compiledEntry compiledBody
  have same := Except.ok.inj (compiled.symm.trans equation)
  rw [same] at adapted
  cases inside : instructions symbolic fn (some decl.fvarId :: labels) entryTape <;>
    cases after : instructions symbolic fn labels bodyTape <;>
    simp [instructions, instruction, inside, after, Bind.bind, Except.bind, pure, Except.pure] at adapted
  exact ⟨entryTape, bodyTape, _, _, compiledEntry, compiledBody, inside, after, adapted.symm⟩

private theorem joinCaseRun {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Function} {id : FVarId}
    {tag : Nat} {arm : LCNF.Code .impure} {labels : LabelContext} {body suffix : Wasm.Program}
    {backend : JoinEnv}
    (path : JoinCasePath program symbolic fn backend id tag arm labels body)
    (aligned : ConcreteRuntimeCallsAligned symbolic target hosts)
    (satisfies : hosts.env.Satisfies target.wasmModule hosts.spec)
    {runtime final : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {env : Env} {locals : Wasm.Locals} {bytes reserve : Nat} {outcome : JoinOutcome} {discr : Value}
    (frame : CoreFrame fn runtime initial witness bytes env locals)
    (found : lookup env id = some discr)
    (tagged : getTag runtime discr = .ok tag)
    (onArm : ∀ {labels tape code} (suffix : Wasm.Program),
      compileCode (compilerContext program fn backend) arm = .ok tape →
      instructions symbolic fn labels tape = .ok code →
      JoinRun target.wasmModule hosts fn labels (code ++ suffix) initial locals witness final outcome reserve) :
    JoinRun target.wasmModule hosts fn labels (body ++ suffix) initial locals witness final outcome reserve := by
  induction path generalizing suffix with
  | arm compiled adapted => exact onArm suffix compiled adapted
  | @test labels slot callee expected yes no read called fits _ ih =>
    have state := FirBlueprint.Targets.CoreFragment.CoreFrame.state frame
    obtain ⟨word, loaded, operand⟩ := FirBlueprint.Targets.CoreFragment.CoreLocals.read
      (FirBlueprint.Targets.CoreFragment.CoreFrame.related frame) found read
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    obtain ⟨nextWitness, control, extension, outcomeRel, ran⟩ := ih (suffix := [])
    have clear := FirBlueprint.Targets.CoreFragment.clearFailure_eq
      (FirBlueprint.Targets.CoreFragment.CoreState.clear state)
    let tagTest (post : Wasm.Assertion Host) := wp_getTag_case_test
      (thenBody := yes) (elseBody := no) (rest := suffix) (Q := post) loaded imported satisfies
      (List.getElem?_eq_some_iff.mp imported).choose contract parameters results
      (FirBlueprint.Targets.CoreFragment.CoreState.related state) operand tagged fits
    simp only [List.append_nil, List.cons_append, List.nil_append] at ran ⊢
    cases outcomeRel with
    | returned post represented =>
      refine ⟨nextWitness, _, extension, .returned post represented, tagTest _ ?_⟩
      rw [clear]
      apply Wasm.wp.conseq _ ran
      intro c eq
      subst c
      rfl
    | @transfer label env index after nextLocals depth nextFrame =>
      cases foundDepth : FirTalos.findLabel? labels label with
      | none => simp [FirTalos.findLabel?, foundDepth] at depth
      | some outer =>
        have same : index = outer + 1 := by simpa [FirTalos.findLabel?, foundDepth] using depth.symm
        subst index
        refine ⟨nextWitness, _, extension, .transfer foundDepth nextFrame, tagTest _ ?_⟩
        rw [clear]
        apply Wasm.wp.conseq _ ran
        intro c eq
        subst c
        rfl


private theorem adaptNamedJumpReads {fn : Function} (labels : LabelContext) (gets : List Instruction)
    (reads : ∀ inst ∈ gets, JoinRead (functionBindings fn) inst) (rows : LocalKinds)
    (names : gets.map joinReadId? = rows.map (fun row => some row.1)) :
    ∃ slots, CoreReads fn (rows.map (fun row => .fvar row.1)) slots ∧
      instructions symbolic fn labels gets = .ok (slots.map Wasm.Instruction.localGet) := by
  induction gets generalizing rows with
  | nil =>
    cases rows with
    | nil => exact ⟨[], .nil, by simp [instructions, pure, Except.pure]⟩
    | cons h t => simp at names
  | cons inst tail ih =>
    cases rows with
    | nil => simp at names
    | cons row rest =>
      simp only [List.map_cons, List.cons.injEq] at names
      obtain ⟨slots, linked, tailEq⟩ := ih (fun i h => reads i (List.mem_cons_of_mem _ h)) rest names.2
      have head := reads inst (by simp)
      have readSlot {id : FVarId} {kind : AbiKind}
          (localAt : ObjectLocal (functionBindings fn) (id, kind))
          (name : id = row.1)
          (numeric : ∀ slot, findFVar? (functionBindings fn) id = some slot →
            instruction symbolic fn labels inst = .ok (.localGet slot)) :
          ∃ out, CoreReads fn ((row :: rest).map (fun row => .fvar row.1)) out ∧
            instructions symbolic fn labels (inst :: tail) = .ok (out.map Wasm.Instruction.localGet) := by
        obtain ⟨slot, indexed⟩ := coreLocalSlot localAt
        exact ⟨slot :: slots, .cons (name ▸ indexed) linked, by
          simp [instructions, numeric slot indexed, tailEq, Bind.bind, Except.bind, pure, Except.pure]⟩
      cases head with
      | @ordinary id kind found =>
        exact readSlot found (Option.some.inj names.1) fun _ atIndex => instruction_localGet atIndex
      | @object id found =>
        apply readSlot (kind := .tobject) ⟨found, rfl⟩ (Option.some.inj names.1)
        intro slot indexed
        rw [instruction]
        dsimp only
        rw [show findFVar? (fn.params.toList ++ fn.locals.toList) id = some slot from indexed]
        rfl

private inductive JumpSlots (fn : Function) : List (LCNF.Param .impure) → List Nat → Prop where
  | nil : JumpSlots fn [] []
  | cons {param : LCNF.Param .impure} {params : List (LCNF.Param .impure)}
      {slots : List Nat} {slot : Nat} (indexed : findFVar? (functionBindings fn) param.fvarId = some slot)
      (rest : JumpSlots fn params slots) : JumpSlots fn (param :: params) (slot :: slots)

private theorem adaptParameterSlots {fn : Function} (labels : LabelContext)
    (params : List (LCNF.Param .impure))
    (covered : ∀ param ∈ params, ∃ kind, ObjectLocal (functionBindings fn) (param.fvarId, kind)) :
    ∃ slots, JumpSlots fn params slots ∧
      instructions symbolic fn labels (params.map (fun param => .localSet param.fvarId)) =
        .ok (slots.map Wasm.Instruction.localSet) := by
  induction params with
  | nil => exact ⟨[], .nil, by simp [instructions, pure, Except.pure]⟩
  | cons param rest ih =>
    obtain ⟨_, localAt⟩ := covered param (by simp)
    obtain ⟨slot, indexed⟩ := coreLocalSlot localAt
    obtain ⟨slots, linked, tail⟩ := ih fun p h => covered p (List.mem_cons_of_mem _ h)
    exact ⟨slot :: slots, .cons indexed linked, by
      simp [instructions, instruction_localSet indexed, tail, Bind.bind, Except.bind, pure, Except.pure]⟩

private theorem numericJump {fn : Function} {scope : Scope} {joins backend : JoinEnv}
    {decl : LCNF.FunDecl .impure} {label : FVarId} {args : Array (LCNF.Arg .impure)} {labels : LabelContext}
    {tape : List Instruction} {body : Wasm.Program}
    (prepared : JoinPrepared program fn scope joins backend (.jmp label args))
    (targetDecl : Fir.LeanIR.Impure.findJoinPoint? joins label = some decl)
    (compiled : compileCode (compilerContext program fn backend) (.jmp label args) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ∃ gets sets depth, CoreReads fn args.toList gets ∧ JumpSlots fn decl.params.toList.reverse sets ∧
      findLabel? labels label = some depth ∧
      body = gets.map Wasm.Instruction.localGet ++ sets.map Wasm.Instruction.localSet ++ [.br depth] := by
  cases prepared.valid with
  | jump found arity operands =>
    rename_i foundDecl
    have same := Option.some.inj (found.symm.trans targetDecl)
    subst foundDecl
    obtain ⟨candidate, member⟩ := (FirBlueprint.Targets.JoinFragment.joinTargetMember targetDecl).2
    have ann := (prepared.joinTypes (candidate, decl) member).2
    obtain ⟨rows, layout, reads⟩ := FirBlueprint.Targets.CoreFragment.objectArgRows operands
      (fun id member => prepared.read (id := id) member)
    obtain ⟨gets, checkedReads, _, names, eq⟩ := FirBlueprint.Targets.JoinFragment.compileJoinArguments
      (context := compilerContext program fn backend) layout reads ann arity
      (prepared.visible _ _ targetDecl)
    have exactTape := Except.ok.inj (compiled.symm.trans (compileJoinTransfer eq))
    subst tape
    obtain ⟨getSlots, linked, getEq⟩ := adaptNamedJumpReads (symbolic := symbolic) labels gets checkedReads rows names
    have params : ∀ p ∈ decl.params.toList.reverse, ∃ k, ObjectLocal (functionBindings fn) (p.fvarId, k) :=
      fun p mem => prepared.covers _ (by
        have atParam := FirBlueprint.Targets.JoinFragment.transferParameters targetDecl p (List.mem_reverse.mp mem)
        simp [atParam])
    obtain ⟨setSlots, writeSlots, setEq⟩ := adaptParameterSlots (symbolic := symbolic) labels _ params
    rw [instructions_append, instructions_append, getEq, setEq] at adapted
    cases index : findLabel? labels label with
    | none => simp [instructions, instruction, index, Bind.bind, Except.bind, pure, Except.pure] at adapted
    | some depth =>
      refine ⟨getSlots, setSlots, depth, layout.symm ▸ linked, writeSlots, rfl, ?_⟩
      simpa [instructions, instruction, index, Bind.bind, Except.bind, pure, Except.pure] using adapted.symm

private theorem lookupPerm {first second : Env} (perm : first.Perm second)
    (unique : (first.map (·.1.name)).Nodup) (env : Env) (id : FVarId) :
    lookup (first ++ env) id = lookup (second ++ env) id := by
  induction perm with
  | nil => rfl
  | cons pair _ ih =>
    obtain ⟨candidate, value⟩ := pair
    simp [lookup, ih (List.nodup_cons.mp unique).2]
  | swap x y rest =>
    obtain ⟨a, value⟩ := x
    obtain ⟨b, other⟩ := y
    have different : b.name ≠ a.name := fun eq => (List.nodup_cons.mp unique).1 (by simp [eq])
    by_cases first : a.name = id.name <;> by_cases second : b.name = id.name <;>
      simp_all [lookup]
  | trans p q hp hq =>
    exact (hp unique).trans (hq ((p.map _).nodup_iff.mp unique))

private theorem writeJumpSlots {module : Wasm.Module} {hostEnv : Wasm.HostEnv Host}
    {fn : Function} {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {bytes : Nat} {env : Env} {locals : Wasm.Locals}
    {params : List (LCNF.Param .impure)} {values : List Value} {words : List Word32} {slots : List Nat}
    (frame : CoreFrame fn runtime initial witness bytes env locals)
    (slotMap : JumpSlots fn params slots) (valuesRelated : ObjectWords witness words values)
    (arity : params.length = values.length) :
    ∃ updated,
      CoreFrame fn runtime initial witness bytes
        ((params.zip values).foldl (fun env pair => bind env pair.1.fvarId pair.2) env) updated ∧
      ∀ (rest : Wasm.Program) (post : Wasm.Assertion Host),
        Wasm.wp module rest post initial updated hostEnv →
        Wasm.wp module (slots.map Wasm.Instruction.localSet ++ rest) post
          initial { locals with values := words.map physical } hostEnv := by
  induction slotMap generalizing values words env locals with
  | nil =>
    have nilValues : values = [] := List.length_eq_zero_iff.mp arity.symm
    subst values
    cases valuesRelated
    exact ⟨locals, frame, fun _ _ next => emptyFrameStack _ (FirBlueprint.Targets.CoreFragment.CoreFrame.empty frame) ▸ next⟩
  | cons indexed tail ih =>
    cases valuesRelated with
    | nil => simp at arity
    | @cons word value words values represented related =>
      obtain ⟨stored, set, nextFrame⟩ := FirBlueprint.Targets.CoreFragment.CoreFrame.write frame indexed
        (.refl _) (FirBlueprint.Targets.CoreFragment.CoreFrame.state frame) represented
      obtain ⟨updated, result, execution⟩ := ih nextFrame related (by simpa using arity)
      refine ⟨updated, result, fun rest post h => ?_⟩
      exact FirTalos.Concrete.wp_localSet_of_set set (execution rest post h)

private theorem jumpFrame {module : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    {fn : Function} {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {reserve : Nat} {env destEnv : Env} {locals : Wasm.Locals} {decl : LCNF.FunDecl .impure}
    {args : Array (LCNF.Arg .impure)} {values : Array Value} {getSlots setSlots : List Nat}
    (frame : CoreFrame fn runtime initial witness reserve env locals)
    (unique : ((paramIds decl.params).map (·.name)).Nodup)
    (reads : CoreReads fn args.toList getSlots) (writes : JumpSlots fn decl.params.toList.reverse setSlots)
    (operands : evalArgs env args = .ok values)
    (bound : bindParamsOver env decl.params values = .ok destEnv) :
    ∃ updated, CoreFrame fn runtime initial witness reserve destEnv updated ∧
      ∀ (rest : Wasm.Program) (post : Wasm.Assertion Host),
        Wasm.wp module rest post initial updated hosts.env →
        Wasm.wp module (getSlots.map Wasm.Instruction.localGet ++
            setSlots.map Wasm.Instruction.localSet ++ rest) post initial locals hosts.env := by
  have arity : decl.params.size = values.size := by
    unfold bindParamsOver at bound
    split at bound
    · simpa using ‹(decl.params.size == values.size) = true›
    · cases bound
  obtain ⟨words, loaded, represented⟩ := FirBlueprint.Targets.CoreFragment.CoreReads.evaluate reads
    (FirBlueprint.Targets.CoreFragment.CoreFrame.related frame) operands
  have size : decl.params.toList.length = values.toList.length := by simpa using arity
  obtain ⟨updated, finalFrame, assigned⟩ := writeJumpSlots (module := module) (hostEnv := hosts.env)
    frame writes (List.rel_reverse represented) (by simpa using size)
  let inputs := (decl.params.toList.zip values.toList).map (fun pair => (pair.1.fvarId, pair.2))
  have dest : destEnv = inputs.reverse ++ env := by
    simp only [bindParamsOver, arity, beq_self_eq_true, ↓reduceIte,
      FirTalos.Concrete.bindParamPairsFold_eq, Except.ok.injEq] at bound
    exact bound.symm
  have reversed : decl.params.toList.reverse.zip values.toList.reverse =
      (decl.params.toList.zip values.toList).reverse := by
    simpa [List.zip_eq_zipWith] using (List.reverse_zipWith (f := Prod.mk) size).symm
  have frameEnv : ((decl.params.toList.reverse.zip values.toList.reverse).foldl
      (fun env pair => bind env pair.1.fvarId pair.2) env) = inputs ++ env := by
    rw [FirTalos.Concrete.bindParamPairsFold_eq, reversed, List.map_reverse, List.reverse_reverse]
  rw [frameEnv] at finalFrame
  have names : (inputs.map (·.1.name)).Nodup := by
    unfold inputs
    simp only [List.map_map, Function.comp_def]
    change ((decl.params.toList.zip values.toList).map ((·.fvarId.name) ∘ Prod.fst)).Nodup
    rw [← List.map_map, List.map_fst_zip (by omega)]
    simpa [paramIds, List.map_map, Function.comp_def] using unique
  have lookupEq (id : FVarId) : lookup destEnv id = lookup (inputs ++ env) id := by
    rw [dest]
    exact lookupPerm (List.reverse_perm inputs) (by simpa [List.map_reverse] using names) env id
  refine ⟨updated, FirBlueprint.Targets.CoreFragment.CoreFrame.mk
    (FirBlueprint.Targets.CoreFragment.CoreFrame.state finalFrame) ?_
    (FirBlueprint.Targets.CoreFragment.CoreFrame.slots finalFrame)
    (FirBlueprint.Targets.CoreFragment.CoreFrame.empty finalFrame), ?_⟩
  · intro id value found
    exact FirBlueprint.Targets.CoreFragment.CoreFrame.related finalFrame ((lookupEq id) ▸ found)
  · intro rest post continued
    rw [List.append_assoc, ← emptyFrameStack _ (FirBlueprint.Targets.CoreFragment.CoreFrame.empty frame)]
    apply FirTalos.Concrete.wp_localGets [] loaded
    simpa only [List.append_nil, List.map_reverse] using assigned rest post continued

private abbrev frameState := @FirBlueprint.Targets.CoreFragment.CoreFrame.state
private abbrev frameRelated := @FirBlueprint.Targets.CoreFragment.CoreFrame.related
private abbrev frameEmpty := @FirBlueprint.Targets.CoreFragment.CoreFrame.empty

private theorem fvarId_eq_of_name_eq {a b : FVarId} (same : a.name = b.name) : a = b := by
  cases a
  cases b
  cases same
  rfl

set_option maxHeartbeats 800000 in
private theorem preserveJoinBody {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    {symbolic : Fir.Wasm.Module} {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (source : JoinProgram program entry) (canonical : CanonicalJoinProgram program)
    (profile : JoinModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic)
    (adaptedModule : FirTalos.adapt symbolic = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts symbolic = .ok hosts)
    {joins : JoinEnv} {runtime final : RuntimeState} {env : Env} {code : LCNF.Code .impure} {outcome : JoinOutcome}
    {bytes : Nat} (execution : JoinExecutionBudget program joins runtime env code final outcome bytes) :
    ∀ {fn : Function} {scope : Scope} {backend : JoinEnv} {labels : LabelContext} {tape : List Instruction}
      {body suffix : Wasm.Program} {initial : Wasm.Store Host} {locals : Wasm.Locals}
      {witness : RefinementWitness} {reserve : Nat},
      JoinPrepared program fn scope joins backend code →
      compileCode (compilerContext program fn backend) code = .ok tape →
      instructions symbolic fn labels tape = .ok body →
      CoreFrame fn runtime initial witness (bytes + reserve) env locals →
      JoinRun target.wasmModule hosts fn labels (body ++ suffix) initial locals witness final outcome reserve := by
  have satisfies := FirBlueprint.Targets.CoreFragment.resolvedContracts adaptedModule resolved
  have aligned : ConcreteRuntimeCallsAligned symbolic target hosts :=
    concreteRuntimeCallsAligned_ofPipeline adaptedModule resolved
  induction execution with
  | @ret env value joins runtime id found =>
    intro fn scope backend labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨slot, word, indexed, loaded, repr⟩ := (frameRelated frame) found
    have inScope : id.name ∈ scope.vars := by cases prepared.valid; assumption
    obtain ⟨kind, read⟩ := prepared.read (id := id) inScope
    have expression := Except.ok.inj (compiled.symm.trans (compileCoreReturn read.1))
    subst tape
    have get : FirTalos.instruction symbolic fn labels (.localGet id) = .ok (.localGet slot) :=
      instruction_localGet indexed
    have numeric : [.localGet slot, Wasm.Instruction.ret] = body := by
      simpa [instructions, get, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure] using adapted
    subst body
    refine ⟨witness, _, .refl _, .returned (by simpa using frameState frame) repr, ?_⟩
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, loaded]
    rw [Wasm.wp_ret_cons]
    simp [frameEmpty frame]
  | @literal joins runtime n env tail final outcome bytes decl valueEq next ih =>
    intro fn scope backend labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    have head := compileCoreLiteral (context := compilerContext program fn backend)
      prepared.letParts.2.1 valueEq
    obtain ⟨slots, callee, dest, tailTape, tailBody, reads, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      joinLetNumeric (rows := []) prepared source canonical (args := []) rfl (by simp) head compiled adapted
    cases reads
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    obtain ⟨after, word, nextWitness, invoked, post, represented, extension, installed, clear, budget⟩ :=
      literalHostStep (n := n) (FirBlueprint.Targets.CoreFragment.CoreState.related (frameState frame)) (FirBlueprint.Targets.CoreFragment.CoreState.budget (frameState frame)) (by omega)
    rw [Nat.add_assoc, Nat.add_sub_cancel_left] at budget
    simp only [List.map_nil, List.nil_append, List.cons_append]
    apply joinHostLet (slots := []) (words := []) (step := (naturalLiteralFn _).invoke)
      satisfies frame storedAt extension
      (FirBlueprint.Targets.CoreFragment.CoreState.mk post (FirBlueprint.Targets.CoreFragment.AllObjectFields.literal (FirBlueprint.Targets.CoreFragment.CoreState.objects (frameState frame)) _)
        (installed.trans (FirBlueprint.Targets.CoreFragment.CoreState.installed (frameState frame))) clear budget)
      (FirBlueprint.Targets.CoreFragment.relatedWord represented) imported contract parameters results .nil invoked
    intro updated nextFrame
    exact ih prepared.letParts.2.2 compiledTail adaptedTail nextFrame
  | ctor valueEq operands allocated next ih =>
    intro fn scope backend labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨rows, argRows, objects, layout, head⟩ := joinConstructorRows prepared valueEq
    obtain ⟨slots, callee, dest, tailTape, tailBody, reads, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      joinLetNumeric prepared source canonical argRows objects head compiled adapted
    obtain ⟨words, loaded, reprs⟩ := FirBlueprint.Targets.CoreFragment.CoreReads.evaluate reads (frameRelated frame) operands
    let fieldKinds := (rows.map Prod.snd).toArray
    have fieldSize : fieldKinds.size = words.length := by
      have argsSize := congrArg List.length argRows
      have len := reprs.length_eq
      have readsSize : slots.length = rows.length := by
        rw [argRows] at reads
        have eq : ∀ {as ss}, CoreReads fn as ss → ss.length = as.length := by
          intro as ss linked
          induction linked <;> simp_all
        simpa using eq reads
      have loadedSize := loaded.length_eq
      simp only [List.length_map] at loadedSize
      simpa [fieldKinds, readsSize] using loadedSize
    have fieldsSize := reprs.length_eq
    simp only [Array.length_toList] at fieldsSize
    have argsSize : _ = _ := congrArg List.length argRows
    simp only [Array.length_toList, List.length_map] at argsSize
    have fieldCount := fieldSize.trans fieldsSize
    have constructorLayout : ObjectConstructor _ _ :=
      ⟨layout.1, layout.2.1.trans (argsSize.trans (by simpa [fieldKinds] using fieldCount)),
        layout.2.2⟩
    obtain ⟨after, word, nextWitness, middle, boundValue, sourceStep, invoked, post, represented,
      extension, installed, clear, budget⟩ :=
      constructorHostStep (FirBlueprint.Targets.CoreFragment.CoreState.related (frameState frame)) constructorLayout fieldCount reprs (FirBlueprint.Targets.CoreFragment.CoreState.budget (frameState frame)) (by omega)
    rw [allocated] at sourceStep
    cases sourceStep
    rw [Nat.add_assoc, Nat.add_sub_cancel_left] at budget
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    simp only [List.append_assoc, List.cons_append]
    apply joinHostLet (step := (allocCtorFn _ fieldKinds .tobject).invoke)
      satisfies frame storedAt extension
      (FirBlueprint.Targets.CoreFragment.CoreState.mk post (FirBlueprint.Targets.CoreFragment.AllObjectFields.constructor (FirBlueprint.Targets.CoreFragment.CoreState.objects (frameState frame)) (fun value mem =>
        FirBlueprint.Targets.CoreFragment.ObjectWords.objects reprs value (Array.mem_toList_iff.mpr mem)) allocated)
        (installed.trans (FirBlueprint.Targets.CoreFragment.CoreState.installed (frameState frame))) clear budget)
      (FirBlueprint.Targets.CoreFragment.relatedWord represented) imported contract
      (parameters.trans fieldSize) results loaded invoked
    intro updated nextFrame
    exact ih prepared.letParts.2.2 compiledTail adaptedTail nextFrame
  | proj valueEq found projected next ih =>
    intro fn scope backend labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨valid, typed, tailReady⟩ := prepared.letParts
    rw [valueEq] at valid
    cases valid with
    | proj _ occurs _ =>
      obtain ⟨kind, read⟩ := prepared.read occurs
      have head := compileCoreProj (context := compilerContext program fn backend) typed valueEq read.1
      obtain ⟨slots, callee, dest, tailTape, tailBody, reads, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
        joinLetNumeric (rows := [(_, kind)]) prepared source canonical rfl
          (by simpa using read) head compiled adapted
      cases reads with
      | cons indexed tail =>
        cases tail
        obtain ⟨word, loaded, related⟩ := FirBlueprint.Targets.CoreFragment.CoreLocals.read (frameRelated frame) found indexed
        obtain ⟨ref, rfl⟩ := FirBlueprint.Targets.CoreFragment.AllObjectFields.projection (FirBlueprint.Targets.CoreFragment.CoreState.objects (frameState frame)) projected
        obtain ⟨result, invoked, represented⟩ := objectProjectionHostStep (FirBlueprint.Targets.CoreFragment.CoreState.related (frameState frame)) related projected
        rw [FirBlueprint.Targets.CoreFragment.clearFailure_eq (FirBlueprint.Targets.CoreFragment.CoreState.clear (frameState frame))] at invoked
        obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        apply joinHostLet (slots := [_]) (words := [word]) (step := (objectProjFn _).invoke)
          satisfies frame storedAt (.refl _) (frameState frame) represented imported contract parameters results
          (.cons loaded .nil) invoked
        intro updated nextFrame
        exact ih tailReady compiledTail adaptedTail nextFrame
  | @caseOf runtime env cases arm joins final outcome bytes selected next ih =>
    intro fn scope backend labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨discr, tag, lookedUp, tagged, chosen⟩ := selected
    have found : lookup env cases.discr = some discr := by
      unfold lookupValue at lookedUp
      split at lookedUp <;> simp_all
    obtain ⟨armReady, path⟩ := joinCaseNumeric prepared source canonical chosen compiled adapted
    exact joinCaseRun path aligned satisfies frame found tagged
      (fun _ compiled adapted => ih armReady compiled adapted frame)
  | call valueEq operands found code nonempty bound callee next calleeIH nextIH =>
    intro fn scope backend labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨rows, argRows, reads, head⟩ := joinCallRows prepared source canonical valueEq found
    obtain ⟨slots, index, dest, tailTape, tailBody, inputs, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      joinLetNumeric prepared source canonical argRows reads head compiled adapted
    obtain ⟨words, loaded, represented⟩ := FirBlueprint.Targets.CoreFragment.CoreReads.evaluate inputs (frameRelated frame) operands
    obtain ⟨calleeFn, wasm, targetIndex, layout⟩ :=
      joinDeclarationLayout source canonical profile lowered adaptedModule found code
    have same := Option.some.inj (called.symm.trans layout.called)
    subst targetIndex
    obtain ⟨calleeBody, adaptedCallee, bodyEq⟩ := layout.adapted
    have calleeFrame := joinEntryFrame layout (frameState frame) bound represented
    rw [Nat.add_assoc] at calleeFrame
    obtain ⟨nextWitness, control, extension, calleeResult, ran⟩ :=
      calleeIH (suffix := FirTalos.functionTerminal symbolic calleeFn)
        (layout.prepared source canonical found code) layout.compiled adaptedCallee calleeFrame
    have wordCount := represented.length_eq.trans (Array.length_toList.trans
      (FirBlueprint.Targets.CoreFragment.bindParams_arity bound).symm)
    cases calleeResult with
    | @returned after word _ state result =>
      have returned := joinFunctionReturns layout (initial := initial) (args := words.map physical)
        (by simpa using wordCount) (bodyEq.symm ▸ ran)
      obtain ⟨updated, stored, nextFrame⟩ :=
        FirBlueprint.Targets.CoreFragment.CoreFrame.write frame storedAt extension state result
      obtain ⟨lastWitness, control, growth, done, continued⟩ :=
        nextIH prepared.letParts.2.2 compiledTail adaptedTail nextFrame
      refine ⟨lastWitness, control, extension.trans growth, done, ?_⟩
      simpa only [List.append_assoc, List.cons_append] using
        FirBlueprint.Targets.CoreFragment.wpDirectLet loaded (frameEmpty frame) (frameEmpty nextFrame)
          returned stored continued
  | add valueEq operands found external bound leftArg rightArg next ih =>
    intro fn scope backend labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨rows, argRows, reads, head⟩ := joinCallRows prepared source canonical valueEq found
    obtain ⟨slots, index, dest, tailTape, tailBody, inputs, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      joinLetNumeric prepared source canonical argRows reads head compiled adapted
    obtain ⟨words, loaded, represented⟩ := FirBlueprint.Targets.CoreFragment.CoreReads.evaluate inputs (frameRelated frame) operands
    cases represented with
    | cons left rest =>
      cases rest with
      | cons right rest =>
        cases rest
        obtain ⟨imp, imported, contract, parameters, results⟩ :=
          joinAdditionImport profile adaptedModule resolved called found external
        obtain ⟨after, word, nextWitness, extension, invoked, post, result, clear, installed, budget⟩ :=
          NatFragment.additionHostStep (FirBlueprint.Targets.CoreFragment.CoreState.related (frameState frame)) (FirBlueprint.Targets.CoreFragment.CoreState.installed (frameState frame)) left right leftArg rightArg
            (FirBlueprint.Targets.CoreFragment.CoreState.budget (frameState frame)) (by omega)
        rw [Nat.add_assoc, Nat.add_sub_cancel_left] at budget
        simp only [List.append_assoc, List.cons_append]
        apply joinHostLet (words := [_, _]) (step := (externalFn natAddExternalOperation .tobject).invoke)
          satisfies frame storedAt extension (FirBlueprint.Targets.CoreFragment.CoreState.mk post (FirBlueprint.Targets.CoreFragment.AllObjectFields.addition (FirBlueprint.Targets.CoreFragment.CoreState.objects (frameState frame)) _ _ _) installed clear budget)
          (FirBlueprint.Targets.CoreFragment.relatedWord result) imported contract parameters results loaded invoked
        intro updated nextFrame
        exact ih prepared.letParts.2.2 compiledTail adaptedTail nextFrame

  | @jump joins label decl env args values destEnv runtime targetDecl operands bound =>
    intro fn scope backend labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨readSlots, writeSlots, depth, reads, writes, labelSlot, rfl⟩ :=
      numericJump prepared targetDecl compiled adapted
    obtain ⟨candidate, member⟩ := (FirBlueprint.Targets.JoinFragment.joinTargetMember targetDecl).2
    have unique := prepared.distinctParameters (candidate, _) member
    have frame' : CoreFrame fn runtime initial witness reserve env locals := by simpa using frame
    obtain ⟨updated, result, completes⟩ := jumpFrame (hosts := hosts) (module := target.wasmModule)
      frame' unique reads writes operands bound
    refine ⟨witness, _, .refl _, .transfer labelSlot result, ?_⟩
    rw [List.append_assoc]
    apply completes
    rw [List.cons_append, List.nil_append, Wasm.wp_br_cons]
  | @pass decl joins runtime env continuation final outcome bytes sourceEntry outward ih =>
    intro fn scope backend labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨_, _, numericEntry, numericBody, compiledEntry, _, adaptedEntry, _, rfl⟩ :=
      joinIntroductionNumeric prepared source canonical compiled adapted
    obtain ⟨nextWitness, control, extension, outcomeRel, ran⟩ :=
      ih (suffix := []) prepared.joinParts.2 compiledEntry adaptedEntry frame
    simp only [List.append_nil, List.cons_append] at ran ⊢
    cases outcomeRel with
    | returned state represented =>
      refine ⟨nextWitness, _, extension, .returned state represented, Wasm.wp_block_cons ?_⟩
      apply Wasm.wp.conseq _ ran
      intro c eq
      subst c
      rfl
    | @transfer label env index after nextLocals depth nextFrame =>
      have distinct : decl.fvarId.name ≠ label.name := by
        intro same
        have eq := fvarId_eq_of_name_eq same
        exact outward env (by rw [eq])
      cases outer : FirTalos.findLabel? labels label with
      | none => simp [FirTalos.findLabel?, distinct, outer] at depth
      | some n =>
        have indexEq : index = n + 1 := by
          simpa [FirTalos.findLabel?, distinct, outer] using depth.symm
        subst index
        refine ⟨nextWitness, _, extension, .transfer outer nextFrame, Wasm.wp_block_cons ?_⟩
        apply Wasm.wp.conseq _ ran
        intro c eq
        subst c
        rfl
  | «catch» sourceEntry sourceBody entryIH bodyIH =>
    intro fn scope backend labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨_, _, numericEntry, numericBody, compiledEntry, compiledBody, adaptedEntry, adaptedBody, rfl⟩ :=
      joinIntroductionNumeric prepared source canonical compiled adapted
    rw [Nat.add_assoc] at frame
    obtain ⟨nextWitness, control, extension, outcomeRel, ran⟩ :=
      entryIH (suffix := []) prepared.joinParts.2 compiledEntry adaptedEntry frame
    cases outcomeRel with
    | @transfer label env index after nextLocals depth nextFrame =>
      have indexEq : index = 0 := by
        simpa [FirTalos.findLabel?] using depth.symm
      subst index
      obtain ⟨finalWitness, control, growth, result, continues⟩ :=
        bodyIH (suffix := suffix) prepared.joinParts.1 compiledBody adaptedBody nextFrame
      refine ⟨finalWitness, control, extension.trans growth, result, ?_⟩
      simp only [List.cons_append]
      apply Wasm.wp_block_cons
      simp only [List.append_nil] at ran
      apply Wasm.wp.conseq _ ran
      intro c eq
      subst c
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [frameEmpty frame, emptyFrameStack _ (frameEmpty nextFrame)]
      exact continues



/-- The production target preserves a successful charged Tier 3 execution
from a related heap whose constructor fields are all object values. -/
def PreservesWellFormedJoinExecution (program : Fir.LeanIR.ImpureProgram) (entryName : Name)
    (target : FirTalos.AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts) : Prop :=
  ∀ {runtime final : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {args : Array Value} {argWords : List Word32} {bytes : Nat} {value : Value}
    {decl : LCNF.Decl .impure} {code : LCNF.Code .impure} {env : Env},
    ConcreteRuntimeRel initial.host.runtime witness runtime →
    AllObjectFields runtime →
    initial.host.externals = natAddProvider →
    initial.host.failure? = none →
    List.Forall₂ (fun word arg => ValueRel witness .tobject (.word32 word) arg)
      argWords args.toList →
    initial.host.runtime.heap.AddressSpaceBudget bytes →
    program.findDecl? entryName = some decl →
    decl.value = .code code →
    bindParams decl.params args = .ok env →
    JoinExecutionBudget program [] runtime env code final (.returned value) bytes →
    ConcreteExportTerminatesWith hosts.env target.wasmModule entryName.toString initial
      (argWords.map (fun word => physicalOfLane (.word32 word))).reverse
      (RefinedReturnPost final value .tobject [])

theorem joinFragmentUniversalPreservation
    {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    (source : JoinProgram program entryName) (canonical : CanonicalJoinProgram program) :
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      PreservesWellFormedJoinExecution program entryName target hosts := by
  obtain ⟨symbolic, lowered, profile⟩ := joinFragmentLowering source canonical
  obtain ⟨target, adapted⟩ := joinFragmentAdapted source profile
  obtain ⟨hosts, resolved⟩ := joinFragmentResolved source profile
  refine ⟨symbolic, target, hosts, lowered, joinFragmentValidated source profile, adapted, resolved, ?_⟩
  intro runtime final initial witness args words bytes value decl code env related objects installed clear
    operands budget found codeEq bound execution
  obtain ⟨fn, wasm, index, layout⟩ :=
    joinDeclarationLayout source canonical profile lowered adapted found codeEq
  obtain ⟨body, numeric, wasmBody⟩ := layout.adapted
  have initialState : CoreState runtime initial witness bytes :=
    FirBlueprint.Targets.CoreFragment.CoreState.mk related objects installed clear budget
  have frame := joinEntryFrame layout initialState bound operands
  obtain ⟨nextWitness, control, _, result, ran⟩ :=
    preserveJoinBody source canonical profile lowered adapted resolved execution
      (reserve := 0) (suffix := FirTalos.functionTerminal symbolic fn)
      (layout.prepared source canonical found codeEq) layout.compiled numeric (by simpa using frame)
  have size := operands.length_eq.trans (Array.length_toList.trans
    (FirBlueprint.Targets.CoreFragment.bindParams_arity bound).symm)
  cases result with
  | @returned after word _ state represented =>
    obtain ⟨fuelBound, terminates⟩ := joinFunctionReturns layout (initial := initial)
      (args := words.map physical) (by simpa using size) (wasmBody.symm ▸ ran)
    refine ⟨index, layout.exported, fuelBound, ?_⟩
    intro fuel enough
    obtain ⟨values, store, ran, rfl, rfl⟩ := terminates fuel enough
    exact ⟨_, _, ran, nextWitness, physical word, FirBlueprint.Targets.CoreFragment.CoreState.related state,
      FirBlueprint.Targets.CoreFragment.CoreState.clear state, physicalOfLane_related represented, rfl⟩


open private validationExternals from Fir.Validation.LCNF
open private FirBlueprint.Targets.CoreFragment.invokeSaturated from FirBlueprint.Targets.CoreFragmentExecution

private def sourceState (program : Fir.LeanIR.ImpureProgram) (runtime : RuntimeState)
    (env : Env) (joins : JoinEnv) (control : Control) : MachineState :=
  { program, runtime, env, joins, control }

private inductive SourceExit (joins : JoinEnv) : JoinOutcome → Env → Control → Prop where
  | returned (env : Env) (value : Value) : SourceExit joins (.returned value) env (.yielded value)
  | transfer {label : FVarId} {decl : LCNF.FunDecl .impure} (env : Env)
      (found : Fir.LeanIR.Impure.findJoinPoint? joins label = some decl) :
      SourceExit joins (.transfer label env) env (.code decl.value)

private def RuntimeJoins (lexical actual : JoinEnv) : Prop :=
  ∀ label target, Fir.LeanIR.Impure.findJoinPoint? lexical label = some target →
    Fir.LeanIR.Impure.findJoinPoint? actual label = some target

private def SourcePath (program : Fir.LeanIR.ImpureProgram) (joins : JoinEnv)
    (runtime : RuntimeState) (env : Env) (code : LCNF.Code .impure) (final : RuntimeState)
    (outcome : JoinOutcome) (actual : JoinEnv) : Prop :=
  ∃ count nextEnv nextJoins control,
    ExecSteps validationExternals count (sourceState program runtime env actual (.code code))
      (sourceState program final nextEnv nextJoins control) ∧
    SourceExit joins outcome nextEnv control ∧
    ∀ label, label.name ∉ (codeBinders code).map (·.name) →
      Fir.LeanIR.Impure.findJoinPoint? nextJoins label = Fir.LeanIR.Impure.findJoinPoint? actual label

private theorem actualJoinsExtend {lexical actual : JoinEnv} (lookupAgrees : RuntimeJoins lexical actual)
    (decl : LCNF.FunDecl .impure) :
    RuntimeJoins ((decl.fvarId, decl) :: lexical) ((decl.fvarId, decl) :: actual) := by
  intro label target found
  by_cases same : decl.fvarId.name = label.name
  · simpa [Fir.LeanIR.Impure.findJoinPoint?, same] using found
  · simp only [Fir.LeanIR.Impure.findJoinPoint?, beq_iff_eq, same, ↓reduceIte] at found ⊢
    exact lookupAgrees _ _ found

private theorem SourcePath.prepend {joins actual : JoinEnv} {runtime middle final : RuntimeState}
    {env middleEnv : Env} {code next : LCNF.Code .impure} {outcome : JoinOutcome}
    (path : SourcePath program joins middle middleEnv next final outcome actual)
    (step : executeStep validationExternals (sourceState program runtime env actual (.code code)) =
      .next (sourceState program middle middleEnv actual (.code next)))
    (sub : (codeBinders next).Sublist (codeBinders code)) :
    SourcePath program joins runtime env code final outcome actual := by
  obtain ⟨count, destEnv, destJoins, control, steps, result, keeps⟩ := path
  exact ⟨count + 1, destEnv, destJoins, control, .step step steps, result,
    fun id absent => keeps id fun member => absent ((sub.map FVarId.name).subset member)⟩

private theorem sourceLetStep {actual : JoinEnv} {runtime middle : RuntimeState} {env : Env}
    {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure} {value : Value}
    (evaluated : evalLetValue (sourceState program runtime env actual (.code (.let decl tail))) decl =
      .ok (middle, .value value)) :
    executeStep validationExternals (sourceState program runtime env actual (.code (.let decl tail))) =
      .next (sourceState program middle (bind env decl.fvarId value) actual (.code tail)) := by
  unfold sourceState at evaluated
  simp [executeStep, coreStep, sourceState, evaluated]

private theorem sourceStaged {actual : JoinEnv} {runtime : RuntimeState} {env : Env}
    {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure} {name : Name}
    {args : Array (LCNF.Arg .impure)} {values : Array Value}
    (source : decl.value = .fap name args) (operands : evalArgs env args = .ok values) :
    executeStep validationExternals (sourceState program runtime env actual (.code (.let decl tail))) =
      .next { pushBindFrame (sourceState program runtime env actual (.code (.let decl tail))) decl tail with
        control := .invokeName name values } := by
  simp [executeStep, coreStep, sourceState, evalLetValue, source, operands,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem selectedAlternative {tag : Nat} {alts : List (LCNF.Alt .impure)}
    {arm : LCNF.Code .impure} (chosen : chooseAlt tag alts = some arm) :
    ∃ alt ∈ alts, alt.getCode = arm := by
  have ctor (alts : List (LCNF.Alt .impure)) (found : findCtorAlt tag alts = some arm) :
      ∃ alt ∈ alts, alt.getCode = arm := by
    induction alts with
    | nil => simp [findCtorAlt] at found
    | cons hd tl ih =>
      cases hd with
      | ctorAlt info body =>
        by_cases hit : info.cidx = tag
        · exact ⟨.ctorAlt info body, by simp, by
            simpa [findCtorAlt, hit, LCNF.Alt.getCode] using found⟩
        · obtain ⟨alt, member, same⟩ := ih (by simpa [findCtorAlt, hit] using found)
          exact ⟨alt, by simp [member], same⟩
      | default body =>
        obtain ⟨alt, member, same⟩ := ih (by simpa [findCtorAlt] using found)
        exact ⟨alt, by simp [member], same⟩
      | alt _ _ _ impossible => nomatch impossible
  have fallback (alts : List (LCNF.Alt .impure)) (found : findDefaultAlt alts = some arm) :
      ∃ alt ∈ alts, alt.getCode = arm := by
    induction alts with
    | nil => simp [findDefaultAlt] at found
    | cons hd tl ih =>
      cases hd with
      | default body => exact ⟨.default body, by simp, by simpa [findDefaultAlt, LCNF.Alt.getCode] using found⟩
      | ctorAlt info body =>
        obtain ⟨alt, member, same⟩ := ih (by simpa [findDefaultAlt] using found)
        exact ⟨alt, by simp [member], same⟩
      | alt _ _ _ impossible => nomatch impossible
  cases found : findCtorAlt tag alts with
  | none => exact fallback alts (by simpa [chooseAlt, found] using chosen)
  | some val =>
    have same : val = arm := by simpa [chooseAlt, found] using chosen
    subst val
    exact ctor alts found

/-- A direct call temporarily saves the current environment and joins.
Only the continuation can introduce new join bindings visible to the caller. -/
private theorem SourcePath.call {joins actual : JoinEnv} {runtime middle final : RuntimeState}
    {env calleeEnv : Env} {decl : LCNF.LetDecl .impure} {tail body : LCNF.Code .impure}
    {name : Name} {target : LCNF.Decl .impure} {args : Array (LCNF.Arg .impure)}
    {values : Array Value} {value : Value} {result : JoinOutcome}
    (eq : decl.value = .fap name args) (operands : evalArgs env args = .ok values)
    (found : program.findDecl? name = some target) (code : target.value = .code body)
    (nonempty : 0 < target.params.size) (bound : bindParams target.params values = .ok calleeEnv)
    (calleePath : SourcePath program [] runtime calleeEnv body middle (.returned value) [])
    (tailPath : SourcePath program joins middle (bind env decl.fvarId value) tail final result actual) :
    SourcePath program joins runtime env (.let decl tail) final result actual := by
  have sub : (codeBinders tail).Sublist (codeBinders (.let decl tail)) := by
    rw [codeBinders]
    exact List.sublist_cons_self _ _
  obtain ⟨_, _, _, _, callee, exit, _⟩ := calleePath
  cases exit
  obtain ⟨_, destEnv, destJoins, destControl, next, outcome, keeps⟩ := tailPath
  let staged := { pushBindFrame (sourceState program runtime env actual (.code (.let decl tail))) decl tail with
    control := .invokeName name values }
  let caller : List Frame := [.bind decl.fvarId tail env actual]
  have enter := FirBlueprint.Targets.CoreFragment.invokeSaturated (state := staged) rfl found nonempty bound
  rw [code] at enter
  have entered : executeStep validationExternals staged =
      .next (withFrameSuffix (sourceState program runtime calleeEnv [] (.code body)) caller) := by
    rw [executeStep, enter]
    rfl
  have underCaller := FirTalos.Correctness.ExecSteps.withFrameSuffix (suffix := caller) callee
  obtain ⟨steps, resumed⟩ := FirTalos.Correctness.ExecSteps.trans underCaller (.step rfl next)
  exact ⟨steps + 1 + 1, destEnv, destJoins, destControl,
    .step (sourceStaged eq operands) (.step entered resumed), outcome,
    fun id fresh => keeps id fun h => fresh ((sub.map FVarId.name).subset h)⟩

/-- Join handling depends only on the source paths, independently of the
fragment's value operations and resource accounting. -/
private theorem SourcePath.pass {joins actual : JoinEnv} {runtime final : RuntimeState}
    {env : Env} {decl : LCNF.FunDecl .impure} {continuation : LCNF.Code .impure}
    {outcome : JoinOutcome}
    (outward : ∀ dest, outcome ≠ .transfer decl.fvarId dest)
    (path : SourcePath program ((decl.fvarId, decl) :: joins) runtime env continuation final outcome
      ((decl.fvarId, decl) :: actual)) :
    SourcePath program joins runtime env (.jp decl continuation) final outcome actual := by
  obtain ⟨steps, destEnv, destJoins, destControl, ran, result, keeps⟩ := path
  have exit : SourceExit joins outcome destEnv destControl := by
    cases result with
    | returned => exact .returned _ _
    | @transfer label target env found =>
      have different : decl.fvarId.name ≠ label.name := by
        intro same
        exact outward destEnv (by rw [fvarId_eq_of_name_eq same])
      exact .transfer _ (by simpa [Fir.LeanIR.Impure.findJoinPoint?, different] using found)
  refine ⟨steps + 1, destEnv, destJoins, destControl, .step rfl ran, exit, ?_⟩
  intro label fresh
  simp only [codeBinders, List.map_cons, List.map_append, List.mem_cons, List.mem_append,
    not_or] at fresh
  rw [keeps label fresh.2.2]
  simp [Fir.LeanIR.Impure.findJoinPoint?, Ne.symm fresh.1]

private theorem SourcePath.catchTransfer {joins actual : JoinEnv} {runtime middle final : RuntimeState}
    {env destEnv : Env} {decl : LCNF.FunDecl .impure} {continuation : LCNF.Code .impure}
    {outcome : JoinOutcome}
    (unique : (((joins.map Prod.fst) ++ codeBinders (.jp decl continuation)).map (·.name)).Nodup)
    (lookupAgrees : RuntimeJoins joins actual)
    (path : SourcePath program ((decl.fvarId, decl) :: joins) runtime env continuation middle
      (.transfer decl.fvarId destEnv) ((decl.fvarId, decl) :: actual))
    (body : ∀ enteredJoins, RuntimeJoins joins enteredJoins →
      SourcePath program joins middle destEnv decl.value final outcome enteredJoins) :
    SourcePath program joins runtime env (.jp decl continuation) final outcome actual := by
  obtain ⟨fresh, enterUnique, _⟩ := FirBlueprint.Targets.JoinFragment.joinNames unique
  obtain ⟨entrySteps, _, enteredJoins, _, ran, result, entryKeeps⟩ := path
  cases result with
  | @transfer label target env found =>
    have same : decl = target := by simpa [Fir.LeanIR.Impure.findJoinPoint?] using found
    subst target
    have outer : RuntimeJoins joins enteredJoins := by
      intro label target found
      have member := (FirBlueprint.Targets.JoinFragment.joinTargetMember found).1
      have distinct : decl.fvarId.name ≠ label.name := fun eq => fresh (by
        simpa [List.map_map, Function.comp_def] using
          (List.mem_map.mpr ⟨label, member, eq.symm⟩ :
            decl.fvarId.name ∈ (joins.map Prod.fst).map FVarId.name))
      have noShadow : label.name ∉ (codeBinders continuation).map (·.name) := by
        have linear := List.nodup_append.mp (by simpa only [List.map_append] using enterUnique :
          (((((decl.fvarId, decl) :: joins).map Prod.fst).map (·.name)) ++
            (codeBinders continuation).map (·.name)).Nodup)
        exact fun bound => linear.2.2 _ (List.mem_map.mpr ⟨label, by simp [member], rfl⟩) _ bound rfl
      rw [entryKeeps label noShadow]
      simp [Fir.LeanIR.Impure.findJoinPoint?, distinct, lookupAgrees _ _ found]
    obtain ⟨bodySteps, destEnv, destJoins, destControl, bodyRan, outcome, bodyKeeps⟩ :=
      body enteredJoins outer
    obtain ⟨steps, run⟩ := FirTalos.Correctness.ExecSteps.trans ran bodyRan
    refine ⟨steps + 1, destEnv, destJoins, destControl, .step rfl run, outcome, ?_⟩
    intro id absent
    simp only [codeBinders, List.map_cons, List.map_append, List.mem_cons, List.mem_append,
      not_or] at absent
    rw [bodyKeeps id absent.2.1.2, entryKeeps id absent.2.2]
    simp [Fir.LeanIR.Impure.findJoinPoint?, Ne.symm absent.1]

private theorem executionPreservesSource {joins : JoinEnv} {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {outcome : JoinOutcome} {bytes : Nat}
    (source : JoinProgram program entry)
    (execution : JoinExecutionBudget program joins runtime env code final outcome bytes)
    (unique : (((joins.map Prod.fst) ++ codeBinders code).map (·.name)).Nodup) :
    ∀ actual, RuntimeJoins joins actual →
      SourcePath program joins runtime env code final outcome actual := by
  have letNames (joins : JoinEnv) (decl : LCNF.LetDecl .impure) (tail : LCNF.Code .impure)
      (unique : (((joins.map Prod.fst) ++ codeBinders (.let decl tail)).map (·.name)).Nodup) :
      (((joins.map Prod.fst) ++ codeBinders tail).map (·.name)).Nodup ∧
        (codeBinders tail).Sublist (codeBinders (.let decl tail)) := by
    have sub : (codeBinders tail).Sublist (codeBinders (.let decl tail)) := by
      rw [codeBinders]
      exact List.sublist_cons_self _ _
    exact ⟨((sub.append_left _).map FVarId.name).nodup unique, sub⟩
  induction execution with
  | @ret env value joins runtime id found =>
    intro actual _
    refine ⟨1, env, actual, .yielded value, .step ?_ (.refl _), .returned _ _, fun _ _ => rfl⟩
    simp [executeStep, coreStep, sourceState, lookupValue, found]
  | @literal joins runtime n env tail final outcome bytes decl eq _ ih =>
    intro actual lookupAgrees
    obtain ⟨tailUnique, sub⟩ := letNames joins decl tail unique
    apply (ih tailUnique actual lookupAgrees).prepend _ sub
    apply sourceLetStep
    simp [sourceState, evalLetValue, eq, pure, Except.pure]
  | @ctor env args fields runtime info middle value joins tail final outcome bytes decl eq operands allocated _ ih =>
    intro actual lookupAgrees
    obtain ⟨tailUnique, sub⟩ := letNames joins decl tail unique
    apply (ih tailUnique actual lookupAgrees).prepend _ sub
    apply sourceLetStep
    simp [sourceState, evalLetValue, eq, operands, allocated, Bind.bind, Except.bind, pure, Except.pure]
  | @proj env object runtime index value joins tail final outcome bytes decl id eq found projected _ ih =>
    intro actual lookupAgrees
    obtain ⟨tailUnique, sub⟩ := letNames joins decl tail unique
    apply (ih tailUnique actual lookupAgrees).prepend _ sub
    apply sourceLetStep
    simp [sourceState, evalLetValue, eq, lookupValue, found, projected, Bind.bind, Except.bind, pure, Except.pure]
  | @caseOf runtime env cases arm joins final outcome bytes selected _ ih =>
    intro actual lookupAgrees
    obtain ⟨object, tag, lookedUp, tagged, chosen⟩ := selected
    obtain ⟨alt, mem, rfl⟩ := selectedAlternative chosen
    have sub : (codeBinders alt.getCode).Sublist (codeBinders (.cases cases)) := by
      rw [codeBinders]
      exact FirBlueprint.Targets.CoreFragment.altBindersSublist mem
    apply (ih ((sub.append_left _).map FVarId.name |>.nodup unique) actual lookupAgrees).prepend _ sub
    simp [executeStep, coreStep, sourceState, lookedUp, tagged, chosen]
  | @call env args values name body calleeEnv runtime middle value calleeBytes joins tail final outcome bytes
      decl target eq operands found code nonempty bound _ _ calleeIH tailIH =>
    intro actual lookupAgrees
    have member := FirBlueprint.Targets.CoreFragment.targetMember found
    have calleeUnique := (source.declarations target member).2.1
    simp only [declBinders, code, List.map_append, List.nodup_append] at calleeUnique
    obtain ⟨tailUnique, _⟩ := letNames joins decl tail unique
    exact SourcePath.call eq operands found code nonempty bound
      (calleeIH (by simpa using calleeUnique.2.1) [] (by simp [RuntimeJoins, Fir.LeanIR.Impure.findJoinPoint?]))
      (tailIH tailUnique actual lookupAgrees)
  | add eq operands found external bound leftArg rightArg next ih =>
    intro actual lookupAgrees
    rename_i env args leftValue rightValue metadata calleeEnv runtime left right joins tail final returned bytes decl target
    obtain ⟨tailUnique, sub⟩ := letNames joins decl tail unique
    obtain ⟨steps, destEnv, destJoins, destControl, rest, outcome, keeps⟩ := ih tailUnique actual lookupAgrees
    let staged := { pushBindFrame (sourceState program runtime env actual (.code (.let decl tail))) decl tail with
      control := .invokeName ``Nat.add #[leftValue, rightValue] }
    let waiting := { staged with env := calleeEnv, joins := [] }
    let request : ExternalRequest := {
      name := ``Nat.add, args := #[leftValue, rightValue],
      paramTypes := target.params.map (·.type), resultType := target.type }
    let response := semanticNaturalExternalResponse runtime (left + right)
    have arity := FirBlueprint.Targets.CoreFragment.bindParams_arity bound
    have enter := FirBlueprint.Targets.CoreFragment.invokeSaturated (state := staged) rfl found (by simp [arity]) bound
    rw [external] at enter
    have classified : coreStep staged = .external request waiting := enter
    have inputs : NatAddInputs request waiting.runtime left right := ⟨rfl, _, _, rfl, leftArg, rightArg⟩
    have invoked : executeStep validationExternals staged = .next (resumeExternal request waiting response) := by
      simp only [executeStep, classified, (validation_natAdd inputs).1]
      rfl
    exact ⟨steps + 1 + 1 + 1, destEnv, destJoins, destControl,
      .step (sourceStaged eq operands) (.step invoked (.step rfl rest)), outcome,
      fun id fresh => keeps id fun h => fresh ((sub.map FVarId.name).subset h)⟩
  | jump found operands bound =>
    intro actual lookupAgrees
    refine ⟨1, _, actual, _, .step ?_ (.refl _), .transfer _ found, fun _ _ => rfl⟩
    simp [executeStep, coreStep, sourceState, lookupAgrees _ _ found, operands, bound]
  | @pass decl joins runtime env continuation final outcome bytes _ outward ih =>
    intro actual lookupAgrees
    obtain ⟨_, enterUnique, _⟩ := FirBlueprint.Targets.JoinFragment.joinNames unique
    exact SourcePath.pass outward (ih enterUnique _ (actualJoinsExtend lookupAgrees decl))
  | @«catch» decl joins runtime env continuation middle destEnv entryBytes final outcome bodyBytes _ _ entryIH bodyIH =>
    intro actual lookupAgrees
    obtain ⟨_, enterUnique, bodyUnique⟩ := FirBlueprint.Targets.JoinFragment.joinNames unique
    exact SourcePath.catchTransfer unique lookupAgrees
      (entryIH enterUnique _ (actualJoinsExtend lookupAgrees decl)) (bodyIH bodyUnique)

/-- Every charged return derivation runs in the production LCNF interpreter
and produces the stated result, heap, world and external trace. -/
theorem JoinExecutionBudget.entryEvaluates
    {runtime final : RuntimeState} {env : Env} {value : Value} {bytes : Nat}
    {decl : LCNF.Decl .impure} {code : LCNF.Code .impure} {args : Array Value}
    (execution : JoinExecutionBudget program [] runtime env code final (.returned value) bytes)
    (source : JoinProgram program entry)
    (found : program.findDecl? entry = some decl) (bodyEq : decl.value = .code code)
    (bound : bindParams decl.params args = .ok env) :
    ExecEvaluates validationExternals (Fir.LeanIR.Impure.initialState program entry args runtime)
      { outcome := .returned value, heap := final.heap, world := final.world, trace := final.trace } := by
  have info := source.declarations decl (FirBlueprint.Targets.CoreFragment.targetMember found)
  have unique := info.2.1
  simp only [declBinders, bodyEq, List.map_append, List.nodup_append] at unique
  obtain ⟨count, destEnv, destJoins, destControl, ran, exit, _⟩ :=
    executionPreservesSource source execution (by simpa using unique.2.1) []
      (by simp [RuntimeJoins, Fir.LeanIR.Impure.findJoinPoint?])
  cases exit
  have enter := FirBlueprint.Targets.CoreFragment.invokeSaturated
    (state := Fir.LeanIR.Impure.initialState program entry args runtime) rfl found info.1 bound
  rw [bodyEq] at enter
  refine ⟨count + 1, _, .step ?_ ran, rfl⟩
  rw [executeStep, enter]
  rfl

namespace Examples

open private FirBlueprint.Targets.CoreFragment.emptyStore FirBlueprint.Targets.CoreFragment.Examples.natValue
  FirBlueprint.Targets.CoreFragment.Examples.immediateRelated FirBlueprint.Targets.CoreFragment.Examples.codeOf
  FirBlueprint.Targets.CoreFragment.Examples.evalOne FirBlueprint.Targets.CoreFragment.Examples.evalTwo
  FirBlueprint.Targets.CoreFragment.Examples.natArgument
  from FirBlueprint.Targets.CoreFragmentPreservation
open private FirBlueprint.Targets.CoreFragment.Examples.emptyExampleState
  FirBlueprint.Targets.CoreFragment.Examples.allocateExampleConstructor
  from FirBlueprint.Targets.CoreFragmentUniversal
open private FirBlueprint.Targets.JoinFragment.Examples.someInfo
  from FirBlueprint.Targets.JoinFragmentAcceptance
open private validationExternals from Fir.Validation.LCNF

private abbrev natValue := FirBlueprint.Targets.CoreFragment.Examples.natValue
private abbrev initialStore := FirBlueprint.Targets.CoreFragment.emptyStore
private abbrev codeOf := FirBlueprint.Targets.CoreFragment.Examples.codeOf

/-- Related source heaps for the immediate none tag and a one-field some cell. -/
def optionJoinAddOneRuntime (isSome : Bool) : RuntimeState :=
  if isSome then semanticConstructorResult {} FirBlueprint.Targets.JoinFragment.Examples.someInfo #[natValue 41] else {}

def optionJoinAddOneInput (isSome : Bool) : Value :=
  if isSome then .object (.heap 0) else natValue 0

def optionJoinAddOneResult (isSome : Bool) : Value :=
  natValue (if isSome then 42 else 1)

def optionJoinAddOneFinal (isSome : Bool) : RuntimeState :=
  NatFragment.additionRuntime (optionJoinAddOneRuntime isSome)
    (natValue (if isSome then 41 else 0)) (natValue 1) (if isSome then 42 else 1)

private theorem optionJoinAddOneExecution (isSome : Bool) :
    JoinExecutionBudget optionJoinAddOneProgram [] (optionJoinAddOneRuntime isSome)
      [(⟨`input⟩, optionJoinAddOneInput isSome)] (codeOf optionJoinAddOneProgram.decls[0])
      (optionJoinAddOneFinal isSome) (.returned (optionJoinAddOneResult isSome)) 0 := by
  cases isSome
  · refine .catch (middle := optionJoinAddOneRuntime false)
      (destEnv := [(⟨`selected⟩, natValue 0), (⟨`zero⟩, natValue 0), (⟨`input⟩, optionJoinAddOneInput false)])
      (entryBytes := 0) (bodyBytes := 0) ?_ ?_
    · refine .caseOf ⟨natValue 0, 0, rfl, rfl, rfl⟩
        (.literal (n := 0) (bytes := 0) rfl (.jump (values := #[natValue 0]) rfl ?_ rfl))
      exact FirBlueprint.Targets.CoreFragment.Examples.evalOne rfl
    · refine .literal (n := 1) (bytes := 0) rfl ?_
      refine .add (target := optionJoinAddOneProgram.decls[1]) (left := 0) (right := 1)
        (bytes := 0) rfl (FirBlueprint.Targets.CoreFragment.Examples.evalTwo rfl rfl) rfl rfl rfl
        (FirBlueprint.Targets.CoreFragment.Examples.natArgument _ (by decide))
        (FirBlueprint.Targets.CoreFragment.Examples.natArgument _ (by decide)) (.ret rfl)
  · refine .catch (middle := optionJoinAddOneRuntime true)
      (destEnv := [(⟨`selected⟩, natValue 41), (⟨`item⟩, natValue 41), (⟨`input⟩, optionJoinAddOneInput true)])
      (entryBytes := 0) (bodyBytes := 0) ?_ ?_
    · refine .caseOf ⟨optionJoinAddOneInput true, 1, rfl, rfl, rfl⟩
        (.proj rfl rfl rfl (.jump (values := #[natValue 41]) rfl ?_ rfl))
      exact FirBlueprint.Targets.CoreFragment.Examples.evalOne rfl
    · refine .literal (n := 1) (bytes := 0) rfl ?_
      refine .add (target := optionJoinAddOneProgram.decls[1]) (left := 41) (right := 1)
        (bytes := 0) rfl (FirBlueprint.Targets.CoreFragment.Examples.evalTwo rfl rfl) rfl rfl rfl
        (FirBlueprint.Targets.CoreFragment.Examples.natArgument _ (by decide))
        (FirBlueprint.Targets.CoreFragment.Examples.natArgument _ (by decide)) (.ret rfl)

/-- The production LCNF interpreter returns the expected value on each input. -/
theorem optionJoinAddOneEvaluates (isSome : Bool) :
    ExecEvaluates validationExternals
      (Fir.LeanIR.Impure.initialState optionJoinAddOneProgram optionJoinAddOneEntry
        #[optionJoinAddOneInput isSome] (optionJoinAddOneRuntime isSome))
      { outcome := .returned (optionJoinAddOneResult isSome)
        heap := (optionJoinAddOneFinal isSome).heap
        world := (optionJoinAddOneFinal isSome).world
        trace := (optionJoinAddOneFinal isSome).trace } := by
  exact (optionJoinAddOneExecution isSome).entryEvaluates optionJoinAddOneSource.1 rfl rfl rfl

private theorem optionTargetRun {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (preserves : PreservesWellFormedJoinExecution optionJoinAddOneProgram optionJoinAddOneEntry target hosts)
    (isSome : Bool) {initial : Wasm.Store Host} {witness : RefinementWitness} {word : Word32}
    (state : CoreState (optionJoinAddOneRuntime isSome) initial witness 0)
    (operand : ValueRel witness .tobject (.word32 word) (optionJoinAddOneInput isSome)) :
    ConcreteExportTerminatesWith hosts.env target.wasmModule optionJoinAddOneEntry.toString
      initial [physical word] (RefinedReturnPost (optionJoinAddOneFinal isSome) (optionJoinAddOneResult isSome) .tobject []) := by
  exact preserves (FirBlueprint.Targets.CoreFragment.CoreState.related state)
    (FirBlueprint.Targets.CoreFragment.CoreState.objects state)
    (FirBlueprint.Targets.CoreFragment.CoreState.installed state)
    (FirBlueprint.Targets.CoreFragment.CoreState.clear state) (.cons operand .nil)
    (FirBlueprint.Targets.CoreFragment.CoreState.budget state) rfl rfl rfl (optionJoinAddOneExecution isSome)

/-- Direct instantiation of the universal theorem for `some 41 ↦ 42` and
`none ↦ 1`. The two invocations use the same compiled export. -/
theorem optionJoinAddOnePreservation :
    ∃ symbolic target hosts,
      lowerSupported optionJoinAddOneProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      ∀ isSome : Bool, ∃ (initial : Wasm.Store Host) (word : Word32),
        ConcreteExportTerminatesWith hosts.env target.wasmModule optionJoinAddOneEntry.toString
          initial [physicalOfLane (.word32 word)]
          (RefinedReturnPost (optionJoinAddOneFinal isSome) (optionJoinAddOneResult isSome) .tobject []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    joinFragmentUniversalPreservation optionJoinAddOneSource.1 optionJoinAddOneSource.2
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro isSome
  cases isSome
  · have capacity : initialStore.host.runtime.heap.AddressSpaceBudget 0 := by
      constructor <;> decide +kernel
    exact ⟨_, _, optionTargetRun preserves false
      (FirBlueprint.Targets.CoreFragment.Examples.emptyExampleState capacity)
      (FirBlueprint.Targets.CoreFragment.Examples.immediateRelated _ (n := 0) (by decide))⟩
  · have capacity : initialStore.host.runtime.heap.AddressSpaceBudget
        (constructorAllocationBytes FirBlueprint.Targets.JoinFragment.Examples.someInfo + 0) := by
      constructor <;> decide +kernel
    obtain ⟨initial, word, witness, state, related⟩ :=
      FirBlueprint.Targets.CoreFragment.Examples.allocateExampleConstructor
        (info := FirBlueprint.Targets.JoinFragment.Examples.someInfo) (fields := #[natValue 41])
        (FirBlueprint.Targets.CoreFragment.Examples.emptyExampleState capacity)
        (by decide +kernel) (by decide +kernel)
        (.cons (FirBlueprint.Targets.CoreFragment.Examples.immediateRelated _ (n := 41) (by decide)) .nil)
    exact ⟨initial, word, optionTargetRun preserves true state related⟩

end Examples

end FirBlueprint.Targets.JoinFragment
