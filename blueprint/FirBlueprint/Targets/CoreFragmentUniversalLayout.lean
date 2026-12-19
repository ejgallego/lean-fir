import FirBlueprint.Targets.CoreFragmentPreservation
import FirTalos.Correctness.Exports

/-! Recover the source body, frame, and call indices of the actual Tier 2 pipeline. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.CoreFragment
open private FirBlueprint.Targets.CoreFragment.lowerCoreDeclaration
  FirBlueprint.Targets.CoreFragment.targetMember
  FirBlueprint.Targets.CoreFragment.lookupObjectRow
  FirBlueprint.Targets.CoreFragment.objectArgRows
  FirBlueprint.Targets.CoreFragment.compileArgsFromRows
  FirBlueprint.Targets.CoreFragment.compileNamedArgs
  FirBlueprint.Targets.CoreFragment.parameterABI
  FirBlueprint.Targets.CoreFragment.altBindersSublist
  FirBlueprint.Targets.CoreFragment.compilerCaseMode
  FirBlueprint.Targets.CoreFragment.compileCoreCaseTable from FirBlueprint.Targets.CoreFragmentLowering
open private FirBlueprint.Targets.CoreFragment.layoutExports
  FirBlueprint.Targets.CoreFragment.coreNamesNodup
  FirBlueprint.Targets.CoreFragment.declNameOfLookup
  FirBlueprint.Targets.CoreFragment.noImportForCode
  FirBlueprint.Targets.CoreFragment.importedDecl
  FirBlueprint.Targets.CoreFragment.importOfExtern
  FirBlueprint.Targets.CoreFragment.coreAdaptedFunctions
  FirBlueprint.Targets.CoreFragment.physicalLocalSlot
  FirBlueprint.Targets.CoreFragment.adaptCoreBody
  from FirBlueprint.Targets.CoreFragmentAcceptance
open FirBlueprint.Targets.NatFragment (additionImport)

namespace FirBlueprint.Targets.CoreFragment

variable {program : Fir.LeanIR.ImpureProgram} {entry : Name} {symbolic : Fir.Wasm.Module}
variable {target : FirTalos.AdaptedModule}

private theorem lowerFunctions (source : CoreProgram program entry)
    (lowered : lowerSupported program = .ok symbolic) :
    program.decls.filterMapM (lowerDecl program #[]) = .ok symbolic.functions := by
  have lowering : lower program = .ok symbolic := by
    cases checked : validateSupported program <;> cases ran : lower program <;>
      simp_all [lowerSupported, Bind.bind, Except.bind, pure, Except.pure]
  unfold lower lowerWithClosureTargetFilter at lowering
  simp only [coreCacheEmpty source, Option.map_none, ← show
    lowerDecl program #[] = lowerDeclWithClosureCandidates program #[] none from rfl,
    Bind.bind, Except.bind, pure, Except.pure] at lowering
  split at lowering <;> try contradiction
  rename_i fns collected
  split at lowering <;> try contradiction
  split at lowering <;> try contradiction
  cases lowering
  exact collected

private theorem filterMapM_member {α β ε : Type} {emit : α → Except ε (Option β)}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (ran : xs.filterMapM emit = .ok ys) (member : x ∈ xs) (one : emit x = .ok (some y)) :
    y ∈ ys := by
  induction xs generalizing ys with
  | nil => simp at member
  | cons a rest ih =>
    cases head : emit a with
    | error err => simp [List.filterMapM_cons, head, Bind.bind, Except.bind] at ran
    | ok val =>
      cases val <;> cases tail : rest.filterMapM emit <;>
        simp [List.filterMapM_cons, head, tail, Bind.bind, Except.bind, pure, Except.pure] at ran
      case none.ok tl =>
        subst ys
        rcases List.mem_cons.mp member with rfl | later
        · simp_all
        · exact ih tail later
      case some.ok val tl =>
        subst ys
        rcases List.mem_cons.mp member with rfl | later
        · simp_all
        · exact List.mem_cons_of_mem _ (ih tail later)

private theorem loweredMember (source : CoreProgram program entry)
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
    simpa using filterMapM_member eq member emitted

private theorem functionNamesUnique (source : CoreProgram program entry)
    (profile : CoreModule program symbolic) :
    (symbolic.functions.toList.map (·.name)).Nodup := by
  rw [profile.names]
  exact ((List.filter_sublist ..).map _).nodup (FirBlueprint.Targets.CoreFragment.coreNamesNodup source)

private theorem findFunction_exact (source : CoreProgram program entry)
    (profile : CoreModule program symbolic) {fn : Function} (member : fn ∈ symbolic.functions) :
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

private theorem codeImportAbsent (source : CoreProgram program entry)
    (profile : CoreModule program symbolic) {name : Name} {decl : LCNF.Decl .impure}
    (found : program.findDecl? name = some decl) {body : LCNF.Code .impure}
    (code : decl.value = .code body) :
    findImportTarget? symbolic (.declaration name) = none := by
  have absent := FirBlueprint.Targets.CoreFragment.noImportForCode source profile (FirBlueprint.Targets.CoreFragment.targetMember found) (by simp [isCodeDecl, code])
  rw [FirBlueprint.Targets.CoreFragment.declNameOfLookup found] at absent
  exact Array.findIdx?_eq_none_iff.mpr fun imp mem =>
    Bool.eq_false_iff.mpr (Array.find?_eq_none.mp absent imp mem)

/-- The compiler and adapter equations at one internal declaration, including
the numeric index used for direct calls and for its public export. -/
structure CoreDeclarationLayout (program : Fir.LeanIR.ImpureProgram)
    (symbolic : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (name : Name) (decl : LCNF.Decl .impure) (code : LCNF.Code .impure)
    (fn : Function) (wasm : Wasm.Function) (index : Nat) : Prop where
  profile : CoreFunction program decl fn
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

theorem coreDeclarationLayout (source : CoreProgram program entry)
    (canonical : CanonicalCoreProgram program) (profile : CoreModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic) (adapted : adapt symbolic = .ok target)
    {name : Name} {decl : LCNF.Decl .impure} (found : program.findDecl? name = some decl)
    {code : LCNF.Code .impure} (bodyEq : decl.value = .code code) :
    ∃ fn wasm index, CoreDeclarationLayout program symbolic target name decl code fn wasm index := by
  have member := FirBlueprint.Targets.CoreFragment.targetMember found
  obtain ⟨fn, loweredDecl, fnProfile⟩ :=
    FirBlueprint.Targets.CoreFragment.lowerCoreDeclaration source canonical member bodyEq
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
  obtain ⟨fs, selected, aligned⟩ := FirBlueprint.Targets.CoreFragment.coreAdaptedFunctions source profile
  have sameFns := Except.ok.inj (selected.symm.trans adaptedFns)
  subst fs
  have bound : i < symbolic.functions.toList.length := by
    simpa using (Array.getElem?_eq_some_iff.mp atIndex).choose
  have wasmBound : i < fns.length := by rwa [← aligned.length_eq]
  let wasm := fns[i]
  obtain ⟨tape, success, _⟩ := FirBlueprint.Targets.CoreFragment.adaptCoreBody source profile
    (profile.bodies fn present) []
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
    rw [FirBlueprint.Targets.CoreFragment.layoutExports profile]
    exact Array.mem_map.mpr ⟨fn, present, named⟩

theorem coreAdditionImport (profile : CoreModule program symbolic)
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
  have ext := FirBlueprint.Targets.CoreFragment.importOfExtern profile mem (by simp [isCodeDecl, external])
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
  obtain ⟨rowEq, _, _⟩ := FirBlueprint.Targets.CoreFragment.importedDecl profile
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

open Fir.LeanIR.ImpureHygiene (codeBinders paramIds)
open FirBlueprint.Targets.NatFragment (objectRows)

/-- Static information needed to expose the next instruction sequence in the
production compiler, including the compiler's assignment of local kinds. -/
structure CorePrepared (program : Fir.LeanIR.ImpureProgram) (fn : Function)
    (scope : Scope) (code : LCNF.Code .impure) : Prop where
  valid : CoreCode program scope code
  typed : checkCoreAnnotations code = true
  covers : ∀ id, id.name ∈ scope.vars ++ (codeBinders code).map (·.name) →
    ∃ kind, ObjectLocal (functionBindings fn) (id, kind)

theorem CoreDeclarationLayout.prepared {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : CoreDeclarationLayout program symbolic target name decl code fn wasm index)
    (source : CoreProgram program entry) (canonical : CanonicalCoreProgram program)
    (found : program.findDecl? name = some decl) (bodyEq : decl.value = .code code) :
    CorePrepared program fn { vars := (paramIds decl.params).map (·.name) } code := by
  have member := FirBlueprint.Targets.CoreFragment.targetMember found
  have valid := (source.declarations decl member).2.2
  have typed := (canonical decl member).2.2
  have names : (functionBindings fn).map (·.fst.name) =
      (paramIds decl.params).map (·.name) ++ (codeBinders code).map (·.name) := by
    simp [functionBindings, layout.profile.params, objectRows, List.map_map, Function.comp_def,
      show (fn.locals.toList.map (·.fst.name)) = (codeBinders code).map (·.name) by
        simpa [bodyEq] using layout.profile.locals]
  refine ⟨by simpa [bodyEq] using valid, by simpa [bodyEq] using typed, ?_⟩
  intro id mem
  apply FirBlueprint.Targets.CoreFragment.lookupObjectRow
  · simpa only [functionBindings, Array.toList_append] using layout.profile.objectLocals
  · rwa [names]

theorem CorePrepared.compiles {scope : Scope} {code : LCNF.Code .impure} {fn : Function}
    (prepared : CorePrepared program fn scope code) (source : CoreProgram program entry)
    (canonical : CanonicalCoreProgram program) :
    ∃ body, compileCode { program, localKinds := functionBindings fn } code = .ok body ∧
      CoreBody program (functionBindings fn) (fun _ => True) body :=
  compileCoreBody source canonical rfl prepared.valid prepared.typed prepared.covers

theorem CorePrepared.letParts {scope : Scope} {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} (prepared : CorePrepared program fn scope (.let binder tail)) :
    CoreLet program scope binder.value ∧ binder.type = LCNF.ImpureType.tobject ∧
    CorePrepared program fn (scope.bind program binder) tail := by
  obtain ⟨typed, annotated⟩ := coreAnnotations_let prepared.typed
  cases prepared.valid with
  | letBind val next =>
    exact ⟨val, typed, next, annotated, fun id mem =>
      prepared.covers id (by simpa [Scope.bind, codeBinders, or_comm, or_left_comm] using mem)⟩

theorem CorePrepared.caseArms {scope : Scope} {fn : Function} {cases : LCNF.Cases .impure}
    (prepared : CorePrepared program fn scope (.cases cases)) :
    cases.discr.name ∈ scope.vars ∧ CoreCaseTable cases.alts.toList ∧
      ∀ alt ∈ cases.alts.toList, CorePrepared program fn scope alt.getCode := by
  obtain ⟨_, annotated⟩ := coreAnnotations_cases prepared.typed
  cases prepared.valid with
  | cases discr table branches =>
    refine ⟨discr, table, fun alt mem => ⟨branches alt mem, annotated alt mem, ?_⟩⟩
    intro id occurs
    apply prepared.covers id
    rw [codeBinders]
    rcases List.mem_append.mp occurs with old | new
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ (((FirBlueprint.Targets.CoreFragment.altBindersSublist mem).map FVarId.name).subset new)

theorem coreLocalSlot {fn : Function} {id : FVarId} {kind : AbiKind}
    (read : ObjectLocal (functionBindings fn) (id, kind)) :
    ∃ slot, findFVar? (functionBindings fn) id = some slot := by
  have h := FirBlueprint.Targets.CoreFragment.physicalLocalSlot
    read.1
  exact ⟨h.choose, h.choose_spec.1⟩

/-- Connect each source operand to the actual numeric local used to read it. -/
inductive CoreReads (fn : Function) : List (LCNF.Arg .impure) → List Nat → Prop where
  | nil : CoreReads fn [] []
  | cons {id : FVarId} {slot : Nat} {args : List (LCNF.Arg .impure)} {slots : List Nat}
      (read : findFVar? (functionBindings fn) id = some slot) (rest : CoreReads fn args slots) :
    CoreReads fn (.fvar id :: args) (slot :: slots)

private theorem adaptRows {fn : Function} (rows : LocalKinds) (labels : LabelContext)
    (read : ∀ row ∈ rows, ObjectLocal (functionBindings fn) row) :
    ∃ slots, CoreReads fn (rows.map (fun row => .fvar row.1)) slots ∧
      instructions symbolic fn labels (readInstructions rows) =
        .ok (slots.map Wasm.Instruction.localGet) := by
  induction rows with
  | nil => exact ⟨[], .nil, by simp [readInstructions, instructions, pure, Except.pure]⟩
  | cons row rest ih =>
    obtain ⟨i, slot⟩ := coreLocalSlot (read row (by simp))
    obtain ⟨slots, linked, encoded⟩ := ih fun row member => read row (List.mem_cons_of_mem _ member)
    exact ⟨i :: slots, .cons slot linked, by
      change instructions symbolic fn labels (.localGet row.1 :: readInstructions rest) = _
      simp [instructions, instruction_localGet slot, encoded, Bind.bind, Except.bind, pure, Except.pure]⟩

/-- A let prefix uses the named operands and the same call target and result
local as its symbolic instructions. Successful adaptation resolves the
call index and the numeric destination before exposing the continuation. -/
theorem coreLetNumeric {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {scope : Scope} {labels : LabelContext}
    {tape : List Instruction} {body : Wasm.Program} {targetCall : CallTarget}
    {args : List (LCNF.Arg .impure)} {rows : LocalKinds}
    (prepared : CorePrepared program fn scope (.let binder tail))
    (source : CoreProgram program entry) (canonical : CanonicalCoreProgram program)
    (argRows : args = rows.map (fun row => .fvar row.1))
    (reads : ∀ row ∈ rows, ObjectLocal (functionBindings fn) row)
    (head : compileLetValue { program, localKinds := functionBindings fn } binder =
      .ok (readInstructions rows ++ [.call targetCall]))
    (compiled : compileCode { program, localKinds := functionBindings fn } (.let binder tail) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ∃ slots callee dest tailTape tailBody,
      CoreReads fn args slots ∧ callIndex? symbolic targetCall = some callee ∧
      findFVar? (functionBindings fn) binder.fvarId = some dest ∧
      compileCode { program, localKinds := functionBindings fn } tail = .ok tailTape ∧
      instructions symbolic fn labels tailTape = .ok tailBody ∧
      body = slots.map Wasm.Instruction.localGet ++ .call callee :: .localSet dest :: tailBody := by
  obtain ⟨tailTape, compiledTail, _⟩ := prepared.letParts.2.2.compiles source canonical
  have same := Except.ok.inj (compiled.symm.trans (compileCode_let head compiledTail))
  have expression : tape = readInstructions rows ++ .call targetCall :: .localSet binder.fvarId :: tailTape := by
    simpa [List.append_assoc] using same
  rw [expression, instructions_append] at adapted
  obtain ⟨slots, linked, numeric⟩ := adaptRows (symbolic := symbolic) rows labels reads
  rw [numeric] at adapted
  obtain ⟨kind, read⟩ := prepared.covers binder.fvarId (by simp [codeBinders])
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

theorem coreConstructorRows {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {scope : Scope} {info : LCNF.CtorInfo} {args : Array (LCNF.Arg .impure)}
    (prepared : CorePrepared program fn scope (.let binder tail)) (eq : binder.value = .ctor info args) :
    ∃ rows : LocalKinds, args.toList = rows.map (fun row => .fvar row.1) ∧
      (∀ row ∈ rows, ObjectLocal (functionBindings fn) row) ∧ ObjectConstructor info args.size ∧
      compileLetValue { program, localKinds := functionBindings fn } binder =
        .ok (readInstructions rows ++ [.call (.runtime (.allocCtor info (rows.map Prod.snd).toArray .tobject))]) := by
  obtain ⟨valid, typed, _⟩ := prepared.letParts
  rw [eq] at valid
  cases valid with
  | ctor layout operands =>
    obtain ⟨rows, argRows, reads⟩ := FirBlueprint.Targets.CoreFragment.objectArgRows operands
      (fun id mem => prepared.covers id (List.mem_append_left _ mem))
    exact ⟨rows, argRows, reads, layout, compileCoreCtor typed eq layout
      (FirBlueprint.Targets.CoreFragment.compileArgsFromRows argRows reads)⟩

theorem coreCallRows {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {scope : Scope} {name : Name} {args : Array (LCNF.Arg .impure)}
    (prepared : CorePrepared program fn scope (.let binder tail)) (source : CoreProgram program entry)
    (canonical : CanonicalCoreProgram program) (eq : binder.value = .fap name args)
    {decl : LCNF.Decl .impure} (found : program.findDecl? name = some decl) :
    ∃ rows : LocalKinds, args.toList = rows.map (fun row => .fvar row.1) ∧
      (∀ row ∈ rows, ObjectLocal (functionBindings fn) row) ∧
      compileLetValue { program, localKinds := functionBindings fn } binder =
        .ok (readInstructions rows ++ [.call (.declaration name)]) := by
  obtain ⟨valid, typed, _⟩ := prepared.letParts
  rw [eq] at valid
  cases valid with
  | call call operands =>
    have arity : 0 < args.size ∧ args.size = decl.params.size := by simpa [CoreCall, found] using call
    obtain ⟨rows, argRows, reads⟩ := FirBlueprint.Targets.CoreFragment.objectArgRows operands
      (fun id mem => prepared.covers id (List.mem_append_left _ mem))
    have abi := FirBlueprint.Targets.CoreFragment.parameterABI source canonical
      (FirBlueprint.Targets.CoreFragment.targetMember found)
    exact ⟨rows, argRows, reads, compileCoreCall typed eq found arity.1
      (FirBlueprint.Targets.CoreFragment.compileNamedArgs abi argRows reads arity.2)⟩

/-- The selected numeric case path, ending at the exact adapted arm. -/
inductive CoreCasePath (program : Fir.LeanIR.ImpureProgram) (symbolic : Fir.Wasm.Module)
    (fn : Function) (id : FVarId) (tag : Nat) (arm : LCNF.Code .impure) :
    LabelContext → Wasm.Program → Prop where
  | arm {labels tape body}
      (compiled : compileCode { program, localKinds := functionBindings fn } arm = .ok tape)
      (adapted : instructions symbolic fn labels tape = .ok body) :
      CoreCasePath program symbolic fn id tag arm labels body
  | test {labels slot callee expected yes no}
      (read : findFVar? (functionBindings fn) id = some slot)
      (called : callIndex? symbolic (.runtime .getTag) = some callee)
      (fits : expected < UInt64.size)
      (next : CoreCasePath program symbolic fn id tag arm (none :: labels)
        (if tag = expected then yes else no)) :
      CoreCasePath program symbolic fn id tag arm labels
        [.localGet slot, .call callee, .constI64 (UInt64.ofNat expected), .eqI64, .iff 0 0 yes no]

private theorem chooseAlt_ctor (tag : Nat) (info : LCNF.CtorInfo) (body : LCNF.Code .impure)
    (rest : List (LCNF.Alt .impure)) :
    chooseAlt tag (.ctorAlt info body :: rest) =
      if tag = info.cidx then some body else chooseAlt tag rest := by
  by_cases same : tag = info.cidx <;>
    simp [chooseAlt, findCtorAlt, findDefaultAlt, same, Ne.symm]

theorem coreCaseNumeric {fn : Function} {scope : Scope} {cases : LCNF.Cases .impure}
    {arm : LCNF.Code .impure} {tag : Nat} {labels : LabelContext}
    {tape : List Instruction} {body : Wasm.Program}
    (prepared : CorePrepared program fn scope (.cases cases))
    (source : CoreProgram program entry) (canonical : CanonicalCoreProgram program)
    (chosen : chooseAlt tag cases.alts.toList = some arm)
    (compiled : compileCode { program, localKinds := functionBindings fn } (.cases cases) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    CorePrepared program fn scope arm ∧
      CoreCasePath program symbolic fn cases.discr tag arm labels body := by
  obtain ⟨discr, table, branches⟩ := prepared.caseArms
  obtain ⟨kind, read⟩ := prepared.covers cases.discr (List.mem_append_left _ discr)
  let context : Context := { program, localKinds := functionBindings fn }
  have compileArms (alts : List (LCNF.Alt .impure))
      (ready : ∀ alt ∈ alts, CorePrepared program fn scope alt.getCode) :
      ∀ alt ∈ alts, ∃ code, compileCode context alt.getCode = .ok code ∧
        CoreBody program (functionBindings fn) (fun _ => True) code :=
    fun alt mem => (ready alt mem).compiles source canonical
  obtain ⟨fallback, code, fallbackEq, chainEq, _⟩ :=
    FirBlueprint.Targets.CoreFragment.compileCoreCaseTable (context := context) read table
      (compileArms _ branches)
  have actual := Except.ok.inj (compiled.symm.trans (compileCode_cases fallbackEq chainEq))
  subst tape
  suffices path : ∀ (alts : List (LCNF.Alt .impure)), CoreCaseTable alts →
      (∀ alt ∈ alts, CorePrepared program fn scope alt.getCode) →
      ∀ {fallback code : List Instruction} {labels : LabelContext} {body : Wasm.Program},
      compileCaseFallback context alts = .ok fallback →
      compileCaseChain context cases.discr alts fallback = .ok code →
      instructions symbolic fn labels code = .ok body →
      chooseAlt tag alts = some arm →
      CorePrepared program fn scope arm ∧ CoreCasePath program symbolic fn cases.discr tag arm labels body by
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
      have restReady : ∀ alt ∈ rest, CorePrepared program fn scope alt.getCode :=
        fun other mem => ready other (List.mem_cons_of_mem _ mem)
      have restFallback : compileCaseFallback context rest = .ok fallback := by
        simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt] using fallbackEq
      obtain ⟨newFallback, noTape, newFallbackEq, noChain, _⟩ :=
        FirBlueprint.Targets.CoreFragment.compileCoreCaseTable (context := context) read tailTable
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
        rw [chooseAlt_ctor] at chosen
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

end FirBlueprint.Targets.CoreFragment
