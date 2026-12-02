import FirBlueprint.Targets.ScalarFragmentUniversal

/-! Dynamic preservation for the mixed scalar ABI, with guards on the
particular operands reached by an execution. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos (AdaptedModule LabelContext findFVar? instructions instruction callIndex?
  findImportTarget? findFunctionTarget? functionTerminal adapt)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.ScalarFragment
open FirBlueprint.Targets.CoreFragment (AllObjectFields constructorHostStep objectProjectionHostStep literalHostStep)
open FirBlueprint.Contracts.CoreFragment (ObjectConstructor)

open private FirBlueprint.Targets.ScalarFragment.scalarKind
  ScalarKindMatches ScalarCoverage ScalarReads ScalarCoverage.extend
  letScopeParts declParts callParts caseParts paramScopeList
  scalarCheckedAbi scalarLetKinds matchingSelf matchingObject matchingScalar matchingCompatible
  scalarReadArgs scalarCompileArgs scalarCompileNamedArgs scalarCompileLocals selectedScalarResult
  scalarCompileBody scalarCompileCaseTable scalarModeBound
  scalarAdaptedFunctions scalarPhysicalKind scalarParamRow
  ScalarModule.functionNamesUnique ScalarModule.imports scalarNumericSlot
  from FirBlueprint.Targets.ScalarFragmentUniversalLowering
open FirBlueprint.Targets.CoreFragment (compileCoreCtor compileCoreProj compileCoreReturn compileCoreLiteral readInstructions)
open private FirBlueprint.Targets.CoreFragment.targetMember from FirBlueprint.Targets.CoreFragmentLowering
open private FirBlueprint.Targets.CoreFragment.declNameOfLookup
  FirBlueprint.Targets.CoreFragment.runtimeKeyMember
  from FirBlueprint.Targets.CoreFragmentAcceptance
open private FirBlueprint.Targets.CoreFragment.filterMapM_member
  FirBlueprint.Targets.CoreFragment.chooseAlt_ctor
  from FirBlueprint.Targets.CoreFragmentUniversalLayout
open private FirBlueprint.Targets.CoreFragment.AllObjectFields.alloc
  FirBlueprint.Targets.CoreFragment.AllObjectFields.literal
  FirBlueprint.Targets.CoreFragment.AllObjectFields.constructor
  FirBlueprint.Targets.CoreFragment.AllObjectFields.projection
  FirBlueprint.Targets.CoreFragment.clearFailure_eq FirBlueprint.Targets.CoreFragment.wpDirectLet
  from FirBlueprint.Targets.CoreFragmentUniversal
open private FirBlueprint.Targets.CoreFragment.relatedWord
  FirBlueprint.Targets.CoreFragment.wpHostLet FirBlueprint.Targets.CoreFragment.wpTagReturn
  FirBlueprint.Targets.CoreFragment.resolvedContracts
  from FirBlueprint.Targets.CoreFragmentPreservation
open private FirBlueprint.Targets.CoreFragment.bindParams_arity from FirBlueprint.Targets.CoreFragmentExecution
open private FirTalos.Concrete.lookup_eq_some_mem FirTalos.Concrete.bindParamPairsFold_eq
  FirTalos.Concrete.findFVar?_append_eq_some_of_getElem?
  from FirTalos.ConcreteReuseCapacityCacheCorrectness

namespace FirBlueprint.Targets.ScalarFragment

/-- The concrete charge of a successful box is zero for an immediate,
the promoted-tag extent for a large tagged payload, or the boxed-object extent. -/
def scalarBoxAllocationBytes : Value → Nat
  | .object (.tagged payload) => naturalAllocationBytes payload.toNat
  | _ => boxScalarAllocationBytes

/-- A successful execution with the allocation charge of its executed lets. The unbox premise concerns the actual operand and runtime.
Calls charge both the callee and the resumed caller. -/
inductive ScalarExecutionBudget (program : ImpureProgram) :
    RuntimeState → Env → LCNF.Code .impure → RuntimeState → Value → Nat → Prop where
  | ret {id : FVarId} (found : lookup env id = some value) :
      ScalarExecutionBudget program runtime env (.return id) runtime value 0
  | lit (source : decl.value = .lit literalValue)
      (next : ScalarExecutionBudget program (literal runtime literalValue).1
        (bind env decl.fvarId (literal runtime literalValue).2) tail final result bytes) :
      ScalarExecutionBudget program runtime env (.let decl tail) final result
        (directLetAllocationCost decl + bytes)
  | ctor (source : decl.value = .ctor info args)
      (operands : evalArgs env args = .ok fields)
      (allocated : allocCtor runtime info fields = .ok (middle, value))
      (next : ScalarExecutionBudget program middle (bind env decl.fvarId value)
        tail final result bytes) :
      ScalarExecutionBudget program runtime env (.let decl tail) final result
        (constructorAllocationBytes info + bytes)
  | proj {id : FVarId} (source : decl.value = .oproj index id)
      (found : lookup env id = some object)
      (projected : getObjectField runtime object index = .ok value)
      (next : ScalarExecutionBudget program runtime (bind env decl.fvarId value)
        tail final result bytes) :
      ScalarExecutionBudget program runtime env (.let decl tail) final result bytes
  | box {id : FVarId} (source : decl.value = .box type id)
      (found : lookup env id = some scalar)
      (boxed : Fir.LeanIR.Impure.box runtime type scalar = .ok (middle, value))
      (next : ScalarExecutionBudget program middle (bind env decl.fvarId value)
        tail final result bytes) :
      ScalarExecutionBudget program runtime env (.let decl tail) final result
        (scalarBoxAllocationBytes value + bytes)
  | unbox {id : FVarId} (source : decl.value = .unbox id)
      (found : lookup env id = some object)
      (unboxed : Fir.LeanIR.Impure.unbox runtime decl.type object = .ok value)
      (guard : ∀ kind : BoxedScalarKind, decl.type = kind.semanticType →
        SourceUnboxKindCompatible runtime kind object)
      (next : ScalarExecutionBudget program runtime (bind env decl.fvarId value)
        tail final result bytes) :
      ScalarExecutionBudget program runtime env (.let decl tail) final result bytes
  | caseOf (selected : SourceCaseResult runtime env cases arm)
      (next : ScalarExecutionBudget program runtime env arm final value bytes) :
      ScalarExecutionBudget program runtime env (.cases cases) final value bytes
  | call {target : LCNF.Decl .impure} (source : decl.value = .fap name args)
      (operands : evalArgs env args = .ok values)
      (found : program.findDecl? name = some target)
      (code : target.value = .code body)
      (bound : bindParams target.params values = .ok calleeEnv)
      (callee : ScalarExecutionBudget program runtime calleeEnv body middle value calleeBytes)
      (next : ScalarExecutionBudget program middle (bind env decl.fvarId value)
        tail final result bytes) :
      ScalarExecutionBudget program runtime env (.let decl tail) final result (calleeBytes + bytes)

variable {program : ImpureProgram} {entryName : Name} {symbolic : Fir.Wasm.Module}
variable {target : AdaptedModule} {hosts : ResolvedHosts}
variable {decl : LCNF.Decl .impure} {scope : Scope} {result : ScalarAbi}
variable {fn : Function} {code : LCNF.Code .impure}

private abbrev contextOf (program : ImpureProgram) (fn : Function) : Context :=
  { program, localKinds := functionBindings fn }

private structure ScalarPrepared (program : ImpureProgram) (fn : Function) (result : ScalarAbi)
    (scope : Scope) (code : LCNF.Code .impure) : Prop where
  typed : ScalarCode program result scope code
  covers : ScalarCoverage (functionBindings fn) scope
  aligned : ConcreteResidualLocalAlignment (contextOf program fn) program code

private theorem ScalarPrepared.compiles (source : ScalarProgram program entryName)
    (prepared : ScalarPrepared program fn result scope code) :
    ∃ tape, compileCode (contextOf program fn) code = .ok tape := by
  obtain ⟨tape, compiled, _⟩ :=
    scalarCompileBody source prepared.typed (matchingSelf result) prepared.covers prepared.aligned
  exact ⟨tape, compiled⟩

private theorem ScalarPrepared.letParts {binder : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    (prepared : ScalarPrepared program fn result scope (.let binder tail)) :
    ∃ abi kind,
      scalarAbi? binder.type = some abi ∧ letAbi? program scope abi binder.value = some abi ∧
      effectiveLetValueKind program binder = .ok kind ∧
      findLocalKind? (functionBindings fn) binder.fvarId = some kind ∧
      ScalarPrepared program fn result ((binder.fvarId.name, abi) :: scope) tail := by
  cases prepared.typed with
  | letBind bound next =>
    obtain ⟨abi, declaration, value, rfl⟩ := letScopeParts bound
    obtain ⟨_, kind, _, effective, matched⟩ := scalarLetKinds declaration value
    have dest := prepared.aligned.letHead effective
    have found : findLocalKind? (functionBindings fn) binder.fvarId = some kind := by
      unfold getLocal at dest
      split at dest <;> simp_all
    exact ⟨abi, kind, declaration, value, effective, found, next,
      ScalarCoverage.extend prepared.covers found matched, prepared.aligned.letContinuation effective⟩

private theorem scalarFunctionsLowered (source : WellTypedScalarProgram program entryName)
    (lowered : lowerSupported program = .ok symbolic) :
    program.decls.filterMapM (lowerDeclWithClosureCandidates program #[] none) =
      .ok symbolic.functions := by
  have lowering : lower program = .ok symbolic := by
    cases checked : validateSupported program <;> cases ran : lower program <;>
      simp_all [lowerSupported, Bind.bind, Except.bind, pure, Except.pure]
  unfold lower lowerWithClosureTargetFilter at lowering
  simp only [scalarCacheEmpty source.toScalarProgram, Option.map_none,
    Bind.bind, Except.bind, pure, Except.pure] at lowering
  split at lowering <;> try contradiction
  rename_i fns collected
  split at lowering <;> try contradiction
  split at lowering <;> try contradiction
  cases lowering
  exact collected

private theorem findScalarFunction (source : ScalarProgram program entryName)
    (profile : ScalarModule program symbolic) {fn : Function} (member : fn ∈ symbolic.functions) :
    ∃ i, symbolic.functions.findIdx? (·.name == fn.name) = some i ∧
      symbolic.functions[i]? = some fn := by
  obtain ⟨index, inBounds, atIndex⟩ := Array.mem_iff_getElem.mp member
  refine ⟨index, Array.findIdx?_eq_some_iff_getElem.mpr ⟨inBounds, by simp [atIndex], ?_⟩,
    (Array.getElem?_eq_getElem inBounds).trans (congrArg some atIndex)⟩
  intro j lt
  have inRange : j < symbolic.functions.size := Nat.lt_trans lt inBounds
  by_contra same
  have eq : symbolic.functions[j].name = fn.name := by simpa using same
  have sameIndex : j = index := List.nodup_iff_eq_of_getElem_eq.mp
    (ScalarModule.functionNamesUnique profile source) j index
    (by simpa using inRange) (by simpa using inBounds) (by simpa [atIndex] using eq)
  exact (Nat.ne_of_lt lt) sameIndex

private theorem mapM_function_at {xs : List Function} {ys : List Wasm.Function}
    {i : Nat} {f : Function} {g : Wasm.Function}
    (adapted : xs.mapM (FirTalos.function symbolic) = .ok ys)
    (atSource : xs[i]? = some f) (atTarget : ys[i]? = some g) :
    FirTalos.function symbolic f = .ok g := by
  induction xs generalizing ys i with
  | nil => simp at atSource
  | cons hd tl ih =>
    cases step : FirTalos.function symbolic hd <;>
      cases next : tl.mapM (FirTalos.function symbolic) <;>
      simp [List.mapM_cons, step, next, Bind.bind, Except.bind, pure, Except.pure] at adapted
    subst ys
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atSource atTarget
      subst f
      subst g
      exact step
    | succ i => exact ih next (by simpa using atSource) (by simpa using atTarget)

private structure ScalarDeclarationLayout
    (program : ImpureProgram) (symbolic : Fir.Wasm.Module) (target : AdaptedModule)
    (name : Name) (decl : LCNF.Decl .impure) (code : LCNF.Code .impure)
    (scope : Scope) (result : ScalarAbi) (fn : Function) (wasm : Wasm.Function) (index : Nat) : Prop where
  paramScope : paramScope? decl = some scope
  resultType : scalarAbi? decl.type = some result
  paramRows : fn.params = (scope.map scalarParamRow).toArray
  unique : ((functionBindings fn).map (·.fst.name)).Nodup
  prepared : ScalarPrepared program fn result scope code
  compiled : compileCode (contextOf program fn) code = .ok fn.body
  adapted : ∃ body, instructions symbolic fn [] fn.body = .ok body ∧
    wasm.body = body ++ functionTerminal symbolic fn
  params : wasm.params = fn.params.toList.map (FirTalos.abiKind ∘ Prod.snd)
  locals : wasm.locals = fn.locals.toList.map (FirTalos.abiKind ∘ Prod.snd)
  results : wasm.results = [FirTalos.abiKind (FirBlueprint.Targets.ScalarFragment.scalarKind result)]
  called : callIndex? symbolic (.declaration name) = some index
  defined : target.wasmModule.imports[index]? = none
  found : target.wasmModule.funcs[index - target.wasmModule.imports.length]? = some wasm
  exported : target.wasmModule.findExport name.toString = some index

private theorem scalarDeclarationLayout (source : WellTypedScalarProgram program entryName)
    (profile : ScalarModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic) (adapted : adapt symbolic = .ok target)
    {name : Name} (found : program.findDecl? name = some decl) (codeEq : decl.value = .code code) :
    ∃ scope result fn wasm index, ScalarDeclarationLayout program symbolic target
      name decl code scope result fn wasm index := by
  have member := FirBlueprint.Targets.CoreFragment.targetMember found
  obtain ⟨body, scope, result, bodyEq, params, type, typed⟩ :=
    declParts (source.declarations decl member)
  have sameBody := LCNF.DeclValue.code.inj (bodyEq.symm.trans codeEq)
  subst body
  obtain ⟨locals, updates, parameters, ⟨raw, collected, refined⟩, effective, unique, start, lookup⟩ :=
    scalarCompileLocals source.toScalarProgram member codeEq params typed
  obtain ⟨kind, selected, matched⟩ := selectedScalarResult type
  let context : Context := {program, localKinds := scope.map scalarParamRow ++ locals}
  have aligned : ConcreteResidualLocalAlignment context program code := by
    refine .intro updates effective ?_
    intro id kind member
    simp [getLocal, context, lookup (id, kind) member]
  have covers : ScalarCoverage context.localKinds scope := fun id abi typed =>
    ⟨FirBlueprint.Targets.ScalarFragment.scalarKind abi, start id abi typed, matchingSelf abi⟩
  obtain ⟨tape, compiled, _⟩ :=
    scalarCompileBody source.toScalarProgram typed matched covers aligned
  let fn : Function := {
    name := decl.name
    params := (scope.map scalarParamRow).toArray
    locals := locals.toArray
    results := #[kind]
    body := tape }
  have emitted : lowerDeclWithClosureCandidates program #[] none decl = .ok (some fn) := by
    simp only [lowerDeclWithClosureCandidates, codeEq, parameters, collected, refined, List.reverse_reverse,
      selected, Bind.bind, Except.bind, pure, Except.pure]
    rw [compiled]
  have localRows : functionBindings fn = context.localKinds := by simp [fn, context, functionBindings]
  have inModule : fn ∈ symbolic.functions := by
    have ran := scalarFunctionsLowered source lowered
    rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray] at ran
    cases eq : program.decls.toList.filterMapM (lowerDeclWithClosureCandidates program #[] none) with
    | error e => simp [eq] at ran
    | ok fs =>
      simp [eq] at ran
      rw [← ran]
      simpa using FirBlueprint.Targets.CoreFragment.filterMapM_member eq member emitted
  obtain ⟨i, idx, atIndex⟩ := findScalarFunction source.toScalarProgram profile inModule
  have named : fn.name = name := FirBlueprint.Targets.CoreFragment.declNameOfLookup found
  rw [named] at idx
  obtain ⟨fns, adaptedFns, targetEq⟩ := adapt_preserves_module_layout adapted
  obtain ⟨fs, selectedFns, relatedFns⟩ := scalarAdaptedFunctions source.toScalarProgram profile
  have sameFns := Except.ok.inj (selectedFns.symm.trans adaptedFns)
  subst fs
  have bound : i < symbolic.functions.toList.length := by
    simpa using (Array.getElem?_eq_some_iff.mp atIndex).choose
  have wasmBound : i < fns.length := by rwa [← relatedFns.length_eq]
  let wasm := fns[i]
  have wasmAt : fns[i]? = some wasm := List.getElem?_eq_getElem wasmBound
  have actualFn := mapM_function_at adaptedFns (by simpa using atIndex) wasmAt
  have actual : ∃ body, instructions symbolic fn [] fn.body = .ok body ∧
      wasm = {
        params := fn.params.toList.map (FirTalos.abiKind ∘ Prod.snd),
        locals := fn.locals.toList.map (FirTalos.abiKind ∘ Prod.snd),
        results := fn.results.toList.map FirTalos.abiKind,
        body := body ++ functionTerminal symbolic fn} := by
    cases numeric : instructions symbolic fn [] fn.body with
    | error err => simp [FirTalos.function, numeric, Bind.bind, Except.bind] at actualFn
    | ok body =>
      exact ⟨body, rfl, by simpa [FirTalos.function, numeric, Function.comp_def,
        Bind.bind, Except.bind, pure, Except.pure] using actualFn.symm⟩
  obtain ⟨body, numeric, actual⟩ := actual
  have noImport : findImportTarget? symbolic (.declaration name) = none := by
    apply Array.findIdx?_eq_none_iff.mpr
    intro imp member
    rw [ScalarModule.imports profile] at member
    obtain ⟨_, _, rfl⟩ := FirBlueprint.Targets.CoreFragment.runtimeKeyMember member
    rfl
  let index := symbolic.imports.size + i
  have lengthImp := adapt_preserves_import_count adapted
  refine ⟨scope, result, fn, wasm, index, params, type, rfl, localRows ▸ unique,
    ⟨typed, localRows ▸ covers, ?_⟩, ?_, ⟨body, numeric, by rw [actual]⟩,
    by rw [actual], by rw [actual], ?_, ?_, ?_, ?_, ?_⟩
  · have eq : contextOf program fn = context := congrArg (fun rows => ({program, localKinds := rows} : Context)) localRows
    exact eq.symm ▸ aligned
  · simpa only [contextOf, localRows] using compiled
  · simp [actual, fn, scalarPhysicalKind (AbiKind.leanCompatible_of_refines matched)]
  · simp [callIndex?, findFunctionTarget?, noImport, idx, index]
  · apply List.getElem?_eq_none
    simp [index, lengthImp]
  · rw [lengthImp, show index - symbolic.imports.size = i by simp [index], targetEq]
    exact wasmAt
  · apply adapt_findExport_of_sourceExport adapted _ idx
    rw [profile.shape]
    exact Array.mem_map.mpr ⟨fn, inModule, named⟩

/-- The stable ABI of an object binder is its canonical object lane. The
compiler can also refine its representation to an object-family subkind. -/
private def scalarCarrier (kind : AbiKind) : AbiKind :=
  if kind.isObjectLike then .tobject else kind

private theorem scalarCarrier_eq {abi : ScalarAbi} {kind : AbiKind}
    (matched : ScalarKindMatches abi kind) : scalarCarrier kind = FirBlueprint.Targets.ScalarFragment.scalarKind abi := by
  cases abi <;> cases kind <;> first | rfl | cases matched

/-- Related argument lists in source order. The ABI row is obtained from
the callee's parameter annotations. -/
inductive ScalarArguments (witness : RefinementWitness) :
    List ScalarAbi → List Wasm.Value → List Value → Prop where
  | nil : ScalarArguments witness [] [] []
  | cons (head : PhysicalValueRel witness (FirBlueprint.Targets.ScalarFragment.scalarKind abi) physical value)
      (tail : ScalarArguments witness abis physicals values) :
      ScalarArguments witness (abi :: abis) (physical :: physicals) (value :: values)

private theorem ScalarArguments.lengths {witness : RefinementWitness}
    {abis : List ScalarAbi} {physicals : List Wasm.Value} {values : List Value}
    (related : ScalarArguments witness abis physicals values) :
    physicals.length = values.length ∧ abis.length = values.length := by
  induction related <;> simp_all

private theorem ScalarArguments.get {witness : RefinementWitness}
    {abis : List ScalarAbi} {physicals : List Wasm.Value} {values : List Value}
    (related : ScalarArguments witness abis physicals values) {i : Nat}
    (atAbi : abis[i]? = some abi) (atWord : physicals[i]? = some physical)
    (atValue : values[i]? = some value) :
    PhysicalValueRel witness (FirBlueprint.Targets.ScalarFragment.scalarKind abi) physical value := by
  induction related generalizing i with
  | nil => simp at atAbi
  | cons head _ ih =>
    cases i with
    | zero => simp_all
    | succ i => exact ih (by simpa using atAbi) (by simpa using atWord) (by simpa using atValue)

private structure ScalarState (runtime : RuntimeState) (store : Wasm.Store Host)
    (witness : RefinementWitness) (bytes : Nat) : Prop where
  related : ConcreteRuntimeRel store.host.runtime witness runtime
  objects : AllObjectFields runtime
  clear : store.host.failure? = none
  budget : store.host.runtime.heap.AddressSpaceBudget bytes

private def ScalarFrameLocals (fn : Function) (witness : RefinementWitness) (env : Env)
    (locals : Wasm.Locals) : Prop :=
  ∀ {id : FVarId} {value : Value}, lookup env id = some value →
    ∃ slot kind physical,
      findFVar? (functionBindings fn) id = some slot ∧
      (functionBindings fn |>.map Prod.snd)[slot]? = some kind ∧
      locals.get slot = some physical ∧
      PhysicalValueRel witness (scalarCarrier kind) physical value

private structure ScalarFrame (fn : Function) (runtime : RuntimeState) (store : Wasm.Store Host)
    (witness : RefinementWitness) (bytes : Nat) (env : Env) (locals : Wasm.Locals) : Prop where
  state : ScalarState runtime store witness bytes
  related : ScalarFrameLocals fn witness env locals
  slots : locals.params.length + locals.locals.length = (functionBindings fn).length
  empty : locals.values = []

private theorem ScalarFrameLocals.read {witness : RefinementWitness} {env : Env} {locals : Wasm.Locals}
    {id : FVarId} {value : Value} {slot : Nat} {kind : AbiKind} {abi : ScalarAbi}
    (related : ScalarFrameLocals fn witness env locals) (found : lookup env id = some value)
    (indexed : findFVar? (functionBindings fn) id = some slot)
    (atSlot : (functionBindings fn |>.map Prod.snd)[slot]? = some kind)
    (matched : ScalarKindMatches abi kind) :
    ∃ physical, locals.get slot = some physical ∧
      PhysicalValueRel witness (FirBlueprint.Targets.ScalarFragment.scalarKind abi) physical value := by
  obtain ⟨index, rawKind, physical, indexEq, lane, load, repr⟩ := related found
  cases (Option.some.inj (indexed.symm.trans indexEq) : slot = index)
  cases (Option.some.inj (atSlot.symm.trans lane) : kind = rawKind)
  exact ⟨physical, load, scalarCarrier_eq matched ▸ repr⟩

private theorem scalarSet_values {locals updated : Wasm.Locals} {dest : Nat} {physical : Wasm.Value}
    (stored : locals.set? dest physical = some updated) : updated.values = locals.values := by
  unfold Wasm.Locals.set? at stored
  split at stored
  · cases stored; rfl
  · split at stored
    · cases stored; rfl
    · cases stored

private theorem ScalarFrame.write {runtime middle : RuntimeState}
    {initial after : Wasm.Store Host} {witness nextWitness : RefinementWitness}
    {bytes restBytes dest : Nat} {env : Env} {locals : Wasm.Locals} {id : FVarId}
    {value : Value} {physical : Wasm.Value} {kind : AbiKind} {abi : ScalarAbi}
    (frame : ScalarFrame fn runtime initial witness bytes env locals)
    (indexed : findFVar? (functionBindings fn) id = some dest)
    (atSlot : (functionBindings fn |>.map Prod.snd)[dest]? = some kind)
    (matched : ScalarKindMatches abi kind)
    (extension : witness.Extends nextWitness)
    (state : ScalarState middle after nextWitness restBytes)
    (represented : PhysicalValueRel nextWitness (FirBlueprint.Targets.ScalarFragment.scalarKind abi) physical value) :
    ∃ updated, locals.set? dest physical = some updated ∧
      ScalarFrame fn middle after nextWitness restBytes (bind env id value) updated := by
  have bounded := findFVar?_lt_length indexed
  obtain ⟨updated, stored⟩ := locals_set?_exists (value := physical) (by rwa [frame.slots])
  have lengths := locals_lengths_of_set? stored
  have update := localUpdate_of_set? stored
  refine ⟨updated, stored, state, ?_, by rw [lengths.1, lengths.2, frame.slots],
    (scalarSet_values stored).trans frame.empty⟩
  intro candidate old found
  by_cases same : id.name = candidate.name
  · have eq : value = old := by simpa [Fir.LeanIR.Impure.bind, lookup, same] using found
    subst old
    refine ⟨dest, kind, physical, ?_, atSlot, update.1, ?_⟩
    · rwa [← findFVar?_eq_of_name_eq _ same]
    · rwa [scalarCarrier_eq matched]
  · have oldFound : lookup env candidate = some old := by
      simpa [Fir.LeanIR.Impure.bind, lookup, same] using found
    obtain ⟨index, oldKind, raw, foundIndex, lane, loaded, related⟩ := frame.related oldFound
    have different := findFVar?_ne_of_name_ne _ same indexed foundIndex
    exact ⟨index, oldKind, raw, foundIndex, lane, (update.2 different.symm).trans loaded,
      related.witnessExtension extension⟩

private theorem scalarEntryFrame {name : Name} {wasm : Wasm.Function} {index : Nat}
    (layout : ScalarDeclarationLayout program symbolic target name decl code scope result fn wasm index)
    {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {bytes : Nat} {args : Array Value} {physicals : List Wasm.Value} {env : Env}
    (state : ScalarState runtime initial witness bytes)
    (bound : bindParams decl.params args = .ok env)
    (related : ScalarArguments witness (scope.map Prod.snd) physicals args.toList) :
    ScalarFrame fn runtime initial witness bytes env (wasm.toLocals physicals) := by
  have arity := FirBlueprint.Targets.CoreFragment.bindParams_arity bound
  have wordsSize : physicals.length = args.size := by simpa using related.lengths.1
  have names := (paramScopeList layout.paramScope).1
  have scopeSize : scope.length = decl.params.size := by simpa using congrArg List.length names
  have paramsSize : fn.params.size = decl.params.size := by simp [layout.paramRows, scopeSize]
  have envEq : env = ((decl.params.toList.zip args.toList).map
      (fun pair => (pair.fst.fvarId, pair.snd))).reverse := by
    simp only [bindParams, arity, beq_self_eq_true, ↓reduceIte,
      FirTalos.Concrete.bindParamPairsFold_eq, List.append_nil, Except.ok.injEq] at bound
    exact bound.symm
  refine ⟨state, ?_, by simp [Wasm.Function.toLocals, functionBindings, layout.locals,
    paramsSize, wordsSize, arity], rfl⟩
  intro id value found
  rw [envEq] at found
  obtain ⟨candidate, mem, named⟩ := FirTalos.Concrete.lookup_eq_some_mem found
  rw [List.mem_reverse] at mem
  obtain ⟨i, inBounds, atRow⟩ := List.mem_iff_getElem.mp mem
  have zipBound : i < min decl.params.toList.length args.toList.length := by
    simpa only [List.length_map, List.length_zip] using inBounds
  have paramBound := Nat.lt_of_lt_of_le zipBound (Nat.min_le_left ..)
  have semanticBound := Nat.lt_of_lt_of_le zipBound (Nat.min_le_right ..)
  have wordBound : i < physicals.length := by simpa [wordsSize] using semanticBound
  have scopeBound : i < scope.length := by simpa [scopeSize] using paramBound
  rw [List.getElem_map, List.getElem_zip] at atRow
  have candidateEq : decl.params.toList[i].fvarId = candidate := congrArg Prod.fst atRow
  have valueEq : args.toList[i] = value := congrArg Prod.snd atRow
  have nameEq : scope[i].1 = candidate.name := by
    have row := congrArg (fun (l : List Name) => l[i]?) names
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem scopeBound,
      List.getElem?_eq_getElem paramBound] at row
    simpa only [Option.map_some, Option.some.injEq, candidateEq] using row
  have bindingBound : i < fn.params.toList.length := by simpa [paramsSize] using paramBound
  have binding : fn.params.toList[i]? = some (candidate, FirBlueprint.Targets.ScalarFragment.scalarKind scope[i].2) := by
    have fvarEq : (scalarParamRow scope[i]).1 = candidate := by
      cases candidate
      exact congrArg FVarId.mk nameEq
    rw [layout.paramRows, List.toList_toArray, List.getElem?_map, List.getElem?_eq_getElem scopeBound]
    exact congrArg some (Prod.ext fvarEq rfl)
  have unique : (fn.params.toList.map (·.fst.name)).Nodup := by
    exact (List.nodup_append.mp (by simpa [functionBindings, List.map_append] using layout.unique)).1
  refine ⟨i, FirBlueprint.Targets.ScalarFragment.scalarKind scope[i].2, physicals[i],
    FirTalos.Concrete.findFVar?_append_eq_some_of_getElem? unique binding named, ?_, ?_, ?_⟩
  · rw [List.getElem?_map, functionBindings, List.getElem?_append_left bindingBound, binding]
    rfl
  · simp [Wasm.Function.toLocals, Wasm.Locals.get, wordBound]
  · rw [scalarCarrier_eq (matchingSelf scope[i].2)]
    exact related.get (by simp [scopeBound]) (List.getElem?_eq_getElem wordBound)
      ((List.getElem?_eq_getElem semanticBound).trans (congrArg some valueEq))

private theorem scalarFunctionReturns {name : Name} {wasm : Wasm.Function} {index : Nat}
    (layout : ScalarDeclarationLayout program symbolic target name decl code scope result fn wasm index)
    {env : Wasm.HostEnv Host} {initial final : Wasm.Store Host}
    {args : List Wasm.Value} {physical : Wasm.Value}
    (arity : args.length = decl.params.size)
    (body : Wasm.wp target.wasmModule wasm.body (ExactReturnControlPost final physical)
      initial (wasm.toLocals args) env) :
    Wasm.TerminatesWith env target.wasmModule index initial args.reverse
      (ExactReturnPost final physical []) := by
  have size := congrArg List.length (paramScopeList layout.paramScope).1
  have arityEq : wasm.numParams = args.reverse.length := by
    simpa [Wasm.Function.numParams, layout.params, layout.paramRows, arity] using size
  apply terminatesWith_of_wp_body_at layout.defined layout.found
  rw [arityEq, List.take_length, List.reverse_reverse]
  apply Wasm.wp.conseq _ body
  intro continuation returned
  change continuation = .Return final [physical] at returned
  subst continuation
  simp [FunctionBodyPost, layout.results, ExactReturnPost, arityEq]

private def ScalarRun (module : Wasm.Module) (hosts : ResolvedHosts) (code : Wasm.Program)
    (initial : Wasm.Store Host) (locals : Wasm.Locals) (witness : RefinementWitness)
    (final : RuntimeState) (value : Value) (result : ScalarAbi) (reserve : Nat) : Prop :=
  ∃ after physical nextWitness, witness.Extends nextWitness ∧
    ScalarState final after nextWitness reserve ∧
    PhysicalValueRel nextWitness (FirBlueprint.Targets.ScalarFragment.scalarKind result) physical value ∧
    Wasm.wp module code (ExactReturnControlPost after physical) initial locals hosts.env

private theorem scalarReadPlan {rows : LocalKinds} {abis : List ScalarAbi}
    (reads : ScalarReads (functionBindings fn) rows)
    (typed : List.Forall₂ (fun row abi => ScalarKindMatches abi row.2) rows abis)
    (labels : LabelContext) :
    ∃ slots, instructions symbolic fn labels (readInstructions rows) =
      .ok (slots.map Wasm.Instruction.localGet) ∧
      ∀ {witness env locals values},
        ScalarFrameLocals fn witness env locals →
        (rows.map (fun row => LCNF.Arg.fvar row.1)).mapM (evalArg env) = .ok values →
        ∃ physicals, List.Forall₂ (fun i word => locals.get i = some word) slots physicals ∧
          ScalarArguments witness abis physicals values := by
  induction typed with
  | nil =>
    refine ⟨[], by simp [readInstructions, instructions, pure, Except.pure], ?_⟩
    intro witness env locals values related evaluated
    cases (show Except.ok [] = Except.ok values from evaluated)
    exact ⟨[], .nil, .nil⟩
  | @cons row abi rest abis matched _ ih =>
    obtain ⟨slot, indexed, slotKind⟩ := scalarNumericSlot (reads row (by simp))
    obtain ⟨slots, adapted, ready⟩ := ih (fun row h => reads row (by simp [h]))
    refine ⟨slot :: slots, ?_, ?_⟩
    · change instructions symbolic fn labels (.localGet row.1 :: readInstructions rest) = _
      simp [instructions, instruction_localGet indexed, adapted, Bind.bind, Except.bind, pure, Except.pure]
    · intro witness env locals values related evaluated
      cases found : lookup env row.1 with
      | none => simp [List.mapM_cons, evalArg, found, Bind.bind, Except.bind] at evaluated
      | some value =>
        cases mapped : (rest.map fun r => LCNF.Arg.fvar r.1).mapM (evalArg env) with
        | error error => simp [List.mapM_cons, evalArg, found, mapped, Bind.bind, Except.bind] at evaluated
        | ok tail =>
          simp [List.mapM_cons, evalArg, found, mapped, Bind.bind, Except.bind, pure, Except.pure] at evaluated
          subst values
          obtain ⟨physical, loaded, repr⟩ := related.read found indexed slotKind matched
          obtain ⟨physicals, loads, reprs⟩ := ready related mapped
          exact ⟨physical :: physicals, .cons loaded loads, .cons repr reprs⟩

private theorem scalarEvalArgs {env : Env} {args : Array (LCNF.Arg .impure)} {values : Array Value}
    (evaluated : evalArgs env args = .ok values) :
    args.toList.mapM (evalArg env) = .ok values.toList := by
  rw [← Array.toList_mapM]
  change Array.toList <$> evalArgs env args = _
  rw [evaluated]
  rfl

private theorem scalarLetBody {binder : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    {head tape : List Instruction} {labels : LabelContext} {body headBody : Wasm.Program}
    {dest : Nat}
    (source : ScalarProgram program entryName)
    (prepared : ScalarPrepared program fn result scope tail)
    (destSlot : findFVar? (functionBindings fn) binder.fvarId = some dest)
    (headCompiled : compileLetValue (contextOf program fn) binder = .ok head)
    (headAdapted : instructions symbolic fn labels head = .ok headBody)
    (compiled : compileCode (contextOf program fn) (.let binder tail) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ∃ tailTape tailBody, compileCode (contextOf program fn) tail = .ok tailTape ∧
      instructions symbolic fn labels tailTape = .ok tailBody ∧
      body = headBody ++ .localSet dest :: tailBody := by
  obtain ⟨tailTape, tailCompiled⟩ := prepared.compiles source
  have same := Except.ok.inj (compiled.symm.trans (compileCode_let headCompiled tailCompiled))
  subst tape
  rw [List.append_assoc, instructions_append, headAdapted] at adapted
  cases tailAdapted : instructions symbolic fn labels tailTape with
  | error err =>
    simp [instructions, instruction_localSet destSlot, tailAdapted, Bind.bind, Except.bind] at adapted
  | ok tailBody =>
    exact ⟨tailTape, tailBody, tailCompiled, tailAdapted, by
      simpa [instructions, instruction_localSet destSlot, tailAdapted, Bind.bind, Except.bind,
        pure, Except.pure] using adapted.symm⟩

private theorem scalarMatchedLocal {abi : ScalarAbi} {id : FVarId}
    (covers : ScalarCoverage (functionBindings fn) scope)
    (typed : scopeAbi? scope id = some abi) :
    ∃ kind slot, findLocalKind? (functionBindings fn) id = some kind ∧
      findFVar? (functionBindings fn) id = some slot ∧
      ((functionBindings fn).map Prod.snd)[slot]? = some kind ∧ ScalarKindMatches abi kind := by
  obtain ⟨kind, read, matched⟩ := covers id abi typed
  obtain ⟨slot, indexed, atSlot⟩ := scalarNumericSlot read
  exact ⟨kind, slot, read, indexed, atSlot, matched⟩

private theorem scalarCtorParts {args : Array (LCNF.Arg .impure)} {info : LCNF.CtorInfo} {abi : ScalarAbi}
    (typed : letAbi? program scope abi (.ctor info args) = some abi) :
    abi = .tobject ∧ ObjectConstructor info args.size ∧
      args.toList.mapM (argAbi? scope) = some (args.toList.map (fun _ => ScalarAbi.tobject)) := by
  have checks : (ObjectConstructor info args.size ∧ info.size < UInt32.size) ∧
      args.all (fun arg => argAbi? scope arg == some .tobject) = true := by
    have test : (decide (ObjectConstructor info args.size ∧
        info.size < UInt32.size) && args.all (fun arg => argAbi? scope arg == some .tobject)) = true := by
      by_contra absent
      simp only [letAbi?, absent, ite_false, reduceCtorEq] at typed
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using test
  refine ⟨by simpa [letAbi?, checks.1, checks.2] using typed.symm, checks.1.1, ?_⟩
  have all (a : LCNF.Arg .impure) (m : a ∈ args.toList) : argAbi? scope a = some .tobject :=
    beq_iff_eq.mp (Array.all_eq_true'.mp checks.2 a (Array.mem_toList_iff.mp m))
  clear checks typed
  generalize args.toList = xs at all ⊢
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp [List.mapM_cons, all a (by simp), ih (fun other m => all other (by simp [m]))]

private theorem scalarObjects {witness : RefinementWitness} {abis : List ScalarAbi}
    {physicals : List Wasm.Value} {values : List Value}
    (related : ScalarArguments witness abis physicals values)
    (objects : ∀ abi ∈ abis, abi = .tobject) :
    ∃ words, physicals = words.map (fun word => physicalOfLane (.word32 word)) ∧
      List.Forall₂ (fun word value => ValueRel witness .tobject (.word32 word) value) words values ∧
      ∀ value ∈ values, ∃ ref, value = .object ref := by
  induction related with
  | nil => exact ⟨[], rfl, .nil, by simp⟩
  | @cons abi physical value abis physicals values head tail ih =>
    have lane : abi = .tobject := objects abi (by simp)
    subst abi
    cases head with
    | word32 repr =>
      obtain ⟨words, rfl, operands, isObject⟩ := ih (fun abi mem => objects abi (by simp [mem]))
      refine ⟨_ :: words, rfl, .cons repr operands, ?_⟩
      intro candidate mem
      rcases List.mem_cons.mp mem with rfl | rest
      · cases repr
        exact ⟨_, rfl⟩
      · exact isObject candidate rest
    | word64 repr => cases repr
    | float32Bits repr => cases repr
    | float64Bits repr => cases repr

private theorem scalarObjectOperand {witness : RefinementWitness} {physical : Wasm.Value} {value : Value}
    (related : PhysicalValueRel witness .tobject physical value) :
    ∃ word, physical = physicalOfLane (.word32 word) ∧ ValueRel witness .tobject (.word32 word) value := by
  cases related with
  | word32 repr => exact ⟨_, rfl, repr⟩
  | word64 repr => cases repr
  | float32Bits repr => cases repr
  | float64Bits repr => cases repr

private theorem scalarBoxParts {abi : ScalarAbi} {type : Expr} {id : FVarId}
    (typed : letAbi? program scope abi (.box type id) = some abi) :
    ∃ lane, abi = .tobject ∧ scalarAbi? type = some lane ∧ lane ≠ .tobject ∧
      scopeAbi? scope id = some lane := by
  cases typeEq : scalarAbi? type with
  | none => simp [letAbi?, typeEq] at typed
  | some lane =>
    have facts : lane ≠ .tobject ∧ scopeAbi? scope id = some lane := by
      have test : (lane != .tobject && scopeAbi? scope id == some lane) = true := by
        by_contra absent
        simp only [letAbi?, typeEq, Bind.bind, Option.bind, absent, ite_false, reduceCtorEq] at typed
      simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using test
    exact ⟨lane, by
      simpa [letAbi?, typeEq, Bind.bind, Option.bind, facts.1, facts.2] using typed.symm,
      rfl, facts.1, facts.2⟩

private theorem scalarUnboxParts {abi : ScalarAbi} {id : FVarId}
    (typed : letAbi? program scope abi (.unbox id) = some abi) :
    abi ≠ .tobject ∧ scopeAbi? scope id = some .tobject := by
  have test : (abi != .tobject && scopeAbi? scope id == some .tobject) = true := by
    by_contra absent
    simp only [letAbi?, absent, ite_false, reduceCtorEq] at typed
  simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using test

private theorem scalarBoxKind {lane : ScalarAbi} (scalar : lane ≠ .tobject) :
    ∃ kind : BoxedScalarKind, kind.semanticType = lane.type ∧
      kind.abiKind = FirBlueprint.Targets.ScalarFragment.scalarKind lane ∧
      (∀ k, hostFn? (.box kind.abiKind k) = some (boxFn kind k)) ∧
      hostFn? (.unbox kind.abiKind) = some (unboxFn kind) := by
  cases lane with
  | tobject => exact False.elim (scalar rfl)
  | uint8 => exact ⟨.uint8, rfl, rfl, fun _ => rfl, rfl⟩
  | uint32 => exact ⟨.uint32, rfl, rfl, fun _ => rfl, rfl⟩
  | uint64 => exact ⟨.uint64, rfl, rfl, fun _ => rfl, rfl⟩

private theorem scalarBoxWithinBudget {heap : MemoryState} {runtime middle : RuntimeState}
    {scalar : BoxedScalar} {value : Value} {bytes : Nat}
    (frontier : heap.FrontierInvariant)
    (boxed : Fir.LeanIR.Impure.box runtime scalar.kind.semanticType scalar.semanticValue =
      .ok (middle, value))
    (budget : heap.AddressSpaceBudget (scalarBoxAllocationBytes value + bytes)) :
    ∃ next word, boxScalar heap scalar = .ok (next, word) ∧ next.AddressSpaceBudget bytes := by
  by_cases tagged : scalar.kind.allowsTaggedRepresentation = true ∧
      scalar.payload.toNat ≤ maxTaggedPayload
  · rw [semanticBox_split, ite_eq_left tagged] at boxed
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj boxed)
    have fits : naturalAllocationBytes scalar.payload.toNat ≤
        naturalAllocationBytes scalar.payload.toNat + bytes := Nat.le_add_right ..
    obtain ⟨next, word, allocated, rest⟩ :=
      frontier.allocateNatural_eq_ok_of_budget scalar.payload.toNat budget fits
    rw [boxScalar_of_tagged heap scalar tagged.1 tagged.2]
    exact ⟨next, word, by simpa [allocateNatural, tagged.2, UInt64.ofNat_toNat] using allocated,
      by simpa only [scalarBoxAllocationBytes, Nat.add_sub_cancel_left] using rest⟩
  · rw [semanticBox_split, ite_eq_right tagged] at boxed
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj boxed)
    have fits : boxScalarAllocationBytes ≤ boxScalarAllocationBytes + bytes := Nat.le_add_right ..
    obtain ⟨next, word, allocated, rest⟩ := frontier.boxScalar_eq_ok_of_budget scalar budget fits
    exact ⟨next, word, allocated, by simpa only [scalarBoxAllocationBytes, Nat.add_sub_cancel_left] using rest⟩

private theorem scalarFieldsAfterBox {runtime middle : RuntimeState}
    {kind : BoxedScalarKind} {scalar : BoxedScalar} {value : Value}
    (heap : AllObjectFields runtime)
    (kindEq : scalar.kind = kind)
    (boxed : Fir.LeanIR.Impure.box runtime kind.semanticType scalar.semanticValue = .ok (middle, value)) :
    AllObjectFields middle := by
  subst kind
  by_cases tagged : scalar.kind.allowsTaggedRepresentation = true ∧ scalar.payload.toNat ≤ maxTaggedPayload
  · rw [semanticBox_tagged_eq _ _ tagged.1 tagged.2] at boxed
    cases boxed
    exact heap
  · rw [semanticBox_split, ite_eq_right tagged] at boxed
    cases boxed
    exact FirBlueprint.Targets.CoreFragment.AllObjectFields.alloc heap (by intro _ eq; cases eq)

private theorem scalarWpConstLet {module : Wasm.Module} {env : Wasm.HostEnv Host}
    {store : Wasm.Store Host} {locals updated : Wasm.Locals} {dest : Nat}
    {inst : Wasm.Instruction} {physical : Wasm.Value} {rest : Wasm.Program}
    {Q : Wasm.Assertion Host}
    (constant : (∃ x : UInt32, inst = .const x ∧ physical = .i32 x) ∨
      (∃ x : UInt64, inst = .constI64 x ∧ physical = .i64 x))
    (stored : locals.set? dest physical = some updated)
    (continued : Wasm.wp module rest Q store updated env) :
    Wasm.wp module (inst :: .localSet dest :: rest) Q store locals env := by
  rcases constant with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · rw [Wasm.wp_const_cons]
    apply FirTalos.Concrete.wp_localSet_of_set stored
    have same : { updated with values := locals.values } = updated := by
      rw [← scalarSet_values stored]
    rwa [same]
  · rw [Wasm.wp_constI64_cons]
    apply FirTalos.Concrete.wp_localSet_of_set stored
    have same : { updated with values := locals.values } = updated := by
      rw [← scalarSet_values stored]
    rwa [same]

private theorem scalarWpHostLet {binder : LCNF.LetDecl .impure}
    {runtime middle final : RuntimeState} {initial after : Wasm.Store Host}
    {witness nextWitness : RefinementWitness} {bytes restBytes reserve dest index : Nat}
    {env : Env} {locals : Wasm.Locals} {value finalValue : Value} {physical : Wasm.Value}
    {kind : AbiKind} {abi : ScalarAbi} {slots : List Nat} {args : List Wasm.Value}
    {tail : Wasm.Program} {op : RuntimeOp} {hostFn : Wasm.HostFn Host}
    (aligned : ConcreteRuntimeCallsAligned symbolic target hosts)
    (satisfies : hosts.env.Satisfies target.wasmModule hosts.spec)
    (called : callIndex? symbolic (.runtime op) = some index)
    (resolved : hostFn? op = some hostFn)
    (params : op.signature.params.size = args.length)
    (results : op.signature.results.size = 1)
    (frame : ScalarFrame fn runtime initial witness bytes env locals)
    (indexed : findFVar? (functionBindings fn) binder.fvarId = some dest)
    (atSlot : ((functionBindings fn).map Prod.snd)[dest]? = some kind)
    (matched : ScalarKindMatches abi kind)
    (extension : witness.Extends nextWitness)
    (state : ScalarState middle after nextWitness restBytes)
    (repr : PhysicalValueRel nextWitness (FirBlueprint.Targets.ScalarFragment.scalarKind abi) physical value)
    (loaded : List.Forall₂ (fun i word => locals.get i = some word) slots args)
    (invoked : hostFn.invoke initial args = .Return [physical] after)
    (continued : ∀ updated, ScalarFrame fn middle after nextWitness restBytes (bind env binder.fvarId value) updated →
      ScalarRun target.wasmModule hosts tail after updated nextWitness final finalValue result reserve) :
    ScalarRun target.wasmModule hosts
      (slots.map Wasm.Instruction.localGet ++ .call index :: .localSet dest :: tail)
      initial locals witness final finalValue result reserve := by
  obtain ⟨imp, imported, _, contract, row, res⟩ := aligned called
  rw [resolvedContract?, resolved, Option.map_some] at contract
  obtain ⟨updated, stored, next⟩ := frame.write indexed atSlot matched extension state repr
  obtain ⟨lastStore, lastValue, lastWitness, growth, lastState, lastRepr, ran⟩ := continued updated next
  exact ⟨lastStore, lastValue, lastWitness, extension.trans growth, lastState, lastRepr,
    FirBlueprint.Targets.CoreFragment.wpHostLet imported satisfies contract (row.trans params)
      (res.trans results) loaded frame.empty next.empty invoked stored ran⟩

private theorem scalarWpByteCase {module : Wasm.Module} {hosts : ResolvedHosts}
    {slot : Nat} {initial final : Wasm.Store Host} {locals : Wasm.Locals}
    {witness : RefinementWitness} {runtime : RuntimeState}
    {discr : Value} {physical result : Wasm.Value} {tag expected : Nat}
    {yes no : Wasm.Program}
    (loaded : locals.get slot = some physical)
    (repr : PhysicalValueRel witness .uint8 physical discr)
    (tagged : getTag runtime discr = .ok tag) (fits : expected < UInt8.size)
    (selected : Wasm.wp module (if tag = expected then yes else no)
      (ExactReturnControlPost final result) initial locals hosts.env) :
    Wasm.wp module [.localGet slot, .const (UInt32.ofNat expected), .eq, .iff 0 0 yes no]
      (ExactReturnControlPost final result) initial locals hosts.env := by
  obtain ⟨scalar, kind, rfl, rfl⟩ := repr.boxedScalar_of_kind (kind := .uint8)
  cases scalar <;> cases kind
  rename_i value
  have tagEq : tag = value.toNat := by simpa [getTag, BoxedScalar.semanticValue,
    ScalarValue.toUInt64, ScalarValue.rawBits] using tagged.symm
  subst tag
  apply FirTalos.Concrete.wp_scalarUInt8_case_test value.toNat expected
    (by simpa [physicalOfLane, BoxedScalar.lane, Word32.ofUInt8] using loaded)
    (UInt8.toNat_lt_size _) fits
  have same : { locals with values := locals.values } = locals := by cases locals; rfl
  rw [same]
  apply Wasm.wp.conseq _ selected
  intro continuation returned
  change continuation = .Return final [result] at returned
  subst continuation
  rfl

private theorem scalarCaseRun {cases : LCNF.Cases .impure}
    {arm : LCNF.Code .impure} {runtime final : RuntimeState} {env : Env} {value : Value}
    {initial : Wasm.Store Host} {witness : RefinementWitness} {locals : Wasm.Locals} {bytes reserve : Nat}
    {labels : LabelContext} {tape : List Instruction} {body : Wasm.Program}
    (source : ScalarProgram program entryName)
    (aligned : ConcreteRuntimeCallsAligned symbolic target hosts)
    (satisfies : hosts.env.Satisfies target.wasmModule hosts.spec)
    (prepared : ScalarPrepared program fn result scope (.cases cases))
    (selected : SourceCaseResult runtime env cases arm)
    (compiled : compileCode (contextOf program fn) (.cases cases) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body)
    (frame : ScalarFrame fn runtime initial witness (bytes + reserve) env locals)
    (onArm : ∀ {labels tape code},
      ScalarPrepared program fn result scope arm →
      compileCode (contextOf program fn) arm = .ok tape →
      instructions symbolic fn labels tape = .ok code →
      ScalarRun target.wasmModule hosts code initial locals witness final value result reserve) :
    ScalarRun target.wasmModule hosts body initial locals witness final value result reserve := by
  obtain ⟨discr, tag, lookedUp, tagged, chosen⟩ := selected
  have found : lookup env cases.discr = some discr := by
    unfold lookupValue at lookedUp
    split at lookedUp <;> simp_all
  have parts : checkCases scope result cases = true ∧
      ∀ alt ∈ cases.alts.toList, ScalarCode program result scope alt.getCode := by
    cases prepared.typed
    exact ⟨‹_›, ‹_›⟩
  obtain ⟨_, lane, bound, typed, boundEq, table⟩ := caseParts parts.1
  obtain ⟨kind, slot, read, indexed, atSlot, matched⟩ := scalarMatchedLocal prepared.covers typed
  obtain ⟨physical, loaded, repr⟩ := ScalarFrameLocals.read frame.related found indexed atSlot matched
  let context := contextOf program fn
  obtain ⟨mode, modeEq, discrKind, table, wpTest⟩ :
    ∃ mode, caseDiscriminatorMode context cases.discr = mode ∧
      ScalarDiscriminator mode kind ∧ checkCaseTable (scalarModeBound mode) cases.alts.toList = true ∧
      ∀ {expected : Nat} {yes no : Wasm.Program} {labels : LabelContext}
        {yesTape noTape : List Instruction} {concrete : Wasm.Program}
        {last : Wasm.Store Host} {physicalResult : Wasm.Value},
        expected < scalarModeBound mode →
        instructions symbolic fn (none :: labels) yesTape = .ok yes →
        instructions symbolic fn (none :: labels) noTape = .ok no →
        instructions symbolic fn labels
          (caseTagTest mode cases.discr {name := .anonymous, cidx := expected, size := 0, usize := 0, ssize := 0} ++
            [caseTagEq mode, .ifElse yesTape noTape]) = .ok concrete →
        Wasm.wp target.wasmModule (if tag = expected then yes else no)
          (ExactReturnControlPost last physicalResult) initial locals hosts.env →
        Wasm.wp target.wasmModule concrete
          (ExactReturnControlPost last physicalResult) initial locals hosts.env := by
    cases lane with
    | uint32 | uint64 => cases boundEq
    | tobject =>
      cases boundEq
      have modeEq : caseDiscriminatorMode context cases.discr = .objectTag := by
        cases kind <;> simp [caseDiscriminatorMode, context, read]; cases matched
      refine ⟨.objectTag, modeEq, .object matched, table, ?_⟩
      intro expected yes no labels yesTape noTape concrete last physicalResult fits yesBody noBody numerical branch
      have get : instruction symbolic fn labels (.localGet cases.discr) = .ok (.localGet slot) :=
        instruction_localGet indexed
      cases called : callIndex? symbolic (.runtime .getTag) with
      | none => simp [caseTagTest, instructions, get, instruction, called, Bind.bind, Except.bind] at numerical
      | some index =>
        obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
        have eq : concrete = [.localGet slot, .call index, .constI64 (UInt64.ofNat expected),
            .eqI64, .iff 0 0 yes no] := by
          simpa [caseTagTest, caseTagEq, instructions, get, instruction, called, yesBody, noBody,
            Bind.bind, Except.bind, pure, Except.pure] using numerical.symm
        subst concrete
        obtain ⟨word, rfl, operand⟩ := scalarObjectOperand repr
        rw [← FirBlueprint.Targets.CoreFragment.clearFailure_eq frame.state.clear] at branch
        exact FirBlueprint.Targets.CoreFragment.wpTagReturn imported satisfies contract parameters results
          loaded frame.state.related operand tagged fits branch
    | uint8 =>
      cases boundEq
      obtain rfl := matchingScalar matched (by decide)
      refine ⟨.scalarUInt8, by simp [caseDiscriminatorMode, context, read,
        FirBlueprint.Targets.ScalarFragment.scalarKind], .uint8, table, ?_⟩
      intro expected yes no labels yesTape noTape concrete last physicalResult fits yesBody noBody numerical branch
      have get : instruction symbolic fn labels (.localGet cases.discr) = .ok (.localGet slot) :=
        instruction_localGet indexed
      have eq : concrete = [.localGet slot, .const (UInt32.ofNat expected), .eq, .iff 0 0 yes no] := by
        simpa [caseTagTest, caseTagEq, instructions, get, instruction, yesBody, noBody,
          Bind.bind, Except.bind, pure, Except.pure] using numerical.symm
      subst concrete
      exact scalarWpByteCase loaded repr tagged fits branch
  have arms : ∀ alt ∈ cases.alts.toList, ScalarPrepared program fn result scope alt.getCode :=
    fun alt mem => ⟨parts.2 alt mem, prepared.covers, prepared.aligned.caseAlternative mem⟩
  have compileArms (alts : List (LCNF.Alt .impure))
      (ready : ∀ alt ∈ alts, ScalarPrepared program fn result scope alt.getCode) :
      ∀ alt ∈ alts, ∃ body, compileCode context alt.getCode = .ok body ∧
        ScalarBody program (functionBindings fn) (FirBlueprint.Targets.ScalarFragment.scalarKind result)
          (fun _ => True) body :=
    fun alt mem => scalarCompileBody source (ready alt mem).typed (matchingSelf result)
      prepared.covers (ready alt mem).aligned
  obtain ⟨fallback, candidate, fallbackEq, chainEq, _⟩ :=
    scalarCompileCaseTable modeEq read discrKind table (compileArms _ arms)
  have same := Except.ok.inj (compiled.symm.trans (compileCode_cases fallbackEq chainEq))
  subst tape
  suffices chain : ∀ (alts : List (LCNF.Alt .impure)), checkCaseTable (scalarModeBound mode) alts = true →
      (∀ alt ∈ alts, ScalarPrepared program fn result scope alt.getCode) →
      ∀ {fallback tape : List Instruction} {labels : LabelContext} {body : Wasm.Program},
        compileCaseFallback context alts = .ok fallback →
        compileCaseChain context cases.discr alts fallback = .ok tape →
        instructions symbolic fn labels tape = .ok body →
        chooseAlt tag alts = some arm →
        ScalarRun target.wasmModule hosts body initial locals witness final value result reserve by
    exact chain _ table arms fallbackEq chainEq adapted chosen
  clear fallbackEq chainEq adapted chosen compiled
  intro alts checked ready fallback tape labels body fallbackEq chainEq adapted chosen
  induction alts generalizing labels tape body fallback with
  | nil => simp [chooseAlt, findCtorAlt, findDefaultAlt] at chosen
  | cons alt rest ih =>
    have head := ready alt (by simp)
    cases alt with
    | default defaultArm =>
      have nil : rest = [] := by simpa [checkCaseTable] using checked
      subst rest
      have same : defaultArm = arm := Option.some.inj chosen
      subst defaultArm
      have seq : tape = fallback := by
        simpa [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure] using chainEq.symm
      subst tape
      exact onArm head (by
        simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt, LCNF.Alt.getCode]
          using fallbackEq) adapted
    | ctorAlt info armCode =>
      rw [checkCaseTable, Bool.and_eq_true, decide_eq_true_eq] at checked
      have fits : caseConstructorTagFits mode info = true := by
        cases mode <;> simpa [caseConstructorTagFits, constructorTagFitsUInt64, constructorTagFitsUInt8, scalarModeBound] using checked.1
      have restReady : ∀ alt ∈ rest, ScalarPrepared program fn result scope alt.getCode :=
        fun other mem => ready other (List.mem_cons_of_mem _ mem)
      have restFallback : compileCaseFallback context rest = .ok fallback := by
        simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt] using fallbackEq
      obtain ⟨newFallback, noTape, newFallbackEq, noChain, _⟩ :=
        scalarCompileCaseTable modeEq read discrKind checked.2 (compileArms rest restReady)
      have sameFallback := Except.ok.inj (newFallbackEq.symm.trans restFallback)
      subst newFallback
      obtain ⟨yesTape, yesCode⟩ := head.compiles source
      change compileCode context armCode = .ok yesTape at yesCode
      have seq : tape = caseTagTest mode cases.discr info ++
          [caseTagEq mode, .ifElse yesTape noTape] := by
        have eq := chainEq.symm
        unfold compileCaseChain compileCaseChainWith at eq noChain
        rw [modeEq] at eq noChain
        simpa [compileCaseChainWithM, fits, yesCode, noChain, Bind.bind, Except.bind, pure, Except.pure] using eq
      subst tape
      cases yesBody : instructions symbolic fn (none :: labels) yesTape <;>
        cases noBody : instructions symbolic fn (none :: labels) noTape
      all_goals try solve
        | rw [instructions_append] at adapted
          cases prefixEq : instructions symbolic fn labels (caseTagTest mode cases.discr info) <;>
            cases e : instruction symbolic fn labels (caseTagEq mode) <;>
            simp [prefixEq, instructions, e, instruction, yesBody, noBody,
              Bind.bind, Except.bind, pure, Except.pure] at adapted
      rename_i yes no
      have run :
          ScalarRun target.wasmModule hosts (if tag = info.cidx then yes else no)
            initial locals witness final value result reserve := by
        rw [FirBlueprint.Targets.CoreFragment.chooseAlt_ctor] at chosen
        by_cases hit : tag = info.cidx
        · rw [ite_eq_left hit] at chosen ⊢
          have same := Option.some.inj chosen
          subst armCode
          exact onArm head yesCode yesBody
        · rw [ite_eq_right hit] at chosen ⊢
          exact ih checked.2 restReady restFallback noChain noBody chosen
      obtain ⟨last, physical, nextWitness, grow, state, repr, ran⟩ := run
      refine ⟨last, physical, nextWitness, grow, state, repr, wpTest checked.1 yesBody noBody ?_ ran⟩
      cases mode <;> exact adapted
    | alt _ _ _ impossible => nomatch impossible

private theorem scalarLetCall {binder : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    {head tape : List Instruction} {labels : LabelContext} {body reads : Wasm.Program}
    {dest : Nat} {callee : CallTarget}
    (source : ScalarProgram program entryName)
    (prepared : ScalarPrepared program fn result scope tail)
    (destSlot : findFVar? (functionBindings fn) binder.fvarId = some dest)
    (headCompiled : compileLetValue (contextOf program fn) binder = .ok (head ++ [.call callee]))
    (headAdapted : instructions symbolic fn labels head = .ok reads)
    (compiled : compileCode (contextOf program fn) (.let binder tail) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ∃ call tailTape tailBody, callIndex? symbolic callee = some call ∧
      compileCode (contextOf program fn) tail = .ok tailTape ∧
      instructions symbolic fn labels tailTape = .ok tailBody ∧
      body = reads ++ .call call :: .localSet dest :: tailBody := by
  cases called : callIndex? symbolic callee with
  | none =>
    obtain ⟨tailTape, tailCompiled⟩ := prepared.compiles source
    have same := Except.ok.inj (compiled.symm.trans (compileCode_let headCompiled tailCompiled))
    subst tape
    have seq : (head ++ [.call callee]) ++ [.localSet binder.fvarId] ++ tailTape =
        head ++ .call callee :: .localSet binder.fvarId :: tailTape := by simp
    rw [seq, instructions_append, headAdapted] at adapted
    simp [instructions, instruction, called, Bind.bind, Except.bind] at adapted
  | some call =>
    have callAdapted : instructions symbolic fn labels (head ++ [.call callee]) =
        .ok (reads ++ [.call call]) := by
      apply instructions_append_of_success headAdapted
      simp [instructions, instruction_call called, Bind.bind, Except.bind, pure, Except.pure]
    obtain ⟨tailTape, tailBody, tailCompiled, tailAdapted, rfl⟩ :=
      scalarLetBody source prepared destSlot headCompiled callAdapted compiled adapted
    exact ⟨call, tailTape, tailBody, rfl, tailCompiled, tailAdapted, by simp⟩

private theorem scalarConstant {binder : LCNF.LetDecl .impure} {lit : LCNF.LitValue}
    {abi : ScalarAbi} {runtime : RuntimeState} {witness : RefinementWitness}
    (value : binder.value = .lit lit) (declaration : scalarAbi? binder.type = some abi)
    (typed : literalAbi? lit = some abi) (nonNat : ∀ n : Nat, lit ≠ .nat n) :
    ∃ inst physical,
      compileLetValue (contextOf program fn) binder =
        .ok (compileLiteral (FirBlueprint.Targets.ScalarFragment.scalarKind abi) lit) ∧
      instructions symbolic fn labels (compileLiteral (FirBlueprint.Targets.ScalarFragment.scalarKind abi) lit) =
        .ok [inst] ∧
      ((∃ x : UInt32, inst = .const x ∧ physical = .i32 x) ∨
        (∃ x : UInt64, inst = .constI64 x ∧ physical = .i64 x)) ∧
      PhysicalValueRel witness (FirBlueprint.Targets.ScalarFragment.scalarKind abi) physical (literal runtime lit).2 ∧
      (literal runtime lit).1 = runtime ∧ directLetAllocationCost binder = 0 := by
  have lane : letValueKind binder = .ok (FirBlueprint.Targets.ScalarFragment.scalarKind abi) := by
    rw [letValueKind, value]
    exact scalarCheckedAbi declaration
  cases lit <;> cases abi <;> cases typed
  case nat.tobject n => exact False.elim (nonNat n rfl)
  case' uint8.uint8 x =>
    refine ⟨.const (UInt32.ofNat x.toNat), .i32 (UInt32.ofNat x.toNat),
      ?_, ?_, .inl ⟨_, rfl, rfl⟩, .word32 (word := Word32.ofUInt8 x) (.uint8 rfl), rfl, ?_⟩
  case' uint32.uint32 x =>
    refine ⟨.const x, .i32 x, ?_, ?_, .inl ⟨_, rfl, rfl⟩, ?_, rfl, ?_⟩
    rotate_left 2
    · simpa [Word32.ofUInt32, UInt32.ofNat_toNat, FirBlueprint.Targets.ScalarFragment.scalarKind, literal] using
        (PhysicalValueRel.word32 (word := Word32.ofUInt32 x) (.uint32 (value := x) rfl) :
          PhysicalValueRel witness .uint32 _ _)
  case' uint64.uint64 x =>
    refine ⟨.constI64 x, .i64 x, ?_, ?_, .inr ⟨_, rfl, rfl⟩, .word64 .uint64, rfl, ?_⟩
  all_goals first
    | rw [directLetAllocationCost, value]
    | rw [compileLetValue, lane, value]; rfl
    | simp [compileLiteral, instructions, instruction,
        Bind.bind, Except.bind, pure, Except.pure]


set_option maxHeartbeats 1300000 in
set_option maxRecDepth 8192 in
private theorem preserveScalarBody (source : WellTypedScalarProgram program entryName)
    (profile : ScalarModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic)
    (adaptedModule : adapt symbolic = .ok target) (resolved : resolveHosts symbolic = .ok hosts)
    {runtime final : RuntimeState} {env : Env} {code : LCNF.Code .impure} {value : Value}
    {bytes : Nat} (execution : ScalarExecutionBudget program runtime env code final value bytes) :
    ∀ {fn : Function} {scope : Scope} {result : ScalarAbi} {labels : LabelContext}
      {tape : List Instruction} {body : Wasm.Program} {initial : Wasm.Store Host}
      {locals : Wasm.Locals} {witness : RefinementWitness} {reserve : Nat},
      ScalarPrepared program fn result scope code →
      compileCode (contextOf program fn) code = .ok tape →
      instructions symbolic fn labels tape = .ok body →
      ScalarFrame fn runtime initial witness (bytes + reserve) env locals →
      ScalarRun target.wasmModule hosts body initial locals witness final value result reserve := by
  have satisfies := FirBlueprint.Targets.CoreFragment.resolvedContracts adaptedModule resolved
  have aligned : ConcreteRuntimeCallsAligned symbolic target hosts :=
    concreteRuntimeCallsAligned_ofPipeline adaptedModule resolved
  have typing := source.toScalarProgram
  induction execution with
  | @ret env value runtime id found =>
    intro fn scope result labels tape body initial locals witness reserve prepared compiled adapted frame
    have typed : scopeAbi? scope id = some result := by cases prepared.typed; assumption
    obtain ⟨kind, slot, read, indexed, atSlot, matched⟩ := scalarMatchedLocal prepared.covers typed
    obtain ⟨physical, loaded, repr⟩ := ScalarFrameLocals.read frame.related found indexed atSlot matched
    have seq := Except.ok.inj (compiled.symm.trans (compileCoreReturn read))
    subst tape
    have get : instruction symbolic fn labels (.localGet id) = .ok (.localGet slot) :=
      instruction_localGet indexed
    have numeric : [.localGet slot, Wasm.Instruction.ret] = body := by
      simpa [instructions, get, instruction, Bind.bind, Except.bind, pure, Except.pure] using adapted
    subst body
    refine ⟨initial, physical, witness, .refl _, ?_, repr, ?_⟩
    · simpa using frame.state
    · rw [Wasm.wp_localGet_cons, loaded]
      change Wasm.wp _ (.ret :: []) _ _ _ _
      rw [Wasm.wp_ret_cons, frame.empty]
      rfl
  | @lit runtime lit env tail final value bytes binder valueEq next ih =>
    intro fn scope result labels tape body initial locals witness reserve prepared compiled adapted frame
    obtain ⟨abi, kind, declaration, headType, effective, destKind, tailReady⟩ := prepared.letParts
    obtain ⟨_, _, _, sameKind, destMatched⟩ := scalarLetKinds declaration headType
    cases (Except.ok.inj (sameKind.symm.trans effective))
    obtain ⟨dest, indexed, atSlot⟩ := scalarNumericSlot destKind
    have litType : literalAbi? lit = some abi := by simpa [valueEq, letAbi?] using headType
    by_cases natural : ∃ n, lit = .nat n
    · obtain ⟨n, rfl⟩ := natural
      have lane : abi = .tobject := (Option.some.inj litType).symm
      subst abi
      have head := compileCoreLiteral (contextOf program fn) (type_of_scalarAbi? declaration) valueEq
      obtain ⟨callee, tailTape, tailBody, called, tailCompiled, tailAdapted, rfl⟩ :=
        scalarLetCall (head := []) (reads := []) typing tailReady indexed head
          (by simp [instructions, pure, Except.pure]) compiled adapted
      have fits : initial.host.runtime.heap.AddressSpaceBudget
          (naturalAllocationBytes n + bytes + reserve) := by
        simpa [directLetAllocationCost, valueEq] using frame.state.budget
      obtain ⟨after, word, witness', invoked, related, repr, extension, _, clear, remaining⟩ :=
        literalHostStep (n := n) frame.state.related fits (by omega)
      have pending : after.host.runtime.heap.AddressSpaceBudget (bytes + reserve) := by
        simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using remaining
      exact scalarWpHostLet (slots := []) aligned satisfies called rfl rfl rfl
        frame indexed atSlot destMatched extension
        ⟨related, FirBlueprint.Targets.CoreFragment.AllObjectFields.literal frame.state.objects n, clear, pending⟩
        repr .nil invoked (fun updated nextFrame => ih tailReady tailCompiled tailAdapted nextFrame)
    · obtain ⟨inst, physical, compiledHead, adaptedHead, constant, repr, unchanged, charge⟩ :=
        scalarConstant (fn := fn) (symbolic := symbolic) (labels := labels) (runtime := runtime)
          (witness := witness) valueEq declaration litType (fun n eq => natural ⟨n, eq⟩)
      obtain ⟨tailTape, tailBody, tailCompiled, tailAdapted, rfl⟩ :=
        scalarLetBody typing tailReady indexed compiledHead adaptedHead compiled adapted
      have state : ScalarState (literal runtime lit).1 initial witness (bytes + reserve) := by
        rw [unchanged]
        simpa only [charge, Nat.zero_add] using frame.state
      obtain ⟨updated, stored, nextFrame⟩ :=
        frame.write indexed atSlot destMatched (.refl _) state repr
      obtain ⟨lastStore, lastValue, lastWitness, growth, lastState, lastRepr, ran⟩ :=
        ih tailReady tailCompiled tailAdapted nextFrame
      exact ⟨lastStore, lastValue, lastWitness, growth, lastState, lastRepr,
        scalarWpConstLet constant stored ran⟩
  | @ctor env args fields runtime info middle operand tail final value bytes binder valueEq operands allocated next ih =>
    intro fn scope result labels tape body initial locals witness reserve prepared compiled adapted frame
    obtain ⟨abi, kind, declaration, typed, effective, destKind, tailReady⟩ := prepared.letParts
    have typedCtor : letAbi? program scope abi (.ctor info args) = some abi := valueEq ▸ typed
    obtain ⟨rfl, layout, argTypes⟩ := scalarCtorParts typedCtor
    have destMatched : ScalarKindMatches .tobject kind := by
      obtain ⟨_, _, _, eq, matched⟩ := scalarLetKinds declaration typed
      exact Except.ok.inj (eq.symm.trans effective) ▸ matched
    obtain ⟨dest, indexed, atSlot⟩ := scalarNumericSlot destKind
    obtain ⟨rows, argRows, reads, related⟩ := scalarReadArgs prepared.covers argTypes
    obtain ⟨slots, readsAdapted, evalRead⟩ := scalarReadPlan (symbolic := symbolic) reads related labels
    have evaluated := scalarEvalArgs operands
    rw [argRows] at evaluated
    obtain ⟨physicals, loaded, reprs⟩ := evalRead frame.related evaluated
    obtain ⟨words, rfl, objectReprs, objects⟩ := scalarObjects reprs (by simp)
    let lanes := (rows.map Prod.snd).toArray
    have rowsSize : lanes.size = args.size := by simpa [lanes] using related.length_eq
    have fieldsSize : lanes.size = fields.size := by
      have len := congrArg List.length argRows
      have slotsSize := loaded.length_eq
      have actual := reprs.lengths.1
      have arguments := reprs.lengths.2
      simp only [List.length_map, Array.length_toList] at len actual arguments slotsSize
      omega
    have valid : ObjectConstructor info fields.size := by
      simpa only [← fieldsSize, rowsSize] using layout
    have head := compileCoreCtor (context := contextOf program fn)
      (type_of_scalarAbi? declaration) valueEq layout (scalarCompileArgs argRows reads)
    obtain ⟨callee, tailTape, tailBody, called, tailCompiled, tailAdapted, rfl⟩ :=
      scalarLetCall typing tailReady indexed head readsAdapted compiled adapted
    obtain ⟨after, word, witness', actualRuntime, actualValue, sourceStep, invoked, post,
      repr, extension, _, clear, budget⟩ :=
      constructorHostStep frame.state.related valid fieldsSize objectReprs frame.state.budget (by omega)
    rw [allocated] at sourceStep
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj sourceStep)
    have pending : after.host.runtime.heap.AddressSpaceBudget (bytes + reserve) := by
      simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using budget
    have objectFields := FirBlueprint.Targets.CoreFragment.AllObjectFields.constructor frame.state.objects
      (fun field mem => objects field (Array.mem_toList_iff.mpr mem)) allocated
    have params : (RuntimeOp.allocCtor info lanes .tobject).signature.params.size =
        (words.map (fun x => physicalOfLane (.word32 x))).length := by
      simpa [RuntimeOp.signature, fieldsSize] using objectReprs.length_eq.symm
    exact scalarWpHostLet aligned satisfies called rfl params rfl frame indexed atSlot destMatched
      extension ⟨post, objectFields, clear, pending⟩
      (physicalOfLane_related (FirBlueprint.Targets.CoreFragment.relatedWord repr)) loaded invoked
      (fun updated nextFrame => ih tailReady tailCompiled tailAdapted nextFrame)
  | @proj env object runtime index operand tail final value bytes binder id valueEq found projected next ih =>
    intro fn scope result labels tape body initial locals witness reserve prepared compiled adapted frame
    obtain ⟨abi, kind, declaration, typed, effective, destKind, tailReady⟩ := prepared.letParts
    have typedProj : letAbi? program scope abi (.oproj index id) = some abi := valueEq ▸ typed
    have objectType : scopeAbi? scope id = some .tobject := by
      by_contra absent
      simp [letAbi?, absent] at typedProj
    have lane : abi = .tobject := by simpa [letAbi?, objectType] using typedProj.symm
    subst abi
    have destMatched : ScalarKindMatches .tobject kind := by
      obtain ⟨_, _, _, eq, matched⟩ := scalarLetKinds declaration typed
      exact Except.ok.inj (eq.symm.trans effective) ▸ matched
    obtain ⟨dest, destSlot, destAt⟩ := scalarNumericSlot destKind
    obtain ⟨_, slot, read, indexed, atSlot, matched⟩ := scalarMatchedLocal prepared.covers objectType
    obtain ⟨physical, loaded, repr⟩ := ScalarFrameLocals.read frame.related found indexed atSlot matched
    obtain ⟨word, rfl, objectRepr⟩ := scalarObjectOperand repr
    have head := compileCoreProj (context := contextOf program fn)
      (type_of_scalarAbi? declaration) valueEq read
    have one : instructions symbolic fn labels [.localGet id] = .ok [.localGet slot] := by
      simp [instructions, instruction_localGet indexed, Bind.bind, Except.bind, pure, Except.pure]
    obtain ⟨callee, tailTape, tailBody, called, tailCompiled, tailAdapted, rfl⟩ :=
      scalarLetCall typing tailReady destSlot head one compiled adapted
    obtain ⟨ref, rfl⟩ := FirBlueprint.Targets.CoreFragment.AllObjectFields.projection frame.state.objects projected
    obtain ⟨resultWord, invoked, repr⟩ := objectProjectionHostStep frame.state.related objectRepr projected
    rw [FirBlueprint.Targets.CoreFragment.clearFailure_eq frame.state.clear] at invoked
    exact scalarWpHostLet (slots := [slot]) aligned satisfies called rfl rfl rfl
      frame destSlot destAt destMatched (.refl _) frame.state (physicalOfLane_related repr)
      (.cons loaded .nil) invoked (fun updated nextFrame => ih tailReady tailCompiled tailAdapted nextFrame)
  | @box env input runtime type middle operand tail final value bytes binder id valueEq found boxed next ih =>
    intro fn scope result labels tape body initial locals witness reserve prepared compiled adapted frame
    obtain ⟨abi, kind, declaration, typed, effective, destKind, tailReady⟩ := prepared.letParts
    have typedBox : letAbi? program scope abi (.box type id) = some abi := valueEq ▸ typed
    obtain ⟨lane, rfl, boxType, notObject, inputType⟩ := scalarBoxParts typedBox
    obtain ⟨boxKind, semanticType, physicalKind, host, _⟩ := scalarBoxKind notObject
    have sourceType : type = boxKind.semanticType := (type_of_scalarAbi? boxType).trans semanticType.symm
    have raw : letValueKind binder = .ok (boxResultKind type .tobject) := by
      rw [letValueKind, valueEq, type_of_scalarAbi? declaration]
      rfl
    have eq : effectiveLetValueKind program binder = .ok (boxResultKind type .tobject) := by
      simp [effectiveLetValueKind, valueEq, raw, Bind.bind, Except.bind, pure, Except.pure]
    have same := Except.ok.inj (effective.symm.trans eq)
    subst kind
    have destMatched : ScalarKindMatches .tobject (boxResultKind type .tobject) := by
      obtain ⟨_, _, _, eq', matched⟩ := scalarLetKinds declaration typed
      exact Except.ok.inj (eq'.symm.trans eq) ▸ matched
    obtain ⟨dest, destSlot, destAt⟩ := scalarNumericSlot destKind
    obtain ⟨inputKind, slot, read, indexed, atSlot, matched⟩ :=
      scalarMatchedLocal prepared.covers inputType
    obtain ⟨physical, loaded, repr⟩ := ScalarFrameLocals.read frame.related found indexed atSlot matched
    rw [← physicalKind] at repr
    obtain ⟨scalar, kindEq, rfl, rfl⟩ := repr.boxedScalar_of_kind
    have readType := (matchingScalar matched notObject).trans physicalKind.symm
    have get : getLocal (contextOf program fn) id = .ok (.localGet id, boxKind.abiKind) := by
      simp [getLocal, read, readType]
    have checked : checkedAbiKind type = .ok boxKind.abiKind :=
      (scalarCheckedAbi boxType).trans (congrArg Except.ok physicalKind.symm)
    have head := compileLetValue_box valueEq raw get checked
    have one : instructions symbolic fn labels [.localGet id] = .ok [.localGet slot] := by
      simp [instructions, instruction_localGet indexed, Bind.bind, Except.bind, pure, Except.pure]
    obtain ⟨callee, tailTape, tailBody, called, tailCompiled, tailAdapted, rfl⟩ :=
      scalarLetCall typing tailReady destSlot head one compiled adapted
    rw [sourceType] at boxed
    have budget : initial.host.runtime.heap.AddressSpaceBudget (scalarBoxAllocationBytes operand + (bytes + reserve)) :=
      by simpa only [← Nat.add_assoc] using frame.state.budget
    obtain ⟨heap, word, concrete, remaining⟩ := scalarBoxWithinBudget frame.state.related.heap.frontier
      (kindEq.symm ▸ boxed) budget
    obtain ⟨actualRuntime, actualValue, witness', extension, _, related, repr, sourceStep⟩ :=
      FirTalos.Concrete.ConcreteRuntimeRel.boxScalarAtResultKind frame.state.related concrete
    rw [kindEq, boxed] at sourceStep
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj sourceStep)
    have repr' : ValueRel witness' (boxResultKind type .tobject) (.word32 word) operand := by
      simpa only [kindEq, ← sourceType] using repr
    obtain ⟨invoked, post, resultRel⟩ := boxStep_of_refines kindEq concrete boxed related repr'
    have pending : (replaceHeap initial heap).host.runtime.heap.AddressSpaceBudget (bytes + reserve) := by
      exact remaining
    have objectFields := scalarFieldsAfterBox frame.state.objects kindEq boxed
    exact scalarWpHostLet (slots := [slot]) aligned satisfies called (host _) rfl rfl
      frame destSlot destAt destMatched extension ⟨post, objectFields, rfl, pending⟩
      ((physicalOfLane_related resultRel).ofRefines destMatched) (.cons loaded .nil) invoked
      (fun updated nextFrame => ih tailReady tailCompiled tailAdapted nextFrame)
  | @unbox env object runtime operand tail final value bytes binder id valueEq found unboxed compatible next ih =>
    intro fn scope result labels tape body initial locals witness reserve prepared compiled adapted frame
    obtain ⟨abi, kind, declaration, typed, effective, destKind, tailReady⟩ := prepared.letParts
    have typedUnbox : letAbi? program scope abi (.unbox id) = some abi := valueEq ▸ typed
    obtain ⟨notObject, inputType⟩ := scalarUnboxParts typedUnbox
    obtain ⟨boxKind, semanticType, physicalKind, _, host⟩ := scalarBoxKind notObject
    have sourceType : binder.type = boxKind.semanticType :=
      (type_of_scalarAbi? declaration).trans semanticType.symm
    have raw : letValueKind binder = .ok boxKind.abiKind := by
      rw [letValueKind, valueEq, physicalKind]
      exact scalarCheckedAbi declaration
    have eq : effectiveLetValueKind program binder = .ok boxKind.abiKind := by
      simp [effectiveLetValueKind, valueEq, raw, Bind.bind, Except.bind, pure, Except.pure]
    have same := Except.ok.inj (effective.symm.trans eq)
    subst kind
    have destMatched : ScalarKindMatches abi boxKind.abiKind := by
      rw [physicalKind]
      exact matchingSelf abi
    obtain ⟨dest, destSlot, destAt⟩ := scalarNumericSlot destKind
    obtain ⟨inputKind, slot, read, indexed, atSlot, matched⟩ :=
      scalarMatchedLocal prepared.covers inputType
    obtain ⟨physical, loaded, repr⟩ := ScalarFrameLocals.read frame.related found indexed atSlot matched
    obtain ⟨word, rfl, objectRepr⟩ := scalarObjectOperand repr
    have get : getLocal (contextOf program fn) id = .ok (.localGet id, inputKind) := by
      simp [getLocal, read]
    have head := compileLetValue_unbox valueEq raw get
    have one : instructions symbolic fn labels [.localGet id] = .ok [.localGet slot] := by
      simp [instructions, instruction_localGet indexed, Bind.bind, Except.bind, pure, Except.pure]
    obtain ⟨callee, tailTape, tailBody, called, tailCompiled, tailAdapted, rfl⟩ :=
      scalarLetCall typing tailReady destSlot head one compiled adapted
    rw [sourceType] at unboxed
    obtain ⟨read, concrete, readFacts⟩ := FirTalos.Concrete.ConcreteRuntimeRel.unboxFacts_of_sourceCompatible
      frame.state.related objectRepr (compatible boxKind sourceType) unboxed
    obtain ⟨invoked, _, resultRel⟩ := unboxStep_of_refines frame.state.related concrete unboxed readFacts.1
    rw [FirBlueprint.Targets.CoreFragment.clearFailure_eq frame.state.clear] at invoked
    rw [physicalKind] at resultRel
    exact scalarWpHostLet (slots := [slot]) aligned satisfies called host rfl rfl
      frame destSlot destAt destMatched (.refl _) frame.state resultRel (.cons loaded .nil) invoked
      (fun updated nextFrame => ih tailReady tailCompiled tailAdapted nextFrame)
  | caseOf selected next ih =>
    intro fn scope result labels tape body initial locals witness reserve prepared compiled adapted frame
    exact scalarCaseRun typing aligned satisfies prepared selected compiled adapted frame
      (fun ready compiled adapted => ih ready compiled adapted frame)
  | @call env args values name code calleeEnv runtime middle operand calleeBytes tail final value bytes binder declaration
      valueEq operands found codeEq bound callee next calleeIH nextIH =>
    intro fn scope result labels tape body initial locals witness reserve prepared compiled adapted frame
    obtain ⟨abi, kind, type, typed, effective, destKind, tailReady⟩ := prepared.letParts
    have typedCall : callAbi? program scope name args = some abi := by
      simpa [valueEq, letAbi?] using typed
    obtain ⟨targetDecl, paramScope, targetFound, parameterTypes, resultType, argTypes, nonempty⟩ :=
      callParts typedCall
    obtain rfl := Option.some.inj (targetFound.symm.trans found)
    obtain ⟨calledKind, resultKind, destMatched⟩ := selectedScalarResult resultType
    have raw : letValueKind binder = .ok (FirBlueprint.Targets.ScalarFragment.scalarKind abi) := by
      rw [letValueKind, valueEq]
      exact scalarCheckedAbi type
    have eq : effectiveLetValueKind program binder = .ok calledKind := by
      simp [effectiveLetValueKind, valueEq, raw, found, resultKind,
        matchingCompatible destMatched (matchingSelf abi), Bind.bind, Except.bind, pure, Except.pure]
    have same := Except.ok.inj (effective.symm.trans eq)
    subst kind
    obtain ⟨dest, destSlot, destAt⟩ := scalarNumericSlot destKind
    obtain ⟨rows, argRows, reads, related⟩ := scalarReadArgs prepared.covers argTypes
    have argsCompiled := scalarCompileNamedArgs (context := contextOf program fn) typing (FirBlueprint.Targets.CoreFragment.targetMember found)
      parameterTypes argRows reads related
    have head : compileLetValue (contextOf program fn) binder =
        .ok (readInstructions rows ++ [.call (.declaration name)]) := by
      simp [compileLetValue, raw, valueEq, found, nonempty, argsCompiled, Bind.bind, Except.bind, pure, Except.pure]
    obtain ⟨slots, readsAdapted, evalRead⟩ := scalarReadPlan (symbolic := symbolic) reads related labels
    have evaluated := scalarEvalArgs operands
    rw [argRows] at evaluated
    obtain ⟨physicals, loaded, reprs⟩ := evalRead frame.related evaluated
    obtain ⟨index, tailTape, tailBody, called, tailCompiled, tailAdapted, rfl⟩ :=
      scalarLetCall typing tailReady destSlot head readsAdapted compiled adapted
    obtain ⟨calleeScope, calleeResult, calleeFn, wasm, targetIndex, layout⟩ :=
      scalarDeclarationLayout source profile lowered adaptedModule found codeEq
    obtain rfl := Option.some.inj (layout.called.symm.trans called)
    obtain rfl := Option.some.inj (layout.paramScope.symm.trans parameterTypes)
    obtain rfl := Option.some.inj (layout.resultType.symm.trans resultType)
    obtain ⟨calleeBody, adaptedCallee, bodyEq⟩ := layout.adapted
    have callFrame := scalarEntryFrame layout frame.state bound reprs
    rw [Nat.add_assoc] at callFrame
    obtain ⟨after, physical, nextWitness, extension, state, repr, ran⟩ :=
      calleeIH layout.prepared layout.compiled adaptedCallee callFrame
    have arity := reprs.lengths.1.trans (Array.length_toList.trans
      (FirBlueprint.Targets.CoreFragment.bindParams_arity bound).symm)
    have fullBody : Wasm.wp target.wasmModule wasm.body (ExactReturnControlPost after physical)
        initial (wasm.toLocals physicals) hosts.env := by
      rw [bodyEq]
      exact Wasm.wp_append_of_no_fallthrough (by intro store locals; simp [ExactReturnControlPost]) ran
    have returned := scalarFunctionReturns layout arity fullBody
    obtain ⟨updated, stored, nextFrame⟩ := frame.write destSlot destAt destMatched extension state repr
    obtain ⟨lastStore, lastValue, lastWitness, growth, lastState, lastRepr, continued⟩ :=
      nextIH tailReady tailCompiled tailAdapted nextFrame
    exact ⟨lastStore, lastValue, lastWitness, extension.trans growth, lastState, lastRepr,
      FirBlueprint.Targets.CoreFragment.wpDirectLet loaded frame.empty nextFrame.empty returned stored continued⟩

/-- Exports preserve guarded scalar executions from related inputs, given the
allocation reservation of the execution and object-valued constructor fields. -/
def PreservesWellTypedScalarExecution (program : ImpureProgram) (entryName : Name)
    (target : AdaptedModule) (hosts : ResolvedHosts) : Prop :=
  ∀ {runtime final : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {args : Array Value} {physicals : List Wasm.Value} {bytes : Nat} {value : Value}
    {decl : LCNF.Decl .impure} {code : LCNF.Code .impure} {env : Env} {scope : Scope} {result : ScalarAbi},
    ConcreteRuntimeRel initial.host.runtime witness runtime →
    AllObjectFields runtime →
    initial.host.failure? = none →
    initial.host.runtime.heap.AddressSpaceBudget bytes →
    program.findDecl? entryName = some decl →
    decl.value = .code code →
    paramScope? decl = some scope →
    scalarAbi? decl.type = some result →
    bindParams decl.params args = .ok env →
    ScalarArguments witness (scope.map Prod.snd) physicals args.toList →
    ScalarExecutionBudget program runtime env code final value bytes →
    ConcreteExportTerminatesWith hosts.env target.wasmModule entryName.toString initial
      physicals.reverse (RefinedReturnPost final value (ScalarAbi.kind result) [])

/-- The production compiler preserves every successful charged execution of
a well-typed mixed scalar program whose reached unboxes are compatible. -/
theorem wellTypedScalarUniversalPreservation
    {program : Fir.LeanIR.ImpureProgram} {entryName : Lean.Name}
    (source : WellTypedScalarProgram program entryName) :
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      PreservesWellTypedScalarExecution program entryName target hosts := by
  obtain ⟨_, _, _, _, symbolic, target, hosts, lowered, validated, adapted, resolved⟩ :=
    wellTypedScalarCompilerAcceptance source
  obtain ⟨other, otherLowered, profile⟩ := wellTypedScalarLowering source
  have same := Except.ok.inj (otherLowered.symm.trans lowered)
  subst other
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro runtime final initial witness args physicals bytes value decl code env scope result related objects
    clear budget found codeEq paramScope resultType bound operands execution
  obtain ⟨ps, res, fn, wasm, index, layout⟩ :=
    scalarDeclarationLayout source profile lowered adapted found codeEq
  obtain rfl := Option.some.inj (layout.paramScope.symm.trans paramScope)
  obtain rfl := Option.some.inj (layout.resultType.symm.trans resultType)
  obtain ⟨body, numeric, wasmBody⟩ := layout.adapted
  have state : ScalarState runtime initial witness bytes := ⟨related, objects, clear, budget⟩
  have frame := scalarEntryFrame layout state bound operands
  obtain ⟨after, physical, nextWitness, _, state, repr, ran⟩ :=
    preserveScalarBody source profile lowered adapted resolved execution (reserve := 0)
      layout.prepared layout.compiled numeric (by simpa using frame)
  have size := operands.lengths.1.trans (Array.length_toList.trans
    (FirBlueprint.Targets.CoreFragment.bindParams_arity bound).symm)
  have full : Wasm.wp target.wasmModule wasm.body (ExactReturnControlPost after physical)
      initial (wasm.toLocals physicals) hosts.env := by
    rw [wasmBody]
    exact Wasm.wp_append_of_no_fallthrough (by intro store locals; simp [ExactReturnControlPost]) ran
  obtain ⟨fuelBound, terminates⟩ := scalarFunctionReturns layout size full
  refine ⟨index, layout.exported, fuelBound, ?_⟩
  intro fuel enough
  obtain ⟨values, store, ran, rfl, rfl⟩ := terminates fuel enough
  exact ⟨_, _, ran, nextWitness, physical, state.related, state.clear, by cases res <;> exact repr, rfl⟩

namespace Examples

open private FirBlueprint.Targets.ScalarFragment.Examples.roundTripDecl
  helperDecl roundTripBody helperSome boolBranchDecl boolBranchBody boolArm letBind
  from FirBlueprint.Targets.ScalarFragmentLowering

private theorem roundTripBudget (x : UInt64) :
    ScalarExecutionBudget roundTripProgram {} [(⟨`input⟩, .scalar (.uint64 x))]
      roundTripBody (roundTripRuntime x) (.scalar (.uint64 x))
      (boxScalarAllocationBytes + constructorAllocationBytes someInfo) := by
  change ScalarExecutionBudget roundTripProgram {} _
    roundTripBody (roundTripRuntime x) (.scalar (.uint64 x))
    (boxScalarAllocationBytes + (constructorAllocationBytes someInfo + (0 + 0)))
  refine .box rfl rfl (middle := semanticBoxResult {} (.uint64 x))
    (value := .object (.heap 0)) rfl ?_
  refine .ctor rfl (fields := #[.object (.heap 0)]) (by cbv) (middle := roundTripRuntime x) (value := .object (.heap 1)) rfl ?_
  refine .call rfl (values := #[.object (.heap 1)]) (by cbv) (target := helperDecl)
    rfl rfl (by cbv) ?_ (.ret rfl)
  refine .caseOf (arm := helperSome) ⟨.object (.heap 1), 1, rfl, rfl, rfl⟩ ?_
  refine .proj rfl rfl (value := .object (.heap 0)) rfl ?_
  refine .unbox rfl rfl (value := .scalar (.uint64 x)) rfl ?_ (.ret rfl)
  intro kind type
  have lane : kind = .uint64 := by
    cases kind <;> first
      | rfl
      | exact absurd (congrArg Expr.constName! type) (by decide +kernel)
  subst kind
  exact .heap _ (.uint64 x) rfl rfl rfl rfl

private theorem boolBranchBudget (input : Bool) :
    ScalarExecutionBudget boolBranchProgram {} [(⟨`input⟩, .scalar (.uint8 (boolInput input)))]
      boolBranchBody {} (.scalar (.uint64 (boolResult input))) 0 := by
  cases input
  · refine .caseOf (arm := boolArm `zero 41) ⟨_, 0, rfl, rfl, rfl⟩ ?_
    unfold boolArm letBind
    apply ScalarExecutionBudget.lit (bytes := 0) (literalValue := .uint64 41) rfl
    exact .ret rfl
  · refine .caseOf (arm := boolArm `one 73) ⟨_, 1, rfl, rfl, rfl⟩ ?_
    unfold boolArm letBind
    apply ScalarExecutionBudget.lit (bytes := 0) (literalValue := .uint64 73) rfl
    exact .ret rfl

/-- The universal theorem instantiated at the box, constructor, projection,
and local call example. Every UInt64 input returns through the i64 lane. -/
theorem uint64BoxRoundTripUniversalPreservation (x : UInt64) :
    ConcreteExportTerminatesWith roundTripHosts.env roundTripTarget.wasmModule
      roundTripEntry.toString (initialStore roundTripSymbolic roundTripTarget.wasmModule) [.i64 x]
      (RefinedReturnPost (roundTripRuntime x) (.scalar (.uint64 x)) .uint64 []) := by
  obtain ⟨symbolic, target, hosts, lowered, _, adapted, resolved, preserves⟩ :=
    wellTypedScalarUniversalPreservation uint64BoxRoundTripWellTyped
  obtain rfl := Except.ok.inj (roundTripCompilerAcceptance.1.symm.trans lowered)
  obtain rfl := Except.ok.inj (roundTripCompilerAcceptance.2.2.1.symm.trans adapted)
  obtain rfl := Except.ok.inj (roundTripCompilerAcceptance.2.2.2.symm.trans resolved)
  exact preserves (witness := initialWitness #[] #[])
    (ConcreteRuntimeRel.moduleInitial #[] #[] []) (by simp [AllObjectFields]) rfl
    (by constructor <;> decide +kernel) (decl := FirBlueprint.Targets.ScalarFragment.Examples.roundTripDecl) rfl rfl
    (scope := [(`input, .uint64)]) rfl (result := .uint64) rfl rfl
    (.cons (.word64 .uint64) .nil) (roundTripBudget x)

/-- A Bool argument in the i32 lane selects 41 or 73 in the i64 lane. -/
theorem boolScalarBranchUniversalPreservation (input : Bool) :
    ConcreteExportTerminatesWith boolBranchHosts.env boolBranchTarget.wasmModule
      boolBranchEntry.toString (initialStore boolBranchSymbolic boolBranchTarget.wasmModule)
      [.i32 (UInt32.ofNat (boolInput input).toNat)]
      (RefinedReturnPost {} (.scalar (.uint64 (boolResult input))) .uint64 []) := by
  obtain ⟨symbolic, target, hosts, lowered, _, adapted, resolved, preserves⟩ :=
    wellTypedScalarUniversalPreservation boolScalarBranchWellTyped
  obtain rfl := Except.ok.inj (boolBranchCompilerAcceptance.1.symm.trans lowered)
  obtain rfl := Except.ok.inj (boolBranchCompilerAcceptance.2.2.1.symm.trans adapted)
  obtain rfl := Except.ok.inj (boolBranchCompilerAcceptance.2.2.2.symm.trans resolved)
  exact preserves (witness := initialWitness #[] #[])
    (ConcreteRuntimeRel.moduleInitial #[] #[] []) (by simp [AllObjectFields]) rfl
    (by constructor <;> decide +kernel) (decl := boolBranchDecl) rfl rfl
    (scope := [(`input, .uint8)]) rfl (result := .uint64) rfl rfl
    (.cons (.word32 (word := Word32.ofUInt8 _) (.uint8 rfl)) .nil) (boolBranchBudget input)

end Examples

end FirBlueprint.Targets.ScalarFragment
