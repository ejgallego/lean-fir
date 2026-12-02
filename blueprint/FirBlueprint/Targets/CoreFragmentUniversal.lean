import FirBlueprint.Targets.CoreFragmentUniversalLayout

/-! Dynamic preservation for the object-field core fragment. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.CoreFragment

namespace FirBlueprint.Targets.CoreFragment

/-- Every constructor field in the source heap contains an object reference,
including tagged objects. The concrete runtime relation supplies the
representation of each field, so its ABI kind need not be exactly `.tobject`. -/
def AllObjectFields (runtime : RuntimeState) : Prop :=
  ∀ location cell ctor, (location, cell) ∈ runtime.heap → cell.object = .ctor ctor →
    ∀ field ∈ ctor.objectFields, ∃ ref, field = .object ref

private theorem AllObjectFields.alloc {runtime : RuntimeState} {object : HeapObject}
    (heap : AllObjectFields runtime)
    (fields : ∀ ctor, object = .ctor ctor → ∀ field ∈ ctor.objectFields,
      ∃ ref, field = .object ref) :
    AllObjectFields (alloc runtime object).1 := by
  intro location cell ctor member kind
  rcases List.mem_cons.mp member with new | old
  · cases new
    exact fields ctor kind
  · exact heap location cell ctor old kind

private theorem AllObjectFields.literal {runtime : RuntimeState} (heap : AllObjectFields runtime)
    (n : Nat) : AllObjectFields (literal runtime (.nat n)).1 := by
  rw [Fir.LeanIR.Impure.literal]
  split
  · exact heap
  · exact heap.alloc (fun _ impossible => by cases impossible)

private theorem AllObjectFields.addition {runtime : RuntimeState} (heap : AllObjectFields runtime)
    (left right : Value) (n : Nat) :
    AllObjectFields (NatFragment.additionRuntime runtime left right n) := by
  intro location cell ctor member kind
  exact heap.literal n location cell ctor member kind

private theorem AllObjectFields.constructor {runtime middle : RuntimeState}
    {info : LCNF.CtorInfo} {fields : Array Value} {value : Value}
    (heap : AllObjectFields runtime)
    (objects : ∀ field ∈ fields, ∃ ref, field = .object ref)
    (allocated : allocCtor runtime info fields = .ok (middle, value)) :
    AllObjectFields middle := by
  by_cases arity : fields.size = info.size
  · by_cases empty : (info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0
    · rw [allocCtor_empty_eq _ _ _ arity empty] at allocated
      cases allocated
      exact heap
    · rw [allocCtor_nonempty_eq _ _ _ arity empty] at allocated
      cases allocated
      apply heap.alloc
      intro ctor equal
      cases equal
      exact objects
  · simp [allocCtor, arity, Bind.bind, Except.bind] at allocated

private theorem findCellMember {heap : Heap} {location : Location} {cell : HeapCell}
    (found : findCell? heap location = some cell) : (location, cell) ∈ heap := by
  induction heap with
  | nil => simp [findCell?] at found
  | cons row tail ih =>
    obtain ⟨address, prior⟩ := row
    by_cases same : address = location
    · simp [findCell?, same] at found
      simp [same, found]
    · exact List.mem_cons_of_mem _ (ih (by simpa [findCell?, same] using found))

private theorem AllObjectFields.projection {runtime : RuntimeState}
    {object value : Value} {index : Nat} (heap : AllObjectFields runtime)
    (projected : getObjectField runtime object index = .ok value) :
    ∃ ref, value = .object ref := by
  unfold getObjectField at projected
  cases found : getConstructor runtime object with
  | error fault => simp [found, Bind.bind, Except.bind] at projected
  | ok triple =>
    obtain ⟨location, cell, ctor⟩ := triple
    have facts : findCell? runtime.heap location = some cell ∧ cell.object = .ctor ctor := by
      cases object with
      | object ref =>
        cases ref with
        | tagged payload => simp [getConstructor] at found
        | heap address =>
          unfold getConstructor getLiveCell at found
          cases lookupEq : findCell? runtime.heap address with
          | none => simp [lookupEq, Bind.bind, Except.bind] at found
          | some item =>
            cases live : item.live <;> cases kind : item.object <;>
              simp [lookupEq, live, kind, Bind.bind, Except.bind, pure, Except.pure] at found
            obtain ⟨rfl, rfl, rfl⟩ := found
            exact ⟨lookupEq, kind⟩
      | _ => simp [getConstructor] at found
    have atField : ctor.objectFields[index]? = some value := by
      cases field : ctor.objectFields[index]? <;>
        simp_all [Bind.bind, Except.bind, pure, Except.pure]
    exact heap location cell ctor (findCellMember facts.1) facts.2 value (Array.mem_of_getElem? atField)

open FirTalos (AdaptedModule LabelContext findFVar? instructions callIndex? abiKind)
open Fir.LeanIR.ImpureHygiene (paramIds)
open FirBlueprint.Targets.NatFragment (objectRows)
open private FirBlueprint.Targets.CoreFragment.relatedWord
  FirBlueprint.Targets.CoreFragment.wpHostLet FirBlueprint.Targets.CoreFragment.wpTagReturn
  FirBlueprint.Targets.CoreFragment.resolvedContracts from FirBlueprint.Targets.CoreFragmentPreservation
open private FirBlueprint.Targets.CoreFragment.bindParams_arity from FirBlueprint.Targets.CoreFragmentExecution
open private FirTalos.Concrete.lookup_eq_some_mem FirTalos.Concrete.bindParamPairsFold_eq
  FirTalos.Concrete.findFVar?_append_eq_some_of_getElem?
  from FirTalos.ConcreteReuseCapacityCacheCorrectness

private abbrev physical (word : Word32) : Wasm.Value := physicalOfLane (.word32 word)

private abbrev ObjectWords (witness : RefinementWitness) (words : List Word32) (values : List Value) :=
  List.Forall₂ (fun word value => ValueRel witness .tobject (.word32 word) value) words values

private theorem object_of_related {witness : RefinementWitness} {word : Word32} {value : Value}
    (related : ValueRel witness .tobject (.word32 word) value) : ∃ ref, value = .object ref := by
  cases related with
  | tobject repr => exact ⟨_, rfl⟩

private theorem ObjectWords.objects {witness : RefinementWitness} {words : List Word32} {values : List Value}
    (related : ObjectWords witness words values) : ∀ value ∈ values, ∃ ref, value = .object ref := by
  induction related with
  | nil => simp
  | cons head _ ih =>
    intro value mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact object_of_related head
    · exact ih value rest

/-- At each source binder the target stores the corresponding object word in
its actual compiler-assigned slot. All accepted local kinds use the same
physical lane. Runtime representation is tracked at the common object kind. -/
private def CoreLocals (fn : Function) (witness : RefinementWitness) (env : Env)
    (locals : Wasm.Locals) : Prop :=
  ∀ {id : FVarId} {value : Value}, lookup env id = some value →
    ∃ slot word, findFVar? (functionBindings fn) id = some slot ∧
      locals.get slot = some (physical word) ∧ ValueRel witness .tobject (.word32 word) value

private theorem CoreLocals.read {fn : Function} {witness : RefinementWitness} {env : Env}
    {locals : Wasm.Locals} {id : FVarId} {value : Value} {slot : Nat}
    (related : CoreLocals fn witness env locals) (found : lookup env id = some value)
    (indexed : findFVar? (functionBindings fn) id = some slot) :
    ∃ word, locals.get slot = some (physical word) ∧ ValueRel witness .tobject (.word32 word) value := by
  obtain ⟨i, word, foundIndex, load, repr⟩ := related found
  rw [indexed] at foundIndex
  cases foundIndex
  exact ⟨word, load, repr⟩

private theorem CoreReads.evaluate {fn : Function} {witness : RefinementWitness} {env : Env}
    {locals : Wasm.Locals} {args : Array (LCNF.Arg .impure)} {slots : List Nat} {values : Array Value}
    (reads : CoreReads fn args.toList slots) (related : CoreLocals fn witness env locals)
    (evaluated : evalArgs env args = .ok values) :
    ∃ words, List.Forall₂ (fun i v => locals.get i = some v) slots (words.map physical) ∧
      ObjectWords witness words values.toList := by
  have listEq : args.toList.mapM (evalArg env) = .ok values.toList := by
    rw [← Array.toList_mapM]
    change Array.toList <$> evalArgs env args = _
    rw [evaluated]
    rfl
  clear evaluated
  generalize args.toList = xs at reads listEq
  generalize values.toList = vs at listEq ⊢
  induction reads generalizing vs with
  | nil =>
    simp [List.mapM_nil, pure, Except.pure] at listEq
    subst vs
    exact ⟨[], .nil, .nil⟩
  | @cons id slot args slots indexed rest ih =>
    cases found : lookup env id with
    | none => simp [List.mapM_cons, evalArg, found, Bind.bind, Except.bind] at listEq
    | some value =>
      cases mapped : args.mapM (evalArg env) with
      | error err => simp [List.mapM_cons, evalArg, found, mapped, Bind.bind, Except.bind] at listEq
      | ok values =>
        simp [List.mapM_cons, evalArg, found, mapped, Bind.bind, Except.bind, pure, Except.pure] at listEq
        subst vs
        obtain ⟨word, loaded, repr⟩ := related.read found indexed
        obtain ⟨words, loads, reprs⟩ := ih values mapped
        exact ⟨word :: words, .cons loaded loads, .cons repr reprs⟩

private structure CoreState (runtime : RuntimeState) (store : Wasm.Store Host)
    (witness : RefinementWitness) (bytes : Nat) : Prop where
  related : ConcreteRuntimeRel store.host.runtime witness runtime
  objects : AllObjectFields runtime
  installed : store.host.externals = natAddProvider
  clear : store.host.failure? = none
  budget : store.host.runtime.heap.AddressSpaceBudget bytes

private structure CoreFrame (fn : Function) (runtime : RuntimeState) (store : Wasm.Store Host)
    (witness : RefinementWitness) (bytes : Nat) (env : Env) (locals : Wasm.Locals) : Prop where
  state : CoreState runtime store witness bytes
  related : CoreLocals fn witness env locals
  slots : locals.params.length + locals.locals.length = (functionBindings fn).length
  empty : locals.values = []

private theorem CoreFrame.write {fn : Function} {runtime middle : RuntimeState}
    {initial after : Wasm.Store Host} {witness nextWitness : RefinementWitness}
    {bytes restBytes slot : Nat} {env : Env} {locals : Wasm.Locals} {id : FVarId}
    {value : Value} {word : Word32}
    (frame : CoreFrame fn runtime initial witness bytes env locals)
    (dest : findFVar? (functionBindings fn) id = some slot)
    (extension : witness.Extends nextWitness)
    (state : CoreState middle after nextWitness restBytes)
    (represented : ValueRel nextWitness .tobject (.word32 word) value) :
    ∃ updated, locals.set? slot (physical word) = some updated ∧
      CoreFrame fn middle after nextWitness restBytes (bind env id value) updated := by
  have bounded := findFVar?_lt_length dest
  obtain ⟨updated, stored⟩ := locals_set?_exists (value := physical word) (by rwa [frame.slots])
  have lengths := locals_lengths_of_set? stored
  have update := localUpdate_of_set? stored
  have stackUnchanged : updated.values = locals.values := by
    unfold Wasm.Locals.set? at stored
    split at stored
    · cases stored; rfl
    · split at stored
      · cases stored; rfl
      · cases stored
  refine ⟨updated, stored, state, ?_, by rw [lengths.1, lengths.2, frame.slots],
    stackUnchanged.trans frame.empty⟩
  intro candidate old found
  by_cases same : id.name = candidate.name
  · have eq : value = old := by simpa [Fir.LeanIR.Impure.bind, lookup, same] using found
    subst old
    refine ⟨slot, word, ?_, update.1, represented⟩
    rwa [← findFVar?_eq_of_name_eq _ same]
  · have oldFound : lookup env candidate = some old := by simpa [Fir.LeanIR.Impure.bind, lookup, same] using found
    obtain ⟨index, raw, foundIndex, loaded, related⟩ := frame.related oldFound
    have different := findFVar?_ne_of_name_ne _ same dest foundIndex
    exact ⟨index, raw, foundIndex, (update.2 different.symm).trans loaded,
      related.witnessExtension extension⟩

private theorem coreEntryFrame {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : CoreDeclarationLayout program symbolic target name decl code fn wasm index)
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

private theorem clearFailure_eq {store : Wasm.Store Host} (clear : store.host.failure? = none) :
    clearFailure store = store := by
  cases store
  rename_i host
  cases host
  simp_all [clearFailure]

private theorem wpDirectLet {module : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial final : Wasm.Store Host} {locals updated : Wasm.Locals} {index dest : Nat}
    {slots : List Nat} {args : List Wasm.Value} {result : Wasm.Value} {rest : Wasm.Program}
    {Q : Wasm.Assertion Host}
    (loaded : List.Forall₂ (fun i v => locals.get i = some v) slots args)
    (empty : locals.values = []) (stillEmpty : updated.values = [])
    (called : Wasm.TerminatesWith env module index initial args.reverse (ExactReturnPost final result []))
    (stored : locals.set? dest result = some updated)
    (continued : Wasm.wp module rest Q final updated env) :
    Wasm.wp module (slots.map Wasm.Instruction.localGet ++ .call index :: .localSet dest :: rest)
      Q initial locals env := by
  have reset (l : Wasm.Locals) (h : l.values = []) : { l with values := [] } = l := by
    cases l
    cases h
    rfl
  rw [← reset locals empty]
  apply FirTalos.Concrete.wp_localGets [] loaded
  simp only [List.append_nil]
  have call := wp_directCall_let (tail := []) (physicalArgs := args) (locals := locals)
    (Q := Q) (rest := rest) (physicalResult := result)
    (show Wasm.TerminatesWith env module index initial (args.reverse ++ [])
      (ExactReturnPost final result []) by simpa only [List.append_nil] using called)
    stored (reset updated stillEmpty ▸ continued)
  simpa only [List.append_nil] using call

private theorem coreFunctionReturns {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : CoreDeclarationLayout program symbolic target name decl code fn wasm index)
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

private def CoreRun (module : Wasm.Module) (hosts : ResolvedHosts) (code : Wasm.Program)
    (initial : Wasm.Store Host) (locals : Wasm.Locals) (witness : RefinementWitness)
    (final : RuntimeState) (value : Value) (reserve : Nat) : Prop :=
  ∃ after word nextWitness, witness.Extends nextWitness ∧
    CoreState final after nextWitness reserve ∧ ValueRel nextWitness .tobject (.word32 word) value ∧
    Wasm.wp module code (ExactReturnControlPost after (physical word)) initial locals hosts.env

private theorem coreHostLet {module : Wasm.Module} {hosts : ResolvedHosts}
    {fn : Function} {runtime middle final : RuntimeState}
    {initial after : Wasm.Store Host} {witness nextWitness : RefinementWitness}
    {bytes pending reserve dest index : Nat} {env : Env} {locals : Wasm.Locals}
    {id : FVarId} {boundValue finalValue : Value} {word : Word32} {words : List Word32}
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
      CoreRun module hosts rest after updated nextWitness final finalValue reserve) :
    CoreRun module hosts (slots.map Wasm.Instruction.localGet ++ .call index :: .localSet dest :: rest)
      initial locals witness final finalValue reserve := by
  obtain ⟨updated, stored, nextFrame⟩ := frame.write storedAt extension state represented
  obtain ⟨lastStore, result, lastWitness, growth, lastState, lastValue, continued⟩ := next updated nextFrame
  exact ⟨lastStore, result, lastWitness, extension.trans growth, lastState, lastValue,
    FirBlueprint.Targets.CoreFragment.wpHostLet imported satisfies contract
      (by simpa using paramCount) resultCount loaded frame.empty nextFrame.empty invoked stored continued⟩

private theorem coreCaseRun {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : ResolvedHosts} {fn : Function} {id : FVarId}
    {tag : Nat} {arm : LCNF.Code .impure} {labels : LabelContext} {body suffix : Wasm.Program}
    (path : CoreCasePath program symbolic fn id tag arm labels body)
    (aligned : ConcreteRuntimeCallsAligned symbolic target hosts)
    (satisfies : hosts.env.Satisfies target.wasmModule hosts.spec)
    {runtime final : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {env : Env} {locals : Wasm.Locals} {bytes reserve : Nat} {value discr : Value}
    (frame : CoreFrame fn runtime initial witness bytes env locals)
    (found : lookup env id = some discr)
    (tagged : getTag runtime discr = .ok tag)
    (onArm : ∀ {labels tape code} (suffix : Wasm.Program),
      compileCode { program, localKinds := functionBindings fn } arm = .ok tape →
      instructions symbolic fn labels tape = .ok code →
      CoreRun target.wasmModule hosts (code ++ suffix) initial locals witness final value reserve) :
    CoreRun target.wasmModule hosts (body ++ suffix) initial locals witness final value reserve := by
  induction path generalizing suffix with
  | arm compiled adapted => exact onArm suffix compiled adapted
  | @test labels slot callee expected yes no read called fits _ ih =>
    obtain ⟨word, loaded, operand⟩ := CoreLocals.read frame.related found read
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    obtain ⟨after, result, nextWitness, extension, state, repr, ran⟩ := ih (suffix := [])
    refine ⟨after, result, nextWitness, extension, state, repr, ?_⟩
    simp only [List.cons_append, List.nil_append]
    apply FirBlueprint.Targets.CoreFragment.wpTagReturn imported satisfies contract parameters results
      loaded frame.state.related operand tagged fits
    simpa only [List.append_nil, clearFailure_eq frame.state.clear] using ran

set_option maxHeartbeats 800000 in
private theorem preserveCoreBody {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    {symbolic : Fir.Wasm.Module} {target : AdaptedModule} {hosts : ResolvedHosts}
    (source : CoreProgram program entry) (canonical : CanonicalCoreProgram program)
    (profile : CoreModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic)
    (adaptedModule : FirTalos.adapt symbolic = .ok target)
    (resolved : resolveHosts symbolic = .ok hosts)
    {runtime final : RuntimeState} {env : Env} {code : LCNF.Code .impure} {value : Value}
    {bytes : Nat} (execution : CoreExecutionBudget program runtime env code final value bytes) :
    ∀ {fn : Function} {scope : Scope} {labels : LabelContext} {tape : List Instruction}
      {body suffix : Wasm.Program} {initial : Wasm.Store Host} {locals : Wasm.Locals}
      {witness : RefinementWitness} {reserve : Nat},
      CorePrepared program fn scope code →
      compileCode { program, localKinds := functionBindings fn } code = .ok tape →
      instructions symbolic fn labels tape = .ok body →
      CoreFrame fn runtime initial witness (bytes + reserve) env locals →
      CoreRun target.wasmModule hosts (body ++ suffix) initial locals witness final value reserve := by
  have satisfies := FirBlueprint.Targets.CoreFragment.resolvedContracts adaptedModule resolved
  have aligned : ConcreteRuntimeCallsAligned symbolic target hosts :=
    concreteRuntimeCallsAligned_ofPipeline adaptedModule resolved
  induction execution with
  | @ret env value runtime id found =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨slot, word, indexed, loaded, repr⟩ := frame.related found
    have inScope : id.name ∈ scope.vars := by cases prepared.valid; assumption
    obtain ⟨kind, read⟩ := prepared.covers id (List.mem_append_left _ inScope)
    have expression := Except.ok.inj (compiled.symm.trans (compileCoreReturn read.1))
    subst tape
    have get : FirTalos.instruction symbolic fn labels (.localGet id) = .ok (.localGet slot) :=
      instruction_localGet indexed
    have numeric : [.localGet slot, Wasm.Instruction.ret] = body := by
      simpa [instructions, get, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure] using adapted
    subst body
    refine ⟨initial, word, witness, .refl _, ?_, repr, ?_⟩
    · simpa using frame.state
    · simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, loaded]
      rw [Wasm.wp_ret_cons]
      simp [frame.empty, ExactReturnControlPost]
  | @literal decl n runtime env tail final sourceValue stepBytes valueEq next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    have head := compileCoreLiteral (context := { program, localKinds := functionBindings fn })
      prepared.letParts.2.1 valueEq
    obtain ⟨slots, callee, dest, tailTape, tailBody, reads, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      coreLetNumeric (rows := []) prepared source canonical (args := []) rfl (by simp) head compiled adapted
    cases reads
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    obtain ⟨after, word, nextWitness, invoked, post, represented, extension, installed, clear, budget⟩ :=
      literalHostStep (n := n) frame.state.related frame.state.budget (by omega)
    rw [Nat.add_assoc, Nat.add_sub_cancel_left] at budget
    simp only [List.map_nil, List.nil_append, List.cons_append]
    apply coreHostLet (slots := []) (words := []) (step := (naturalLiteralFn _).invoke)
      satisfies frame storedAt extension
      ⟨post, frame.state.objects.literal _, installed.trans frame.state.installed, clear, budget⟩
      (FirBlueprint.Targets.CoreFragment.relatedWord represented) imported contract parameters results .nil invoked
    intro updated nextFrame
    exact ih prepared.letParts.2.2 compiledTail adaptedTail nextFrame
  | ctor valueEq operands allocated next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨rows, argRows, objects, layout, head⟩ := coreConstructorRows prepared valueEq
    obtain ⟨slots, callee, dest, tailTape, tailBody, reads, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      coreLetNumeric prepared source canonical argRows objects head compiled adapted
    obtain ⟨words, loaded, reprs⟩ := reads.evaluate frame.related operands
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
      constructorHostStep frame.state.related constructorLayout fieldCount reprs frame.state.budget (by omega)
    rw [allocated] at sourceStep
    cases sourceStep
    rw [Nat.add_assoc, Nat.add_sub_cancel_left] at budget
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    simp only [List.append_assoc, List.cons_append]
    apply coreHostLet (step := (allocCtorFn _ fieldKinds .tobject).invoke)
      satisfies frame storedAt extension
      ⟨post, frame.state.objects.constructor (fun value mem =>
        reprs.objects value (Array.mem_toList_iff.mpr mem)) allocated,
        installed.trans frame.state.installed, clear, budget⟩
      (FirBlueprint.Targets.CoreFragment.relatedWord represented) imported contract
      (parameters.trans fieldSize) results loaded invoked
    intro updated nextFrame
    exact ih prepared.letParts.2.2 compiledTail adaptedTail nextFrame
  | proj valueEq found projected next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨valid, typed, tailReady⟩ := prepared.letParts
    rw [valueEq] at valid
    cases valid with
    | proj _ occurs _ =>
      obtain ⟨kind, read⟩ := prepared.covers _ (List.mem_append_left _ occurs)
      have head := compileCoreProj (context := { program, localKinds := functionBindings fn }) typed valueEq read.1
      obtain ⟨slots, callee, dest, tailTape, tailBody, reads, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
        coreLetNumeric (rows := [(_, kind)]) prepared source canonical rfl
          (by simpa using read) head compiled adapted
      cases reads with
      | cons indexed tail =>
        cases tail
        obtain ⟨word, loaded, related⟩ := CoreLocals.read frame.related found indexed
        obtain ⟨ref, rfl⟩ := frame.state.objects.projection projected
        obtain ⟨result, invoked, represented⟩ := objectProjectionHostStep frame.state.related related projected
        rw [clearFailure_eq frame.state.clear] at invoked
        obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        apply coreHostLet (slots := [_]) (words := [word]) (step := (objectProjFn _).invoke)
          satisfies frame storedAt (.refl _) frame.state represented imported contract parameters results
          (.cons loaded .nil) invoked
        intro updated nextFrame
        exact ih tailReady compiledTail adaptedTail nextFrame
  | @caseOf runtime env cases arm final value bytes selected next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨discr, tag, lookedUp, tagged, chosen⟩ := selected
    have found : lookup env cases.discr = some discr := by
      unfold lookupValue at lookedUp
      split at lookedUp <;> simp_all
    obtain ⟨armReady, path⟩ := coreCaseNumeric prepared source canonical chosen compiled adapted
    exact coreCaseRun path aligned satisfies frame found tagged
      (fun _ compiled adapted => ih armReady compiled adapted frame)
  | call valueEq operands found code nonempty bound callee next calleeIH nextIH =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨rows, argRows, reads, head⟩ := coreCallRows prepared source canonical valueEq found
    obtain ⟨slots, index, dest, tailTape, tailBody, inputs, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      coreLetNumeric prepared source canonical argRows reads head compiled adapted
    obtain ⟨words, loaded, represented⟩ := inputs.evaluate frame.related operands
    obtain ⟨calleeFn, wasm, targetIndex, layout⟩ :=
      coreDeclarationLayout source canonical profile lowered adaptedModule found code
    have same := Option.some.inj (called.symm.trans layout.called)
    subst targetIndex
    obtain ⟨calleeBody, adaptedCallee, bodyEq⟩ := layout.adapted
    have calleeFrame := coreEntryFrame layout frame.state bound represented
    rw [Nat.add_assoc] at calleeFrame
    obtain ⟨after, word, nextWitness, extension, state, result, ran⟩ :=
      calleeIH (suffix := FirTalos.functionTerminal symbolic calleeFn)
        (layout.prepared source canonical found code) layout.compiled adaptedCallee calleeFrame
    have wordCount := represented.length_eq.trans (Array.length_toList.trans
      (FirBlueprint.Targets.CoreFragment.bindParams_arity bound).symm)
    have returned := coreFunctionReturns layout (initial := initial) (args := words.map physical)
      (by simpa using wordCount) (bodyEq.symm ▸ ran)
    obtain ⟨updated, stored, nextFrame⟩ := frame.write storedAt extension state result
    obtain ⟨lastStore, finalWord, lastWitness, growth, lastState, lastValue, continued⟩ :=
      nextIH prepared.letParts.2.2 compiledTail adaptedTail nextFrame
    refine ⟨lastStore, finalWord, lastWitness, extension.trans growth, lastState, lastValue, ?_⟩
    simpa only [List.append_assoc, List.cons_append] using
      wpDirectLet loaded frame.empty nextFrame.empty returned stored continued
  | add valueEq operands found external bound leftArg rightArg next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨rows, argRows, reads, head⟩ := coreCallRows prepared source canonical valueEq found
    obtain ⟨slots, index, dest, tailTape, tailBody, inputs, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      coreLetNumeric prepared source canonical argRows reads head compiled adapted
    obtain ⟨words, loaded, represented⟩ := inputs.evaluate frame.related operands
    cases represented with
    | cons left rest =>
      cases rest with
      | cons right rest =>
        cases rest
        obtain ⟨imp, imported, contract, parameters, results⟩ :=
          coreAdditionImport profile adaptedModule resolved called found external
        obtain ⟨after, word, nextWitness, extension, invoked, post, result, clear, installed, budget⟩ :=
          NatFragment.additionHostStep frame.state.related frame.state.installed left right leftArg rightArg
            frame.state.budget (by omega)
        rw [Nat.add_assoc, Nat.add_sub_cancel_left] at budget
        simp only [List.append_assoc, List.cons_append]
        apply coreHostLet (words := [_, _]) (step := (externalFn natAddExternalOperation .tobject).invoke)
          satisfies frame storedAt extension ⟨post, frame.state.objects.addition _ _ _, installed, clear, budget⟩
          (FirBlueprint.Targets.CoreFragment.relatedWord result) imported contract parameters results loaded invoked
        intro updated nextFrame
        exact ih prepared.letParts.2.2 compiledTail adaptedTail nextFrame

/-- Successful entry preservation for inputs with object-valued constructor
fields. A related host starts with a clear failure channel and enough
address space for the source derivation's exact allocation charge. -/
def PreservesWellFormedCoreExecution (program : Fir.LeanIR.ImpureProgram) (entryName : Name)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) : Prop :=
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
    CoreExecutionBudget program runtime env code final value bytes →
    ConcreteExportTerminatesWith hosts.env target.wasmModule entryName.toString initial
      (argWords.map (fun word => physicalOfLane (.word32 word))).reverse
      (RefinedReturnPost final value .tobject [])

/-- The production Tier 2 pipeline preserves every charged, successful
execution from related object inputs and an object-field heap. -/
theorem coreFragmentUniversalPreservation
    {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    (source : CoreProgram program entryName) (canonical : CanonicalCoreProgram program) :
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      PreservesWellFormedCoreExecution program entryName target hosts := by
  obtain ⟨symbolic, lowered, profile⟩ := coreFragmentLowering source canonical
  obtain ⟨target, adapted⟩ := coreFragmentAdapted source profile
  obtain ⟨hosts, resolved⟩ := coreFragmentResolved source profile
  refine ⟨symbolic, target, hosts, lowered, coreFragmentValidated source profile, adapted, resolved, ?_⟩
  intro runtime final initial witness args words bytes value decl code env related objects installed clear
    operands budget found codeEq bound execution
  obtain ⟨fn, wasm, index, layout⟩ :=
    coreDeclarationLayout source canonical profile lowered adapted found codeEq
  obtain ⟨body, numeric, wasmBody⟩ := layout.adapted
  have initialState : CoreState runtime initial witness bytes := ⟨related, objects, installed, clear, budget⟩
  have frame := coreEntryFrame layout initialState bound operands
  obtain ⟨after, word, nextWitness, _, state, result, ran⟩ :=
    preserveCoreBody source canonical profile lowered adapted resolved execution
      (reserve := 0) (suffix := FirTalos.functionTerminal symbolic fn)
      (layout.prepared source canonical found codeEq) layout.compiled numeric (by simpa using frame)
  have size := operands.length_eq.trans (Array.length_toList.trans
    (FirBlueprint.Targets.CoreFragment.bindParams_arity bound).symm)
  obtain ⟨fuelBound, terminates⟩ := coreFunctionReturns layout (initial := initial)
    (args := words.map physical) (by simpa using size) (wasmBody.symm ▸ ran)
  refine ⟨index, layout.exported, fuelBound, ?_⟩
  intro fuel enough
  obtain ⟨values, store, ran, rfl, rfl⟩ := terminates fuel enough
  exact ⟨_, _, ran, nextWitness, physical word, state.related, state.clear,
    physicalOfLane_related result, rfl⟩

namespace Examples

open private FirBlueprint.Targets.CoreFragment.emptyStore
  natValue immediateRelated pairInfo someInfo consInfo
  codeOf evalOne evalTwo pairSource listTag listTail EncodedList.lengthFits
  natArgument zeroCostLiteral literalImmediate from FirBlueprint.Targets.CoreFragmentPreservation

private theorem universalExampleRun {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    {target : AdaptedModule} {hosts : ResolvedHosts}
    (preserves : PreservesWellFormedCoreExecution program entry target hosts)
    {initial : Wasm.Store Host} {witness : RefinementWitness} {runtime final : RuntimeState}
    {input value : Value} {word : Word32} {bytes : Nat}
    (state : CoreState runtime initial witness bytes)
    (operand : ValueRel witness .tobject (.word32 word) input)
    {decl : LCNF.Decl .impure} {body : LCNF.Code .impure} {env : Env}
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size) (bound : bindParams decl.params #[input] = .ok env)
    (source : CoreExecutionBudget program runtime env body final value bytes) :
    CoreExportRun program entry target hosts initial runtime input word bytes final value := by
  refine ⟨⟨witness, state.related, operand⟩, state.installed, state.budget,
    ⟨decl, body, env, final, value, found, code, positive, bound, source, rfl⟩,
    source.entryEvaluates found code positive bound, ?_⟩
  exact preserves state.related state.objects state.installed state.clear (.cons operand .nil)
    state.budget found code bound source

private abbrev exampleInitial := FirBlueprint.Targets.CoreFragment.emptyStore

private theorem emptyExampleState {bytes : Nat}
    (budget : exampleInitial.host.runtime.heap.AddressSpaceBudget bytes) :
    CoreState ({} : RuntimeState) exampleInitial (initialWitness #[] #[]) bytes :=
  ⟨ConcreteRuntimeRel.moduleInitial #[] #[] [], by simp [AllObjectFields], rfl, rfl, budget⟩

private theorem allocateExampleConstructor {runtime : RuntimeState} {initial : Wasm.Store Host}
    {witness : RefinementWitness} {reserve : Nat} {info : LCNF.CtorInfo}
    {fields : Array Value} {words : List Word32}
    (state : CoreState runtime initial witness (constructorAllocationBytes info + reserve))
    (layout : ObjectConstructor info fields.size)
    (nonempty : ¬ ((info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0))
    (operands : ObjectWords witness words fields.toList) :
    ∃ before word nextWitness,
      CoreState (semanticConstructorResult runtime info fields) before nextWitness reserve ∧
      ValueRel nextWitness .tobject (.word32 word) (.object (.heap runtime.nextLocation)) := by
  obtain ⟨before, word, nextWitness, middle, value, allocated, _, related, result, _, installed, clear, budget⟩ :=
    constructorHostStep (fieldKinds := Array.replicate fields.size .tobject) state.related layout
      (by simp) operands state.budget (Nat.le_add_right ..)
  have wf := state.objects.constructor (fun value mem =>
    operands.objects value (Array.mem_toList_iff.mpr mem)) allocated
  rw [allocCtor_nonempty_eq _ _ _ layout.2.1.symm nonempty] at allocated
  cases allocated
  rw [Nat.add_sub_cancel_left] at budget
  exact ⟨before, word, nextWitness, ⟨related, wf, installed.trans state.installed, clear, budget⟩,
    FirBlueprint.Targets.CoreFragment.relatedWord result⟩

private theorem optionSourceBody (isSome : Bool) :
    CoreExecutionBudget optionPairProgram (optionInputRuntime isSome) [(⟨`input⟩, optionInput isSome)]
      (codeOf optionPairProgram.decls[0]) (optionPairResultRuntime isSome)
      (.object (.heap (optionInputRuntime isSome).nextLocation)) (constructorAllocationBytes pairInfo) := by
  cases isSome
  · refine .caseOf ⟨natValue 0, 0, rfl, rfl, rfl⟩
      (.literal (n := 0) (bytes := constructorAllocationBytes pairInfo) rfl ?_)
    exact .call (calleeBytes := constructorAllocationBytes pairInfo) (bytes := 0)
      rfl (evalOne rfl) (target := optionPairProgram.decls[1]) rfl rfl (by decide +kernel) rfl
      (pairSource (optionInputRuntime false) (natValue 0)) (.ret rfl)
  · refine .caseOf ⟨optionInput true, 1, rfl, rfl, rfl⟩ (.proj rfl rfl rfl ?_)
    exact .call (calleeBytes := constructorAllocationBytes pairInfo) (bytes := 0)
      rfl (evalOne rfl) (target := optionPairProgram.decls[1]) rfl rfl (by decide +kernel) rfl
      (pairSource (optionInputRuntime true) (natValue 7)) (.ret rfl)

/-- Running the universal theorem on the two encoded inputs returns the
pair `(7, 0)` for `some 7` and `(0, 0)` for `none`. -/
theorem optionPairUniversalPreservation :
    ∃ symbolic target hosts,
      lowerSupported optionPairProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ isSome : Bool, ∃ (initial : Wasm.Store Host) (word : Word32),
        CoreExportRun optionPairProgram optionPairEntry target hosts initial
          (optionInputRuntime isSome) (optionInput isSome) word (constructorAllocationBytes pairInfo)
          (optionPairResultRuntime isSome) (.object (.heap (optionInputRuntime isSome).nextLocation)) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    coreFragmentUniversalPreservation (program := optionPairProgram) (entryName := optionPairEntry)
      (by decide +kernel) (by decide +kernel)
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro isSome
  have source := optionSourceBody isSome
  cases isSome
  · have capacity : exampleInitial.host.runtime.heap.AddressSpaceBudget (constructorAllocationBytes pairInfo) := by
      constructor <;> decide +kernel
    exact ⟨_, _, universalExampleRun preserves (emptyExampleState capacity)
      (immediateRelated _ (n := 0) (by decide)) rfl rfl (by decide +kernel) rfl source⟩
  · have capacity : exampleInitial.host.runtime.heap.AddressSpaceBudget
        (constructorAllocationBytes someInfo + constructorAllocationBytes pairInfo) := by
      constructor <;> decide +kernel
    obtain ⟨initial, word, witness, state, related⟩ := allocateExampleConstructor
      (info := someInfo) (fields := #[natValue 7]) (emptyExampleState capacity)
      (by decide +kernel) (by decide +kernel) (.cons (immediateRelated _ (n := 7) (by decide)) .nil)
    exact ⟨initial, word, universalExampleRun preserves state related rfl rfl
      (by decide +kernel) rfl source⟩

private theorem lengthSourceBody {runtime : RuntimeState} {ref : ObjectRef} {spine : List Location}
    (encoded : EncodedList runtime ref spine) (fits : spine.length ≤ maxImmediatePayload) :
    ∃ final, CoreExecutionBudget recursiveLengthProgram runtime [(⟨`input⟩, .object ref)]
      (codeOf recursiveLengthProgram.decls[0]) final (natValue spine.length) 0 := by
  induction encoded with
  | nil =>
    exact ⟨runtime, .caseOf ⟨natValue 0, 0, rfl, rfl, rfl⟩
      (.literal (n := 0) (bytes := 0) rfl (.ret rfl))⟩
  | @cons location cell head tail spine found live fields rest ih =>
    have tailFits : spine.length ≤ maxImmediatePayload := Nat.le_trans (Nat.le_succ _) fits
    obtain ⟨middle, callee⟩ := ih tailFits
    have resultFits : spine.length + 1 ≤ maxImmediatePayload := fits
    have resultValue := congrArg Prod.snd (literalImmediate middle resultFits)
    refine ⟨NatFragment.additionRuntime middle (natValue spine.length) (natValue 1) (spine.length + 1), ?_⟩
    refine .caseOf ⟨.object (.heap location), 1, rfl, listTag found live fields, rfl⟩
      (.proj rfl rfl (listTail found live fields) ?_)
    refine .call (target := recursiveLengthProgram.decls[0]) (calleeBytes := 0) (bytes := 0)
      rfl (evalOne rfl) rfl rfl (by decide +kernel) rfl callee ?_
    refine .literal (n := 1) (bytes := 0) rfl ?_
    have cost : naturalAllocationBytes (spine.length + 1) + 0 = 0 := by simp [zeroCostLiteral resultFits]
    refine cost ▸ CoreExecutionBudget.add (target := recursiveLengthProgram.decls[1])
      (left := spine.length) (right := 1) rfl (evalTwo rfl rfl) rfl rfl rfl
      (natArgument middle tailFits) (natArgument middle (by decide)) ?_
    exact .ret (by rw [lookup_bind_self]; exact congrArg some resultValue)

/-- Every finite list encoding in a related object-field heap returns the
length of its spine through the actual recursive export. -/
theorem recursiveLengthUniversalPreservation :
    ∃ symbolic target hosts,
      lowerSupported recursiveLengthProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ (runtime : RuntimeState) (ref : ObjectRef) (spine : List Location)
        (initial : Wasm.Store Host) (witness : RefinementWitness) (word : Word32),
        EncodedList runtime ref spine →
        AllObjectFields runtime →
        ConcreteRuntimeRel initial.host.runtime witness runtime →
        ValueRel witness .tobject (.word32 word) (.object ref) →
        initial.host.externals = natAddProvider →
        initial.host.failure? = none →
        initial.host.runtime.heap.heapCursor ≤ wordModulus →
        ∃ final, CoreExportRun recursiveLengthProgram `listLength target hosts
          initial runtime (.object ref) word 0 final (natValue spine.length) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    coreFragmentUniversalPreservation (program := recursiveLengthProgram) (entryName := `listLength)
      (by decide +kernel) (by decide +kernel)
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro runtime ref spine initial witness word encoded objects related operand installed clear space
  have budget : initial.host.runtime.heap.AddressSpaceBudget 0 :=
    ⟨Nat.lt_of_lt_of_le (by decide : 0 < heapBase) related.heap.frontierBase, by simpa using space⟩
  obtain ⟨final, source⟩ := lengthSourceBody encoded (EncodedList.lengthFits encoded related.heap space)
  exact ⟨final, universalExampleRun preserves ⟨related, objects, installed, clear, budget⟩
    operand rfl rfl (by decide +kernel) rfl source⟩

/-- The closed input `[7, 5]` is represented by two allocated cells and
the recursive export returns `2`. -/
theorem recursiveLengthTwoUniversalPreservation :
    ∃ (symbolic : Fir.Wasm.Module) (target : AdaptedModule) (hosts : ResolvedHosts)
      (initial : Wasm.Store Host) (word : Word32) (final : RuntimeState),
      lowerSupported recursiveLengthProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      CoreExportRun recursiveLengthProgram `listLength target hosts initial
        twoElementListRuntime (.object (.heap 1)) word 0 final (natValue 2) := by
  have capacity : exampleInitial.host.runtime.heap.AddressSpaceBudget
      (constructorAllocationBytes consInfo + (constructorAllocationBytes consInfo + 0)) := by
    constructor <;> decide +kernel
  obtain ⟨first, firstWord, firstWitness, single, firstRelated⟩ := allocateExampleConstructor
    (info := consInfo) (fields := #[natValue 5, natValue 0]) (emptyExampleState capacity)
    (by decide +kernel) (by decide +kernel)
    (.cons (immediateRelated _ (n := 5) (by decide)) (.cons (immediateRelated _ (n := 0) (by decide)) .nil))
  obtain ⟨initial, word, witness, both, operand⟩ := allocateExampleConstructor
    (info := consInfo) (fields := #[natValue 7, .object (.heap 0)]) single (reserve := 0)
    (by decide +kernel) (by decide +kernel)
    (.cons (immediateRelated _ (n := 7) (by decide)) (.cons firstRelated .nil))
  have encoded : EncodedList twoElementListRuntime (.heap 1) [1, 0] :=
    .cons rfl rfl rfl (.cons rfl rfl rfl .nil)
  have space : initial.host.runtime.heap.heapCursor ≤ wordModulus := by
    simpa using both.budget.endWithinAddressSpace
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    recursiveLengthUniversalPreservation
  obtain ⟨final, ran⟩ :=
    preserves _ _ _ _ _ _ encoded both.objects both.related operand both.installed both.clear space
  exact ⟨symbolic, target, hosts, initial, word, final, lowered, validated, adapted, resolved, ran⟩

end Examples

end FirBlueprint.Targets.CoreFragment
