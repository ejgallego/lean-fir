import FirBlueprint.Targets.NumericBodyRun
import FirBlueprint.Targets.NamedPaid

/-! Named execution determines the whole return observation and suffices for the compiled export at the predicted budget. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NumericBody

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {code tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}
  {rt : RuntimeState} {env : Env} {id : FVarId} {n : Nat}

variable {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {label : String} {args : Array Value}
  {facts : ReuseCapacityFacts} {reserve : Nat} {params : List Wasm.Value}
  {st : Wasm.Store Host} {w : RefinementWitness} {result : Result}

private theorem namedEntryStep
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts)
    (nonempty : args.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env) :
    executeStep impl (initialState program spec.sourceDeclaration.name args rt) =
      .next (sourceCodeState ctx rt env code) := by
  have arity : spec.sourceDeclaration.params.size = args.size := by
    by_contra ne
    simp [bindParams, ne] at bound
  simp [executeStep, coreStep, initialState, nonempty, invokeDecl, spec.sourceDeclarationFound,
    arity, bound, spec.sourceDeclarationBody, sourceCodeState, spec.contextProgram]

theorem Body.named (body : Body program code)
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts)
    (root : spec.sourceResultKind = .tobject) (h : Agrees impl)
    (nonempty : args.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env) (fuel : Nat) (obs : Observation) :
    (runProgram fuel impl program spec.sourceDeclaration.name args rt = .done obs ∧
        ∃ val, obs.outcome = .returned val) ↔
      ∃ result, predict? program rt env code = some result ∧
        NatFragment.advances code + 2 ≤ fuel ∧ obs = ReturnedObservation result.runtime result.value := by
  have start := namedEntryStep (impl := impl) (rt := rt) spec nonempty bound
  have valid := spec.rootAlignedValidationState root
  rw [← spec.contextProgram] at valid body
  cases fuel with
  | zero => simp [runProgram,run]
  | succ k =>
    have eq := body.raw_iff (ctx := ctx) (rt := rt) (env := env) valid h k obs
    rw [spec.contextProgram] at eq
    simpa only [runProgram,run,start,Nat.succ_le_succ_iff] using eq

theorem Body.priced (body : Body program code) : Rooted.Priced code := by
  induction body with
  | ret => trivial
  | cons head _ ih =>
    refine ⟨?_,ih⟩
    cases head with
    | lit op kind => exact .inl ⟨_,op,kind⟩
    | call op _ _ _ _ _ _ => exact .inr ⟨_,_,op⟩

/-- Only the free space in this store matters. The recorded reserve may even be zero. -/
theorem reprice (spec : ConcreteSupportedExport program ctx code sym fn target hosts label)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w params) {bytes : Nat} :
    LCNFEntryCondition spec impl facts bytes rt env st w params ↔
      st.host.runtime.heap.heapCursor + bytes ≤ wordModulus := by
  refine ⟨fun h => h.2.cacheFrame.budget.2, fun fits => ?_⟩
  have frame := entry.2.cacheFrame
  exact ⟨entry.1,frame.withBudget ⟨frame.budget.1,fits⟩,entry.2.2⟩

def Result.post (result : Result) (kind : AbiKind) (initial last : Wasm.Store Host)
    (values : List Wasm.Value) : Prop :=
  RefinedReturnPost result.runtime result.value kind [] last values ∧
  last.host.runtime.heap.heapCursor = initial.host.runtime.heap.heapCursor + result.bytes

theorem Body.paid (body : Body program code)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts label)
    (root : spec.sourceResultKind = .tobject) (h : Agrees impl)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w params)
    (calculated : predict? program rt env code = some result) :
    Rooted.PaidBody ctx impl spec.sourceResultKind rt env code result.runtime result.value
      (NatFragment.advances code) result.bytes := by
  have valid := spec.toConcreteSupportedFunction.rootAlignedValidationState root
  have typed : Typed ctx env := fun _ _ found =>
    entry.2.cacheFrame.stateRelated.stateRelated.semanticBindingAtAbi_of_getLocal spec.localsAligned found
  rw [← spec.contextProgram] at valid body calculated
  have path := (body.sound valid h calculated).2 typed
  rw [← root] at path
  exact path

theorem Body.preserves (body : Body program code)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts label)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (root : spec.sourceResultKind = .tobject) (h : Agrees impl)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w params)
    (calculated : predict? program rt env code = some result)
    (fits : st.host.runtime.heap.heapCursor + result.bytes ≤ wordModulus) :
    ConcreteExportTerminatesWith hosts.env target.wasmModule label st params
      (result.post spec.sourceResultKind st) := by
  have path := body.paid spec root h entry calculated
  have enough := (reprice spec entry).mpr fits
  obtain ⟨idx,found,n,run⟩ := (path.exportsWithCursor spec caches enough le_rfl).2
  refine ⟨idx,found,n,?_⟩
  intro fuel large
  obtain ⟨vs,last,success,post,cursor⟩ := run fuel large
  exact ⟨vs,last,success,post,cursor body.priced⟩

/-- Named execution for a predicted numeric body: carries the full terminal
machine state, exact least fuel, arbitrary caller stack suffix, and exact
heap-cursor charge through the shared `PaidBody.named_at` bridge. -/
theorem Body.namedPreserves (body : Body program code)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts label)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (root : spec.sourceResultKind = .tobject) (h : Agrees impl)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w params)
    (nonempty : args.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env)
    (calculated : predict? program rt env code = some result)
    (fits : st.host.runtime.heap.heapCursor + result.bytes ≤ wordModulus) :
    ∃ src,
      ExecSteps impl (NatFragment.advances code + 1)
        (initialState program spec.sourceDeclaration.name args rt) src ∧
      src.runtime = result.runtime ∧
      src.control = .yielded result.value ∧
      src.frames = [] ∧
      executeStep impl src = .done (ReturnedObservation result.runtime result.value) ∧
      (∀ fuel obs,
        runProgram fuel impl program spec.sourceDeclaration.name args rt = .done obs ↔
          NatFragment.advances code + 2 ≤ fuel ∧
            obs = ReturnedObservation result.runtime result.value) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule label st (params ++ tail)
        (fun last vs =>
          RefinedReturnPost src.runtime result.value spec.sourceResultKind tail last vs ∧
          last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + result.bytes) := by
  have path := body.paid spec root h entry calculated
  have enough := (reprice spec entry).mpr fits
  have start := namedEntryStep (impl := impl) (rt := rt) spec.toConcreteSupportedFunction nonempty bound
  exact path.named_at spec caches enough start (ExternalReplay.Included.refl impl) le_rfl body.priced

/-- Recover the predictor result, full named terminal state, exact fuel
threshold, arbitrary caller suffix, and exact paid cursor from a returning
validation run. -/
theorem Body.fromValidationNamed (body : Body program code)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts label)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (root : spec.sourceResultKind = .tobject) (h : Agrees impl)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w params)
    (nonempty : args.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env)
    {fuel : Nat} (done : runProgram fuel validationExternals program spec.sourceDeclaration.name args rt =
      .done obs) (returned : obs.outcome = .returned v) :
    ∃ result, predict? program rt env code = some result ∧ NatFragment.advances code + 2 ≤ fuel ∧
      result.value = v ∧
      obs = ReturnedObservation result.runtime v ∧
      runProgram fuel impl program spec.sourceDeclaration.name args rt = .done obs ∧
      (st.host.runtime.heap.heapCursor + result.bytes ≤ wordModulus →
        ∃ src,
          ExecSteps impl (NatFragment.advances code + 1)
            (initialState program spec.sourceDeclaration.name args rt) src ∧
          src.runtime = result.runtime ∧
          src.control = .yielded v ∧
          src.frames = [] ∧
          executeStep impl src = .done obs ∧
          (∀ k actual,
            runProgram k impl program spec.sourceDeclaration.name args rt = .done actual ↔
              NatFragment.advances code + 2 ≤ k ∧ actual = obs) ∧
          ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule label st (params ++ tail)
            (fun last vs =>
              RefinedReturnPost src.runtime v spec.sourceResultKind tail last vs ∧
              last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + result.bytes)) := by
  obtain ⟨result, eq, count, rfl⟩ :=
    (body.named spec.toConcreteSupportedFunction root (impl := validationExternals)
      (fun _ _ _ => rfl) nonempty bound fuel obs).mp ⟨done, _, returned⟩
  have same := (body.named spec.toConcreteSupportedFunction root (rt := rt) h nonempty bound fuel _).mpr
    ⟨result, eq, count, rfl⟩
  cases returned
  exact ⟨result, eq, count, rfl, rfl, same.1,
    body.namedPreserves spec caches root h entry nonempty bound eq⟩

theorem Body.fromValidation (body : Body program code)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts label)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (root : spec.sourceResultKind = .tobject) (h : Agrees impl)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w params)
    (nonempty : args.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env)
    {fuel : Nat} (done : runProgram fuel validationExternals program spec.sourceDeclaration.name args rt =
      .done obs) (returned : obs.outcome = .returned v) :
    ∃ result, predict? program rt env code = some result ∧ NatFragment.advances code + 2 ≤ fuel ∧
      obs = ReturnedObservation result.runtime v ∧
      runProgram fuel impl program spec.sourceDeclaration.name args rt = .done obs ∧
      (st.host.runtime.heap.heapCursor + result.bytes ≤ wordModulus →
        ConcreteExportTerminatesWith hosts.env target.wasmModule label st params
          (result.post spec.sourceResultKind st)) := by
  obtain ⟨result, eq, count, valEq, obsEq, same, named⟩ :=
    body.fromValidationNamed spec caches root h entry nonempty bound done returned
  refine ⟨result, eq, count, obsEq, same, fun fits => ?_⟩
  obtain ⟨src, _, runtimeEq, _, _, _, _, exported⟩ := named fits
  have empty := exported []
  rw [runtimeEq, ← valEq, List.append_nil] at empty
  exact empty

end FirBlueprint.Targets.NumericBody

/-! A source-only reader binds the arguments of a saturated non-nullary application. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NumericBody

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {code tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}
  {rt : RuntimeState} {env : Env} {id : FVarId} {n : Nat}

variable {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {label : String} {args : Array Value}
  {facts : ReuseCapacityFacts} {reserve : Nat} {params : List Wasm.Value}
  {st : Wasm.Store Host} {w : RefinementWitness} {result : Result}

def named? (program : Fir.LeanIR.ImpureProgram) (name : Name) (args : Array Value)
    (rt : RuntimeState) : Option Result := do
  let entry ← program.findDecl? name
  let .code body := entry.value | none
  let env ← (bindParams entry.params args).toOption
  predict? program rt env body

theorem readEntry (spec : ConcreteSupportedFunction program ctx code sym fn target hosts)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env) :
    named? program spec.sourceDeclaration.name args rt = predict? program rt env code := by
  simp [named?,spec.sourceDeclarationFound,spec.sourceDeclarationBody,bound,Except.toOption]

theorem Body.recognizes (body : Body program code)
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts)
    (root : spec.sourceResultKind = .tobject) (h : Agrees impl)
    (nonempty : args.isEmpty = false) (arity : args.size = spec.sourceDeclaration.params.size)
    (fuel : Nat) (obs : Observation) :
    (runProgram fuel impl program spec.sourceDeclaration.name args rt = .done obs ∧
        ∃ val, obs.outcome = .returned val) ↔
      ∃ result, named? program spec.sourceDeclaration.name args rt = some result ∧
        NatFragment.advances code + 2 ≤ fuel ∧ obs = ReturnedObservation result.runtime result.value := by
  obtain ⟨env,bound⟩ := bindParams_exists_of_size_eq _ _ arity.symm
  rw [readEntry spec bound]
  exact body.named spec root h nonempty bound fuel obs

/-- Named agreement for the combined numeric provider: produces the full
validation terminal state, exact fuel threshold, runner equality at every fuel,
arbitrary caller stack suffix, and exact paid cursor from the predictor and
real entry frame. -/
theorem Body.namedAgreement (body : Body program code)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts label)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (root : spec.sourceResultKind = .tobject)
    (entry : LCNFEntryCondition spec source facts reserve rt env st w params)
    (nonempty : args.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env)
    (calculated : named? program spec.sourceDeclaration.name args rt = some result)
    (fits : st.host.runtime.heap.heapCursor + result.bytes ≤ wordModulus) :
    (∀ fuel, runProgram fuel validationExternals program spec.sourceDeclaration.name args rt =
      runProgram fuel source program spec.sourceDeclaration.name args rt) ∧
    ∃ src,
      ExecSteps validationExternals (NatFragment.advances code + 1)
        (initialState program spec.sourceDeclaration.name args rt) src ∧
      src.runtime = result.runtime ∧
      src.control = .yielded result.value ∧
      src.frames = [] ∧
      executeStep validationExternals src = .done (ReturnedObservation result.runtime result.value) ∧
      (∀ fuel obs, runProgram fuel validationExternals program spec.sourceDeclaration.name args rt =
        .done obs ↔ NatFragment.advances code + 2 ≤ fuel ∧
          obs = ReturnedObservation result.runtime result.value) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule label st (params ++ tail)
        (fun last vs =>
          RefinedReturnPost src.runtime result.value spec.sourceResultKind tail last vs ∧
          last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + result.bytes) := by
  have arity : args.size = spec.sourceDeclaration.params.size := by
    by_contra ne
    simp [bindParams, Ne.symm ne] at bound
  let final := ReturnedObservation result.runtime result.value
  have done : runProgram (NatFragment.advances code + 2) source program
      spec.sourceDeclaration.name args rt = .done final :=
    ((body.recognizes spec.toConcreteSupportedFunction root agrees nonempty arity _ _).mpr
      ⟨result, calculated, le_rfl, rfl⟩).1
  have same (fuel : Nat) := (included.replay (run_done_sound _ _ _ _ done)
    (show final.outcome = .returned result.value from rfl) (fun _ => none) fuel).1.symm
  have ar : predict? program rt env code = some result :=
    (readEntry spec.toConcreteSupportedFunction bound).symm.trans calculated
  have path := body.paid spec root agrees entry ar
  have enough := (reprice spec entry).mpr fits
  have start := namedEntryStep (impl := validationExternals) (rt := rt)
    spec.toConcreteSupportedFunction nonempty bound
  exact ⟨same, path.named_at spec caches enough start included le_rfl body.priced⟩

theorem Body.agreement (body : Body program code)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts label)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (root : spec.sourceResultKind = .tobject)
    (entry : LCNFEntryCondition spec source facts reserve rt env st w params)
    (nonempty : args.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params args = .ok env)
    (calculated : named? program spec.sourceDeclaration.name args rt = some result)
    (fits : st.host.runtime.heap.heapCursor + result.bytes ≤ wordModulus) :
    (∀ fuel, runProgram fuel validationExternals program spec.sourceDeclaration.name args rt =
      runProgram fuel source program spec.sourceDeclaration.name args rt) ∧
    (∀ fuel obs, runProgram fuel validationExternals program spec.sourceDeclaration.name args rt =
      .done obs ↔ NatFragment.advances code + 2 ≤ fuel ∧
        obs = ReturnedObservation result.runtime result.value) ∧
    ConcreteExportTerminatesWith hosts.env target.wasmModule label st params
      (result.post spec.sourceResultKind st) := by
  obtain ⟨same, src, _, runtimeEq, _, _, _, runs, exported⟩ :=
    body.namedAgreement spec caches root entry nonempty bound calculated fits
  have empty := exported []
  rw [runtimeEq, List.append_nil] at empty
  exact ⟨same, runs, empty⟩

end FirBlueprint.Targets.NumericBody
