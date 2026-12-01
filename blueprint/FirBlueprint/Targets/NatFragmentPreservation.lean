import FirBlueprint.Targets.NatFragmentAcceptance
import FirBlueprint.Targets.NatFragmentExecution

/-! Successful named execution is preserved by the actual adapted Nat-fragment
export, with the full source observation and concrete execution trace. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}

private theorem slotKind (profile : EntryProfile program entryName)
    {id : FVarId} {slot : Nat} (found : FirTalos.findFVar? profile.bindings id = some slot) :
    profile.bindings[slot]?.map Prod.snd = some .tobject := by
  have bounded := findFVar?_lt_length found
  have row : profile.bindings[slot]? = some profile.bindings[slot] :=
    List.getElem?_eq_getElem bounded
  rw [row]
  simp only [objectRows, List.getElem_map, Option.map_some]

private structure NatFrame (profile : EntryProfile program entryName)
    (scope : FirBlueprint.Contracts.NatFragment.Scope) (values : Name → Nat)
    (runtime : RuntimeState) (env : Env) (store : Wasm.Store Host)
    (locals : Wasm.Locals) (witness : RefinementWitness) (bytes : Nat) : Prop where
  runtimeRelated : ConcreteRuntimeRel store.host.runtime witness runtime
  installed : store.host.externals = natAddProvider
  budget : store.host.runtime.heap.AddressSpaceBudget bytes
  localsRelated : EnvLocalsRelated witness profile.bindings env locals
  slots : locals.params.length + locals.locals.length = profile.bindings.length
  emptyStack : locals.values = []
  naturals : ∀ id, id.name ∈ scope → ∃ value, lookup env id = some value ∧
    NatArgument runtime value (values id.name)

private theorem NatFrame.read {profile : EntryProfile program entryName}
    {scope : FirBlueprint.Contracts.NatFragment.Scope} {values : Name → Nat}
    {runtime : RuntimeState} {env : Env} {store : Wasm.Store Host} {locals : Wasm.Locals}
    {witness : RefinementWitness} {bytes slot : Nat} {id : FVarId}
    (frame : NatFrame profile scope values runtime env store locals witness bytes)
    (inScope : id.name ∈ scope) (found : FirTalos.findFVar? profile.bindings id = some slot) :
    ∃ value word, lookup env id = some value ∧
      NatArgument runtime value (values id.name) ∧
      locals.get slot = some (physicalOfLane (.word32 word)) ∧
      ValueRel witness .tobject (.word32 word) value := by
  obtain ⟨value, lookedUp, natural⟩ := frame.naturals id inScope
  obtain ⟨index, kind, physical, indexFound, kindFound, loaded, related⟩ :=
    frame.localsRelated lookedUp
  rw [found] at indexFound
  cases indexFound
  rw [slotKind profile found] at kindFound
  cases kindFound
  cases related with
  | word32 relation => exact ⟨value, _, lookedUp, natural, loaded, relation⟩
  | word64 relation => cases relation
  | float32Bits relation => cases relation
  | float64Bits relation => cases relation

private theorem localsSet_values {locals updated : Wasm.Locals} {index : Nat} {value : Wasm.Value}
    (updatedAt : locals.set? index value = some updated) : updated.values = locals.values := by
  unfold Wasm.Locals.set? at updatedAt
  split at updatedAt
  · cases updatedAt
    rfl
  · split at updatedAt
    · cases updatedAt
      rfl
    · cases updatedAt

private theorem NatFrame.write {profile : EntryProfile program entryName}
    {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope} {values : Name → Nat}
    {runtime nextRuntime : RuntimeState} {env : Env} {store nextStore : Wasm.Store Host}
    {locals : Wasm.Locals} {witness nextWitness : RefinementWitness} {bytes nextBytes slot natural : Nat}
    {id : FVarId} {physical : Wasm.Value}
    (frame : NatFrame profile (borrowed ++ produced) values runtime env store locals witness bytes)
    (found : FirTalos.findFVar? profile.bindings id = some slot)
    (extension : witness.Extends nextWitness)
    (related : ConcreteRuntimeRel nextStore.host.runtime nextWitness nextRuntime)
    (installed : nextStore.host.externals = natAddProvider)
    (budget : nextStore.host.runtime.heap.AddressSpaceBudget nextBytes)
    (heap : nextRuntime.heap = (literal runtime (.nat natural)).1.heap)
    (value : PhysicalValueRel nextWitness .tobject physical (literal runtime (.nat natural)).2) :
    ∃ updated, locals.set? slot physical = some updated ∧
      NatFrame profile (borrowed ++ id.name :: produced) (bindNatural values id natural)
        nextRuntime (bind env id (literal runtime (.nat natural)).2) nextStore updated nextWitness nextBytes := by
  have bounded := findFVar?_lt_length found
  obtain ⟨updated, stored⟩ := locals_set?_exists (value := physical) (by rwa [frame.slots])
  have lengths := locals_lengths_of_set? stored
  refine ⟨updated, stored, related, installed, budget,
    EnvLocalsRelated.bind frame.localsRelated found (slotKind profile found) (localUpdate_of_set? stored)
      extension value, by rw [lengths.1, lengths.2, frame.slots],
    (localsSet_values stored).trans frame.emptyStack, ?_⟩
  intro candidate member
  by_cases same : candidate.name = id.name
  · refine ⟨(literal runtime (.nat natural)).2, ?_, ?_⟩
    · simp [Fir.LeanIR.Impure.bind, lookup, same]
    · simpa only [bindNatural, same, ↓reduceIte] using
        NatArgument.transportHeap (literalNatArgument runtime natural) heap
  · have prior : candidate.name ∈ borrowed ++ produced := by
      simpa [List.mem_append, List.mem_cons, same] using member
    obtain ⟨old, lookedUp, argument⟩ := frame.naturals candidate prior
    refine ⟨old, by simpa [Fir.LeanIR.Impure.bind, lookup, Ne.symm same] using lookedUp, ?_⟩
    simpa only [bindNatural, same, ↓reduceIte] using
      NatArgument.transportHeap
        (NatArgument.afterLiteral frame.runtimeRelated.heap.locationsBeforeNext argument natural) heap

private theorem wpCallBind {module : Wasm.Module} {hostEnv : Wasm.HostEnv Host}
    {index slot : Nat} {imp : Wasm.ImportDecl} {host : Wasm.HostFn Host}
    {before after : Wasm.Store Host} {locals updated : Wasm.Locals}
    {arguments : List Wasm.Value} {result : Wasm.Value} {body : Wasm.Program}
    {post : Wasm.Assertion Host}
    (imported : module.imports[index]? = some imp)
    (installed : hostEnv.funcs[index]? = some host)
    (parameters : imp.params.length = arguments.length) (results : imp.results.length = 1)
    (called : host.invoke before arguments = .Return [result] after)
    (empty : locals.values = []) (stored : locals.set? slot result = some updated)
    (next : Wasm.wp module body post after updated hostEnv) :
    Wasm.wp module (.call index :: .localSet slot :: body) post before
      { locals with values := arguments.reverse } hostEnv := by
  have adjusted : ({ locals with values := [result] } : Wasm.Locals).set? slot result =
      some { updated with values := [result] } := by
    unfold Wasm.Locals.set? at stored ⊢
    split at stored
    · cases stored
      simp only [*, ↓reduceIte]
    · split at stored
      · cases stored
        simp only [*, ↓reduceIte]
      · cases stored
  have emptyResult : { updated with values := [] } = updated := by
    have unchanged := (localsSet_values stored).trans empty
    cases updated
    simp_all
  have argumentStack : (arguments.reverse.take imp.params.length).reverse = arguments := by
    rw [parameters, ← List.length_reverse (as := arguments), List.take_length, List.reverse_reverse]
  have consumed : arguments.reverse.drop imp.params.length = [] := by
    rw [parameters, ← List.length_reverse (as := arguments), List.drop_length]
  apply Wasm.wp_call_host_cons imported installed
  · intro returned final invocation
    change host.invoke before (arguments.reverse.take imp.params.length).reverse =
      .Return returned final at invocation
    rw [argumentStack, called] at invocation
    cases invocation
    rw [Wasm.wp_localSet_cons]
    simpa only [results, consumed, List.take_succ_cons, List.take_zero, List.singleton_append,
      List.append_nil, adjusted, emptyResult] using next
  · intro final message invocation
    change host.invoke before (arguments.reverse.take imp.params.length).reverse =
      .Trap final message at invocation
    rw [argumentStack, called] at invocation
    cases invocation
  · intro final tag args invocation
    change host.invoke before (arguments.reverse.take imp.params.length).reverse =
      .Throw final tag args at invocation
    rw [argumentStack, called] at invocation
    cases invocation

private theorem literalInstalled {source : Fir.Wasm.Module} {hosts : ResolvedHosts}
    {index natural : Nat} (resolved : resolveHosts source = .ok hosts)
    (found : source.imports[index]? = some (runtimeImport index (.literal (.nat natural) .tobject))) :
    hosts.env.funcs[index]? = some (naturalLiteralFn natural) := by
  obtain ⟨host, selected, eqHost, _⟩ := resolveHosts_runtime_at resolved found rfl
  have same : naturalLiteralFn natural = host.function := Option.some.inj eqHost
  simp [ResolvedHosts.env, List.getElem?_map, selected, same]

private theorem additionInstalled {source : Fir.Wasm.Module} {hosts : ResolvedHosts}
    {index : Nat} (resolved : resolveHosts source = .ok hosts)
    (found : source.imports[index]? = some additionImport) :
    hosts.env.funcs[index]? = some (externalFn natAddExternalOperation .tobject) := by
  obtain ⟨types, kind, host, typesEq, signature, _, selected, hostFn⟩ :=
    resolveHosts_external_at resolved found (show additionImport.key = .external ``Nat.add from rfl)
  simp only [additionImport, Option.some.injEq] at typesEq
  subst types
  simp only [additionImport, Array.singleton_inj] at signature
  subst kind
  simp [ResolvedHosts.env, List.getElem?_map, selected, hostFn, additionImport,
    natAddExternalOperation]

private def returnPost (runtime : RuntimeState) (value : Value) : Wasm.Assertion Host
  | .Return store values => RefinedReturnPost runtime value .tobject [] store values
  | _ => False

private theorem bodyPreserves (profile : EntryProfile program entryName)
    (result : AbiKind) {entryBody : Wasm.Program} {hosts : ResolvedHosts}
    (resolved : resolveHosts (profile.symbolic result) = .ok hosts)
    {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
    {code : LCNF.Code .impure} {body : Wasm.Program}
    (layout : CodeLayout profile.bindings (profile.symbolic result) borrowed produced code body)
    {values : Name → Nat} {runtime : RuntimeState} {env : Env} {store : Wasm.Store Host}
    {locals : Wasm.Locals} {witness : RefinementWitness} {bytes : Nat}
    (frame : NatFrame profile (borrowed ++ produced) values runtime env store locals witness bytes)
    (clear : produced ≠ [] → store.host.failure? = none)
    (fits : allocationBytes values code ≤ bytes) :
    ∃ final value,
      ExecEvaluates validationExternals (bodyState program runtime env code)
        (ReturnedObservation final value) ∧
      Wasm.wp (profile.physicalModule result entryBody) body (returnPost final value)
        store locals hosts.env := by
  induction layout generalizing values runtime env store locals witness bytes with
  | @ret produced id slot owned found =>
    obtain ⟨value, word, lookedUp, _, loaded, related⟩ :=
      frame.read (List.mem_append_right _ owned) found
    refine ⟨runtime, value, returnBody lookedUp, ?_⟩
    rw [Wasm.wp_localGet_cons, loaded]
    simp only [Wasm.wp_ret_cons, frame.emptyStack, returnPost]
    exact ⟨witness, _, frame.runtimeRelated, clear (by rintro rfl; cases owned),
      physicalOfLane_related related, rfl⟩
  | @literal produced decl tail body natural slot index value found imported next ih =>
    have charged : naturalAllocationBytes natural +
        allocationBytes (bindNatural values decl.fvarId natural) tail ≤ bytes := by
      simpa only [allocationBytes, value] using fits
    obtain ⟨heap, word, allocated, remaining⟩ :=
      frame.runtimeRelated.heap.frontier.allocateNatural_eq_ok_of_budget
        natural frame.budget (by omega)
    obtain ⟨nextWitness, extension, _, invoked, related, represented⟩ :=
      naturalLiteralStep_of_refines frame.runtimeRelated allocated
    obtain ⟨updated, stored, nextFrame⟩ := frame.write found extension related
      frame.installed remaining rfl represented
    have failureClear : (replaceHeap store heap).host.failure? = none := by
      simp [replaceHeap, clearFailure]
    obtain ⟨final, returned, evaluated, correct⟩ := ih nextFrame (fun _ => failureClear) (by omega)
    refine ⟨final, returned, prependStep (literalBodyStep value) evaluated, ?_⟩
    have exactCall : (naturalLiteralFn natural).invoke store [] =
        .Return [.i32 (UInt32.ofNat word.value)] (replaceHeap store heap) := invoked
    have target := wpCallBind (arguments := []) (profile.physicalImport result entryBody imported)
      (literalInstalled resolved imported) rfl rfl exactCall frame.emptyStack stored correct
    have stack : { locals with values := [] } = locals := by
      have empty := frame.emptyStack
      cases locals
      cases empty
      rfl
    simpa only [List.reverse_nil, stack] using target
  | @add produced decl tail body left right leftSlot rightSlot slot index value
      leftScoped rightScoped leftFound rightFound found imported next ih =>
    let sum := values left.name + values right.name
    have charged : naturalAllocationBytes sum +
        allocationBytes (bindNatural values decl.fvarId sum) tail ≤ bytes := by
      simpa only [allocationBytes, value, sum] using fits
    obtain ⟨leftValue, leftWord, leftLookup, leftArg, leftLoaded, leftRel⟩ :=
      frame.read leftScoped leftFound
    obtain ⟨rightValue, rightWord, rightLookup, rightArg, rightLoaded, rightRel⟩ :=
      frame.read rightScoped rightFound
    obtain ⟨after, word, nextWitness, extension, invoked, related, represented,
      failureClear, installed, remaining⟩ :=
      additionHostStep frame.runtimeRelated frame.installed leftRel rightRel leftArg rightArg
        frame.budget (by change naturalAllocationBytes sum ≤ bytes; omega)
    have heap : (additionRuntime runtime leftValue rightValue sum).heap =
        (literal runtime (.nat sum)).1.heap := rfl
    obtain ⟨updated, stored, nextFrame⟩ := frame.write found extension related installed
      remaining heap represented
    have nextFits : allocationBytes
        (bindNatural values decl.fvarId (values left.name + values right.name)) tail ≤
        bytes - naturalAllocationBytes (values left.name + values right.name) := by
      dsimp only [sum] at charged
      omega
    obtain ⟨final, returned, evaluated, correct⟩ := ih nextFrame (fun _ => failureClear) nextFits
    refine ⟨final, returned, additionBodySteps profile value leftLookup rightLookup
      leftArg rightArg evaluated, ?_⟩
    let stacked := physicalOfLane (.word32 leftWord) :: locals.values
    have rightLoadedAfter : ({ locals with values := stacked } : Wasm.Locals).get rightSlot =
        some (physicalOfLane (.word32 rightWord)) := rightLoaded
    rw [Wasm.wp_localGet_cons, leftLoaded]
    change Wasm.wp (profile.physicalModule result entryBody)
      (.localGet rightSlot :: .call index :: .localSet slot :: body)
      (returnPost final returned) store { locals with values := stacked } hosts.env
    rw [Wasm.wp_localGet_cons, rightLoadedAfter]
    have target := wpCallBind (profile.physicalImport result entryBody imported)
      (additionInstalled resolved imported) rfl rfl invoked frame.emptyStack stored correct
    simpa [stacked, frame.emptyStack] using target

private theorem entryFrame (profile : EntryProfile program entryName) (body : Wasm.Program)
    {runtime : RuntimeState} {store : Wasm.Store Host} {witness : RefinementWitness}
    {leftValue rightValue : Value} {leftWord rightWord : Word32} {left right bytes : Nat}
    (related : ConcreteRuntimeRel store.host.runtime witness runtime)
    (installed : store.host.externals = natAddProvider)
    (leftRel : ValueRel witness .tobject (.word32 leftWord) leftValue)
    (rightRel : ValueRel witness .tobject (.word32 rightWord) rightValue)
    (leftArg : NatArgument runtime leftValue left) (rightArg : NatArgument runtime rightValue right)
    (budget : store.host.runtime.heap.AddressSpaceBudget bytes) :
    NatFrame profile ([profile.left.fvarId.name, profile.right.fvarId.name] ++ [])
      (inputNaturals profile.left.fvarId profile.right.fvarId left right)
      runtime (bind (bind [] profile.left.fvarId leftValue) profile.right.fvarId rightValue) store
      ((profile.physicalFunction body).toLocals
        [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)]) witness bytes := by
  have leftSlot : FirTalos.findFVar? profile.bindings profile.left.fvarId = some 0 := by
    simp [objectRows, FirTalos.findFVar?]
  have rightSlot : FirTalos.findFVar? profile.bindings profile.right.fvarId = some 1 := by
    simp [objectRows, FirTalos.findFVar?, Ne.symm profile.different]
  refine ⟨related, installed, budget, ?_, ?_, rfl, ?_⟩
  · intro id value found
    by_cases rightName : id.name = profile.right.fvarId.name
    · have eq : value = rightValue := by simpa [Fir.LeanIR.Impure.bind, lookup, rightName] using found.symm
      subst value
      exact ⟨1, .tobject, _, (findFVar?_eq_of_name_eq _ rightName).trans rightSlot,
        slotKind profile rightSlot, rfl, physicalOfLane_related rightRel⟩
    · have leftName : id.name = profile.left.fvarId.name := by
        by_contra absent
        simp [Fir.LeanIR.Impure.bind, lookup, Ne.symm rightName, Ne.symm absent] at found
      have eq : value = leftValue := by simpa [Fir.LeanIR.Impure.bind, lookup, leftName, profile.different, Ne.symm rightName] using found.symm
      subst value
      exact ⟨0, .tobject, _, (findFVar?_eq_of_name_eq _ leftName).trans leftSlot,
        slotKind profile leftSlot, rfl, physicalOfLane_related leftRel⟩
  · simp [EntryProfile.physicalFunction, Wasm.Function.toLocals, objectRows]
    omega
  · intro id member
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with leftName | rightName
    · refine ⟨leftValue, by simp [Fir.LeanIR.Impure.bind, lookup, leftName, profile.different], ?_⟩
      simpa [inputNaturals, bindNatural, leftName, Ne.symm profile.different] using leftArg
    · refine ⟨rightValue, by simp [Fir.LeanIR.Impure.bind, lookup, rightName], ?_⟩
      simpa [inputNaturals, bindNatural, rightName] using rightArg

/-- Invocation contract of the compiled export. Talos consumes its arguments
in operand-stack order. Headroom is charged for all allocations along the
source body's arithmetic evaluation. The return postcondition relates the
full runtimes, including their ordered external traces. -/
def PreservesNamedExecution (program : Fir.LeanIR.ImpureProgram) (entryName : Name)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) : Prop :=
  ∀ (runtime : RuntimeState) (initial : Wasm.Store Host) (witness : RefinementWitness)
    (leftValue rightValue : Value) (leftWord rightWord : Word32) (left right remainingBytes : Nat),
    ConcreteRuntimeRel initial.host.runtime witness runtime →
    initial.host.externals = natAddProvider →
    ValueRel witness .tobject (.word32 leftWord) leftValue →
    ValueRel witness .tobject (.word32 rightWord) rightValue →
    NatArgument runtime leftValue left →
    NatArgument runtime rightValue right →
    initial.host.runtime.heap.AddressSpaceBudget remainingBytes →
    namedAllocationBytes program entryName left right ≤ remainingBytes →
    ∀ (observation : Observation) (value : Value),
      ExecEvaluates validationExternals
        (initialState program entryName #[leftValue, rightValue] runtime) observation →
      observation.outcome = .returned value →
      ∃ final,
        observation = ReturnedObservation final value ∧
        ConcreteExportTerminatesWith hosts.env target.wasmModule entryName.toString initial
          [physicalOfLane (.word32 rightWord), physicalOfLane (.word32 leftWord)]
          (RefinedReturnPost final value .tobject [])

/-- Universal compiler theorem for the canonical Nat fragment, including both
declaration orders, arbitrary straight-line length, and unused input binders. -/
theorem natFragmentCompilerPreservation
    {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    (source : SourceProgram program entryName) (canonical : CanonicalTObjectProgram program) :
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      PreservesNamedExecution program entryName target hosts := by
  obtain ⟨profile⟩ := entryProfile source canonical
  obtain ⟨result, compatible, lowered⟩ := profile.lowered
  obtain ⟨target, body, adapted, targetEq, layout⟩ := profile.adapted result compatible
  obtain ⟨hosts, resolved⟩ := profile.resolved result compatible
  refine ⟨_, target, hosts, lowered, profile.validated result compatible, adapted, resolved, ?_⟩
  intro runtime initial witness leftValue rightValue leftWord rightWord left right remainingBytes
    runtimeRelated installed leftRel rightRel leftArg rightArg budget fits observation value evaluation success
  rw [profile.allocationBytes_eq] at fits
  obtain ⟨final, returned, sourceEvaluated, correct⟩ := bodyPreserves profile result (entryBody := body) resolved layout
    (entryFrame profile body runtimeRelated installed leftRel rightRel leftArg rightArg budget)
    (fun impossible => (impossible rfl).elim) fits
  have observed := observationsEqual evaluation
    (prependStep (enteredBody profile runtime leftValue rightValue) sourceEvaluated)
  have sameValue : returned = value := by
    simpa [observed, ReturnedObservation] using success
  subst value
  refine ⟨final, observed, ?_⟩
  rw [targetEq]
  let index := (profile.symbolic result).imports.size
  have exported : (profile.physicalModule result body).findExport entryName.toString = some index := by
    simp [EntryProfile.physicalModule, Wasm.Module.findExport, index]
  have length : (profile.physicalModule result body).imports.length = index := by
    simp [EntryProfile.physicalModule, index]
  have absent : (profile.physicalModule result body).imports[index]? = none :=
    List.getElem?_eq_none (by rw [length])
  have found : (profile.physicalModule result body).funcs[
      index - (profile.physicalModule result body).imports.length]? =
        some (profile.physicalFunction body) := by
    rw [length, Nat.sub_self]
    rfl
  refine ⟨index, exported, ?_⟩
  unfold Wasm.wp at correct
  obtain ⟨bound, correct⟩ := correct
  refine ⟨bound, fun fuel enough => ?_⟩
  have post := correct fuel enough
  cases run : Wasm.exec fuel (profile.physicalModule result body) initial
      ((profile.physicalFunction body).toLocals
        [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)]) body hosts.env
    <;> rw [run] at post <;> try exact False.elim post
  rename_i store values
  obtain ⟨afterWitness, physical, related, clear, repr, rfl⟩ := post
  refine ⟨[physical], store, ?_, afterWitness, physical, related, clear, repr, rfl⟩
  rw [Wasm.run_eq absent, found]
  simp only [show (profile.physicalFunction body).numParams = 2 from rfl,
    show (profile.physicalFunction body).results.length = 1 from rfl,
    show (profile.physicalFunction body).body = body from rfl,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.drop_succ_cons, List.drop_zero, run]

end FirBlueprint.Targets.NatFragment
