import FirBlueprint.Targets.ProjectedValue
import FirBlueprint.Targets.NamedAlias
import FirBlueprint.Targets.ReturnGeneratedRow
import FirBlueprint.Targets.ReturnSupport
import FirBlueprint.Targets.ReturnLocalAlignment
import FirBlueprint.Targets.ReturnParameterKinds
import FirBlueprint.Targets.ReturnCodeWP
import FirBlueprint.Targets.ReturnSource
import FirBlueprint.Targets.ReturnSlot
import FirBlueprint.Targets.ReturnKindAt
import FirBlueprint.Targets.ReturnProjectionSafety
import FirBlueprint.Targets.UnifiedFragmentFunctions

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
  {env : Env} {runtime consumed : RuntimeState}
  {site : SaturatedClosureCallSite context decl env}
  {sm : Fir.Wasm.Module} {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}

/-- A caller may use any consequence of the callee's postcondition.
Only the post changes. The represented argument row and actual call remain. -/
theorem SaturatedCallee.mono
    {r : SaturatedClosureCallResolution context runtime site}
    {impl : ExternalImpl} {provider : ConcreteExternalImpl}
    {w : RefinementWitness} {reserve : Nat}
    {P Q : RuntimeState → Value → Wasm.Store Host → RefinementWitness → Prop}
    (run : SaturatedCallee r sm target hosts impl provider consumed w reserve P)
    (weaken : ∀ next value after witness,
      P next value after witness → Q next value after witness) :
    SaturatedCallee r sm target hosts impl provider consumed w reserve Q := by
  intro start ix args indexEq ready related typed count
  obtain ⟨_, _, _, _, _, _, _, _, post, same, done⟩ :=
    run start ix args indexEq ready related typed count
  exact ⟨_, _, _, _, _, _, _, _, weaken _ _ _ _ post, same, done⟩

/-- Lookup needs only membership in the bound row. The value at a
particular position can still depend on distinctness. -/
theorem projection_lookup
    (r : SaturatedClosureCallResolution context runtime site)
    {id : FVarId} {kind : AbiKind}
    (found : findLocalKind? (semanticParameterLocalKinds r.target.params.toList
      r.parameterKinds.toList) id = some kind) :
    ∃ value, lookup r.calleeEnv id = some value := by
  obtain ⟨i, param, atIndex, eq, _⟩ := findLocalKind?_semanticParameterLocalKinds_inv found
  apply (lookup_bindParams_iff r.parametersBound).mpr
  exact ⟨param, by simpa using (Array.mem_of_getElem? atIndex), eq⟩

/-- A generated parameter projection needs no induction hypothesis for
its body. The compiler row fixes the local and the numeric callee index.
The result is the same value in the same store and semantic runtime. -/
theorem projection_saturated_callee
    {program : Fir.LeanIR.ImpureProgram} {caller : LCNF.Code .impure}
    {sf : Fir.Wasm.Function}
    (spec : ConcreteSupportedFunction program context caller sm sf target hosts)
    (r : SaturatedClosureCallResolution context runtime site)
    {id : FVarId}
    (body : r.calleeCode = .return id)
    (safe : ProjectionSafe r id)
    (impl : ExternalImpl) (provider : ConcreteExternalImpl) (consumed : RuntimeState)
    (witness : RefinementWitness) (reserve : Nat) :
    SaturatedCallee r sm target hosts impl provider consumed witness reserve
      (fun next value after w =>
      (∃ kind, projectedKind? context.program r.target id = some kind ∧
        SemanticValueAtAbi kind value) ∧
      next = consumed ∧ lookup r.calleeEnv id = some value ∧
        w = witness ∧ ExecutionState provider next after w reserve) := by
  have supported : WasmSupported context.program := spec.contextProgram.symm ▸ spec.programSupported
  have unique : context.program.NamesUnique := spec.contextProgram.symm ▸ spec.programNamesUnique
  have lower : lowerSupported context.program = .ok sm := by rw [spec.contextProgram, spec.lowered]
  obtain ⟨generated, fn, ⟨row⟩⟩ := saturated_generated_row r unique lower spec.adapted
  -- Use the generated locals for the return and the caller's cache for coherence.
  let callee := {generated with cachedDeclarations := context.cachedDeclarations}
  have coherent : DeclarationContextsCoherent context callee :=
    ⟨row.contextProgram.symm, rfl⟩
  rw [body] at row
  have declaration := r.bodyEq.trans (congrArg LCNF.DeclValue.code body)
  obtain ⟨locals, kind, added, found, fits⟩ :=
    supported_return_parameter supported r.targetFound declaration r.targetResult
  have selected : projectedKind? context.program r.target id = some kind := by
    simp [projectedKind?, added, found]
  have localEq := generated_parameter_local row added found
  rw [validated_semantic_parameters added r.parametersKnown] at found
  obtain ⟨value, read⟩ := projection_lookup r found
  intro start ix args indexEq state related typed _
  have typedValue := projection_value_at_result r safe found fits typed read
  obtain ⟨frame, arity⟩ := generatedEntryFrame row r.parametersKnown r.parametersBound related
  have aligned : FirTalos.Concrete.StateRelated fn consumed r.calleeEnv start
      (row.targetFunction.toLocals args) witness :=
    ⟨state.related, state.clear, frame.related⟩
  obtain ⟨physical, repr, wp⟩ := adapted_parameter_return (hosts := hosts.env) row
    localEq read aligned arity
  have call := row.callIndexEq
  rw [r.targetName, indexEq] at call
  obtain rfl := Option.some.inj call
  refine ⟨callee, fn, row.targetFunction, consumed, value, start, witness, physical,
    ⟨⟨kind, selected, typed.binding found read⟩, rfl, read, rfl, state⟩, coherent,
    ?_, WitnessTransport.refl _, HeaderCapacityTransport.refl _ _⟩
  rw [body]
  exact ⟨(parameter_return_source _ _ _ _ _ _ _).mpr ⟨rfl, read⟩, row.notImport, row.targetFunctionFound,
    wp callee rfl, state.related, state.clear, repr.ofSemanticValueAtAbi typedValue⟩

/-- The observed callee entry for a projection determines the *entire*
result of the enclosing call. The continuation receives the parameter's
value and the runtime after taking the closure. -/
theorem reconstructed_projection_dispatch
    {program : Fir.LeanIR.ImpureProgram} {caller : LCNF.Code .impure}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context caller sm sf target hosts)
    {s t : MachineState} {id : FVarId}
    {labels : LabelContext} {source : List Fir.Wasm.Instruction} {code : Wasm.Program}
    (call : ReconstructedCall context decl source s t (.return id))
    (adapted : instructions sm sf labels source = .ok code)
    {facts : ReuseCapacityFacts} {initial : Wasm.Store Host} {locals : Wasm.Locals}
    {provider : ConcreteExternalImpl} {witness : RefinementWitness} {reserve : Nat}
    (related : ReuseCapacityStateRelated facts sf s.runtime s.env initial locals witness)
    (state : ExecutionState provider s.runtime initial witness reserve)
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (paramLen : locals.params.length = sf.params.size)
    (localLen : locals.locals.length = sf.locals.size) :
    ∃ site : SaturatedClosureCallSite context decl s.env, ∃ d ks fixed,
      d ∈ (context.closureCandidates?.getD context.program.decls).toList ∧
      d.value = .code (.return id) ∧
      declarationParameterKinds? context.program d = some ks ∧
      fixed + site.argumentKinds.size = ks.size ∧
      ((∃ branch, ([.localGet site.closureId, .call (.runtime (.closureMatches d.name ks.size fixed))],
        branch) ∈ (context.closureCandidates?.getD context.program.decls).toList.flatMap
          (compileClosureCandidatesForTarget context.program decl.fvarId site.closureId
            site.resultKind site.argumentCode site.argumentKinds)) →
        ¬ CallGap site d (ks.extract fixed ks.size) →
        ∃ r : SaturatedClosureCallResolution context s.runtime site,
          r.calleeCode = .return id ∧ r.calleeEnv = t.env ∧
          ∀ (impl : ExternalImpl) (k : LCNF.Code .impure),
          CaptureRoom s.runtime r.location r.captures →
          ProjectionSafe r id →
          ∃ next value after, ∃ updated : Wasm.Locals, ∃ index nextWitness,
            next = t.runtime ∧ lookup t.env id = some value ∧
            nextWitness = witness ∧ ExecutionState provider next after nextWitness reserve ∧
            findFVar? (functionBindings sf) decl.fvarId = some index ∧
            (∀ i, i ≠ index → updated.get i = locals.get i) ∧
            ReuseCapacityCallLetStepSimulates facts (eraseReuseCapacityFact facts decl.fvarId)
              context sf target.wasmModule hosts.env impl decl k code
              s.runtime next s.env value initial after locals updated index witness nextWitness) := by
  obtain ⟨site, d, ks, fixed, selected, internal, params, sat, ready⟩ :=
    reconstructed_saturated_dispatch spec call adapted related state aligned paramLen localLen
  refine ⟨site, d, ks, fixed, selected, internal, params, sat, ?_⟩
  intro matcher noGap
  obtain ⟨r, body, envEq, dispatch⟩ := ready matcher noGap
  refine ⟨r, body, envEq, ?_⟩
  intro impl k capacity safe
  have callee := projection_saturated_callee spec r body safe impl provider
    t.runtime witness reserve
  obtain ⟨next, value, after, updated, index, nextWitness, ⟨_, same, read, kept, final⟩, rest⟩ :=
    dispatch impl k _ capacity callee
  rw [envEq] at read
  exact ⟨next, value, after, updated, index, nextWitness, same, read, kept, final, rest⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
