import FirBlueprint.Targets.ScalarRouting.Active
import FirTalos.ConcreteRootedTerminal

/-!
# Local simulation

The checked code focus supplies the residual source typing and the
corresponding generated code. Scalar compatibility implies refinement,
so a direct call can be staged from the actual arguments. Invocation
then takes exactly one structured call step. The same relation describes
the callee, with the caller's continuation underneath it.
-/

namespace Fir.Scalar

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Correctness FirTalos.Concrete

private theorem isScalar_refines_of_leanCompatible {actual expected : AbiKind}
    (hs : expected.isScalar = true) (hc : actual.leanCompatible expected = true) :
    actual.refines expected = true := by
  rw [scalar_eq hs hc]
  simp [AbiKind.refines]

private theorem nonRefining_of_allScalar
    {program : Fir.LeanIR.ImpureProgram} {locals : LocalKinds} {target : LCNF.Decl .impure}
    {params : List (LCNF.Param .impure)} {args : List (LCNF.Arg .impure)}
    {expected actual normalized : List AbiKind} {env : Env}
    (h : DeclarationArgumentsSupported program locals target params args expected actual normalized)
    (hs : ∀ k ∈ expected, k.isScalar = true) :
    SemanticNonRefiningArgumentsAt env args actual expected := by
  induction h with
  | nil => intro _ _ _ hmem _; cases hmem
  | erased _ _ hErased _ _ _ =>
      have := hs _ List.mem_cons_self
      simp [hErased, AbiKind.isScalar] at this
  | value _ _ _ compat _ ih =>
      intro fvarId aKind eKind hmem hnot
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨⟨_, rfl⟩, rfl⟩ | htail
      · exact False.elim (hnot (isScalar_refines_of_leanCompatible (hs _ List.mem_cons_self) compat))
      · exact ih (fun k hk => hs k (List.mem_cons_of_mem _ hk)) htail hnot

/-- At a code boundary the active function can serve as its own root.
Remove the suspended frames and case labels, keeping both machines'
local state, resources and the residual validation. -/
theorem withoutCallers
    {p : Fir.LeanIR.ImpureProgram} {sym target hosts impl w ctx fnCode fn}
    {spec : ConcreteSupportedFunction p ctx fnCode sym fn target hosts}
    {labels entryRt rt entrySt st entryW result caller facts remaining env sourceCode locals body s t}
    (atResult : spec.sourceResultKind = result)
    (rel : ConcreteStructuredValidatedCodeOutcome p ctx fnCode sym fn target hosts spec
      impl labels entryRt entrySt entryW result caller facts remaining rt env sourceCode st locals
      body w s t) :
    ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl result w
      {s with frames := []} {t with frames := []} := by
  let f := rel.core.core.focus
  have fresh : ConcreteStructuredValidatedCodeOutcome p ctx fnCode sym fn target hosts spec
      impl labels entryRt entrySt entryW result none facts remaining rt env sourceCode st locals
      body w { s with frames := [] } { t with frames := [] } :=
    ⟨rel.contextCaches,
      ⟨⟨⟨f.sourceProgramEq, f.sourceControlEq, f.sourceEnvEq, f.sourceRuntimeEq,
        f.targetStoreEq, f.targetControlEq, f.adapted, f.stateRelated, f.frameAligned⟩,
        ⟨rel.core.core.resources.current, .nil⟩⟩, rel.core.validation⟩,
      ⟨.nil, .nil⟩, .nil, ⟨[], .nil⟩⟩
  exact .code atResult fresh ⟨[], .nil, rfl⟩

/-- The step *after* staging a named call enters its generated body.
The operands are in parameter order here and in stack order at the call
site. The caller supplies the result slot and the validation of its
continuation. The callee runs under its own result ABI. A reply
related at that ABI can bind at the unchanged store, provided the
program, runtime and saved caller frames agree. -/
structure CallEntry (p : Fir.LeanIR.ImpureProgram) (sym : Fir.Wasm.Module)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) (impl : ExternalImpl)
    (root : AbiKind) (w : RefinementWitness)
    (name : Name) (args : Array Value) (s t : MachineState)
    (before after : StructuredWasmState Host) where
  decl : LCNF.Decl .impure
  ctx : Fir.Wasm.Context
  body : LCNF.Code .impure
  fn : Fir.Wasm.Function
  row : ConcreteGeneratedInternalDeclaration p decl ctx body sym fn target
  kinds : Array AbiKind
  operands : List _root_.Wasm.Value
  saved : _root_.Wasm.Locals
  rest : List _root_.Wasm.Value
  resultIndex : Nat
  tail : _root_.Wasm.Program
  resultId : FVarId
  continuation : LCNF.Code .impure
  outer : List Frame
  found : p.findDecl? name = some decl
  parameters : declarationParameterKinds? p decl = some kinds
  related : ConstructorArgumentsRelated w kinds.toList operands args.toList
  arity : operands.length = row.targetFunction.numParams
  staged : before.control = .running { saved with values := operands.reverse ++ rest }
    (.call row.targetFunctionIndex :: .localSet resultIndex :: tail)
  pending : s.frames = .bind resultId continuation s.env s.joins :: outer
  slot : ∃ ctx code f labels,
    Nonempty (ConcreteSupportedFunction p ctx code sym f target hosts) ∧
    StateRelated f s.runtime s.env before.store saved w ∧
    CodeAdaptedWithSuffix ctx sym f labels continuation tail ∧
    FirTalos.findFVar? (functionBindings f) resultId = some resultIndex ∧
    (functionBindings f)[resultIndex]?.map Prod.snd = some row.sourceResultKind
  sameFrames : t.frames = s.frames
  active : t.control = .code body
  entered : after.control = .running (row.targetFunction.toLocals operands) row.targetFunction.body
  pushed : after.frames = .call 1 rest { saved with values := operands.reverse ++ rest }
    (.localSet resultIndex :: tail) :: before.frames
  locals : EnvLocalsRelated w (functionBindings fn) t.env (row.targetFunction.toLocals operands)
  solo : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl
    row.sourceResultKind w {t with frames := []} {after with frames := []}
  rebind : ∀ {v raw} {y u : MachineState},
    y.program = p → y.control = .yielded v → y.runtime = s.runtime → y.frames = s.frames →
    PhysicalValueRel w row.sourceResultKind raw v → executeStep impl y = .next u →
    ∃ z, FinitePath (StructuredWasmStep target.wasmModule hosts.env) 1
      ⟨before.store, .running {saved with values := raw :: rest}
        (.localSet resultIndex :: tail), before.frames⟩ z ∧
      ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl root w u z ∧
      z.store = before.store

/-- At an invocation the chosen matching segment is exactly one
Wasm call, with the original ordered arguments and continuation. -/
def OnEntry (p : Fir.LeanIR.ImpureProgram) (sym : Fir.Wasm.Module)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) (impl : ExternalImpl)
    (root : AbiKind) (w : RefinementWitness)
    (s t : MachineState) (before : StructuredWasmState Host) (n : Nat)
    (after : StructuredWasmState Host) : Prop :=
  ∀ name args, s.control = .invokeName name args →
    n = 1 ∧ Nonempty (CallEntry p sym target hosts impl root w name args s t before after)

/-- A routing step depends on the current instruction. Its continuation
may contain instructions handled by a different step rule. -/
inductive RoutingHead (p : Fir.LeanIR.ImpureProgram) : LCNF.Code .impure → Prop where
  | ret {x} : RoutingHead p (.return x)
  | branch {cs} : RoutingHead p (.cases cs)
  | call {decl : LCNF.LetDecl .impure} {tail name args d body}
      (site : decl.value = .fap name args)
      (positive : args.isEmpty = false)
      (found : p.findDecl? name = some d)
      (internal : d.value = .code body) (arity : args.size = d.params.size) :
      RoutingHead p (.let decl tail)

def RoutingControl (p : Fir.LeanIR.ImpureProgram) : Control → Prop
  | .code c => RoutingHead p c
  | ctrl => Ready p ctrl

theorem Active.routing {p s} (live : Active p s) : RoutingControl p s.control := by
  have h := live.ready
  cases eq : s.control <;> rw [eq] at h <;> try exact h
  rw [Ready] at h
  cases h with
  | ret => exact RoutingHead.ret
  | branch => exact RoutingHead.branch
  | call site positive found internal arity _ =>
    exact RoutingHead.call site positive found internal arity

set_option maxHeartbeats 1600000 in
/-- Shared step for internal calls, branches, returns and binds. No assertion
about the callee body or the saved tails is needed to take this step. -/
theorem advanceRouting
    {p : Fir.LeanIR.ImpureProgram} {sym : Fir.Wasm.Module}
    {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {impl : ExternalImpl}
    {root : AbiKind} {w : RefinementWitness} {s t : MachineState}
    {physical : StructuredWasmState Host}
    (scalar : AllScalarSignatures p) (program : s.program = p)
    (shape : RoutingControl p s.control)
    (savedBind : s.frames ≠ [] → ConcreteStructuredBindCallerAtHead s.frames)
    (related : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts
      impl root w s physical)
    (sourceStep : executeStep impl s = .next t) :
    ∃ count after,
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) count physical after ∧
      ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl root w t after ∧
      after.store = physical.store ∧
      OnEntry p sym target hosts impl root w s t physical count after ∧
      (count = 0 → compilerStructuredControlRank t < compilerStructuredControlRank s) := by
  cases related with
  | code active related rooted =>
    rename_i context functionCode sourceFunction spec labels entryRt sourceRt
      entrySt targetSt entryW functionResult callerExp facts remainingBytes
      sourceEnv sourceCode targetLocals targetCode
    have focus := related.core.core.focus
    rw [focus.sourceControlEq, RoutingControl] at shape
    have noCall : ∀ name args, s.control ≠ .invokeName name args := by
      simp [focus.sourceControlEq]
    cases shape with
    | @ret result =>
      have scalar : functionResult.isScalar = true :=
        active ▸ (scalar spec.sourceDeclarationFound).1 _ spec.sourceResultSelected
      obtain ⟨_, _, _, _, checked, agrees, _⟩ := related.core.validation
      obtain ⟨actual, found, compat⟩ := checked.return_eq
      have refines := isScalar_refines_of_leanCompatible scalar compat
      have semantic : SemanticBindingAtAbi sourceEnv result functionResult :=
        SemanticBindingAtAbi.ofRefines (focus.stateRelated.semanticBindingAtAbi_of_getLocal
          spec.localsAligned (agrees found)) refines
      -- Return the selected local directly. The source and target frames
      -- stay in place until the separate resumption step.
      obtain ⟨after, _, _, path, yielded, compatible, resources, sf, tf⟩ :=
        related.core.core.advance_return_at_functionResult spec (agrees found) semantic sourceStep
      obtain ⟨supported, aligned⟩ := related.agrees.reindex sf tf resources.suspended
      have validation : ConcreteStructuredSuspendedValidation p functionResult callerExp t.frames := by
        rw [sf]
        exact related.frames.validation
      exact ⟨2, after, path, .returned (labels := labels)
        ⟨active, related.contextCaches, yielded, compatible, resources, ⟨supported, validation⟩,
          aligned, related.validationAgrees.reindex sf tf aligned validation⟩
        (rooted.reindex sf tf aligned validation),
        yielded.targetStoreEq.trans focus.targetStoreEq.symm,
        fun n xs eq => (noCall n xs eq).elim, by omega⟩
    | branch =>
      obtain ⟨n, after, _, _, _, path, next, same, _, _, rank⟩ :=
        related.advance_casesAtRoot_of_validated_step rooted sourceStep
      exact ⟨n, after, path, .code active next same,
        next.core.core.focus.targetStoreEq.trans focus.targetStoreEq.symm,
        fun n xs eq => (noCall n xs eq).elim, rank⟩
    | @call decl continuation name args d body valueEq nonempty declFound bodyEq _ =>
      have declFoundCtx : context.program.findDecl? name = some d := by
        simpa [spec.contextProgram] using declFound
      obtain ⟨_, _, _, _, _, ⟨admission⟩⟩ := related.core.validation.directInternalCallBoundary
        spec.contextProgram valueEq declFoundCtx bodyEq (by simp [nonempty])
      obtain ⟨site⟩ := admission.toSite_of_step_ofNonRefining (by
        have hd := admission.declarationFound
        have hk := admission.parametersKnown
        rw [spec.contextProgram] at hd hk
        intro _ _ _ member mismatch
        exact nonRefining_of_allScalar (env := sourceEnv) admission.argumentAlignment
          ((scalar hd).2 _ hk) member mismatch)
        admission.localsAgree spec.localsAligned focus sourceStep
      obtain ⟨_, _, _, _, _, code, _, after, path, next, same, less⟩ :=
        related.advance_directCall_stageAtRoot_of_step active rooted site sourceStep
      exact ⟨code.length, after, path, .directReady next same,
        next.core.ready.targetStoreEq.trans focus.targetStoreEq.symm,
        fun n xs eq => (noCall n xs eq).elim, fun _ => less⟩
  | @directReady _ _ callerCode _ _ spec decl _ site row =>
    rename_i cont joins outer callerLocals rest tail base operands index related rooted
    obtain ⟨after, path, _, result, next, same, _, _, _, bind, frames⟩ :=
      related.advance_enterAtRoot_of_step rooted sourceStep
    let ready := related.core.ready
    let focus := next.core.core.focus
    refine ⟨1, after, path, .code result next same,
      focus.targetStoreEq.trans ready.targetStoreEq.symm, ?_, by omega⟩
    intro name args call
    rw [ready.sourceControlEq] at call
    cases call
    have abi : site.calleeResultKind = row.sourceResultKind :=
      Option.some.inj (site.calleeResult.symm.trans row.sourceResultSelected)
    rw [← spec.contextProgram]
    refine ⟨rfl, ⟨⟨_, _, _, _, row, _, _, _, _, _, _, decl.fvarId, cont, outer,
      site.declarationFound,
      site.parametersKnown, ready.argumentsRelated.ofSemanticValuesAtAbi
        site.semanticArgumentsAtParameters, ?_, ready.targetControlEq, ?_, ?_,
      bind.trans ready.sourceFramesEq.symm, focus.sourceControlEq, focus.targetControlEq,
      ?_, ?_, ?_, ?_⟩⟩⟩
    · simpa only [List.length_reverse] using row.targetParameterCount site ready.argumentsRelated
    · rw [ready.sourceEnvEq, ready.sourceJoinsEq]
      exact ready.sourceFramesEq
    · rw [ready.sourceEnvEq, ready.sourceRuntimeEq, ready.targetStoreEq]
      refine ⟨_, callerCode, _, _, ⟨?_⟩, ready.callerStateRelated,
        ready.continuationAdapted, ready.resultFound, ?_⟩
      · rw [spec.contextProgram]
        exact spec
      · exact ready.resultKindAt.trans (site.calleeResult.symm.trans row.sourceResultSelected)
    · rw [ready.targetFramesEq]; exact frames
    · rw [focus.sourceEnvEq]; exact focus.stateRelated.2.2
    · rw [← abi, spec.contextProgram]
      exact withoutCallers result next
    · -- A pure internal return reaches the same validated bind point
      -- as a host result. No external operation is executed here.
      rw [← abi, spec.contextProgram]
      intro v raw y u program yielded runtime saved value pop
      let mid : StructuredWasmState Host :=
        ⟨physical.store, .running {callerLocals with values := raw :: rest}
          (.localSet index :: tail), physical.frames⟩
      have binding : ConcreteStructuredValidatedExternalBindOutcome p _ callerCode sym _
          target hosts spec impl _ _ _ _ _ _ _ _ _ _ v _ _ _ _ _ _ _ _ _ w
          site.calleeResultKind raw _ y mid :=
        ⟨related.activeResult, related.contextCaches,
          ⟨⟨program.trans spec.contextProgram.symm, yielded, runtime.trans ready.sourceRuntimeEq,
            saved.trans ready.sourceFramesEq, ready.targetStoreEq, rfl, ready.targetFramesEq,
            ready.continuationAdapted, ready.callerStateRelated, ready.callerFrameAligned,
            ready.resultFound, ready.resultKindAt, value⟩, related.core.resources⟩,
          related.continuationValidation, related.frames, related.agrees, related.validationAgrees⟩
      obtain ⟨z, _, path, after, aligned, _⟩ := binding.advance_codeAtRoot_of_step rooted pop
      exact ⟨z, path, .code related.activeResult after aligned,
        after.core.core.focus.targetStoreEq.trans ready.targetStoreEq.symm⟩
  | saturatedReady related _ =>
    simp only [related.core.ready.sourceControlEq, RoutingControl, Ready] at shape
  | lazyReady related _ =>
    simp only [related.core.ready.sourceControlEq, RoutingControl, Ready] at shape
    obtain ⟨_, _, _, _, empty, pos⟩ := shape
    simp at empty
    omega
  | @externalReady _ _ _ _ _ _ _ _ _ _ site =>
    rename_i related _
    simp only [related.core.ready.sourceControlEq, RoutingControl, Ready] at shape
    obtain ⟨_, _, found, body, _⟩ := shape
    rw [← program, related.core.ready.sourceProgramEq, site.declarationFound] at found
    cases found
    obtain ⟨_, ext⟩ := site.declarationExternal
    rw [ext] at body
    contradiction
  | externalBind related rooted =>
    obtain ⟨after, _, path, next, same, _⟩ := related.advance_codeAtRoot_of_step rooted sourceStep
    exact ⟨1, after, path, .code related.activeResult next same,
      next.core.core.focus.targetStoreEq.trans related.core.bindFocus.targetStoreEq.symm,
      by rw [OnEntry, related.core.bindFocus.sourceControlEq]; intros; contradiction, by omega⟩
  | returned related rooted =>
    have binding := savedBind (related.frames_ne_nil_of_step sourceStep)
    obtain ⟨n, after, path, positive, next⟩ := related.advance_atRoot_of_step rooted sourceStep
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, active, _⟩ := next.bind_of_head binding
    exact ⟨n, after, path, next.toRootedPreciseGlobal,
      active.core.core.focus.targetStoreEq.trans related.yielded.targetStoreEq.symm,
      by rw [OnEntry, related.yielded.sourceControlEq]; intros; contradiction, by omega⟩

/-- Every successful step at an active point preserves both store and
witness. There is no admission premise for states outside this relation. -/
theorem advance
    {p : Fir.LeanIR.ImpureProgram} {sym : Fir.Wasm.Module}
    {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {impl : ExternalImpl}
    {root : AbiKind} {w : RefinementWitness} {s t : MachineState}
    {physical : StructuredWasmState Host}
    (fragment : Fragment p) (live : Active p s)
    (related : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts
      impl root w s physical)
    (sourceStep : executeStep impl s = .next t) :
    ∃ count after,
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) count physical after ∧
      ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl root w t after ∧
      after.store = physical.store ∧
      OnEntry p sym target hosts impl root w s t physical count after ∧
      (count = 0 → compilerStructuredControlRank t < compilerStructuredControlRank s) := by
  apply advanceRouting fragment.scalar live.program live.routing _ related sourceStep
  intro nonempty
  cases h : s.frames with
  | nil => exact (nonempty h).elim
  | cons f fs =>
    have saved := live.saved f (by simp [h])
    cases f <;> first | exact False.elim saved | exact ⟨_, _, _, _, _, rfl⟩

variable {p : Fir.LeanIR.ImpureProgram}

/-- Fix the runtime, store, witness and *root* result ABI once, before
following either a finite prefix or a full infinite execution. -/
structure LinkedAt (p : Fir.LeanIR.ImpureProgram) (sym : Fir.Wasm.Module)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts)
    (impl : ExternalImpl) (root : AbiKind)
    (w : RefinementWitness) (rt : RuntimeState) (initial : _root_.Wasm.Store Host)
    (s : MachineState) (t : StructuredWasmState Host) : Prop where
  /-- The active control and saved continuations belong to the scalar fragment. -/
  active : Active p s
  /-- The generated activation and its callers agree at the original export ABI. -/
  paired : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl root w s t
  /-- The source runtime still has its entry value. -/
  runtime : s.runtime = rt
  /-- The target store still has its entry value. -/
  store : t.store = initial

/-- Every focus already relates the source world and trace to the
current store, including when the caller stack is nonempty. -/
theorem observesAtRoot {sym target hosts impl root w s t}
    (paired : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl root w s t) :
    ConcretePrefixObservationRel (sourcePrefixObservation s)
      (concretePrefixObservation t.store) := by
  cases paired with
  | code _ next _ => exact next.core.core.observes
  | directReady next _ => exact next.core.observes
  | saturatedReady next _ => exact next.core.observes
  | lazyReady next _ => exact next.core.observes
  | externalReady next _ => exact next.core.observes
  | externalBind next _ => exact next.core.observes
  | returned next _ => exact next.yielded.observes

theorem LinkedAt.observes {sym target hosts impl root w rt st s t}
    (link : LinkedAt p sym target hosts impl root w rt st s t) :
    ConcretePrefixObservationRel (sourcePrefixObservation s)
      (concretePrefixObservation t.store) :=
  observesAtRoot link.paired

theorem LinkedAt.advance {sym target hosts impl root w rt st s t u}
    (link : LinkedAt p sym target hosts impl root w rt st s t)
    (fragment : Fragment p) (step : executeStep impl s = .next u) :
    ∃ n v, FinitePath (StructuredWasmStep target.wasmModule hosts.env) n t v ∧
      LinkedAt p sym target hosts impl root w rt st u v ∧
      (n = 0 → compilerStructuredControlRank u < compilerStructuredControlRank s) ∧
      OnEntry p sym target hosts impl root w s u t n v := by
  obtain ⟨active, runtime, _⟩ := link.active.next fragment step
  obtain ⟨n, v, path, paired, store, event, rank⟩ :=
    Fir.Scalar.advance fragment link.active link.paired step
  exact ⟨n, v, path, ⟨active, paired, runtime.trans link.runtime, store.trans link.store⟩,
    rank, event⟩

/-- At a staged invocation the pairing itself suffices to enter.
No source step, eventual return or empty stack is assumed. -/
theorem LinkedAt.enter {sym target hosts impl root w rt st s t name args}
    (link : LinkedAt p sym target hosts impl root w rt st s t)
    (fragment : Fragment p) (staged : s.control = .invokeName name args) :
    ∃ u v, executeStep impl s = .next u ∧
      StructuredWasmStep target.wasmModule hosts.env t v ∧
      LinkedAt p sym target hosts impl root w rt st u v ∧
      Nonempty (CallEntry p sym target hosts impl root w name args s u t v) := by
  obtain ⟨u, step⟩ := link.active.invoke staged impl
  obtain ⟨n, v, path, next, _, event⟩ := link.advance fragment step
  obtain ⟨rfl, hit⟩ := event _ _ staged
  refine ⟨u, v, step, ?_, next, hit⟩
  cases path with
  | cons first rest => exact rest.eq_of_zero ▸ first

def simulation (fragment : Fragment p) (sym : Fir.Wasm.Module)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) (impl : ExternalImpl)
    (root : AbiKind) (w : RefinementWitness) (rt : RuntimeState) (initial : _root_.Wasm.Store Host) :
    ConcreteGeneratedTraceSimulation impl target.wasmModule hosts.env where
  relation := LinkedAt p sym target hosts impl root w rt initial
  rank := compilerStructuredControlRank
  observes := LinkedAt.observes
  advance := by
    intro s t physical linked step
    obtain ⟨n, u, path, next, rank, _⟩ := linked.advance fragment step
    exact ⟨n, u, path, next, rank⟩

end Fir.Scalar
