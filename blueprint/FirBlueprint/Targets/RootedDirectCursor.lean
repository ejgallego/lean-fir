import FirBlueprint.Targets.RootedLiteralCursor

/-! Retain the store produced by a direct literal while rebuilding the validated successor. -/

open private ReuseBudgetedDirectSupported.resultCompiledForValidation
  from FirTalos.ConcreteStructuredValidation

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.Rooted

variable {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {impl : ExternalImpl} {rt after : RuntimeState}
  {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure} {val : Value}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {st : Wasm.Store Host} {w : RefinementWitness} {locals : Wasm.Locals}
  {s t : MachineState} {physical : StructuredWasmState Host} {reserve : Nat}
  {op : FirTalos.ExternalOperation} {kind : AbiKind} {args : List Wasm.Value}
  {shape : PureExternalResultShape}

def LiteralOrCall (decl : LCNF.LetDecl .impure) : Prop :=
  (∃ n, decl.value = .lit (.nat n) ∧ letValueKind decl = .ok .tobject) ∨
    ∃ name xs, decl.value = .fap name xs

def Priced : LCNF.Code .impure → Prop
  | .let decl tail => LiteralOrCall decl ∧ Priced tail
  | .return _ => True
  | _ => False

theorem directAdvance
    (aligned : Focus spec impl (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve physical)
    (supported : ∀ facts, ReuseBudgetedDirectSupported ctx facts decl)
    (paid : directLetAllocationCost decl ≤ reserve)
    (made : SourceLetResult ctx rt env decl after val)
    (step : executeStep impl (sourceCodeState ctx rt env (.let decl tail)) = .next s) :
    ∃ n last,
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) n physical last ∧
      Focus spec impl s tail (reserve - directLetAllocationCost decl) last ∧
      last.store.host.externals = physical.store.host.externals ∧
      (LiteralOrCall decl → last.store.host.runtime.heap.heapCursor =
        physical.store.host.runtime.heap.heapCursor + directLetAllocationCost decl) := by
  obtain ⟨entry,initial,entryW,facts,st,ls,tape,w,active,rooted⟩ := aligned
  have admissible := supported facts
  have rel := active.core.core
  obtain ⟨valueCode,prefixCode,rest,slot,compiled,adapted,found,continued,splitCode⟩ :=
    CodeAdaptedWithSuffix.let_eq rel.focus.adapted
  obtain ⟨store,locals,next,more,simulation,external,_,_,transports,_,preserved⟩ :=
    (spec.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseBudgetedDirect_pureExternalOwnership_entryRelativeCache
      impl) admissible paid
        ⟨rel.resources.current.1.1, ReuseCapacityCodeEntryTransports.refl rt st w⟩ made
        compiled adapted found
  have invariant := rel.resources.current.transports.afterLegacyFrame preserved
  have flat := spec.reuseCapacityDirectTargetFlat_reuseBudgetedDirect
    (resultIndex := slot) admissible compiled adapted
  let resumed := {locals with values := ls.values}
  have scope : ConcreteStructuredResourceScope ctx sym fn impl entry initial entryW more
      (reserve - directLetAllocationCost decl) after (bind env decl.fvarId val) store resumed next :=
    ⟨invariant.withValues ls.values,
      ClosureAllocationsAbiAligned.ofPersistent rel.resources.current.2
        transports.closureAllocationsPersistent⟩
  obtain ⟨src,last,advance,path,code,_,sourceFrames,targetFrames⟩ :=
    rel.focus.advance_flatLet (externals := impl) splitCode continued flat simulation scope.frameAligned
  have eq := ExecResult.next.inj (advance.symm.trans step)
  subst s
  have core : ConcreteStructuredCodeCoreRel program ctx sym fn impl [] entry initial entryW
      spec.sourceResultKind none more (reserve - directLetAllocationCost decl) after
      (bind env decl.fvarId val) tail store resumed rest next src last :=
    ⟨code,by rw [sourceFrames,targetFrames]; exact ⟨scope,rel.resources.suspended⟩⟩
  have built := active.core.letSuccessor (ReuseBudgetedDirectSupported.resultCompiledForValidation admissible) core
  have done := active.withSuccessor built sourceFrames targetFrames
  refine ⟨_,_,path,focus done (rooted.reindex sourceFrames targetFrames done.agrees
    done.frames.validation),?_⟩
  rw [code.targetStoreEq,rel.focus.targetStoreEq]
  refine ⟨external,?_⟩
  rintro (⟨n,op,kind⟩|⟨name,xs,op⟩)
  · obtain ⟨k,_,known,written,_⟩ := active.core.validation.letContinuation
      (ReuseBudgetedDirectSupported.resultCompiledForValidation admissible)
    have effective := supportedLetDeclKind?_effectiveLetValueKind known
    simp [effectiveLetValueKind,kind,op,Bind.bind,Except.bind,Pure.pure,Except.pure] at effective
    subst k
    exact literalCursor spec (.intro n op kind written) rel.focus.frameAligned
      rel.resources.current.budgetedPureExternal.1.2 paid compiled adapted found simulation
  · exact (admissible.value_ne_fap name xs op).elim

end FirBlueprint.Targets.Rooted
