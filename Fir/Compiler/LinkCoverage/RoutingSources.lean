import Fir.Compiler.LinkCoverage.SourceRefusal
import Fir.Compiler.LinkCoverage.ExtFallback

/-! # The binary linker carries source witnesses to the planning boundary -/

namespace Fir.Compiler.LinkCoverageGeneral.FirstFailure

open Lean Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Compiler.Contract
open Fir.Compiler.LinkCoverage Internal CoreCoverage

variable {p : ImpureProgram} {m out : Fir.Wasm.Module}

private def Body (p : ImpureProgram) (f : Function) :=
  ∀ op i, i ∈ f.body → HasRuntimeOpInstr op i → SourceOp p op

private def Bodies (p : ImpureProgram) (m : Fir.Wasm.Module) :=
  ∀ f ∈ m.functions, Body p f

private theorem fromBodies (src : Bodies p m) :
    ∀ op ∈ collectRuntimeOps m.functions, SourceOp p op := by
  intro op mem
  obtain ⟨fn,hf,i,hi,hit⟩ :=
    ((collectRuntimeOps_nodup_and_mem m.functions).2 op).mp (Array.mem_toList_iff.mpr mem)
  exact src fn (Array.mem_toList_iff.mp hf) op i hi hit

private theorem validBodies (src : Sources p m) (valid : validateModule m = .ok ()) :
    Bodies p m := by
  have facts := (moduleShapeFacts_iff m).mp (ecValidateModuleParts valid).1
  have cover := (runtimeOperationsValid_iff _ _ _ _).mp facts.rtOpsCover
  intro f hf op i hi hit
  apply src.ops op
  apply cover.1 op
  apply Array.mem_toList_iff.mp
  exact ((collectRuntimeOps_nodup_and_mem m.functions).2 op).mpr
    ⟨f, Array.mem_toList_iff.mpr hf, i, hi, hit⟩

open Lean Elab Command in
run_cmd do
  let ns ← getCurrNamespace
  for (mod, decl, name) in [
      (`Fir.Wasm.Emit.ResidentPanicReport, `Fir.Wasm.Emit.ResidentPanicReport.installPanic_facts,
        `installedPanic),
      (`Fir.Wasm.Emit.ResidentPanicReport, `Fir.Wasm.Emit.ResidentPanicReport.buildPanicFunction_facts,
        `builtPanic),
      (`Fir.Compiler.LinkCoverage.ExtFallback,
        `Fir.Compiler.LinkCoverageGeneral.PanicCoverage.collectRuntimeOpsFrom_nodup_and_mem,
        `collectedFrom)] do
    modifyEnv fun e => addAlias e (ns ++ name) (mkPrivateNameCore mod decl)

/-- Panic aliases and their trapping stubs add no size-bearing operation.
Declared cache slots from the input remain in the initial operation table. -/
private theorem panicSources (src : Sources p m) (valid : validateModule m = .ok ())
    (run : rprInstallPanic m = .ok out) : Sources p out := by
  obtain ⟨_,_,_,_,_,dispatch,desc,added,_,ops,fns⟩ := installedPanic run
  refine ⟨?_,by rw [dispatch]; exact src.dispatch,by rw [desc]; exact src.descriptors,
    by rw [desc]; exact src.captures⟩
  rcases ops with same | appended
  · rw [same]; exact src.ops
  intro op mem
  rw [appended] at mem
  have facts := (moduleShapeFacts_iff m).mp (ecValidateModuleParts valid).1
  have nd := ImportFacts.operations_nodup m facts
  rcases ((collectedFrom _ nd added).2 op).mp (Array.mem_toList_iff.mpr mem) with
    old | ⟨f,hf,i,hi,hit⟩
  · exact src.ops _ (Array.mem_toList_iff.mp old)
  obtain ⟨imp,_,_,ok⟩ := fns f (Array.mem_toList_iff.mp hf)
  obtain ⟨name,_,_,_,_,body⟩ := builtPanic ok
  have report (name : Name) (dk mk : AbiKind) :
      Body p (ResidentPanicReport.panicFunctionFor name dk mk) := by
    intro op i hi hit
    simp only [ResidentPanicReport.panicFunctionFor, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [HasRuntimeOpInstr] at hit <;> subst op <;> trivial
  rcases body with ⟨rfl,_⟩ | ⟨dk,mk,rfl,_⟩ | ⟨rfl,_⟩
  · exact report `panicCore .tobject .object op i hi hit
  · exact report name dk mk op i hi hit
  · change i ∈ [Instruction.unreachable] at hi
    simp only [List.mem_singleton] at hi
    subst i
    simp [HasRuntimeOpInstr] at hit

private theorem reportSources {desc : ResidentPanicReport.Descriptor} (src : Sources p m)
    (run : ResidentPanicReport.installFunctions {capacity := floorReportBytes} m = .ok (out,desc)) :
    Sources p out := by
  unfold ResidentPanicReport.installFunctions at run
  obtain ⟨_,check,run⟩ := bindSuccess run
  have valid : validateModule m = .ok () := by
    unfold rprValidateInput at check
    cases hv : validateModule m with
    | ok => rfl
    | error => rw [hv] at check; cases check
  split at run
  case isFalse => cases run
  obtain ⟨_,_,run⟩ := bindSuccess run
  obtain ⟨_,_,run⟩ := bindSuccess run
  obtain ⟨mid,hp,run⟩ := bindSuccess run
  obtain ⟨_,ho,run⟩ := bindSuccess run
  have same {a b : Fir.Wasm.Module} (h : rprValidateOutput a = .ok b) : b = a := by
    unfold rprValidateOutput at h
    cases he : validateModule a <;> rw [he] at h <;> cases h
    rfl
  rw [same ho] at run
  cases run
  have s := panicSources src valid hp
  exact ⟨s.ops,s.dispatch,s.descriptors,s.captures⟩

private theorem cached {idx : Nat} (hi : idx < m.functions.size)
    (src : Bodies p m) (name fresh : Name) (slot : Nat) (kind : AbiKind) :
    Bodies p { m with
      functions := (m.functions.set! idx {m.functions[idx]! with
        locals := #[]
        body := CachedExport.loadBody name slot kind fresh}).push {m.functions[idx]! with name := fresh} } := by
  intro f mem
  have old := src m.functions[idx]! (by rw [getElem!_pos m.functions idx hi]; exact Array.getElem_mem hi)
  rcases Array.mem_push.mp mem with left | rfl
  · simp only [Array.set!, Array.setIfInBounds, hi, ↓reduceDIte] at left
    obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp left
    rw [Array.getElem_set]
    split
    · intro op i hi hit
      simp only [CachedExport.loadBody, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp [HasRuntimeOpInstr] at hit
      subst op
      trivial
    exact src _ (Array.getElem_mem _)
  exact old


private theorem routedOne {nm : Name} (run : CachedExport.routeOne m nm = .ok out)
    (src : Sources p m) (b : Bodies p m) : Sources p out ∧ Bodies p out := by
  unfold CachedExport.routeOne at run
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at run
  cases hs : m.initializers.findIdx? (· == nm) with
  | none => rw [hs] at run; cases run; exact ⟨src,b⟩
  | some slot =>
    rw [hs] at run
    dsimp only at run
    cases hi : m.functions.findIdx? (·.name == nm) with
    | none => rw [hi] at run; cases run; exact ⟨src,b⟩
    | some idx =>
      rw [hi] at run
      dsimp only at run
      split at run
      case h_2 => cases run
      case h_1 =>
        rename_i kind hk
        have lt := (Array.findIdx?_eq_some_iff_getElem.mp hi).1
        split at run
        case isFalse => cases run
        split at run
        · split at run
          · cases run; exact ⟨src,b⟩
          · cases run
            exact ⟨⟨src.ops,src.dispatch,src.descriptors,src.captures⟩,cached lt b nm _ slot kind⟩
        · cases run
          exact ⟨⟨src.ops,src.dispatch,src.descriptors,src.captures⟩,cached lt b nm _ slot kind⟩

private theorem routed {es : Array Name} (src : Sources p m) (valid : validateModule m = .ok ())
    (run : CachedExport.route m es = .ok out) : Sources p out ∧ Bodies p out := by
  unfold CachedExport.route at run
  rw [← Array.foldlM_toList] at run
  have b := validBodies src valid
  clear valid
  generalize es.toList = xs at run
  induction xs generalizing m with
  | nil => cases run; exact ⟨src,b⟩
  | cons hd tl ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨next,h,ok⟩ := bindSuccess run
    obtain ⟨s',b'⟩ := routedOne h src b
    exact ih s' b' ok

private theorem refineBody (rws : Array ResidentCallSite.Rewrite) (f : Function) :
    (ResidentCallSite.refineFunctionLocals rws f).body = f.body := by
  have aux (n : Nat) (s : rcsRefinementState) :
      (rcsStateFn (ResidentCallSite.refineFunctionLocals.loop rws n s)).body =
        (rcsStateFn s).body := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      unfold ResidentCallSite.refineFunctionLocals.loop
      dsimp only
      split
      · rfl
      · rw [ih]; rfl
  exact aux _ (rcsRefinementStateMk f (rcsIntrinsicFacts (f.params.toList ++ f.locals.toList)))

private theorem refined (policy : ResidentLinker.Policy) (src : Sources p m) (b : Bodies p m) :
    Sources p (refinedInput policy m) := by
  unfold refinedInput
  dsimp only
  split
  · refine ⟨?_,src.dispatch,src.descriptors,src.captures⟩
    let rws := rlAvailableCallSiteRewrites policy.steps m
    let fs := (m.functions.map (ResidentCallSite.refineFunctionLocals rws)).map
      ResidentRelease.specializeCheckedDecrementFunction
    apply fromBodies (m := {m with functions := fs})
    intro f mem
    change f ∈ fs at mem
    obtain ⟨g,hg,rfl⟩ := Array.mem_map.mp mem
    obtain ⟨original,ho,rfl⟩ := Array.mem_map.mp hg
    unfold Body
    rw [ResidentRelease.specializeCheckedDecrementFunction_eq, refineBody]
    exact b original ho
  exact ⟨src.ops,src.dispatch,src.descriptors,src.captures⟩


private theorem linkSources {policy : ResidentLinker.Policy} {es : Array Name}
    {k : TargetSizeLimit} {n : Nat}
    (ready : Sources p m)
    (fail : FirstInLink policy m es k n) :
    ∃ src, Sources p src ∧ validateModule src = .ok () ∧
      FirstInPlan src.functions.size policy.steps.toList #[] src k n := by
  obtain ⟨_,valid,r,route,_,src,st,v,failed⟩ := fail
  obtain ⟨sr,br⟩ := routed ready valid route
  refine ⟨src,?_,v,failed⟩
  have s := refined policy sr br
  rcases ResidentLinker.sourceTailCalls_ok st with same | changed
  · rw [same]
    exact s
  rw [changed]
  exact ⟨s.ops,s.dispatch,s.descriptors,s.captures⟩

private theorem reportPlan {policy : ResidentLinker.Policy} {es : Array Name}
    {k : TargetSizeLimit} {n : Nat}
    (ready : Sources p m)
    (fail : FirstInReport m policy es k n) :
    ∃ src, Sources p src ∧ validateModule src = .ok () ∧
      FirstInPlan src.functions.size policy.steps.toList #[] src k n := by
  obtain ⟨⟨mid,desc⟩,installed,link⟩ := fail
  have sm := reportSources ready installed
  have plan := linkSources sm link
  exact plan

/-- The first failing plan starts from an input carrying only source operations
and source-bounded closure tables. This includes the optional panic installer,
cache export routing, checked decrement specialization and source tail calls. -/
theorem planSources {mod : Spec.Module} {entry : Name} {es : Array Name}
    {k : TargetSizeLimit} {n : Nat}
    (acc : Accepted mod entry) (sup : ValidatedProgram mod.program)
    (fail : FirstFailure mod.program es k n) :
    ∃ lowered src, lowerWithTailCalls mod.program = .ok lowered ∧ Sources mod.program src ∧
      validateModule src = .ok () ∧
      FirstInPlan src.functions.size
        (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare lowered)
          (es.map Symbol.binaryName)).steps.toList #[] src k n := by
  obtain ⟨low,tail,failed⟩ := fail
  have hit := reportPlan (preparedSources acc sup tail) failed
  refine ⟨low,?_⟩
  exact hit.imp fun src h => ⟨tail,h⟩

end Fir.Compiler.LinkCoverageGeneral.FirstFailure
