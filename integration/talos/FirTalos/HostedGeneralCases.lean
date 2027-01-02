module

public import FirTalos.HostedGeneralColdCall
public import FirTalos.HostedGeneralCacheReturn

/-!
# General step with concrete internal calls, lazy entry, and cache returns

The ONLY remaining open semantic input is a named external call (`externalCall`).
The unmodified lowerer supplies internal functions, both cache entry paths use
the slot image of the reached instance, and all four `GeneralFrameV2` return
shapes (`erasedBind`, `cacheTop`, `cacheBind`, `cacheNested`) are discharged
directly over `{reuse : FirTalos.Concrete.Hosting}`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

/-- Build the open-step record from its remaining semantic cases. Direct-call fallback
uses the state’s own declaration lowering and the accepted path’s named-argument evidence. -/
noncomputable def generalFrameV2_openStepObligations
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureTargets? : Option (Array Name)}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (hValid : validateModule art.symbolic = .ok ())
    (tablesEq : tables = .ofModule art.symbolic)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (closures : ClosureSteps mod entry art tables hosts services oracle tgt (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
      budgetGuard input init am0 initial reuse)
    (externalCall : ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt
        (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        budgetGuard input init am0 initial reuse)
      (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
      (calleeDecl : Spec.Decl) (attr : ExternAttrData),
      st.body = .let d tail → d.value = .fap callee args → args.isEmpty = false →
      mod.program.findDecl? callee = some calleeDecl → calleeDecl.value = .extern attr →
      Nonempty (GeneralStepOutcome st))
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    OpenStepObligations mod entry art tables hosts services oracle tgt
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
      budgetGuard input init am0 initial reuse := by
  have hChecked : Spec.checkModule .bits32 mod = true := accepted.start.1
  refine {
    customFrameMono := fun h hExt => GeneralFrameV2.mono h hExt
    internalFunc? := internalFuncOfLower hChecked hLower hValid
    cachedCall := generalFrameV2_coldCall hLower hValid accepted admissible entryArgs owned
    externalCall := externalCall
    closureStep := closures
    internalCallFallback := ?_
    customFrameReturn := ?_ }
  · intro st d callee args tail calleeDecl calleeBody hMem hCode hBody hVal hNonempty hFind hFall
    have hAlign : ∀ tDecl ky,
        ImpureType.ofExpr? d.type = some tDecl →
        findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some ky →
        (tDecl = .erased ↔ ky = .erased) := by
      intro tDecl ky hT hKy
      exact callerLetErasedAlign_of_lowerDecl hChecked st.declMem st.declCode st.lowered
        (hBody ▸ st.bodySub) hVal hT hKy
    have hSrcAt := st.sourceAt
    rw [hBody] at hSrcAt
    have hProducer : Spec.RC.KeptProducer mod st.sc d true :=
      checked_representation accepted entryArgs owned admissible hSrcAt
    simp only [Spec.RC.KeptProducer, hVal] at hProducer
    exact internalCallFallback_obligation accepted hChecked hLower hValid
      (generalFrameV2_pushesErasedBind mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
      st d callee args tail calleeDecl calleeBody hMem hCode hBody hVal hNonempty hFind hAlign
      (fun i p a hP hA hEr => named_erased_argument hProducer.1 hFind hP hA hEr) hFall
  · intro st x hBody hFrame hReturn
    by_cases hData : ErasedBindFrameData mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        st.sFrames st.restWasm st.am st.retKind
    · have hRetEr : st.retKind = .erased := by
        generalize hS : st.sFrames = sf at hData ⊢
        generalize hW : st.restWasm = wf at hData ⊢
        generalize hA : st.am = am at hData ⊢
        generalize hR : st.retKind = rk at hData ⊢
        cases hData
        rfl
      have hResultsEr : st.fn.results = #[.erased] := by
        rw [st.results (st.return_not_void hBody), hRetEr]
      have hResEr : st.resTy = .erased :=
        sourceErased_of_loweredErasedResult st.declCode st.declTy st.lowered hResultsEr
      have hValErased : ∀ v, st.sc.get x = .ok v → v = .erased := by
        intro v hGet
        obtain ⟨v', hGet', hMatches⟩ := hReturn
        have hEq : v = v' := Except.ok.inj (hGet.symm.trans hGet')
        subst v'
        rw [hResEr] at hMatches
        cases v with
        | erased => rfl
        | object ref =>
            cases ref with
            | heap loc =>
                simp only [Spec.Value.matchesType] at hMatches
                have hFalseObj : (ImpureType.erased == ImpureType.object) = false := rfl
                have hFalseTObj : (ImpureType.erased == ImpureType.tobject) = false := rfl
                simp [hFalseObj, hFalseTObj] at hMatches
            | tagged payload bound =>
                simp only [Spec.Value.matchesType] at hMatches
                have hFalseTag : (ImpureType.erased == ImpureType.tagged) = false := rfl
                have hFalseObj : (ImpureType.erased == ImpureType.tobject) = false := rfl
                simp [hFalseTag, hFalseObj] at hMatches
        | scalar value =>
            simp only [Spec.Value.matchesType] at hMatches
            have hFalse : (ImpureType.erased == ImpureType.scalar value.type) = false := by
              cases value.type <;> rfl
            simp [hFalse] at hMatches
      exact erasedBind_return_obligation
        (CustomFrame := GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        (fun h hExt => GeneralFrameV2.mono h hExt) (st := st) hBody hResEr hData hValErased
    · exact generalFrameV2_cacheFrame_return resolved tablesEq accepted entryArgs owned admissible
        st x hBody hFrame hData hReturn

/-- The frame proof consumes the general one-step theorem directly after filling the internal
fallback, erased-bind return, lazy entry, and all three cache-frame return cases (`cacheTop`,
`cacheBind`, `cacheNested`). ONLY `externalCall` remains as an open semantic input! -/
theorem generalFrameV2_general_step
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureTargets? : Option (Array Name)}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (hValid : validateModule art.symbolic = .ok ())
    (tablesEq : tables = .ofModule art.symbolic)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (closures : ClosureSteps mod entry art tables hosts services oracle tgt (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
      budgetGuard input init am0 initial reuse)
    (externalCall : ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt
        (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        budgetGuard input init am0 initial reuse)
      (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
      (calleeDecl : Spec.Decl) (attr : ExternAttrData),
      st.body = .let d tail → d.value = .fap callee args → args.isEmpty = false →
      mod.program.findDecl? callee = some calleeDecl → calleeDecl.value = .extern attr →
      Nonempty (GeneralStepOutcome st))
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
      budgetGuard input init am0 initial reuse)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    Nonempty (GeneralStepOutcome st) := by
  have hOpen := generalFrameV2_openStepObligations hLower hValid tablesEq accepted admissible resolved
    entryArgs owned closures externalCall
  exact general_step art accepted admissible resolved entryArgs owned hOpen st

end FirTalos.HostedSteps
