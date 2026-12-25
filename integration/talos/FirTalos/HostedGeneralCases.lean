import FirTalos.HostedGeneralColdCall

/-!
# General step with concrete internal calls and lazy entry

The remaining inputs are a named external call and a return through
a cache frame. The unmodified lowerer supplies the internal functions,
and both cache entry paths use the slot image of the reached instance.
-/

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
    {initial : StructuredWasmState Host} {reuse : Bool}
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (hValid : validateModule art.symbolic = .ok ())
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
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
    (cacheFrameReturn : ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt
        (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        budgetGuard input init am0 initial reuse)
      (x : FVarId),
      st.body = .return x →
      GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        st.sFrames st.restWasm st.am st.retKind →
      ¬ ErasedBindFrameData mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        st.sFrames st.restWasm st.am st.retKind →
      (∃ v, st.sc.get x = .ok v ∧ v.matchesType st.resTy = true) →
      Nonempty (GeneralStepOutcome st)) :
    OpenStepObligations mod entry art tables hosts services oracle tgt
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
      budgetGuard input init am0 initial reuse := by
  have hChecked : Spec.checkModule .bits32 mod = true := (accepted_start accepted).1
  refine {
    customFrameMono := fun h hExt => GeneralFrameV2.mono h hExt
    internalFunc? := internalFuncOfLower hChecked hLower hValid
    cachedCall := generalFrameV2_coldCall hLower hValid accepted admissible entryArgs owned
    externalCall := externalCall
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
    have hProducer : Spec.RC.KeptProducer mod st.sc d :=
      checked_representation accepted entryArgs owned admissible hSrcAt
    simp only [Spec.RC.KeptProducer, hVal] at hProducer
    exact internalCallFallback_obligation hChecked hLower hValid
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
      have hResultsEr : st.fn.results = #[.erased] := by rw [st.results, hRetEr]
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
    · exact cacheFrameReturn st x hBody hFrame hData hReturn

/-- The frame proof consumes the general one-step theorem directly after filling the internal
fallback, erased-bind return and lazy entry cases. Only externals and cache-frame returns
remain as semantic inputs. -/
theorem generalFrameV2_general_step
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureTargets? : Option (Array Name)}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : Bool}
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (hValid : validateModule art.symbolic = .ok ())
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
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
    (cacheFrameReturn : ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt
        (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        budgetGuard input init am0 initial reuse)
      (x : FVarId),
      st.body = .return x →
      GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        st.sFrames st.restWasm st.am st.retKind →
      ¬ ErasedBindFrameData mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        st.sFrames st.restWasm st.am st.retKind →
      (∃ v, st.sc.get x = .ok v ∧ v.matchesType st.resTy = true) →
      Nonempty (GeneralStepOutcome st))
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
      budgetGuard input init am0 initial reuse) :
    Nonempty (GeneralStepOutcome st) := by
  have hOpen := generalFrameV2_openStepObligations hLower hValid accepted admissible entryArgs owned
    externalCall cacheFrameReturn
  exact general_step art accepted admissible resolved entryArgs owned hOpen st

end FirTalos.HostedSteps
