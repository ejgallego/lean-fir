import FirBlueprint.Targets.ExternalSiteMeter
import FirBlueprint.Targets.TaggedCallsExport

/-! Decide an ordinary external at an arbitrary validated focus, including suspended callers. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

open private validationExternals from Fir.Validation.LCNF

variable {body : LCNF.Code .impure} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {labels : FirTalos.LabelContext} {initial rt : RuntimeState} {start st : Wasm.Store Host}
  {witness w : RefinementWitness} {expected : Option AbiKind} {facts : ReuseCapacityFacts}
  {reserve : Nat} {env : Env} {locals : Wasm.Locals} {tape : Wasm.Program}
  {physical : StructuredWasmState Host}

theorem currentRows
    (current : ConcreteStructuredValidatedCodeOutcome program ctx body sym fn target hosts spec
      impl labels initial start witness root expected facts reserve rt env (.let decl tail)
      st locals tape w s physical)
    (fap : decl.value = .fap name xs)
    (found : ctx.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false) :
    Nonempty (Rows ctx decl name xs callee) := by
  apply reconstruct (root := root) (tail := tail) _ fap found ext (by simp [nonempty])
  rw [spec.contextProgram]
  exact current.core.validation

theorem currentDecision
    (current : ConcreteStructuredValidatedCodeOutcome program ctx body sym fn target hosts spec
      impl labels initial start witness root expected facts reserve rt env (.let decl tail)
      st locals tape w s physical)
    (fap : decl.value = .fap name xs) (number : Numeric name)
    (found : ctx.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false) :
    (Advances validationExternals s ↔ (measure? s decl).isSome) ∧
    Decision ctx decl tail s (admission? ctx decl s) ∧
    ∀ cost, paid? ctx decl s = some cost ↔ Priced ctx decl validationExternals s cost := by
  obtain ⟨r⟩ := currentRows current fap found ext nonempty
  have focus := current.core.core.focus
  obtain ⟨staged,exactPrice⟩ := r.checked number focus.sourceProgramEq focus.sourceControlEq nonempty
  exact ⟨staged,exactPrice,r.paid_iff number focus.sourceProgramEq focus.sourceControlEq nonempty⟩

theorem currentNat
    (current : ConcreteStructuredValidatedCodeOutcome program ctx body sym fn target hosts spec
      impl labels initial start witness root expected facts reserve rt env (.let decl tail)
      st locals tape w s physical)
    (fap : decl.value = .fap ``Nat.add xs)
    (found : ctx.program.findDecl? ``Nat.add = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false)
    (run : ExecEvaluates validationExternals s obs) (returned : obs.outcome = .returned v) :
    NaturalSite ctx decl tail xs callee s ∧
    (ConcreteStructuredSourceAdmissionSafeAt ctx sym validationExternals root facts rt env s
      (.let decl tail) ↔ exactObject ctx decl = true) ∧
    ((∃ cost, ConcreteStructuredCodeStepAdmission ctx sym validationExternals root facts rt env cost
      (.let decl tail)) ↔ exactObject ctx decl = true) := by
  obtain ⟨r⟩ := currentRows current fap found ext nonempty
  have focus := current.core.core.focus
  have p := focus.sourceProgramEq
  have control := focus.sourceControlEq
  have advanced := (r.advances_iff p control nonempty).mpr (r.returning p control nonempty run returned)
  have iffOk := (r.natAdd_iff p control nonempty).trans (and_iff_right advanced)
  rw [← focus.sourceRuntimeEq, ← focus.sourceEnvEq, r.source_iff nonempty,← iffOk]
  refine ⟨r.natural p control nonempty advanced,Iff.rfl,?_⟩
  simp only [r.central_iff nonempty,Admitted]
  exact ⟨by rintro ⟨c,a,b,h⟩; exact ⟨a,b,c,h⟩,by rintro ⟨a,b,c,h⟩; exact ⟨c,a,b,h⟩⟩

theorem currentSigned {op : Signed.Op}
    (current : ConcreteStructuredValidatedCodeOutcome program ctx body sym fn target hosts spec
      impl labels initial start witness root expected facts reserve rt env (.let decl tail)
      st locals tape w s physical)
    (fap : decl.value = .fap op.name xs)
    (found : ctx.program.findDecl? op.name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false)
    (run : ExecEvaluates validationExternals s obs) (returned : obs.outcome = .returned v) :
    SignedSite ctx decl tail xs callee s op := by
  obtain ⟨r⟩ := currentRows current fap found ext nonempty
  have focus := current.core.core.focus
  have p := focus.sourceProgramEq
  have control := focus.sourceControlEq
  exact r.signed p control nonempty
    ((r.advances_iff p control nonempty).mpr (r.returning p control nonempty run returned))

end FirBlueprint.Targets.ExternalSite

/-! Every generated example distinguishes the two tests at the actual entry, on every input pair. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

open private validationExternals from Fir.Validation.LCNF

variable {body : LCNF.Code .impure} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {labels : FirTalos.LabelContext} {initial rt : RuntimeState} {start st : Wasm.Store Host}
  {witness w : RefinementWitness} {expected : Option AbiKind} {facts : ReuseCapacityFacts}
  {reserve : Nat} {env : Env} {locals : Wasm.Locals} {tape : Wasm.Program}
  {physical : StructuredWasmState Host}

theorem canonical
    (current : ConcreteStructuredValidatedCodeOutcome program ctx body sym fn target hosts spec
      impl labels initial start witness root expected facts reserve rt env (.let decl tail)
      st locals tape w s physical)
    (fap : decl.value = .fap name xs) (number : Numeric name)
    (found : ctx.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false)
    {params : Array AbiKind}
    (sig : ExternalTypes.signature {params := callee.params.map (·.type), result := callee.type} =
      .ok {params, results := #[.tobject]})
    (ok : params.toList.all wide = true)
    (run : ExecEvaluates validationExternals s obs) (returned : obs.outcome = .returned v) :
    ∃ price, paid? ctx decl s = some price ∧ Priced ctx decl validationExternals s price := by
  obtain ⟨r⟩ := currentRows current fap found ext nonempty
  have p := current.core.core.focus.sourceProgramEq
  have control := current.core.core.focus.sourceControlEq
  obtain ⟨_,result,dir⟩ := r.canonical sig ok
  have steps := (r.advances_iff p control nonempty).mpr (r.returning p control nonempty run returned)
  obtain ⟨answer,measured⟩ := Option.isSome_iff_exists.mp ((r.checked number p control nonempty).1.mp steps)
  have out : r.profile.result = .tobject := result
  have paid : paid? ctx decl s = some answer.shape.cost := by
    simp [paid?,measured,directionalObject,r.computed,dir,out]
  exact ⟨_,paid,(r.paid_iff number p control nonempty _).mp paid⟩

open TaggedCalls

theorem numeric (test : Test) : Numeric (symbol test) := by
  cases test with
  | plus => exact .inl rfl
  | cast => exact .inr ⟨.ofNat,rfl⟩
  | neg => exact .inr ⟨.neg,rfl⟩
  | add => exact .inr ⟨.add,rfl⟩
  | sub => exact .inr ⟨.sub,rfl⟩

theorem separation (test : Test) :
    ∃ sym target hosts ctx fn,
      lowerSupported (TaggedCalls.program test) = .ok sym ∧
      validateModule sym = .ok () ∧ FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∃ spec : Export test ctx sym fn target hosts,
        ∀ a b, a ≤ 4294967295 → b ≤ 4294967295 →
          let s := sourceCodeState ctx {} (inputs a b) (code test)
          Invocation spec a b ∧ admission? ctx (binder test) s = none ∧
          paid? ctx (binder test) s = some (price (answer test a b)) ∧
          ∀ root facts cost,
            ¬ ConcreteStructuredCodeStepAdmission ctx sym validationExternals root facts {}
              (inputs a b) cost (code test) := by
  obtain ⟨sym,target,hosts,ctx,fn,low,valid,ad,res,row,spec,same,root,localEq⟩ := compiled test
  refine ⟨_,_,_,_,_,low,valid,ad,res,spec,?_⟩
  intro a b ha hb s
  have run := invocation low ad res row spec same root localEq ha hb
  obtain ⟨_,_,_,_,_,_,_,_,ready,_⟩ := run.2.2
  have current := spec.validatedCodeRoot row.contextCaches ready.2
  have found : ctx.program.findDecl? (symbol test) = some (foreign test) := by
    rw [spec.contextProgram]
    cases test <;> rfl
  have fap : (binder test).value = .fap (symbol test) (args test) := rfl
  have nonempty : (args test).isEmpty = false := by cases test <;> rfl
  obtain ⟨_,checked,paid⟩ := currentDecision current fap (numeric test) found ⟨_,rfl⟩ nonempty
  obtain ⟨kind,_,validCall⟩ := response test {} ha hb
  obtain ⟨call,resultKind,resp,_⟩ := site spec.contextProgram localEq kind validCall
  have bad : ¬ Admitted ctx (binder test) (.return out) validationExternals s := by
    rintro ⟨_,_,_,proof⟩
    exact run.1 _ _ _ _ proof
  obtain ⟨r⟩ := currentRows current fap found ⟨_,rfl⟩ nonempty
  have no (root : AbiKind) (facts : ReuseCapacityFacts) (cost : Nat) :
      ¬ ConcreteStructuredCodeStepAdmission ctx sym validationExternals root facts {}
        (inputs a b) cost (code test) := by
    intro h
    obtain ⟨_,_,proof⟩ := (r.central_iff (s := s) nonempty).mp h
    exact bad ⟨_,_,_,proof⟩
  refine ⟨run,?_,(paid _).mpr ⟨_,_,call,_,resultKind.trans kind,resultKind,resp,
    (charge test ha hb).symm⟩,no⟩
  cases eq : admission? ctx (binder test) s with
  | none => rfl
  | some cost => exact (no .tobject [] cost ((checked sym .tobject []).2 cost |>.mpr eq)).elim

end FirBlueprint.Targets.ExternalSite
