import FirBlueprint.Targets.RootedExport
import FirBlueprint.Targets.AddressSpaceZero

/-! A source path of direct lets and pure external calls, ending in
a return. Costs are attached to the admissions that consume the budget.
A paid invocation needs no uniform safety law. If supplied, uniform
address safety forces the entire cost to vanish. -/

namespace FirBlueprint.Targets.Rooted

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Correctness FirTalos.Concrete

variable {program : Fir.LeanIR.ImpureProgram} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {impl : ExternalImpl}
  {I : MachineState → Prop} {s t : MachineState} {root : AbiKind}
  {w : RefinementWitness} {physical : StructuredWasmState Host}

open Lean Lean.Compiler

variable {ctx : Fir.Wasm.Context} {body code : LCNF.Code .impure} {fn : Fir.Wasm.Function}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {bytes reserve : Nat}

inductive Spine (ctx : Fir.Wasm.Context) (sym : Fir.Wasm.Module) (impl : ExternalImpl)
    (root : AbiKind) : MachineState → LCNF.Code .impure → MachineState → Nat → Prop where
  | ret {s t : MachineState} {id : FVarId}
      (admit : ∀ facts, ConcreteStructuredCodeStepAdmission ctx sym impl root facts
        s.runtime s.env 0 (.return id))
      (step : executeStep impl s = .next t) :
      Spine ctx sym impl root s (.return id) t 0
  | direct {s next t : MachineState} {decl : LCNF.LetDecl .impure}
      {tail : LCNF.Code .impure} {rest : Nat}
      (supported : ∀ facts, ReuseBudgetedDirectSupported ctx facts decl)
      (step : executeStep impl s = .next next)
      (continued : Spine ctx sym impl root next tail t rest) :
      Spine ctx sym impl root s (.let decl tail) t (directLetAllocationCost decl + rest)
  | external {s stage resume next t : MachineState} {decl : LCNF.LetDecl .impure}
      {tail : LCNF.Code .impure} {nextRuntime : RuntimeState} {value : Value} {price rest : Nat}
      (supported : PureExternalSupported ctx impl s.runtime s.env decl tail nextRuntime value price)
      (prepare : executeStep impl s = .next stage)
      (invoke : executeStep impl stage = .next resume)
      (restore : executeStep impl resume = .next next)
      (continued : Spine ctx sym impl root next tail t rest) :
      Spine ctx sym impl root s (.let decl tail) t (price + rest)

def Focus (spec : ConcreteSupportedFunction program ctx body sym fn target hosts)
    (impl : ExternalImpl) (s : MachineState) (code : LCNF.Code .impure) (reserve : Nat)
    (physical : StructuredWasmState Host) : Prop :=
  ∃ initial entryStore entryWitness facts st locals instructions witness,
    ∃ h : ConcreteStructuredValidatedCodeOutcome program ctx body sym fn target hosts spec impl []
      initial entryStore entryWitness spec.sourceResultKind none facts reserve s.runtime s.env
      code st locals instructions witness s physical,
      ConcreteStructuredValidationAgreesAtRoot spec.sourceResultKind h.agrees h.frames.validation

theorem focus {initial entryStore entryWitness facts st locals instructions rt env}
    (h : ConcreteStructuredValidatedCodeOutcome program ctx body sym fn target hosts spec impl []
      initial entryStore entryWitness spec.sourceResultKind none facts reserve rt env code
      st locals instructions w s physical)
    (rooted : ConcreteStructuredValidationAgreesAtRoot spec.sourceResultKind
      h.agrees h.frames.validation) :
    Focus spec impl s code reserve physical := by
  have r := h.core.core.focus.sourceRuntimeEq
  have e := h.core.core.focus.sourceEnvEq
  subst rt env
  exact ⟨_, _, _, _, _, _, _, _, h, rooted⟩

theorem Spine.follow (path : Spine ctx sym impl spec.sourceResultKind s code t bytes)
    (aligned : Focus spec impl s code reserve physical) (enough : bytes ≤ reserve ∨
      ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl) :
    ∃ count after witness, FinitePath (StructuredWasmStep target.wasmModule hosts.env)
      count physical after ∧
      ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program sym target hosts impl
        spec.sourceResultKind witness t after ∧
      (ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl → bytes = 0) := by
  induction path generalizing reserve physical with
  | ret admit step =>
    obtain ⟨_, _, _, facts, _, _, _, _, related, rooted⟩ := aligned
    obtain ⟨_, _, _, steps, next, nextRoot, _⟩ :=
      related.advance_returnPreciseAtRoot_of_step rfl rooted (admit facts) step
    exact ⟨_, _, _, steps, .returned next nextRoot, fun _ => rfl⟩
  | direct supported step _ ih =>
    obtain ⟨_, _, _, facts, _, _, _, _, related, rooted⟩ := aligned
    have free := fun law : ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl =>
      AddressSpace.cost_eq_zero law related.core.core step (.directLet (supported facts))
    obtain ⟨_, _, _, _, _, _, _, _, _, steps, _, next, nextRoot, _⟩ :=
      related.advance_directLetAtRoot_of_step rooted (supported facts)
        (enough.elim (fun h => by omega) (fun law => by rw [free law]; omega)) step
    obtain ⟨_, _, _, later, last, tailFree⟩ := ih (focus next nextRoot)
      (enough.imp_left (fun h => by omega))
    exact ⟨_, _, _, steps.trans later, last, fun law => by rw [free law, tailFree law]⟩
  | external supported prepare invoke restore _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, related, rooted⟩ := aligned
    have free := fun law : ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl =>
      AddressSpace.cost_eq_zero law related.core.core prepare (.pureExternal supported)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, first, ready, readyRoot, _⟩ :=
      related.advance_pureExternal_stageAtRoot rfl rooted supported
        (enough.elim (fun h => by omega) (fun law => by rw [free law]; omega)) prepare
    obtain ⟨_, _, _, _, second, _, bound, bindRoot⟩ :=
      ready.advance_bindAtRoot_of_step readyRoot invoke
    obtain ⟨_, _, third, next, nextRoot, _⟩ := bound.advance_codeAtRoot_of_step bindRoot restore
    obtain ⟨_, _, _, later, last, tailFree⟩ := ih (focus next nextRoot)
      (enough.imp_left (fun h => by omega))
    exact ⟨_, _, _, first.trans (second.trans (third.trans later)), last, fun law => by rw [free law, tailFree law]⟩

end FirBlueprint.Targets.Rooted
