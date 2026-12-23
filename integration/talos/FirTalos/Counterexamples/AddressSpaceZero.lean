import FirTalos.ConcreteResumableWasm

/-! The quantifiers in the uniform address-space assumption force zero
recorded cost, independently of the actual space left in the heap. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirTalos.Counterexamples.AddressSpaceZero

variable {p ctx sym fn impl labels er es ew result caller facts bytes rt env body st ls tape w
  before state after need target hosts}

/-- The current budget is local to the active frame. Weakening it does
not change either machine, the focus or the suspended callers. -/
theorem weaken
    (core : ConcreteStructuredCodeCoreRel p ctx sym fn impl labels er es ew result caller facts
      bytes rt env body st ls tape w before state) {less : Nat} (fits : less ≤ bytes) :
    ConcreteStructuredCodeCoreRel p ctx sym fn impl labels er es ew result caller facts
      less rt env body st ls tape w before state := by
  obtain ⟨focus, ⟨⟨⟨cache, transports⟩, abi⟩, suspended⟩⟩ := core
  exact ⟨focus, ⟨⟨⟨cache.withBudget (cache.budget.weaken fits), transports⟩, abi⟩, suspended⟩⟩

theorem cost_eq_zero
    (safety : ConcreteStructuredCurrentStepAddressSpaceSafety p sym target hosts impl)
    (core : ConcreteStructuredCodeCoreRel p ctx sym fn impl labels er es ew result caller facts
      bytes rt env body st ls tape w before state)
    (step : executeStep impl before = .next after)
    (admission : ConcreteStructuredCodeStepAdmission ctx sym impl result facts rt env need body) :
    need = 0 :=
  Nat.eq_zero_of_le_zero (safety.code (weaken core (Nat.zero_le bytes)) step admission)

/-- Testing the assumption only at zero slack suffices. -/
theorem safety_iff :
    ConcreteStructuredCurrentStepAddressSpaceSafety p sym target hosts impl ↔
      ∀ {ctx fn labels er es ew result caller facts rt env body st ls tape w before state after need},
        ConcreteStructuredCodeCoreRel p ctx sym fn impl labels er es ew result caller facts
          0 rt env body st ls tape w before state →
        executeStep impl before = .next after →
        ConcreteStructuredCodeStepAdmission ctx sym impl result facts rt env need body →
        need = 0 := by
  constructor
  · intro safety _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ core step admitted
    exact cost_eq_zero safety core step admitted
  · intro free
    constructor
    intro ctx fn labels er rt es st ew w result caller facts need bytes env body ls tape
      before after state core step admitted
    rw [free (weaken core (Nat.zero_le bytes)) step admitted]
    exact Nat.zero_le _

/-- A positive charge at one validated root suffices to refute the
uniform assumption, even when the supplied frame can pay the charge. -/
theorem impossible_at_entry {exportName} {args : List Wasm.Value}
    (spec : ConcreteSupportedExport p ctx body sym fn target hosts exportName)
    (cache : ctx.cachedDeclarations = cachedDeclarationNames p)
    (frame : ConcreteReuseCapacityCacheAbiFrame ctx sym fn impl facts bytes rt env st
      (spec.targetFunction.toLocals args.reverse) w)
    (step : executeStep impl (sourceCodeState ctx rt env body) = .next after)
    (admission : ConcreteStructuredCodeStepAdmission ctx sym impl spec.sourceResultKind facts rt env need body)
    (positive : 0 < need) :
    ¬ ConcreteStructuredCurrentStepAddressSpaceSafety p sym target hosts impl := by
  intro safety
  have core := (spec.validatedCodeRoot (parameters := args) cache frame).core.core
  exact (Nat.ne_of_gt positive) (cost_eq_zero safety core step admission)

end FirTalos.Counterexamples.AddressSpaceZero
