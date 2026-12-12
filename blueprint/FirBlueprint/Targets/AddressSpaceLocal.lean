import FirBlueprint.Targets.AddressSpaceZero

/-! The address law accepts a local adaptation without requiring
that the code is a residual of the function's declaration. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.AddressSpace

theorem localCost {p ctx sym fn impl labels result facts bytes rt env body st ls tape w
    after need target hosts}
    (law : ConcreteStructuredCurrentStepAddressSpaceSafety p sym target hosts impl)
    (frame : ConcreteReuseCapacityCacheAbiFrame ctx sym fn impl facts bytes rt env st ls w)
    (adapted : CodeAdapted ctx sym fn labels body tape)
    (step : executeStep impl (sourceCodeState ctx rt env body) = .next after)
    (admission : ConcreteStructuredCodeStepAdmission ctx sym impl result facts rt env need body) :
    need = 0 := by
  let physical : StructuredWasmState Host := { store := st, control := .running ls tape }
  have core : ConcreteStructuredCodeCoreRel p ctx sym fn impl labels rt st w result none facts
      bytes rt env body st ls tape w (sourceCodeState ctx rt env body) physical :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨tape, [], adapted, (List.append_nil _).symm⟩,
      frame.cacheFrame.stateRelated.stateRelated, frame.cacheFrame.1.1.1.2.2.1⟩,
      ConcreteStructuredResourceStack.root (ConcreteStructuredResourceScope.root frame)⟩
  exact cost_eq_zero law core step admission

end FirBlueprint.Targets.AddressSpace
