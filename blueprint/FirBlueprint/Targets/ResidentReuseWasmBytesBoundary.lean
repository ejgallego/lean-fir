import FirBlueprint.Targets.ReuseFragmentTrackedPreservation
import Fir.Wasm.Emit.ResidentLinker

/-! The production resident-link boundary for capacity-tracked constructor reuse. -/
namespace FirBlueprint.Targets.ResidentReuseWasmBytesBoundary

open Fir.Wasm Fir.Wasm.Emit
open ReuseFragment.Examples (trackedPairProgram trackedPairEntry)

open private checkPostconditions from Fir.Wasm.Emit.ResidentLinker

/-- Production admission has enough allocation-capacity evidence for the
tracked pair swap. -/
theorem trackedPairAccepted : validateSupported trackedPairProgram = .ok () :=
  (ReuseFragment.trackedReuseStaticAdmission
    ReuseFragment.Examples.trackedPairSource.1 ReuseFragment.Examples.trackedPairSource.2).2.2.2.2

/-- A valid resident image with remaining imports fails the zero-import check. -/
theorem closedPolicyRejectsRetainedImports (policy : ResidentLinker.Policy) (m : Fir.Wasm.Module)
    (valid : validateModule m = .ok ())
    (memory : m.memory = some ResidentRuntime.residentMemory)
    (closed : policy.requireZeroImports = true)
    (imports : m.imports.isEmpty = false) :
    checkPostconditions policy m =
      .error (.manifest s!"resident linker left {m.imports.size} function import(s)") := by
  have memoryMatches :
      (some ResidentRuntime.residentMemory != some ResidentRuntime.residentMemory) = false := rfl
  simp [checkPostconditions, valid, memory, memoryMatches, closed, imports,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

-- Run production lowering and the full link policy, including export pruning.
-- Disable the closure checks on the second run to identify the retained imports.
#guard match lowerSupported trackedPairProgram with
  | .error _ => false
  | .ok symbolic =>
    let policy := ResidentLinker.closedApplicationAvailablePolicy symbolic #[trackedPairEntry]
    let rejected := match ResidentLinker.linkModule policy symbolic with
      | .error (.manifest msg) => msg == "resident linker left 2 function import(s)"
      | _ => false
    let diagnostic := ResidentLinker.linkModule
      { policy with requireZeroImports := false, requireNoRuntimeOperations := false } symbolic
    match diagnostic with
    | .error _ => false
    | .ok linked => rejected &&
      linked.imports.map (fun i => (i.moduleName, i.itemName)) ==
        #[("fir", "reset_0"), ("fir", "reuse_1")]

end FirBlueprint.Targets.ResidentReuseWasmBytesBoundary
