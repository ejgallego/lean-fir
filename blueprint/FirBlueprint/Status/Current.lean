import FirBlueprint.Status.Extract
import FirTalos.Binary.JointCheck
import FirTalos.Binary.JointCorrect
import Fir.Compiler.InventoryProbes

/-!
# The state of the FIR proof

`current` is computed when this module is built, from the statement of `goal_of_gaps` and from the
table `All.entry`. It is rebuilt when either of them changes.
-/

set_option autoImplicit false
namespace FirBlueprint.Status
open Lean Meta Elab Fir.LeanIR Fir.Compiler.InventoryProbes FirTalos.Linking.Joint

/-- The strategy count of each open premise. The build fails if Lean has other premises. -/
def premiseCounts : List (Name × String) := [
  (`closed.outside, "count-3-hypotheses"),
  (`closed.externals, "count-3-hypotheses"),
  (`covers, "count-covers")]

/-- Check one helper at the signature that Lean's own pipeline gives it. -/
def coverage (name : Name) : CoreM Coverage := do
  let some sig ← Compiler.LCNF.getImpureSignature? name | return .noSignature
  let mod := Spec.Module.ofProgram (singleCall sig) fun _ => { publicIO := false }
  return if (Check.covers? mod name).isSome then .covered else .notFound

def compute : MetaM Snapshot := do
  let theoremName := ``goal_of_gaps
  let (goal, premises) ← openPremises theoremName ``Gaps
    [`Fir.Compiler.Contract, `Fir.Compiler.Primitives, `FirTalos.Binary.BinaryModel, `FirTalos.Linking.Joint]
  let premises ← ofExcept (categorize premiseCounts premises)
  let helpers ← inventory.mapM fun name => return { name, coverage := ← coverage name }
  return { theoremName, goal, premises, helpers }

local elab "compute_status%" : term => return toExpr (← compute)

def current : Snapshot := compute_status%

end FirBlueprint.Status
