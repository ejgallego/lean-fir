import FirBlueprint.Targets.SourceSafety
import FirBlueprint.Targets.UnifiedDirectInputs
import FirBlueprint.Targets.UnifiedExternalInputs

/-! A source-only safety condition for recovering unified executions.
Charge the whole primitive at the let that stages it. Internal calls pay
for their operations when the interpreter reaches their bodies. -/

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Targets.SourceSafety
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment

def LetCharge (s : MachineState) (decl : LCNF.LetDecl .impure) (cost : Nat) : Prop :=
  match decl.value with
  | .fap name args =>
      match s.program.findDecl? name with
      | none => False
      | some target =>
        match target.value with
        | .code _ => cost = 0
        | .extern _ => ∀ values, evalArgs s.env args = .ok values →
            ExternalInputs s.runtime name values cost
  | _ => DirectCharge s decl cost

/-- Only three kinds of safety premise go beyond ordinary successful
execution: box representation, primitive input domains, and RC headroom.
All allocation charges are determined on the source side. -/
def LocalCharge (s : MachineState) (cost : Nat) : Prop :=
  match s.control with
  | .code (.let decl _) => LetCharge s decl cost
  | .code (.inc id amount _ _ _) =>
      cost = 0 ∧ ∀ location cell, lookup s.env id = some (.object (.heap location)) →
        findCell? s.runtime.heap location = some cell → cell.rc + amount < UInt32.size
  | _ => cost = 0

/-- No termination hypothesis. Check the first `fuel` inspections or stop
checking at the first terminal inspection, even when it reports a fault. -/
def SafeInvocation (fuel reserve : Nat) (program : ImpureProgram) (entry : Name)
    (args : Array Value) (runtime : RuntimeState) : Prop :=
  SafeThrough validationExternals LocalCharge fuel (initialState program entry args runtime) reserve

end FirBlueprint.Targets.UnifiedFragment
