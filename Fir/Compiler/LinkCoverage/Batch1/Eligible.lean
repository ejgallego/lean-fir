import Fir.Compiler.LinkCoverage.Batch1.State
import Fir.Compiler.LinkCoverage.BuilderChecks

/-! # The operation domain before any resident size checks

A large operand may still be selected. The installer inspecting it decides
whether to proceed. No size test is required of a later installer.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Fir.Wasm Fir.Wasm.Emit

def EligibleOp (op : RuntimeOp) : Prop :=
  match op with
  | .literal (.nat _) _ | .literal (.str _) _ | .closureMatches .. | .closureProj ..
  | .partialApply .. => True
  | _ => CoreLinkableRuntimeOp op

def Eligible (m : Fir.Wasm.Module) : Prop :=
  ∀ op ∈ m.runtimeOperations, EligibleOp op

theorem CoreLinkableModule.eligible {m : Fir.Wasm.Module} (h : CoreLinkableModule m) :
    Eligible m := by
  intro op mem
  have old := h.1 op mem
  cases op with
  | literal v => cases v <;> first | exact True.intro | exact old
  | _ => first | exact True.intro | exact old

def CheckedAt (m pm : Fir.Wasm.Module) (step : ResidentLinker.Step) : Prop :=
  CoreLinkableModule m ∨ FirstFailure.NoRefusal step pm

end Fir.Compiler.LinkCoverageGeneral
