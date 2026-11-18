import Fir.Wasm.Validate

/-!
Sourced proof interfaces for Blueprint's straight-line symbolic-validator
statement. Lean generates the production branch equations lazily and without
source ranges. These descriptive theorems make their complete statements
linkable, preserving lookup failures, stack errors and unreachable behavior.
-/

open Lean Fir.Wasm

namespace FirBlueprint.Targets

/-- A local read resolves its identifier even when fallthrough is unreachable. -/
theorem symbolicValidatorLocalGet (context : CheckContext)
    (stack? : Option OperandStack) (fvarId : FVarId) :
    checkInstruction context stack? (.localGet fvarId) =
      match context.localKind? fvarId with
      | none => .error (.unknownLocal context.function.name fvarId)
      | some kind => .ok { fallthrough := stack?.map (fun stack => stack ++ [kind]) } := by
  simp only [checkInstruction]
  cases context.localKind? fvarId <;> rfl

/-- A local write resolves its identifier first, then pops the required kind
from a present stack. Missing-local and pop errors propagate unchanged. -/
theorem symbolicValidatorLocalSet (context : CheckContext)
    (stack? : Option OperandStack) (fvarId : FVarId) :
    checkInstruction context stack? (.localSet fvarId) =
      match context.localKind? fvarId with
      | none => .error (.unknownLocal context.function.name fvarId)
      | some kind => do
          let remaining? ← stack?.mapM fun stack =>
            popKinds context.function.name stack [kind]
          return { fallthrough := remaining? } := by
  simp only [checkInstruction]
  cases context.localKind? fvarId <;> rfl

/-- A call resolves its target even when unreachable. On a present stack it
pops the parameters and appends the results; lookup and pop errors are retained. -/
theorem symbolicValidatorCall (context : CheckContext)
    (stack? : Option OperandStack) (target : CallTarget) :
    checkInstruction context stack? (.call target) =
      match context.callSignature? target with
      | none => .error (.unknownCallTarget context.function.name)
      | some signature => do
          let remaining? ← stack?.mapM fun stack => do
            let remaining ← popKinds context.function.name stack signature.params.toList
            return remaining ++ signature.results.toList
          return { fallthrough := remaining? } := by
  simp only [checkInstruction]
  cases context.callSignature? target <;> rfl

/-- Return checks the entire reachable stack against the result row and ends
fallthrough. An unreachable return succeeds without a stack comparison. -/
theorem symbolicValidatorReturn (context : CheckContext)
    (stack? : Option OperandStack) :
    checkInstruction context stack? .ret =
      match stack? with
      | none => .ok { fallthrough := none }
      | some actual =>
          if stackMatches actual context.function.results.toList then
            .ok { fallthrough := none }
          else
            .error (.stackMismatch context.function.name context.function.results.toList actual) := by
  cases stack? <;> simp only [checkInstruction] <;> rfl

/-- None of the four straight-line instruction forms introduces a label. -/
theorem symbolicValidatorLabelFreeInstructions (fvarId : FVarId) (target : CallTarget) :
    collectLabelsInstruction (.localGet fvarId) = [] ∧
      collectLabelsInstruction (.localSet fvarId) = [] ∧
      collectLabelsInstruction (.call target) = [] ∧
      collectLabelsInstruction .ret = [] := by
  simp only [collectLabelsInstruction, and_self]

end FirBlueprint.Targets
