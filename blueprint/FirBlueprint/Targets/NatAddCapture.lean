import Fir.Compiler.LCNF.Reify
import FirBlueprint.Targets.NatAdd
import Lean.Elab.Command

/-!
# Actual parameterized Nat-add capture

The final impure artifact is captured from an ordinary binary source function,
then constructor-quoted and read back through the existing kernel-checked
reifier. This establishes structural capture provenance; it does not prove
correctness of Lean's compilation from the source function to final LCNF.
-/

open Lean Lean.Compiler Elab Command
open Fir.LeanIR.Impure

namespace FirBlueprint.Targets

/-- The source has two runtime natural arguments; neither operand is fixed. -/
def sourceNatAdd (left right : Nat) : Nat := left + right

run_cmd do
  let captured ← liftCoreM <| withoutModifyingEnv <|
    Fir.Compiler.Lcnf.compileEntry ``sourceNatAdd
  let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact
    `FirBlueprint.Targets.natAddProgram captured
  liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations
    `FirBlueprint.Targets.natAddProgram ``sourceNatAdd
    `FirBlueprint.Targets.natAddDeclaration
  liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations
    `FirBlueprint.Targets.natAddProgram ``Nat.add
    `FirBlueprint.Targets.natAddExternalDeclaration
  -- The generated definition's source is this capture invocation. Register
  -- its actual syntax range for Blueprint's source publication/navigation.
  addDeclarationRangesFromSyntax `FirBlueprint.Targets.natAddProgram (← getRef)

/-- Proof-only projections retain the generated binders. They are
noncomputable for the existing retained-projection codegen issue, as in the
UInt64 identity target; kernel reduction still checks all fields below. -/
noncomputable def natAddLeftParameter : LCNF.Param .impure :=
  natAddDeclaration.params[0]!

noncomputable def natAddRightParameter : LCNF.Param .impure :=
  natAddDeclaration.params[1]!

noncomputable def natAddExternalLeftParameter : LCNF.Param .impure :=
  natAddExternalDeclaration.params[0]!

noncomputable def natAddExternalRightParameter : LCNF.Param .impure :=
  natAddExternalDeclaration.params[1]!

noncomputable def natAddCall : LCNF.LetDecl .impure :=
  match natAddDeclaration.value with
  | .code (.let decl _) => decl
  | _ => default

/-- Exact closure and signatures of the checked capture. The source arguments
are mathematical naturals, while every retained impure signature uses `tobj`.
In particular, this theorem does not replace compiler classification by a
handwritten classifier. -/
theorem natAddCaptureSignatures :
    natAddProgram.decls = #[natAddDeclaration, natAddExternalDeclaration] ∧
    natAddDeclaration.name = ``sourceNatAdd ∧
    natAddExternalDeclaration.name = ``Nat.add ∧
    natAddDeclaration.params = #[natAddLeftParameter, natAddRightParameter] ∧
    natAddExternalDeclaration.params =
      #[natAddExternalLeftParameter, natAddExternalRightParameter] ∧
    natAddDeclaration.type = LCNF.ImpureType.tobject ∧
    natAddExternalDeclaration.type = LCNF.ImpureType.tobject ∧
    natAddLeftParameter.type = LCNF.ImpureType.tobject ∧
    natAddRightParameter.type = LCNF.ImpureType.tobject ∧
    natAddExternalLeftParameter.type = LCNF.ImpureType.tobject ∧
    natAddExternalRightParameter.type = LCNF.ImpureType.tobject := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Borrowing is inferred by the actual compiler from the ordinary source
definition. Neither the source nor the captured body was rewritten to obtain
it. Both declarations are safe, nonrecursive and monomorphic. -/
theorem natAddCaptureOwnership :
    natAddLeftParameter.borrow = true ∧
    natAddRightParameter.borrow = true ∧
    natAddExternalLeftParameter.borrow = true ∧
    natAddExternalRightParameter.borrow = true ∧
    natAddDeclaration.safe = true ∧
    natAddExternalDeclaration.safe = true ∧
    natAddDeclaration.recursive = false ∧
    natAddExternalDeclaration.recursive = false ∧
    natAddDeclaration.levelParams = [] ∧
    natAddExternalDeclaration.levelParams = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The complete body is one binary call and its return: there are no literal
bindings, increments, decrements, joins or hidden continuation instructions.
The external symbol and backend metadata are retained without abstraction. -/
theorem natAddCaptureBody :
    natAddDeclaration.value = .code (.let natAddCall (.return natAddCall.fvarId)) ∧
    natAddCall.value = .fap ``Nat.add
      #[.fvar natAddLeftParameter.fvarId, .fvar natAddRightParameter.fvarId] ∧
    natAddCall.type = LCNF.ImpureType.tobject ∧
    natAddExternalDeclaration.value =
      .extern { entries := [.standard `all "lean_nat_add"] } := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The captured source parameter binders are distinct, and the result binder
is fresh for both. No choice of arbitrary handwritten local names is needed. -/
theorem natAddCaptureDistinct :
    natAddRightParameter.fvarId.name ≠ natAddLeftParameter.fvarId.name ∧
    natAddCall.fvarId.name ≠ natAddLeftParameter.fvarId.name ∧
    natAddCall.fvarId.name ≠ natAddRightParameter.fvarId.name := by
  decide

/-- Named entry binds both actual arguments and enters the retained body in
one internal step. It retains the entire runtime, with no cache frame for this
nonnullary entry. The theorem accepts arbitrary semantic values; natural-value
decoding and a concrete backend entry relation are separate obligations. -/
theorem natAddNamedEntryStep
    (externals : ExternalImpl) (runtime : RuntimeState) (left right : Value) :
    executeStep externals
      (initialState natAddProgram natAddDeclaration.name #[left, right] runtime) =
      .next {
        program := natAddProgram
        control := .code (.let natAddCall (.return natAddCall.fvarId))
        env := bind (bind [] natAddLeftParameter.fvarId left)
          natAddRightParameter.fvarId right
        runtime } := by
  rfl

/-- Once parameters have been bound, the actual captured call stages exactly
the two input values and saves its return continuation. This step has not yet
called the external handler. No successful-handler assumption is hidden in it. -/
theorem natAddCapturedCallStage
    (externals : ExternalImpl) (runtime : RuntimeState) (left right : Value) :
    let state : MachineState := {
      program := natAddProgram
      control := .code (.let natAddCall (.return natAddCall.fvarId))
      env := bind (bind [] natAddLeftParameter.fvarId left)
        natAddRightParameter.fvarId right
      runtime }
    executeStep externals state = .next
      { pushBindFrame state natAddCall (.return natAddCall.fvarId) with
        control := .invokeName ``Nat.add #[left, right] } := by
  dsimp only
  apply natAddSourceStage externals _ natAddCall (.return natAddCall.fvarId)
    #[.fvar natAddLeftParameter.fvarId, .fvar natAddRightParameter.fvarId]
    #[left, right] rfl natAddCaptureBody.2.1
  simp [evalArgs, evalArg, Fir.LeanIR.Impure.bind, lookup, natAddCaptureDistinct.1,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map]

end FirBlueprint.Targets
