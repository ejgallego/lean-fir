import FirBlueprint.Targets.NatAddValidationLocals
import FirBlueprint.Targets.NatAddValidationSignature

/-!
# Operand-stack obligations of the captured Nat-add body

These are equations for the production validator's stack primitives.
The mutually partial instruction checker is a separate proof interface.
-/

open Lean Lean.Compiler Fir.Wasm

set_option autoImplicit false

namespace FirBlueprint.Targets

/-- The actual checker lookups supply every operand consumed by the call,
result assignment and return. Their production stack checks leave no remainder.
This does not assert an equation for the opaque instruction traversal. -/
theorem natAddValidationStackOperands
    (context : CheckContext) (kind returnKind : AbiKind)
    (left : context.localKind? natAddLeftParameter.fvarId = some kind)
    (right : context.localKind? natAddRightParameter.fvarId = some kind)
    (result : context.localKind? natAddCall.fvarId = some kind)
    (called : context.callSignature? (.declaration ``Nat.add) =
      some { params := #[kind, kind], results := #[kind] })
    (returns : context.function.results = #[returnKind])
    (compatible : kind.leanCompatible returnKind = true) :
    match context.localKind? natAddLeftParameter.fvarId,
        context.localKind? natAddRightParameter.fvarId,
        context.localKind? natAddCall.fvarId,
        context.callSignature? (.declaration ``Nat.add) with
    | some leftKind, some rightKind, some resultKind, some signature =>
        popKinds context.function.name [leftKind, rightKind]
            signature.params.toList = .ok [] ∧
          popKinds context.function.name signature.results.toList
            [resultKind] = .ok [] ∧
          stackMatches [resultKind] context.function.results.toList = true
    | _, _, _, _ => False := by
  rw [left, right, result, called, returns]
  refine ⟨?_, ?_, ?_⟩
  · cases kind <;> rfl
  · cases kind <;> rfl
  · change stackMatches [kind] [returnKind] = true
    simpa only [stackMatches, List.length, List.zip, List.zipWith, List.all,
      beq_self_eq_true, Bool.true_and, Bool.and_true] using compatible

/-- The exact context installation used by production module validation,
including its local hash index and the module's shared call index. -/
def natAddValidatorContext (source : Fir.Wasm.Module)
    (function : Fir.Wasm.Function) : CheckContext :=
  let rows := function.params ++ function.locals
  { module := source
    function
    locals := rows.toList
    localIndex? := some <| rows.foldl
      (init := Std.HashMap.emptyWithCapacity rows.size)
      fun localIndex (fvarId, kind) => localIndex.insert fvarId.name kind
    index? := some source.checkIndex }

/-- The actual lowered function supplies its indexed locals, external call
signature and every operand-stack check for the six-instruction body.
The instruction traversal and whole-module validation remain separate. -/
theorem natAddGeneratedValidationStackOfCanonicalAbi
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)) :
    ∃ function returnKind,
      source.functions = #[function] ∧ function.body = natAddSymbolicBody ∧
      function.params = #[(natAddLeftParameter.fvarId, .tobject),
        (natAddRightParameter.fvarId, .tobject)] ∧
      function.locals = #[(natAddCall.fvarId, .tobject)] ∧
      function.results = #[returnKind] ∧
      let context := natAddValidatorContext source function
      context.localKind? natAddLeftParameter.fvarId = some .tobject ∧
      context.localKind? natAddRightParameter.fvarId = some .tobject ∧
      context.localKind? natAddCall.fvarId = some .tobject ∧
      context.callSignature? (.declaration ``Nat.add) =
        some { params := #[.tobject, .tobject], results := #[.tobject] } ∧
      popKinds context.function.name [.tobject, .tobject]
        [.tobject, .tobject] = .ok [] ∧
      popKinds context.function.name [.tobject] [.tobject] = .ok [] ∧
      stackMatches [.tobject] context.function.results.toList = true := by
  obtain ⟨function, returnKind, functions, params, locals, returns, compatible⟩ :=
    natAddValidatorLocalRowsOfCanonicalAbi lowered canonical
  obtain ⟨bodyFunction, imp, bodyFunctions, _, bodyEq, _⟩ :=
    natAddGeneratedModuleOfLowerSupported lowered
  have same := Array.singleton_inj.mp (functions.symm.trans bodyFunctions)
  have body : function.body = natAddSymbolicBody := by
    rw [same]
    exact bodyEq
  let context := natAddValidatorContext source function
  have indexed := natAddValidatorLocalIndexOfRows function params locals
  have left : context.localKind? natAddLeftParameter.fvarId = some .tobject :=
    indexed.1
  have right : context.localKind? natAddRightParameter.fvarId = some .tobject :=
    indexed.2.1
  have result : context.localKind? natAddCall.fvarId = some .tobject :=
    indexed.2.2
  have called : context.callSignature? (.declaration ``Nat.add) =
      some { params := #[.tobject, .tobject], results := #[.tobject] } :=
    natAddIndexedCallSignatureOfCanonicalAbi lowered canonical
  have operands := natAddValidationStackOperands context .tobject returnKind
    left right result called returns compatible
  rw [left, right, result, called] at operands
  exact ⟨function, returnKind, functions, body, params, locals, returns,
    left, right, result, called, operands⟩

end FirBlueprint.Targets
