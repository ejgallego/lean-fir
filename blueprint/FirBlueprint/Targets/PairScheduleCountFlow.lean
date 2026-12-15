import FirBlueprint.Targets.PairInvariant
import Fir.Wasm.Validate

/-! Symbolic operand-stack validation for arbitrary reference-count schedules
emitted by `PairProgram.countCode`. Each step pushes local `c` of kind
`tobject` and consumes it via an `inc`/`dec` runtime call with zero results,
preserving any incoming fallthrough stack and transporting any tail check. -/

open Lean Fir.Wasm Fir.LeanIR.InterpreterExamples

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem checkInstructions_append
    (ctx : CheckContext) (stack? : Option OperandStack)
    (left right : List Instruction) :
    checkInstructions ctx stack? (left ++ right) = (do
      let first ← checkInstructions ctx stack? left
      let rest ← checkInstructions ctx first.fallthrough right
      return { fallthrough := rest.fallthrough, branches := first.branches ++ rest.branches }) := by
  induction left generalizing stack? with
  | nil =>
    simp only [List.nil_append, checkInstructions_nil, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
    cases checkInstructions ctx stack? right with
    | error _ => rfl
    | ok res =>
      cases res
      rfl
  | cons instr rest ih =>
    simp only [List.cons_append, checkInstructions_cons, ih, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
    cases checkInstruction ctx stack? instr with
    | error _ => rfl
    | ok first =>
      simp only []
      cases checkInstructions ctx first.fallthrough rest with
      | error _ => rfl
      | ok mid =>
        simp only []
        cases checkInstructions ctx mid.fallthrough right with
        | error _ => rfl
        | ok tail =>
          simp [List.append_assoc]

private theorem popKinds_append_tobject (fn : Name) (stack : OperandStack) :
    popKinds fn (stack ++ [.tobject]) [.tobject] = .ok stack := by
  have hMatch : stackMatches [.tobject] [.tobject] = true := rfl
  simp [popKinds, hMatch, Pure.pure, Except.pure]

private theorem checkInstructions_countStep
    {ctx : CheckContext} {stack? : Option OperandStack} {inc : Bool} {n : Nat}
    (localC : ctx.localKind? c = some .tobject)
    (callSig :
      ctx.callSignature? (.runtime (if inc then .inc n true else .dec n true none)) =
        some (if inc then RuntimeOp.inc n true else .dec n true none).signature) :
    checkInstructions ctx stack?
      [.localGet c, .call (.runtime (if inc then .inc n true else .dec n true none))] =
      .ok { fallthrough := stack? } := by
  have hSig :
      (if inc then RuntimeOp.inc n true else .dec n true none).signature =
        { params := #[.tobject], results := #[] } := by
    cases inc <;> rfl
  have hGet :
      checkInstruction ctx stack? (.localGet c) =
        .ok { fallthrough := stack?.map (· ++ [.tobject]) } := by
    simp [checkInstruction, localC, Pure.pure, Except.pure]
  have hCall :
      checkInstruction ctx (stack?.map (· ++ [.tobject]))
        (.call (.runtime (if inc then .inc n true else .dec n true none))) =
        .ok { fallthrough := stack? } := by
    cases stack? with
    | none =>
      simp [checkInstruction, callSig, hSig, Option.mapM, Pure.pure, Except.pure,
        Bind.bind, Except.bind]
    | some stack =>
      simp [checkInstruction, callSig, hSig, Option.mapM, popKinds_append_tobject,
        Functor.map, Except.map, Pure.pure, Except.pure, Bind.bind, Except.bind]
  simp [checkInstructions_cons, checkInstructions_nil, hGet, hCall,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Checking `countCode steps` preserves any incoming fallthrough operand stack
and introduces no escaping branches, provided local `c` has kind `tobject` and
each step's `inc`/`dec` runtime call resolves to its true signature. -/
theorem checkInstructions_countCode_stack
    {ctx : CheckContext} {stack? : Option OperandStack} {steps : List (Bool × Nat)}
    (localC : ctx.localKind? c = some .tobject)
    (callSigs : ∀ inc n, (inc, n) ∈ steps →
      ctx.callSignature? (.runtime (if inc then .inc n true else .dec n true none)) =
        some (if inc then RuntimeOp.inc n true else .dec n true none).signature) :
    checkInstructions ctx stack? (countCode steps) = .ok { fallthrough := stack? } := by
  induction steps with
  | nil =>
    exact checkInstructions_nil ctx stack?
  | cons step rest ih =>
    rcases step with ⟨inc, n⟩
    have hHead :
        checkInstructions ctx stack?
          [.localGet c, .call (.runtime (if inc then .inc n true else .dec n true none))] =
          .ok { fallthrough := stack? } :=
      checkInstructions_countStep localC (callSigs inc n (List.mem_cons_self ..))
    have hTail : checkInstructions ctx stack? (countCode rest) = .ok { fallthrough := stack? } :=
      ih fun inc' n' hMem => callSigs inc' n' (List.mem_cons_of_mem _ hMem)
    change checkInstructions ctx stack?
      ([.localGet c, .call (.runtime (if inc then .inc n true else .dec n true none))] ++
        countCode rest) = .ok { fallthrough := stack? }
    rw [checkInstructions_append, hHead]
    simp [hTail, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Checking `countCode steps` from an empty reachable operand stack succeeds
with `{ fallthrough := some [] }` (and no branches). -/
theorem checkInstructions_countCode
    {ctx : CheckContext} {steps : List (Bool × Nat)}
    (localC : ctx.localKind? c = some .tobject)
    (callSigs : ∀ inc n, (inc, n) ∈ steps →
      ctx.callSignature? (.runtime (if inc then .inc n true else .dec n true none)) =
        some (if inc then RuntimeOp.inc n true else .dec n true none).signature) :
    checkInstructions ctx (some []) (countCode steps) = .ok { fallthrough := some [] } :=
  checkInstructions_countCode_stack localC callSigs

/-- Prepending `countCode steps` leaves the result of checking any instruction
tail unchanged from any incoming fallthrough stack. -/
theorem checkInstructions_countCode_append_eq
    {ctx : CheckContext} {stack? : Option OperandStack} {steps : List (Bool × Nat)}
    (tail : List Instruction)
    (localC : ctx.localKind? c = some .tobject)
    (callSigs : ∀ inc n, (inc, n) ∈ steps →
      ctx.callSignature? (.runtime (if inc then .inc n true else .dec n true none)) =
        some (if inc then RuntimeOp.inc n true else .dec n true none).signature) :
    checkInstructions ctx stack? (countCode steps ++ tail) =
      checkInstructions ctx stack? tail := by
  rw [checkInstructions_append, checkInstructions_countCode_stack localC callSigs]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, List.nil_append]
  cases checkInstructions ctx stack? tail with
  | error _ => rfl
  | ok res =>
    cases res
    rfl

/-- Any successful tail check from `some []` transports unchanged across a
leading `countCode steps` prefix. -/
theorem checkInstructions_countCode_append
    {ctx : CheckContext} {steps : List (Bool × Nat)}
    {tail : List Instruction} {res : Flow}
    (localC : ctx.localKind? c = some .tobject)
    (callSigs : ∀ inc n, (inc, n) ∈ steps →
      ctx.callSignature? (.runtime (if inc then .inc n true else .dec n true none)) =
        some (if inc then RuntimeOp.inc n true else .dec n true none).signature)
    (tailOk : checkInstructions ctx (some []) tail = .ok res) :
    checkInstructions ctx (some []) (countCode steps ++ tail) = .ok res := by
  rw [checkInstructions_countCode_append_eq tail localC callSigs, tailOk]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
