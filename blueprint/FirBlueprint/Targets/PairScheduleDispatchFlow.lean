import FirBlueprint.Targets.PairInvariant
import Fir.Wasm.Validate

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem checkInstructions_append
    (ctx : CheckContext) (stack? : Option OperandStack)
    (left right : List Instruction) :
    checkInstructions ctx stack? (left ++ right) = (do
      let first ← checkInstructions ctx stack? left
      let tail ← checkInstructions ctx first.fallthrough right
      return { fallthrough := tail.fallthrough, branches := first.branches ++ tail.branches }) := by
  induction left generalizing stack? with
  | nil =>
    simp only [List.nil_append, checkInstructions_nil, Bind.bind, Except.bind,
      Pure.pure, Except.pure, List.nil_append]
    cases checkInstructions ctx stack? right <;> rfl
  | cons inst rest ih =>
    simp only [List.cons_append, checkInstructions_cons, Bind.bind, Except.bind]
    cases h1 : checkInstruction ctx stack? inst with
    | error err => rfl
    | ok first =>
      dsimp only
      rw [ih first.fallthrough]
      simp only [Bind.bind, Except.bind]
      cases h2 : checkInstructions ctx first.fallthrough rest with
      | error err => rfl
      | ok mid =>
        dsimp only
        simp only [Pure.pure, Except.pure]
        cases h3 : checkInstructions ctx mid.fallthrough right with
        | error err => rfl
        | ok tail =>
          simp [List.append_assoc]

private theorem checkInstructions_cons_ok
    {ctx : CheckContext} {stack? next? final? : Option OperandStack}
    {inst : Instruction} {rest : List Instruction}
    (h1 : checkInstruction ctx stack? inst = .ok { fallthrough := next? })
    (h2 : checkInstructions ctx next? rest = .ok { fallthrough := final? }) :
    checkInstructions ctx stack? (inst :: rest) = .ok { fallthrough := final? } := by
  simp [checkInstructions_cons, h1, h2, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem popKinds_tobject (fn : Name) :
    popKinds fn [.tobject] [.tobject] = .ok [] := rfl

private theorem popKinds_tobject_pair (fn : Name) :
    popKinds fn [.tobject, .tobject] [.tobject, .tobject] = .ok [] := rfl

private theorem checkInstruction_localGet
    {ctx : CheckContext} {stack : OperandStack} {v : FVarId} {k : AbiKind}
    (hv : ctx.localKind? v = some k) :
    checkInstruction ctx (some stack) (.localGet v) =
      .ok { fallthrough := some (stack ++ [k]) } := by
  simp [checkInstruction, hv, Pure.pure, Except.pure]

private theorem checkInstruction_localSet
    {ctx : CheckContext} {stack rest : OperandStack} {v : FVarId} {k : AbiKind}
    (hv : ctx.localKind? v = some k)
    (hpop : popKinds ctx.function.name stack [k] = .ok rest) :
    checkInstruction ctx (some stack) (.localSet v) =
      .ok { fallthrough := some rest } := by
  simp [checkInstruction, hv, hpop, Option.mapM, Functor.map, Except.map,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem checkInstruction_call
    {ctx : CheckContext} {stack rest : OperandStack} {target : CallTarget} {sig : Signature}
    (hsig : ctx.callSignature? target = some sig)
    (hpop : popKinds ctx.function.name stack sig.params.toList = .ok rest) :
    checkInstruction ctx (some stack) (.call target) =
      .ok { fallthrough := some (rest ++ sig.results.toList) } := by
  simp [checkInstruction, hsig, hpop, Option.mapM, Functor.map, Except.map,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem checkInstruction_ifElse_empty
    {ctx : CheckContext} {thenBody elseBody : List Instruction}
    {elseFall : Option OperandStack}
    (hThen : checkInstructions ctx (some []) thenBody = .ok { fallthrough := some [] })
    (hElse : checkInstructions ctx (some []) elseBody = .ok { fallthrough := elseFall })
    (hElseFall : elseFall = none ∨ elseFall = some []) :
    checkInstruction ctx (some [.uint32]) (.ifElse thenBody elseBody) =
      .ok { fallthrough := some [] } := by
  have hPop : popKinds ctx.function.name [.uint32] [.uint32] = .ok [] := rfl
  have hMerge : mergeFallthrough ctx.function.name (some []) elseFall = .ok (some []) := by
    rcases hElseFall with rfl | rfl <;>
      simp [mergeFallthrough, stackEquivalent, stackMatches, Pure.pure, Except.pure]
  simp [checkInstruction, hPop, hThen, hElse, hMerge,
    stackEquivalent, stackMatches, Option.mapM, Functor.map, Except.map,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem checkInstructions_underapplied_branch
    {ctx : CheckContext} {name : Name}
    (hp : ctx.localKind? p = some .tobject)
    (hr : ctx.localKind? r = some .tobject)
    (hPartial : ctx.callSignature? (.runtime (partialOp name)) =
      some (partialOp name).signature) :
    checkInstructions ctx (some [])
      [.localGet p, .call (.runtime (partialOp name)), .localSet r] =
      .ok { fallthrough := some [] } :=
  checkInstructions_cons_ok (checkInstruction_localGet hp) <|
  checkInstructions_cons_ok
    (checkInstruction_call hPartial (popKinds_tobject ctx.function.name)) <|
  checkInstructions_cons_ok
    (checkInstruction_localSet hr (popKinds_tobject ctx.function.name))
    (checkInstructions_nil ctx (some []))

private theorem checkInstructions_saturated_branch
    {ctx : CheckContext} {name : Name}
    (hc : ctx.localKind? c = some .tobject)
    (hp : ctx.localKind? p = some .tobject)
    (hr : ctx.localKind? r = some .tobject)
    (hField : ctx.callSignature? (.runtime (fieldOp name)) =
      some (fieldOp name).signature)
    (hDecl : ctx.callSignature? (.declaration name) =
      some { params := #[.tobject, .tobject], results := #[.tobject] }) :
    checkInstructions ctx (some [])
      [.localGet c, .call (.runtime (fieldOp name)), .localGet p,
       .call (.declaration name), .localSet r] =
      .ok { fallthrough := some [] } :=
  checkInstructions_cons_ok (checkInstruction_localGet hc) <|
  checkInstructions_cons_ok
    (checkInstruction_call hField (popKinds_tobject ctx.function.name)) <|
  checkInstructions_cons_ok (checkInstruction_localGet hp) <|
  checkInstructions_cons_ok
    (checkInstruction_call hDecl (popKinds_tobject_pair ctx.function.name)) <|
  checkInstructions_cons_ok
    (checkInstruction_localSet hr (popKinds_tobject ctx.function.name))
    (checkInstructions_nil ctx (some []))

private theorem checkInstructions_branches
    {ctx : CheckContext} {name : Name} {rest : List Instruction}
    {restFall : Option OperandStack}
    (hc : ctx.localKind? c = some .tobject)
    (hp : ctx.localKind? p = some .tobject)
    (hr : ctx.localKind? r = some .tobject)
    (hMatch0 : ctx.callSignature? (.runtime (.closureMatches name 2 0)) =
      some (RuntimeOp.closureMatches name 2 0).signature)
    (hMatch1 : ctx.callSignature? (.runtime (.closureMatches name 2 1)) =
      some (RuntimeOp.closureMatches name 2 1).signature)
    (hPartial : ctx.callSignature? (.runtime (partialOp name)) =
      some (partialOp name).signature)
    (hField : ctx.callSignature? (.runtime (fieldOp name)) =
      some (fieldOp name).signature)
    (hDecl : ctx.callSignature? (.declaration name) =
      some { params := #[.tobject, .tobject], results := #[.tobject] })
    (hRest : checkInstructions ctx (some []) rest = .ok { fallthrough := restFall })
    (hRestFall : restFall = none ∨ restFall = some []) :
    checkInstructions ctx (some []) (branches name rest) =
      .ok { fallthrough := some [] } := by
  have hUnder := checkInstructions_underapplied_branch hp hr hPartial
  have hSat := checkInstructions_saturated_branch hc hp hr hField hDecl
  have hInnerIf := checkInstruction_ifElse_empty hSat hRest hRestFall
  have hElse :
      checkInstructions ctx (some [])
        [.localGet c, .call (.runtime (.closureMatches name 2 1)),
         .ifElse
           [.localGet c, .call (.runtime (fieldOp name)), .localGet p,
            .call (.declaration name), .localSet r]
           rest] =
        .ok { fallthrough := some [] } :=
    checkInstructions_cons_ok (checkInstruction_localGet hc) <|
    checkInstructions_cons_ok
      (checkInstruction_call hMatch1 (popKinds_tobject ctx.function.name)) <|
    checkInstructions_cons_ok hInnerIf
      (checkInstructions_nil ctx (some []))
  unfold branches
  exact
    checkInstructions_cons_ok (checkInstruction_localGet hc) <|
    checkInstructions_cons_ok
      (checkInstruction_call hMatch0 (popKinds_tobject ctx.function.name)) <|
    checkInstructions_cons_ok
      (checkInstruction_ifElse_empty hUnder hElse (Or.inr rfl))
      (checkInstructions_nil ctx (some []))

/-- Symbolic operand-stack flow check for `PairProgram.dispatch` under any
`CheckContext` providing `.tobject` locals `c, p, r` and the expected call
signatures for the closure operations and declarations `` `project `` and
`` `main ``. -/
theorem checkInstructions_dispatch
    {ctx : CheckContext}
    (hc : ctx.localKind? c = some .tobject)
    (hp : ctx.localKind? p = some .tobject)
    (hr : ctx.localKind? r = some .tobject)
    (hMatchProj0 : ctx.callSignature? (.runtime (.closureMatches `project 2 0)) =
      some (RuntimeOp.closureMatches `project 2 0).signature)
    (hMatchProj1 : ctx.callSignature? (.runtime (.closureMatches `project 2 1)) =
      some (RuntimeOp.closureMatches `project 2 1).signature)
    (hPartialProj : ctx.callSignature? (.runtime (partialOp `project)) =
      some (partialOp `project).signature)
    (hFieldProj : ctx.callSignature? (.runtime (fieldOp `project)) =
      some (fieldOp `project).signature)
    (hMatchMain0 : ctx.callSignature? (.runtime (.closureMatches `main 2 0)) =
      some (RuntimeOp.closureMatches `main 2 0).signature)
    (hMatchMain1 : ctx.callSignature? (.runtime (.closureMatches `main 2 1)) =
      some (RuntimeOp.closureMatches `main 2 1).signature)
    (hPartialMain : ctx.callSignature? (.runtime (partialOp `main)) =
      some (partialOp `main).signature)
    (hFieldMain : ctx.callSignature? (.runtime (fieldOp `main)) =
      some (fieldOp `main).signature)
    (hProj : ctx.callSignature? (.declaration `project) =
      some { params := #[.tobject, .tobject], results := #[.tobject] })
    (hMain : ctx.callSignature? (.declaration `main) =
      some { params := #[.tobject, .tobject], results := #[.tobject] }) :
    checkInstructions ctx (some []) dispatch = .ok { fallthrough := some [.tobject] } := by
  have hUnreach :
      checkInstructions ctx (some []) [.unreachable] = .ok { fallthrough := none } :=
    checkInstructions_cons_ok (by simp [checkInstruction, Pure.pure, Except.pure])
      (checkInstructions_nil ctx none)
  have hMainBranches :
      checkInstructions ctx (some []) (branches `main [.unreachable]) =
        .ok { fallthrough := some [] } :=
    checkInstructions_branches hc hp hr
      hMatchMain0 hMatchMain1 hPartialMain hFieldMain hMain
      hUnreach (Or.inl rfl)
  have hProjBranches :
      checkInstructions ctx (some []) (branches `project (branches `main [.unreachable])) =
        .ok { fallthrough := some [] } :=
    checkInstructions_branches hc hp hr
      hMatchProj0 hMatchProj1 hPartialProj hFieldProj hProj
      hMainBranches (Or.inr rfl)
  rw [dispatch, checkInstructions_append, hProjBranches]
  simp only [Bind.bind, Except.bind]
  rw [checkInstructions_cons_ok (checkInstruction_localGet hr)
    (checkInstructions_nil ctx (some [.tobject]))]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
