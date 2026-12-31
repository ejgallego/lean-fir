module

public import FirTalos.Adapter
public import Fir.Wasm.Validate
public import Batteries.Tactic.OpenPrivate
import all Fir.Wasm.Validate

/-!
# Transport of an adapted evaluator

A renamed evaluator keeps its instructions and terminal suffix. Only
calls actually emitted by the original body require an index and
signature agreement. Failed validation can mention the function name
in diagnostics, so the proof compares the successful flows.
-/

@[expose] public section

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm
open private representativeKind from Fir.Wasm.Validate
open Fir.Wasm (checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical)

-- Several branch proofs deliberately share a simp set across constructors;
-- the unused-argument linter reports the alternatives omitted by each branch.
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 3000000 in
mutual

private theorem instructions_transport
    {m n : Fir.Wasm.Module} {f : Fir.Wasm.Function} (name : Lean.Name)
    (calls : ∀ t i, FirTalos.callIndex? m t = some i →
      FirTalos.callIndex? n t = some i ∧ m.callSignature? t = n.callSignature? t)
    (labels : FirTalos.LabelContext) (body : List Fir.Wasm.Instruction)
    {code : List Wasm.Instruction}
    (ok : FirTalos.instructions m f labels body = .ok code) :
    FirTalos.instructions n {f with name := name} labels body = .ok code := by
  cases body with
  | nil =>
      rw [FirTalos.instructions] at ok ⊢
      simpa using ok
  | cons head tail =>
      cases hHead : FirTalos.instruction m f labels head with
      | error error =>
          rw [FirTalos.instructions] at ok ⊢
          simp [hHead, Bind.bind, Except.bind, Functor.map, Except.map] at ok
      | ok translated =>
          cases hTail : FirTalos.instructions m f labels tail with
          | error error =>
              rw [FirTalos.instructions] at ok ⊢
              simp [hHead, hTail, Bind.bind, Except.bind, Functor.map, Except.map,
                Pure.pure, Except.pure] at ok
          | ok translatedTail =>
              have headTransport := instruction_transport name calls labels head hHead
              have tailTransport := instructions_transport name calls labels tail hTail
              rw [FirTalos.instructions] at ok ⊢
              have outputEq : translated :: translatedTail = code := by
                simpa [hHead, hTail, Bind.bind, Except.bind,
                  Pure.pure, Except.pure] using ok
              have outputEq' : code = translated :: translatedTail := outputEq.symm
              subst code
              simp [headTransport, tailTransport, Bind.bind, Except.bind,
                Functor.map, Except.map, Pure.pure, Except.pure]
termination_by sizeOf body

private theorem instruction_transport
    {m n : Fir.Wasm.Module} {f : Fir.Wasm.Function} (name : Lean.Name)
    (calls : ∀ t i, FirTalos.callIndex? m t = some i →
      FirTalos.callIndex? n t = some i ∧ m.callSignature? t = n.callSignature? t)
    (labels : FirTalos.LabelContext) (source : Fir.Wasm.Instruction)
    {target : Wasm.Instruction}
    (ok : FirTalos.instruction m f labels source = .ok target) :
    FirTalos.instruction n {f with name := name} labels source = .ok target := by
  cases source
  all_goals try (simpa [FirTalos.instruction, Bind.bind, Except.bind,
    Pure.pure, Except.pure] using ok)
  case call callTarget =>
      rw [FirTalos.instruction] at ok ⊢
      cases index : FirTalos.callIndex? m callTarget with
      | none =>
          simp [index, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
      | some i =>
          have sameIndex := (calls callTarget i index).1
          have targetEq : target = .call i := by
            simpa [index, Bind.bind, Except.bind, Pure.pure, Except.pure] using ok.symm
          subst target
          simp [sameIndex, Bind.bind, Except.bind,
            Pure.pure, Except.pure]
  case block label body =>
      rw [FirTalos.instruction] at ok ⊢
      cases nested : FirTalos.instructions m f (some label :: labels) body with
      | error error =>
          simp [nested, Bind.bind, Except.bind, Functor.map, Except.map] at ok
      | ok code =>
          have nestedTransport := instructions_transport name calls
            (some label :: labels) body nested
          have targetEq : target = .block 0 0 code := by
            simpa [nested, Bind.bind, Except.bind, Functor.map, Except.map,
              Pure.pure, Except.pure] using ok.symm
          subst target
          simp [nestedTransport, Bind.bind, Except.bind,
            Functor.map, Except.map, Pure.pure, Except.pure]
  case loop label body =>
      rw [FirTalos.instruction] at ok ⊢
      cases nested : FirTalos.instructions m f (some label :: labels) body with
      | error error =>
          simp [nested, Bind.bind, Except.bind, Functor.map, Except.map] at ok
      | ok code =>
          have nestedTransport := instructions_transport name calls
            (some label :: labels) body nested
          have targetEq : target = .loop 0 0 code := by
            simpa [nested, Bind.bind, Except.bind, Functor.map, Except.map,
              Pure.pure, Except.pure] using ok.symm
          subst target
          simp [nestedTransport, Bind.bind, Except.bind,
            Functor.map, Except.map, Pure.pure, Except.pure]
  case ifElse thenBody elseBody =>
      rw [FirTalos.instruction] at ok ⊢
      cases thenResult : FirTalos.instructions m f (none :: labels) thenBody with
      | error error =>
          simp [thenResult, Bind.bind, Except.bind, Functor.map, Except.map] at ok
      | ok thenCode =>
          cases elseResult : FirTalos.instructions m f (none :: labels) elseBody with
          | error error =>
              simp [thenResult, elseResult, Bind.bind, Except.bind,
                Functor.map, Except.map] at ok
          | ok elseCode =>
              have thenTransport := instructions_transport name calls
                (none :: labels) thenBody thenResult
              have elseTransport := instructions_transport name calls
                (none :: labels) elseBody elseResult
              have targetEq : target = .iff 0 0 thenCode elseCode := by
                simpa [thenResult, elseResult, Bind.bind, Except.bind,
                  Functor.map, Except.map, Pure.pure, Except.pure] using ok.symm
              subst target
              simp [thenTransport, elseTransport, Bind.bind,
                Except.bind, Functor.map, Except.map, Pure.pure, Except.pure]
  termination_by sizeOf source

end

private structure CheckAgreement (m : Fir.Wasm.Module)
    (left right : Fir.Wasm.CheckContext) : Prop where
  memory : left.module.memory = right.module.memory
  globals : left.globalKinds = right.globalKinds
  locals : ∀ id, left.localKind? id = right.localKind? id
  calls : ∀ target i, FirTalos.callIndex? m target = some i →
    left.callSignature? target = right.callSignature? target
  results : left.function.results = right.function.results
  labels : left.labels = right.labels

private theorem CheckAgreement.enter {m : Fir.Wasm.Module}
    {left right : Fir.Wasm.CheckContext} (same : CheckAgreement m left right)
    (label : Fir.Wasm.LabelTarget) :
    CheckAgreement m {left with labels := label :: left.labels}
      {right with labels := label :: right.labels} where
  memory := same.memory
  globals := same.globals
  locals := same.locals
  calls := same.calls
  results := same.results
  labels := by rw [same.labels]

private theorem exceptToOption_bind {ε α β : Type}
    (first : Except ε α) (next : α → Except ε β) :
    (first >>= next).toOption = first.toOption.bind fun value => (next value).toOption := by
  cases first <;> rfl

private theorem exceptToOption_throw {ε α : Type} (error : ε) :
    (throw error : Except ε α).toOption = none := rfl

private theorem exceptToOption_map {ε α β : Type} (map : α → β)
    (value : Except ε α) : (map <$> value).toOption = value.toOption.map map := by
  cases value <;> rfl

private theorem optionMapM_toOption_congr {ε α β : Type}
    (input : Option α) (left right : α → Except ε β)
    (same : ∀ value, (left value).toOption = (right value).toOption) :
    (input.mapM left).toOption = (input.mapM right).toOption := by
  cases input with
  | none => rfl
  | some value =>
      change (some <$> left value).toOption = (some <$> right value).toOption
      rw [exceptToOption_map, exceptToOption_map, same value]

private theorem exceptToOption_bind_congr {ε α β : Type}
    {left right : Except ε α} {f g : α → Except ε β}
    (head : left.toOption = right.toOption)
    (tail : ∀ value, (f value).toOption = (g value).toOption) :
    (left >>= f).toOption = (right >>= g).toOption := by
  cases left with
  | error leftError =>
      cases right with
      | error _ => rfl
      | ok _ => cases head
  | ok leftValue =>
      cases right with
      | error _ => cases head
      | ok rightValue =>
          have valueEq : leftValue = rightValue := by
            exact Option.some.inj head
          cases valueEq
          exact tail leftValue

private def blockFinish (functionName : Lean.Name) (label : FVarId)
    (stack? : Option Fir.Wasm.OperandStack) (flow : Fir.Wasm.Flow) :
    Except Fir.Wasm.SymbolicError Fir.Wasm.Flow := do
  let caught := flow.branches.any (·.name == label.name)
  let branches := flow.branches.filter (·.name != label.name)
  let normal ←
    match stack?, flow.fallthrough with
    | some expected, some actual =>
        if Fir.Wasm.stackEquivalent actual expected then pure true
        else throw (.stackMismatch functionName expected actual)
    | none, some actual => throw (.stackMismatch functionName [] actual)
    | _, none => pure false
  let fallthrough := if normal || caught then stack? else none
  return { fallthrough, branches }

private theorem blockFinish_toOption_eq (leftName rightName : Lean.Name)
    (label : FVarId) (stack? : Option Fir.Wasm.OperandStack)
    (flow : Fir.Wasm.Flow) :
    (blockFinish leftName label stack? flow).toOption =
      (blockFinish rightName label stack? flow).toOption := by
  cases flow with
  | mk fallthrough branches =>
      cases stack? with
      | none => cases fallthrough <;>
          simp [blockFinish, exceptToOption_bind, exceptToOption_throw,
            exceptToOption_map]
      | some expected =>
          cases fallthrough with
          | none => simp [blockFinish, exceptToOption_bind, exceptToOption_throw]
          | some actual =>
              by_cases compatible : Fir.Wasm.stackEquivalent actual expected = true
              · simp [blockFinish, compatible, exceptToOption_bind,
                  exceptToOption_throw, exceptToOption_map]
              · simp [blockFinish, compatible, exceptToOption_bind,
                  exceptToOption_throw, exceptToOption_map]

private def loopFinish (functionName : Lean.Name) (label : FVarId)
    (stack? : Option Fir.Wasm.OperandStack) (flow : Fir.Wasm.Flow) :
    Except Fir.Wasm.SymbolicError Fir.Wasm.Flow := do
  let branches := flow.branches.filter (·.name != label.name)
  let normal ←
    match stack?, flow.fallthrough with
    | some expected, some actual =>
        if Fir.Wasm.stackEquivalent actual expected then pure true
        else throw (.stackMismatch functionName expected actual)
    | none, some actual => throw (.stackMismatch functionName [] actual)
    | _, none => pure false
  let fallthrough := if normal then stack? else none
  return { fallthrough, branches }

private theorem loopFinish_toOption_eq (leftName rightName : Lean.Name)
    (label : FVarId) (stack? : Option Fir.Wasm.OperandStack)
    (flow : Fir.Wasm.Flow) :
    (loopFinish leftName label stack? flow).toOption =
      (loopFinish rightName label stack? flow).toOption := by
  cases flow with
  | mk fallthrough branches =>
      cases stack? with
      | none => cases fallthrough <;>
          simp [loopFinish, exceptToOption_bind, exceptToOption_throw,
            exceptToOption_map]
      | some expected =>
          cases fallthrough with
          | none => simp [loopFinish, exceptToOption_bind, exceptToOption_throw]
          | some actual =>
              by_cases compatible : Fir.Wasm.stackEquivalent actual expected = true
              · simp [loopFinish, compatible, exceptToOption_bind,
                  exceptToOption_throw, exceptToOption_map]
              · simp [loopFinish, compatible, exceptToOption_bind,
                  exceptToOption_throw, exceptToOption_map]

private theorem checkInstruction_block_eq (context : Fir.Wasm.CheckContext)
    (label : FVarId) (body : List Fir.Wasm.Instruction)
    (stack? : Option Fir.Wasm.OperandStack) :
    Fir.Wasm.checkInstruction context stack? (.block label body) =
      (Fir.Wasm.checkInstructions
        {context with labels := ⟨label, stack?⟩ :: context.labels} stack? body) >>=
          blockFinish context.function.name label stack? := rfl

private theorem checkInstruction_loop_eq (context : Fir.Wasm.CheckContext)
    (label : FVarId) (body : List Fir.Wasm.Instruction)
    (stack? : Option Fir.Wasm.OperandStack) :
    Fir.Wasm.checkInstruction context stack? (.loop label body) =
      (Fir.Wasm.checkInstructions
        {context with labels := ⟨label, stack?⟩ :: context.labels} stack? body) >>=
          loopFinish context.function.name label stack? := rfl

private def ifElseAfterMerge (functionName : Lean.Name)
    (branchInput fallthrough : Option Fir.Wasm.OperandStack)
    (thenFlow elseFlow : Fir.Wasm.Flow) :
    Except Fir.Wasm.SymbolicError Fir.Wasm.Flow := do
  match branchInput, fallthrough with
  | some expected, some actual =>
      unless Fir.Wasm.stackEquivalent actual expected do
        throw (.stackMismatch functionName expected actual)
  | none, some actual => throw (.stackMismatch functionName [] actual)
  | _, none => pure ()
  return { fallthrough, branches := thenFlow.branches ++ elseFlow.branches }

private def ifElseFinish (functionName : Lean.Name)
    (branchInput : Option Fir.Wasm.OperandStack)
    (thenFlow elseFlow : Fir.Wasm.Flow) :
    Except Fir.Wasm.SymbolicError Fir.Wasm.Flow := do
  let fallthrough ← Fir.Wasm.mergeFallthrough functionName
    thenFlow.fallthrough elseFlow.fallthrough
  ifElseAfterMerge functionName branchInput fallthrough thenFlow elseFlow

private theorem mergeFallthrough_toOption_name_eq (leftName rightName : Lean.Name)
    (left right : Option Fir.Wasm.OperandStack) :
    (Fir.Wasm.mergeFallthrough leftName left right).toOption =
      (Fir.Wasm.mergeFallthrough rightName left right).toOption := by
  cases left with
  | none => cases right <;> rfl
  | some leftStack =>
      cases right with
      | none => rfl
      | some rightStack =>
          by_cases compatible : Fir.Wasm.stackEquivalent leftStack rightStack = true
          · simp [Fir.Wasm.mergeFallthrough, compatible,
              exceptToOption_bind, exceptToOption_throw, exceptToOption_map]
          · simp [Fir.Wasm.mergeFallthrough, compatible,
              exceptToOption_bind, exceptToOption_throw, exceptToOption_map]

private theorem ifElseAfterMerge_toOption_name_eq (leftName rightName : Lean.Name)
    (branchInput fallthrough : Option Fir.Wasm.OperandStack)
    (thenFlow elseFlow : Fir.Wasm.Flow) :
    (ifElseAfterMerge leftName branchInput fallthrough thenFlow elseFlow).toOption =
      (ifElseAfterMerge rightName branchInput fallthrough thenFlow elseFlow).toOption := by
  cases branchInput with
  | none =>
      cases fallthrough with
      | none => rfl
      | some actual => simp [ifElseAfterMerge, exceptToOption_map, exceptToOption_throw]
  | some expected =>
      cases fallthrough with
      | none => rfl
      | some actual =>
          by_cases compatible : Fir.Wasm.stackEquivalent actual expected = true
          · simp [ifElseAfterMerge, compatible,
              exceptToOption_map, exceptToOption_throw]
          · simp [ifElseAfterMerge, compatible,
              exceptToOption_map, exceptToOption_throw]

private theorem ifElseFinish_toOption_eq (leftName rightName : Lean.Name)
    (branchInput : Option Fir.Wasm.OperandStack) (thenFlow elseFlow : Fir.Wasm.Flow) :
    (ifElseFinish leftName branchInput thenFlow elseFlow).toOption =
      (ifElseFinish rightName branchInput thenFlow elseFlow).toOption := by
  apply exceptToOption_bind_congr
  · exact mergeFallthrough_toOption_name_eq leftName rightName
      thenFlow.fallthrough elseFlow.fallthrough
  · intro fallthrough
    exact ifElseAfterMerge_toOption_name_eq leftName rightName
      branchInput fallthrough thenFlow elseFlow

private theorem popKinds_toOption_name_eq (leftName rightName : Lean.Name)
    (stack expected : Fir.Wasm.OperandStack) :
    (Fir.Wasm.popKinds leftName stack expected).toOption =
      (Fir.Wasm.popKinds rightName stack expected).toOption := by
  by_cases short : stack.length < expected.length
  · simp [Fir.Wasm.popKinds, short, exceptToOption_bind, exceptToOption_throw]
  · by_cases hMatches : Fir.Wasm.stackMatches
        (stack.drop (stack.length - expected.length)) expected
    · simp [Fir.Wasm.popKinds, short, hMatches,
        exceptToOption_bind, exceptToOption_throw, exceptToOption_map]
    · simp [Fir.Wasm.popKinds, short, hMatches,
        exceptToOption_bind, exceptToOption_throw, exceptToOption_map]

private theorem popKindsMapM_toOption_name_eq (leftName rightName : Lean.Name)
    (stack? : Option Fir.Wasm.OperandStack) (expected : Fir.Wasm.OperandStack) :
    (stack?.mapM fun stack => Fir.Wasm.popKinds leftName stack expected).toOption =
      (stack?.mapM fun stack => Fir.Wasm.popKinds rightName stack expected).toOption := by
  cases stack? with
  | none => rfl
  | some stack =>
      change (some <$> Fir.Wasm.popKinds leftName stack expected).toOption =
        (some <$> Fir.Wasm.popKinds rightName stack expected).toOption
      rw [exceptToOption_map, exceptToOption_map,
        popKinds_toOption_name_eq leftName rightName stack expected]

private def popFlow (functionName : Lean.Name)
    (stack? : Option Fir.Wasm.OperandStack) (expected : Fir.Wasm.OperandStack) :
    Except Fir.Wasm.SymbolicError Fir.Wasm.Flow := do
  let stack? ← stack?.mapM fun stack => Fir.Wasm.popKinds functionName stack expected
  return { fallthrough := stack? }

private theorem popFlow_toOption_name_eq (leftName rightName : Lean.Name)
    (stack? : Option Fir.Wasm.OperandStack) (expected : Fir.Wasm.OperandStack) :
    (popFlow leftName stack? expected).toOption =
      (popFlow rightName stack? expected).toOption := by
  unfold popFlow
  apply exceptToOption_bind_congr
  · exact popKindsMapM_toOption_name_eq leftName rightName stack? expected
  · intro output
    rfl

private theorem branchInput_toOption_name_eq (leftName rightName : Lean.Name)
    (stack? : Option Fir.Wasm.OperandStack) :
    (stack?.mapM fun stack => Fir.Wasm.popKinds leftName stack [.uint32]).toOption =
      (stack?.mapM fun stack => Fir.Wasm.popKinds rightName stack [.uint32]).toOption := by
  cases stack? with
  | none => rfl
  | some stack =>
      change (some <$> Fir.Wasm.popKinds leftName stack [.uint32]).toOption =
        (some <$> Fir.Wasm.popKinds rightName stack [.uint32]).toOption
      rw [exceptToOption_map, exceptToOption_map,
        popKinds_toOption_name_eq leftName rightName stack [.uint32]]

private def callResultFlow (_signature : Fir.Wasm.Signature)
    (value : Fir.Wasm.OperandStack) : Fir.Wasm.Flow :=
  { fallthrough := some value, branches := [] }

private def callStackStep (functionName : Lean.Name)
    (signature : Fir.Wasm.Signature) (stack : Fir.Wasm.OperandStack) :
    Except Fir.Wasm.SymbolicError Fir.Wasm.OperandStack := do
  let remaining ← Fir.Wasm.popKinds functionName stack signature.params.toList
  return remaining ++ signature.results.toList

private def callFinish (functionName : Lean.Name)
    (stack? : Option Fir.Wasm.OperandStack)
    (signature? : Option Fir.Wasm.Signature) :
    Except Fir.Wasm.SymbolicError Fir.Wasm.Flow :=
  match signature? with
  | none => throw (.unknownCallTarget functionName)
  | some signature =>
      match stack? with
      | none => pure { fallthrough := none, branches := [] }
      | some stack => callResultFlow signature <$> callStackStep functionName signature stack

private theorem callFinish_toOption_name_eq (leftName rightName : Lean.Name)
    (stack? : Option Fir.Wasm.OperandStack)
    (signature? : Option Fir.Wasm.Signature) :
    (callFinish leftName stack? signature?).toOption =
      (callFinish rightName stack? signature?).toOption := by
  cases signature? with
  | none => simp [callFinish, exceptToOption_throw]
  | some signature =>
      cases stack? with
      | none => simp [callFinish]
      | some stack =>
          have stepEq : (callStackStep leftName signature stack).toOption =
              (callStackStep rightName signature stack).toOption := by
            unfold callStackStep
            apply exceptToOption_bind_congr
            · exact popKinds_toOption_name_eq leftName rightName stack signature.params.toList
            · intro value
              rfl
          simp only [callFinish, exceptToOption_map]
          rw [stepEq]

private theorem checkInstruction_call_eq (context : Fir.Wasm.CheckContext)
    (target : Fir.Wasm.CallTarget) (stack? : Option Fir.Wasm.OperandStack) :
    Fir.Wasm.checkInstruction context stack? (.call target) =
      callFinish context.function.name stack? (context.callSignature? target) := by
  cases signature : context.callSignature? target with
  | none => simp [Fir.Wasm.checkInstruction, callFinish, signature]
  | some signature =>
      cases stack? with
      | none => simp [Fir.Wasm.checkInstruction, callFinish, signature]
      | some stack =>
          simp [Fir.Wasm.checkInstruction, callFinish, callStackStep,
            callResultFlow, signature, Option.mapM]

private def brFinish (functionName : Lean.Name) (label : FVarId)
    (stack? : Option Fir.Wasm.OperandStack) (target : Fir.Wasm.LabelTarget) :
    Except Fir.Wasm.SymbolicError Fir.Wasm.Flow := do
  match stack?, target.stack? with
  | some actual, some expected =>
      unless Fir.Wasm.stackEquivalent actual expected do
        throw (.branchStackMismatch functionName label expected actual)
  | some actual, none => throw (.branchStackMismatch functionName label [] actual)
  | none, _ => pure ()
  return { fallthrough := none, branches := if stack?.isSome then [label] else [] }

private theorem brFinish_toOption_name_eq (leftName rightName : Lean.Name)
    (label : FVarId) (stack? : Option Fir.Wasm.OperandStack)
    (target : Fir.Wasm.LabelTarget) :
    (brFinish leftName label stack? target).toOption =
      (brFinish rightName label stack? target).toOption := by
  cases stack? with
  | none => rfl
  | some actual =>
      cases target with
      | mk _ targetStack =>
          cases targetStack with
          | none => simp [brFinish, exceptToOption_map, exceptToOption_throw]
          | some expected =>
              by_cases compatible : Fir.Wasm.stackEquivalent actual expected = true
              · simp [brFinish, compatible, exceptToOption_map, exceptToOption_throw]
              · simp [brFinish, compatible, exceptToOption_map, exceptToOption_throw]

private theorem checkInstruction_br_eq (context : Fir.Wasm.CheckContext)
    (label : FVarId) (stack? : Option Fir.Wasm.OperandStack) :
    Fir.Wasm.checkInstruction context stack? (.br label) =
      match context.findLabel? label with
      | none => throw (.unknownLabel context.function.name label)
      | some target => brFinish context.function.name label stack? target := by
  cases lookup : context.findLabel? label with
  | none => simp [Fir.Wasm.checkInstruction, lookup]
  | some target =>
      cases target with
      | mk _ targetStack =>
          cases stack? with
          | none => cases targetStack <;> simp [Fir.Wasm.checkInstruction, brFinish, lookup]
          | some actual =>
              cases targetStack with
              | none => simp [Fir.Wasm.checkInstruction, brFinish, lookup]
              | some expected =>
                  by_cases compatible : Fir.Wasm.stackEquivalent actual expected = true
                  · simp [Fir.Wasm.checkInstruction, brFinish, lookup, compatible]
                  · simp [Fir.Wasm.checkInstruction, brFinish, lookup, compatible]

private theorem checkInstruction_ifElse_eq (context : Fir.Wasm.CheckContext)
    (thenBody elseBody : List Fir.Wasm.Instruction)
    (stack? : Option Fir.Wasm.OperandStack) :
    Fir.Wasm.checkInstruction context stack? (.ifElse thenBody elseBody) =
      (stack?.mapM fun stack => Fir.Wasm.popKinds context.function.name stack [.uint32]) >>= fun branchInput =>
        (Fir.Wasm.checkInstructions context branchInput thenBody) >>= fun thenFlow =>
          (Fir.Wasm.checkInstructions context branchInput elseBody) >>= fun elseFlow =>
            ifElseFinish context.function.name branchInput thenFlow elseFlow := rfl

private theorem checkMemoryGrow_toOption_name_eq
    (left right : Fir.Wasm.CheckContext) (stack? : Option Fir.Wasm.OperandStack)
    (memory : left.module.memory = right.module.memory) :
    (Fir.Wasm.checkInstruction left stack? .memoryGrow).toOption =
      (Fir.Wasm.checkInstruction right stack? .memoryGrow).toOption := by
  cases h : right.module.memory with
  | none =>
      have leftNone : left.module.memory = none := memory.trans h
      simp [Fir.Wasm.checkInstruction, h, leftNone, exceptToOption_bind,
        exceptToOption_throw, exceptToOption_map]
  | some declaration =>
      have leftSome : left.module.memory = some declaration := memory.trans h
      simp only [Fir.Wasm.checkInstruction, h, leftSome, Option.isSome_some]
      have stackEq :
          (stack?.mapM fun stack => do
            let stack ← Fir.Wasm.popKinds left.function.name stack [.uint32]
            pure (stack ++ [Fir.Wasm.AbiKind.uint32])).toOption =
          (stack?.mapM fun stack => do
            let stack ← Fir.Wasm.popKinds right.function.name stack [.uint32]
            pure (stack ++ [Fir.Wasm.AbiKind.uint32])).toOption := by
        apply optionMapM_toOption_congr
        intro stack
        simpa [exceptToOption_bind, exceptToOption_map] using
          congrArg (fun result : Option Fir.Wasm.OperandStack =>
              result.map (· ++ [Fir.Wasm.AbiKind.uint32]))
            (popKinds_toOption_name_eq left.function.name right.function.name
              stack [.uint32])
      simp only [ite_true]
      rw [exceptToOption_bind, exceptToOption_bind, stackEq]

private theorem checkUnaryPhysical_toOption_name_eq
    (left right : Fir.Wasm.CheckContext) (stack? : Option Fir.Wasm.OperandStack)
    (input : Fir.Wasm.ValueType) (result : Fir.Wasm.AbiKind) :
    (checkUnaryPhysical left stack? input result).toOption =
      (checkUnaryPhysical right stack? input result).toOption := by
  cases stack? with
  | none => simp [checkUnaryPhysical]
  | some stack =>
      by_cases empty : stack = []
      · simp [checkUnaryPhysical, Option.mapM, empty, exceptToOption_bind,
          exceptToOption_throw, exceptToOption_map]
      · cases last : stack.getLast? with
        | none => simp [checkUnaryPhysical, Option.mapM, empty, last, exceptToOption_bind,
            exceptToOption_throw, exceptToOption_map]
        | some operand =>
            by_cases compatible : operand.valueType == input
            · simp [checkUnaryPhysical, Option.mapM, empty, last, compatible,
                exceptToOption_bind, exceptToOption_throw, exceptToOption_map]
            · simp [checkUnaryPhysical, Option.mapM, empty, last, compatible,
                exceptToOption_bind, exceptToOption_throw, exceptToOption_map]

private theorem checkBinaryPhysical_toOption_name_eq
    (left right : Fir.Wasm.CheckContext) (stack? : Option Fir.Wasm.OperandStack)
    (input : Fir.Wasm.ValueType) (result : Fir.Wasm.AbiKind) :
    (checkBinaryPhysical left stack? input result).toOption =
      (checkBinaryPhysical right stack? input result).toOption := by
  cases stack? with
  | none => simp [checkBinaryPhysical]
  | some stack =>
      by_cases short : stack.length < 2
      · simp [checkBinaryPhysical, Option.mapM, short, exceptToOption_bind,
          exceptToOption_throw, exceptToOption_map]
      · by_cases valid : (stack.drop (stack.length - 2)).all (fun x => x.valueType == input) = true
        · simp [checkBinaryPhysical, Option.mapM, short, valid, exceptToOption_bind,
            exceptToOption_throw, exceptToOption_map]
        · simp [checkBinaryPhysical, Option.mapM, short, valid, exceptToOption_bind,
            exceptToOption_throw, exceptToOption_map]

private theorem checkLoadPhysical_toOption_name_eq
    (left right : Fir.Wasm.CheckContext) (stack? : Option Fir.Wasm.OperandStack)
    (result : Fir.Wasm.AbiKind) (memory : left.module.memory = right.module.memory) :
    (checkLoadPhysical left stack? result).toOption =
      (checkLoadPhysical right stack? result).toOption := by
  cases h : right.module.memory with
  | none =>
      have leftNone : left.module.memory = none := memory.trans h
      simp [checkLoadPhysical, h, leftNone, Option.mapM,
        exceptToOption_bind, exceptToOption_throw, exceptToOption_map]
  | some decl =>
      have leftSome : left.module.memory = some decl := memory.trans h
      have load : ∀ context : Fir.Wasm.CheckContext, context.module.memory = some decl →
          checkLoadPhysical context stack? result =
            checkUnaryPhysical context stack? .i32 result := by
        intro context present
        unfold checkLoadPhysical checkUnaryPhysical
        rw [present]
        rfl
      rw [load left leftSome, load right h]
      exact checkUnaryPhysical_toOption_name_eq left right stack? .i32 result

private theorem checkStorePhysical_toOption_name_eq
    (left right : Fir.Wasm.CheckContext) (stack? : Option Fir.Wasm.OperandStack)
    (value : Fir.Wasm.AbiKind) (memory : left.module.memory = right.module.memory) :
    (checkStorePhysical left stack? value).toOption =
      (checkStorePhysical right stack? value).toOption := by
  cases h : right.module.memory with
  | none =>
      have leftNone : left.module.memory = none := memory.trans h
      simp [checkStorePhysical, h, leftNone, Option.mapM,
        exceptToOption_bind, exceptToOption_throw, exceptToOption_map]
  | some decl =>
      have leftSome : left.module.memory = some decl := memory.trans h
      simpa [checkStorePhysical, h, leftSome, Option.mapM, popFlow] using
        popFlow_toOption_name_eq left.function.name right.function.name stack?
          [.uint32, value]

private theorem guardedLoad_toOption_name_eq
    (left right : Fir.Wasm.CheckContext) (stack? : Option Fir.Wasm.OperandStack)
    (actual expected : Fir.Wasm.ValueType) (result : Fir.Wasm.AbiKind)
    (memory : left.module.memory = right.module.memory) :
    (do
      unless actual == expected do
        throw (Fir.Wasm.SymbolicError.invalidConstant left.function.name result expected)
      checkLoadPhysical left stack? result).toOption =
    (do
      unless actual == expected do
        throw (Fir.Wasm.SymbolicError.invalidConstant right.function.name result expected)
      checkLoadPhysical right stack? result).toOption := by
  by_cases valid : actual == expected
  · simpa [valid, exceptToOption_bind] using
      checkLoadPhysical_toOption_name_eq left right stack? result memory
  · simp [valid, exceptToOption_bind, exceptToOption_throw, exceptToOption_map]

private theorem guardedUnary_toOption_name_eq
    (left right : Fir.Wasm.CheckContext) (stack? : Option Fir.Wasm.OperandStack)
    (actual expected : Fir.Wasm.ValueType) (result : Fir.Wasm.AbiKind)
    (input : Fir.Wasm.ValueType) :
    (do
      unless actual == expected do
        throw (Fir.Wasm.SymbolicError.invalidConstant left.function.name result expected)
      checkUnaryPhysical left stack? input result).toOption =
    (do
      unless actual == expected do
        throw (Fir.Wasm.SymbolicError.invalidConstant right.function.name result expected)
      checkUnaryPhysical right stack? input result).toOption := by
  by_cases valid : actual == expected
  · simpa [valid, exceptToOption_bind] using
      checkUnaryPhysical_toOption_name_eq left right stack? input result
  · simp [valid, exceptToOption_bind, exceptToOption_throw, exceptToOption_map]

private theorem guardedStore_toOption_name_eq
    (left right : Fir.Wasm.CheckContext) (stack? : Option Fir.Wasm.OperandStack)
    (actual expected : Fir.Wasm.ValueType) (value : Fir.Wasm.AbiKind)
    (memory : left.module.memory = right.module.memory) :
    (do
      unless actual == expected do
        throw (Fir.Wasm.SymbolicError.invalidConstant left.function.name value expected)
      checkStorePhysical left stack? value).toOption =
    (do
      unless actual == expected do
        throw (Fir.Wasm.SymbolicError.invalidConstant right.function.name value expected)
      checkStorePhysical right stack? value).toOption := by
  by_cases valid : actual == expected
  · simpa [valid, exceptToOption_bind] using
      checkStorePhysical_toOption_name_eq left right stack? value memory
  · simp [valid, exceptToOption_bind, exceptToOption_throw, exceptToOption_map]

private theorem i32Eq_toOption_name_eq
    (left right : Fir.Wasm.CheckContext) (stack? : Option Fir.Wasm.OperandStack) :
    (Fir.Wasm.checkInstruction left stack? .i32Eq).toOption =
      (Fir.Wasm.checkInstruction right stack? .i32Eq).toOption := by
  cases stack? with
  | none => rfl
  | some stack =>
      by_cases short : stack.length < 2
      · simp [Fir.Wasm.checkInstruction, Option.mapM, short,
          exceptToOption_bind, exceptToOption_throw, exceptToOption_map]
      · cases first : stack[stack.length - 2]? with
        | none => simp [Fir.Wasm.checkInstruction, Option.mapM, short, first,
            exceptToOption_bind, exceptToOption_throw, exceptToOption_map]
        | some firstVal =>
            cases second : stack[stack.length - 2 + 1]? with
            | none => simp [Fir.Wasm.checkInstruction, Option.mapM, short, first, second,
                exceptToOption_bind, exceptToOption_throw, exceptToOption_map]
            | some secondVal =>
                by_cases valid :
                    (((firstVal.valueType == .i32) = true ∧
                        (secondVal.valueType == .i32) = true) ∧
                      firstVal.refines secondVal = true) ∧
                        secondVal.refines firstVal = true
                · simp [Fir.Wasm.checkInstruction, Option.mapM, short, first, second,
                    valid, exceptToOption_bind, exceptToOption_throw, exceptToOption_map]
                · simp [Fir.Wasm.checkInstruction, Option.mapM, short, first, second,
                    valid, exceptToOption_bind, exceptToOption_throw, exceptToOption_map]

set_option maxHeartbeats 3000000 in
mutual

private theorem checkInstructions_toOption_transport
    {m : Fir.Wasm.Module} {left right : Fir.Wasm.CheckContext}
    (same : CheckAgreement m left right) {f : Fir.Wasm.Function}
    (labels : FirTalos.LabelContext) (body : List Fir.Wasm.Instruction)
    {code : List Wasm.Instruction}
    (translated : FirTalos.instructions m f labels body = .ok code)
    (stack? : Option Fir.Wasm.OperandStack) :
    (Fir.Wasm.checkInstructions left stack? body).toOption =
      (Fir.Wasm.checkInstructions right stack? body).toOption := by
  cases body with
  | nil => rfl
  | cons head tail =>
      rw [FirTalos.instructions] at translated
      cases hHead : FirTalos.instruction m f labels head with
      | error error =>
          simp [hHead, Bind.bind, Except.bind, Pure.pure, Except.pure] at translated
      | ok target =>
          cases hTail : FirTalos.instructions m f labels tail with
          | error error =>
              simp [hHead, hTail, Bind.bind, Except.bind, Functor.map,
                Except.map, Pure.pure, Except.pure] at translated
          | ok tailCode =>
              have headEq := checkInstruction_toOption_transport same labels head hHead stack?
              rw [Fir.Wasm.checkInstructions.eq_2, Fir.Wasm.checkInstructions.eq_2,
                exceptToOption_bind, exceptToOption_bind, headEq]
              congr 1
              funext flow
              have tailEq := checkInstructions_toOption_transport same labels tail hTail
                flow.fallthrough
              rw [exceptToOption_bind, exceptToOption_bind, tailEq]
termination_by sizeOf body

private theorem checkInstruction_toOption_transport
    {m : Fir.Wasm.Module} {left right : Fir.Wasm.CheckContext}
    (same : CheckAgreement m left right) {f : Fir.Wasm.Function}
    (labels : FirTalos.LabelContext) (source : Fir.Wasm.Instruction)
    {target : Wasm.Instruction}
    (translated : FirTalos.instruction m f labels source = .ok target)
    (stack? : Option Fir.Wasm.OperandStack) :
    (Fir.Wasm.checkInstruction left stack? source).toOption =
      (Fir.Wasm.checkInstruction right stack? source).toOption := by
  cases source
  case i32Const kind _ =>
      by_cases valid : kind.valueType == .i32 <;>
        simp [Fir.Wasm.checkInstruction, valid, exceptToOption_bind,
          exceptToOption_throw, exceptToOption_map]
  case i64Const kind _ =>
      by_cases valid : kind.valueType == .i64 <;>
        simp [Fir.Wasm.checkInstruction, valid, exceptToOption_bind,
          exceptToOption_throw, exceptToOption_map]
  case localGet id =>
      simp only [Fir.Wasm.checkInstruction, same.locals id]
      cases lookup : right.localKind? id <;>
        simp [lookup, exceptToOption_throw]
  case localGetObject id =>
      simp only [Fir.Wasm.checkInstruction, same.locals id]
      cases lookup : right.localKind? id with
      | none => simp [lookup, exceptToOption_throw]
      | some kind =>
          by_cases valid : kind == .tobject
          · simp [lookup, valid, exceptToOption_throw, exceptToOption_map]
          · simp [lookup, valid, exceptToOption_throw, exceptToOption_map]
  case localSet id =>
      simp only [Fir.Wasm.checkInstruction, same.locals id]
      cases lookup : right.localKind? id with
      | none => simp [lookup, exceptToOption_throw]
      | some kind =>
          simp only [lookup]
          simpa [popFlow] using
            popFlow_toOption_name_eq left.function.name right.function.name stack? [kind]
  case globalGet index kind =>
      simp only [Fir.Wasm.checkInstruction, same.globals]
      cases lookup : right.globalKinds[index]? with
      | none => simp [lookup, exceptToOption_throw]
      | some expected =>
          by_cases valid : kind == expected
          · simp [lookup, valid, exceptToOption_throw, exceptToOption_map]
          · simp [lookup, valid, exceptToOption_throw, exceptToOption_map]
  case globalSet index kind =>
      simp only [Fir.Wasm.checkInstruction, same.globals]
      cases lookup : right.globalKinds[index]? with
      | none => simp [lookup, exceptToOption_throw]
      | some expected =>
          by_cases valid : kind == expected
          · simp only [lookup, valid]
            simpa [popFlow] using
              popFlow_toOption_name_eq left.function.name right.function.name stack? [kind]
          · simp [lookup, valid, exceptToOption_bind, exceptToOption_throw,
              exceptToOption_map]
  case memorySize =>
      simp only [Fir.Wasm.checkInstruction]
      rw [same.memory]
      by_cases hasMemory : right.module.memory.isSome = true
      · simp [Fir.Wasm.checkInstruction, hasMemory, exceptToOption_map]
      · simp [Fir.Wasm.checkInstruction, hasMemory, exceptToOption_throw,
          exceptToOption_map]
  case memoryGrow =>
      exact checkMemoryGrow_toOption_name_eq left right stack? same.memory
  case i32Eq => exact i32Eq_toOption_name_eq left right stack?
  case ret =>
      simp only [Fir.Wasm.checkInstruction, same.results]
      cases stack? with
      | none => rfl
      | some actual =>
          by_cases valid : Fir.Wasm.stackMatches actual right.function.results.toList = true
          · simp [valid, exceptToOption_throw, exceptToOption_map]
          · simp [valid, exceptToOption_throw, exceptToOption_map]
  case br label =>
      have findEq : left.findLabel? label = right.findLabel? label := by
        simp [Fir.Wasm.CheckContext.findLabel?, same.labels]
      rw [checkInstruction_br_eq, checkInstruction_br_eq, findEq]
      cases lookup : right.findLabel? label with
      | none => simp [lookup, exceptToOption_throw]
      | some target =>
          exact brFinish_toOption_name_eq left.function.name right.function.name
            label stack? target
  case call targetCall =>
      cases index : FirTalos.callIndex? m targetCall with
      | none => simp [FirTalos.instruction, index] at translated
      | some i =>
          have signatures := same.calls targetCall i index
          rw [checkInstruction_call_eq, checkInstruction_call_eq, signatures]
          exact callFinish_toOption_name_eq left.function.name right.function.name
            stack? (right.callSignature? targetCall)
  case block label body =>
      rw [FirTalos.instruction] at translated
      cases hBody : FirTalos.instructions m f (some label :: labels) body with
      | error error =>
          simp [hBody, Bind.bind, Except.bind, Functor.map, Except.map,
            Pure.pure, Except.pure] at translated
      | ok code =>
          have nestedSame := checkInstructions_toOption_transport
            (same.enter ⟨label, stack?⟩) (some label :: labels) body hBody stack?
          rw [checkInstruction_block_eq, checkInstruction_block_eq]
          exact exceptToOption_bind_congr nestedSame fun flow =>
            blockFinish_toOption_eq left.function.name right.function.name label stack? flow
  case loop label body =>
      rw [FirTalos.instruction] at translated
      cases hBody : FirTalos.instructions m f (some label :: labels) body with
      | error error =>
          simp [hBody, Bind.bind, Except.bind, Functor.map, Except.map,
            Pure.pure, Except.pure] at translated
      | ok code =>
          have nestedSame := checkInstructions_toOption_transport
            (same.enter ⟨label, stack?⟩) (some label :: labels) body hBody stack?
          rw [checkInstruction_loop_eq, checkInstruction_loop_eq]
          exact exceptToOption_bind_congr nestedSame fun flow =>
            loopFinish_toOption_eq left.function.name right.function.name label stack? flow
  case ifElse thenBody elseBody =>
      rw [FirTalos.instruction] at translated
      cases hThen : FirTalos.instructions m f (none :: labels) thenBody with
      | error error =>
          simp [hThen, Bind.bind, Except.bind, Functor.map, Except.map,
            Pure.pure, Except.pure] at translated
      | ok thenCode =>
          cases hElse : FirTalos.instructions m f (none :: labels) elseBody with
          | error error =>
              simp [hThen, hElse, Bind.bind, Except.bind, Functor.map, Except.map,
                Pure.pure, Except.pure] at translated
          | ok elseCode =>
              rw [checkInstruction_ifElse_eq, checkInstruction_ifElse_eq]
              apply exceptToOption_bind_congr
              · exact branchInput_toOption_name_eq left.function.name right.function.name stack?
              · intro branchInput
                apply exceptToOption_bind_congr
                · exact checkInstructions_toOption_transport same (none :: labels)
                    thenBody hThen branchInput
                · intro thenFlow
                  apply exceptToOption_bind_congr
                  · exact checkInstructions_toOption_transport same (none :: labels)
                      elseBody hElse branchInput
                  · intro elseFlow
                    exact ifElseFinish_toOption_eq left.function.name right.function.name
                      branchInput thenFlow elseFlow
  all_goals try (simp only [Fir.Wasm.checkInstruction])
  all_goals try (exact checkUnaryPhysical_toOption_name_eq left right stack? _ _)
  all_goals try (exact checkBinaryPhysical_toOption_name_eq left right stack? _ _)
  all_goals try (exact checkLoadPhysical_toOption_name_eq left right stack? _ same.memory)
  all_goals try (exact checkStorePhysical_toOption_name_eq left right stack? _ same.memory)
  all_goals try (exact guardedLoad_toOption_name_eq left right stack? _ _ _ same.memory)
  all_goals try (exact guardedUnary_toOption_name_eq left right stack? _ _ _ _)
  all_goals try (exact guardedStore_toOption_name_eq left right stack? _ _ _ same.memory)
termination_by sizeOf source

end

private theorem functionTerminal_transport
    {m n : Fir.Wasm.Module} {f : Fir.Wasm.Function} (name : Lean.Name)
    (memory : m.memory = n.memory) (globals : m.globalKinds = n.globalKinds)
    (calls : ∀ t i, FirTalos.callIndex? m t = some i →
      FirTalos.callIndex? n t = some i ∧ m.callSignature? t = n.callSignature? t)
    {code : List Wasm.Instruction}
    (translated : FirTalos.instructions m f [] f.body = .ok code) :
    FirTalos.functionTerminal m f =
      FirTalos.functionTerminal n {f with name := name} := by
  let leftContext : Fir.Wasm.CheckContext := {
    module := m
    function := f
    locals := (f.params ++ f.locals).toList }
  let rightFunction : Fir.Wasm.Function := { f with name := name }
  let rightContext : Fir.Wasm.CheckContext := {
    module := n
    function := rightFunction
    locals := (rightFunction.params ++ rightFunction.locals).toList }
  have agreement : CheckAgreement m leftContext rightContext := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact memory
    · simpa [leftContext, rightContext, Fir.Wasm.CheckContext.globalKinds] using globals
    · intro id
      simp [leftContext, rightContext, rightFunction, Fir.Wasm.CheckContext.localKind?]
    · intro target i index
      simpa [leftContext, rightContext, Fir.Wasm.CheckContext.callSignature?] using
        (calls target i index).2
    · rfl
    · rfl
  have checkEq := checkInstructions_toOption_transport agreement [] f.body translated (some [])
  simp only [leftContext, rightContext, rightFunction, Array.toList_append] at checkEq
  simp only [FirTalos.functionTerminal, Array.toList_append]
  change (match Fir.Wasm.checkInstructions
      { module := m, function := f, locals := f.params.toList ++ f.locals.toList }
      (some []) f.body with
    | .ok flow =>
        if flow.fallthrough.isNone then
          match f.body.getLast? with
          | some Fir.Wasm.Instruction.ret | some Fir.Wasm.Instruction.unreachable
          | some (Fir.Wasm.Instruction.br _) => []
          | _ => [Wasm.Instruction.unreachable]
        else []
    | .error _ => []) =
    (match Fir.Wasm.checkInstructions
      { module := n, function := { f with name := name },
        locals := f.params.toList ++ f.locals.toList }
      (some []) f.body with
    | .ok flow =>
        if flow.fallthrough.isNone then
          match f.body.getLast? with
          | some Fir.Wasm.Instruction.ret | some Fir.Wasm.Instruction.unreachable
          | some (Fir.Wasm.Instruction.br _) => []
          | _ => [Wasm.Instruction.unreachable]
        else []
    | .error _ => [])
  cases leftCheck : Fir.Wasm.checkInstructions
      { module := m, function := f, locals := f.params.toList ++ f.locals.toList }
      (some []) f.body with
  | error error =>
      cases rightCheck : Fir.Wasm.checkInstructions
          { module := n, function := { f with name := name },
            locals := f.params.toList ++ f.locals.toList }
          (some []) f.body with
      | error other => simp [leftCheck, rightCheck]
      | ok flow =>
          simp only [leftCheck, rightCheck] at checkEq
          cases checkEq
  | ok flow =>
      cases rightCheck : Fir.Wasm.checkInstructions
          { module := n, function := { f with name := name },
            locals := f.params.toList ++ f.locals.toList }
          (some []) f.body with
      | error other =>
          simp only [leftCheck, rightCheck] at checkEq
          cases checkEq
      | ok otherFlow =>
          simp only [leftCheck, rightCheck] at checkEq
          have flowEq : flow = otherFlow := by
            change some flow = some otherFlow at checkEq
            exact Option.some.inj checkEq
          subst otherFlow
          simp [leftCheck, rightCheck]

theorem function_transport
    {m n : Fir.Wasm.Module} {f : Fir.Wasm.Function} (name : Lean.Name)
    (memory : m.memory = n.memory) (globals : m.globalKinds = n.globalKinds)
    (calls : ∀ t i, FirTalos.callIndex? m t = some i →
      FirTalos.callIndex? n t = some i ∧ m.callSignature? t = n.callSignature? t)
    {g : Wasm.Function} (ok : FirTalos.function m f = .ok g) :
    FirTalos.function n {f with name := name} = .ok g := by
  cases sourceCode : FirTalos.instructions m f [] f.body with
  | error error =>
      simp only [FirTalos.function, sourceCode, Bind.bind, Except.bind,
        Functor.map, Except.map, Pure.pure, Except.pure] at ok
      cases ok
  | ok code =>
      have targetCode := instructions_transport name calls [] f.body sourceCode
      have terminal := functionTerminal_transport name memory globals calls sourceCode
      simpa [FirTalos.function, sourceCode, targetCode, terminal] using ok

end FirTalos.ExportRoutingRefinement
