module

public import Fir.Compiler.LCNF.Reify
public import Fir.Wasm.Validate
public import Fir.Wasm.WellFormed
public import Lean.Elab.Command
meta import Fir.Compiler.LCNF.Reify
meta import Fir.Compiler.LCNF
meta import Fir.Wasm.Validate
meta import Fir.Wasm.WellFormed
meta import Lean.Elab.Command
import all Lean.Compiler.LCNF.Basic
import all Init.Prelude

public section

open Lean Lean.Compiler Elab Command Fir.Wasm

namespace FirBlueprint.Targets

-- Use the same source name and ordinary binary Nat addition as the capture
-- consumer. Capture and lower it through the production APIs below.
def sourceNatAdd (left right : Nat) : Nat := left + right

run_cmd do
  let artifact ← liftCoreM <| withoutModifyingEnv <|
    Fir.Compiler.Lcnf.compileEntry ``sourceNatAdd
  let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact
    `FirBlueprint.Targets.validatorTestProgram artifact
  liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations
    `FirBlueprint.Targets.validatorTestProgram ``sourceNatAdd
    `FirBlueprint.Targets.validatorTestEntry

noncomputable def leftId : FVarId := validatorTestEntry.params[0]!.fvarId
noncomputable def rightId : FVarId := validatorTestEntry.params[1]!.fvarId
noncomputable def resultId : FVarId :=
  match validatorTestEntry.value with
  | .code (.let call _) => call.fvarId
  | _ => default

def addBody (left right result : FVarId) : List Instruction :=
  [.localGet left, .localGet right, .call (.declaration ``Nat.add),
    .localSet result, .localGet result, .ret]

def indexedContext (source : Fir.Wasm.Module) (function : Function) : CheckContext :=
  let locals := function.params ++ function.locals
  { module := source
    function
    locals := locals.toList
    localIndex? := some <| locals.foldl
      (init := Std.HashMap.emptyWithCapacity locals.size)
      fun index (id, kind) => index.insert id.name kind
    index? := some source.checkIndex }

/-- Kernel consumer at the boundary of the captured function and its indexed
rows. The return row may have any kind compatible with `tobject`. -/
theorem validatorTestBodyFlow (source : Fir.Wasm.Module) (function : Function)
    (body : function.body = addBody leftId rightId resultId)
    (returnKind : AbiKind) (returns : function.results = #[returnKind])
    (compatible : AbiKind.tobject.leanCompatible returnKind = true)
    (left : (indexedContext source function).localKind? leftId = some .tobject)
    (right : (indexedContext source function).localKind? rightId = some .tobject)
    (result : (indexedContext source function).localKind? resultId = some .tobject)
    (signature : (indexedContext source function).callSignature? (.declaration ``Nat.add) =
      some ⟨#[.tobject, .tobject], #[.tobject]⟩) :
    collectLabels function.body = [] ∧
    checkInstructions (indexedContext source function) (some []) function.body =
      .ok { fallthrough := none, branches := [] } := by
  let c := indexedContext source function
  change c.localKind? leftId = some .tobject at left
  change c.localKind? rightId = some .tobject at right
  change c.localKind? resultId = some .tobject at result
  change c.callSignature? (.declaration ``Nat.add) =
    some ⟨#[.tobject, .tobject], #[.tobject]⟩ at signature
  have getLeft : checkInstruction c (some []) (.localGet leftId) =
      .ok { fallthrough := some [.tobject] } := by
    rw [checkInstruction_unfold]; dsimp only
    simp only [left]
    rfl
  have getRight : checkInstruction c (some [.tobject]) (.localGet rightId) =
      .ok { fallthrough := some [.tobject, .tobject] } := by
    rw [checkInstruction_unfold]; dsimp only
    simp only [right]
    rfl
  have call : checkInstruction c (some [.tobject, .tobject]) (.call (.declaration ``Nat.add)) =
      .ok { fallthrough := some [.tobject] } := by
    rw [checkInstruction_unfold]; dsimp only
    simp only [signature]
    rfl
  have setResult : checkInstruction c (some [.tobject]) (.localSet resultId) =
      .ok { fallthrough := some [] } := by
    rw [checkInstruction_unfold]; dsimp only
    simp only [result]
    rfl
  have getResult : checkInstruction c (some []) (.localGet resultId) =
      .ok { fallthrough := some [.tobject] } := by
    rw [checkInstruction_unfold]; dsimp only
    simp only [result]
    rfl
  have ret : checkInstruction c (some [.tobject]) .ret = .ok { fallthrough := none } := by
    have matchReturn : stackMatches [.tobject] c.function.results.toList = true := by
      change stackMatches [.tobject] function.results.toList = true
      rw [returns]
      change (true && (AbiKind.tobject.leanCompatible returnKind && true)) = true
      rw [compatible]
      rfl
    rw [checkInstruction_unfold]; dsimp only
    simp only [matchReturn]
    rfl
  constructor
  · rw [body, collectLabels_eq_flatMap]
    simp [addBody, collectLabelsInstruction]
  · change checkInstructions c (some []) function.body = _
    simp only [body, addBody, checkInstructions_cons, checkInstructions_nil,
      getLeft, getRight, call, setResult, getResult, ret, Bind.bind, Except.bind,
      Pure.pure, Except.pure, List.nil_append]

run_cmd do
  let program ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition ``validatorTestProgram
  let some decl := program.findDecl? ``sourceNatAdd
    | throwError "validator test lost the captured entry"
  let [left, right] := decl.params.toList
    | throwError "validator test expected two captured operands"
  let .code (.let call (.return ret)) := decl.value
    | throwError "validator test expected a captured call and return"
  let .ok source := lowerSupported program
    | throwError "validator test could not lower the captured entry"
  let [function] := source.functions.toList
    | throwError "validator test expected one lowered function"
  let [returnKind] := function.results.toList
    | throwError "validator test expected one return kind"
  let c := indexedContext source function
  unless function.body == addBody left.fvarId right.fvarId call.fvarId &&
      ret == call.fvarId &&
      c.localKind? left.fvarId == some .tobject &&
      c.localKind? right.fvarId == some .tobject &&
      c.localKind? call.fvarId == some .tobject &&
      c.callSignature? (.declaration ``Nat.add) == some ⟨#[.tobject, .tobject], #[.tobject]⟩ &&
      AbiKind.tobject.leanCompatible returnKind do
    throwError "validator test captured body or indexed rows changed"
  match checkInstructions c (some []) function.body, validateModule source with
  | .ok flow, .ok () =>
    unless flow.fallthrough.isNone && flow.branches.isEmpty && (collectLabels function.body).isEmpty do
      throwError "validator test expected a terminal label-free flow"
  | _, _ => throwError "validator test rejected the actual lowered entry"
  let missingArgument := { function with body := function.body.take 1 ++ function.body.drop 2 }
  match validateModule { source with functions := #[missingArgument] } with
  | .error (.stackUnderflow name expected) =>
    unless name == function.name && expected == [.tobject, .tobject] do
      throwError "validator test produced the wrong missing-argument error"
  | _ => throwError "validator test accepted a missing call operand"

#print axioms collectLabels_eq_flatMap
#print axioms checkInstructions_nil
#print axioms checkInstructions_cons
#print axioms validatorTestBodyFlow

end FirBlueprint.Targets
