import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairModuleFamily
import FirBlueprint.Targets.SymbolicValidatorEquations
import Fir.Wasm.Validate
import Batteries.Tactic.OpenPrivate
import Std.Data.HashMap.Lemmas

/-! Symbolic validation of the parametric `entryRow q.steps` function body,
discharging duplicate-local and duplicate-label checks, the initial capture
sequence, and the final store/load/return tail, given the `checkInstructions`
obligations for `countCode q.steps` and `dispatch` plus the `partialOp `project`
signature lookup in `q.symbolicModule.checkIndex`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open private firstDuplicateIndexed? validateFunctionWithIndex from Fir.Wasm.Validate

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

/-- The exact `CheckContext` constructed by `validateFunction q.symbolicModule (entryRow q.steps)`. -/
def countCheckContext : CheckContext :=
  let locals := (entryRow q.steps).params ++ (entryRow q.steps).locals
  { module := q.symbolicModule
    function := entryRow q.steps
    locals := locals.toList
    localIndex? := some <| locals.foldl
      (init := Std.HashMap.emptyWithCapacity locals.size)
      fun localIndex (fvarId, kind) => localIndex.insert fvarId.name kind
    index? := some q.symbolicModule.checkIndex }

theorem countCheckContext_callSignature (target : CallTarget) :
    q.countCheckContext.callSignature? target =
      q.symbolicModule.checkIndex.callSignature? target :=
  rfl

theorem countCheckContext_results :
    q.countCheckContext.function.results = #[.tobject] :=
  rfl

theorem countCheckContext_labels :
    q.countCheckContext.labels = [] :=
  rfl

private def entryLocalIndex : Std.HashMap Name AbiKind :=
  let locals : Array (FVarId × AbiKind) :=
    #[(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)]
  locals.foldl
    (init := Std.HashMap.emptyWithCapacity locals.size)
    fun localIndex (fvarId, kind) => localIndex.insert fvarId.name kind

private theorem countCheckContext_localKind_eq (fvarId : FVarId) :
    q.countCheckContext.localKind? fvarId = entryLocalIndex.get? fvarId.name :=
  rfl

private theorem entryLocalIndex_eq :
    entryLocalIndex =
      ((((Std.HashMap.emptyWithCapacity 4).insert u.name .tobject).insert p.name .tobject).insert
        c.name .tobject).insert r.name .tobject :=
  rfl

theorem countCheckContext_localKind_u :
    q.countCheckContext.localKind? u = some .tobject := by
  rw [countCheckContext_localKind_eq, entryLocalIndex_eq]
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  have hru : (r.name == u.name) = false := by decide
  have hcu : (c.name == u.name) = false := by decide
  have hpu : (p.name == u.name) = false := by decide
  simp [hru, hcu, hpu]

theorem countCheckContext_localKind_p :
    q.countCheckContext.localKind? p = some .tobject := by
  rw [countCheckContext_localKind_eq, entryLocalIndex_eq]
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  have hrp : (r.name == p.name) = false := by decide
  have hcp : (c.name == p.name) = false := by decide
  simp [hrp, hcp]

theorem countCheckContext_localKind_c :
    q.countCheckContext.localKind? c = some .tobject := by
  rw [countCheckContext_localKind_eq, entryLocalIndex_eq]
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  have hrc : (r.name == c.name) = false := by decide
  simp [hrc]

theorem countCheckContext_localKind_r :
    q.countCheckContext.localKind? r = some .tobject := by
  rw [countCheckContext_localKind_eq, entryLocalIndex_eq]
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  simp

private theorem checkInstructions_append (context : CheckContext)
    (stack? : Option OperandStack) (xs ys : List Instruction) :
    checkInstructions context stack? (xs ++ ys) = (do
      let first ← checkInstructions context stack? xs
      let tail ← checkInstructions context first.fallthrough ys
      return { fallthrough := tail.fallthrough, branches := first.branches ++ tail.branches }) := by
  induction xs generalizing stack? with
  | nil =>
      simp only [List.nil_append, checkInstructions_nil, Bind.bind, Except.bind,
        pure, Except.pure]
      cases checkInstructions context stack? ys with
      | error e => rfl
      | ok flow => rfl
  | cons x rest ih =>
      simp only [List.cons_append, checkInstructions_cons, Bind.bind, Except.bind,
        pure, Except.pure]
      cases checkInstruction context stack? x with
      | error e => rfl
      | ok first =>
          dsimp only
          rw [ih first.fallthrough]
          simp only [Bind.bind, Except.bind, pure, Except.pure]
          cases checkInstructions context first.fallthrough rest with
          | error e => rfl
          | ok mid =>
              dsimp only
              cases checkInstructions context mid.fallthrough ys with
              | error e => rfl
              | ok tail =>
                  simp only [List.append_assoc]

private theorem entryLocals_noDuplicate :
    firstDuplicateIndexed? (((entryRow q.steps).params ++ (entryRow q.steps).locals).map (·.fst)) =
      none := by
  have hVars :
      ((entryRow q.steps).params ++ (entryRow q.steps).locals).map (·.fst) = #[u, p, c, r] := by
    simp [entryRow]
  rw [hVars]
  cbv

private theorem collectLabels_countCode (steps : List (Bool × Nat)) :
    collectLabels (countCode steps) = [] := by
  rw [collectLabels_eq_flatMap]
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨inc, n⟩
      simp only [countCode, List.flatMap_cons, List.flatMap_append,
        collectLabelsInstruction, List.nil_append]
      exact ih

theorem entryRow_collectLabels :
    collectLabels (entryRow q.steps).body = [] := by
  simp only [entryRow, collectLabels_eq_flatMap, List.flatMap_append]
  have hCount : (countCode q.steps).flatMap collectLabelsInstruction = [] := by
    rw [← collectLabels_eq_flatMap]
    exact collectLabels_countCode q.steps
  have hDispatch : dispatch.flatMap collectLabelsInstruction = [] := by
    simp [dispatch, branches, collectLabels_eq_flatMap, collectLabelsInstruction]
  simp [hCount, hDispatch, collectLabelsInstruction]

private theorem entryLabels_noDuplicate :
    firstDuplicateIndexed? (collectLabels (entryRow q.steps).body).toArray = none := by
  rw [q.entryRow_collectLabels]
  rfl

private theorem popKinds_tobject (name : Name) :
    popKinds name [.tobject] [.tobject] = .ok [] := by
  simp [popKinds, stackMatches, AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
    pure, Except.pure]

private theorem stackMatches_tobject :
    stackMatches [.tobject] [.tobject] = true := by
  decide

private theorem partialOp_project_params :
    (partialOp `project).signature.params.toList = [.tobject] :=
  rfl

private theorem partialOp_project_results :
    (partialOp `project).signature.results.toList = [.tobject] :=
  rfl

private theorem singleton_tobject_toList :
    (#[.tobject] : Array AbiKind).toList = [.tobject] :=
  rfl

theorem checkInstructions_capture
    (hPartial : q.symbolicModule.checkIndex.callSignature? (.runtime (partialOp `project)) =
      some (partialOp `project).signature) :
    checkInstructions q.countCheckContext (some [])
      [.localGet u, .call (.runtime (partialOp `project)), .localSet c] =
      .ok { fallthrough := some [], branches := [] } := by
  simp only [checkInstructions_cons, checkInstructions_nil,
    FirBlueprint.Targets.symbolicValidatorLocalGet,
    FirBlueprint.Targets.symbolicValidatorCall,
    FirBlueprint.Targets.symbolicValidatorLocalSet,
    q.countCheckContext_localKind_u, q.countCheckContext_localKind_c,
    q.countCheckContext_callSignature, hPartial,
    partialOp_project_params, partialOp_project_results,
    Option.map, Option.mapM,
    Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
    List.append_nil, List.nil_append, popKinds_tobject]

theorem checkInstructions_return :
    checkInstructions q.countCheckContext (some [.tobject])
      [.localSet r, .localGet r, .ret] =
      .ok { fallthrough := none, branches := [] } := by
  simp only [checkInstructions_cons, checkInstructions_nil,
    FirBlueprint.Targets.symbolicValidatorLocalSet,
    FirBlueprint.Targets.symbolicValidatorLocalGet,
    FirBlueprint.Targets.symbolicValidatorReturn,
    q.countCheckContext_localKind_r, q.countCheckContext_results,
    singleton_tobject_toList,
    Option.map, Option.mapM,
    Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
    List.append_nil, List.nil_append,
    popKinds_tobject, stackMatches_tobject, ↓reduceIte]

private theorem validateFunctionWithIndex_ok
    (index : CheckIndex) (module : Fir.Wasm.Module) (function : Fir.Wasm.Function)
    (context : CheckContext)
    (hCtx : context =
      let locals := function.params ++ function.locals
      { module
        function
        locals := locals.toList
        localIndex? := some <| locals.foldl
          (init := Std.HashMap.emptyWithCapacity locals.size)
          fun localIndex (fvarId, kind) => localIndex.insert fvarId.name kind
        index? := some index })
    (hLocals : firstDuplicateIndexed? ((function.params ++ function.locals).map (·.fst)) = none)
    (hLabels : firstDuplicateIndexed? (collectLabels function.body).toArray = none)
    (hBody : checkInstructions context (some []) function.body =
      .ok { fallthrough := none, branches := [] }) :
    validateFunctionWithIndex index module function = .ok () := by
  unfold validateFunctionWithIndex
  simp only [hLocals, hLabels, ← hCtx, hBody, Bind.bind, Except.bind, pure, Except.pure,
    List.head?_nil]

theorem validateEntryRow
    (hPartial : q.symbolicModule.checkIndex.callSignature? (.runtime (partialOp `project)) =
      some (partialOp `project).signature)
    (hCount : checkInstructions q.countCheckContext (some []) (countCode q.steps) =
      .ok { fallthrough := some [], branches := [] })
    (hDispatch : checkInstructions q.countCheckContext (some []) dispatch =
      .ok { fallthrough := some [.tobject], branches := [] }) :
    validateFunction q.symbolicModule (entryRow q.steps) = .ok () := by
  have hBody :
      checkInstructions q.countCheckContext (some []) (entryRow q.steps).body =
        .ok { fallthrough := none, branches := [] } := by
    change checkInstructions q.countCheckContext (some [])
      ((([.localGet u, .call (.runtime (partialOp `project)), .localSet c] ++
        countCode q.steps) ++ dispatch) ++ [.localSet r, .localGet r, .ret]) = _
    rw [checkInstructions_append, checkInstructions_append, checkInstructions_append]
    rw [q.checkInstructions_capture hPartial]
    simp only [Bind.bind, Except.bind, pure, Except.pure, hCount, hDispatch,
      q.checkInstructions_return, List.append_nil]
  exact validateFunctionWithIndex_ok q.symbolicModule.checkIndex q.symbolicModule (entryRow q.steps)
    q.countCheckContext rfl q.entryLocals_noDuplicate q.entryLabels_noDuplicate hBody

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
