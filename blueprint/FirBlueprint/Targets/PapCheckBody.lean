import FirBlueprint.Targets.PapCheckDispatch
import FirBlueprint.Targets.PapCheckRuntime
import FirBlueprint.Targets.PapCheckDecl
import FirBlueprint.Targets.PairScheduleBodyFlow
import FirBlueprint.Targets.PairScheduleCountFlow
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR.InterpreterExamples
open private firstDuplicateIndexed? from Fir.Wasm.Validate

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation
open private checkInstructions_append entryLocals_noDuplicate collectLabels_countCode
  popKinds_tobject stackMatches_tobject partialOp_project_params partialOp_project_results
  singleton_tobject_toList validateFunctionWithIndex_ok
  from FirBlueprint.Targets.PairScheduleBodyFlow

/-- The exact `CheckContext` constructed by
`validateFunction (pairModule q) (pairRow q.steps)`. -/
private def pairCheckContext (q : Invocation) : CheckContext :=
  let locals := (pairRow q.steps).params ++ (pairRow q.steps).locals
  { module := pairModule q
    function := pairRow q.steps
    locals := locals.toList
    localIndex? := some <| locals.foldl
      (init := Std.HashMap.emptyWithCapacity locals.size)
      fun localIndex (fvarId, kind) => localIndex.insert fvarId.name kind
    index? := some (pairModule q).checkIndex }

private theorem pairCheckContext_callSignature (q : Invocation) (target : CallTarget) :
    (pairCheckContext q).callSignature? target =
      (pairModule q).checkIndex.callSignature? target :=
  rfl

private theorem pairCheckContext_results (q : Invocation) :
    (pairCheckContext q).function.results = #[.tobject] :=
  rfl

-- The local table is definitionally unchanged. Only the module index
-- and the instructions following the count updates have changed.
private theorem pairLocal (q : Invocation) (id : FVarId) :
    (pairCheckContext q).localKind? id = q.countCheckContext.localKind? id := rfl

private theorem pairRow_collectLabels (steps : List (Bool × Nat)) :
    collectLabels (pairRow steps).body = [] := by
  simp only [pairRow, collectLabels_eq_flatMap, List.flatMap_append]
  have hCount : (countCode steps).flatMap collectLabelsInstruction = [] := by
    rw [← collectLabels_eq_flatMap]
    exact collectLabels_countCode steps
  have hDispatch : pairDispatch.flatMap collectLabelsInstruction = [] := by
    simp [pairDispatch, branches, collectLabels_eq_flatMap, collectLabelsInstruction]
  simp [hCount, hDispatch, collectLabelsInstruction]

private theorem pairLabels_noDuplicate (steps : List (Bool × Nat)) :
    firstDuplicateIndexed? (collectLabels (pairRow steps).body).toArray = none := by
  rw [pairRow_collectLabels]
  rfl

private theorem checkInstructions_pairCapture (q : Invocation)
    (hPartial : (pairModule q).checkIndex.callSignature? (.runtime (partialOp `project)) =
      some (partialOp `project).signature) :
    checkInstructions (pairCheckContext q) (some [])
      [.localGet u, .call (.runtime (partialOp `project)), .localSet c] =
      .ok { fallthrough := some [], branches := [] } := by
  simp only [checkInstructions_cons, checkInstructions_nil,
    FirBlueprint.Targets.symbolicValidatorLocalGet,
    FirBlueprint.Targets.symbolicValidatorCall,
    FirBlueprint.Targets.symbolicValidatorLocalSet,
    pairLocal, countCheckContext_localKind_u, countCheckContext_localKind_c,
    pairCheckContext_callSignature, hPartial,
    partialOp_project_params, partialOp_project_results,
    Option.map, Option.mapM,
    Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
    List.append_nil, List.nil_append, popKinds_tobject]

private theorem checkInstructions_pairReturn (q : Invocation) :
    checkInstructions (pairCheckContext q) (some [.tobject])
      [.localSet r, .localGet r, .ret] =
      .ok { fallthrough := none, branches := [] } := by
  simp only [checkInstructions_cons, checkInstructions_nil,
    FirBlueprint.Targets.symbolicValidatorLocalSet,
    FirBlueprint.Targets.symbolicValidatorLocalGet,
    FirBlueprint.Targets.symbolicValidatorReturn,
    pairLocal, countCheckContext_localKind_r, pairCheckContext_results,
    singleton_tobject_toList,
    Option.map, Option.mapM,
    Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
    List.append_nil, List.nil_append,
    popKinds_tobject, stackMatches_tobject, ↓reduceIte]

/-- The caller passes the indexed function check after filtering.
The same update sequence is followed by a single declaration's branches. -/
theorem validatePairRow (q : Invocation) :
    validateFunction (pairModule q) (pairRow q.steps) = .ok () := by
  have hc : (pairCheckContext q).localKind? c = some .tobject := q.countCheckContext_localKind_c
  have hPartial := pairModule_checkIndex_callSignature?_fixed q
    (op := partialOp `project) (by simp)
  have hCount : checkInstructions (pairCheckContext q) (some []) (countCode q.steps) =
      .ok { fallthrough := some [], branches := [] } :=
    checkInstructions_countCode hc fun _ _ hStep => pairModule_checkIndex_callSignature?_step q hStep
  have hDispatch := checkInstructions_pairDispatch hc
    q.countCheckContext_localKind_p q.countCheckContext_localKind_r
    (pairModule_checkIndex_callSignature?_fixed q (by simp))
    (pairModule_checkIndex_callSignature?_fixed q (by simp)) hPartial
    (pairModule_checkIndex_callSignature?_fixed q (by simp))
    (pairModule_checkIndex_callSignature_project q)
  have hBody :
      checkInstructions (pairCheckContext q) (some []) (pairRow q.steps).body =
        .ok { fallthrough := none, branches := [] } := by
    change checkInstructions (pairCheckContext q) (some [])
      ((([.localGet u, .call (.runtime (partialOp `project)), .localSet c] ++
        countCode q.steps) ++ pairDispatch) ++ [.localSet r, .localGet r, .ret]) = _
    rw [checkInstructions_append, checkInstructions_append, checkInstructions_append]
    rw [checkInstructions_pairCapture q hPartial]
    simp only [Bind.bind, Except.bind, pure, Except.pure, hCount, hDispatch,
      checkInstructions_pairReturn, List.append_nil]
  exact validateFunctionWithIndex_ok (pairModule q).checkIndex (pairModule q) (pairRow q.steps)
    (pairCheckContext q) rfl (entryLocals_noDuplicate q) (pairLabels_noDuplicate q.steps) hBody

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
