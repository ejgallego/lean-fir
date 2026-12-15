import FirBlueprint.Targets.PapCheckBody
import FirBlueprint.Targets.PapCheckDecl
import FirBlueprint.Targets.PapCheckDispatch
import FirBlueprint.Targets.PapCheckRuntime
import FirBlueprint.Targets.PairScheduleBodyFlow
import FirBlueprint.Targets.PairScheduleCountFlow
import FirBlueprint.Targets.CoreFragmentAcceptance
import Batteries.Tactic.OpenPrivate

/-! Symbolic validation of the filtered caller `pairRow q.steps` in any
symbolic module whose `CheckIndex` preserves `` `project `` and the runtime
operations of `pairModule q`, instantiated to padded modules `sym` with
`fs := (pairRow q.steps :: (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++ [projectRow q.first])).toArray`. -/

open Lean Lean.Compiler Fir.Wasm
open private FirBlueprint.Targets.CoreFragment.indexDeclarationLookup
  from FirBlueprint.Targets.CoreFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.LeanIR.InterpreterExamples PairProgram PairProgram.Invocation
open private checkInstructions_append entryLocals_noDuplicate
  popKinds_tobject stackMatches_tobject partialOp_project_params partialOp_project_results
  singleton_tobject_toList validateFunctionWithIndex_ok
  from FirBlueprint.Targets.PairScheduleBodyFlow
open private pairLabels_noDuplicate from FirBlueprint.Targets.PapCheckBody
open private pairModule_imports_no_decl from FirBlueprint.Targets.PapCheckDecl

/-- The exact `CheckContext` constructed by
`validateFunction m (pairRow q.steps)`. -/
private def pairCheckContextIn (q : PairProgram.Invocation) (m : Fir.Wasm.Module) : CheckContext :=
  let locals := (pairRow q.steps).params ++ (pairRow q.steps).locals
  { module := m
    function := pairRow q.steps
    locals := locals.toList
    localIndex? := some <| locals.foldl
      (init := Std.HashMap.emptyWithCapacity locals.size)
      fun localIndex (fvarId, kind) => localIndex.insert fvarId.name kind
    index? := some m.checkIndex }

private theorem pairCheckContextIn_callSignature
    (q : PairProgram.Invocation) (m : Fir.Wasm.Module) (target : CallTarget) :
    (pairCheckContextIn q m).callSignature? target = m.checkIndex.callSignature? target :=
  rfl

private theorem pairCheckContextIn_results
    (q : PairProgram.Invocation) (m : Fir.Wasm.Module) :
    (pairCheckContextIn q m).function.results = #[.tobject] :=
  rfl

private theorem pairCheckContextIn_local
    (q : PairProgram.Invocation) (m : Fir.Wasm.Module) (id : FVarId) :
    (pairCheckContextIn q m).localKind? id = q.countCheckContext.localKind? id :=
  rfl

private theorem checkInstructions_pairCaptureIn
    (q : PairProgram.Invocation) (m : Fir.Wasm.Module)
    (hPartial : m.checkIndex.callSignature? (.runtime (partialOp `project)) =
      some (partialOp `project).signature) :
    checkInstructions (pairCheckContextIn q m) (some [])
      [.localGet u, .call (.runtime (partialOp `project)), .localSet c] =
      .ok { fallthrough := some [], branches := [] } := by
  simp only [checkInstructions_cons, checkInstructions_nil,
    FirBlueprint.Targets.symbolicValidatorLocalGet,
    FirBlueprint.Targets.symbolicValidatorCall,
    FirBlueprint.Targets.symbolicValidatorLocalSet,
    pairCheckContextIn_local, countCheckContext_localKind_u, countCheckContext_localKind_c,
    pairCheckContextIn_callSignature, hPartial,
    partialOp_project_params, partialOp_project_results,
    Option.map, Option.mapM,
    Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
    List.append_nil, List.nil_append, popKinds_tobject]

private theorem checkInstructions_pairReturnIn
    (q : PairProgram.Invocation) (m : Fir.Wasm.Module) :
    checkInstructions (pairCheckContextIn q m) (some [.tobject])
      [.localSet r, .localGet r, .ret] =
      .ok { fallthrough := none, branches := [] } := by
  simp only [checkInstructions_cons, checkInstructions_nil,
    FirBlueprint.Targets.symbolicValidatorLocalSet,
    FirBlueprint.Targets.symbolicValidatorLocalGet,
    FirBlueprint.Targets.symbolicValidatorReturn,
    pairCheckContextIn_local, countCheckContext_localKind_r, pairCheckContextIn_results,
    singleton_tobject_toList,
    Option.map, Option.mapM,
    Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
    List.append_nil, List.nil_append,
    popKinds_tobject, stackMatches_tobject, ↓reduceIte]

/-- The filtered caller `pairRow q.steps` passes symbolic function validation
in any symbolic module `m` whose `CheckIndex` provides the `` `project ``
declaration signature and all runtime operations of `pairModule q`. -/
theorem validatePairRow_of_checkIndex
    (q : PairProgram.Invocation) (m : Fir.Wasm.Module)
    (hProj : m.checkIndex.callSignature? (.declaration `project) =
      some { params := #[.tobject, .tobject], results := #[.tobject] })
    (hRuntime : ∀ op ∈ (pairModule q).runtimeOperations,
      m.checkIndex.callSignature? (.runtime op) = some op.signature) :
    validateFunction m (pairRow q.steps) = .ok () := by
  have hc : (pairCheckContextIn q m).localKind? c = some .tobject :=
    q.countCheckContext_localKind_c
  have hFixed : ∀ op ∈ [partialOp `project, .closureMatches `project 2 0,
      .closureMatches `project 2 1, fieldOp `project],
      m.checkIndex.callSignature? (.runtime op) = some op.signature :=
    fun op hMem => hRuntime op ((mem_pairModule_runtimeOperations_iff q op).mpr (Or.inl hMem))
  have hPartial : m.checkIndex.callSignature? (.runtime (partialOp `project)) =
      some (partialOp `project).signature :=
    hFixed (partialOp `project) (by simp)
  have hCount : checkInstructions (pairCheckContextIn q m) (some []) (countCode q.steps) =
      .ok { fallthrough := some [], branches := [] } :=
    checkInstructions_countCode hc fun flag n hStep =>
      hRuntime _ ((mem_pairModule_runtimeOperations_iff q _).mpr (Or.inr ⟨(flag, n), hStep, rfl⟩))
  have hDispatch := checkInstructions_pairDispatch (ctx := pairCheckContextIn q m) hc
    q.countCheckContext_localKind_p q.countCheckContext_localKind_r
    (hFixed _ (by simp))
    (hFixed _ (by simp))
    hPartial
    (hFixed _ (by simp))
    hProj
  have hBody :
      checkInstructions (pairCheckContextIn q m) (some []) (pairRow q.steps).body =
        .ok { fallthrough := none, branches := [] } := by
    change checkInstructions (pairCheckContextIn q m) (some [])
      ((([.localGet u, .call (.runtime (partialOp `project)), .localSet c] ++
        countCode q.steps) ++ pairDispatch) ++ [.localSet r, .localGet r, .ret]) = _
    rw [checkInstructions_append, checkInstructions_append, checkInstructions_append]
    rw [checkInstructions_pairCaptureIn q m hPartial]
    simp only [Bind.bind, Except.bind, pure, Except.pure, hCount, hDispatch,
      checkInstructions_pairReturnIn, List.append_nil]
  exact validateFunctionWithIndex_ok m.checkIndex m (pairRow q.steps)
    (pairCheckContextIn q m) rfl (entryLocals_noDuplicate q) (pairLabels_noDuplicate q.steps) hBody

/-- If a symbolic module `m` preserves `CheckIndex` lookups for `` `project ``
and all runtime operations relative to `pairModule q`, then `pairRow q.steps`
passes symbolic function validation in `m`. -/
theorem validatePairRow_of_checkIndex_eq
    (q : PairProgram.Invocation) (m : Fir.Wasm.Module)
    (hProj : m.checkIndex.callSignature? (.declaration `project) =
      (pairModule q).checkIndex.callSignature? (.declaration `project))
    (hRuntime : ∀ op, m.checkIndex.callSignature? (.runtime op) =
      (pairModule q).checkIndex.callSignature? (.runtime op)) :
    validateFunction m (pairRow q.steps) = .ok () :=
  validatePairRow_of_checkIndex q m
    (hProj.trans (pairModule_checkIndex_callSignature_project q))
    (fun op hMem => (hRuntime op).trans (pairModule_checkIndex_callSignature?_runtime_of_mem q hMem))

private theorem find?_extras_project
    (extras : List (Name × Bool)) (hNoProj : `project ∉ extras.map Prod.fst) :
    (extras.map (fun e => { projectRow e.2 with name := e.1 })).find? (·.name == `project) = none := by
  rw [List.find?_eq_none]
  intro f hf
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
  simp only [beq_iff_eq]
  intro hEq
  exact hNoProj (List.mem_map.mpr ⟨e, he, hEq⟩)

/-- Padding `pairModule q` with extra function rows preserves every runtime
operation lookup in `CheckIndex`. -/
theorem paddedPairModule_checkIndex_callSignature?_runtime
    (q : PairProgram.Invocation) (extras : List (Name × Bool)) (op : RuntimeOp) :
    let fs := (pairRow q.steps ::
      (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++ [projectRow q.first])).toArray
    let sym := { pairModule q with functions := fs, exports := fs.map Function.name }
    sym.checkIndex.callSignature? (.runtime op) =
      (pairModule q).checkIndex.callSignature? (.runtime op) := by
  dsimp only
  simp only [Module.checkIndex, CheckIndex.callSignature?]
  rfl

/-- Provided `` `project `` does not appear among the padded names `extras`,
the `` `project `` declaration lookup in `sym.checkIndex` matches
`(pairModule q).checkIndex`. -/
theorem paddedPairModule_checkIndex_callSignature?_project
    (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (hNoProj : `project ∉ extras.map Prod.fst) :
    let fs := (pairRow q.steps ::
      (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++ [projectRow q.first])).toArray
    let sym := { pairModule q with functions := fs, exports := fs.map Function.name }
    sym.checkIndex.callSignature? (.declaration `project) =
      (pairModule q).checkIndex.callSignature? (.declaration `project) := by
  dsimp only
  rw [FirBlueprint.Targets.CoreFragment.indexDeclarationLookup]
  rw [pairModule_checkIndex_callSignature_project q]
  simp only [Module.callSignature?, pairModule_imports_no_decl]
  have hFind :
      ((pairRow q.steps ::
        (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++ [projectRow q.first])).toArray.find?
          (·.name == `project)) = some (projectRow q.first) := by
    rw [← Array.find?_toList]
    have hMainNe : ((pairRow q.steps).name == `project) = false := by
      change (`main == `project) = false
      decide
    have hProjEq : ((projectRow q.first).name == `project) = true := by
      change (`project == `project) = true
      decide
    change (pairRow q.steps ::
      (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++ [projectRow q.first])).find?
        (·.name == `project) = some (projectRow q.first)
    rw [List.find?_cons_of_neg (by simp [hMainNe])]
    rw [List.find?_append, find?_extras_project extras hNoProj, Option.none_or]
    simp [hProjEq]
  rw [hFind]
  simp [projectRow, Function.signature]

/-- The filtered caller `pairRow q.steps` passes symbolic function validation
in the padded symbolic module `sym` with its actual `CheckIndex`, assuming only
`` `project ∉ extras.map Prod.fst `` and no module validation premise. -/
theorem validatePairRow_padded
    (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (hNoProj : `project ∉ extras.map Prod.fst) :
    let fs := (pairRow q.steps ::
      (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++ [projectRow q.first])).toArray
    let sym := { pairModule q with functions := fs, exports := fs.map Function.name }
    validateFunction sym (pairRow q.steps) = .ok () :=
  validatePairRow_of_checkIndex_eq q _
    (paddedPairModule_checkIndex_callSignature?_project q extras hNoProj)
    (paddedPairModule_checkIndex_callSignature?_runtime q extras)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
