import FirBlueprint.Targets.PapPadLayout
import FirBlueprint.Targets.PapPadCheck
import FirBlueprint.Targets.PapPadShape
import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Validate
import FirBlueprint.Targets.PapTargetPair
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-! Symbolic validation of renamed projection functions `{ projectRow b with name := nm }`,
the unrenamed projection `projectRow first`, and the full function-list validation for padded
pair-program modules. -/

open private firstDuplicateIndexed? validateFunctionWithIndex validateLazyCacheInitializers
  from Fir.Wasm.Validate

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Lean Fir.Wasm
open Fir.LeanIR.InterpreterExamples PairProgram PairProgram.Invocation

private theorem projectLocals_noDuplicate :
    firstDuplicateIndexed?
      (((#[(x, AbiKind.tobject), (y, AbiKind.tobject)] ++ #[] : Array (FVarId × AbiKind))).map
        (·.fst)) = none := by
  have hEq :
      ((#[(x, AbiKind.tobject), (y, AbiKind.tobject)] ++ #[] : Array (FVarId × AbiKind))).map
        (·.fst) = #[x, y] := by
    simp
  rw [hEq]
  have hxy : (x == y) = false := by decide
  unfold firstDuplicateIndexed?
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
    Std.HashSet.contains_emptyWithCapacity, Std.HashSet.contains_insert,
    hxy, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Pure.pure, pure]
  rfl

private theorem projectLabels_noDuplicate :
    firstDuplicateIndexed? (#[] : Array FVarId) = none := rfl

private theorem projectRow_collectLabels (b : Bool) :
    collectLabels [.localGet (if b then x else y), .ret] = [] := by
  cases b <;> simp [collectLabels_eq_flatMap, collectLabelsInstruction]

private theorem projectLocalIndex_x :
    ((((Std.HashMap.emptyWithCapacity 2).insert x.name AbiKind.tobject).insert
      y.name AbiKind.tobject).get? x.name) = some .tobject := by
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  have hyx : (y.name == x.name) = false := by decide
  simp [hyx]

private theorem projectLocalIndex_y :
    ((((Std.HashMap.emptyWithCapacity 2).insert x.name AbiKind.tobject).insert
      y.name AbiKind.tobject).get? y.name) = some .tobject := by
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  simp

private theorem stackMatches_tobject :
    stackMatches [.tobject] [.tobject] = true := by
  decide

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

private theorem validateFunctionWithIndex_projectRow_renamed
    (index : CheckIndex) (m : Fir.Wasm.Module) (nm : Name) (b : Bool) :
    validateFunctionWithIndex index m { projectRow b with name := nm } = .ok () := by
  let fn : Fir.Wasm.Function := { projectRow b with name := nm }
  let locals : Array (FVarId × AbiKind) := fn.params ++ fn.locals
  let ctx : CheckContext :=
    { module := m
      function := fn
      locals := locals.toList
      localIndex? := some <| locals.foldl
        (init := Std.HashMap.emptyWithCapacity locals.size)
        fun localIndex (fvarId, kind) => localIndex.insert fvarId.name kind
      index? := some index }
  have hLocals : firstDuplicateIndexed? ((fn.params ++ fn.locals).map (·.fst)) = none :=
    projectLocals_noDuplicate
  have hLabels : firstDuplicateIndexed? (collectLabels fn.body).toArray = none := by
    change firstDuplicateIndexed?
      (collectLabels [.localGet (if b then x else y), .ret]).toArray = none
    rw [projectRow_collectLabels b]
    exact projectLabels_noDuplicate
  have hLocalEq :
      ctx.localIndex? =
        some (((Std.HashMap.emptyWithCapacity 2).insert x.name AbiKind.tobject).insert
          y.name AbiKind.tobject) := rfl
  have hResults : ctx.function.results = #[AbiKind.tobject] := rfl
  have hBody :
      checkInstructions ctx (some []) fn.body =
        .ok { fallthrough := none, branches := [] } := by
    change checkInstructions ctx (some []) [.localGet (if b then x else y), .ret] = _
    cases b with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, checkInstructions_cons, checkInstructions_nil,
          checkInstruction, CheckContext.localKind?, hLocalEq, projectLocalIndex_y, hResults,
          Option.map, List.nil_append, List.append_nil,
          stackMatches_tobject, Bind.bind, Except.bind, pure, Except.pure]
    | true =>
        simp only [↓reduceIte, checkInstructions_cons, checkInstructions_nil,
          checkInstruction, CheckContext.localKind?, hLocalEq, projectLocalIndex_x, hResults,
          Option.map, List.nil_append, List.append_nil,
          stackMatches_tobject, Bind.bind, Except.bind, pure, Except.pure]
  exact validateFunctionWithIndex_ok index m fn ctx rfl hLocals hLabels hBody

private theorem list_foldlM_unit_ok_of_forall {α ε : Type} {f : α → Except ε Unit} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = .ok ()) → xs.foldlM (fun _ a => f a) () = .ok ()
  | [], _ => rfl
  | x :: xs, h => by
      have hx : f x = .ok () := h x (List.mem_cons_self ..)
      have hxs : xs.foldlM (fun _ a => f a) () = .ok () :=
        list_foldlM_unit_ok_of_forall (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.foldlM_cons, hx, hxs, Bind.bind, Except.bind]

private theorem array_forM_ok_of_forall {α ε : Type} {f : α → Except ε Unit}
    {xs : List α} (h : ∀ x ∈ xs, f x = .ok ()) :
    xs.toArray.forM f = .ok () := by
  change xs.toArray.foldlM (fun _ a => f a) () = .ok ()
  rw [← Array.foldlM_toList]
  exact list_foldlM_unit_ok_of_forall h

private theorem validateModule_of_parts (m : Fir.Wasm.Module)
    (hShape : validateModuleShape m = .ok ())
    (hLazy : m.lazyCacheInitializersValid = true)
    (hFns : m.functions.forM (validateFunction m) = .ok ()) :
    validateModule m = .ok () := by
  unfold validateModuleShape at hShape
  have hLazyExec : validateLazyCacheInitializers m = .ok () := by
    simp only [validateLazyCacheInitializers, hLazy, ↓reduceIte, pure, Except.pure]
  unfold validateModule
  simp only [hShape, hLazyExec, Bind.bind, Except.bind]
  exact hFns

/-- Any renamed copy of `projectRow b` validates against any symbolic module `m`
(for `m.checkIndex`, and in fact independent of both `m` and the `CheckIndex`). -/
theorem validateFunction_projectRow_renamed
    (m : Fir.Wasm.Module) (nm : Name) (b : Bool) :
    validateFunction m { projectRow b with name := nm } = .ok () :=
  validateFunctionWithIndex_projectRow_renamed m.checkIndex m nm b

/-- The unrenamed projection `projectRow b` validates against any symbolic module `m`. -/
theorem validateFunction_projectRow
    (m : Fir.Wasm.Module) (b : Bool) :
    validateFunction m (projectRow b) = .ok () :=
  validateFunctionWithIndex_projectRow_renamed m.checkIndex m `project b

/-- Prepending any validated leading function `head` to the renamed padding projections and
final `projectRow first` validates under `Array.forM` for any symbolic module `m`. -/
theorem arrayForM_validateFunction_cons_padTail
    (m : Fir.Wasm.Module) (head : Fir.Wasm.Function)
    (extras : List (Name × Bool)) (first : Bool)
    (hHead : validateFunction m head = .ok ()) :
    (head :: (extras.map (fun (e : Name × Bool) => { projectRow e.2 with name := e.1 }) ++
        [projectRow first])).toArray.forM (validateFunction m) = .ok () := by
  apply array_forM_ok_of_forall
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hTail
  · exact hHead
  · rcases List.mem_append.mp hTail with hExtra | hLast
    · rcases List.mem_map.mp hExtra with ⟨⟨nm, b⟩, _, rfl⟩
      exact validateFunction_projectRow_renamed m nm b
    · rcases List.mem_singleton.mp hLast with rfl
      exact validateFunction_projectRow m first

/-- Distinct function names, fresh for both endpoints, suffice for
validation of the entire symbolic module. -/
theorem padded_valid (q : Invocation) (extras : List (Name × Bool))
    (distinct : (extras.map Prod.fst).Nodup)
    (caller : `main ∉ extras.map Prod.fst)
    (target : `project ∉ extras.map Prod.fst) :
    validateModule (paddedModule q extras) = .ok () := by
  apply validateModule_of_parts _ (paddedPairModule_shape q extras distinct caller target)
  · simp [Module.lazyCacheInitializersValid, pairModule, listAllUnique]
  · exact arrayForM_validateFunction_cons_padTail (paddedModule q extras)
      (pairRow q.steps) extras q.first (validatePairRow_padded q extras target)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
