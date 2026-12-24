import Fir.Wasm.Emit.Binary

/-!
# Exports of cached constants

Lowering gives a constant a lazy cache slot when some function refers to it.
Those references read the slot, but the constant's own export would evaluate
the body again: it would return a second object and repeat a panic report.

`route` moves the body of such an exported constant to a fresh function and lets
the export read or fill the slot. References inside the module stay as they
are. On a miss they now fill the slot twice with one value, which is harmless:
marking an object persistent is idempotent.

A constant without a slot keeps its body. Nothing caches it, so each call
evaluates it.
-/

namespace Fir.Wasm.Emit.CachedExport

open Lean
open Fir.Wasm

/-- Preferred name for the function that evaluates the constant `name`. -/
def evaluateName (name : Name) : Name := name ++ `_fir_evaluate

/-- Declarations and imports share a namespace. On a collision choose a suffix
strictly larger than every existing numeric suffix under this prefix. -/
private def freshEvaluator (module : Module) (name : Name) : Name :=
  let stem := evaluateName name
  let used := module.functions.map (·.name) ++ module.imports.filterMap (·.declaration?)
  if !used.contains stem then stem
  else
    let next := used.foldl (init := 0) fun n candidate =>
      match candidate with
      | .num parent i => if parent == stem then max n (i + 1) else n
      | _ => n
    .num stem next

/-- Read slot `slot`, after filling it if necessary. -/
def loadBody (name : Name) (slot : Nat) (kind : AbiKind)
    (evaluator : Name := evaluateName name) : List Instruction := [
  .globalGet (2 * slot) .uint32,
  .ifElse
    []
    [.call (.declaration evaluator),
      .call (.runtime (.cacheSet name kind)),
      .globalSet (2 * slot + 1) kind,
      .i32Const .uint32 1,
      .globalSet (2 * slot) .uint32],
  .globalGet (2 * slot + 1) kind,
  .ret]

/-- Extract the sole ABI result lane of a cached constant function. -/
private def singletonResult? (results : Array AbiKind) : Option AbiKind :=
  match results.toList with
  | [kind] => some kind
  | _ => none

/-- The proof-friendly list test has the same result as the original array
singleton pattern, including empty and multi-result failure cases. -/
private theorem singletonResult?_eq_arrayPattern (results : Array AbiKind) :
    singletonResult? results =
      (match results with | #[kind] => some kind | _ => none) := by
  cases results with
  | mk kinds =>
    cases kinds with
    | nil => rfl
    | cons head tail =>
      cases tail with
      | nil => rfl
      | cons _ _ => rfl

example : singletonResult? #[] = none := rfl
example : singletonResult? #[.tobject] = some .tobject := rfl
example : singletonResult? #[.tobject, .uint32] = none := rfl

private def routeOne (module : Module) (name : Name) : Except String Module := do
  let some slot := module.initializers.findIdx? (· == name) | return module
  -- An imported constant has no body here.
  let some index := module.functions.findIdx? (·.name == name) | return module
  let function := module.functions[index]!
  let some kind := singletonResult? function.results
    | throw s!"cached constant {name} does not have one result"
  unless module.runtimeOperations.contains (.cacheSet name kind) do
    throw s!"cached constant {name} has no cache operation"
  -- Recognize the entire cache read, including its slot. A matching helper
  -- name alone can be a user declaration in the original program.
  if let _ :: .ifElse [] (.call (.declaration target) :: _) :: _ := function.body then
    if function.body == loadBody name slot kind target then return module
  let evaluator := freshEvaluator module name
  let load := { function with locals := #[], body := loadBody name slot kind evaluator }
  return { module with
    functions := (module.functions.set! index load).push
      { function with name := evaluator } }

/-- Route the given exports through their cache slots. -/
def route (module : Module) (exports : Array Name) : Except String Module :=
  exports.foldlM routeOne module

private def sample : Module := {
  imports := #[runtimeImport 0 (.cacheSet `constant .tobject)]
  functions := #[
    { name := `constant, params := #[], results := #[.tobject], locals := #[]
      body := [.i32Const .tobject 85, .ret] },
    { name := `reader, params := #[], results := #[.tobject], locals := #[]
      body := [
        .globalGet 0 .uint32,
        .ifElse []
          [.call (.declaration `constant), .call (.runtime (.cacheSet `constant .tobject)),
            .globalSet 1 .tobject, .i32Const .uint32 1, .globalSet 0 .uint32],
        .globalGet 1 .tobject, .ret] }]
  exports := #[`constant, `reader]
  initializers := #[`constant]
  runtimeOperations := #[.cacheSet `constant .tobject] }

#guard (validateModule sample).isOk
#guard match route sample sample.exports with
  | .error _ => false
  | .ok routed =>
      (validateModule routed).isOk &&
      routed.functions.map (·.name) == #[`constant, `reader, evaluateName `constant] &&
      routed.functions[0]!.body == loadBody `constant 0 .tobject &&
      routed.functions[1]! == sample.functions[1]! &&
      routed.functions[2]!.body == sample.functions[0]!.body &&
      -- Routing twice changes nothing.
      (match route routed sample.exports with | .ok again => again == routed | .error _ => false)
#guard match route sample #[`reader] with
  | .ok module => module == sample
  | .error _ => false

-- Source declarations and imports can already use the preferred evaluator name.
private def collidingFunction : Module := { sample with
  functions := sample.functions.push { sample.functions[0]! with
    name := evaluateName `constant, body := [.i32Const .tobject 3, .ret] } }

private def collidingImport : Module := { sample with
  imports := sample.imports.push {
    key := .external (evaluateName `constant)
    moduleName := "lean.extern"
    itemName := "constant._fir_evaluate"
    signature := { params := #[], results := #[.tobject] }
    externalTypes? := some { params := #[], result := Lean.Compiler.LCNF.ImpureType.tobject } } }

private def routesCollision (input : Module) : Bool := Id.run do
  let .ok routed := route input input.exports | return false
  let .ok again := route routed input.exports | return false
  let some helper := routed.functions.back? | return false
  return (validateModule routed).isOk && again == routed && routed.imports == input.imports &&
    routed.functions.size == input.functions.size + 1 &&
    routed.functions.extract 1 input.functions.size == input.functions.extract 1 input.functions.size &&
    helper.name != evaluateName `constant && helper.body == input.functions[0]!.body &&
    routed.functions[0]!.body == loadBody `constant 0 .tobject helper.name

#guard (validateModule collidingFunction).isOk
#guard (validateModule collidingImport).isOk
#guard routesCollision collidingFunction
#guard routesCollision collidingImport
#guard routesCollision { collidingFunction with
  imports := collidingFunction.imports.push { collidingImport.imports[1]! with
    key := .external (.num (evaluateName `constant) 0) } }

/-- The cache route keeps every pre-existing function's externally visible
signature at its original index. It can replace the selected body and append
an evaluator, but it does not change an existing row's name, parameters, or
results. -/
private def functionShape (function : Fir.Wasm.Function) :=
  (function.name, function.params, function.results)

private def functionShapeAt (functions : Array Fir.Wasm.Function) (index : Nat) :=
  functions[index]?.map functionShape

private theorem setThenPush_preserves_functionShape
    (functions : Array Fir.Wasm.Function) (selected index : Nat)
    (load evaluator : Fir.Wasm.Function)
    (below : index < functions.size) (selectedBelow : selected < functions.size)
    (loadName : load.name = functions[selected]!.name)
    (loadParams : load.params = functions[selected]!.params)
    (loadResults : load.results = functions[selected]!.results) :
    functionShapeAt ((functions.setIfInBounds selected load).push evaluator) index =
      functionShapeAt functions index := by
  simp only [functionShapeAt, Array.getElem?_push, Array.size_setIfInBounds]
  have endNe : index ≠ functions.size := Nat.ne_of_lt below
  simp only [endNe, ite_false, Array.getElem?_setIfInBounds]
  by_cases eq : selected = index
  · subst index
    simp [functionShape, selectedBelow, loadName, loadParams, loadResults]
  · simp [eq]

/-- Successful routing preserves the signature at every index that existed
before the step. -/
theorem routeOne_preserves_functionShape
    (module : Module) (name : Name) (index : Nat) (out : Module)
    (routed : routeOne module name = .ok out)
    (below : index < module.functions.size) :
    functionShapeAt out.functions index = functionShapeAt module.functions index := by
  cases slotFound : module.initializers.findIdx? (· == name) with
  | none =>
      simp [routeOne, slotFound] at routed
      injection routed with outEq
      subst out
      rfl
  | some slot =>
    cases functionFound : module.functions.findIdx? (·.name == name) with
    | none =>
        simp [routeOne, slotFound, functionFound] at routed
        injection routed with outEq
        subst out
        rfl
    | some selected =>
      cases resultKind : singletonResult? module.functions[selected]!.results with
      | none =>
          simp [routeOne, slotFound, functionFound, resultKind] at routed
      | some kind =>
        have selectedBelow : selected < module.functions.size :=
          (Array.findIdx?_eq_some_iff_findIdx_eq.mp functionFound).1
        cases operation : module.runtimeOperations.contains (.cacheSet name kind) with
        | false =>
            simp [routeOne, slotFound, functionFound, resultKind, operation] at routed
            exfalso
            change Except.error _ = Except.ok out at routed
            cases routed
        | true =>
            simp [routeOne, slotFound, functionFound, resultKind, operation] at routed
            split at routed
            · split at routed
              · injection routed with outEq
                subst out
                rfl
              · injection routed with outEq
                subst out
                change functionShapeAt ((module.functions.setIfInBounds selected
                  { name := module.functions[selected]!.name,
                    params := module.functions[selected]!.params,
                    results := module.functions[selected]!.results,
                    locals := #[],
                    body := loadBody name slot kind (freshEvaluator module name) }).push
                  { name := freshEvaluator module name,
                    params := module.functions[selected]!.params,
                    results := module.functions[selected]!.results,
                    locals := module.functions[selected]!.locals,
                    body := module.functions[selected]!.body }) index =
                  functionShapeAt module.functions index
                apply setThenPush_preserves_functionShape
                · exact below
                · exact selectedBelow
                · rfl
                · rfl
                · rfl
            · injection routed with outEq
              subst out
              change functionShapeAt ((module.functions.setIfInBounds selected
                { name := module.functions[selected]!.name,
                  params := module.functions[selected]!.params,
                  results := module.functions[selected]!.results,
                  locals := #[],
                  body := loadBody name slot kind (freshEvaluator module name) }).push
                { name := freshEvaluator module name,
                  params := module.functions[selected]!.params,
                  results := module.functions[selected]!.results,
                  locals := module.functions[selected]!.locals,
                  body := module.functions[selected]!.body }) index =
                functionShapeAt module.functions index
              apply setThenPush_preserves_functionShape
              · exact below
              · exact selectedBelow
              · rfl
              · rfl
              · rfl

/-- Cache routing never removes a function-table entry. -/
theorem routeOne_functionSize_le
    (module : Module) (name : Name) (out : Module)
    (routed : routeOne module name = .ok out) :
    module.functions.size ≤ out.functions.size := by
  by_cases sizeLe : module.functions.size ≤ out.functions.size
  · exact sizeLe
  · have shorter : out.functions.size < module.functions.size := Nat.lt_of_not_ge sizeLe
    have row := routeOne_preserves_functionShape module name out.functions.size out routed shorter
    have outAtNone : functionShapeAt out.functions out.functions.size = none := by
      simp [functionShapeAt]
    have sourceAtSome : functionShapeAt module.functions out.functions.size ≠ none := by
      intro sourceAtNone
      have functionAtNone : module.functions[out.functions.size]? = none := by
        cases functionAt : module.functions[out.functions.size]? with
        | none => rfl
        | some function => simp [functionShapeAt, functionAt] at sourceAtNone
      have sizeLe' := (Array.getElem?_eq_none_iff).mp functionAtNone
      exact (Nat.not_le_of_gt shorter) sizeLe'
    rw [outAtNone] at row
    exact False.elim (sourceAtSome row.symm)

private theorem routeList_preserves_functionShape (names : List Name)
    (module : Module) (out : Module) (index : Nat)
    (routed : names.foldlM routeOne module = .ok out)
    (below : index < module.functions.size) :
    functionShapeAt out.functions index = functionShapeAt module.functions index := by
  induction names generalizing module out with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at routed
      subst out
      rfl
  | cons name rest ih =>
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at routed
      cases step : routeOne module name with
      | error error => simp [step] at routed
      | ok next =>
          have restRouted : rest.foldlM routeOne next = .ok out := by
            simpa [step, pure, Except.pure, Bind.bind, Except.bind] using routed
          have nextBelow : index < next.functions.size :=
            Nat.lt_of_lt_of_le below (routeOne_functionSize_le module name next step)
          have restShape := ih next out restRouted nextBelow
          have stepShape := routeOne_preserves_functionShape module name index next step below
          exact restShape.trans stepShape

/-- The complete cache route preserves each source function signature at its
original function index, for every successful route. -/
theorem route_preserves_functionShape
    (module : Module) (names : Array Name) (index : Nat) (out : Module)
    (routed : route module names = .ok out)
    (below : index < module.functions.size) :
    functionShapeAt out.functions index = functionShapeAt module.functions index := by
  change names.foldlM routeOne module = .ok out at routed
  rw [← Array.foldlM_toList] at routed
  exact routeList_preserves_functionShape names.toList module out index routed below

end Fir.Wasm.Emit.CachedExport
