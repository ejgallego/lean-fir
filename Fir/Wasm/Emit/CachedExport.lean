import Fir.Wasm.Emit.Binary
import Fir.Wasm.RuntimeOpLaws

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

private def evaluatorSuffixStep (stem : Name) (n : Nat) (candidate : Name) : Nat :=
  match candidate with
  | .num parent i => if parent == stem then max n (i + 1) else n
  | _ => n

private theorem evaluatorSuffix_member_bound (used : Array Name) (stem : Name) (i : Nat)
    (member : Name.num stem i ∈ used) :
    i + 1 ≤ used.foldl (init := 0) (evaluatorSuffixStep stem) := by
  have memberList : Name.num stem i ∈ used.toList := by simpa using member
  obtain ⟨leftPart, rightPart, usedEq⟩ := List.mem_iff_append.mp memberList
  rw [← Array.foldl_toList]
  rw [usedEq, List.foldl_append, List.foldl_cons]
  have hit : i + 1 ≤ evaluatorSuffixStep stem (leftPart.foldl (evaluatorSuffixStep stem) 0)
      (.num stem i) := by
    simpa [evaluatorSuffixStep] using
      (Nat.le_max_right (leftPart.foldl (evaluatorSuffixStep stem) 0) (i + 1))
  have suffixMonotone : ∀ (xs : List Name) (start : Nat),
      start ≤ xs.foldl (evaluatorSuffixStep stem) start := by
    intro xs
    induction xs with
    | nil => intro start; exact Nat.le_refl _
    | cons candidate rest ih =>
        intro start
        simp only [List.foldl_cons]
        exact Nat.le_trans (by
          cases candidate with
          | anonymous => exact Nat.le_refl _
          | str parent part => exact Nat.le_refl _
          | num parent i =>
              cases same : parent == stem <;>
                simp [evaluatorSuffixStep, same] <;> omega) (ih _)
  exact Nat.le_trans hit (suffixMonotone rightPart
    (evaluatorSuffixStep stem (leftPart.foldl (evaluatorSuffixStep stem) 0) (.num stem i)))

/-- Fresh evaluator names do not collide with the functions or declaration
names used to choose them. -/
private theorem freshEvaluator_not_used (module : Module) (name : Name) :
    freshEvaluator module name ∉
      (module.functions.map (·.name) ++ module.imports.filterMap (·.declaration?)) := by
  let stem := evaluateName name
  let used := module.functions.map (·.name) ++ module.imports.filterMap (·.declaration?)
  change (if !used.contains stem then stem else
      .num stem (used.foldl (init := 0) (evaluatorSuffixStep stem))) ∉ used
  cases collision : used.contains stem with
  | false =>
    simp
    intro member
    have present : used.contains stem = true := Array.contains_eq_true_of_mem member
    rw [collision] at present
    contradiction
  | true =>
    simp
    intro member
    have bound := evaluatorSuffix_member_bound used stem
      (used.foldl (init := 0) (evaluatorSuffixStep stem)) member
    exact Nat.not_succ_le_self _ bound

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

private theorem setThenPush_preserves_cacheGuard
    (module : Module) (stepName target : Name) (index slot : Nat) (kind : AbiKind)
    (selectedBelow : index < module.functions.size)
    (targetRow : ∃ function ∈ module.functions, function.name = target)
    (guard : ∀ function ∈ module.functions, function.name = target →
      ∃ valueKind, function.results = #[valueKind] ∧
        RuntimeOp.cacheSet target valueKind ∈ module.runtimeOperations) :
    ∀ function ∈ (module.functions.setIfInBounds index
        { name := module.functions[index]!.name,
          params := module.functions[index]!.params,
          results := module.functions[index]!.results,
          locals := #[],
          body := loadBody stepName slot kind (freshEvaluator module stepName) }).push
        { name := freshEvaluator module stepName,
          params := module.functions[index]!.params,
          results := module.functions[index]!.results,
          locals := module.functions[index]!.locals,
          body := module.functions[index]!.body },
      function.name = target →
      ∃ valueKind, function.results = #[valueKind] ∧
        RuntimeOp.cacheSet target valueKind ∈ module.runtimeOperations := by
  intro function functionMember functionName
  rcases Array.mem_push.mp functionMember with fromUpdated | evaluatorEq
  · rcases Array.mem_or_eq_of_mem_setIfInBounds fromUpdated with oldMember | loadEq
    · exact guard function oldMember functionName
    · subst function
      have selectedMember : module.functions[index]! ∈ module.functions := by
        have ordinary : module.functions[index]? = some module.functions[index] :=
          Array.getElem?_eq_some_getElem module.functions index selectedBelow
        have bang : module.functions[index]? = some module.functions[index]! :=
          Array.getElem?_eq_some_getElem! module.functions index selectedBelow
        exact Array.mem_iff_getElem.mpr ⟨index, selectedBelow,
          Option.some.inj (ordinary.symm.trans bang)⟩
      have selectedMatches : module.functions[index]!.name = target := by
        simpa using functionName
      obtain ⟨valueKind, resultShape, operationMember⟩ :=
        guard module.functions[index]! selectedMember selectedMatches
      refine ⟨valueKind, ?_, operationMember⟩
      simp [resultShape]
  · subst function
    have targetUsed : target ∈
        (module.functions.map (·.name) ++ module.imports.filterMap (·.declaration?)) := by
      rcases targetRow with ⟨old, oldMember, oldName⟩
      have mapped : old.name ∈ module.functions.map (·.name) :=
        Array.mem_map_of_mem oldMember
      have mappedTarget : target ∈ module.functions.map (·.name) := by
        rw [oldName] at mapped
        exact mapped
      exact Array.mem_append.mpr (Or.inl mappedTarget)
    have freshEq : freshEvaluator module stepName = target := by
      simpa using functionName
    exact False.elim ((freshEvaluator_not_used module stepName) (freshEq.symm ▸ targetUsed))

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

def RouteNamesHaveRows (module : Module) (names : List Name) : Prop :=
  ∀ target ∈ names, ∃ function ∈ module.functions, function.name = target

def RouteNamesHaveCacheGuard (module : Module) (initializers : Array Name)
    (names : List Name) : Prop :=
  ∀ target ∈ names, target ∈ initializers →
    ∀ function ∈ module.functions, function.name = target →
      ∃ kind, function.results = #[kind] ∧
        RuntimeOp.cacheSet target kind ∈ module.runtimeOperations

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

/-- A route step cannot fail when every matching internal initializer already
has the singleton result and cache-set operation that the route installs. -/
theorem routeOne_success_of_guard
    (module : Module) (name : Name)
    (guard : ∀ function ∈ module.functions, function.name = name →
      ∃ kind, function.results = #[kind] ∧
        RuntimeOp.cacheSet name kind ∈ module.runtimeOperations) :
    ∃ out, routeOne module name = .ok out := by
  cases slotFound : module.initializers.findIdx? (· == name) with
  | none => exact ⟨module, by simp [routeOne, slotFound, pure, Except.pure]⟩
  | some slot =>
      cases functionFound : module.functions.findIdx? (·.name == name) with
      | none => exact ⟨module, by simp [routeOne, slotFound, functionFound, pure, Except.pure]⟩
      | some index =>
          obtain ⟨indexBelow, nameEq, _⟩ :=
            Array.findIdx?_eq_some_iff_getElem.mp functionFound
          have bangEq : module.functions[index]! = module.functions[index] := by
            have bang := Array.getElem?_eq_some_getElem! module.functions index indexBelow
            have ordinary := Array.getElem?_eq_some_getElem module.functions index indexBelow
            exact Option.some.inj (bang.symm.trans ordinary)
          have nameMatches : module.functions[index]!.name = name := by
            rw [bangEq]
            exact beq_iff_eq.mp nameEq
          have functionMember : module.functions[index]! ∈ module.functions := by
            have memberList : module.functions[index]! ∈ module.functions.toList := by
              rw [bangEq]
              exact Array.getElem_mem_toList indexBelow
            exact Array.mem_toList_iff.mp memberList
          obtain ⟨kind, resultShape, operationMember⟩ :=
            guard module.functions[index]! functionMember nameMatches
          have resultKind : singletonResult? module.functions[index]!.results = some kind := by
            rw [resultShape]
            rfl
          cases routeResult : routeOne module name with
          | error error =>
              simp [routeOne, slotFound, functionFound, resultKind, operationMember,
                pure, Except.pure] at routeResult
              split at routeResult
              · split at routeResult <;> cases routeResult
              · cases routeResult
          | ok out => exact ⟨out, rfl⟩

/-- A successful cache-route step does not change the required runtime-operation
table. -/
theorem routeOne_preserves_runtimeOperations
    (module : Module) (name : Name) (out : Module)
    (routed : routeOne module name = .ok out) :
    out.runtimeOperations = module.runtimeOperations := by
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
      | some index =>
          cases resultKind : singletonResult? module.functions[index]!.results with
          | none => simp [routeOne, slotFound, functionFound, resultKind] at routed
          | some kind =>
              cases operation : module.runtimeOperations.contains (.cacheSet name kind) with
              | false =>
                  have operationAbsent :
                      ¬ RuntimeOp.cacheSet name kind ∈ module.runtimeOperations := by
                    intro present
                    have contains : module.runtimeOperations.contains (.cacheSet name kind) = true :=
                      Array.contains_eq_true_of_mem present
                    rw [operation] at contains
                    contradiction
                  simp [routeOne, slotFound, functionFound, resultKind, operationAbsent] at routed
                  exfalso
                  change Except.error _ = Except.ok out at routed
                  cases routed
              | true =>
                  have operationPresent :
                      RuntimeOp.cacheSet name kind ∈ module.runtimeOperations :=
                    Array.mem_of_contains_eq_true operation
                  simp [routeOne, slotFound, functionFound, resultKind, operationPresent] at routed
                  split at routed
                  · split at routed <;> injection routed with outEq <;> subst out <;> rfl
                  · injection routed with outEq
                    subst out
                    rfl

/-- The cache route retains its initializer-name table. -/
theorem routeOne_preserves_initializers
    (module : Module) (name : Name) (out : Module)
    (routed : routeOne module name = .ok out) :
    out.initializers = module.initializers := by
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
      | some index =>
          cases resultKind : singletonResult? module.functions[index]!.results with
          | none => simp [routeOne, slotFound, functionFound, resultKind] at routed
          | some kind =>
              cases operation : module.runtimeOperations.contains (.cacheSet name kind) with
              | false =>
                  have operationAbsent :
                      ¬ RuntimeOp.cacheSet name kind ∈ module.runtimeOperations := by
                    intro present
                    have contains : module.runtimeOperations.contains (.cacheSet name kind) = true :=
                      Array.contains_eq_true_of_mem present
                    rw [operation] at contains
                    contradiction
                  simp [routeOne, slotFound, functionFound, resultKind, operationAbsent] at routed
                  exfalso
                  change Except.error _ = Except.ok out at routed
                  cases routed
              | true =>
                  have operationPresent :
                      RuntimeOp.cacheSet name kind ∈ module.runtimeOperations :=
                    Array.mem_of_contains_eq_true operation
                  simp [routeOne, slotFound, functionFound, resultKind, operationPresent] at routed
                  split at routed
                  · split at routed <;> injection routed with outEq <;> subst out <;> rfl
                  · injection routed with outEq
                    subst out
                    rfl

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
            have operationAbsent :
                ¬ RuntimeOp.cacheSet name kind ∈ module.runtimeOperations := by
              intro member
              have present : module.runtimeOperations.contains (.cacheSet name kind) = true :=
                Array.contains_eq_true_of_mem member
              rw [operation] at present
              contradiction
            simp [routeOne, slotFound, functionFound, resultKind, operationAbsent] at routed
            exfalso
            change Except.error _ = Except.ok out at routed
            cases routed
        | true =>
            have operationPresent :
                RuntimeOp.cacheSet name kind ∈ module.runtimeOperations :=
              Array.mem_of_contains_eq_true operation
            simp [routeOne, slotFound, functionFound, resultKind, operationPresent] at routed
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

private theorem routeOne_preserves_namedRow
    (module : Module) (name target : Name) (out : Module)
    (routed : routeOne module name = .ok out)
    (oldMember : ∃ function ∈ module.functions, function.name = target) :
    ∃ function ∈ out.functions, function.name = target := by
  obtain ⟨old, oldMember, oldName⟩ := oldMember
  obtain ⟨index, below, oldAt⟩ := Array.mem_iff_getElem.mp oldMember
  have rowShape := routeOne_preserves_functionShape module name index out routed below
  unfold functionShapeAt at rowShape
  have oldAt? : module.functions[index]? = some old := by
    simpa [oldAt] using Array.getElem?_eq_some_getElem module.functions index below
  rw [oldAt?] at rowShape
  cases newAt : out.functions[index]? with
  | none => simp [newAt] at rowShape
  | some current =>
      have sameShape : functionShape current = functionShape old :=
        Option.some.inj (by simpa [newAt] using rowShape)
      have sameName : current.name = old.name := by
        simpa [functionShape] using congrArg Prod.fst sameShape
      have outBelow : index < out.functions.size :=
        Nat.lt_of_lt_of_le below (routeOne_functionSize_le module name out routed)
      have currentAt : out.functions[index] = current :=
        Option.some.inj ((Array.getElem?_eq_some_getElem out.functions index outBelow).symm.trans newAt)
      exact ⟨current, Array.mem_iff_getElem.mpr ⟨index, outBelow, currentAt⟩,
        sameName.trans oldName⟩

private theorem routeOne_success_of_routeGuard
    (module : Module) (name : Name) (initializers : Array Name) (names : List Name)
    (rows : RouteNamesHaveRows module names)
    (guard : RouteNamesHaveCacheGuard module initializers names)
    (stepMember : name ∈ names)
    (initializersEq : module.initializers = initializers) :
    ∃ out, routeOne module name = .ok out := by
  cases slotFound : module.initializers.findIdx? (· == name) with
  | none => exact ⟨module, by simp [routeOne, slotFound, pure, Except.pure]⟩
  | some slot =>
      have stepInitializer : name ∈ initializers := by
        have inModule : name ∈ module.initializers := by
          obtain ⟨below, nameEq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp slotFound
          exact Array.mem_iff_getElem.mpr ⟨slot, below, beq_iff_eq.mp nameEq⟩
        simpa [initializersEq] using inModule
      have stepRow := rows name stepMember
      cases functionFound : module.functions.findIdx? (·.name == name) with
      | none =>
          have any : module.functions.any (fun function => function.name == name) = true :=
            Array.any_eq_true'.mpr (by
              obtain ⟨function, member, functionName⟩ := stepRow
              exact ⟨function, member, by simp [functionName]⟩)
          have foundIsSome :
              (module.functions.findIdx? (·.name == name)).isSome = true := by
            simpa [Array.findIdx?_isSome] using any
          rw [functionFound] at foundIsSome
          simp at foundIsSome
      | some index =>
          obtain ⟨selectedBelow, selectedNameEq, _⟩ :=
            Array.findIdx?_eq_some_iff_getElem.mp functionFound
          have selectedName : module.functions[index]!.name = name :=
            by
              have bangEq : module.functions[index]! = module.functions[index] := by
                exact Option.some.inj ((Array.getElem?_eq_some_getElem! module.functions index selectedBelow).symm.trans
                  (Array.getElem?_eq_some_getElem module.functions index selectedBelow))
              rw [bangEq]
              exact beq_iff_eq.mp selectedNameEq
          have selectedMember : module.functions[index]! ∈ module.functions := by
            have ordinary := Array.getElem?_eq_some_getElem module.functions index selectedBelow
            have bang := Array.getElem?_eq_some_getElem! module.functions index selectedBelow
            exact Array.mem_iff_getElem.mpr ⟨index, selectedBelow,
              Option.some.inj (ordinary.symm.trans bang)⟩
          obtain ⟨kind, resultShape, operationMember⟩ :=
            guard name stepMember stepInitializer module.functions[index]! selectedMember selectedName
          have resultKind : singletonResult? module.functions[index]!.results = some kind := by
            rw [resultShape]
            rfl
          exact routeOne_success_of_guard module name (by
            intro function member functionName
            exact guard name stepMember stepInitializer function member functionName)

/-- A successful route step preserves the existence of every requested
function row and the singleton/cache-operation facts for requested names that
were initializers at the start of the route. -/
private theorem routeOne_preserves_routeGuard
    (module : Module) (name : Name) (out : Module) (initializers : Array Name)
    (names : List Name)
    (rows : RouteNamesHaveRows module names)
    (guard : RouteNamesHaveCacheGuard module initializers names)
    (stepMember : name ∈ names)
    (initializersEq : module.initializers = initializers)
    (routed : routeOne module name = .ok out) :
    RouteNamesHaveRows out names ∧
      RouteNamesHaveCacheGuard out initializers names ∧ out.initializers = initializers := by
  have outInitializers : out.initializers = module.initializers :=
    routeOne_preserves_initializers module name out routed
  have outOps : out.runtimeOperations = module.runtimeOperations :=
    routeOne_preserves_runtimeOperations module name out routed
  have stepRow := rows name stepMember
  cases slotFound : module.initializers.findIdx? (· == name) with
  | none =>
      simp [routeOne, slotFound] at routed
      injection routed with outEq
      subst out
      exact ⟨rows, guard, initializersEq⟩
  | some slot =>
      have stepInitializer : name ∈ initializers := by
        have inModule : name ∈ module.initializers := by
          obtain ⟨below, nameEq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp slotFound
          exact Array.mem_iff_getElem.mpr ⟨slot, below, beq_iff_eq.mp nameEq⟩
        simpa [initializersEq] using inModule
      cases functionFound : module.functions.findIdx? (·.name == name) with
      | none =>
          have any : module.functions.any (fun function => function.name == name) = true :=
            Array.any_eq_true'.mpr (by
              obtain ⟨function, member, functionName⟩ := stepRow
              exact ⟨function, member, by simp [functionName]⟩)
          have foundIsSome :
              (module.functions.findIdx? (·.name == name)).isSome = true := by
            simpa [Array.findIdx?_isSome] using any
          rw [functionFound] at foundIsSome
          simp at foundIsSome
      | some index =>
          obtain ⟨selectedBelow, selectedNameEq, _⟩ :=
            Array.findIdx?_eq_some_iff_getElem.mp functionFound
          have selectedName : module.functions[index]!.name = name := by
            have bangEq : module.functions[index]! = module.functions[index] := by
              exact Option.some.inj ((Array.getElem?_eq_some_getElem! module.functions index selectedBelow).symm.trans
                (Array.getElem?_eq_some_getElem module.functions index selectedBelow))
            rw [bangEq]
            exact beq_iff_eq.mp selectedNameEq
          have selectedMember : module.functions[index]! ∈ module.functions := by
            have ordinary := Array.getElem?_eq_some_getElem module.functions index selectedBelow
            have bang := Array.getElem?_eq_some_getElem! module.functions index selectedBelow
            exact Array.mem_iff_getElem.mpr ⟨index, selectedBelow,
              Option.some.inj (ordinary.symm.trans bang)⟩
          obtain ⟨kind, resultShape, operationMember⟩ :=
            guard name stepMember stepInitializer module.functions[index]! selectedMember selectedName
          have resultKind : singletonResult? module.functions[index]!.results = some kind := by
            rw [resultShape]
            rfl
          have operationPresent : RuntimeOp.cacheSet name kind ∈ module.runtimeOperations :=
            operationMember
          have preservedRows : RouteNamesHaveRows out names := by
            intro target member
            exact routeOne_preserves_namedRow module name target out routed (rows target member)
          simp [routeOne, slotFound, functionFound, resultKind, operationPresent] at routed
          split at routed
          · split at routed
            · injection routed with outEq
              subst out
              exact ⟨rows, guard, initializersEq⟩
            · injection routed with outEq
              subst out
              constructor
              · exact preservedRows
              · constructor
                · intro target member inInitializers function functionMember functionName
                  have targetRow := rows target member
                  have targetGuard := guard target member inInitializers
                  obtain ⟨resultShape, operationMember⟩ :=
                    setThenPush_preserves_cacheGuard module name target index slot kind
                      selectedBelow targetRow targetGuard function functionMember functionName
                  exact ⟨resultShape, outOps ▸ operationMember⟩
                · simp [initializersEq]
          · injection routed with outEq
            subst out
            constructor
            · exact preservedRows
            · constructor
              · intro target member inInitializers function functionMember functionName
                have targetRow := rows target member
                have targetGuard := guard target member inInitializers
                obtain ⟨resultShape, operationMember⟩ :=
                  setThenPush_preserves_cacheGuard module name target index slot kind
                    selectedBelow targetRow targetGuard function functionMember functionName
                exact ⟨resultShape, outOps ▸ operationMember⟩
              · simp [initializersEq]

private theorem routeList_success_of_guard (names : List Name) (module : Module)
    (initializers : Array Name)
    (rows : RouteNamesHaveRows module names)
    (guard : RouteNamesHaveCacheGuard module initializers names)
    (initializersEq : module.initializers = initializers) :
    ∃ out, names.foldlM routeOne module = .ok out := by
  induction names generalizing module with
  | nil => exact ⟨module, rfl⟩
  | cons name rest ih =>
      have stepMember : name ∈ name :: rest := by simp
      obtain ⟨next, step⟩ := routeOne_success_of_routeGuard module name initializers
        (name :: rest) rows guard stepMember initializersEq
      have preserved := routeOne_preserves_routeGuard module name next initializers (name :: rest)
        rows guard stepMember initializersEq step
      obtain ⟨rowsNext, guardNext, nextInitializersEq⟩ := preserved
      have restRows : RouteNamesHaveRows next rest := by
        intro target member
        exact rowsNext target (by simp [member])
      have restGuard : RouteNamesHaveCacheGuard next initializers rest := by
        intro target member cached function functionMember functionName
        exact guardNext target (by simp [member]) cached function functionMember functionName
      obtain ⟨out, restRouted⟩ := ih next restRows restGuard nextInitializersEq
      refine ⟨out, ?_⟩
      simp only [List.foldlM_cons, Bind.bind, Except.bind, step]
      exact restRouted

/-- The full route succeeds when each requested name has an original function
row and every requested initializer row has one result and a registered
cache-set operation. -/
theorem route_success_of_guard (module : Module) (entries : Array Name)
    (rows : RouteNamesHaveRows module entries.toList)
    (guard : RouteNamesHaveCacheGuard module module.initializers entries.toList) :
    ∃ out, route module entries = .ok out := by
  obtain ⟨out, routed⟩ := routeList_success_of_guard entries.toList module module.initializers
    rows guard rfl
  exact ⟨out, by
    change entries.foldlM routeOne module = .ok out
    rw [← Array.foldlM_toList]
    exact routed⟩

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
