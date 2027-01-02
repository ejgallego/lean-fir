module

public import Fir.Wasm.Emit.Binary
meta import Fir.Wasm.Emit.Binary
import all Fir.Wasm.Validate

@[expose] public section

namespace Fir.Wasm.Emit.TailCall

open Lean
open Fir.Wasm

structure Result where
  module : Module
  rewrittenCalls : Nat

def sameFVar (left right : FVarId) : Bool :=
  left.name == right.name

def parameterAssignments (function : Function) : List Instruction :=
  function.params.toList.reverse.map fun (fvarId, _) => .localSet fvarId

def zeroValue : AbiKind → List Instruction
  | .object => [.i32Const .object 0]
  | .tagged => [.i32Const .tagged 0]
  | .tobject => [.i32Const .tobject 0]
  | .erased => [.i32Const .erased 0]
  | .reuseToken => [.i32Const .reuseToken 0]
  | .uint8 => [.i32Const .uint8 0]
  | .uint16 => [.i32Const .uint16 0]
  | .uint32 => [.i32Const .uint32 0]
  | .uint64 => [.i64Const .uint64 0]
  | .usize => [.i32Const .usize 0]
  | .float32 => [.i32Const .uint32 0, .f32ReinterpretI32 .float32]
  | .float => [.f64Const 0]

abbrev FVarNames := Std.HashSet Name

def functionLocalNames (function : Function) : FVarNames :=
  function.locals.foldl
    (init := Std.HashSet.emptyWithCapacity function.locals.size)
    fun names (fvarId, _) => names.insert fvarId.name

def containsFVar (fvarIds : FVarNames) (candidate : FVarId) : Bool :=
  fvarIds.contains candidate.name

def insertFVar (fvarIds : FVarNames) (candidate : FVarId) : FVarNames :=
  fvarIds.insert candidate.name

def intersectFVars (left right : FVarNames) : FVarNames :=
  left.fold
    (fun common name => if right.contains name then common.insert name else common)
    (Std.HashSet.emptyWithCapacity (min left.size right.size))

def isFunctionLocal (localNames : FVarNames) (candidate : FVarId) : Bool :=
  localNames.contains candidate.name

structure AssignmentFlow where
  fallthrough : Option FVarNames
  branches : List (FVarId × FVarNames) := []
  needsInitialization : FVarNames
  deriving Inhabited

def mergeAssigned : Option FVarNames → FVarNames → Option FVarNames
  | none, assigned => some assigned
  | some previous, assigned => some (intersectFVars previous assigned)

mutual

/--
Track locals definitely assigned on every reachable path and record any local
read before such an assignment. Structured branch states are consumed by their
target block or loop, so assignments after an early branch cannot make a local
look initialized on that path.
-/
def analyzeInstructions (localNames : FVarNames) :
    FVarNames → FVarNames → List Instruction → AssignmentFlow
  | assigned, needsInitialization, [] =>
      { fallthrough := some assigned, needsInitialization }
  | assigned, needsInitialization, instruction :: rest =>
      let instructionFlow :=
        analyzeInstruction localNames assigned needsInitialization instruction
      match instructionFlow.fallthrough with
      | none => instructionFlow
      | some assigned =>
          let restFlow := analyzeInstructions localNames assigned
            instructionFlow.needsInitialization rest
          { restFlow with
            branches := instructionFlow.branches ++ restFlow.branches }
termination_by _assigned _needsInitialization instructions => sizeOf instructions
decreasing_by all_goals simp_wf <;> omega

def analyzeInstruction (localNames : FVarNames)
    (assigned needsInitialization : FVarNames) :
    Instruction → AssignmentFlow
  | .localGet fvarId | .localGetObject fvarId =>
      if isFunctionLocal localNames fvarId && !containsFVar assigned fvarId then
        { fallthrough := some assigned
          needsInitialization := insertFVar needsInitialization fvarId }
      else
        { fallthrough := some assigned, needsInitialization }
  | .localSet fvarId =>
      if isFunctionLocal localNames fvarId then
        { fallthrough := some (insertFVar assigned fvarId), needsInitialization }
      else
        { fallthrough := some assigned, needsInitialization }
  | .block label body =>
      let bodyFlow := analyzeInstructions localNames assigned needsInitialization body
      let exits := bodyFlow.branches.filter fun (target, _) => sameFVar target label
      let escaping := bodyFlow.branches.filter fun (target, _) => !sameFVar target label
      let fallthrough := exits.foldl
        (fun fallthrough (_, branchAssigned) =>
          mergeAssigned fallthrough branchAssigned)
        bodyFlow.fallthrough
      { fallthrough, branches := escaping
        needsInitialization := bodyFlow.needsInitialization }
  | .loop label body =>
      let bodyFlow := analyzeInstructions localNames assigned needsInitialization body
      let escaping := bodyFlow.branches.filter fun (target, _) => !sameFVar target label
      { bodyFlow with branches := escaping }
  | .ifElse thenBody elseBody =>
      let thenFlow := analyzeInstructions localNames assigned needsInitialization thenBody
      let elseFlow := analyzeInstructions localNames assigned
        thenFlow.needsInitialization elseBody
      let fallthrough := match thenFlow.fallthrough, elseFlow.fallthrough with
        | none, none => none
        | some assigned, none | none, some assigned => some assigned
        | some thenAssigned, some elseAssigned =>
            some (intersectFVars thenAssigned elseAssigned)
      { fallthrough
        branches := thenFlow.branches ++ elseFlow.branches
        needsInitialization := elseFlow.needsInitialization }
  | .br label =>
      { fallthrough := none, branches := [(label, assigned)], needsInitialization }
  | .ret | .unreachable =>
      { fallthrough := none, needsInitialization }
  | _ => { fallthrough := some assigned, needsInitialization }
termination_by instruction => sizeOf instruction
decreasing_by all_goals simp_wf <;> omega
end

private theorem analyzeInstruction_simpleFallthrough_of_checked
    (localNames assigned needsInitialization : FVarNames)
    (context : CheckContext) (stack : OperandStack)
    (instruction : Instruction) (flow : Flow)
    (simple : instruction.hasSimpleFallthrough)
    (checked : checkInstruction context (some stack) instruction = .ok flow) :
    (analyzeInstruction localNames assigned needsInitialization instruction).fallthrough.isSome =
      flow.fallthrough.isSome := by
  have analyzedSome :
      (analyzeInstruction localNames assigned needsInitialization instruction).fallthrough.isSome =
        true := by
    cases instruction <;> simp only [Instruction.hasSimpleFallthrough] at simple
    all_goals try contradiction
    all_goals
      simp [analyzeInstruction]
      try split <;> rfl
  have checkedSome := Fir.Wasm.checkInstruction_fallthrough_some_of_simple
    context stack instruction simple flow checked
  rw [analyzedSome, checkedSome]

def localsNeedingInitialization (function : Function) : FVarNames :=
  let localNames := functionLocalNames function
  let empty := Std.HashSet.emptyWithCapacity function.locals.size
  (analyzeInstructions localNames empty empty function.body).needsInitialization

@[no_expose] def functionBodyFallsThrough (function : Function) : Bool :=
  let localNames := functionLocalNames function
  let empty := Std.HashSet.emptyWithCapacity function.locals.size
  (analyzeInstructions localNames empty empty function.body).fallthrough.isSome

/-- Restore the fresh zeroed locals observable at a real Wasm call boundary. -/
def localInitializations (function : Function) : List Instruction :=
  let needed := localsNeedingInitialization function
  function.locals.toList.flatMap fun (fvarId, kind) =>
    if containsFVar needed fvarId then
      zeroValue kind ++ [.localSet fvarId]
    else
      []

@[no_expose] def restartInstructions (function : Function) (loopLabel : FVarId) :
    List Instruction :=
  parameterAssignments function ++ localInitializations function ++ [.br loopLabel]

def boundLabels : List Instruction → List FVarId
  | [] => []
  | .block label body :: rest | .loop label body :: rest =>
      label :: (boundLabels body ++ boundLabels rest)
  | .ifElse thenBody elseBody :: rest =>
      boundLabels thenBody ++ boundLabels elseBody ++ boundLabels rest
  | _ :: rest => boundLabels rest
termination_by instructions => sizeOf instructions
decreasing_by all_goals simp_wf <;> omega

def containsLabel (candidate : FVarId) (instructions : List Instruction) : Bool :=
  (boundLabels instructions).any (sameFVar candidate)

private def nameOrdinal : Name → Nat
  | .num _ ordinal => ordinal
  | _ => 0

private def labelOrdinal (label : FVarId) : Nat := nameOrdinal label.name

private def maxLabelOrdinal : List FVarId → Nat
  | [] => 0
  | label :: rest => max (labelOrdinal label) (maxLabelOrdinal rest)

private theorem nameOrdinal_le_maxLabelOrdinal
    (label : FVarId) (labels : List FVarId) (present : label ∈ labels) :
    nameOrdinal label.name ≤ maxLabelOrdinal labels := by
  induction labels with
  | nil => simp at present
  | cons head tail ih =>
      simp only [List.mem_cons] at present
      rcases present with rfl | present
      · change nameOrdinal label.name ≤
          max (nameOrdinal label.name) (maxLabelOrdinal tail)
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih present) (Nat.le_max_right _ _)

@[no_expose] def freshLoopLabel (function : Function) : FVarId :=
  let stem := Name.str function.name "_firSelfTailLoop"
  let ordinal := maxLabelOrdinal (boundLabels function.body) + 1
  ⟨Name.num stem ordinal⟩

private theorem freshLoopLabel_not_contains (function : Function) :
    containsLabel (freshLoopLabel function) function.body = false := by
  by_cases h : containsLabel (freshLoopLabel function) function.body = true
  · simp only [containsLabel, List.any_eq_true] at h
    obtain ⟨label, hmem, hsame⟩ := h
    have heq : Name.num (Name.str function.name "_firSelfTailLoop")
        (maxLabelOrdinal (boundLabels function.body) + 1) = label.name := by
      simpa [freshLoopLabel, sameFVar] using hsame
    have hordinal := congrArg nameOrdinal heq
    have hbound := nameOrdinal_le_maxLabelOrdinal label
      (boundLabels function.body) hmem
    simp [nameOrdinal] at hordinal hbound
    omega
  · cases hval : containsLabel (freshLoopLabel function) function.body <;> simp_all

mutual

def rewriteInstructions (function : Function) (loopLabel : FVarId)
    (restart : List Instruction) :
    List Instruction → List Instruction × Nat
  | [.call (.declaration callee), .ret] =>
      if callee == function.name then
        (restart, 1)
      else
        ([.call (.declaration callee), .ret], 0)
  | [.call (.declaration callee), .localSet result,
      .localGet returned, .ret] =>
      if callee == function.name && sameFVar result returned &&
          function.results.size == 1 then
        (restart, 1)
      else
        ([.call (.declaration callee), .localSet result,
          .localGet returned, .ret], 0)
  | instruction :: rest =>
      let (instruction, instructionCount) :=
        rewriteInstruction function loopLabel restart instruction
      let (rest, restCount) := rewriteInstructions function loopLabel restart rest
      (instruction :: rest, instructionCount + restCount)
  | [] => ([], 0)
termination_by instructions => sizeOf instructions
decreasing_by all_goals simp_wf <;> omega

def rewriteInstruction (function : Function) (loopLabel : FVarId)
    (restart : List Instruction) :
    Instruction → Instruction × Nat
  | .block label body =>
      let (body, count) := rewriteInstructions function loopLabel restart body
      (.block label body, count)
  | .loop label body =>
      let (body, count) := rewriteInstructions function loopLabel restart body
      (.loop label body, count)
  | .ifElse thenBody elseBody =>
      let (thenBody, thenCount) :=
        rewriteInstructions function loopLabel restart thenBody
      let (elseBody, elseCount) :=
        rewriteInstructions function loopLabel restart elseBody
      (.ifElse thenBody elseBody, thenCount + elseCount)
  | instruction => (instruction, 0)
termination_by instruction => sizeOf instruction
decreasing_by all_goals simp_wf <;> omega
end

mutual

def containsDirectSelfTailCall (function : Function) :
    List Instruction → Bool
  | [.call (.declaration callee), .ret] => callee == function.name
  | [.call (.declaration callee), .localSet result,
      .localGet returned, .ret] =>
      callee == function.name && sameFVar result returned && function.results.size == 1
  | instruction :: rest =>
      instructionContainsDirectSelfTailCall function instruction ||
        containsDirectSelfTailCall function rest
  | [] => false
termination_by structural instructions => instructions

def instructionContainsDirectSelfTailCall (function : Function) :
    Instruction → Bool
  | .block _ body | .loop _ body => containsDirectSelfTailCall function body
  | .ifElse thenBody elseBody =>
      containsDirectSelfTailCall function thenBody ||
        containsDirectSelfTailCall function elseBody
  | _ => false
termination_by structural instruction => instruction

end

@[no_expose] def rewriteFunction (function : Function) : Function × Nat :=
  if !containsDirectSelfTailCall function function.body then
    (function, 0)
  else
    let loopLabel := freshLoopLabel function
    let restart := restartInstructions function loopLabel
    let (body, count) := rewriteInstructions function loopLabel restart function.body
    let bodyFallsThrough := functionBodyFallsThrough function
    -- A function may return by falling through with its result stack. The
    -- synthetic loop itself must fall through with its entry stack (empty),
    -- so make only a reachable original implicit return explicit inside the
    -- loop. An unreachable appended return can still fail Wasm binary
    -- validation when preceding structured control leaves an empty stack.
    let body := if bodyFallsThrough then body ++ [.ret] else body
    ({ function with body := [.loop loopLabel body] }, count)

/--
Turn direct self calls in Wasm tail position into parameter reassignment,
non-parameter-local reinitialization, and a branch to a structured
function-body loop. This keeps the standard Wasm MVP instruction set while
making native call-stack usage independent of the number of tail-recursive
steps. Reinitializing locals preserves the fresh zeroed locals supplied by a
real Wasm call.

The pass recognizes both the direct `call; return` form and Lean final LCNF's
single-result `call; local.set; local.get; return` round trip. It validates the
symbolic module on both sides of the rewrite.
-/
def eliminateDirectSelfCalls (module : Module) (validate : Bool := true) :
    Except String Result := do
  if validate then
    match Fir.Wasm.validateModule module with
    | .ok () => pure ()
    | .error error => throw s!"tail-call input module is invalid: {repr error}"
  let (functions, count) := module.functions.foldl
    (init := (#[], 0)) fun (functions, count) function =>
      let (function, rewritten) := rewriteFunction function
      (functions.push function, count + rewritten)
  let result := { module with functions }
  if validate then
    match Fir.Wasm.validateModule result with
    | .ok () => pure ()
    | .error error => throw s!"tail-call output module is invalid: {repr error}"
  return { module := result, rewrittenCalls := count }

/-- A successful checked run validates the original module before rewriting. -/
theorem validateInput_of_eliminateDirectSelfCalls
    {module : Module} {result : Result}
    (checked : eliminateDirectSelfCalls module true = .ok result) :
    Fir.Wasm.validateModule module = .ok () := by
  unfold eliminateDirectSelfCalls at checked
  simp only [ite_true, Bind.bind, Except.bind] at checked
  cases input : Fir.Wasm.validateModule module with
  | error error => simp [input] at checked
  | ok value => cases value; rfl

/-- Every output returned by the checked tail-call pass passed the module
validator after the rewrite. -/
theorem validateOutput_of_eliminateDirectSelfCalls
    {module : Module} {result : Result}
    (checked : eliminateDirectSelfCalls module true = .ok result) :
    Fir.Wasm.validateModule result.module = .ok () := by
  unfold eliminateDirectSelfCalls at checked
  simp only [ite_true, Bind.bind, Except.bind] at checked
  cases input : Fir.Wasm.validateModule module with
  | error error => simp [input] at checked
  | ok _ =>
      rw [input] at checked
      let folded := module.functions.foldl
        (init := (#[], 0)) fun (functions, count) function =>
          let (function, rewritten) := rewriteFunction function
          (functions.push function, count + rewritten)
      let outputModule := { module with functions := folded.1 }
      cases output : Fir.Wasm.validateModule outputModule with
      | error error => rw [output] at checked; cases checked
      | ok value =>
          rw [output] at checked
          injection checked with resultEq
          cases resultEq
          cases value
          simpa [outputModule, folded] using output

def argument : FVarId := ⟨`argument⟩
def resultLocal : FVarId := ⟨`result⟩
def scratchLocal : FVarId := ⟨`scratch⟩
def exampleName : Name := `tail_recursive_example

def exampleFunction : Function := {
  name := exampleName
  params := #[(argument, .uint32)]
  results := #[.uint32]
  locals := #[(resultLocal, .uint32), (scratchLocal, .uint32)]
  body := [
    .localGet argument,
    .i32Const .uint32 0,
    .i32Eq,
    .ifElse
      [.localGet scratchLocal, .ret]
      [.i32Const .uint32 1,
        .localSet scratchLocal,
        .localGet argument,
        .i32Const .uint32 1,
        .i32Sub,
        .call (.declaration exampleName),
        .localSet resultLocal,
        .localGet resultLocal,
        .ret]] }

def exampleModule : Module := {
  imports := #[]
  functions := #[exampleFunction]
  exports := #[exampleName]
  initializers := #[]
  runtimeOperations := #[] }

private def usizeArgument : FVarId := ⟨`usizeArgument⟩
private def usizeScratch : FVarId := ⟨`usizeScratch⟩
private def usizeExampleFunction : Function := {
  name := `usize_tail_recursive_example
  params := #[(usizeArgument, .usize)]
  results := #[]
  locals := #[(usizeScratch, .usize)]
  body := [
    .localGet usizeScratch,
    .localSet usizeArgument,
    .localGet usizeArgument,
    .call (.declaration `usize_tail_recursive_example),
    .ret] }

private def usizeExampleModule : Module := {
  imports := #[]
  functions := #[usizeExampleFunction]
  exports := #[`usize_tail_recursive_example]
  initializers := #[]
  runtimeOperations := #[] }

private def fallthroughExampleArgument : FVarId := ⟨`fallthroughExampleArgument⟩
private def fallthroughExampleFunction : Function := {
  name := `tail_recursive_fallthrough_example
  params := #[(fallthroughExampleArgument, .uint32)]
  results := #[.uint32]
  locals := #[]
  body := [
    .localGet fallthroughExampleArgument,
    .i32Eqz,
    .ifElse []
      [.localGet fallthroughExampleArgument,
        .call (.declaration `tail_recursive_fallthrough_example), .ret],
    .i32Const .uint32 0] }

private def fallthroughExampleModule : Module := {
  imports := #[]
  functions := #[fallthroughExampleFunction]
  exports := #[`tail_recursive_fallthrough_example]
  initializers := #[]
  runtimeOperations := #[] }

#guard match eliminateDirectSelfCalls exampleModule with
  | .ok result =>
      result.rewrittenCalls == 1 && match result.module.functions[0]!.body with
        | [.loop loopLabel
            [.localGet actualArgument, .i32Const .uint32 0, .i32Eq,
              .ifElse _ elseBody]] =>
            sameFVar actualArgument argument && elseBody ==
              [.i32Const .uint32 1,
                .localSet scratchLocal,
                .localGet argument,
                .i32Const .uint32 1,
                .i32Sub,
                .localSet argument,
                .i32Const .uint32 0,
                .localSet scratchLocal,
                .br loopLabel]
        | _ => false
  | .error _ => false

#guard zeroValue .object == [.i32Const .object 0]
#guard zeroValue .uint64 == [.i64Const .uint64 0]
#guard zeroValue .float32 == [.i32Const .uint32 0, .f32ReinterpretI32 .float32]
#guard zeroValue .float == [.f64Const 0]
#guard (localsNeedingInitialization exampleFunction).contains scratchLocal.name
#guard (validateModule usizeExampleModule).isOk
#guard match eliminateDirectSelfCalls usizeExampleModule with
  | .ok result => result.rewrittenCalls == 1 && (validateModule result.module).isOk
  | .error _ => false
#guard (validateModule fallthroughExampleModule).isOk
#guard !functionBodyFallsThrough exampleFunction
#guard functionBodyFallsThrough fallthroughExampleFunction
#guard match eliminateDirectSelfCalls fallthroughExampleModule with
  | .ok result => result.rewrittenCalls == 1 && (validateModule result.module).isOk
  | .error _ => false

/-! ### Header preservation and validation of the restart code -/

/-- Tail-call rewriting preserves the function's validation context.
Only its body field changes. -/
theorem rewriteFunction_preservesHeader (function : Function) :
    let rewritten := (rewriteFunction function).1
    rewritten.name = function.name ∧
      rewritten.params = function.params ∧
      rewritten.results = function.results ∧
      rewritten.locals = function.locals := by
  unfold rewriteFunction
  split <;> simp

private abbrev RuntimeOpState := Array RuntimeOp × Std.HashSet RuntimeOp
private abbrev collectRuntimeInstruction := Fir.Wasm.collectRuntimeOpsFrom.collectInstruction

private theorem collectRuntimeInstruction_localSet
    (state : RuntimeOpState) (localId : FVarId) :
    collectRuntimeInstruction state (.localSet localId) = state := by
  change Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state
    (.localSet localId) = state
  rw [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]

private theorem collectRuntimeInstruction_zeroValue
    (state : RuntimeOpState) (kind : AbiKind) :
    (zeroValue kind).foldl collectRuntimeInstruction state = state := by
  cases kind <;>
    simp [zeroValue, Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]

private theorem collectRuntimeInstructions_localSets
    (state : RuntimeOpState) (rows : List (FVarId × AbiKind)) :
    (rows.reverse.map fun entry => Instruction.localSet entry.1).foldl
      collectRuntimeInstruction state = state := by
  induction rows generalizing state with
  | nil => rfl
  | cons entry rest ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil]
      rw [List.foldl_append]
      simp only [List.foldl_cons]
      rw [collectRuntimeInstruction_localSet]
      exact ih state

private theorem collectRuntimeInstruction_initializations
    (state : RuntimeOpState) (needed : FVarNames)
    (locals : List (FVarId × AbiKind)) :
    ((locals.flatMap fun entry =>
      if containsFVar needed entry.1 then
        zeroValue entry.2 ++ [.localSet entry.1]
      else []).foldl collectRuntimeInstruction state) = state := by
  induction locals generalizing state with
  | nil => rfl
  | cons entry rest ih =>
      simp only [List.flatMap_cons, List.foldl_append]
      split <;> simp [collectRuntimeInstruction_zeroValue,
        collectRuntimeInstruction_localSet, ih]

private theorem collectRuntimeInstruction_br
    (state : RuntimeOpState) (label : FVarId) :
    collectRuntimeInstruction state (.br label) = state := by
  change Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state (.br label) = state
  rw [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]

private theorem restartInstructions_noRuntimeOps
    (state : RuntimeOpState) (function : Function) (loopLabel : FVarId) :
    (restartInstructions function loopLabel).foldl
      collectRuntimeInstruction state = state := by
  unfold restartInstructions parameterAssignments localInitializations
  simp only [List.foldl_append]
  rw [collectRuntimeInstructions_localSets]
  rw [collectRuntimeInstruction_initializations]
  exact collectRuntimeInstruction_br _ _

private theorem checkLocalSet_of_popKinds
    (context : CheckContext) (stack : OperandStack) (localId : FVarId)
    (kind : AbiKind) (remaining : OperandStack)
    (lookup : context.localKind? localId = some kind)
    (pop : popKinds context.function.name stack [kind] = .ok remaining) :
    checkInstruction context (some stack) (.localSet localId) =
      .ok { fallthrough := some remaining } := by
  rw [checkInstruction_unfold]; dsimp only
  simp [lookup, pop]
  rfl

private theorem checkInstructions_append
    (context : CheckContext) (stack? : Option OperandStack)
    (left right : List Instruction) :
    checkInstructions context stack? (left ++ right) = do
      let first ← checkInstructions context stack? left
      let tail ← checkInstructions context first.fallthrough right
      return { fallthrough := tail.fallthrough, branches := first.branches ++ tail.branches } := by
  induction left generalizing stack? with
  | nil =>
      simp only [List.nil_append, Fir.Wasm.checkInstructions_nil,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
      cases checked : checkInstructions context stack? right <;> rfl
  | cons instruction rest ih =>
      simp only [List.cons_append, checkInstructions_cons, ih]
      simp

private theorem popKinds_append_single
    (function : Name) (stackPrefix : OperandStack) (actual expected : AbiKind)
    (compatible : actual.leanCompatible expected = true) :
    popKinds function (stackPrefix ++ [actual]) [expected] = .ok stackPrefix := by
  simp [popKinds, stackMatches, compatible]
  rfl

private inductive KindsCompatible : OperandStack → List (FVarId × AbiKind) → Prop
  | nil : KindsCompatible [] []
  | cons {actual rest entry params}
      (head : actual.leanCompatible entry.2 = true)
      (tail : KindsCompatible rest params) :
      KindsCompatible (actual :: rest) (entry :: params)

private theorem checkInstructions_singleLocalSet
    (context : CheckContext) (stack : OperandStack) (localId : FVarId)
    (kind : AbiKind) (remaining : OperandStack)
    (lookup : context.localKind? localId = some kind)
    (pop : popKinds context.function.name stack [kind] = .ok remaining) :
    checkInstructions context (some stack) [.localSet localId] =
      .ok { fallthrough := some remaining } := by
  rw [Fir.Wasm.checkInstructions_cons]
  rw [checkLocalSet_of_popKinds context stack localId kind remaining lookup pop]
  simp only [Fir.Wasm.checkInstructions_nil, Bind.bind, Except.bind,
    Pure.pure, Except.pure]
  simp

private theorem checkParameterAssignments
    (context : CheckContext) (stackPrefix : OperandStack)
    (params : List (FVarId × AbiKind)) (actualKinds : List AbiKind)
    (compatible : KindsCompatible actualKinds params)
    (lookup : ∀ entry ∈ params, context.localKind? entry.1 = some entry.2) :
    checkInstructions context (some (stackPrefix ++ actualKinds))
      (params.reverse.map fun entry => Instruction.localSet entry.1) =
      .ok { fallthrough := some stackPrefix } := by
  induction params generalizing stackPrefix actualKinds with
  | nil =>
      cases actualKinds with
      | nil =>
          cases compatible
          simp [Fir.Wasm.checkInstructions_nil]
      | cons actual rest => cases compatible
  | cons entry rest ih =>
      cases actualKinds with
      | nil => cases compatible
      | cons actual actualRest =>
          cases compatible with
          | cons headCompatible restCompatible =>
              have entryLookup := lookup entry (by simp)
              have restLookup : ∀ item ∈ rest, context.localKind? item.1 = some item.2 :=
                fun item member => lookup item (by simp [member])
              simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
              rw [checkInstructions_append]
              have ih' : checkInstructions context
                  (some (stackPrefix ++ actual :: actualRest))
                  (rest.reverse.map fun item => Instruction.localSet item.1) =
                  .ok { fallthrough := some (stackPrefix ++ [actual]) } := by
                simpa using ih (stackPrefix ++ [actual]) actualRest restCompatible restLookup
              rw [ih']
              simp only [Bind.bind, Except.bind]
              rw [checkInstructions_singleLocalSet context (stackPrefix ++ [actual]) entry.1
                entry.2 stackPrefix entryLookup
                (popKinds_append_single context.function.name stackPrefix actual entry.2
                  headCompatible)]
              simp only [Pure.pure, Except.pure]
              rfl

private theorem checkParameterAssignments_none
    (context : CheckContext) (params : List (FVarId × AbiKind))
    (lookup : ∀ entry ∈ params, context.localKind? entry.1 = some entry.2) :
    checkInstructions context none
      (params.reverse.map fun entry => Instruction.localSet entry.1) =
      .ok { fallthrough := none } := by
  induction params with
  | nil => simp [Fir.Wasm.checkInstructions_nil]
  | cons entry rest ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [checkInstructions_append]
      have restLookup : ∀ item ∈ rest,
          context.localKind? item.1 = some item.2 :=
        fun item member => lookup item (by simp [member])
      rw [ih restLookup]
      simp only [Bind.bind, Except.bind]
      have entryChecked :
          checkInstructions context none [.localSet entry.1] =
            .ok { fallthrough := none } := by
        rw [checkInstructions_cons, checkInstruction_unfold]; dsimp only
        simp [checkInstructions_nil, Option.mapM,
          lookup entry (by simp), Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [entryChecked]
      rfl

private theorem checkZeroValue_stack
    (context : CheckContext) (stack : OperandStack) (kind : AbiKind) :
    checkInstructions context (some stack) (zeroValue kind) =
      .ok { fallthrough := some (stack ++ [kind]) } := by
  cases kind with
  | object | tagged | tobject | erased | reuseToken | uint8 | uint16 | uint32 | usize | uint64 | float =>
      simp only [zeroValue, checkInstructions_cons, checkInstructions_nil]
      rw [checkInstruction_unfold]; dsimp only
      simp [AbiKind.valueType, Bind.bind, Except.bind, Pure.pure, Except.pure] <;> rfl
  | float32 =>
    change checkInstructions context (some stack)
      [.i32Const .uint32 0, .f32ReinterpretI32 .float32] =
      .ok { fallthrough := some (stack ++ [.float32]) }
    rw [Fir.Wasm.checkInstructions_cons]
    have constantChecked :
        checkInstruction context (some stack) (.i32Const .uint32 0) =
          .ok { fallthrough := some (stack ++ [.uint32]) } := by
      rw [checkInstruction_unfold]; dsimp only
      simp [AbiKind.valueType, Pure.pure, Except.pure] <;> rfl
    rw [constantChecked]
    simp only [Bind.bind, Except.bind]
    have reinterpretChecked :
        checkInstruction context (some (stack ++ [.uint32]))
          (.f32ReinterpretI32 .float32) =
          .ok { fallthrough := some (stack ++ [.float32]) } := by
      rw [checkInstruction_unfold]; dsimp only
      simp [AbiKind.valueType, List.length_append,
        Pure.pure, Except.pure] <;> rfl
    rw [Fir.Wasm.checkInstructions_cons]
    rw [reinterpretChecked]
    simp [Fir.Wasm.checkInstructions_nil, Bind.bind, Except.bind,
      Pure.pure, Except.pure]

private theorem checkZeroValue_none
    (context : CheckContext) (kind : AbiKind) :
    checkInstructions context none (zeroValue kind) =
      .ok { fallthrough := none } := by
  cases kind <;> (
    simp only [zeroValue, checkInstructions_cons, checkInstructions_nil]
    repeat' (rw [checkInstruction_unfold]; dsimp only)
    simp [AbiKind.valueType, Bind.bind, Except.bind, Pure.pure, Except.pure])
  all_goals rfl

private theorem checkInstructions_singleLocalSet_none
    (context : CheckContext) (localId : FVarId) (kind : AbiKind)
    (lookup : context.localKind? localId = some kind) :
    checkInstructions context none [.localSet localId] =
      .ok { fallthrough := none } := by
  rw [checkInstructions_cons, checkInstruction_unfold]; dsimp only
  simp [checkInstructions_nil, lookup, Option.mapM, Bind.bind,
    Except.bind, Pure.pure, Except.pure]

private theorem checkLocalInitialization
    (context : CheckContext) (stack? : Option OperandStack)
    (entry : FVarId × AbiKind) (selected : FVarId → Bool)
    (lookup : context.localKind? entry.1 = some entry.2) :
    checkInstructions context stack?
      (if selected entry.1 then zeroValue entry.2 ++ [.localSet entry.1] else []) =
      .ok { fallthrough := stack? } := by
  by_cases initialized : selected entry.1 = true
  · rw [ite_eq_left initialized]
    cases stack? with
    | none =>
        rw [checkInstructions_append]
        rw [checkZeroValue_none]
        simp only [Bind.bind, Except.bind]
        rw [checkInstructions_singleLocalSet_none context entry.1 entry.2 lookup]
        simp only [Pure.pure, Except.pure]
        rfl
    | some stack =>
        rw [checkInstructions_append]
        rw [checkZeroValue_stack]
        simp only [Bind.bind, Except.bind]
        rw [checkInstructions_singleLocalSet context (stack ++ [entry.2]) entry.1
          entry.2 stack lookup
          (popKinds_append_single context.function.name stack entry.2 entry.2
            (by cases entry.2 <;> rfl))]
        simp only [Pure.pure, Except.pure]
        rfl
  · rw [ite_eq_right initialized]
    simp [Fir.Wasm.checkInstructions_nil]

private theorem checkLocalInitializationList
    (context : CheckContext) (stack? : Option OperandStack)
    (entries : List (FVarId × AbiKind)) (selected : FVarId → Bool)
    (lookup : ∀ entry ∈ entries, context.localKind? entry.1 = some entry.2) :
    checkInstructions context stack?
      (entries.flatMap fun entry =>
        if selected entry.1 then zeroValue entry.2 ++ [.localSet entry.1] else []) =
      .ok { fallthrough := stack? } := by
  induction entries with
  | nil => simp [Fir.Wasm.checkInstructions_nil]
  | cons entry rest ih =>
      change checkInstructions context stack?
        ((if selected entry.1 then zeroValue entry.2 ++ [.localSet entry.1] else []) ++
          (rest.flatMap fun item =>
            if selected item.1 then zeroValue item.2 ++ [.localSet item.1] else [])) = _
      rw [checkInstructions_append]
      have entryChecked := checkLocalInitialization context stack? entry selected
        (lookup entry (by simp))
      have restLookup : ∀ item ∈ rest,
          context.localKind? item.1 = some item.2 :=
        fun item member => lookup item (by simp [member])
      rw [entryChecked]
      simp only [Bind.bind, Except.bind]
      rw [ih restLookup]
      rfl

private theorem checkBranchToLoop
    (context : CheckContext) (stack? : Option OperandStack)
    (loopLabel : FVarId)
    (lookup : context.findLabel? loopLabel =
      some { fvarId := loopLabel, stack? := some [] })
    (stackEmpty : ∀ stack, stack? = some stack → stack = []) :
    checkInstructions context stack? [.br loopLabel] =
      .ok { fallthrough := none, branches := if stack?.isSome then [loopLabel] else [] } := by
  cases stack? with
  | none =>
      rw [checkInstructions_cons, checkInstruction_unfold]; dsimp only
      simp [checkInstructions_nil, lookup, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
  | some stack =>
      have stackIsEmpty := stackEmpty stack rfl
      subst stack
      rw [checkInstructions_cons, checkInstruction_unfold]; dsimp only
      simp [checkInstructions_nil, lookup, stackEquivalent,
        stackMatches, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem stackMatches_of_compatiblePairs
    (actual expected : OperandStack)
    (lengthEq : actual.length = expected.length)
    (compatible : ∀ left right, (left, right) ∈ actual.zip expected →
      left.leanCompatible right = true) :
    stackMatches actual expected = true := by
  unfold stackMatches
  simp only [Bool.and_eq_true]
  constructor
  · simp [lengthEq]
  · apply List.all_eq_true.mpr
    intro pair member
    rcases pair with ⟨left, right⟩
    exact compatible left right member

private theorem kindsCompatible_of_stackMatches
    (actualKinds : OperandStack) (params : List (FVarId × AbiKind))
    (matched : stackMatches actualKinds (params.map Prod.snd) = true) :
    KindsCompatible actualKinds params := by
  induction params generalizing actualKinds with
  | nil =>
      cases actualKinds with
      | nil => exact .nil
      | cons actual rest => simp [stackMatches] at matched
  | cons entry rest ih =>
      cases actualKinds with
      | nil => simp [stackMatches] at matched
      | cons actual actualRest =>
          have matchedParts := by simpa [stackMatches] using matched
          rcases matchedParts with ⟨lengthEq, headCompatible, tailCompatible⟩
          have lengthEq' : actualRest.length = (rest.map Prod.snd).length := by
            simpa using lengthEq
          have tailMatched : stackMatches actualRest (rest.map Prod.snd) = true :=
            stackMatches_of_compatiblePairs actualRest (rest.map Prod.snd)
              lengthEq' tailCompatible
          exact .cons headCompatible (ih actualRest tailMatched)

/-- The emitted restart sequence type checks from unreachable flow or from a
stack matching the function's parameter kinds. It always terminates the
current path and records a loop edge only for a reachable input stack. -/
private theorem restartInstructions_checked
    (context : CheckContext) (function : Function) (loopLabel : FVarId)
    (stack? : Option OperandStack)
    (parameterLookup : ∀ entry ∈ function.params.toList,
      context.localKind? entry.1 = some entry.2)
    (localLookup : ∀ entry ∈ function.locals.toList,
      context.localKind? entry.1 = some entry.2)
    (loopLookup : context.findLabel? loopLabel =
      some { fvarId := loopLabel, stack? := some [] })
    (stackMatchesParameters : ∀ actualKinds, stack? = some actualKinds →
      stackMatches actualKinds (function.params.toList.map Prod.snd) = true) :
    checkInstructions context stack? (restartInstructions function loopLabel) =
      .ok { fallthrough := none, branches := if stack?.isSome then [loopLabel] else [] } := by
  cases stack? with
  | none =>
      have parametersChecked :
          checkInstructions context none (parameterAssignments function) =
            .ok { fallthrough := none } := by
        unfold parameterAssignments
        exact checkParameterAssignments_none context function.params.toList parameterLookup
      have localsChecked :
          checkInstructions context none (localInitializations function) =
            .ok { fallthrough := none } := by
        unfold localInitializations
        exact checkLocalInitializationList context none function.locals.toList
          (fun id => containsFVar (localsNeedingInitialization function) id)
          localLookup
      have prefixChecked :
          checkInstructions context none
            (parameterAssignments function ++ localInitializations function) =
            .ok { fallthrough := none } := by
        rw [checkInstructions_append]
        rw [parametersChecked]
        simp only [Bind.bind, Except.bind]
        rw [localsChecked]
        rfl
      have branchChecked := checkBranchToLoop context none loopLabel loopLookup
        (by intro stack h; cases h)
      unfold restartInstructions
      rw [checkInstructions_append]
      rw [prefixChecked]
      simp only [Bind.bind, Except.bind]
      rw [branchChecked]
      rfl
  | some actualKinds =>
      have parametersChecked :
          checkInstructions context (some actualKinds) (parameterAssignments function) =
            .ok { fallthrough := some [] } := by
        simpa [parameterAssignments] using
          checkParameterAssignments context [] function.params.toList actualKinds
            (kindsCompatible_of_stackMatches actualKinds function.params.toList
              (stackMatchesParameters actualKinds rfl)) parameterLookup
      have localsChecked :
          checkInstructions context (some []) (localInitializations function) =
            .ok { fallthrough := some [] } := by
        unfold localInitializations
        exact checkLocalInitializationList context (some []) function.locals.toList
          (fun id => containsFVar (localsNeedingInitialization function) id)
          localLookup
      have prefixChecked :
          checkInstructions context (some actualKinds)
            (parameterAssignments function ++ localInitializations function) =
            .ok { fallthrough := some [] } := by
        rw [checkInstructions_append]
        rw [parametersChecked]
        simp only [Bind.bind, Except.bind]
        rw [localsChecked]
        rfl
      have branchChecked := checkBranchToLoop context (some []) loopLabel loopLookup
        (by intro stack h; cases h; rfl)
      unfold restartInstructions
      rw [checkInstructions_append]
      rw [prefixChecked]
      simp only [Bind.bind, Except.bind]
      rw [branchChecked]
      rfl

/-! ### Agreement of assignment analysis with validated control flow -/

private def FlowAgrees (a : AssignmentFlow) (f : Flow) : Prop :=
  a.fallthrough.isSome = f.fallthrough.isSome ∧
  a.branches.map Prod.fst = f.branches

private theorem simple_agrees (names assigned needs : FVarNames)
    (context : CheckContext) (stack : OperandStack) (op : Instruction)
    (flow : Flow) (simple : op.hasSimpleFallthrough)
    (ok : checkInstruction context (some stack) op = .ok flow) :
    FlowAgrees (analyzeInstruction names assigned needs op) flow := by
  refine ⟨analyzeInstruction_simpleFallthrough_of_checked names assigned needs
    context stack op flow simple ok, ?_⟩
  rw [checkInstruction_branches_nil_of_simple context _ op simple flow ok]
  cases op <;> simp only [Instruction.hasSimpleFallthrough] at simple
  all_goals try contradiction
  all_goals simp [analyzeInstruction] <;> split <;> rfl

private theorem escaping_eq (label : FVarId) (bs : List (FVarId × FVarNames)) :
    (bs.filter (fun (x, _) => !sameFVar x label)).map Prod.fst =
      (bs.map Prod.fst).filter (·.name != label.name) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.filter_cons, List.map_cons, sameFVar, bne]
    split <;> simp_all [sameFVar,bne]

private theorem exits_eq (label : FVarId) (bs : List (FVarId × FVarNames))
    (initial : Option FVarNames) :
    ((bs.filter fun (x, _) => sameFVar x label).foldl
      (fun acc (_, a) => mergeAssigned acc a) initial).isSome =
      (initial.isSome || (bs.map Prod.fst).any (·.name == label.name)) := by
  induction bs generalizing initial with
  | nil => simp
  | cons b bs ih =>
    simp only [List.filter_cons, List.map_cons, List.any_cons]
    split
    next matched =>
      rw [List.foldl_cons, ih]
      simp only [sameFVar] at matched
      cases initial <;> simp [mergeAssigned,matched]
    next missed =>
      rw [ih]
      have neg : (b.1.name == label.name) = false := Bool.eq_false_iff.mpr missed
      rw [neg]
      rfl

private theorem join_agrees {a : AssignmentFlow} {f : Flow} (ok : FlowAgrees a f)
    (label : FVarId) (stack : OperandStack) :
    FlowAgrees
      { fallthrough := (a.branches.filter fun (x, _) => sameFVar x label).foldl
          (fun acc (_, s) => mergeAssigned acc s) a.fallthrough
        branches := a.branches.filter fun (x, _) => !sameFVar x label
        needsInitialization := a.needsInitialization }
      { fallthrough := if f.fallthrough.isSome || f.branches.any (·.name == label.name)
          then some stack else none
        branches := f.branches.filter (·.name != label.name) } := by
  simp only [FlowAgrees, exits_eq, escaping_eq, ok.1, ok.2]
  split <;> simp_all

private theorem checkBind {α β : Type} {act : Except SymbolicError α}
    {k : α → Except SymbolicError β} {b : β}
    (ok : (act >>= k) = .ok b) : ∃ a, act = .ok a ∧ k a = .ok b := by
  cases act with
  | error => cases ok
  | ok a => exact ⟨a,rfl,ok⟩

private theorem block_agrees {a : AssignmentFlow}
    {context : CheckContext} {stack : OperandStack} {flow inside : Flow}
    {label : FVarId} {body : List Instruction}
    (inner : checkInstructions
      {context with labels := ⟨label,some stack⟩ :: context.labels} (some stack) body = .ok inside)
    (matchBody : FlowAgrees a inside)
    (ok : checkInstruction context (some stack) (.block label body) = .ok flow) :
    FlowAgrees
      { fallthrough := (a.branches.filter fun (x, _) => sameFVar x label).foldl
          (fun acc (_, s) => mergeAssigned acc s) a.fallthrough
        branches := a.branches.filter fun (x, _) => !sameFVar x label
        needsInitialization := a.needsInitialization } flow := by
  have good := join_agrees matchBody label stack
  rw [checkInstruction_unfold] at ok
  dsimp only at ok
  cases fall : inside.fallthrough with
  | none =>
    simp only [inner, fall, bind, Except.bind, pure, Except.pure] at ok
    cases ok
    simpa only [fall, Option.isSome_none] using good
  | some out =>
    cases val : stackEquivalent out stack <;>
      simp only [inner, fall, val, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure] at ok <;> cases ok
    simpa only [fall, Option.isSome_some] using good

private theorem loop_agrees {a : AssignmentFlow}
    {context : CheckContext} {stack : OperandStack} {flow inside : Flow}
    {label : FVarId} {body : List Instruction}
    (inner : checkInstructions
      {context with labels := ⟨label,some stack⟩ :: context.labels} (some stack) body = .ok inside)
    (matchBody : FlowAgrees a inside)
    (ok : checkInstruction context (some stack) (.loop label body) = .ok flow) :
    FlowAgrees {a with branches := a.branches.filter fun (x, _) => !sameFVar x label}
      flow := by
  rw [checkInstruction_unfold] at ok
  dsimp only at ok
  cases fall : inside.fallthrough with
  | none =>
    simp only [inner, fall, bind, Except.bind, pure, Except.pure] at ok
    cases ok
    simp [FlowAgrees, matchBody.1, matchBody.2, escaping_eq, fall]
  | some out =>
    cases val : stackEquivalent out stack <;>
      simp only [inner, fall, val, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure] at ok <;> cases ok
    simp [FlowAgrees, matchBody.1, matchBody.2, escaping_eq, fall]

private theorem merge_some (name : Name) {l r merged : Option OperandStack}
    (ok : mergeFallthrough name l r = .ok merged) :
    merged.isSome = (l.isSome || r.isSome) := by
  cases l <;> cases r <;> try (cases ok; rfl)
  simp only [mergeFallthrough] at ok
  split at ok <;> cases ok
  rfl

private theorem alternatives_agree {a b : AssignmentFlow}
    {left right : Flow} {out : Option OperandStack}
    (goodL : FlowAgrees a left) (goodR : FlowAgrees b right) (name : Name)
    (merge : mergeFallthrough name left.fallthrough right.fallthrough = .ok out) :
    FlowAgrees
      { fallthrough := match a.fallthrough, b.fallthrough with
        | none, none => none
        | some x, none | none, some x => some x
        | some x, some y => some (intersectFVars x y)
        branches := a.branches ++ b.branches
        needsInitialization := b.needsInitialization }
      { fallthrough := out, branches := left.branches ++ right.branches } := by
  constructor
  · simp only [merge_some name merge, ← goodL.1, ← goodR.1]
    cases a.fallthrough <;> cases b.fallthrough <;> rfl
  · simp [goodL.2,goodR.2]

private theorem instruction_agrees (names assigned needs : FVarNames)
    (context : CheckContext) (stack : OperandStack) (op : Instruction) (flow : Flow)
    (ok : checkInstruction context (some stack) op = .ok flow)
    (children : ∀ (body : List Instruction), sizeOf body < sizeOf op →
      ∀ (ctx : CheckContext) (s : OperandStack) (sub : Flow),
        checkInstructions ctx (some s) body = .ok sub →
        ∀ (need : FVarNames), FlowAgrees (analyzeInstructions names assigned need body) sub) :
    FlowAgrees (analyzeInstruction names assigned needs op) flow := by
  by_cases simple : op.hasSimpleFallthrough
  · exact simple_agrees names assigned needs context stack op flow simple ok
  cases op
  case block label body =>
    have result := ok
    rw [checkInstruction_unfold] at result; dsimp only at result
    obtain ⟨g,inner,_⟩ := checkBind result
    rw [analyzeInstruction]
    exact block_agrees inner (children body (by simp; omega) _ _ _ inner needs) ok
  case loop label body =>
    have result := ok
    rw [checkInstruction_unfold] at result; dsimp only at result
    obtain ⟨g,inner,_⟩ := checkBind result
    rw [analyzeInstruction]
    exact loop_agrees inner (children body (by simp; omega) _ _ _ inner needs) ok
  case ifElse l r =>
    rw [checkInstruction_unfold] at ok; dsimp only at ok
    obtain ⟨branch,cond,ok⟩ := checkBind ok
    obtain ⟨input,rfl⟩ : ∃ s, branch = some s := by
      cases pop : popKinds context.function.name stack [.uint32] with
      | error => simp [Option.mapM, pop, Functor.map, Except.map] at cond
      | ok s => exact ⟨s,by simpa [Option.mapM, pop, Functor.map, Except.map] using cond.symm⟩
    obtain ⟨left,lok,ok⟩ := checkBind ok
    obtain ⟨right,rok,ok⟩ := checkBind ok
    obtain ⟨merged,combine,ok⟩ := checkBind ok
    have al := children l (by simp;omega) context input left lok needs
    have ar := children r (by simp;omega) context input right rok
      (analyzeInstructions names assigned needs l).needsInitialization
    have agree := alternatives_agree al ar context.function.name combine
    rw [analyzeInstruction]
    cases merged with
    | none => cases ok; exact agree
    | some result =>
      simp only at ok
      split at ok <;> cases ok
      exact agree
  case ret =>
    rw [checkInstruction_unfold] at ok; dsimp only at ok
    split at ok <;> cases ok
    simp [FlowAgrees, analyzeInstruction]
  case unreachable =>
    cases ok
    simp [FlowAgrees, analyzeInstruction]
  case br label =>
    rw [checkInstruction_unfold] at ok; dsimp only at ok
    split at ok
    · rename_i target _
      repeat' split at ok
      all_goals try contradiction
      all_goals cases ok
      simp [FlowAgrees, analyzeInstruction]
    · cases ok
  all_goals exact False.elim (simple trivial)

private theorem instructions_agree (names assigned needs : FVarNames)
    (context : CheckContext) (stack : OperandStack) (code : List Instruction) (flow : Flow)
    (ok : checkInstructions context (some stack) code = .ok flow) :
    FlowAgrees (analyzeInstructions names assigned needs code) flow := by
  cases code with
  | nil =>
    rw [checkInstructions_nil] at ok
    cases ok
    simp [FlowAgrees, analyzeInstructions]
  | cons op rest =>
    rw [checkInstructions_cons] at ok
    obtain ⟨head,first,ok⟩ := checkBind ok
    obtain ⟨tail,last,eq⟩ := checkBind ok
    cases eq
    have h := instruction_agrees names assigned needs context stack op head first
      (fun body smaller ctx s f checked news =>
        instructions_agree names assigned news ctx s body f checked)
    let a := analyzeInstruction names assigned needs op
    rw [analyzeInstructions]
    cases fall : head.fallthrough with
    | none =>
      rw [fall] at last
      have no := checkInstructions_branches_nil_of_unreachable context rest tail last
      have ends := checkInstructions_fallthrough_none_of_unreachable context rest tail last
      have stop : a.fallthrough = none := by
        have := h.1
        rw [fall] at this
        simpa [a] using this
      dsimp only [a] at stop
      simp only [stop,FlowAgrees,no,ends,List.append_nil,h.2,Option.isSome_none]
      exact ⟨trivial,trivial⟩
    | some s =>
      rw [fall] at last
      have continues : ∃ locals, a.fallthrough = some locals := by
        have := h.1
        rw [fall] at this
        exact Option.isSome_iff_exists.mp this
      obtain ⟨locals,go⟩ := continues
      have t := instructions_agree names locals a.needsInitialization context s rest tail last
      dsimp only [a] at go t
      simp only [go, FlowAgrees, List.map_append, h.2, t.1, t.2]
      exact ⟨trivial,trivial⟩
termination_by sizeOf code
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

/-- The actual optimizer's decision to append a return agrees with the
validator on every successfully checked function body. -/
private theorem functionBodyFallsThrough_of_checked
    {idx : CheckIndex} {m : Module} {f : Function} {flow : Flow}
    (checked : checkInstructions (validationContext idx m f) (some []) f.body = .ok flow) :
    functionBodyFallsThrough f = flow.fallthrough.isSome := by
  unfold functionBodyFallsThrough
  exact (instructions_agree _ _ _ _ _ _ _ checked).1

/-! ### Label preservation and validation of the enclosing loop -/

private theorem labels_cons (op : Instruction) (rest : List Instruction) :
    collectLabels (op :: rest) = collectLabelsInstruction op ++ collectLabels rest := by
  rw [collectLabels_eq_flatMap, collectLabels_eq_flatMap rest, List.flatMap_cons]

private theorem labels_append (a b : List Instruction) :
    collectLabels (a ++ b) = collectLabels a ++ collectLabels b := by
  simp only [collectLabels_eq_flatMap, List.flatMap_append]

private theorem labels_bound (ops : List Instruction) :
    boundLabels ops = collectLabels ops := by
  cases ops with
  | nil => rw [boundLabels, collectLabels_eq_flatMap]; rfl
  | cons op rest =>
    rw [labels_cons]
    have tail := labels_bound rest
    cases op
    case block name body | loop name body =>
      rw [boundLabels,collectLabelsInstruction,tail,labels_bound body]
      rfl
    case ifElse a b =>
      rw [boundLabels, collectLabelsInstruction, tail, labels_bound a, labels_bound b]
    all_goals simp [boundLabels, collectLabelsInstruction, tail]
termination_by sizeOf ops
decreasing_by all_goals simp_wf <;> omega

private theorem loop_label_fresh (f : Function) :
    freshLoopLabel f ∉ collectLabels f.body := by
  intro member
  have fresh := freshLoopLabel_not_contains f
  unfold containsLabel at fresh
  rw [labels_bound] at fresh
  have hit : (collectLabels f.body).any (sameFVar (freshLoopLabel f)) = true :=
    List.any_eq_true.mpr
    ⟨freshLoopLabel f, member, by simp [sameFVar]⟩
  rw [fresh] at hit
  contradiction

private theorem restart_no_labels (f : Function) (label : FVarId) :
    collectLabels (restartInstructions f label) = [] := by
  unfold restartInstructions parameterAssignments localInitializations
  rw [labels_append, labels_append]
  have params : ∀ xs : List (FVarId × AbiKind),
      collectLabels (xs.map fun p => .localSet p.1) = [] := by
    intro xs
    induction xs with
    | nil => rw [collectLabels_eq_flatMap]; rfl
    | cons p ps ih => simp [labels_cons, collectLabelsInstruction, ih]
  have zeros : ∀ k, collectLabels (zeroValue k) = [] := by
    intro k
    cases k <;> simp [collectLabels_eq_flatMap, collectLabelsInstruction, zeroValue]
  have locals : ∀ xs : List (FVarId × AbiKind), ∀ needed : FVarNames,
      collectLabels (xs.flatMap fun entry =>
        if containsFVar needed entry.1 then zeroValue entry.2 ++ [.localSet entry.1]
        else []) = [] := by
    intro xs needed
    induction xs with
    | nil => rw [collectLabels_eq_flatMap]; rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, labels_append, ih]
      split
      · rw [labels_append, zeros]
        simp [collectLabels_eq_flatMap, collectLabelsInstruction]
      · rw [collectLabels_eq_flatMap]; rfl
  dsimp only
  rw [params,locals]
  simp [collectLabels_eq_flatMap, collectLabelsInstruction]

set_option maxHeartbeats 1500000 in
private theorem rewrite_labels (f : Function) (label : FVarId) (code : List Instruction) :
    let restart := restartInstructions f label
    collectLabels (rewriteInstructions f label restart code).1 = collectLabels code := by
  let restart := restartInstructions f label
  change collectLabels (rewriteInstructions f label restart code).1 = _
  rw [rewriteInstructions.eq_def]
  split
  · split
    · change collectLabels (restartInstructions f label) = _
      rw [restart_no_labels]
      simp [collectLabels_eq_flatMap, collectLabelsInstruction]
    · rfl
  · split
    · change collectLabels (restartInstructions f label) = _
      rw [restart_no_labels]
      simp [collectLabels_eq_flatMap, collectLabelsInstruction]
    · rfl
  · rename_i op rest miss₁ miss₂
    clear miss₁ miss₂
    have tail : collectLabels (rewriteInstructions f label restart rest).1 = collectLabels rest :=
      rewrite_labels f label rest
    have head : collectLabelsInstruction (rewriteInstruction f label restart op).1 =
        collectLabelsInstruction op := by
      cases op
      case block name body | loop name body =>
        simp only [rewriteInstruction, collectLabelsInstruction]
        exact congrArg (List.cons name) (rewrite_labels f label body)
      case ifElse a b =>
        simp only [rewriteInstruction, collectLabelsInstruction]
        dsimp only [restart]
        rw [show collectLabels (rewriteInstructions f label (restartInstructions f label) a).1 = _ from
              rewrite_labels f label a,
            show collectLabels (rewriteInstructions f label (restartInstructions f label) b).1 = _ from
              rewrite_labels f label b]
      all_goals simp only [rewriteInstruction]
    simp only [labels_cons, head, tail]
  · rfl
termination_by sizeOf code
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem checkFinalReturn {ctx : CheckContext} {stk : Option OperandStack}
    {ops : List Instruction} {fl : Flow} {s : OperandStack}
    (ok : checkInstructions ctx stk ops = .ok fl)
    (fall : fl.fallthrough = some s) (matchesResult : stackMatches s ctx.function.results.toList = true) :
    checkInstructions ctx stk (ops ++ [.ret]) =
      .ok { fallthrough := none, branches := fl.branches } := by
  induction ops generalizing stk fl with
  | nil =>
    rw [checkInstructions_nil] at ok
    cases ok
    change stk = some s at fall
    cases fall
    simp only [List.nil_append]
    rw [checkInstructions_cons, checkInstruction_unfold]; dsimp only
    simp [checkInstructions_nil, matchesResult]
  | cons op rest ih =>
    rw [checkInstructions_cons] at ok
    obtain ⟨head,first,ok⟩ := checkBind ok
    obtain ⟨tail,last,eq⟩ := checkBind ok
    cases eq
    rw [List.cons_append, checkInstructions_cons,first]
    simp only [bind,Except.bind,ih last fall]
    rfl

private theorem checkWrapper {ctx : CheckContext} {label : FVarId}
    {body : List Instruction} {fl : Flow}
    (checked : checkInstructions {ctx with labels := ⟨label,some []⟩ :: ctx.labels}
      (some []) body = .ok fl)
    (noFall : fl.fallthrough = none)
    (onlyRestart : ∀ b ∈ fl.branches, b.name = label.name) :
    checkInstructions ctx (some []) [.loop label body] =
      .ok {fallthrough := none, branches := []} := by
  have caught : fl.branches.filter (·.name != label.name) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b mem
    simp [onlyRestart b mem]
  rw [checkInstructions_cons, checkInstruction_unfold]; dsimp only
  simp only [checked, bind, Except.bind, noFall, caught]
  rfl

/-! ### The validated tail has exactly the parameter stack -/

private def ReturnTail (ctx : CheckContext) (tail : List Instruction) : Prop :=
  ∀ {stk : Option OperandStack} {fl : Flow}, checkInstructions ctx stk tail = .ok fl →
    fl = {fallthrough := none} ∧
    ∀ s, stk = some s → s.length = ctx.function.results.size

private theorem popShape {n : Name} {s args rest : OperandStack}
    (ok : popKinds n s args = .ok rest) :
    s.length = rest.length + args.length ∧ (rest.length = 0 → stackMatches s args = true) := by
  unfold popKinds at ok
  split at ok
  · contradiction
  rename_i enough
  simp only at ok
  split at ok
  · rename_i matched
    have eq : s.take (s.length - args.length) = rest := Except.ok.inj ok
    rw [← eq, List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
    refine ⟨by omega,?_⟩
    intro zero
    simpa [zero] using matched
  · contradiction

private theorem retHeight (ctx : CheckContext) : ReturnTail ctx [.ret] := by
  intro stk fl ok
  rw [checkInstructions_cons] at ok
  obtain ⟨op,first,ok⟩ := checkBind ok
  rw [checkInstructions_nil] at ok
  cases stk with
  | none =>
    have eq : op = {fallthrough := none} := (Except.ok.inj first).symm
    subst op
    cases ok
    exact ⟨rfl, by simp⟩
  | some s =>
    rw [checkInstruction_unfold] at first; dsimp only at first
    cases matched : stackMatches s ctx.function.results.toList with
    | false => simp [matched,bind,Except.bind] at first
    | true =>
      have eq : op = {fallthrough := none} := by
        simp [matched,pure,Except.pure] at first
        exact first.symm
      subst op
      cases ok
      refine ⟨rfl,?_⟩
      intro t ht
      cases ht
      simpa using (Bool.and_eq_true_iff.mp matched).1

private theorem roundTripHeight (ctx : CheckContext) (x : FVarId) :
    ReturnTail ctx [.localSet x, .localGet x, .ret] := by
  intro stk fl ok
  rw [checkInstructions_cons] at ok
  obtain ⟨stored,setOk,ok⟩ := checkBind ok
  obtain ⟨rest,ok,done⟩ := checkBind ok
  rw [checkInstructions_cons] at ok
  obtain ⟨loaded,getOk,ok⟩ := checkBind ok
  obtain ⟨final,retOk,more⟩ := checkBind ok
  obtain ⟨rfl,height⟩ := retHeight ctx retOk
  cases more
  cases done
  have noStore := checkInstruction_branches_nil_of_simple _ _ _ (by trivial) _ setOk
  have noLoad := checkInstruction_branches_nil_of_simple _ _ _ (by trivial) _ getOk
  refine ⟨by simp only [noStore,noLoad]; rfl,?_⟩
  intro s hs
  subst stk
  rw [checkInstruction_unfold] at setOk; dsimp only at setOk
  rw [checkInstruction_unfold] at getOk; dsimp only at getOk
  cases lookup : ctx.localKind? x with
  | none => simp [lookup] at setOk
  | some k =>
    cases pop : popKinds ctx.function.name s [k] with
    | error =>
      simp only [lookup,pop,Option.mapM] at setOk
      contradiction
    | ok remaining =>
      simp only [lookup,pop,Option.mapM] at setOk
      cases setOk
      simp only [lookup, Option.map_some] at getOk
      cases getOk
      have size := height (remaining ++ [k]) rfl
      rw [(popShape pop).1]
      simpa using size

/-- Returning the declared number of results forces every operand
below this self-call's arguments to have been consumed already. -/
private theorem tailArguments {ctx : CheckContext} {f : Function}
    {stk : Option OperandStack} {fl : Flow} {tail : List Instruction}
    (self : ctx.callSignature? (.declaration f.name) = some f.signature)
    (same : ctx.function.results = f.results) (returns : ReturnTail ctx tail)
    (ok : checkInstructions ctx stk (.call (.declaration f.name) :: tail) = .ok fl) :
    fl = {fallthrough := none} ∧
    ∀ s, stk = some s → stackMatches s (f.params.toList.map Prod.snd) = true := by
  rw [checkInstructions_cons] at ok
  obtain ⟨call,head,ok⟩ := checkBind ok
  obtain ⟨rest,last,eq⟩ := checkBind ok
  obtain ⟨rfl,height⟩ := returns last
  cases eq
  have no := checkInstruction_branches_nil_of_simple _ _ _ (by trivial) _ head
  refine ⟨by simp only [no]; rfl,?_⟩
  intro s hs
  subst stk
  rw [checkInstruction_unfold] at head; dsimp only at head
  cases pop : popKinds ctx.function.name s f.signature.params.toList with
  | error =>
    simp only [self, Option.mapM, pop] at head
    contradiction
  | ok remaining =>
    simp only [self, Option.mapM, pop] at head
    cases head
    have size := height (remaining ++ f.signature.results.toList) rfl
    simp only [List.length_append, Array.length_toList, Function.signature, same] at size
    have matchesArgs := (popShape pop).2 (by omega)
    simpa only [Function.signature, Array.toList_map] using matchesArgs

private abbrev insideRestart (m : Module) (f : Function) : CheckContext :=
  {validationContext m.checkIndex m f with labels := [⟨freshLoopLabel f, some []⟩]}

private abbrev rewrittenCode (f : Function) : List Instruction :=
  (rewriteInstructions f (freshLoopLabel f)
    (restartInstructions f (freshLoopLabel f)) f.body).1

/-- Once the nested rewrite preserves normal exit and introduces only
restart branches at outermost depth, the enclosing loop passes every
function check. The explicit return depends on the actual optimizer
decision and the result check of the original function. -/
private theorem validateRewriteOfTransfer (m : Module) (f : Function)
    (valid : validateFunction m f = .ok ())
    (transfer : ∀ before, checkInstructions (insideRestart m f) (some []) f.body = .ok before →
      before.branches = [] →
      ∃ after, checkInstructions (insideRestart m f) (some []) (rewrittenCode f) = .ok after ∧
        before.fallthrough = after.fallthrough ∧
        ∀ b ∈ after.branches, b.name = (freshLoopLabel f).name) :
    validateFunction m (rewriteFunction f).1 = .ok () := by
  unfold rewriteFunction
  split
  · exact valid
  obtain ⟨unique,labels,before,original,closed,result⟩ := validateFunction_facts valid
  obtain ⟨after,checked,falls,only⟩ := transfer before
    (checkInstructions_append_labels original [⟨freshLoopLabel f, some []⟩]) closed
  let code := if functionBodyFallsThrough f then rewrittenCode f ++ [.ret] else rewrittenCode f
  let loop := [Instruction.loop (freshLoopLabel f) code]
  change validateFunction m {f with body := loop} = _
  have labelEq : collectLabels code = collectLabels f.body := by
    have saved : collectLabels (rewrittenCode f) = collectLabels f.body :=
      rewrite_labels f (freshLoopLabel f) f.body
    unfold code
    split
    · rw [labels_append, saved]
      simp [collectLabels_eq_flatMap, collectLabelsInstruction]
    · exact saved
  have wraps : checkInstructions (validationContext m.checkIndex m f) (some []) loop =
      .ok { fallthrough := none } := by
    unfold loop code
    rw [functionBodyFallsThrough_of_checked original]
    cases fall : before.fallthrough with
    | none =>
      exact checkWrapper checked (falls.symm.trans fall) only
    | some stack =>
      have explicitReturn := checkFinalReturn checked (falls.symm.trans fall) (result stack fall)
      exact checkWrapper explicitReturn rfl only
  refine validateFunction_ok_of_nodup _ _ unique ?_ {fallthrough := none} ?_ rfl ?_
  · change (collectLabels loop).Nodup
    unfold loop
    rw [labels_cons,collectLabelsInstruction,labelEq]
    have nil : collectLabels [] = [] := by rw [collectLabels_eq_flatMap]; rfl
    rw [nil, List.append_nil, List.nodup_cons]
    exact ⟨loop_label_fresh f,labels⟩
  · rw [← checkInstructions_change_body m.checkIndex m f loop loop (some [])]
    exact wraps
  · intro stack h
    contradiction

/-! ### Recursive symbolic validation of rewritten instruction bodies -/

/-- The recursive proof compares exactly the fallthrough stack and membership
of every branch except the newly introduced restart label. -/
def FlowAgreementExcept (loopLabel : FVarId) (before after : Flow) : Prop :=
  before.fallthrough = after.fallthrough ∧
  ∀ name, name ≠ loopLabel.name →
    (name ∈ before.branches.map (·.name) ↔ name ∈ after.branches.map (·.name))

private theorem branchNameMem_filter_iff (name : Name) (label : FVarId)
    (branches : List FVarId) :
    name ∈ (branches.filter (·.name != label.name)).map (·.name) ↔
      name ≠ label.name ∧ name ∈ branches.map (·.name) := by
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨branch, ⟨member, notLabel⟩, same⟩
    subst name
    have notLabelProp : branch.name ≠ label.name := by
      intro equal
      rw [equal] at notLabel
      simp at notLabel
    exact ⟨notLabelProp, branch, member, rfl⟩
  · rintro ⟨notLabel, branch, member, same⟩
    subst name
    have notLabelBool : (branch.name != label.name) = true := by
      by_cases equal : branch.name = label.name
      · exact False.elim (notLabel equal)
      · simp [equal]
    exact ⟨branch, ⟨member, notLabelBool⟩, rfl⟩

private theorem flowAgreementExcept_refl (loopLabel : FVarId) (flow : Flow) :
    FlowAgreementExcept loopLabel flow flow := by
  constructor
  · rfl
  · intro name different
    rfl

private theorem branchNames_append_mem (name : Name) (left right : List FVarId) :
    name ∈ (left ++ right).map (·.name) ↔
      name ∈ left.map (·.name) ∨ name ∈ right.map (·.name) := by
  simp

private theorem branchAny_name_eq_of_agreementExcept
    {loopLabel : FVarId} {before after : Flow} {label : FVarId}
    (agreement : FlowAgreementExcept loopLabel before after)
    (different : label.name ≠ loopLabel.name) :
    before.branches.any (·.name == label.name) =
      after.branches.any (·.name == label.name) := by
  have any_iff (branches : List FVarId) :
      branches.any (·.name == label.name) = true ↔
        label.name ∈ branches.map (·.name) := by
    induction branches with
    | nil => simp
    | cons head tail ih =>
      simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq, ih,
        List.map_cons, List.mem_cons]
      constructor <;> intro h <;> rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
      · exact Or.inl h.symm
      · exact Or.inr h
  have members := agreement.2 label.name different
  cases beforeAny : before.branches.any (·.name == label.name) <;>
    cases afterAny : after.branches.any (·.name == label.name)
  · rfl
  · exfalso
    have afterMember := any_iff after.branches |>.mp afterAny
    have beforeMember := members.mpr afterMember
    have : before.branches.any (·.name == label.name) = true :=
      any_iff before.branches |>.mpr beforeMember
    simp [beforeAny] at this
  · exfalso
    have beforeMember := any_iff before.branches |>.mp beforeAny
    have afterMember := members.mp beforeMember
    have : after.branches.any (·.name == label.name) = true :=
      any_iff after.branches |>.mpr afterMember
    simp [afterAny] at this
  · rfl

private theorem branchNameMem_filter_transfer
    {loopLabel label : FVarId} {before after : Flow} {name : Name}
    (agreement : FlowAgreementExcept loopLabel before after)
    (nameDifferent : name ≠ loopLabel.name) :
    (name ∈ (before.branches.filter (·.name != label.name)).map (·.name) ↔
      name ∈ (after.branches.filter (·.name != label.name)).map (·.name)) := by
  rw [branchNameMem_filter_iff, branchNameMem_filter_iff]
  constructor
  · rintro ⟨notLabel, member⟩
    exact ⟨notLabel, (agreement.2 name nameDifferent).mp member⟩
  · rintro ⟨notLabel, member⟩
    exact ⟨notLabel, (agreement.2 name nameDifferent).mpr member⟩

/-- Context facts needed to validate a restart at a nested instruction site. -/
def RestartContextValid (function : Function) (loopLabel : FVarId)
    (context : CheckContext) : Prop :=
  context.findLabel? loopLabel = some { fvarId := loopLabel, stack? := some [] } ∧
  context.callSignature? (.declaration function.name) = some function.signature ∧
  context.function.results = function.results ∧
  (∀ parameter ∈ function.params.toList,
    context.localKind? parameter.1 = some parameter.2) ∧
  (∀ localEntry ∈ function.locals.toList,
    context.localKind? localEntry.1 = some localEntry.2)

/-- The two recognized direct suffixes are the only nonrecursive cases of
the `rewriteInstructions` induction that can replace a suffix with a restart. -/
structure DirectTailCallTransferLaws (function : Function) (loopLabel : FVarId) : Prop where
  callRet : ∀ {context : CheckContext} {stack : Option OperandStack} {before : Flow},
    RestartContextValid function loopLabel context →
    checkInstructions context stack
      [.call (.declaration function.name), .ret] = .ok before →
    ∃ after, checkInstructions context stack
      (restartInstructions function loopLabel) = .ok after ∧
      FlowAgreementExcept loopLabel before after
  callRoundTrip : ∀ {context : CheckContext} {stack : Option OperandStack}
    {result : FVarId} {before : Flow},
    function.results.size = 1 →
    RestartContextValid function loopLabel context →
    checkInstructions context stack
      [.call (.declaration function.name), .localSet result,
        .localGet result, .ret] = .ok before →
    ∃ after, checkInstructions context stack
      (restartInstructions function loopLabel) = .ok after ∧
      FlowAgreementExcept loopLabel before after

/-- A block accepts the same normal flow after its body is rewritten.
Only branches to the enclosing restart may be added. -/
theorem blockTransfer {context : CheckContext} {stack : Option OperandStack}
    {loopLabel label : FVarId} {body body' : List Instruction} {inside inside' before : Flow}
    (old : checkInstructions {context with labels := ⟨label,stack⟩ :: context.labels}
      stack body = .ok inside)
    (new : checkInstructions {context with labels := ⟨label,stack⟩ :: context.labels}
      stack body' = .ok inside')
    (agree : FlowAgreementExcept loopLabel inside inside')
    (ne : label.name ≠ loopLabel.name)
    (ok : checkInstruction context stack (.block label body) = .ok before) :
    ∃ after, checkInstruction context stack (.block label body') = .ok after ∧
      FlowAgreementExcept loopLabel before after := by
  rw [checkInstruction_unfold] at ok; dsimp only at ok
  rw [checkInstruction_unfold]; dsimp only
  simp only [old, bind, Except.bind, pure, Except.pure] at ok
  simp only [new, ← agree.1, ← branchAny_name_eq_of_agreementExcept agree ne,
    bind, Except.bind, pure, Except.pure]
  repeat' split at ok
  all_goals try contradiction
  all_goals
    cases ok
    try simp_all only [↓reduceIte]
    refine ⟨_,rfl,rfl,?_⟩
    exact fun _ h => branchNameMem_filter_transfer agree h

/-- A loop accepts the same normal flow after its body is rewritten.
Only branches to the enclosing restart may be added. -/
theorem loopTransfer {context : CheckContext} {stack : Option OperandStack}
    {loopLabel label : FVarId} {body body' : List Instruction} {inside inside' before : Flow}
    (old : checkInstructions {context with labels := ⟨label,stack⟩ :: context.labels}
      stack body = .ok inside)
    (new : checkInstructions {context with labels := ⟨label,stack⟩ :: context.labels}
      stack body' = .ok inside')
    (agree : FlowAgreementExcept loopLabel inside inside')
    (_ne : label.name ≠ loopLabel.name)
    (ok : checkInstruction context stack (.loop label body) = .ok before) :
    ∃ after, checkInstruction context stack (.loop label body') = .ok after ∧
      FlowAgreementExcept loopLabel before after := by
  rw [checkInstruction_unfold] at ok; dsimp only at ok
  rw [checkInstruction_unfold]; dsimp only
  simp only [old, bind, Except.bind, pure, Except.pure] at ok
  simp only [new, ← agree.1, bind, Except.bind, pure, Except.pure]
  repeat' split at ok
  all_goals try contradiction
  all_goals
    cases ok
    try simp_all only [↓reduceIte]
    refine ⟨_,rfl,rfl,?_⟩
    exact fun _ h => branchNameMem_filter_transfer agree h

/-- Both arms are checked at the popped condition stack. Their identical
fallthrough stacks give the same merge and final stack check, and branch
membership is the disjunction of the two arm memberships. -/
theorem ifElseTransfer {context : CheckContext} {stack : Option OperandStack}
    {loopLabel : FVarId} {l l' r r' : List Instruction} {before : Flow}
    (left : ∀ s fl, checkInstructions context s l = .ok fl →
      ∃ out, checkInstructions context s l' = .ok out ∧ FlowAgreementExcept loopLabel fl out)
    (right : ∀ s fl, checkInstructions context s r = .ok fl →
      ∃ out, checkInstructions context s r' = .ok out ∧ FlowAgreementExcept loopLabel fl out)
    (ok : checkInstruction context stack (.ifElse l r) = .ok before) :
    ∃ after, checkInstruction context stack (.ifElse l' r') = .ok after ∧
      FlowAgreementExcept loopLabel before after := by
  rw [checkInstruction_unfold] at ok; dsimp only at ok
  obtain ⟨input,cond,ok⟩ := checkBind ok
  obtain ⟨a,ha,ok⟩ := checkBind ok
  obtain ⟨b,hb,ok⟩ := checkBind ok
  obtain ⟨merged,hm,ok⟩ := checkBind ok
  obtain ⟨a',ha',ra⟩ := left _ _ ha
  obtain ⟨b',hb',rb⟩ := right _ _ hb
  rw [checkInstruction_unfold]; dsimp only
  simp only [cond,ha',hb',← ra.1,← rb.1,hm,bind,Except.bind,pure,Except.pure]
  have branches : ∀ n, n ≠ loopLabel.name →
      (n ∈ (a.branches ++ b.branches).map (·.name) ↔
        n ∈ (a'.branches ++ b'.branches).map (·.name)) := by
    intro n different
    rw [branchNames_append_mem, branchNames_append_mem, ra.2 n different, rb.2 n different]
  simp only [bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals
    cases ok
    try simp_all only [↓reduceIte]
    exact ⟨_,rfl,rfl,branches⟩

private theorem findLabel_cons_preserved {context : CheckContext} {loopLabel label : FVarId}
    {stack? : Option OperandStack} {target : LabelTarget}
    (labelNe : label.name ≠ loopLabel.name)
    (found : context.findLabel? loopLabel = some target) :
    CheckContext.findLabel?
      { context with labels := { fvarId := label, stack? } :: context.labels }
      loopLabel = some target := by
  unfold CheckContext.findLabel? at found ⊢
  simp only [List.find?_cons]
  have headMiss : (label.name == loopLabel.name) = false := by
    simpa using labelNe
  simp [headMiss, found]

private theorem restartContextValid_consLabel
    {function : Function} {loopLabel label : FVarId} {stack? : Option OperandStack}
    {context : CheckContext}
    (valid : RestartContextValid function loopLabel context)
    (labelNe : label.name ≠ loopLabel.name) :
    RestartContextValid function loopLabel
      { context with labels := { fvarId := label, stack? } :: context.labels } := by
  refine ⟨findLabel_cons_preserved labelNe valid.1, ?_, ?_, ?_, ?_⟩
  · exact valid.2.1
  · exact valid.2.2.1
  · exact valid.2.2.2.1
  · exact valid.2.2.2.2

private theorem bool_or_false {left right : Bool} (h : (left || right) = false) :
    left = false ∧ right = false := by
  cases left <;> cases right <;> simp_all

private theorem freshBlock_body {loopLabel label : FVarId} {body rest : List Instruction}
    (fresh : containsLabel loopLabel (.block label body :: rest) = false) :
    sameFVar loopLabel label = false ∧ containsLabel loopLabel body = false := by
  change (boundLabels (.block label body :: rest)).any (sameFVar loopLabel) = false at fresh
  simp only [boundLabels, List.any_cons, List.any_append] at fresh
  have parts := bool_or_false fresh
  have bodyAndRest := bool_or_false parts.2
  constructor
  · exact parts.1
  · change (boundLabels body).any (sameFVar loopLabel) = false
    exact bodyAndRest.1

private theorem freshLoop_body {loopLabel label : FVarId} {body rest : List Instruction}
    (fresh : containsLabel loopLabel (.loop label body :: rest) = false) :
    sameFVar loopLabel label = false ∧ containsLabel loopLabel body = false := by
  change (boundLabels (.loop label body :: rest)).any (sameFVar loopLabel) = false at fresh
  simp only [boundLabels, List.any_cons, List.any_append] at fresh
  have parts := bool_or_false fresh
  have bodyAndRest := bool_or_false parts.2
  constructor
  · exact parts.1
  · change (boundLabels body).any (sameFVar loopLabel) = false
    exact bodyAndRest.1

private theorem freshIfElse_bodies {loopLabel : FVarId}
    {thenBody elseBody rest : List Instruction}
    (fresh : containsLabel loopLabel (.ifElse thenBody elseBody :: rest) = false) :
    containsLabel loopLabel thenBody = false ∧ containsLabel loopLabel elseBody = false := by
  change (boundLabels (.ifElse thenBody elseBody :: rest)).any (sameFVar loopLabel) = false at fresh
  simp only [boundLabels, List.any_append] at fresh
  have parts := bool_or_false fresh
  have thenElse := bool_or_false parts.1
  constructor
  · change (boundLabels thenBody).any (sameFVar loopLabel) = false
    exact thenElse.1
  · change (boundLabels elseBody).any (sameFVar loopLabel) = false
    exact thenElse.2

/-- The surrounding loop provides the restart target, the validated
index resolves the self-call, and the parameter and local rows keep
their declared kinds under the new label. -/
private theorem entryRestart (m : Module) (f : Function) (member : f ∈ m.functions.toList)
    (valid : validateModule m = .ok ()) :
    RestartContextValid f (freshLoopLabel f) (insideRestart m f) := by
  have unique := localNamesNodup_of_validateFunction m f
    (validateFunction_ok_of_validateModule m f valid member)
  have lookup := validationContext_localKind_of_nodup m.checkIndex m f
    [⟨freshLoopLabel f, some []⟩] unique
  refine ⟨?_,checkIndex_self_of_validateModule m f valid member,rfl,?_,?_⟩
  · simp [CheckContext.findLabel?]
  · intro p mem
    exact lookup _ (by rw [Array.toList_append]; exact List.mem_append_left _ mem)
  · intro x mem
    exact lookup _ (by rw [Array.toList_append]; exact List.mem_append_right _ mem)

private theorem restartTransfer {ctx : CheckContext} {f : Function} {label : FVarId}
    {stk : Option OperandStack} {fl : Flow} {tail : List Instruction}
    (returns : ReturnTail ctx tail)
    (valid : RestartContextValid f label ctx)
    (ok : checkInstructions ctx stk (.call (.declaration f.name) :: tail) = .ok fl) :
    ∃ after, checkInstructions ctx stk (restartInstructions f label) = .ok after ∧
      FlowAgreementExcept label fl after := by
  obtain ⟨rfl, args⟩ := tailArguments valid.2.1 valid.2.2.1 returns ok
  have restart := restartInstructions_checked ctx f label stk valid.2.2.2.1 valid.2.2.2.2 valid.1 args
  refine ⟨_,restart,rfl,?_⟩
  intro n different
  cases stk <;> simp [different]

/-- Both recognized tail positions implement a validated restart.
The proof also covers suffixes following an unreachable instruction. -/
private theorem suffixesChecked (f : Function) (label : FVarId) :
    DirectTailCallTransferLaws f label := by
  constructor
  · intro context stack before valid ok
    exact restartTransfer (retHeight context) valid ok
  · intro context stack result before _ valid ok
    exact restartTransfer (roundTripHeight context result) valid ok

private theorem closeRestart {label : FVarId} {before after : Flow}
    (closed : before.branches = []) (agrees : FlowAgreementExcept label before after) :
    ∀ b ∈ after.branches, b.name = label.name := by
  intro b member
  apply Classical.byContradiction
  intro different
  have escaped := (agrees.2 b.name different).mpr (List.mem_map.mpr ⟨_,member,rfl⟩)
  simp [closed] at escaped

/-! ### The checked and unchecked executable passes -/

private def rewriteStep (acc : Array Function × Nat) (f : Function) : Array Function × Nat :=
  let (g, n) := rewriteFunction f
  (acc.1.push g, acc.2 + n)

/-- The checked pass folds each rewritten function onto the output table in
source order, with one output row for every input function. -/
theorem rewriteFold (functions : Array Function) :
    (functions.foldl (init := (#[], 0)) fun (output, count) function =>
      let (rewritten, rewrittenCount) :=
        rewriteFunction function
      (output.push rewritten, count + rewrittenCount)).1 =
    functions.map fun function =>
      (rewriteFunction function).1 := by
  let fs := functions
  change (fs.foldl rewriteStep (#[], 0)).1 = fs.map (fun f => (rewriteFunction f).1)
  have go (xs : List Function) (acc : Array Function × Nat) :
      (xs.foldl rewriteStep acc).1.toList =
        acc.1.toList ++ xs.map (fun f => (rewriteFunction f).1) := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, ih]
      simp [rewriteStep]
  rw [← Array.foldl_toList, ← Array.toList_inj, go]
  simp

private theorem runBoth (m : Module)
    (input : validateModule m = .ok ())
    (output : validateModule
      {m with functions := m.functions.map fun f => (rewriteFunction f).1} = .ok ()) :
    ∃ r, eliminateDirectSelfCalls m true = .ok r ∧
      eliminateDirectSelfCalls m false = .ok r ∧ validateModule r.module = .ok () := by
  let pair := m.functions.foldl rewriteStep (#[],0)
  let result : Result := ⟨{m with functions := pair.1}, pair.2⟩
  have valid : validateModule result.module = .ok () := by
    change validateModule {m with functions := (m.functions.foldl rewriteStep (#[],0)).1} = _
    have table : (m.functions.foldl rewriteStep (#[], 0)).1 =
        m.functions.map fun f => (rewriteFunction f).1 := rewriteFold m.functions
    rw [table]
    exact output
  refine ⟨result, ?_, rfl, valid⟩
  unfold eliminateDirectSelfCalls
  simp only [ite_true, input, bind, Except.bind, pure, Except.pure]
  change (match validateModule result.module with
    | .ok () => Except.ok result
    | .error error => Except.error s!"tail-call output module is invalid: {repr error}") = _
  rw [valid]

/-! ### The module tables depend only on preserved function data -/

mutual

private theorem rewriteInstructions_preservesRuntimeOps
    (function : Function) (loopLabel : FVarId) (restart : List Instruction)
    (noRestart : ∀ state : RuntimeOpState,
      restart.foldl collectRuntimeInstruction state = state)
    (state : RuntimeOpState) (instructions : List Instruction) :
    ((rewriteInstructions function loopLabel restart instructions).1).foldl
      collectRuntimeInstruction state = instructions.foldl collectRuntimeInstruction state := by
  rw [rewriteInstructions.eq_def]
  split
  · split
    · rw [noRestart state]
      simp [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
    · simp [collectRuntimeInstruction, Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
  · split
    · rw [noRestart state]
      simp [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
    · simp [collectRuntimeInstruction, Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
  · case h_3 _ instruction rest _ _ =>
      simp only [List.foldl_cons]
      rw [rewriteInstructions_preservesRuntimeOps function loopLabel restart
        noRestart (collectRuntimeInstruction state
          (rewriteInstruction function loopLabel restart instruction).1) rest]
      rw [rewriteInstruction_preservesRuntimeOps function loopLabel restart
        noRestart state instruction]
  · rfl
termination_by sizeOf instructions

decreasing_by
  all_goals
    simp_wf
    simp_all
    omega

private theorem rewriteInstruction_preservesRuntimeOps
    (function : Function) (loopLabel : FVarId) (restart : List Instruction)
    (noRestart : ∀ state : RuntimeOpState,
      restart.foldl collectRuntimeInstruction state = state)
    (state : RuntimeOpState) (instruction : Instruction) :
    collectRuntimeInstruction state
        (rewriteInstruction function loopLabel restart instruction).1 =
      collectRuntimeInstruction state instruction := by
  cases instruction
  case block label body =>
      simp only [rewriteInstruction.eq_def,
        Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
      exact rewriteInstructions_preservesRuntimeOps function loopLabel restart
        noRestart state body
  case loop label body =>
      simp only [rewriteInstruction.eq_def,
        Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
      exact rewriteInstructions_preservesRuntimeOps function loopLabel restart
        noRestart state body
  case ifElse thenBody elseBody =>
      simp only [rewriteInstruction.eq_def,
        Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
      rw [rewriteInstructions_preservesRuntimeOps function loopLabel restart
        noRestart state thenBody]
      exact rewriteInstructions_preservesRuntimeOps function loopLabel restart
        noRestart (thenBody.foldl collectRuntimeInstruction state) elseBody
  all_goals simp [rewriteInstruction.eq_def,
    Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
termination_by sizeOf instruction

decreasing_by
  all_goals
    simp_wf
    simp_all
    omega

end

/-- Rewriting one function preserves the ordered runtime-op collector state
for every initial state. -/
private theorem rewriteFunction_preservesRuntimeOpsState
    (function : Function) (state : RuntimeOpState) :
    ((rewriteFunction function).1.body).foldl collectRuntimeInstruction state =
      function.body.foldl collectRuntimeInstruction state := by
  unfold rewriteFunction
  split
  · rfl
  · rename_i rewritten
    dsimp only
    let loopLabel := freshLoopLabel function
    let restart := restartInstructions function loopLabel
    have hrestart : ∀ current : RuntimeOpState,
        restart.foldl collectRuntimeInstruction current = current := by
      intro current
      exact restartInstructions_noRuntimeOps current function loopLabel
    have hbody := rewriteInstructions_preservesRuntimeOps
      function loopLabel restart hrestart state function.body
    simp only [List.foldl_cons,
      Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
    split
    · simp only [List.foldl_append]
      rw [hbody]
      simp [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
    · rw [hbody]
      simp only [List.foldl_nil]

/-- The pass leaves first-use-ordered runtime-operation metadata unchanged
when it rewrites every function in a module. -/
theorem collectRuntimeOps_rewriteFunctions (functions : Array Function) :
    Fir.Wasm.collectRuntimeOps
        (functions.map fun function => (rewriteFunction function).1) =
      Fir.Wasm.collectRuntimeOps functions := by
  unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom
  simp only [Array.size_map]
  have hstep :
      (fun current function =>
        ((rewriteFunction function).1.body).foldl collectRuntimeInstruction current) =
      (fun current function =>
        function.body.foldl collectRuntimeInstruction current) := by
    funext current function
    exact rewriteFunction_preservesRuntimeOpsState function current
  have hfold (initial : RuntimeOpState) :
      Array.foldl
        (fun current function =>
          function.body.foldl collectRuntimeInstruction current)
        initial (functions.map fun function => (rewriteFunction function).1) 0
          functions.size =
      Array.foldl
        (fun current function => function.body.foldl collectRuntimeInstruction current)
        initial functions := by
    have hsize :
        (functions.map fun function => (rewriteFunction function).1).size = functions.size := by
      simp only [Array.size_map]
    calc
      Array.foldl _ initial
          (functions.map fun function => (rewriteFunction function).1) 0 functions.size =
          Array.foldl _ initial
            (functions.map fun function => (rewriteFunction function).1) 0
              (functions.map fun function => (rewriteFunction function).1).size := by
                rw [← hsize]
      _ = Array.foldl
            (fun current function =>
              function.body.foldl collectRuntimeInstruction current)
            initial functions := by
              rw [Array.foldl_map, hstep]
  rw [hfold]

/-- Rewriting a function array preserves the declaration-name table. -/
theorem rewriteFunctions_preservesNames (functions : Array Function) :
    (functions.map fun function => (rewriteFunction function).1).map (·.name) =
      functions.map (·.name) := by
  simp only [Array.map_map]
  congr 1
  funext function
  exact (rewriteFunction_preservesHeader function).1

private theorem rewriteFunction_preservesSignature (function : Function) :
    (rewriteFunction function).1.signature = function.signature := by
  rcases rewriteFunction_preservesHeader function with
    ⟨_name, params, results, _locals⟩
  simp [Function.signature, params, results]

/-- Function-name signature lookup is unchanged by rewriting the function
table, including modules with repeated declaration names. -/
theorem rewriteFunctions_preservesCallSignature (module : Module) (target : CallTarget) :
    ({ module with functions :=
        module.functions.map fun function => (rewriteFunction function).1 }).callSignature? target =
      module.callSignature? target := by
  cases target with
  | runtime operation => simp [Module.callSignature?]
  | declaration name =>
      simp only [Module.callSignature?]
      cases h : module.imports.find? (fun import_ => import_.declaration? == some name) with
      | some _ => simp
      | none =>
          have hpred :
              (fun function : Function => (rewriteFunction function).1.name == name) =
                (fun function => function.name == name) := by
            funext function
            simp [(rewriteFunction_preservesHeader function).1]
          simp only [Array.find?_map, Option.map_map]
          change
            Option.map (Function.signature ∘ fun function =>
                (rewriteFunction function).1)
                (Array.find? (fun function => (rewriteFunction function).1.name == name)
                  module.functions) =
              Option.map Function.signature
                (Array.find? (fun function => function.name == name) module.functions)
          rw [hpred]
          cases hfind : module.functions.find? (fun function => function.name == name) with
          | none => rfl
          | some function => simp [rewriteFunction_preservesSignature]

/-- The lazy-cache global prefix is unchanged by the tail-call pass. -/
theorem rewriteFunctions_preservesCacheGlobalKinds (module : Module) :
    ({ module with functions :=
        module.functions.map fun function => (rewriteFunction function).1 }).cacheGlobalKinds =
      module.cacheGlobalKinds := by
  simp [Module.cacheGlobalKinds, rewriteFunctions_preservesCallSignature]

/-- The validator's explicit lazy-cache initializer contract is preserved
because the pass keeps every declaration lookup and signature unchanged. -/
theorem rewriteFunctions_preservesLazyCacheInitializersValid (module : Module) :
    ({ module with functions :=
        module.functions.map fun function => (rewriteFunction function).1 }).lazyCacheInitializersValid =
      module.lazyCacheInitializersValid := by
  simp [Module.lazyCacheInitializersValid, rewriteFunctions_preservesCallSignature]

private theorem array_foldl_map_eq_of_step
    {α β σ : Type} (values : Array α) (mapValue : α → β)
    (mappedStep : σ → β → σ) (sourceStep : σ → α → σ)
    (initial : σ)
    (stepEq : ∀ state value, mappedStep state (mapValue value) = sourceStep state value) :
    Array.foldl mappedStep initial (values.map mapValue) 0 values.size =
      Array.foldl sourceStep initial values := by
  have sizeEq : (values.map mapValue).size = values.size := by simp
  calc
    Array.foldl mappedStep initial (values.map mapValue) 0 values.size =
        Array.foldl mappedStep initial (values.map mapValue) 0
          (values.map mapValue).size := by rw [← sizeEq]
    _ = Array.foldl (fun state value => mappedStep state (mapValue value))
          initial values := by rw [Array.foldl_map]
    _ = Array.foldl sourceStep initial values := by
          congr 1
          funext state value
          exact stepEq state value

/-- Rewriting module functions leaves every module-level lookup index equal. -/
theorem rewriteFunctions_preservesCheckIndex (module : Module) :
    ({ module with functions :=
        module.functions.map fun function => (rewriteFunction function).1 }).checkIndex =
      module.checkIndex := by
  simp [Module.checkIndex, Module.globalKinds,
    rewriteFunctions_preservesCacheGlobalKinds]
  apply array_foldl_map_eq_of_step
  intro calls function
  rcases rewriteFunction_preservesHeader function with ⟨name, params, results, _locals⟩
  simp [Function.signature, name, params, results]

/-! ### Recursion over the actual instruction rewrite -/

private theorem checkInstructions_cons_inv
    {context : CheckContext} {stack? : Option OperandStack}
    {instruction : Instruction} {rest : List Instruction} {whole : Flow}
    (checked : checkInstructions context stack? (instruction :: rest) = .ok whole) :
    ∃ head tail, checkInstruction context stack? instruction = .ok head ∧
      checkInstructions context head.fallthrough rest = .ok tail ∧
      whole = ⟨tail.fallthrough, head.branches ++ tail.branches⟩ := by
  change Except.bind (checkInstruction context stack? instruction) (fun head =>
    Except.map (fun tail =>
      (⟨tail.fallthrough, head.branches ++ tail.branches⟩ : Flow))
      (checkInstructions context head.fallthrough rest)) = .ok whole at checked
  cases firstEq : checkInstruction context stack? instruction with
  | error err =>
    rw [firstEq] at checked
    simp only [Except.bind] at checked
    change Except.error err = Except.ok whole at checked
    cases checked
  | ok head =>
    rw [firstEq] at checked
    simp only [Except.bind] at checked
    cases tailEq : checkInstructions context head.fallthrough rest with
    | error err =>
      rw [tailEq] at checked
      simp only [Except.map] at checked
      change Except.error err = Except.ok whole at checked
      cases checked
    | ok result =>
      rw [tailEq] at checked
      simp only [Except.map] at checked
      change Except.ok
        (⟨result.fallthrough, head.branches ++ result.branches⟩ : Flow) =
          Except.ok whole at checked
      refine ⟨head, result, rfl, tailEq, ?_⟩
      exact (Except.ok.inj checked).symm

private theorem checkInstructions_cons_intro
    {context : CheckContext} {stack? : Option OperandStack}
    {instruction : Instruction} {rest : List Instruction}
    {head tail : Flow}
    (firstChecked : checkInstruction context stack? instruction = .ok head)
    (tailChecked : checkInstructions context head.fallthrough rest = .ok tail) :
    checkInstructions context stack? (instruction :: rest) =
      .ok ⟨tail.fallthrough, head.branches ++ tail.branches⟩ := by
  change Except.bind (checkInstruction context stack? instruction) (fun head =>
    Except.map (fun tail =>
      (⟨tail.fallthrough, head.branches ++ tail.branches⟩ : Flow))
      (checkInstructions context head.fallthrough rest)) = _
  rw [firstChecked]
  simp only [Except.bind]
  rw [tailChecked]
  simp only [Except.map]

private theorem rewriteInstructions_preserves_check
    {f : Function} {label : FVarId}
    (laws : DirectTailCallTransferLaws f label) {ctx : CheckContext}
    {stk : Option OperandStack} {ops : List Instruction} {before : Flow}
    (valid : RestartContextValid f label ctx)
    (fresh : containsLabel label ops = false)
    (checked : checkInstructions ctx stk ops = .ok before) :
    ∃ after, checkInstructions ctx stk
      (rewriteInstructions f label (restartInstructions f label) ops).1 = .ok after ∧
      FlowAgreementExcept label before after := by
  rw [rewriteInstructions.eq_def]
  split
  · split
    · rename_i same
      have eq := beq_iff_eq.mp same
      subst_vars
      exact laws.callRet valid checked
    · exact ⟨_, checked, flowAgreementExcept_refl label before⟩
  · split
    · rename_i callee result returned same
      obtain ⟨pair, arity⟩ := Bool.and_eq_true_iff.mp same
      obtain ⟨calleeIs, sameLocal⟩ := Bool.and_eq_true_iff.mp pair
      have calleeEq := beq_iff_eq.mp calleeIs
      have sameId : result = returned := by
        cases result; cases returned
        simp [sameFVar] at sameLocal
        cases sameLocal
        rfl
      subst_vars
      exact laws.callRoundTrip (beq_iff_eq.mp arity) valid checked
    · exact ⟨_, checked, flowAgreementExcept_refl label before⟩
  · rename_i op rest miss₁ miss₂
    clear miss₁ miss₂
    have tailFresh : containsLabel label rest = false := by
      simp only [containsLabel, labels_bound, labels_cons, List.any_append] at fresh ⊢
      exact (bool_or_false fresh).2
    obtain ⟨head, tail, headOk, tailOk, whole⟩ := checkInstructions_cons_inv checked
    have one : ∃ newHead, checkInstruction ctx stk
        (rewriteInstruction f label (restartInstructions f label) op).1 = .ok newHead ∧
        FlowAgreementExcept label head newHead := by
      cases op
      case block name body =>
        obtain ⟨ne, sub⟩ := freshBlock_body fresh
        have diff : name.name ≠ label.name := by
          intro same
          simp [sameFVar, same] at ne
        have h := headOk
        rw [checkInstruction_unfold] at h; dsimp only at h
        obtain ⟨inner, inside, _⟩ := checkBind h
        obtain ⟨_, inside', agree⟩ := rewriteInstructions_preserves_check laws
          (restartContextValid_consLabel valid diff) sub inside
        simpa only [rewriteInstruction] using blockTransfer inside inside' agree diff headOk
      case loop name body =>
        obtain ⟨ne, sub⟩ := freshLoop_body fresh
        have diff : name.name ≠ label.name := by
          intro same
          simp [sameFVar, same] at ne
        have h := headOk
        rw [checkInstruction_unfold] at h; dsimp only at h
        obtain ⟨inner, inside, _⟩ := checkBind h
        obtain ⟨_, inside', agree⟩ := rewriteInstructions_preserves_check laws
          (restartContextValid_consLabel valid diff) sub inside
        simpa only [rewriteInstruction] using loopTransfer inside inside' agree diff headOk
      case ifElse l r =>
        obtain ⟨lFresh, rFresh⟩ := freshIfElse_bodies fresh
        simp only [rewriteInstruction]
        exact ifElseTransfer
          (fun _ _ h => rewriteInstructions_preserves_check laws valid lFresh h)
          (fun _ _ h => rewriteInstructions_preserves_check laws valid rFresh h) headOk
      all_goals
        simp only [rewriteInstruction]
        exact ⟨head, headOk, flowAgreementExcept_refl label head⟩
    obtain ⟨head', newHead, agreeH⟩ := one
    obtain ⟨tail', newTail, agreeT⟩ := rewriteInstructions_preserves_check laws valid tailFresh tailOk
    rw [agreeH.1] at newTail
    refine ⟨_, checkInstructions_cons_intro newHead newTail, ?_⟩
    rw [whole]
    refine ⟨agreeT.1, ?_⟩
    intro n ne
    rw [branchNames_append_mem, branchNames_append_mem, agreeH.2 n ne, agreeT.2 n ne]
  · exact ⟨_, checked, flowAgreementExcept_refl label before⟩
termination_by sizeOf ops
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

/-- Rewriting a member of a validated module preserves all of the
function validator's checks, including structured control and labels. -/
theorem validateFunction_rewriteFunction (m : Module) (f : Function)
    (member : f ∈ m.functions.toList) (valid : validateModule m = .ok ()) :
    validateFunction m (rewriteFunction f).1 = .ok () := by
  apply validateRewriteOfTransfer m f (validateFunction_ok_of_validateModule m f valid member)
  intro before checked closed
  obtain ⟨after, new, agrees⟩ := rewriteInstructions_preserves_check
    (suffixesChecked f (freshLoopLabel f)) (entryRestart m f member valid)
    (freshLoopLabel_not_contains f) checked
  exact ⟨after, new, agrees.1, closeRestart closed agrees⟩

/-- On every symbolically valid module both modes of the actual optimizer
succeed with the same result, which is itself symbolically valid. -/
theorem eliminateDirectSelfCalls_total (m : Module) (valid : validateModule m = .ok ()) :
    ∃ r, eliminateDirectSelfCalls m true = .ok r ∧
      eliminateDirectSelfCalls m false = .ok r ∧ validateModule r.module = .ok () := by
  apply runBoth m valid
  apply validateModule_replaceFunctions m _ valid (rewriteFunctions_preservesNames m.functions)
    (collectRuntimeOps_rewriteFunctions m.functions) (rewriteFunctions_preservesCheckIndex m)
    (rewriteFunctions_preservesLazyCacheInitializersValid m)
  intro g member
  rw [Array.toList_map] at member
  obtain ⟨f, mem, rfl⟩ := List.mem_map.mp member
  exact validateFunction_rewriteFunction m f mem valid

end Fir.Wasm.Emit.TailCall
