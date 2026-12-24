import Fir.Wasm.Emit.Binary

namespace Fir.Wasm.Emit.TailCall

open Lean
open Fir.Wasm

structure Result where
  module : Module
  rewrittenCalls : Nat

private def sameFVar (left right : FVarId) : Bool :=
  left.name == right.name

private def parameterAssignments (function : Function) : List Instruction :=
  function.params.toList.reverse.map fun (fvarId, _) => .localSet fvarId

private def zeroValue : AbiKind → List Instruction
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

private abbrev FVarNames := Std.HashSet Name

private def functionLocalNames (function : Function) : FVarNames :=
  function.locals.foldl
    (init := Std.HashSet.emptyWithCapacity function.locals.size)
    fun names (fvarId, _) => names.insert fvarId.name

private def containsFVar (fvarIds : FVarNames) (candidate : FVarId) : Bool :=
  fvarIds.contains candidate.name

private def insertFVar (fvarIds : FVarNames) (candidate : FVarId) : FVarNames :=
  fvarIds.insert candidate.name

private def intersectFVars (left right : FVarNames) : FVarNames :=
  left.fold
    (fun common name => if right.contains name then common.insert name else common)
    (Std.HashSet.emptyWithCapacity (min left.size right.size))

private def isFunctionLocal (localNames : FVarNames) (candidate : FVarId) : Bool :=
  localNames.contains candidate.name

private structure AssignmentFlow where
  fallthrough : Option FVarNames
  branches : List (FVarId × FVarNames) := []
  needsInitialization : FVarNames
  deriving Inhabited

private def mergeAssigned : Option FVarNames → FVarNames → Option FVarNames
  | none, assigned => some assigned
  | some previous, assigned => some (intersectFVars previous assigned)

mutual

/--
Track locals definitely assigned on every reachable path and record any local
read before such an assignment. Structured branch states are consumed by their
target block or loop, so assignments after an early branch cannot make a local
look initialized on that path.
-/
private def analyzeInstructions (localNames : FVarNames) :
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

private def analyzeInstruction (localNames : FVarNames)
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

private def localsNeedingInitialization (function : Function) : FVarNames :=
  let localNames := functionLocalNames function
  let empty := Std.HashSet.emptyWithCapacity function.locals.size
  (analyzeInstructions localNames empty empty function.body).needsInitialization

private def functionBodyFallsThrough (function : Function) : Bool :=
  let localNames := functionLocalNames function
  let empty := Std.HashSet.emptyWithCapacity function.locals.size
  (analyzeInstructions localNames empty empty function.body).fallthrough.isSome

/-- Restore the fresh zeroed locals observable at a real Wasm call boundary. -/
private def localInitializations (function : Function) : List Instruction :=
  let needed := localsNeedingInitialization function
  function.locals.toList.flatMap fun (fvarId, kind) =>
    if containsFVar needed fvarId then
      zeroValue kind ++ [.localSet fvarId]
    else
      []

private def restartInstructions (function : Function) (loopLabel : FVarId) :
    List Instruction :=
  parameterAssignments function ++ localInitializations function ++ [.br loopLabel]

private def boundLabels : List Instruction → List FVarId
  | [] => []
  | .block label body :: rest | .loop label body :: rest =>
      label :: (boundLabels body ++ boundLabels rest)
  | .ifElse thenBody elseBody :: rest =>
      boundLabels thenBody ++ boundLabels elseBody ++ boundLabels rest
  | _ :: rest => boundLabels rest
termination_by instructions => sizeOf instructions
decreasing_by all_goals simp_wf <;> omega

private def containsLabel (candidate : FVarId) (instructions : List Instruction) : Bool :=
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

private def freshLoopLabel (function : Function) : FVarId :=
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

private def rewriteInstructions (function : Function) (loopLabel : FVarId)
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

private def rewriteInstruction (function : Function) (loopLabel : FVarId)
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

private def containsDirectSelfTailCall (function : Function) :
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

private def instructionContainsDirectSelfTailCall (function : Function) :
    Instruction → Bool
  | .block _ body | .loop _ body => containsDirectSelfTailCall function body
  | .ifElse thenBody elseBody =>
      containsDirectSelfTailCall function thenBody ||
        containsDirectSelfTailCall function elseBody
  | _ => false
termination_by structural instruction => instruction

end

def rewriteFunction (function : Function) : Function × Nat :=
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

/-- Tail-call rewriting preserves the function's validation context; only its
body field changes. -/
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

private def argument : FVarId := ⟨`argument⟩
private def resultLocal : FVarId := ⟨`result⟩
private def scratchLocal : FVarId := ⟨`scratch⟩
private def exampleName : Name := `tail_recursive_example

private def exampleFunction : Function := {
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

private def exampleModule : Module := {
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

end Fir.Wasm.Emit.TailCall
