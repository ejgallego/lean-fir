module

public import Fir.Wasm.Validate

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

def localsNeedingInitialization (function : Function) : FVarNames :=
  let localNames := functionLocalNames function
  let empty := Std.HashSet.emptyWithCapacity function.locals.size
  (analyzeInstructions localNames empty empty function.body).needsInitialization

def functionBodyFallsThrough (function : Function) : Bool :=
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

def restartInstructions (function : Function) (loopLabel : FVarId) :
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

def nameOrdinalCore : Name → Nat
  | .num _ ordinal => ordinal
  | _ => 0

def labelOrdinalCore (label : FVarId) : Nat := nameOrdinalCore label.name

def maxLabelOrdinalCore : List FVarId → Nat
  | [] => 0
  | label :: rest => max (labelOrdinalCore label) (maxLabelOrdinalCore rest)

def freshLoopLabel (function : Function) : FVarId :=
  let stem := Name.str function.name "_firSelfTailLoop"
  let ordinal := maxLabelOrdinalCore (boundLabels function.body) + 1
  ⟨Name.num stem ordinal⟩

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

def rewriteStep (acc : Array Function × Nat) (f : Function) : Array Function × Nat :=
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

end Fir.Wasm.Emit.TailCall
