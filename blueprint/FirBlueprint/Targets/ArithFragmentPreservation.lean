import FirBlueprint.Targets.ArithFragmentAcceptance
import Mathlib.Data.Nat.Factorial.Basic
import FirBlueprint.Targets.CoreFragmentUniversal

/-! The concrete arithmetic import boundary for related final-LCNF calls. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirBlueprint.Targets.NatFragment (literalNatArgument NatArgument.transportHeap)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.ArithFragment
open private validationExternals externalNat natBinaryExternal natDecisionExternal
  natAddExternal natSubExternal natMulExternal natDecEqExternal natDecLtExternal natDecLeExternal
  from Fir.Validation.LCNF
open private FirBlueprint.Targets.NatArgument.decode from FirBlueprint.Targets.NatAdd

open private codeState yieldState bindParams_arity invokeSaturated sourceLetStep sourceStaged sourceCallSteps
  from FirBlueprint.Targets.CoreFragmentExecution

namespace FirBlueprint.Targets.ArithFragment

/-- All arithmetic results are unbounded naturals; decisions are the exact
unboxed UInt8 values used by the final impure interpreter. -/
def evalNatOperation (op : NatOperation) (left right : Nat) : Sum Nat UInt8 :=
  match op with
  | .add => .inl (left + right)
  | .sub => .inl (left - right)
  | .mul => .inl (left * right)
  | .eq => .inr (if left = right then 1 else 0)
  | .lt => .inr (if left < right then 1 else 0)
  | .le => .inr (if left ≤ right then 1 else 0)

def arithExternalResponse (runtime : RuntimeState) : Sum Nat UInt8 → ExternalResponse
  | .inl n => semanticNaturalExternalResponse runtime n
  | .inr b => semanticScalarExternalResponse runtime (.uint8 b)

def arithExternalBytes : Sum Nat UInt8 → Nat
  | .inl n => naturalAllocationBytes n
  | .inr _ => 0

/-- The selected validation import returns the exact arithmetic value,
including the interpreter's allocation and world state. -/
theorem validation_arithNat
    {request : ExternalRequest} {runtime : RuntimeState} {op : NatOperation}
    {leftValue rightValue : Value} {left right : Nat}
    (name : request.name = op.name) (args : request.args = #[leftValue, rightValue])
    (leftArg : NatArgument runtime leftValue left)
    (rightArg : NatArgument runtime rightValue right) :
    validationExternals.call request runtime =
      .ok (arithExternalResponse runtime (evalNatOperation op left right)) := by
  have world (n : Nat) : (literal runtime (.nat n)).1.world = runtime.world := by
    by_cases small : n ≤ maxTaggedPayload <;> simp [literal, alloc, small]
  have decodedLeft := leftArg.decode request
  have decodedRight := rightArg.decode request
  cases op <;> simp [NatOperation.name] at name <;>
    simp [validationExternals, name, natAddExternal, natSubExternal, natMulExternal,
      natDecEqExternal, natDecLtExternal, natDecLeExternal, natBinaryExternal,
      natDecisionExternal, args, decodedLeft, decodedRight, evalNatOperation,
      arithExternalResponse, semanticNaturalExternalResponse, semanticScalarExternalResponse,
      Bind.bind, Except.bind, Pure.pure, Except.pure, BoxedScalar.semanticValue, world]

/-- Checked concrete provider for the six binary natural imports. Decisions
read the same natural operands as arithmetic and leave memory unchanged. -/
def arithNatProvider : ConcreteExternalImpl where
  call request before := do
    let some op := NatOperation.ofName request.name |
      throw (.source (.externalFailure request.name "unsupported natural import"))
    unless request.paramKinds == #[.tobject, .tobject] && request.resultKind == op.resultKind do
      throw (.source (.externalFailure request.name "invalid natural import ABI"))
    let [leftLane, rightLane] := request.args.toList |
      throw (.source (.arityMismatch 2 request.args.size))
    let left ← decodeNaturalLane before.heap leftLane
    let right ← decodeNaturalLane before.heap rightLane
    match evalNatOperation op left right with
    | .inl n =>
      let (heap, word) ← allocateNatural before.heap n
      return concreteNaturalExternalResponse before heap word
    | .inr b => return concreteScalarExternalResponse before (.uint8 b)

/-- A budget for the actual result suffices for the provider call. The
result relation connects the exact heap, world, value, and external event
through the production external-response interface. -/
theorem arithNatProvider_refines
    {before : ConcreteRuntimeState} {witness : RefinementWitness} {runtime : RuntimeState}
    {request : ConcreteExternalRequest} {sourceRequest : ExternalRequest}
    {op : NatOperation} {leftValue rightValue : Value} {left right reserve : Nat}
    (related : ConcreteRuntimeRel before witness runtime)
    (requestRelated : ConcreteExternalRequestRel witness request sourceRequest)
    (name : sourceRequest.name = op.name)
    (params : request.paramKinds = #[.tobject, .tobject])
    (resultKind : request.resultKind = op.resultKind)
    (args : sourceRequest.args = #[leftValue, rightValue])
    (leftArg : NatArgument runtime leftValue left)
    (rightArg : NatArgument runtime rightValue right)
    (budget : before.heap.AddressSpaceBudget (arithExternalBytes (evalNatOperation op left right) + reserve)) :
    ∃ nextWitness response,
      arithNatProvider.call request before = .ok response ∧
      ConcreteExternalResponseRel witness nextWitness sourceRequest runtime request.resultKind
        response (arithExternalResponse runtime (evalNatOperation op left right)) ∧
      response.heap.AddressSpaceBudget reserve := by
  have count : request.args.toList.length = 2 := by
    simp [requestRelated.argsSize, args]
  obtain ⟨leftLane, rightLane, lanes⟩ :
      ∃ leftLane rightLane, request.args.toList = [leftLane, rightLane] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two _ count⟩
  have arrayLanes : request.args = #[leftLane, rightLane] := by
    simpa using congrArg List.toArray lanes
  have leftRelated := requestRelated.arguments 0 .tobject leftLane leftValue
    (by simp [params]) (by simp [arrayLanes]) (by simp [args])
  have rightRelated := requestRelated.arguments 1 .tobject rightLane rightValue
    (by simp [params]) (by simp [arrayLanes]) (by simp [args])
  have leftDecoded := decodeNaturalLane_refines related.heap leftRelated leftArg
  have rightDecoded := decodeNaturalLane_refines related.heap rightRelated rightArg
  have opFound : NatOperation.ofName request.name = some op := by
    rw [requestRelated.name, name, NatOperation.ofName_name]
  have accepted :
      (request.paramKinds == #[.tobject, .tobject] && request.resultKind == op.resultKind) = true := by
    rw [params, resultKind]
    cases op <;> rfl
  cases evaluated : evalNatOperation op left right with
  | inl n =>
    have kind : request.resultKind = .tobject := by
      rw [resultKind]
      cases op <;> simp [evalNatOperation] at evaluated <;> rfl
    rw [evaluated, arithExternalBytes] at budget
    obtain ⟨heap, word, allocated, rest⟩ :=
      related.heap.frontier.allocateNatural_eq_ok_of_budget n budget (Nat.le_add_right ..)
    obtain ⟨nextWitness, response, _⟩ :=
      FirTalos.Concrete.ConcreteRuntimeRel.naturalExternalResponse related sourceRequest
        heap word n allocated
    refine ⟨nextWitness, concreteNaturalExternalResponse before heap word, ?_, ?_, ?_⟩
    · simp [arithNatProvider, opFound, accepted, lanes, leftDecoded, rightDecoded,
        evaluated, allocated, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · rw [kind]
      exact response
    · simpa [concreteNaturalExternalResponse] using rest
  | inr b =>
    have kind : request.resultKind = .uint8 := by
      rw [resultKind]
      cases op <;> simp [evalNatOperation] at evaluated <;> rfl
    refine ⟨witness, concreteScalarExternalResponse before (.uint8 b), ?_, ?_, ?_⟩
    · simp [arithNatProvider, opFound, accepted, lanes, leftDecoded, rightDecoded,
        evaluated, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · rw [kind]
      exact FirTalos.Concrete.ConcreteRuntimeRel.scalarExternalResponse related sourceRequest (.uint8 b)
    · simpa [evaluated, arithExternalBytes, concreteScalarExternalResponse] using budget

private def operationRequest (op : NatOperation) (target : LCNF.Decl .impure)
    (left right : Value) : ExternalRequest :=
  { name := op.name, args := #[left, right], paramTypes := target.params.map (·.type),
    resultType := target.type }

/-- The caller's continuation sees the real validation result, its precise
allocation effects, and one external event. -/
def arithExternalAfter (op : NatOperation) (target : LCNF.Decl .impure)
    (runtime : RuntimeState) (leftValue rightValue : Value) (left right : Nat) :
    RuntimeState × Value :=
  let response := arithExternalResponse runtime (evalNatOperation op left right)
  (semanticExternalRuntimeAfter (operationRequest op target leftValue rightValue) runtime response,
    response.value)

variable {program : Fir.LeanIR.ImpureProgram}

/-- The exact frontier reservation of a successful path through an arithmetic-fragment body.
The call rule charges the callee and the continuation separately, so the
finite derivation can contain any number of recursive calls. -/
inductive ArithExecutionBudget (program : Fir.LeanIR.ImpureProgram) :
    RuntimeState → Env → LCNF.Code .impure → RuntimeState → Value → Nat → Prop where
  | ret {id : FVarId} (found : lookup env id = some value) :
      ArithExecutionBudget program runtime env (.return id) runtime value 0
  | literal (source : decl.value = .lit (.nat n))
      (next : ArithExecutionBudget program (literal runtime (.nat n)).1
        (bind env decl.fvarId (literal runtime (.nat n)).2) tail final result bytes) :
      ArithExecutionBudget program runtime env (.let decl tail) final result
        (naturalAllocationBytes n + bytes)
  | ctor (source : decl.value = .ctor info args)
      (operands : evalArgs env args = .ok fields)
      (allocated : allocCtor runtime info fields = .ok (middle, value))
      (next : ArithExecutionBudget program middle (bind env decl.fvarId value)
        tail final result bytes) :
      ArithExecutionBudget program runtime env (.let decl tail) final result
        (constructorAllocationBytes info + bytes)
  | proj {id : FVarId} (source : decl.value = .oproj index id)
      (found : lookup env id = some object)
      (projected : getObjectField runtime object index = .ok value)
      (next : ArithExecutionBudget program runtime (bind env decl.fvarId value)
        tail final result bytes) :
      ArithExecutionBudget program runtime env (.let decl tail) final result bytes
  | caseOf (selected : SourceCaseResult runtime env cases arm)
      (next : ArithExecutionBudget program runtime env arm final value bytes) :
      ArithExecutionBudget program runtime env (.cases cases) final value bytes
  | call {target : LCNF.Decl .impure} (source : decl.value = .fap name args)
      (operands : evalArgs env args = .ok values)
      (found : program.findDecl? name = some target)
      (code : target.value = .code body)
      (nonempty : 0 < target.params.size)
      (bound : bindParams target.params values = .ok calleeEnv)
      (callee : ArithExecutionBudget program runtime calleeEnv body middle value calleeBytes)
      (next : ArithExecutionBudget program middle (bind env decl.fvarId value)
        tail final result bytes) :
      ArithExecutionBudget program runtime env (.let decl tail) final result (calleeBytes + bytes)
  | external {op : NatOperation} {target : LCNF.Decl .impure}
      (source : decl.value = .fap op.name args)
      (operands : evalArgs env args = .ok #[leftValue, rightValue])
      (found : program.findDecl? op.name = some target)
      (declaration : target.value = .extern metadata)
      (bound : bindParams target.params #[leftValue, rightValue] = .ok calleeEnv)
      (leftArg : NatArgument runtime leftValue left)
      (rightArg : NatArgument runtime rightValue right)
      (next : ArithExecutionBudget program
        (arithExternalAfter op target runtime leftValue rightValue left right).1
        (bind env decl.fvarId (arithExternalAfter op target runtime leftValue rightValue left right).2)
        tail final result bytes) :
      ArithExecutionBudget program runtime env (.let decl tail) final result
        (arithExternalBytes (evalNatOperation op left right) + bytes)

private theorem sourceExternalSteps {runtime final : RuntimeState}
    {env calleeEnv finalEnv : Env} {decl : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {target : LCNF.Decl .impure} {op : NatOperation}
    {args : Array (LCNF.Arg .impure)} {leftValue rightValue result : Value}
    {left right steps : Nat} {metadata : Lean.ExternAttrData}
    (source : decl.value = .fap op.name args)
    (operands : evalArgs env args = .ok #[leftValue, rightValue])
    (found : program.findDecl? op.name = some target) (external : target.value = .extern metadata)
    (bound : bindParams target.params #[leftValue, rightValue] = .ok calleeEnv)
    (leftArg : NatArgument runtime leftValue left) (rightArg : NatArgument runtime rightValue right)
    (next : ExecSteps validationExternals steps
      (codeState program (arithExternalAfter op target runtime leftValue rightValue left right).1
        (bind env decl.fvarId (arithExternalAfter op target runtime leftValue rightValue left right).2) tail)
      (yieldState program final finalEnv result)) :
    ∃ count, ExecSteps validationExternals count (codeState program runtime env (.let decl tail))
      (yieldState program final finalEnv result) := by
  let staged := { pushBindFrame (codeState program runtime env (.let decl tail)) decl tail with
    control := .invokeName op.name #[leftValue, rightValue] }
  let waiting := { staged with env := calleeEnv, joins := [] }
  let request := operationRequest op target leftValue rightValue
  let response := arithExternalResponse runtime (evalNatOperation op left right)
  have arity := bindParams_arity bound
  have enter := invokeSaturated (state := staged) rfl found (by simp [arity]) bound
  rw [external] at enter
  have classified : coreStep staged = .external request waiting := enter
  have called : validationExternals.call request waiting.runtime = .ok response :=
    validation_arithNat rfl rfl leftArg rightArg
  have invoked : executeStep validationExternals staged = .next (resumeExternal request waiting response) := by
    simp only [executeStep, classified, called]
  exact ⟨steps + 1 + 1 + 1, .step (sourceStaged source operands) (.step invoked (.step rfl next))⟩

private theorem ArithExecutionBudget.yields {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (execution : ArithExecutionBudget program runtime env code final value bytes) :
    ∃ steps finalEnv, ExecSteps validationExternals steps (codeState program runtime env code)
      (yieldState program final finalEnv value) := by
  induction execution with
  | ret found =>
    rename_i currentEnv _ _ _
    exact ⟨1, currentEnv, .step
      (by simp [executeStep, coreStep, codeState, yieldState, lookupValue, found]) (.refl _)⟩
  | literal source _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step (sourceLetStep (by
      simp [evalLetValue, codeState, source, pure, Except.pure])) continued⟩
  | ctor source operands allocated _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step (sourceLetStep (by
      simp [evalLetValue, codeState, source, operands, allocated,
        Bind.bind, Except.bind, pure, Except.pure])) continued⟩
  | proj source found projected _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step (sourceLetStep (by
      simp [evalLetValue, codeState, source, lookupValue, found, projected,
        Bind.bind, Except.bind, pure, Except.pure])) continued⟩
  | caseOf selected _ ih =>
    obtain ⟨discr, tag, lookedUp, tagged, chosen⟩ := selected
    obtain ⟨steps, finalEnv, continued⟩ := ih
    exact ⟨steps + 1, finalEnv, .step
      (by simp [executeStep, coreStep, codeState, lookedUp, tagged, chosen]) continued⟩
  | call source operands found code nonempty bound _ _ callIH nextIH =>
    obtain ⟨_, _, calleeSteps⟩ := callIH
    obtain ⟨_, finalEnv, nextSteps⟩ := nextIH
    obtain ⟨steps, executed⟩ := sourceCallSteps source operands found code nonempty bound calleeSteps nextSteps
    exact ⟨steps, finalEnv, executed⟩
  | external source operands found external bound leftArg rightArg _ ih =>
    obtain ⟨_, finalEnv, continued⟩ := ih
    obtain ⟨steps, executed⟩ := sourceExternalSteps source operands found external bound leftArg rightArg continued
    exact ⟨steps, finalEnv, executed⟩

/-- The allocation derivation follows the real interpreter to its complete
successful observation, including the trace of arithmetic and decision imports. -/
theorem ArithExecutionBudget.evaluates {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (execution : ArithExecutionBudget program runtime env code final value bytes) :
    ExecEvaluates validationExternals (codeState program runtime env code)
      (ReturnedObservation final value) := by
  obtain ⟨steps, finalEnv, stepped⟩ := execution.yields
  exact ⟨steps, yieldState program final finalEnv value, stepped, rfl⟩

/-- A saturated invocation of a code declaration executes the charged body. -/
theorem ArithExecutionBudget.entryEvaluates {name : Name} {decl : LCNF.Decl .impure}
    {args : Array Value} {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (found : program.findDecl? name = some decl)
    (body : decl.value = .code code) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (execution : ArithExecutionBudget program runtime env code final value bytes) :
    ExecEvaluates validationExternals (initialState program name args runtime)
      (ReturnedObservation final value) := by
  apply NatFragment.prependStep _ execution.evaluates
  rw [executeStep, invokeSaturated (state := initialState program name args runtime) rfl found positive bound, body]
  rfl

open FirTalos (AdaptedModule LabelContext findFVar? instructions instruction callIndex? abiKind
  functionTerminal findFunctionTarget? findImportTarget? adapt)
open Fir.LeanIR.ImpureHygiene (paramIds codeBinders)
open FirBlueprint.Contracts.CoreFragment (Scope CoreCode CoreLet CoreCaseTable ObjectConstructor isCodeDecl)
open FirBlueprint.Targets.CoreFragment (AllObjectFields CoreReads ObjectLocal compileCoreReturn
  literalHostStep constructorHostStep objectProjectionHostStep)
open FirBlueprint.Targets.NatFragment (objectRows)
open private relatedWord wpHostLet wpTagReturn resolvedContracts from FirBlueprint.Targets.CoreFragmentPreservation
open private FirBlueprint.Targets.CoreFragment.AllObjectFields.literal
  FirBlueprint.Targets.CoreFragment.AllObjectFields.constructor
  FirBlueprint.Targets.CoreFragment.AllObjectFields.projection
  wpDirectLet clearFailure_eq
  FirBlueprint.Targets.CoreFragment.ObjectWords.objects from FirBlueprint.Targets.CoreFragmentUniversal
open private FirTalos.Concrete.lookup_eq_some_mem FirTalos.Concrete.bindParamPairsFold_eq
  FirTalos.Concrete.findFVar?_append_eq_some_of_getElem?
  from FirTalos.ConcreteReuseCapacityCacheCorrectness
open private filterMapM_member adaptRows chooseAlt_ctor
  from FirBlueprint.Targets.CoreFragmentUniversalLayout
open private targetMember compilerCaseMode from FirBlueprint.Targets.CoreFragmentLowering
open private declNameOfLookup physicalLocalSlot from FirBlueprint.Targets.CoreFragmentAcceptance
open private StableLocals lowerArithDeclaration
  compiledValue effectiveKind collectedRows extendLocals updatesOfArm compileArithCode
  compileCaseTable compileCaseArm externalType lookupOfMember from FirBlueprint.Targets.ArithFragmentLowering
open private arithNamesNodup noImportForCode coreAdaptedFunctions adaptArithBody
  layoutExports importedDecl importOfExtern sameDeclaration from FirBlueprint.Targets.ArithFragmentAcceptance
open private scalarCaseTags from FirBlueprint.Contracts.ArithFragment

variable {entry : Name} {symbolic : Fir.Wasm.Module} {target : AdaptedModule}

private theorem lowerFunctions (source : ArithProgram program entry)
    (lowered : lowerSupported program = .ok symbolic) :
    program.decls.filterMapM (lowerDecl program #[]) = .ok symbolic.functions := by
  have lowering : lower program = .ok symbolic := by
    cases checked : validateSupported program <;> cases ran : lower program <;>
      simp_all [lowerSupported, Bind.bind, Except.bind, pure, Except.pure]
  unfold lower lowerWithClosureTargetFilter at lowering
  simp only [arithCacheEmpty source, Option.map_none, ← show
    lowerDecl program #[] = lowerDeclWithClosureCandidates program #[] none from rfl,
    Bind.bind, Except.bind, pure, Except.pure] at lowering
  split at lowering <;> try contradiction
  rename_i fns collected
  split at lowering <;> try contradiction
  split at lowering <;> try contradiction
  cases lowering
  exact collected

private theorem loweredMember (source : ArithProgram program entry)
    (lowered : lowerSupported program = .ok symbolic)
    {decl : LCNF.Decl .impure} {fn : Function}
    (member : decl ∈ program.decls.toList)
    (emitted : lowerDecl program #[] decl = .ok (some fn)) :
    fn ∈ symbolic.functions := by
  have ran := lowerFunctions source lowered
  rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray] at ran
  cases eq : program.decls.toList.filterMapM (lowerDecl program #[]) with
  | error e => simp [eq] at ran
  | ok fns =>
    simp [eq] at ran
    rw [← ran]
    simpa using filterMapM_member eq member emitted

private theorem functionNamesUnique (source : ArithProgram program entry)
    (profile : ArithModule program symbolic) :
    (symbolic.functions.toList.map (·.name)).Nodup := by
  rw [profile.names]
  exact ((List.filter_sublist ..).map _).nodup (arithNamesNodup source)

private theorem findFunction_exact (source : ArithProgram program entry)
    (profile : ArithModule program symbolic) {fn : Function} (member : fn ∈ symbolic.functions) :
    ∃ i, symbolic.functions.findIdx? (·.name == fn.name) = some i ∧
      symbolic.functions[i]? = some fn := by
  obtain ⟨index, inBounds, atIndex⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr member)
  have bound : index < symbolic.functions.size := by simpa using inBounds
  have atIndex' : symbolic.functions[index] = fn := atIndex
  have idx : symbolic.functions.findIdx? (·.name == fn.name) = some index := by
    refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨bound, by simp [atIndex'], ?_⟩
    intro j lt
    have inRange : j < symbolic.functions.size := Nat.lt_trans lt bound
    have names := functionNamesUnique source profile
    by_contra same
    have eq : symbolic.functions[j].name = fn.name := by simpa using same
    have sameIndex : j = index := List.nodup_iff_eq_of_getElem_eq.mp names j index
      (by simpa using inRange) (by simpa using bound) (by simpa [atIndex'] using eq)
    exact (Nat.ne_of_lt lt) sameIndex
  exact ⟨index, idx, (Array.getElem?_eq_getElem bound).trans (congrArg some atIndex')⟩

private theorem codeImportAbsent (source : ArithProgram program entry)
    (profile : ArithModule program symbolic) {name : Name} {decl : LCNF.Decl .impure}
    (found : program.findDecl? name = some decl) {body : LCNF.Code .impure}
    (code : decl.value = .code body) :
    findImportTarget? symbolic (.declaration name) = none := by
  have absent := noImportForCode source profile (targetMember found) (by simp [isCodeDecl, code])
  rw [declNameOfLookup found] at absent
  exact Array.findIdx?_eq_none_iff.mpr fun imp mem =>
    Bool.eq_false_iff.mpr (Array.find?_eq_none.mp absent imp mem)

/-- The compiler and adapter equations at one internal declaration, including
the numeric index used for direct calls and for its public export. -/
private structure ArithDeclarationLayout (program : Fir.LeanIR.ImpureProgram)
    (symbolic : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (name : Name) (decl : LCNF.Decl .impure) (code : LCNF.Code .impure)
    (fn : Function) (wasm : Wasm.Function) (index : Nat) : Prop where
  profile : ArithFunction program decl fn
  compiled : compileCode { program, localKinds := functionBindings fn } code = .ok fn.body
  adapted : ∃ body, instructions symbolic fn [] fn.body = .ok body ∧
    wasm.body = body ++ functionTerminal symbolic fn
  params : wasm.params = List.replicate fn.params.size .i32
  locals : wasm.locals = List.replicate fn.locals.size .i32
  results : wasm.results = [.i32]
  called : callIndex? symbolic (.declaration name) = some index
  defined : target.wasmModule.imports[index]? = none
  found : target.wasmModule.funcs[index - target.wasmModule.imports.length]? = some wasm
  exported : target.wasmModule.findExport name.toString = some index

private theorem arithDeclarationLayout (source : ArithProgram program entry)
    (canonical : CanonicalArithProgram program) (profile : ArithModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic) (adapted : adapt symbolic = .ok target)
    {name : Name} {decl : LCNF.Decl .impure} (found : program.findDecl? name = some decl)
    {code : LCNF.Code .impure} (bodyEq : decl.value = .code code) :
    ∃ fn wasm index, ArithDeclarationLayout program symbolic target name decl code fn wasm index := by
  have member := targetMember found
  obtain ⟨fn, loweredDecl, fnProfile⟩ :=
    lowerArithDeclaration source canonical member bodyEq
  have present := loweredMember source lowered member loweredDecl
  obtain ⟨i, idx, atIndex⟩ := findFunction_exact source profile present
  obtain ⟨row⟩ := LoweredInternalDeclaration.exists_of_lowerDecl bodyEq loweredDecl
  have compiled : compileCode { program, localKinds := functionBindings fn } code = .ok fn.body := by
    have eq := row.bodyCompiled
    change compileCode row.context code = .ok row.symbolicBody at eq
    rw [show row.symbolicBody = fn.body from (congrArg Function.body row.sourceFunctionEq).symm] at eq
    change compileCode { program, localKinds := row.localKinds } code = .ok fn.body at eq
    rwa [show row.localKinds = functionBindings fn from row.localKindsExact] at eq
  have named : fn.name = name := fnProfile.name.trans (declNameOfLookup found)
  rw [named] at idx
  obtain ⟨fns, adaptedFns, targetEq⟩ := adapt_preserves_module_layout adapted
  obtain ⟨fs, selected, aligned⟩ := coreAdaptedFunctions source profile canonical
  have sameFns := Except.ok.inj (selected.symm.trans adaptedFns)
  subst fs
  have bound : i < symbolic.functions.toList.length := by
    simpa using (Array.getElem?_eq_some_iff.mp atIndex).choose
  have wasmBound : i < fns.length := by rwa [← aligned.length_eq]
  let wasm := fns[i]
  obtain ⟨tape, success, _⟩ := adaptArithBody source profile canonical
    (profile.bodies fn present) []
  have actualFn : FirTalos.function symbolic fn = .ok wasm := by
    have mapAt : ∀ {xs : List Function} {ys : List Wasm.Function} {n : Nat} {f : Function} {g : Wasm.Function},
        xs.mapM (FirTalos.function symbolic) = .ok ys →
        xs[n]? = some f → ys[n]? = some g → FirTalos.function symbolic f = .ok g := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ _ eq; simp at eq
      | cons hd tl ih =>
        intro ys n f g eq atF atG
        cases step : FirTalos.function symbolic hd <;> cases next : tl.mapM (FirTalos.function symbolic) <;>
          simp [List.mapM_cons, step, next, Bind.bind, Except.bind, pure, Except.pure] at eq
        subst ys
        cases n with
        | zero => simpa [Option.some.inj (by simpa using atF : some hd = some f),
            Option.some.inj (by simpa using atG : some _ = some g)] using step
        | succ n => exact ih next (by simpa using atF) (by simpa using atG)
    apply mapAt (n := i) adaptedFns
    · simpa using atIndex
    · exact List.getElem?_eq_getElem wasmBound
  simp [FirTalos.function, success, Bind.bind, Except.bind, pure, Except.pure] at actualFn
  have lane (row : FVarId × AbiKind) (member : row ∈ (fn.params ++ fn.locals).toList) :
      abiKind row.2 = .i32 := by
    exact fnProfile.lanes row member
  have params : wasm.params = List.replicate fn.params.size .i32 := by
    rw [← actualFn]
    apply List.map_eq_replicate_iff.mpr
    intro row member
    exact lane row (by simp [Array.toList_append, member])
  have locals : wasm.locals = List.replicate fn.locals.size .i32 := by
    rw [← actualFn]
    apply List.map_eq_replicate_iff.mpr
    intro row member
    exact lane row (by simp [Array.toList_append, member])
  have results : wasm.results = [.i32] := by
    obtain ⟨kind, _, resultEq, object⟩ := fnProfile.result
    have lane : abiKind kind = .i32 := by cases kind <;> first | rfl | cases object
    rw [← actualFn]
    simp [resultEq, lane]
  have body : wasm.body = tape ++ functionTerminal symbolic fn :=
    (congrArg Wasm.Function.body actualFn).symm
  let index := symbolic.imports.size + i
  have lengthImp := adapt_preserves_import_count adapted
  refine ⟨fn, wasm, index, fnProfile, compiled, ⟨tape, success, body⟩,
    params, locals, results, ?_, ?_, ?_, ?_⟩
  · simp [callIndex?, findFunctionTarget?, codeImportAbsent source profile found bodyEq, idx, index]
  · apply List.getElem?_eq_none
    simp [index, lengthImp]
  · rw [lengthImp, show index - symbolic.imports.size = i by simp [index], targetEq]
    exact List.getElem?_eq_getElem wasmBound
  · apply adapt_findExport_of_sourceExport adapted _ idx
    rw [layoutExports profile]
    exact Array.mem_map.mpr ⟨fn, present, named⟩

private abbrev physical (word : Word32) : Wasm.Value := physicalOfLane (.word32 word)

private abbrev ObjectWords (witness : RefinementWitness) (words : List Word32) (values : List Value) :=
  List.Forall₂ (fun word value => ValueRel witness .tobject (.word32 word) value) words values

private inductive LocalValue (witness : RefinementWitness) :
    AbiKind → Word32 → Value → Prop where
  | object (kindOk : kind.isObjectLike = true)
      (related : ValueRel witness .tobject (.word32 word) value) :
      LocalValue witness kind word value
  | byte (related : ValueRel witness .uint8 (.word32 word) value) :
      LocalValue witness .uint8 word value

private theorem LocalValue.witnessExtension {witness next : RefinementWitness}
    {kind : AbiKind} {word : Word32} {value : Value}
    (related : LocalValue witness kind word value) (extension : witness.Extends next) :
    LocalValue next kind word value := by
  cases related with
  | object ok related => exact .object ok (related.witnessExtension extension)
  | byte related => exact .byte (related.witnessExtension extension)

private theorem LocalValue.asObject {witness : RefinementWitness}
    {kind : AbiKind} {word : Word32} {value : Value}
    (related : LocalValue witness kind word value) (object : kind.isObjectLike = true) :
    ValueRel witness .tobject (.word32 word) value := by
  cases related with
  | object _ related => exact related
  | byte _ => cases object

private def ArithLocals (fn : Function) (witness : RefinementWitness) (env : Env)
    (locals : Wasm.Locals) : Prop :=
  ∀ {id : FVarId} {value : Value}, lookup env id = some value →
    ∃ slot word kind, findFVar? (functionBindings fn) id = some slot ∧
      findLocalKind? (functionBindings fn) id = some kind ∧
      locals.get slot = some (physical word) ∧ LocalValue witness kind word value

private theorem ArithLocals.read {fn : Function} {witness : RefinementWitness} {env : Env}
    {locals : Wasm.Locals} {id : FVarId} {value : Value} {slot : Nat} {kind : AbiKind}
    (related : ArithLocals fn witness env locals) (found : lookup env id = some value)
    (indexed : findFVar? (functionBindings fn) id = some slot)
    (typed : findLocalKind? (functionBindings fn) id = some kind) :
    ∃ word, locals.get slot = some (physical word) ∧ LocalValue witness kind word value := by
  obtain ⟨i, word, k, foundIndex, foundKind, load, repr⟩ := related found
  rw [indexed] at foundIndex
  rw [typed] at foundKind
  cases foundIndex
  cases foundKind
  exact ⟨word, load, repr⟩

private theorem evaluateObjectReads {fn : Function} {witness : RefinementWitness} {env : Env}
    {locals : Wasm.Locals} {args : Array (LCNF.Arg .impure)} {rows : LocalKinds} {slots : List Nat} {values : Array Value}
    (reads : CoreReads fn args.toList slots)
    (argRows : args.toList = rows.map (fun row => .fvar row.1))
    (objects : ∀ row ∈ rows, ObjectLocal (functionBindings fn) row) (related : ArithLocals fn witness env locals)
    (evaluated : evalArgs env args = .ok values) :
    ∃ words, List.Forall₂ (fun i v => locals.get i = some v) slots (words.map physical) ∧
      ObjectWords witness words values.toList := by
  have listEq : args.toList.mapM (evalArg env) = .ok values.toList := by
    rw [← Array.toList_mapM]
    change Array.toList <$> evalArgs env args = _
    rw [evaluated]
    rfl
  clear evaluated
  generalize args.toList = xs at reads listEq argRows
  generalize values.toList = vs at listEq ⊢
  induction reads generalizing vs rows with
  | nil =>
    simp [List.mapM_nil, pure, Except.pure] at listEq
    subst vs
    exact ⟨[], .nil, .nil⟩
  | @cons id slot args slots indexed rest ih =>
    cases rows with
    | nil => simp at argRows
    | cons row rows =>
      obtain ⟨named, tailEq⟩ : id = row.1 ∧ args = rows.map (fun row => .fvar row.1) := by
        simpa using argRows
      have typed := objects row (by simp)
      obtain ⟨rowId, kind⟩ := row
      dsimp only at named
      subst rowId
      cases found : lookup env id with
      | none => simp [List.mapM_cons, evalArg, found, Bind.bind, Except.bind] at listEq
      | some value =>
        cases mapped : args.mapM (evalArg env) with
        | error err => simp [List.mapM_cons, evalArg, found, mapped, Bind.bind, Except.bind] at listEq
        | ok values =>
          simp [List.mapM_cons, evalArg, found, mapped, Bind.bind, Except.bind, pure, Except.pure] at listEq
          subst vs
          obtain ⟨word, loaded, repr⟩ := related.read found indexed typed.1
          obtain ⟨words, loads, reprs⟩ := ih (fun row mem => objects row (List.mem_cons_of_mem _ mem)) tailEq values mapped
          exact ⟨word :: words, .cons loaded loads, .cons (repr.asObject typed.2) reprs⟩

private structure ArithState (runtime : RuntimeState) (store : Wasm.Store Host)
    (witness : RefinementWitness) (bytes : Nat) : Prop where
  related : ConcreteRuntimeRel store.host.runtime witness runtime
  objects : AllObjectFields runtime
  installed : store.host.externals = arithNatProvider
  clear : store.host.failure? = none
  budget : store.host.runtime.heap.AddressSpaceBudget bytes

private structure ArithFrame (fn : Function) (runtime : RuntimeState) (store : Wasm.Store Host)
    (witness : RefinementWitness) (bytes : Nat) (env : Env) (locals : Wasm.Locals) : Prop where
  state : ArithState runtime store witness bytes
  related : ArithLocals fn witness env locals
  slots : locals.params.length + locals.locals.length = (functionBindings fn).length
  empty : locals.values = []

private theorem ArithFrame.write {fn : Function} {runtime middle : RuntimeState}
    {initial after : Wasm.Store Host} {witness nextWitness : RefinementWitness}
    {bytes restBytes slot : Nat} {env : Env} {locals : Wasm.Locals} {id : FVarId}
    {value : Value} {word : Word32} {kind : AbiKind}
    (frame : ArithFrame fn runtime initial witness bytes env locals)
    (dest : findFVar? (functionBindings fn) id = some slot)
    (typed : findLocalKind? (functionBindings fn) id = some kind)
    (extension : witness.Extends nextWitness)
    (state : ArithState middle after nextWitness restBytes)
    (represented : LocalValue nextWitness kind word value) :
    ∃ updated, locals.set? slot (physical word) = some updated ∧
      ArithFrame fn middle after nextWitness restBytes (bind env id value) updated := by
  have bounded := findFVar?_lt_length dest
  obtain ⟨updated, stored⟩ := locals_set?_exists (value := physical word) (by rwa [frame.slots])
  have lengths := locals_lengths_of_set? stored
  have update := localUpdate_of_set? stored
  have stackUnchanged : updated.values = locals.values := by
    unfold Wasm.Locals.set? at stored
    split at stored
    · cases stored; rfl
    · split at stored
      · cases stored; rfl
      · cases stored
  refine ⟨updated, stored, state, ?_, by rw [lengths.1, lengths.2, frame.slots],
    stackUnchanged.trans frame.empty⟩
  intro candidate old found
  by_cases same : id.name = candidate.name
  · have eq : value = old := by simpa [Fir.LeanIR.Impure.bind, lookup, same] using found
    subst old
    refine ⟨slot, word, kind, ?_, ?_, update.1, represented⟩
    · rwa [← findFVar?_eq_of_name_eq _ same]
    · have eq : id = candidate := congrArg FVarId.mk same
      exact eq ▸ typed
  · have oldFound : lookup env candidate = some old := by simpa [Fir.LeanIR.Impure.bind, lookup, same] using found
    obtain ⟨index, raw, oldKind, foundIndex, oldTyped, loaded, related⟩ := frame.related oldFound
    have different := findFVar?_ne_of_name_ne _ same dest foundIndex
    exact ⟨index, raw, oldKind, foundIndex, oldTyped, (update.2 different.symm).trans loaded,
      related.witnessExtension extension⟩

private theorem arithEntryFrame {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : ArithDeclarationLayout program symbolic target name decl code fn wasm index)
    {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {bytes : Nat} {args : Array Value} {words : List Word32} {env : Env}
    (state : ArithState runtime initial witness bytes)
    (bound : bindParams decl.params args = .ok env)
    (related : ObjectWords witness words args.toList) :
    ArithFrame fn runtime initial witness bytes env (wasm.toLocals (words.map physical)) := by
  have arity := bindParams_arity bound
  have wordsSize : words.length = args.size := by simpa using related.length_eq
  have paramsSize : fn.params.size = decl.params.size := by simp [layout.profile.params, objectRows, paramIds]
  have envEq : env = ((decl.params.toList.zip args.toList).map
      (fun pair => (pair.fst.fvarId, pair.snd))).reverse := by
    simp only [bindParams, arity, beq_self_eq_true, ↓reduceIte,
      FirTalos.Concrete.bindParamPairsFold_eq, List.append_nil, Except.ok.injEq] at bound
    exact bound.symm
  refine ⟨state, ?_, by simp [Wasm.Function.toLocals, functionBindings, layout.locals,
    paramsSize, wordsSize, arity], rfl⟩
  intro id value found
  rw [envEq] at found
  obtain ⟨candidate, mem, named⟩ := FirTalos.Concrete.lookup_eq_some_mem found
  rw [List.mem_reverse] at mem
  obtain ⟨i, inBounds, atRow⟩ := List.mem_iff_getElem.mp mem
  have zipBound : i < min decl.params.toList.length args.toList.length := by
    simpa only [List.length_map, List.length_zip] using inBounds
  have paramBound := Nat.lt_of_lt_of_le zipBound (Nat.min_le_left ..)
  have semanticBound := Nat.lt_of_lt_of_le zipBound (Nat.min_le_right ..)
  have wordBound : i < words.length := by simpa [wordsSize] using semanticBound
  rw [List.getElem_map, List.getElem_zip] at atRow
  have candidateEq : decl.params.toList[i].fvarId = candidate := congrArg Prod.fst atRow
  have valueEq : args.toList[i] = value := congrArg Prod.snd atRow
  have bindingBound : i < fn.params.toList.length := by simpa [paramsSize] using paramBound
  have binding : fn.params.toList[i]? = some (candidate, .tobject) := by
    rw [List.getElem?_eq_getElem bindingBound]
    simpa [layout.profile.params, objectRows, paramIds] using congrArg (fun id => (id, AbiKind.tobject)) candidateEq
  have unique : (fn.params.toList.map (·.fst.name)).Nodup := by
    simpa [Array.toList_append] using (List.nodup_append.mp
      (by simpa [Array.toList_append, List.map_append] using layout.profile.distinctLocals :
        ((fn.params.toList.map (·.fst.name)) ++ fn.locals.toList.map (·.fst.name)).Nodup)).1
  have inBindings : (id, .tobject) ∈ functionBindings fn := by
    have mem := List.mem_of_getElem? binding
    have eq : candidate = id := congrArg FVarId.mk named
    exact List.mem_append_left _ (eq ▸ mem)
  have localKind := lookupOfMember (functionBindings fn) id .tobject
    (by simpa only [functionBindings, Array.toList_append] using layout.profile.distinctLocals) inBindings
  refine ⟨i, words[i], .tobject, FirTalos.Concrete.findFVar?_append_eq_some_of_getElem? unique binding named,
    localKind, ?_, ?_⟩
  · simp [Wasm.Function.toLocals, Wasm.Locals.get, wordBound]
  · rw [← valueEq]
    exact .object rfl (related.get wordBound semanticBound)

private theorem arithFunctionReturns {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : ArithDeclarationLayout program symbolic target name decl code fn wasm index)
    {env : Wasm.HostEnv Host} {initial final : Wasm.Store Host}
    {args : List Wasm.Value} {result : Wasm.Value}
    (arity : args.length = decl.params.size)
    (body : Wasm.wp target.wasmModule wasm.body (ExactReturnControlPost final result)
      initial (wasm.toLocals args) env) :
    Wasm.TerminatesWith env target.wasmModule index initial args.reverse
      (ExactReturnPost final result []) := by
  have arityEq : wasm.numParams = args.reverse.length := by
    simp [Wasm.Function.numParams, layout.params, layout.profile.params, objectRows, paramIds, arity]
  apply terminatesWith_of_wp_body_at layout.defined layout.found
  rw [arityEq, List.take_length, List.reverse_reverse]
  apply Wasm.wp.conseq _ body
  intro continuation returned
  change continuation = .Return final [result] at returned
  subst continuation
  simp [FunctionBodyPost, layout.results, ExactReturnPost, arityEq]

private def ArithRun (module : Wasm.Module) (hosts : ResolvedHosts) (code : Wasm.Program)
    (initial : Wasm.Store Host) (locals : Wasm.Locals) (witness : RefinementWitness)
    (final : RuntimeState) (value : Value) (reserve : Nat) : Prop :=
  ∃ after word nextWitness, witness.Extends nextWitness ∧
    ArithState final after nextWitness reserve ∧ ValueRel nextWitness .tobject (.word32 word) value ∧
    Wasm.wp module code (ExactReturnControlPost after (physical word)) initial locals hosts.env

private theorem arithHostLet {module : Wasm.Module} {hosts : ResolvedHosts}
    {fn : Function} {runtime middle final : RuntimeState}
    {initial after : Wasm.Store Host} {witness nextWitness : RefinementWitness}
    {bytes pending reserve dest index : Nat} {env : Env} {locals : Wasm.Locals}
    {id : FVarId} {boundValue finalValue : Value} {word : Word32} {words : List Word32} {kind : AbiKind}
    {slots : List Nat} {rest : Wasm.Program} {imp : Wasm.ImportDecl}
    {step : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    (satisfies : hosts.env.Satisfies module hosts.spec)
    (frame : ArithFrame fn runtime initial witness bytes env locals)
    (storedAt : findFVar? (functionBindings fn) id = some dest)
    (typed : findLocalKind? (functionBindings fn) id = some kind)
    (extension : witness.Extends nextWitness)
    (state : ArithState middle after nextWitness pending)
    (represented : LocalValue nextWitness kind word boundValue)
    (imported : module.imports[index]? = some imp)
    (contract : hosts.spec.contracts[index]? = some (fun s a r => r = step s a))
    (paramCount : imp.params.length = words.length) (resultCount : imp.results.length = 1)
    (loaded : List.Forall₂ (fun i v => locals.get i = some v) slots (words.map physical))
    (invoked : step initial (words.map physical) = .Return [physical word] after)
    (next : ∀ updated, ArithFrame fn middle after nextWitness pending (bind env id boundValue) updated →
      ArithRun module hosts rest after updated nextWitness final finalValue reserve) :
    ArithRun module hosts (slots.map Wasm.Instruction.localGet ++ .call index :: .localSet dest :: rest)
      initial locals witness final finalValue reserve := by
  obtain ⟨updated, stored, nextFrame⟩ := frame.write storedAt typed extension state represented
  obtain ⟨lastStore, result, lastWitness, growth, lastState, lastValue, continued⟩ := next updated nextFrame
  exact ⟨lastStore, result, lastWitness, extension.trans growth, lastState, lastValue,
    wpHostLet imported satisfies contract
      (by simpa using paramCount) resultCount loaded frame.empty nextFrame.empty invoked stored continued⟩

private theorem ArithPrepared.compiles {fn : Function} {scope : Scope} {scalars : List Name}
    {code : LCNF.Code .impure}
    (ready : ArithPrepared program (functionBindings fn) scope scalars code)
    (source : ArithProgram program entry) (canonical : CanonicalArithProgram program) :
    ∃ tape, compileCode { program, localKinds := functionBindings fn } code = .ok tape ∧
      ArithBody program (functionBindings fn) (fun _ => True) tape :=
  let ⟨_, eq, lookup⟩ := ready.updates
  compileArithCode source canonical ready.valid ready.typed ready.stable eq lookup

private theorem ArithPrepared.letParts {fn : Function} {scope : Scope} {scalars : List Name}
    {binder : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    (ready : ArithPrepared program (functionBindings fn) scope scalars (.let binder tail))
    (canonical : CanonicalArithProgram program) :
    ∃ kind, findLocalKind? (functionBindings fn) binder.fvarId = some kind ∧
      effectiveLetValueKind program binder = .ok kind ∧
      CoreLet program scope binder.value ∧ binder.type = letResultType program binder.value ∧
      objectOperands scalars binder.value = true ∧
      ArithPrepared program (functionBindings fn) (scope.bind program binder) (bindScalars scalars binder) tail := by
  obtain ⟨type, operands, nextType⟩ := arithAnnotations_let ready.typed
  cases ready.valid with
  | letBind valid next =>
    obtain ⟨_, kind, _, effective, scalar, object, stable⟩ := effectiveKind canonical valid type
    obtain ⟨_, tailRows, _, tailCollected, _⟩ := collectedRows canonical next nextType
    obtain ⟨updates, collected, locate⟩ := ready.updates
    have same : (binder.fvarId, kind) :: tailRows = updates := by
      simpa [collectEffectiveLocalKindUpdates, effective, tailCollected, Bind.bind,
        Except.bind, pure, Except.pure] using collected
    subst updates
    have store := locate (binder.fvarId, kind) (by simp)
    have extended := extendLocals ready.stable scalar object stable
    have unchanged (id : FVarId) :
        findLocalKind? (insertLocal (functionBindings fn) binder.fvarId kind) id =
          findLocalKind? (functionBindings fn) id := by
      rw [findLocalKind?_insertLocal]
      split
      · rename_i same
        have equal : binder.fvarId = id := congrArg FVarId.mk same
        simpa [← equal] using store.symm
      · rfl
    refine ⟨kind, store, effective, valid, type, operands, next, nextType, ?_,
      tailRows, tailCollected, fun row mem => locate row (List.mem_cons_of_mem _ mem)⟩
    simpa only [StableLocals, ObjectLocal, unchanged] using extended

private theorem arithLocalSlot {fn : Function} {id : FVarId} {kind : AbiKind}
    (read : findLocalKind? (functionBindings fn) id = some kind) :
    ∃ slot, findFVar? (functionBindings fn) id = some slot :=
  let h := physicalLocalSlot read
  ⟨h.choose, h.choose_spec.1⟩

private theorem arithLetNumeric {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {labels : LabelContext}
    {tape : List Instruction} {body : Wasm.Program} {targetCall : CallTarget}
    {rows : LocalKinds} {kind : AbiKind}
    (store : findLocalKind? (functionBindings fn) binder.fvarId = some kind)
    (reads : ∀ row ∈ rows, ObjectLocal (functionBindings fn) row)
    (head : compileLetValue { program, localKinds := functionBindings fn } binder =
      .ok (FirBlueprint.Targets.CoreFragment.readInstructions rows ++ [.call targetCall]))
    {tailTape : List Instruction}
    (compiledTail : compileCode { program, localKinds := functionBindings fn } tail = .ok tailTape)
    (compiled : compileCode { program, localKinds := functionBindings fn } (.let binder tail) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ∃ slots callee dest tailBody,
      CoreReads fn (rows.map (fun row => .fvar row.1)) slots ∧
      callIndex? symbolic targetCall = some callee ∧
      findFVar? (functionBindings fn) binder.fvarId = some dest ∧
      instructions symbolic fn labels tailTape = .ok tailBody ∧
      body = slots.map Wasm.Instruction.localGet ++ .call callee :: .localSet dest :: tailBody := by
  have same := Except.ok.inj (compiled.symm.trans (compileCode_let head compiledTail))
  have expression : tape = FirBlueprint.Targets.CoreFragment.readInstructions rows ++
      .call targetCall :: .localSet binder.fvarId :: tailTape := by
    simpa [List.append_assoc] using same
  rw [expression, instructions_append] at adapted
  obtain ⟨slots, linked, numeric⟩ := adaptRows (symbolic := symbolic) rows labels reads
  rw [numeric] at adapted
  obtain ⟨dest, setSlot⟩ := arithLocalSlot store
  have localSet : instruction symbolic fn labels (.localSet binder.fvarId) = .ok (.localSet dest) :=
    instruction_localSet setSlot
  cases called : callIndex? symbolic targetCall with
  | none => simp [instructions, instruction, called, Bind.bind, Except.bind] at adapted
  | some callee =>
    cases adaptedTail : instructions symbolic fn labels tailTape with
    | error err =>
      simp [instructions, instruction, called, localSet, adaptedTail, Bind.bind, Except.bind,
        pure, Except.pure] at adapted
    | ok tailBody =>
      refine ⟨slots, callee, dest, tailBody, linked, rfl, setSlot, rfl, ?_⟩
      simpa [instructions, instruction, called, localSet, adaptedTail, Bind.bind, Except.bind,
        pure, Except.pure] using adapted.symm

private theorem exposeArithLet {fn : Function} {scope : Scope} {scalars : List Name}
    {binder : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    {labels : LabelContext} {tape : List Instruction} {body : Wasm.Program}
    (ready : ArithPrepared program (functionBindings fn) scope scalars (.let binder tail))
    (source : ArithProgram program entry) (canonical : CanonicalArithProgram program)
    (compiled : compileCode { program, localKinds := functionBindings fn } (.let binder tail) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ∃ (rows : LocalKinds) (targetCall : CallTarget) (kind : AbiKind) (slots : List Nat)
      (index dest : Nat) (tailTape : List Instruction) (tailBody : Wasm.Program),
      ValueCallShape binder.value rows targetCall ∧ ArithCallResult program targetCall kind ∧
      (∀ row ∈ rows, ObjectLocal (functionBindings fn) row) ∧
      findLocalKind? (functionBindings fn) binder.fvarId = some kind ∧
      CoreReads fn (rows.map (fun row => .fvar row.1)) slots ∧
      callIndex? symbolic targetCall = some index ∧
      findFVar? (functionBindings fn) binder.fvarId = some dest ∧
      ArithPrepared program (functionBindings fn) (scope.bind program binder) (bindScalars scalars binder) tail ∧
      compileCode { program, localKinds := functionBindings fn } tail = .ok tailTape ∧
      instructions symbolic fn labels tailTape = .ok tailBody ∧
      body = slots.map Wasm.Instruction.localGet ++ .call index :: .localSet dest :: tailBody := by
  obtain ⟨kind, store, effective, valid, typed, args, next⟩ := ready.letParts canonical
  obtain ⟨rows, callee, reads, _, signature, shape, head⟩ :=
    compiledValue source canonical valid typed args ready.stable effective
  obtain ⟨tailTape, compiledTail, _⟩ := next.compiles source canonical
  obtain ⟨slots, index, dest, tailBody, linked, called, stored, adaptedTail, eq⟩ :=
    arithLetNumeric store reads head compiledTail compiled adapted
  exact ⟨rows, callee, kind, slots, index, dest, tailTape, tailBody, shape, signature, reads, store,
    linked, called, stored, next, compiledTail, adaptedTail, eq⟩

private inductive ArithCasePath (program : Fir.LeanIR.ImpureProgram) (symbolic : Fir.Wasm.Module)
    (fn : Function) (id : FVarId) (tag : Nat) (arm : LCNF.Code .impure) :
    LabelContext → Wasm.Program → Prop where
  | arm {labels tape body}
      (compiled : compileCode { program, localKinds := functionBindings fn } arm = .ok tape)
      (adapted : instructions symbolic fn labels tape = .ok body) :
      ArithCasePath program symbolic fn id tag arm labels body
  | objectTest {labels slot callee expected yes no kind}
      (read : findFVar? (functionBindings fn) id = some slot)
      (typed : ObjectLocal (functionBindings fn) (id, kind))
      (called : callIndex? symbolic (.runtime .getTag) = some callee)
      (fits : expected < UInt64.size)
      (next : ArithCasePath program symbolic fn id tag arm (none :: labels)
        (if tag = expected then yes else no)) :
      ArithCasePath program symbolic fn id tag arm labels
        [.localGet slot, .call callee, .constI64 (UInt64.ofNat expected), .eqI64, .iff 0 0 yes no]
  | scalarTest {labels slot expected yes no}
      (read : findFVar? (functionBindings fn) id = some slot)
      (typed : findLocalKind? (functionBindings fn) id = some .uint8)
      (fits : expected < UInt8.size)
      (next : ArithCasePath program symbolic fn id tag arm (none :: labels)
        (if tag = expected then yes else no)) :
      ArithCasePath program symbolic fn id tag arm labels
        [.localGet slot, .const (UInt32.ofNat expected), .eq, .iff 0 0 yes no]

private def CaseRead (fn : Function) (id : FVarId) : CaseDiscriminatorMode → Prop
  | .objectTag => ∃ kind, ObjectLocal (functionBindings fn) (id, kind)
  | .scalarUInt8 => findLocalKind? (functionBindings fn) id = some .uint8

private theorem arithCaseChainNumeric {fn : Function} {id : FVarId}
    {arm : LCNF.Code .impure} {tag : Nat} {mode : CaseDiscriminatorMode}
    (modeEq : caseDiscriminatorMode { program, localKinds := functionBindings fn } id = mode)
    (row : CaseRead fn id mode)
    {alts : List (LCNF.Alt .impure)} (table : CoreCaseTable alts)
    (tags : ∀ info body, .ctorAlt info body ∈ alts → caseConstructorTagFits mode info = true)
    (compiledArms : ∀ alt ∈ alts, ∃ tape,
      compileCode { program, localKinds := functionBindings fn } alt.getCode = .ok tape ∧
      ArithBody program (functionBindings fn) (fun _ => True) tape)
    {fallback tape : List Instruction} {labels : LabelContext} {body : Wasm.Program}
    (fallbackEq : compileCaseFallback { program, localKinds := functionBindings fn } alts = .ok fallback)
    (chainEq : compileCaseChain { program, localKinds := functionBindings fn } id alts fallback = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body)
    (chosen : chooseAlt tag alts = some arm) :
    ArithCasePath program symbolic fn id tag arm labels body := by
  induction alts generalizing labels tape body fallback with
  | nil => simp [chooseAlt, findCtorAlt, findDefaultAlt] at chosen
  | cons alt rest ih =>
    have head := compiledArms alt (by simp)
    cases alt with
    | default defaultArm =>
      simp only [CoreCaseTable] at table
      subst rest
      have selection : defaultArm = arm := Option.some.inj chosen
      subst defaultArm
      have result : tape = fallback := by
        simpa [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure]
          using chainEq.symm
      subst tape
      exact .arm (by simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt,
        LCNF.Alt.getCode] using fallbackEq) adapted
    | ctorAlt info armCode =>
      obtain ⟨fits, tailTable⟩ := table
      have tailTags : ∀ info body, .ctorAlt info body ∈ rest → caseConstructorTagFits mode info = true :=
        fun info body member => tags info body (List.mem_cons_of_mem _ member)
      have restReady : ∀ alt ∈ rest, ∃ tape,
          compileCode { program, localKinds := functionBindings fn } alt.getCode = .ok tape ∧
          ArithBody program (functionBindings fn) (fun _ => True) tape :=
        fun other mem => compiledArms other (List.mem_cons_of_mem _ mem)
      have restFallback : compileCaseFallback { program, localKinds := functionBindings fn } rest = .ok fallback := by
        simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt] using fallbackEq
      obtain ⟨newFallback, noTape, newFallbackEq, noChain, _⟩ :=
        compileCaseTable modeEq (by cases mode <;> exact row) tailTable tailTags restReady
      have sameFallback := Except.ok.inj (newFallbackEq.symm.trans restFallback)
      subst newFallback
      obtain ⟨yesTape, yesCode, _⟩ := head
      have tagFits := tags info armCode (by simp)
      have expectedCode := compileCaseArm modeEq tagFits yesCode noChain
      have expression := Except.ok.inj (chainEq.symm.trans expectedCode)
      subst tape
      have selected {yes no : Wasm.Program}
          (yesAdapted : instructions symbolic fn (none :: labels) yesTape = .ok yes)
          (noAdapted : instructions symbolic fn (none :: labels) noTape = .ok no) :
          ArithCasePath program symbolic fn id tag arm (none :: labels)
            (if tag = info.cidx then yes else no) := by
        rw [chooseAlt_ctor] at chosen
        by_cases hit : tag = info.cidx
        · rw [ite_eq_left hit] at chosen ⊢
          have selected := Option.some.inj chosen
          subst armCode
          exact .arm yesCode yesAdapted
        · rw [ite_eq_right hit] at chosen ⊢
          exact ih tailTable tailTags restReady restFallback noChain noAdapted chosen
      cases mode with
      | objectTag =>
        obtain ⟨kind, read⟩ := (show ∃ kind, ObjectLocal (functionBindings fn) (id, kind) from row)
        obtain ⟨slot, indexed⟩ := arithLocalSlot read.1
        have get : instruction symbolic fn labels (.localGet id) = .ok (.localGet slot) :=
          instruction_localGet indexed
        cases called : callIndex? symbolic (.runtime .getTag) with
        | none => simp [caseTagTest, caseTagEq, instructions, get, instruction, called, Bind.bind, Except.bind] at adapted
        | some callee =>
          cases yesAdapted : instructions symbolic fn (none :: labels) yesTape <;>
            cases noAdapted : instructions symbolic fn (none :: labels) noTape <;>
            simp [caseTagTest, caseTagEq, instructions, get, instruction, called, yesAdapted, noAdapted,
              Bind.bind, Except.bind, pure, Except.pure] at adapted
          subst body
          exact .objectTest indexed read called fits (selected yesAdapted noAdapted)
      | scalarUInt8 =>
        obtain ⟨slot, indexed⟩ := arithLocalSlot row
        have get : instruction symbolic fn labels (.localGet id) = .ok (.localGet slot) :=
          instruction_localGet indexed
        cases yesAdapted : instructions symbolic fn (none :: labels) yesTape <;>
          cases noAdapted : instructions symbolic fn (none :: labels) noTape <;>
          simp [caseTagTest, caseTagEq, instructions, get, instruction, yesAdapted, noAdapted,
            Bind.bind, Except.bind, pure, Except.pure] at adapted
        subst body
        exact .scalarTest indexed row (of_decide_eq_true tagFits) (selected yesAdapted noAdapted)
    | alt _ _ _ impossible => nomatch impossible

private theorem chosenArmMember {tag : Nat} {alts : List (LCNF.Alt .impure)} {arm : LCNF.Code .impure}
    (table : CoreCaseTable alts) (chosen : chooseAlt tag alts = some arm) :
    ∃ alt ∈ alts, alt.getCode = arm := by
  induction alts with
  | nil => simp [chooseAlt, findCtorAlt, findDefaultAlt] at chosen
  | cons alt rest ih =>
    cases alt with
    | default body =>
      obtain rfl : rest = [] := table
      exact ⟨.default body, by simp, Option.some.inj chosen⟩
    | ctorAlt info body =>
      rw [chooseAlt_ctor] at chosen
      split at chosen
      · exact ⟨.ctorAlt info body, by simp, Option.some.inj chosen⟩
      · obtain ⟨alt, mem, eq⟩ := ih table.2 chosen
        exact ⟨alt, List.mem_cons_of_mem _ mem, eq⟩
    | alt _ _ _ impossible => nomatch impossible

private theorem arithCaseNumeric {fn : Function} {scope : Scope} {scalars : List Name}
    {cases : LCNF.Cases .impure} {arm : LCNF.Code .impure} {tag : Nat} {labels : LabelContext}
    {tape : List Instruction} {body : Wasm.Program}
    (ready : ArithPrepared program (functionBindings fn) scope scalars (.cases cases))
    (source : ArithProgram program entry) (canonical : CanonicalArithProgram program)
    (chosen : chooseAlt tag cases.alts.toList = some arm)
    (compiled : compileCode { program, localKinds := functionBindings fn } (.cases cases) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ArithPrepared program (functionBindings fn) scope scalars arm ∧
      ArithCasePath program symbolic fn cases.discr tag arm labels body := by
  obtain ⟨_, scalarTags, nextType⟩ := arithAnnotations_cases ready.typed
  cases ready.valid with
  | cases discr table branches =>
    obtain ⟨updates, collected, locate⟩ := ready.updates
    have prepared (alt : LCNF.Alt .impure) (member : alt ∈ cases.alts.toList) :
        ArithPrepared program (functionBindings fn) scope scalars alt.getCode := by
      obtain ⟨armRows, armCollected, sub⟩ :=
        updatesOfArm (by simpa only [collectEffectiveLocalKindUpdates] using collected) member
      exact ⟨branches alt member, nextType alt member, ready.stable,
        armRows, armCollected, fun row mem => locate row (sub row mem)⟩
    obtain ⟨alt, mem, eq⟩ := chosenArmMember table chosen
    refine ⟨eq ▸ prepared alt mem, ?_⟩
    have compiledArms := fun alt mem => (prepared alt mem).compiles source canonical
    have path {mode : CaseDiscriminatorMode}
        (modeEq : caseDiscriminatorMode { program, localKinds := functionBindings fn } cases.discr = mode)
        (row : CaseRead fn cases.discr mode)
        (tags : ∀ info body, .ctorAlt info body ∈ cases.alts.toList → caseConstructorTagFits mode info = true) :
        ArithCasePath program symbolic fn cases.discr tag arm labels body := by
      obtain ⟨fallback, chain, fallbackEq, chainEq, _⟩ := compileCaseTable modeEq (by cases mode <;> exact row) table tags compiledArms
      have actual := Except.ok.inj (compiled.symm.trans (compileCode_cases fallbackEq chainEq))
      exact arithCaseChainNumeric modeEq row table tags compiledArms fallbackEq chainEq (actual ▸ adapted) chosen
    by_cases scalar : cases.discr.name ∈ scalars
    · have read := ready.stable.1 _ discr scalar
      exact path (mode := .scalarUInt8) (by simp [caseDiscriminatorMode, read]) read (by
        intro info body mem
        have fits := Array.all_eq_true'.mp (scalarTags scalar) _ (Array.mem_toList_iff.mp mem)
        change decide (info.cidx < UInt8.size) = true at fits
        exact decide_eq_true (of_decide_eq_true fits))
    · obtain ⟨kind, read⟩ := ready.stable.2.1 _ discr scalar
      apply path (mode := .objectTag) (compilerCaseMode (context := { program, localKinds := functionBindings fn }) read)
        (show CaseRead fn cases.discr .objectTag from ⟨kind, read⟩)
      intro info body mem
      have fits {alts : List (LCNF.Alt .impure)} (table : CoreCaseTable alts)
          (member : LCNF.Alt.ctorAlt info body ∈ alts) : info.cidx < UInt64.size := by
        induction alts with
        | nil => simp at member
        | cons hd tl ih =>
          cases hd with
          | default defaultBody => obtain rfl : tl = [] := table; simp at member
          | ctorAlt ctor code =>
            rcases List.mem_cons.mp member with equal | later
            · cases equal; exact table.1
            · exact ih table.2 later
          | alt _ _ _ impossible => nomatch impossible
      exact decide_eq_true (fits table mem)

private theorem wpScalarReturn {module : Wasm.Module} {hosts : ResolvedHosts}
    {slot : Nat} {initial after : Wasm.Store Host} {locals : Wasm.Locals}
    {word : Word32} {tag expected : Nat} {yes no rest : Wasm.Program} {result : Word32}
    (loaded : locals.get slot = some (physical word)) (empty : locals.values = [])
    (tagged : word.value = tag) (fits : expected < UInt8.size)
    (selected : Wasm.wp module (if tag = expected then yes else no)
      (ExactReturnControlPost after (physical result)) initial locals hosts.env) :
    Wasm.wp module (.localGet slot :: .const (UInt32.ofNat expected) ::
      .eq :: .iff 0 0 yes no :: rest) (ExactReturnControlPost after (physical result))
      initial locals hosts.env := by
  have wordBound : word.value < UInt32.size := word.isLt
  have cmp : UInt32.ofNat word.value = UInt32.ofNat expected ↔ tag = expected := by
    constructor
    · intro eq
      have same := congrArg UInt32.toNat eq
      have bound : expected < UInt32.size := Nat.lt_trans fits (by decide)
      rw [UInt32.toNat_ofNat_of_lt' wordBound, UInt32.toNat_ofNat_of_lt' bound, tagged] at same
      exact same
    · intro eq
      rw [tagged, eq]
  have reset : { locals with values := [] } = locals := by cases locals; cases empty; rfl
  simp only [Wasm.wp_localGet_cons, loaded, Wasm.wp_const_cons, physicalOfLane, Wasm.wp_eq_cons, empty]
  apply Wasm.wp_iff_cons rfl
  rw [reset]
  apply Wasm.wp.conseq _ (show Wasm.wp module
    (if (if UInt32.ofNat word.value = UInt32.ofNat expected then 1 else 0 : UInt32) ≠ 0 then yes else no)
    (ExactReturnControlPost after (physical result)) initial locals hosts.env from by
      by_cases hit : tag = expected <;> simpa [cmp, hit] using selected)
  intro continuation returned
  change continuation = .Return after [physical result] at returned
  subst continuation
  rfl

private theorem arithCaseRun {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : ResolvedHosts} {fn : Function} {id : FVarId}
    {tag : Nat} {arm : LCNF.Code .impure} {labels : LabelContext} {body suffix : Wasm.Program}
    (path : ArithCasePath program symbolic fn id tag arm labels body)
    (aligned : ConcreteRuntimeCallsAligned symbolic target hosts)
    (satisfies : hosts.env.Satisfies target.wasmModule hosts.spec)
    {runtime final : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {env : Env} {locals : Wasm.Locals} {bytes reserve : Nat} {value discr : Value}
    (frame : ArithFrame fn runtime initial witness bytes env locals)
    (found : lookup env id = some discr)
    (tagged : getTag runtime discr = .ok tag)
    (onArm : ∀ {labels tape code} (suffix : Wasm.Program),
      compileCode { program, localKinds := functionBindings fn } arm = .ok tape →
      instructions symbolic fn labels tape = .ok code →
      ArithRun target.wasmModule hosts (code ++ suffix) initial locals witness final value reserve) :
    ArithRun target.wasmModule hosts (body ++ suffix) initial locals witness final value reserve := by
  induction path generalizing suffix with
  | arm compiled adapted => exact onArm suffix compiled adapted
  | objectTest read typed called fits _ ih =>
    obtain ⟨word, loaded, operand⟩ := ArithLocals.read frame.related found read typed.1
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    obtain ⟨after, result, nextWitness, extension, state, repr, ran⟩ := ih (suffix := [])
    refine ⟨after, result, nextWitness, extension, state, repr, ?_⟩
    simp only [List.cons_append, List.nil_append]
    apply wpTagReturn imported satisfies contract parameters results
      loaded frame.state.related (operand.asObject typed.2) tagged fits
    simpa only [List.append_nil, clearFailure_eq frame.state.clear] using ran
  | scalarTest read typed fits _ ih =>
    obtain ⟨word, loaded, operand⟩ := ArithLocals.read frame.related found read typed
    cases operand with
    | object impossible _ => cases impossible
    | byte related =>
      cases related with
      | uint8 encoded =>
        obtain ⟨after, result, nextWitness, extension, state, repr, ran⟩ := ih (suffix := [])
        refine ⟨after, result, nextWitness, extension, state, repr, ?_⟩
        simp only [List.cons_append, List.nil_append]
        have eq := Except.ok.inj tagged
        simp [ScalarValue.toUInt64, ScalarValue.rawBits] at eq
        apply wpScalarReturn loaded frame.empty (encoded.trans eq) fits
        simpa only [List.append_nil] using ran

open private binaryNaturalRequestRelated
  from FirBlueprint.Targets.NatAddPreservation

private def arithOperation (op : NatOperation) : FirTalos.ExternalOperation :=
  { name := op.name
    paramTypes := #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject]
    resultType := op.resultType
    signature := (arithImport op).signature }

private theorem arithExternalMetadata (source : ArithProgram program entry)
    (canonical : CanonicalArithProgram program)
    {op : NatOperation} {decl : LCNF.Decl .impure} {data : Lean.ExternAttrData}
    (found : program.findDecl? op.name = some decl) (external : decl.value = .extern data) :
    NatOperation.ofName decl.name = some op ∧
      decl.params.map (·.type) = (arithOperation op).paramTypes ∧ decl.type = op.resultType := by
  have named := declNameOfLookup found
  have opFound : NatOperation.ofName decl.name = some op := by
    rw [named, NatOperation.ofName_name]
  have member := targetMember found
  have valid := (source.declarations decl member).2.2
  rw [external] at valid
  have typed := canonical decl member
  obtain ⟨selected, selectedEq, result⟩ := externalType typed external
  have eq := Option.some.inj (selectedEq.symm.trans opFound)
  subst selected
  refine ⟨opFound, ?_, result⟩
  apply Array.ext
  · simp [arithOperation, valid.2]
  · intro i hi hj
    have inParams : i < decl.params.size := by simpa using hi
    have read : decl.params[i].type = LCNF.ImpureType.tobject :=
      typed.1 _ (Array.mem_toList_iff.mpr (Array.getElem_mem (by simpa using hi)))
    simp only [Array.getElem_map, read]
    have bound : i < 2 := hj
    interval_cases i <;> rfl

private theorem arithExternalKind (source : ArithProgram program entry)
    (canonical : CanonicalArithProgram program)
    {op : NatOperation} {decl : LCNF.Decl .impure} {data : Lean.ExternAttrData}
    (found : program.findDecl? op.name = some decl) (external : decl.value = .extern data) :
    effectiveDeclarationResultKind? decl = some op.resultKind := by
  obtain ⟨_, _, type⟩ := arithExternalMetadata source canonical found external
  cases op <;> simp [effectiveDeclarationResultKind?, external, type, NatOperation.resultType,
    NatOperation.resultKind, abiKind?_tobject, abiKind?_uint8, Bind.bind, Option.bind, pure, Pure.pure]

private theorem arithExternalImport (source : ArithProgram program entry)
    (profile : ArithModule program symbolic)
    (adapted : FirTalos.adapt symbolic = .ok target)
    {hosts : ResolvedHosts} (resolved : resolveHosts symbolic = .ok hosts)
    {op : NatOperation} {index : Nat} {decl : LCNF.Decl .impure} {data : Lean.ExternAttrData}
    (called : callIndex? symbolic (.declaration op.name) = some index)
    (found : program.findDecl? op.name = some decl) (external : decl.value = .extern data) :
    ∃ imp, target.wasmModule.imports[index]? = some imp ∧
      hosts.spec.contracts[index]? = some
        (fun s a r => r = (externalFn (arithOperation op) op.resultKind).invoke s a) ∧
      imp.params.length = 2 ∧ imp.results.length = 1 := by
  have mem := targetMember found
  have named := declNameOfLookup found
  have opFound : NatOperation.ofName decl.name = some op := by rw [named, NatOperation.ofName_name]
  have ext := importOfExtern profile mem (by simp [FirBlueprint.Contracts.CoreFragment.isCodeDecl, external]) opFound
  let pred := fun row : Fir.Wasm.Import => row.declaration? == some op.name
  let i := symbolic.imports.findIdx pred
  have hi : symbolic.imports.findIdx? pred = some i :=
    Array.findIdx?_eq_some_of_exists ⟨arithImport op, ext, by simp [pred, arithImport, Import.declaration?]⟩
  have callEq : callIndex? symbolic (.declaration op.name) = some i := by
    change (symbolic.imports.findIdx? pred <|> findFunctionTarget? symbolic op.name) = some i
    rw [hi]
    rfl
  have iEq := Option.some.inj (called.symm.trans callEq)
  rw [← iEq] at hi
  obtain ⟨inRange, matching, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
  have nameEq : symbolic.imports[index].declaration? = some op.name := beq_iff_eq.mp matching
  obtain ⟨d, dMem, actual, _, dName, opSelected, rowEq⟩ :=
    importedDecl source profile (Array.getElem_mem inRange) (named.symm ▸ nameEq)
  have same := sameDeclaration source dMem mem dName
  subst d
  have sameOp := Option.some.inj (opSelected.symm.trans opFound)
  subst actual
  have impAt : symbolic.imports[index]? = some (arithImport op) :=
    (Array.getElem?_eq_getElem inRange).trans (congrArg some rowEq)
  obtain ⟨types, kind, host, typesEq, resultEq, _, hostAt, functionEq⟩ :=
    resolveHosts_external_at resolved impAt (show (arithImport op).key = .external op.name from rfl)
  have typesMatch : types = (⟨(arithOperation op).paramTypes, op.resultType⟩ : ExternalTypes) :=
    (Option.some.inj typesEq).symm
  have kindMatch : kind = op.resultKind := by simpa [arithImport] using resultEq.symm
  subst types kind
  refine ⟨_, adaptedImport_at adapted impAt, ?_, rfl, rfl⟩
  simp only [FirTalos.Concrete.ResolvedHosts.spec, List.getElem?_map, hostAt, Option.map_some,
    Option.some.injEq]
  change (fun s a r => r = host.function.invoke s a) = _
  rw [functionEq]
  rfl

private theorem AllObjectFields.arithExternal {runtime : RuntimeState}
    (objects : AllObjectFields runtime) (op : NatOperation) (decl : LCNF.Decl .impure)
    (leftValue rightValue : Value) (left right : Nat) :
    AllObjectFields (arithExternalAfter op decl runtime leftValue rightValue left right).1 := by
  cases result : evalNatOperation op left right with
  | inl n =>
    intro location cell ctor member kind
    apply objects.literal n location cell ctor _ kind
    simpa [arithExternalAfter, result, semanticExternalRuntimeAfter, arithExternalResponse,
      semanticNaturalExternalResponse] using member
  | inr b =>
    intro location cell ctor member kind
    apply objects location cell ctor _ kind
    simpa [arithExternalAfter, result, semanticExternalRuntimeAfter, arithExternalResponse,
      semanticScalarExternalResponse] using member

private theorem arithLocalValue {op : NatOperation} {witness : RefinementWitness} {lane : LaneValue}
    {value : Value} (related : ValueRel witness op.resultKind lane value) :
    ∃ word, lane = .word32 word ∧ LocalValue witness op.resultKind word value := by
  cases op <;> cases related <;> first
  | exact ⟨_, rfl, .object rfl (.tobject (by assumption))⟩
  | exact ⟨_, rfl, .byte (.uint8 (by assumption))⟩

private theorem arithExternalHostStep
    {initial : Wasm.Store Host} {witness : RefinementWitness} {runtime : RuntimeState}
    {op : NatOperation} {decl : LCNF.Decl .impure}
    {leftValue rightValue : Value} {left right : Nat} {leftWord rightWord : Word32} {reserve : Nat}
    (state : ArithState runtime initial witness (arithExternalBytes (evalNatOperation op left right) + reserve))
    (types : decl.params.map (·.type) = (arithOperation op).paramTypes)
    (result : decl.type = op.resultType)
    (leftRelated : ValueRel witness .tobject (.word32 leftWord) leftValue)
    (rightRelated : ValueRel witness .tobject (.word32 rightWord) rightValue)
    (leftArg : NatArgument runtime leftValue left) (rightArg : NatArgument runtime rightValue right) :
    ∃ final word nextWitness, witness.Extends nextWitness ∧
      (externalFn (arithOperation op) op.resultKind).invoke initial [physical leftWord, physical rightWord] =
        .Return [physical word] final ∧
      ArithState (arithExternalAfter op decl runtime leftValue rightValue left right).1 final nextWitness reserve ∧
      LocalValue nextWitness op.resultKind word
        (arithExternalAfter op decl runtime leftValue rightValue left right).2 := by
  let operation := arithOperation op
  let sourceArgs := #[leftValue, rightValue]
  let lanes : List LaneValue := [.word32 leftWord, .word32 rightWord]
  have binary := binaryNaturalRequestRelated operation witness leftWord rightWord
    leftValue rightValue rfl rfl leftRelated rightRelated
  have requestRelated : ConcreteExternalRequestRel witness
      (concreteExternalRequest operation op.resultKind lanes.toArray) (operation.request sourceArgs) :=
    ⟨binary.name, binary.paramTypes, binary.resultType, binary.paramTypesSize,
      binary.paramKindsSize, binary.argsSize, binary.arguments⟩
  have decoded : decodePhysicalLanes 0 operation.signature.params.toList
      [physical leftWord, physical rightWord] = .ok lanes := by
    simp [operation, arithOperation, arithImport, lanes, decodePhysicalLanes, decodePhysicalLane, physicalOfLane,
      AbiKind.valueType, Word32.ofUInt32_ofNat_value, Bind.bind, Except.bind, pure, Except.pure]
  have called := validation_arithNat
    (request := operation.request sourceArgs) rfl rfl leftArg rightArg
  obtain ⟨nextWitness, response, invoked, responseRelated, budget⟩ :=
    arithNatProvider_refines state.related requestRelated rfl rfl rfl rfl leftArg rightArg state.budget
  rw [← state.installed] at invoked
  obtain ⟨invoke, _, runtimeAfter, _⟩ := externalStep_of_refines operation op.resultKind initial
    [physical leftWord, physical rightWord] lanes sourceArgs witness runtime validationExternals
    nextWitness response (arithExternalResponse runtime (evalNatOperation op left right))
    decoded state.related requestRelated invoked called responseRelated
  obtain ⟨word, lane, related⟩ := arithLocalValue responseRelated.value
  rw [lane] at invoke
  have requestEq : operation.request sourceArgs = operationRequest op decl leftValue rightValue := by
    simp [operation, sourceArgs, arithOperation, operationRequest, FirTalos.ExternalOperation.request, types, result]
  rw [requestEq] at runtimeAfter
  exact ⟨_, word, nextWitness, responseRelated.witnessExtension, invoke,
    ⟨runtimeAfter, AllObjectFields.arithExternal state.objects op decl leftValue rightValue left right,
      state.installed, rfl, budget⟩, related⟩

set_option maxHeartbeats 1000000 in
private theorem preserveArithBody {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    {symbolic : Fir.Wasm.Module} {target : AdaptedModule} {hosts : ResolvedHosts}
    (source : ArithProgram program entry) (canonical : CanonicalArithProgram program)
    (profile : ArithModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic)
    (adaptedModule : FirTalos.adapt symbolic = .ok target)
    (resolved : resolveHosts symbolic = .ok hosts)
    {runtime final : RuntimeState} {env : Env} {code : LCNF.Code .impure} {value : Value}
    {bytes : Nat} (execution : ArithExecutionBudget program runtime env code final value bytes) :
    ∀ {fn : Function} {scope : Scope} {scalars : List Name} {labels : LabelContext} {tape : List Instruction}
      {body suffix : Wasm.Program} {initial : Wasm.Store Host} {locals : Wasm.Locals}
      {witness : RefinementWitness} {reserve : Nat},
      ArithPrepared program (functionBindings fn) scope scalars code →
      compileCode { program, localKinds := functionBindings fn } code = .ok tape →
      instructions symbolic fn labels tape = .ok body →
      ArithFrame fn runtime initial witness (bytes + reserve) env locals →
      ArithRun target.wasmModule hosts (body ++ suffix) initial locals witness final value reserve := by
  have satisfies := resolvedContracts adaptedModule resolved
  have aligned : ConcreteRuntimeCallsAligned symbolic target hosts :=
    concreteRuntimeCallsAligned_ofPipeline adaptedModule resolved
  induction execution with
  | @ret env value runtime id found =>
    intro fn scope scalars labels tape body suffix initial locals witness reserve ready compiled adapted frame
    obtain ⟨slot, word, kind, indexed, typed, loaded, repr⟩ := frame.related found
    have inScope : id.name ∈ scope.vars := by cases ready.valid; assumption
    have notScalar : id.name ∉ scalars := of_decide_eq_true (by simpa only [checkArithAnnotations] using ready.typed)
    obtain ⟨objectKind, read⟩ := ready.stable.2.1 id inScope notScalar
    have type : findLocalKind? (functionBindings fn) id = some objectKind := read.1
    have same : objectKind = kind := Option.some.inj (type.symm.trans typed)
    subst objectKind
    have expression := Except.ok.inj (compiled.symm.trans (compileCoreReturn read.1))
    subst tape
    have get : instruction symbolic fn labels (.localGet id) = .ok (.localGet slot) :=
      instruction_localGet indexed
    have numeric : [.localGet slot, Wasm.Instruction.ret] = body := by
      simpa [instructions, get, instruction, Bind.bind, Except.bind, pure, Except.pure] using adapted
    subst body
    refine ⟨initial, word, witness, .refl _, ?_, repr.asObject read.2, ?_⟩
    · simpa using frame.state
    · simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, loaded]
      rw [Wasm.wp_ret_cons]
      simp [frame.empty, ExactReturnControlPost]
  | @literal decl n runtime env tail final sourceValue stepBytes valueEq next ih =>
    intro fn scope scalars labels tape body suffix initial locals witness reserve ready compiled adapted frame
    obtain ⟨rows, callee, kind, slots, index, dest, tailTape, tailBody, shape, signature, reads, store,
      inputs, called, storedAt, tailReady, compiledTail, adaptedTail, rfl⟩ :=
      exposeArithLet ready source canonical compiled adapted
    rw [valueEq] at shape
    cases shape
    cases inputs
    have eq : kind = .tobject := by
      exact Option.some.inj (congrArg (fun (kinds : Array AbiKind) => kinds[0]?) signature.symm)
    subst kind
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    have budget := frame.state.budget
    rw [Nat.add_assoc] at budget
    obtain ⟨after, word, nextWitness, invoked, post, represented, extension, installed, clear, remaining⟩ :=
      literalHostStep (n := n) frame.state.related budget (Nat.le_add_right ..)
    rw [Nat.add_sub_cancel_left] at remaining
    simp only [List.map_nil, List.nil_append, List.cons_append]
    apply arithHostLet (slots := []) (words := []) (step := (naturalLiteralFn _).invoke)
      satisfies frame storedAt store extension
      ⟨post, frame.state.objects.literal _, installed.trans frame.state.installed, clear, remaining⟩
      (.object rfl (relatedWord represented)) imported contract parameters results .nil invoked
    intro updated nextFrame
    exact ih tailReady compiledTail adaptedTail nextFrame
  | ctor valueEq operands allocated next ih =>
    intro fn scope scalars labels tape body suffix initial locals witness reserve ready compiled adapted frame
    obtain ⟨rows, callee, kind, slots, index, dest, tailTape, tailBody, shape, signature, reads, store,
      inputs, called, storedAt, tailReady, compiledTail, adaptedTail, rfl⟩ :=
      exposeArithLet ready source canonical compiled adapted
    rw [valueEq] at shape
    cases shape with
    | ctor _ rows argRows layout =>
      have eq : kind = .tobject :=
        Option.some.inj (congrArg (fun (kinds : Array AbiKind) => kinds[0]?) signature.symm)
      subst kind
      obtain ⟨words, loaded, reprs⟩ := evaluateObjectReads (argRows.symm ▸ inputs) argRows reads frame.related operands
      let fieldKinds := (rows.map Prod.snd).toArray
      have fieldSize : fieldKinds.size = words.length := by
        have argsSize := congrArg List.length argRows
        have readsSize : slots.length = rows.length := by
          have eq : ∀ {as ss}, CoreReads fn as ss → ss.length = as.length := by
            intro as ss linked
            induction linked <;> simp_all
          simpa using eq inputs
        have loadedSize := loaded.length_eq
        simp only [List.length_map] at loadedSize
        simpa [fieldKinds, readsSize] using loadedSize
      have fieldsSize := reprs.length_eq
      simp only [Array.length_toList] at fieldsSize
      have argsSize : _ = _ := congrArg List.length argRows
      simp only [Array.length_toList, List.length_map] at argsSize
      have fieldCount := fieldSize.trans fieldsSize
      have constructorLayout : ObjectConstructor _ _ :=
        ⟨layout.1, layout.2.1.trans (argsSize.trans (by simpa [fieldKinds] using fieldCount)),
          layout.2.2⟩
      have budget := frame.state.budget
      rw [Nat.add_assoc] at budget
      obtain ⟨after, word, nextWitness, middle, boundValue, sourceStep, invoked, post, represented,
        extension, installed, clear, remaining⟩ :=
        constructorHostStep frame.state.related constructorLayout fieldCount reprs budget (Nat.le_add_right ..)
      rw [allocated] at sourceStep
      cases sourceStep
      rw [Nat.add_sub_cancel_left] at remaining
      obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
      simp only [List.append_assoc, List.cons_append]
      apply arithHostLet (step := (allocCtorFn _ fieldKinds .tobject).invoke)
        satisfies frame storedAt store extension
        ⟨post, frame.state.objects.constructor (fun value mem =>
          FirBlueprint.Targets.CoreFragment.ObjectWords.objects reprs value (Array.mem_toList_iff.mpr mem)) allocated,
          installed.trans frame.state.installed, clear, remaining⟩
        (.object rfl (relatedWord represented)) imported contract (parameters.trans fieldSize) results loaded invoked
      intro updated nextFrame
      exact ih tailReady compiledTail adaptedTail nextFrame
  | proj valueEq found projected next ih =>
    intro fn scope scalars labels tape body suffix initial locals witness reserve ready compiled adapted frame
    obtain ⟨rows, callee, kind, slots, index, dest, tailTape, tailBody, shape, signature, reads, store,
      inputs, called, storedAt, tailReady, compiledTail, adaptedTail, rfl⟩ :=
      exposeArithLet ready source canonical compiled adapted
    rw [valueEq] at shape
    cases shape
    have eq : kind = .tobject :=
      Option.some.inj (congrArg (fun (kinds : Array AbiKind) => kinds[0]?) signature.symm)
    subst kind
    cases inputs with
    | cons indexed tail =>
      cases tail
      have read := reads (_, .tobject) (List.mem_singleton_self _)
      obtain ⟨word, loaded, related⟩ := ArithLocals.read frame.related found indexed read.1
      obtain ⟨ref, rfl⟩ := frame.state.objects.projection projected
      obtain ⟨result, invoked, represented⟩ :=
        objectProjectionHostStep frame.state.related (related.asObject read.2) projected
      rw [clearFailure_eq frame.state.clear] at invoked
      obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      apply arithHostLet (words := [word]) (step := (objectProjFn _).invoke)
        satisfies frame storedAt store (.refl _) frame.state (.object rfl represented)
        imported contract parameters results (.cons loaded .nil) invoked
      intro updated nextFrame
      exact ih tailReady compiledTail adaptedTail nextFrame
  | @caseOf runtime env cases arm final value bytes selected next ih =>
    intro fn scope scalars labels tape body suffix initial locals witness reserve ready compiled adapted frame
    obtain ⟨discr, tag, lookedUp, tagged, chosen⟩ := selected
    have found : lookup env cases.discr = some discr := by
      unfold lookupValue at lookedUp
      split at lookedUp <;> simp_all
    obtain ⟨armReady, path⟩ := arithCaseNumeric ready source canonical chosen compiled adapted
    exact arithCaseRun path aligned satisfies frame found tagged
      (fun _ compiled adapted => ih armReady compiled adapted frame)
  | call valueEq operands found code nonempty bound callee next calleeIH nextIH =>
    intro fn scope scalars labels tape body suffix initial locals witness reserve ready compiled adapted frame
    obtain ⟨rows, callee, kind, slots, index, dest, tailTape, tailBody, shape, signature, reads, store,
      inputs, called, storedAt, tailReady, compiledTail, adaptedTail, rfl⟩ :=
      exposeArithLet ready source canonical compiled adapted
    rw [valueEq] at shape
    cases shape with
    | call _ _ argRows =>
      obtain ⟨words, loaded, represented⟩ := evaluateObjectReads (argRows.symm ▸ inputs) argRows reads frame.related operands
      obtain ⟨calleeFn, wasm, targetIndex, layout⟩ :=
        arithDeclarationLayout source canonical profile lowered adaptedModule found code
      have same := Option.some.inj (called.symm.trans layout.called)
      subst targetIndex
      obtain ⟨calleeBody, adaptedCallee, bodyEq⟩ := layout.adapted
      have calleeFrame := arithEntryFrame layout frame.state bound represented
      rw [Nat.add_assoc] at calleeFrame
      have calleeReady := layout.profile.prepared
      simp only [code, Array.toList_append] at calleeReady
      obtain ⟨after, word, nextWitness, extension, state, result, ran⟩ :=
        calleeIH (fn := calleeFn) (suffix := FirTalos.functionTerminal symbolic calleeFn)
          calleeReady layout.compiled adaptedCallee calleeFrame
      have wordCount := represented.length_eq.trans (Array.length_toList.trans (bindParams_arity bound).symm)
      have returned := arithFunctionReturns layout (initial := initial) (args := words.map physical)
        (by simpa using wordCount) (bodyEq.symm ▸ ran)
      obtain ⟨d, eq, selected⟩ := signature
      cases eq.symm.trans found
      obtain ⟨actual, actualEq, _, object⟩ := layout.profile.result
      have equality := Option.some.inj (actualEq.symm.trans selected)
      subst actual
      obtain ⟨updated, stored, nextFrame⟩ := frame.write storedAt store extension state (.object object result)
      obtain ⟨lastStore, finalWord, lastWitness, growth, lastState, lastValue, continued⟩ :=
        nextIH tailReady compiledTail adaptedTail nextFrame
      refine ⟨lastStore, finalWord, lastWitness, extension.trans growth, lastState, lastValue, ?_⟩
      simpa only [List.append_assoc, List.cons_append] using
        wpDirectLet loaded frame.empty nextFrame.empty returned stored continued
  | external valueEq operands found external bound leftArg rightArg next ih =>
    intro fn scope scalars labels tape body suffix initial locals witness reserve ready compiled adapted frame
    obtain ⟨rows, callee, kind, slots, index, dest, tailTape, tailBody, shape, signature, reads, store,
      inputs, called, storedAt, tailReady, compiledTail, adaptedTail, rfl⟩ :=
      exposeArithLet ready source canonical compiled adapted
    rw [valueEq] at shape
    cases shape with
    | call _ _ argRows =>
      obtain ⟨_, types, resultType⟩ := arithExternalMetadata source canonical found external
      obtain ⟨d, eq, selected⟩ := signature
      cases eq.symm.trans found
      have effective := arithExternalKind source canonical found external
      have kindEq := Option.some.inj (selected.symm.trans effective)
      subst kind
      obtain ⟨words, loaded, represented⟩ := evaluateObjectReads (argRows.symm ▸ inputs) argRows reads frame.related operands
      cases represented with
      | cons left rest =>
        cases rest with
        | cons right rest =>
          cases rest
          obtain ⟨imp, imported, contract, parameters, results⟩ :=
            arithExternalImport source profile adaptedModule resolved called found external
          have intermediate := frame.state
          rw [Nat.add_assoc] at intermediate
          obtain ⟨after, word, nextWitness, extension, invoked, state, result⟩ :=
            arithExternalHostStep intermediate types resultType left right leftArg rightArg
          simp only [List.append_assoc, List.cons_append]
          apply arithHostLet (words := [_, _]) satisfies frame storedAt store extension state
            result imported contract parameters results loaded invoked
          intro updated nextFrame
          exact ih tailReady compiledTail adaptedTail nextFrame

/-- Preservation quantifies over each successfully charged execution and each
related concrete input state with space for exactly that execution's allocations. -/
def PreservesArithExecution (program : Fir.LeanIR.ImpureProgram) (entryName : Name)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) : Prop :=
  ∀ {runtime final : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {args : Array Value} {argWords : List Word32} {bytes : Nat} {value : Value}
    {decl : LCNF.Decl .impure} {code : LCNF.Code .impure} {env : Env},
    ConcreteRuntimeRel initial.host.runtime witness runtime →
    AllObjectFields runtime →
    initial.host.externals = arithNatProvider →
    initial.host.failure? = none →
    ObjectWords witness argWords args.toList →
    initial.host.runtime.heap.AddressSpaceBudget bytes →
    program.findDecl? entryName = some decl →
    decl.value = .code code →
    bindParams decl.params args = .ok env →
    ArithExecutionBudget program runtime env code final value bytes →
    ConcreteExportTerminatesWith hosts.env target.wasmModule entryName.toString initial
      (argWords.map (fun word => physicalOfLane (.word32 word))).reverse
      (RefinedReturnPost final value .tobject [])

/-- The production Wasm pipeline preserves every successful execution of
the admitted arithmetic fragment, including unbounded recursion and heap-backed
natural results. The concrete postcondition preserves the whole runtime. -/
theorem arithFragmentUniversalPreservation
    {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    (source : ArithProgram program entryName) :
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      PreservesArithExecution program entryName target hosts := by
  let canonical := source.canonical
  obtain ⟨symbolic, lowered, profile⟩ := arithFragmentLowering source canonical
  obtain ⟨target, adapted⟩ := arithFragmentAdapted source profile canonical
  obtain ⟨hosts, resolved⟩ := arithFragmentResolved source profile canonical
  refine ⟨symbolic, target, hosts, lowered, arithFragmentValidated source profile canonical, adapted, resolved, ?_⟩
  intro runtime final initial witness args words bytes value decl code env related objects installed clear
    operands budget found codeEq bound execution
  obtain ⟨fn, wasm, index, layout⟩ := arithDeclarationLayout source canonical profile lowered adapted found codeEq
  obtain ⟨body, numeric, wasmBody⟩ := layout.adapted
  have initialState : ArithState runtime initial witness bytes := ⟨related, objects, installed, clear, budget⟩
  have frame := arithEntryFrame layout initialState bound operands
  have ready := layout.profile.prepared
  simp only [codeEq, Array.toList_append] at ready
  obtain ⟨after, word, nextWitness, _, state, result, ran⟩ :=
    preserveArithBody source canonical profile lowered adapted resolved execution
      (fn := fn) (reserve := 0) (suffix := FirTalos.functionTerminal symbolic fn)
      ready layout.compiled numeric (by simpa using frame)
  have size := operands.length_eq.trans (Array.length_toList.trans (bindParams_arity bound).symm)
  obtain ⟨fuelBound, terminates⟩ := arithFunctionReturns layout (initial := initial)
    (args := words.map physical) (by simpa using size) (wasmBody.symm ▸ ran)
  refine ⟨index, layout.exported, fuelBound, ?_⟩
  intro fuel enough
  obtain ⟨values, store, ran, rfl, rfl⟩ := terminates fuel enough
  exact ⟨_, _, ran, nextWitness, physical word, state.related, state.clear,
    physicalOfLane_related result, rfl⟩

namespace Examples

open private recursiveDecl externDecl letDecl arg boolTrue obj byte
  from FirBlueprint.Targets.ArithFragmentAcceptance
open private codeOf evalOne evalTwo
  from FirBlueprint.Targets.CoreFragmentPreservation

private def FreshHeap (runtime : RuntimeState) : Prop :=
  ∀ location cell, findCell? runtime.heap location = some cell → location < runtime.nextLocation

private def RetainsCells (before after : RuntimeState) : Prop :=
  ∀ location cell, findCell? before.heap location = some cell →
    findCell? after.heap location = some cell

private theorem RetainsCells.trans {first middle last : RuntimeState}
    (left : RetainsCells first middle) (right : RetainsCells middle last) :
    RetainsCells first last :=
  fun location cell found => right location cell (left location cell found)

private theorem RetainsCells.natural {first last : RuntimeState} {value : Value} {n : Nat}
    (preserved : RetainsCells first last) (argument : NatArgument first value n) :
    NatArgument last value n := by
  cases argument with
  | tagged payload => exact .tagged payload
  | heap location cell n live object =>
    refine .heap location cell n ?_ object
    cases found : findCell? first.heap location with
    | none => simp [getLiveCell, found] at live
    | some row =>
      simpa only [getLiveCell, preserved _ _ found] using
        (show (if row.live then Except.ok row else Except.error (RuntimeFault.deadObject location)) =
          .ok cell from by simpa [getLiveCell, found] using live)

private theorem literalFresh {runtime : RuntimeState} (fresh : FreshHeap runtime) (n : Nat) :
    FreshHeap (literal runtime (.nat n)).1 ∧ RetainsCells runtime (literal runtime (.nat n)).1 := by
  by_cases small : n ≤ maxTaggedPayload
  · exact ⟨by simpa [literal, small] using fresh, by simp [RetainsCells, literal, small]⟩
  · refine ⟨?_, ?_⟩
    · intro location cell found
      by_cases named : runtime.nextLocation = location
      · simp [literal, small, alloc, named]
      · have old : findCell? runtime.heap location = some cell := by
          simpa [literal, small, alloc, findCell?, named] using found
        have below := fresh location cell old
        simpa [literal, small, alloc] using Nat.lt_succ_of_lt below
    · intro location cell found
      have different := Nat.ne_of_gt (fresh location cell found)
      simp [literal, small, alloc, findCell?, different, found]

private theorem externalNaturalFresh {op : NatOperation} {target : LCNF.Decl .impure}
    {runtime : RuntimeState} {leftValue rightValue : Value} {left right n : Nat}
    (evaluated : evalNatOperation op left right = .inl n) (fresh : FreshHeap runtime) :
    let result := arithExternalAfter op target runtime leftValue rightValue left right
    FreshHeap result.1 ∧ RetainsCells runtime result.1 ∧ NatArgument result.1 result.2 n := by
  have allocated := literalFresh fresh n
  have heap : (arithExternalAfter op target runtime leftValue rightValue left right).1.heap =
      (literal runtime (.nat n)).1.heap := by
    simp [arithExternalAfter, evaluated, arithExternalResponse, semanticNaturalExternalResponse,
      semanticExternalRuntimeAfter]
  have next : (arithExternalAfter op target runtime leftValue rightValue left right).1.nextLocation =
      (literal runtime (.nat n)).1.nextLocation := by
    simp [arithExternalAfter, evaluated, arithExternalResponse, semanticNaturalExternalResponse,
      semanticExternalRuntimeAfter]
  have value : (arithExternalAfter op target runtime leftValue rightValue left right).2 =
      (literal runtime (.nat n)).2 := by
    simp [arithExternalAfter, evaluated, arithExternalResponse, semanticNaturalExternalResponse]
  exact ⟨by simpa only [FreshHeap, heap, next] using allocated.1,
    by simpa only [RetainsCells, heap] using allocated.2,
    value.symm ▸ (NatArgument.transportHeap (literalNatArgument runtime n) heap)⟩

private theorem externalDecisionFresh {op : NatOperation} {target : LCNF.Decl .impure}
    {runtime : RuntimeState} {leftValue rightValue : Value} {left right : Nat} {b : UInt8}
    (evaluated : evalNatOperation op left right = .inr b) (fresh : FreshHeap runtime) :
    let result := arithExternalAfter op target runtime leftValue rightValue left right
    FreshHeap result.1 ∧ RetainsCells runtime result.1 ∧ result.2 = .scalar (.uint8 b) := by
  exact ⟨by simpa [FreshHeap, arithExternalAfter, evaluated, arithExternalResponse,
      semanticScalarExternalResponse, semanticExternalRuntimeAfter] using fresh,
    by simp [RetainsCells, arithExternalAfter, evaluated, arithExternalResponse,
      semanticScalarExternalResponse, semanticExternalRuntimeAfter],
    by simp [arithExternalAfter, evaluated, arithExternalResponse,
      semanticScalarExternalResponse, BoxedScalar.semanticValue]⟩

/-- The arithmetic routines charge the natural cells created at each call.
A decision uses no heap space. -/
private def recursionBytes (test base : Nat) (combine : NatOperation) (spec : Nat → Nat) : Nat → Nat
  | 0 => naturalAllocationBytes test + naturalAllocationBytes base
  | n + 1 => naturalAllocationBytes test + (naturalAllocationBytes 1 +
      (naturalAllocationBytes n + (recursionBytes test base combine spec n +
        arithExternalBytes (evalNatOperation combine (n + 1) (spec n)))))

private theorem recursiveSource {entry : Name} {decision combine : NatOperation}
    {test base : Nat} {program : Fir.LeanIR.ImpureProgram} (spec : Nat → Nat)
    (entryFound : program.findDecl? entry = some (recursiveDecl entry decision combine test base))
    (decisionFound : program.findDecl? decision.name = some (externDecl decision))
    (subFound : program.findDecl? NatOperation.sub.name = some (externDecl .sub))
    (combineFound : program.findDecl? combine.name = some (externDecl combine))
    (decisionSpec : ∀ n, evalNatOperation decision n test = .inr (if n = 0 then 1 else 0))
    (stepSpec : ∀ n, evalNatOperation combine (n + 1) (spec n) = .inl (spec (n + 1)))
    (baseSpec : spec 0 = base)
    (n : Nat) {runtime : RuntimeState} {input : Value}
    (fresh : FreshHeap runtime) (argument : NatArgument runtime input n) :
    ∃ final value,
      ArithExecutionBudget program runtime [(⟨`input⟩, input)]
        (codeOf (recursiveDecl entry decision combine test base)) final value (recursionBytes test base combine spec n) ∧
      NatArgument final value (spec n) ∧
      (spec n ≤ maxTaggedPayload → value = .object (.tagged (UInt64.ofNat (spec n)))) ∧
      FreshHeap final ∧ RetainsCells runtime final := by
  induction n generalizing runtime input with
  | zero =>
    let threshold := literal runtime (.nat test)
    let decisionResult := arithExternalAfter decision (externDecl decision)
      threshold.1 input threshold.2 0 test
    have thresholdFresh := literalFresh fresh test
    have decisionFresh := externalDecisionFresh (target := externDecl decision)
      (leftValue := input) (rightValue := threshold.2) (by simpa using decisionSpec 0) thresholdFresh.1
    let returned := literal decisionResult.1 (.nat base)
    have returnedFresh := literalFresh decisionFresh.1 base
    refine ⟨returned.1, returned.2, ?_, ?_, ?_, returnedFresh.1,
      thresholdFresh.2.trans (decisionFresh.2.1.trans returnedFresh.2)⟩
    · have choice : evalNatOperation decision 0 test = .inr 1 := by simpa using decisionSpec 0
      have charge : naturalAllocationBytes test + (arithExternalBytes (evalNatOperation decision 0 test) +
          (naturalAllocationBytes base + 0)) = recursionBytes test base combine spec 0 := by
        simp [recursionBytes, choice, arithExternalBytes]
      rw [← charge]
      refine .literal (n := test) rfl (.external (op := decision) (left := 0) (right := test)
        (leftValue := input) (rightValue := threshold.2) rfl (evalTwo rfl rfl) decisionFound rfl rfl
        (thresholdFresh.2.natural argument) (literalNatArgument _ _) ?_)
      refine .caseOf ⟨decisionResult.2, 1, rfl, ?_, rfl⟩ (.literal (n := base) rfl (.ret rfl))
      have value : decisionResult.2 = .scalar (.uint8 1) := decisionFresh.2.2
      rw [value]
      rfl
    · rw [baseSpec]
      exact literalNatArgument _ _
    · rw [baseSpec]
      intro small
      simp [returned, literal, small]
  | succ n ih =>
    let threshold := literal runtime (.nat test)
    let decisionResult := arithExternalAfter decision (externDecl decision)
      threshold.1 input threshold.2 (n + 1) test
    have thresholdFresh := literalFresh fresh test
    have decisionFresh := externalDecisionFresh (target := externDecl decision)
      (leftValue := input) (rightValue := threshold.2) (by simpa using decisionSpec (n + 1)) thresholdFresh.1
    let one := literal decisionResult.1 (.nat 1)
    have oneFresh := literalFresh decisionFresh.1 1
    let predecessor := arithExternalAfter .sub (externDecl .sub) one.1 input one.2 (n + 1) 1
    have subEq : evalNatOperation .sub (n + 1) 1 = .inl n := by simp [evalNatOperation]
    have predecessorFresh :=
      externalNaturalFresh (target := externDecl .sub) (leftValue := input) (rightValue := one.2) subEq oneFresh.1
    obtain ⟨middle, recur, recursive, intermediate, _, middleFresh, middlePreserves⟩ :=
      ih predecessorFresh.1 predecessorFresh.2.2
    have intoMiddle := thresholdFresh.2.trans
      (decisionFresh.2.1.trans (oneFresh.2.trans (predecessorFresh.2.1.trans middlePreserves)))
    let returned := arithExternalAfter combine (externDecl combine) middle input recur (n + 1) (spec n)
    have returnedFresh :=
      externalNaturalFresh (target := externDecl combine) (leftValue := input) (rightValue := recur) (stepSpec n) middleFresh
    refine ⟨returned.1, returned.2, ?_, returnedFresh.2.2, ?_, returnedFresh.1, intoMiddle.trans returnedFresh.2.1⟩
    swap
    · intro small
      simp [returned, arithExternalAfter, stepSpec, arithExternalResponse, semanticNaturalExternalResponse,
        literal, small]
    have choice : evalNatOperation decision (n + 1) test = .inr 0 := by simpa using decisionSpec (n + 1)
    have charge : naturalAllocationBytes test +
        (arithExternalBytes (evalNatOperation decision (n + 1) test) + (naturalAllocationBytes 1 +
          (arithExternalBytes (evalNatOperation .sub (n + 1) 1) +
            (recursionBytes test base combine spec n + (arithExternalBytes (evalNatOperation combine (n + 1) (spec n)) + 0))))) =
        recursionBytes test base combine spec (n + 1) := by
      simp [recursionBytes, choice, subEq, arithExternalBytes]
    rw [← charge]
    refine .literal (n := test) rfl (.external (op := decision) (left := n + 1) (right := test)
      (leftValue := input) (rightValue := threshold.2) rfl (evalTwo rfl rfl) decisionFound rfl rfl
      (thresholdFresh.2.natural argument) (literalNatArgument _ _) ?_)
    refine .caseOf ⟨decisionResult.2, 0, rfl, ?_, rfl⟩ (.literal (n := 1) rfl ?_)
    · have value : decisionResult.2 = .scalar (.uint8 0) := decisionFresh.2.2
      rw [value]
      rfl
    refine .external (op := .sub) (left := n + 1) (right := 1)
      (leftValue := input) (rightValue := one.2) rfl (evalTwo rfl rfl) subFound rfl rfl
      ((thresholdFresh.2.trans (decisionFresh.2.1.trans oneFresh.2)).natural argument)
      (literalNatArgument _ _) ?_
    refine .call rfl (evalOne rfl) entryFound rfl (by exact Nat.zero_lt_succ 0) rfl recursive ?_
    exact .external (op := combine) (left := n + 1) (right := spec n)
      (leftValue := input) (rightValue := recur)
      rfl (evalTwo rfl rfl) combineFound rfl rfl (intoMiddle.natural argument) intermediate (.ret rfl)

private theorem triangularSucc (n : Nat) :
    (n + 1) * (n + 1 + 1) / 2 = (n + 1) + n * (n + 1) / 2 := by
  have split : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
    rw [show n + 1 + 1 = n + 2 from rfl, Nat.mul_comm (n + 1), Nat.add_mul]
  rw [split, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.add_comm]

def factorialAllocationBytes (n : Nat) : Nat :=
  recursionBytes 0 1 .mul Nat.factorial n

def triangularSumAllocationBytes (n : Nat) : Nat :=
  recursionBytes 1 0 .add (fun n => n * (n + 1) / 2) n

/-- Every natural input has a terminating source factorial derivation with
the complete allocation charge, including heap-backed intermediates. -/
theorem factorialSourceExecution (n : Nat) {runtime : RuntimeState} {input : Value}
    (fresh : FreshHeap runtime) (argument : NatArgument runtime input n) :
    ∃ final value,
      ArithExecutionBudget factorialProgram runtime [(⟨`input⟩, input)]
        (codeOf factorialProgram.decls[0]) final value (factorialAllocationBytes n) ∧
      NatArgument final value n.factorial ∧
      (n.factorial ≤ maxTaggedPayload → value = .object (.tagged (UInt64.ofNat n.factorial))) := by
  obtain ⟨final, value, executed, correct, immediate, _, _⟩ :=
    recursiveSource (program := factorialProgram) (entry := factorialEntry)
      (decision := .eq) (combine := .mul) (test := 0) (base := 1) Nat.factorial
      rfl rfl rfl rfl (fun _ => rfl) (fun n => by simp [evalNatOperation, Nat.factorial_succ])
      Nat.factorial_zero n fresh argument
  exact ⟨final, value, executed, correct, immediate⟩

/-- The recursive add/subtract program computes the closed triangular formula
for every natural input. -/
theorem triangularSumSourceExecution (n : Nat) {runtime : RuntimeState} {input : Value}
    (fresh : FreshHeap runtime) (argument : NatArgument runtime input n) :
    ∃ final value,
      ArithExecutionBudget triangularSumProgram runtime [(⟨`input⟩, input)]
        (codeOf triangularSumProgram.decls[0]) final value (triangularSumAllocationBytes n) ∧
      NatArgument final value (n * (n + 1) / 2) := by
  obtain ⟨final, value, executed, correct, _, _, _⟩ :=
    recursiveSource (program := triangularSumProgram) (entry := triangularSumEntry)
      (decision := .lt) (combine := .add) (test := 1) (base := 0)
      (fun n => n * (n + 1) / 2) rfl rfl rfl rfl
      (by intro n; cases n <;> simp [evalNatOperation]) (fun n => by
        simp only [evalNatOperation, Sum.inl.injEq]
        exact (triangularSucc n).symm)
      rfl n fresh argument
  exact ⟨final, value, executed, correct⟩

/-- Factorial terminates on every represented natural input given the space
its arithmetic results require. The FIR interpreter and the compiled export
return a natural equal to the exact mathematical factorial. -/
theorem factorialCompilerPreservation (n : Nat)
    {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {input : Value} {word : Word32}
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (objects : AllObjectFields runtime)
    (installed : initial.host.externals = arithNatProvider) (clear : initial.host.failure? = none)
    (operand : ValueRel witness .tobject (.word32 word) input)
    (natural : NatArgument runtime input n)
    (budget : initial.host.runtime.heap.AddressSpaceBudget (factorialAllocationBytes n)) :
    ∃ symbolic target hosts final value,
      lowerSupported factorialProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      NatArgument final value n.factorial ∧
      (n.factorial ≤ maxTaggedPayload → value = .object (.tagged (UInt64.ofNat n.factorial))) ∧
      ExecEvaluates validationExternals (initialState factorialProgram factorialEntry #[input] runtime)
        (ReturnedObservation final value) ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule factorialEntry.toString initial [physical word]
        (RefinedReturnPost final value .tobject []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    arithFragmentUniversalPreservation factorialArithProgram
  obtain ⟨final, value, executed, correct, immediate⟩ :=
    factorialSourceExecution n related.heap.locationsBeforeNext natural
  exact ⟨symbolic, target, hosts, final, value, lowered, validated, adapted, resolved, correct, immediate,
    executed.entryEvaluates rfl rfl (by decide) rfl,
    preserves related objects installed clear (.cons operand .nil) budget rfl rfl rfl executed⟩

/-- The triangular-sum export implements the closed formula on every
represented natural input given the exact path's allocation budget. -/
theorem triangularSumCompilerPreservation (n : Nat)
    {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {input : Value} {word : Word32}
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (objects : AllObjectFields runtime)
    (installed : initial.host.externals = arithNatProvider) (clear : initial.host.failure? = none)
    (operand : ValueRel witness .tobject (.word32 word) input)
    (natural : NatArgument runtime input n)
    (budget : initial.host.runtime.heap.AddressSpaceBudget (triangularSumAllocationBytes n)) :
    ∃ symbolic target hosts final value,
      lowerSupported triangularSumProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      NatArgument final value (n * (n + 1) / 2) ∧
      ExecEvaluates validationExternals (initialState triangularSumProgram triangularSumEntry #[input] runtime)
        (ReturnedObservation final value) ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule triangularSumEntry.toString initial [physical word]
        (RefinedReturnPost final value .tobject []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    arithFragmentUniversalPreservation triangularSumArithProgram
  obtain ⟨final, value, executed, correct⟩ := triangularSumSourceExecution n related.heap.locationsBeforeNext natural
  exact ⟨symbolic, target, hosts, final, value, lowered, validated, adapted, resolved, correct,
    executed.entryEvaluates rfl rfl (by decide) rfl,
    preserves related objects installed clear (.cons operand .nil) budget rfl rfl rfl executed⟩

/-- Empty initial store with the checked arithmetic provider installed. -/
def arithmeticInitialStore : Wasm.Store Host :=
  { ({ funcs := [] } : Wasm.Module).initialStore (α := Host) with
    host := { externals := arithNatProvider } }

open private immediateRelated natValue from FirBlueprint.Targets.CoreFragmentPreservation

/-- The compiled factorial export on the immediate argument 5 terminates
and returns the immediate natural 120 from an empty heap. -/
theorem factorialFiveCompilerPreservation :
    ∃ symbolic target hosts final,
      lowerSupported factorialProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ExecEvaluates validationExternals (initialState factorialProgram factorialEntry #[natValue 5] {})
        (ReturnedObservation final (.object (.tagged 120))) ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule factorialEntry.toString arithmeticInitialStore
        [.i32 11] (RefinedReturnPost final (.object (.tagged 120)) .tobject []) := by
  let witness := initialWitness #[] #[]
  have empty : ConcreteRuntimeRel arithmeticInitialStore.host.runtime witness ({} : RuntimeState) :=
    ConcreteRuntimeRel.moduleInitial #[] #[] []
  have capacity : arithmeticInitialStore.host.runtime.heap.AddressSpaceBudget (factorialAllocationBytes 5) := by
    constructor <;> decide +kernel
  have five := immediateRelated witness (n := 5) (by decide)
  obtain ⟨symbolic, target, hosts, final, value, lowered, validated, adapted, resolved, _, immediate, eval, ran⟩ :=
    factorialCompilerPreservation 5 empty (by simp [AllObjectFields]) rfl rfl five (.tagged 5) capacity
  have result : value = .object (.tagged 120) := immediate (by decide)
  subst value
  exact ⟨symbolic, target, hosts, final, lowered, validated, adapted, resolved, eval, ran⟩

end Examples

end FirBlueprint.Targets.ArithFragment
