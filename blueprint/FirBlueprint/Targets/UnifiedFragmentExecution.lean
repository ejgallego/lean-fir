import FirBlueprint.Targets.ArrayFragmentPreservation
import FirBlueprint.Targets.UnifiedFragmentShowcaseAcceptance
import FirBlueprint.Targets.NatAddProvider
import FirBlueprint.Targets.UnifiedFragmentJumpPreservation
import FirBlueprint.Targets.UnifiedFragmentBinderLayout
import FirTalos.ConcreteCompilerCorrectness
import FirTalos.ConcreteSupportedExportCorrectness

/-! Exact per-path allocation and compatibility premises for unified
source execution. Join transfers and calls compose the same resource
judgment across every ABI lane. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ArrayFragment (ArrayExternalBudget arrayExternalProvider)
open FirBlueprint.Targets (NatArgument decodeNaturalLane decodeNaturalLane_refines)
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

namespace FirBlueprint.Targets.UnifiedFragment

/-- The literal host preserves the representation selected by the source
binder and leaves the continuation's allocation reserve available. -/
theorem naturalLiteralHostStep {program : ImpureProgram} {locals : LocalKinds}
    {kind : AbiKind} {n reserve : Nat} {initial : Wasm.Store Host}
    {witness : RefinementWitness} {runtime : RuntimeState}
    (admitted : checkLet program locals kind (.lit (.nat n)) = true)
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (budget : initial.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes n + reserve)) :
    ∃ final word nextWitness,
      (naturalLiteralFn n).invoke initial [] = .Return [physicalOfLane (.word32 word)] final ∧
      ConcreteRuntimeRel final.host.runtime nextWitness (literal runtime (.nat n)).1 ∧
      PhysicalValueRel nextWitness kind (physicalOfLane (.word32 word)) (literal runtime (.nat n)).2 ∧
      witness.Extends nextWitness ∧ final.host.externals = initial.host.externals ∧
      final.host.failure? = none ∧ final.host.runtime.heap.AddressSpaceBudget reserve := by
  obtain ⟨final, word, nextWitness, called, post, result, extension, provider, clear, remaining⟩ :=
    FirBlueprint.Targets.CoreFragment.literalHostStep related budget (Nat.le_add_right ..)
  refine ⟨final, word, nextWitness, called, post, ?_, extension, provider, clear, by simpa using remaining⟩
  cases kind <;> simp [checkLet] at admitted
  case tobject => exact result
  case tagged =>
    apply result.ofSemanticValueAtAbi
    simp only [literal, ite_true, admitted]
    exact .tagged

def NatOperation.evaluate (op : FirBlueprint.Contracts.UnifiedFragment.NatOperation)
    (left right : Nat) : Sum Nat UInt8 :=
  match op with
  | .add => .inl (left + right)
  | .sub => .inl (left - right)
  | .mul => .inl (left * right)
  | .eq => .inr (if left = right then 1 else 0)
  | .lt => .inr (if left < right then 1 else 0)
  | .le => .inr (if left ≤ right then 1 else 0)

def naturalResponse (runtime : RuntimeState) : Sum Nat UInt8 → ExternalResponse
  | .inl n => semanticNaturalExternalResponse runtime n
  | .inr b => semanticScalarExternalResponse runtime (.uint8 b)

def naturalBytes : Sum Nat UInt8 → Nat
  | .inl n => naturalAllocationBytes n
  | .inr _ => 0

def natProvider : ConcreteExternalImpl where
  call request runtime := do
    let some op := FirBlueprint.Contracts.UnifiedFragment.NatOperation.ofName request.name |
      throw (.source (.externalFailure request.name "unsupported natural import"))
    unless request.paramKinds == #[.tobject, .tobject] && request.resultKind == op.resultKind do
      throw (.source (.externalFailure request.name "invalid natural import ABI"))
    let [left, right] := request.args.toList |
      throw (.source (.arityMismatch 2 request.args.size))
    let l ← decodeNaturalLane runtime.heap left
    let r ← decodeNaturalLane runtime.heap right
    match NatOperation.evaluate op l r with
    | .inl n =>
      let (heap, word) ← allocateNatural runtime.heap n
      return concreteNaturalExternalResponse runtime heap word
    | .inr b =>
      return concreteScalarExternalResponse runtime (.uint8 b)

/-- The unified runtime dispatches natural imports by declaration identity
and uses the verified array implementation for array requests. -/
def unifiedProvider : ConcreteExternalImpl where
  call request runtime :=
    if (FirBlueprint.Contracts.UnifiedFragment.NatOperation.ofName request.name).isSome then
      natProvider.call request runtime
    else
      arrayExternalProvider.call request runtime

/-- The installed provider consumes exactly the reservation of the computed
natural result. Comparisons consume zero bytes and return an exact UInt8. -/
theorem natProviderRefines
    {before : ConcreteRuntimeState} {witness : RefinementWitness} {runtime : RuntimeState}
    {request : ConcreteExternalRequest} {sourceRequest : ExternalRequest}
    {op : FirBlueprint.Contracts.UnifiedFragment.NatOperation}
    {leftValue rightValue : Value} {left right reserve : Nat}
    (related : ConcreteRuntimeRel before witness runtime)
    (requestRelated : ConcreteExternalRequestRel witness request sourceRequest)
    (operation : FirBlueprint.Contracts.UnifiedFragment.NatOperation.ofName sourceRequest.name =
      some op)
    (parameters : request.paramKinds = #[.tobject, .tobject])
    (resultKind : request.resultKind = op.resultKind)
    (arguments : sourceRequest.args = #[leftValue, rightValue])
    (leftArg : NatArgument runtime leftValue left)
    (rightArg : NatArgument runtime rightValue right)
    (budget : before.heap.AddressSpaceBudget (naturalBytes (NatOperation.evaluate op left right) +
      reserve)) :
    ∃ nextWitness response,
      natProvider.call request before = .ok response ∧
      ConcreteExternalResponseRel witness nextWitness sourceRequest runtime request.resultKind
        response (naturalResponse runtime (NatOperation.evaluate op left right)) ∧
      response.heap.AddressSpaceBudget reserve := by
  have count : request.args.toList.length = 2 := by simp [requestRelated.argsSize, arguments]
  obtain ⟨leftLane, rightLane, lanes⟩ :
      ∃ leftLane rightLane, request.args.toList = [leftLane, rightLane] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two _ count⟩
  have arrayLanes : request.args = #[leftLane, rightLane] := by
    simpa using congrArg List.toArray lanes
  have leftRelated := requestRelated.arguments 0 .tobject leftLane leftValue
    (by simp [parameters]) (by simp [arrayLanes]) (by simp [arguments])
  have rightRelated := requestRelated.arguments 1 .tobject rightLane rightValue
    (by simp [parameters]) (by simp [arrayLanes]) (by simp [arguments])
  have leftDecoded := decodeNaturalLane_refines related.heap leftRelated leftArg
  have rightDecoded := decodeNaturalLane_refines related.heap rightRelated rightArg
  have opFound := requestRelated.name.symm ▸ operation
  have accepted : (request.paramKinds == #[.tobject, .tobject] &&
      request.resultKind == op.resultKind) = true := by
    rw [parameters, resultKind]
    cases op <;> rfl
  cases evaluated : NatOperation.evaluate op left right with
  | inl n =>
    have kind : request.resultKind = .tobject := by
      rw [resultKind]
      cases op <;> simp [NatOperation.evaluate] at evaluated <;> rfl
    rw [evaluated, naturalBytes] at budget
    obtain ⟨heap, word, allocated, rest⟩ :=
      related.heap.frontier.allocateNatural_eq_ok_of_budget n budget (Nat.le_add_right ..)
    obtain ⟨nextWitness, response, _⟩ :=
      FirTalos.Concrete.ConcreteRuntimeRel.naturalExternalResponse related sourceRequest
        heap word n allocated
    refine ⟨nextWitness, concreteNaturalExternalResponse before heap word, ?_, ?_, ?_⟩
    · simp [natProvider, opFound, accepted, lanes, leftDecoded, rightDecoded,
        evaluated, allocated, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · rw [kind]
      exact response
    · simpa [concreteNaturalExternalResponse] using rest
  | inr b =>
    have kind : request.resultKind = .uint8 := by
      rw [resultKind]
      cases op <;> simp [NatOperation.evaluate] at evaluated <;> rfl
    refine ⟨witness, concreteScalarExternalResponse before (.uint8 b), ?_, ?_, ?_⟩
    · simp [natProvider, opFound, accepted, lanes, leftDecoded, rightDecoded,
        evaluated, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · rw [kind]
      exact FirTalos.Concrete.ConcreteRuntimeRel.scalarExternalResponse related sourceRequest (.uint8 b)
    · simpa [evaluated, naturalBytes, concreteScalarExternalResponse] using budget

open private binaryNaturalRequestRelated from FirBlueprint.Targets.NatAddPreservation
open private FirBlueprint.Targets.CoreFragment.AllObjectFields.literal from FirBlueprint.Targets.CoreFragmentUniversal

/-- Execute the resolved binary host, including physical decoding, trace
publication and the remaining heap reserve for the caller. -/
theorem naturalExternalHostStep (operation : FirTalos.ExternalOperation)
    {op : FirBlueprint.Contracts.UnifiedFragment.NatOperation}
    (name : FirBlueprint.Contracts.UnifiedFragment.NatOperation.ofName operation.name = some op)
    (paramCount : operation.paramTypes.size = 2)
    (params : operation.signature.params = #[.tobject, .tobject])
    {initial : Wasm.Store Host} {witness : RefinementWitness} {runtime : RuntimeState}
    {leftWord rightWord : Word32} {leftValue rightValue : Value} {left right reserve : Nat}
    (state : ExecutionState unifiedProvider runtime initial witness
      (naturalBytes (NatOperation.evaluate op left right) + reserve))
    (leftRepr : ValueRel witness .tobject (.word32 leftWord) leftValue)
    (rightRepr : ValueRel witness .tobject (.word32 rightWord) rightValue)
    (leftArg : NatArgument runtime leftValue left) (rightArg : NatArgument runtime rightValue right) :
    let request := operation.request #[leftValue, rightValue]
    let response := naturalResponse runtime (NatOperation.evaluate op left right)
    ∃ final word next, witness.Extends next ∧
      (externalFn operation op.resultKind).invoke initial
        [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)] =
        .Return [physicalOfLane (.word32 word)] final ∧
      ExecutionState unifiedProvider (semanticExternalRuntimeAfter request runtime response) final next reserve ∧
      ValueRel next op.resultKind (.word32 word) response.value := by
  dsimp only
  let lanes : List LaneValue := [.word32 leftWord, .word32 rightWord]
  let request := concreteExternalRequest operation op.resultKind lanes.toArray
  have binary := binaryNaturalRequestRelated operation witness leftWord rightWord leftValue rightValue
    paramCount params leftRepr rightRepr
  have req : ConcreteExternalRequestRel witness request (operation.request #[leftValue, rightValue]) :=
    ⟨binary.name, binary.paramTypes, binary.resultType, binary.paramTypesSize,
      binary.paramKindsSize, binary.argsSize, binary.arguments⟩
  have decoded : decodePhysicalLanes 0 operation.signature.params.toList
      [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)] = .ok lanes := by
    simp [params, lanes, decodePhysicalLanes, decodePhysicalLane, physicalOfLane, AbiKind.valueType,
      Word32.ofUInt32_ofNat_value, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨next, response, called, responseRel, budget⟩ := natProviderRefines state.related
    req name params rfl rfl leftArg rightArg state.budget
  have post := state.related.applyExternalResponse req responseRel
  have laneFits : (response.value.valueType == op.resultKind.valueType) = true := valueRel_physical_type_beq responseRel.value
  let after := replaceRuntime initial (initial.host.runtime.applyExternalResponse request response)
  have invoked : (externalFn operation op.resultKind).invoke initial
      [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)] =
      .Return [physicalOfLane response.value] after := by
    simp [externalFn, externalStep, decoded, ConcreteExternalImpl.invoke, state.installed,
      show concreteExternalRequest operation op.resultKind lanes.toArray = request from rfl,
      called, laneFits, after, unifiedProvider,
      show FirBlueprint.Contracts.UnifiedFragment.NatOperation.ofName request.name = some op from name,
      Bind.bind, Except.bind, pure, Except.pure]
  have word32 : ∃ w, response.value = .word32 w := by
    have shape {lane : LaneValue} {v : Value} (repr : ValueRel next op.resultKind lane v) :
        ∃ w, lane = .word32 w := by cases op <;> cases repr <;> exact ⟨_, rfl⟩
    exact shape responseRel.value
  obtain ⟨w, hw⟩ := word32
  refine ⟨after, w, next, responseRel.witnessExtension, hw ▸ invoked,
    ⟨post.1, ?_, state.installed, rfl, ⟨responseRel.witnessExtension.closureDispatch.trans state.tables.dispatch,
      state.tables.descriptors.trans responseRel.witnessExtension.closureDescriptors.symm⟩, budget⟩,
    hw ▸ responseRel.value⟩
  cases h : NatOperation.evaluate op left right with
  | inl n => exact FirBlueprint.Targets.CoreFragment.AllObjectFields.literal state.objects n
  | inr b => exact state.objects

private def declarationRequest (target : LCNF.Decl .impure) (args : Array Value) : ExternalRequest :=
  { name := target.name, args, paramTypes := target.params.map (·.type), resultType := target.type }

private abbrev natRequest (target : LCNF.Decl .impure) (left right : Value) : ExternalRequest :=
  declarationRequest target #[left, right]

/-- Allocation and semantic compatibility for a reached nonlocal-call value.
The source runtime is exact, including the trace at an external import. -/
inductive UnifiedLetExecution (program : ImpureProgram) (runtime : RuntimeState) (env : Env) :
    LCNF.LetDecl .impure → RuntimeState → Value → Nat → Prop where
  | lit (source : decl.value = .lit lit) :
      UnifiedLetExecution program runtime env decl (literal runtime lit).1
        (literal runtime lit).2 (directLetAllocationCost decl)
  | ctor (source : decl.value = .ctor info args)
      (operands : evalArgs env args = .ok fields)
      (allocated : allocCtor runtime info fields = .ok (middle, value)) :
      UnifiedLetExecution program runtime env decl middle value (constructorAllocationBytes info)
  | proj {id : FVarId} (source : decl.value = .oproj index id)
      (found : lookup env id = some object)
      (projected : getObjectField runtime object index = .ok value) :
      UnifiedLetExecution program runtime env decl runtime value 0
  | box {id : FVarId} (source : decl.value = .box type id)
      (found : lookup env id = some scalar)
      (boxed : Fir.LeanIR.Impure.box runtime type scalar = .ok (middle, value)) :
      UnifiedLetExecution program runtime env decl middle value (scalarBoxAllocationBytes value)
  | unbox {id : FVarId} (source : decl.value = .unbox id)
      (found : lookup env id = some object)
      (unboxed : Fir.LeanIR.Impure.unbox runtime decl.type object = .ok value)
      (compatible : ∀ kind : BoxedScalarKind, decl.type = kind.semanticType →
        SourceUnboxKindCompatible runtime kind object) :
      UnifiedLetExecution program runtime env decl runtime value 0
  | natExternal {target : LCNF.Decl .impure}
      (source : decl.value = .fap target.name args)
      (operands : evalArgs env args = .ok #[leftValue, rightValue])
      (found : program.findDecl? target.name = some target)
      (external : target.value = .extern metadata)
      (operation : FirBlueprint.Contracts.UnifiedFragment.NatOperation.ofName target.name = some op)
      (leftArg : NatArgument runtime leftValue left)
      (rightArg : NatArgument runtime rightValue right) :
      UnifiedLetExecution program runtime env decl
        (semanticExternalRuntimeAfter (natRequest target leftValue rightValue) runtime
          (naturalResponse runtime (NatOperation.evaluate op left right)))
        (naturalResponse runtime (NatOperation.evaluate op left right)).value
        (naturalBytes (NatOperation.evaluate op left right))

  | arrayExternal {target : LCNF.Decl .impure}
      (source : decl.value = .fap target.name args)
      (operands : evalArgs env args = .ok values)
      (found : program.findDecl? target.name = some target)
      (external : target.value = .extern metadata)
      (operation : ArrayOperation.ofName target.name = some op)
      (step : ArrayExternalBudget runtime target.name values response cost) :
      UnifiedLetExecution program runtime env decl
        (semanticExternalRuntimeAfter (declarationRequest target values) runtime response)
        response.value cost

/-- A join transfer carries the environment after its parallel parameter
assignments. A return exits the declaration. -/
inductive UnifiedOutcome where
  | returned (value : Value)
  | transfer (label : FVarId) (env : Env)

/-- A finite derivation charges each reached allocation. A function call
starts with an empty join environment, while a join consumes only a transfer
to its own label. -/
inductive UnifiedExecutionBudget (program : ImpureProgram) :
    JoinEnv → RuntimeState → Env → LCNF.Code .impure →
      RuntimeState → UnifiedOutcome → Nat → Prop where
  | ret {id : FVarId} (found : lookup env id = some value) :
      UnifiedExecutionBudget program joins runtime env (.return id) runtime (.returned value) 0
  | letBind (head : UnifiedLetExecution program runtime env decl middle value headBytes)
      (tail : UnifiedExecutionBudget program joins middle (bind env decl.fvarId value)
        continuation final outcome tailBytes) :
      UnifiedExecutionBudget program joins runtime env (.let decl continuation)
        final outcome (headBytes + tailBytes)
  | cases (selected : SourceCaseResult runtime env table arm)
      (body : UnifiedExecutionBudget program joins runtime env arm final outcome bytes) :
      UnifiedExecutionBudget program joins runtime env (.cases table) final outcome bytes
  | call {target : LCNF.Decl .impure}
      (source : decl.value = .fap target.name args)
      (operands : evalArgs env args = .ok values)
      (found : program.findDecl? target.name = some target)
      (code : target.value = .code body)
      (bound : bindParams target.params values = .ok calleeEnv)
      (callee : UnifiedExecutionBudget program [] runtime calleeEnv body middle
        (.returned value) calleeBytes)
      (tail : UnifiedExecutionBudget program joins middle (bind env decl.fvarId value)
        continuation final outcome tailBytes) :
      UnifiedExecutionBudget program joins runtime env (.let decl continuation)
        final outcome (calleeBytes + tailBytes)
  | inc {id : FVarId} (found : lookup env id = some object)
      (updated : incValue runtime object amount true = .ok middle)
      (headroom : ∀ location cell, object = .object (.heap location) →
        findCell? runtime.heap location = some cell → cell.rc + amount < UInt32.size)
      (tail : UnifiedExecutionBudget program joins middle env continuation final outcome bytes) :
      UnifiedExecutionBudget program joins runtime env (.inc id amount true false continuation)
        final outcome bytes
  | dec {id : FVarId} (found : lookup env id = some object)
      (updated : decValue runtime object amount true = .ok middle)
      (tail : UnifiedExecutionBudget program joins middle env continuation final outcome bytes) :
      UnifiedExecutionBudget program joins runtime env
        (.dec id amount true false fields continuation) final outcome bytes
  | jump (target : Fir.LeanIR.Impure.findJoinPoint? joins label = some join)
      (operands : evalArgs env args = .ok values)
      (bound : bindParamsOver env join.params values = .ok destination) :
      UnifiedExecutionBudget program joins runtime env (.jmp label args) runtime
        (.transfer label destination) 0
  | pass (entry : UnifiedExecutionBudget program ((join.fvarId, join) :: joins)
      runtime env continuation final outcome bytes)
      (outward : ∀ destination, outcome ≠ .transfer join.fvarId destination) :
      UnifiedExecutionBudget program joins runtime env (.jp join continuation) final outcome bytes
  | catch (entry : UnifiedExecutionBudget program ((join.fvarId, join) :: joins)
      runtime env continuation middle (.transfer join.fvarId destination) entryBytes)
      (body : UnifiedExecutionBudget program joins middle destination join.value final outcome bodyBytes) :
      UnifiedExecutionBudget program joins runtime env (.jp join continuation)
        final outcome (entryBytes + bodyBytes)

/-- The two ways to exit a compiled expression. A transfer retains every live
binding at its physical slot, together with the caller's remaining allocation reserve. -/
inductive ControlRefines (fn : Fir.Wasm.Function) (labels : FirTalos.LabelContext) (resultKind : AbiKind)
    (final : RuntimeState) (witness : RefinementWitness) (reserve : Nat) :
    UnifiedOutcome → Wasm.Continuation Host → Prop where
  | returned {value physical store}
      (state : ExecutionState unifiedProvider final store witness reserve)
      (repr : PhysicalValueRel witness resultKind physical value) :
      ControlRefines fn labels resultKind final witness reserve (.returned value) (.Return store [physical])
  | transfer {id env depth store locals}
      (label : FirTalos.findLabel? labels id = some depth)
      (state : ExecutionState unifiedProvider final store witness reserve)
      (frame : LocalFrame fn witness env locals) :
      ControlRefines fn labels resultKind final witness reserve (.transfer id env) (.Break depth store locals)

/-- A finite Wasm execution with an exact source outcome, usable by a caller or an enclosing block. -/
def BodyRun (wasm : Wasm.Module) (hosts : ResolvedHosts) (fn : Fir.Wasm.Function) (labels : FirTalos.LabelContext)
    (resultKind : AbiKind) (code : Wasm.Program) (store : Wasm.Store Host) (locals : Wasm.Locals)
    (witness : RefinementWitness) (final : RuntimeState) (outcome : UnifiedOutcome) (reserve : Nat) : Prop :=
  ∃ next control, witness.Extends next ∧ ControlRefines fn labels resultKind final next reserve outcome control ∧
    Wasm.wp wasm code (· = control) store locals hosts.env

theorem BodyRun.pass {wasm hosts fn labels result code store locals witness final outcome reserve id}
    (entry : BodyRun wasm hosts fn (some id :: labels) result code store locals witness final outcome reserve)
    (outward : ∀ dest, outcome ≠ .transfer id dest) (rest : Wasm.Program) :
    BodyRun wasm hosts fn labels result (.block 0 0 code :: rest) store locals witness final outcome reserve := by
  obtain ⟨next, control, growth, related, run⟩ := entry
  cases related with
  | returned state repr =>
    refine ⟨next, _, growth, .returned state repr, Wasm.wp_block_cons ?_⟩
    exact Wasm.wp.conseq (by rintro _ rfl; rfl) run
  | @transfer other env index after ls label state frame =>
    have distinct : id.name ≠ other.name := by
      intro eq
      have same : id = other := by cases id; cases other; simp_all
      exact outward env (by rw [same])
    cases depth : FirTalos.findLabel? labels other with
    | none => simp [FirTalos.findLabel?, distinct, depth] at label
    | some n =>
      have eq : index = n+1 := by simpa [FirTalos.findLabel?, distinct, depth] using label.symm
      subst index
      refine ⟨next, _, growth, .transfer depth state frame, Wasm.wp_block_cons ?_⟩
      exact Wasm.wp.conseq (by rintro _ rfl; rfl) run

theorem BodyRun.catchTransfer {wasm hosts fn labels result code store locals witness middle destination reserve
    final outcome id rest bytes}
    (empty : locals.values = [])
    (entry : BodyRun wasm hosts fn (some id :: labels) result code store locals witness middle
      (.transfer id destination) (bytes + reserve))
    (body : ∀ {next after ls}, ExecutionState unifiedProvider middle after next (bytes + reserve) →
      LocalFrame fn next destination ls →
      BodyRun wasm hosts fn labels result rest after ls next final outcome reserve) :
    BodyRun wasm hosts fn labels result (.block 0 0 code :: rest) store locals witness final outcome reserve := by
  obtain ⟨next, control, growth, related, run⟩ := entry
  cases related with
  | transfer label state frame =>
    have zero := label.symm
    simp [FirTalos.findLabel?] at zero
    subst_vars
    obtain ⟨last, out, grows, post, ran⟩ := body state frame
    refine ⟨last, out, growth.trans grows, post, Wasm.wp_block_cons ?_⟩
    apply Wasm.wp.conseq _ run
    rintro _ rfl
    simp only [List.take_zero, List.drop_zero, empty, List.nil_append]
    rw [← frame.empty]
    exact ran

theorem BodyRun.returnLocal {wasm hosts fn labels kind ctx symbolic id body store locals witness runtime
    reserve env value scope}
    (state : ExecutionState unifiedProvider runtime store witness reserve) (frame : LocalFrame fn witness env locals)
    (found : lookup env id = some value)
    (checked : checkUnifiedCode program scope joins kind (.return id) = true)
    (align : ConcreteStructuredValidationLocalsAgree ctx scope) (layout : LocalLayoutAligned ctx fn)
    (adapted : CodeAdapted ctx symbolic fn labels (.return id) body) (suffix : Wasm.Program) :
    BodyRun wasm hosts fn labels kind (body ++ suffix) store locals witness runtime (.returned value) reserve := by
  rw [checkUnifiedCode] at checked
  cases lookup : findLocalKind? scope id with
  | none => simp [lookup] at checked
  | some actual =>
    have fits : actual.refines kind = true := by simpa [lookup] using checked
    obtain ⟨raw, slot, localEq, index, atSlot, rfl⟩ := CodeAdapted.return_eq layout adapted
    obtain rfl := Prod.mk.inj (Except.ok.inj (localEq.symm.trans (align lookup))) |>.2
    obtain ⟨v, read, rel⟩ := frame.read found index atSlot
    refine ⟨witness, _, .refl _, .returned state (rel.ofRefines fits), ?_⟩
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, read, Wasm.wp_ret_cons, frame.empty]

open private FirBlueprint.Targets.ScalarFragment.scalarObjectOperand from FirBlueprint.Targets.ScalarFragmentUniversalPreservation

private theorem LocalFrame.rcOperand {fn w env ls id v i k}
    (frame : LocalFrame fn w env ls) (source : lookup env id = some v)
    (slot : FirTalos.findFVar? (functionBindings fn) id = some i)
    (kind : (functionBindings fn)[i]?.map Prod.snd = some k) (object : k.isObjectLike = true) :
    ∃ word, ls.get i = some (physicalOfLane (.word32 word)) ∧ ValueRel w .tobject (.word32 word) v := by
  obtain ⟨p, read, repr⟩ := frame.read source slot kind
  have fits : k.refines .tobject = true := by cases k <;> first | rfl | contradiction
  obtain ⟨word, rfl, rel⟩ := FirBlueprint.Targets.ScalarFragment.scalarObjectOperand (repr.toTObject fits)
  exact ⟨word, read, rel⟩

/-- An adapted ownership operation runs its checked import and resumes the remaining
instructions with the same locals and the post-operation source runtime. -/
theorem BodyRun.increment {ctx symbolic fn labels id amount tail body store locals witness runtime middle
    reserve env value scope kind result target hosts suffix final outcome}
    (adapted : CodeAdapted ctx symbolic fn labels (.inc id amount true false tail) body)
    (layout : LocalLayoutAligned ctx fn) (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (read : findLocalKind? scope id = some kind) (object : kind.isObjectLike = true)
    (calls : ConcreteRuntimeCallsAligned symbolic target hosts) (satisfied : hosts.env.Satisfies target.wasmModule hosts.spec)
    (state : ExecutionState unifiedProvider runtime store witness reserve) (frame : LocalFrame fn witness env locals)
    (found : lookup env id = some value) (source : incValue runtime value amount true = .ok middle)
    (headroom : ∀ location cell, value = .object (.heap location) →
      findCell? runtime.heap location = some cell → cell.rc + amount < UInt32.size)
    (next : ∀ {rest after}, CodeAdapted ctx symbolic fn labels tail rest →
      ExecutionState unifiedProvider middle after witness reserve →
      BodyRun target.wasmModule hosts fn labels result (rest ++ suffix) after locals witness final outcome remaining) :
    BodyRun target.wasmModule hosts fn labels result (body ++ suffix) store locals witness final outcome remaining := by
  obtain ⟨i, index, rest, slot, kindAt, called, compiled, rfl⟩ := CodeAdapted.inc_eq layout (align read) adapted
  obtain ⟨word, loaded, repr⟩ := frame.rcOperand found slot kindAt object
  obtain ⟨after, invoked, post⟩ := state.increment repr source headroom
  obtain ⟨imp, imported, hi, contract, params, count⟩ := calls called
  obtain ⟨last, control, growth, finalState, ran⟩ := next compiled post
  refine ⟨last, control, growth, finalState, ?_⟩
  exact FirTalos.Concrete.wp_effect_localGets (indices := [i]) (physicalArgs := [physicalOfLane (.word32 word)])
    (tail := locals.values) (.cons loaded .nil) imported satisfied hi contract params count invoked ran

theorem BodyRun.decrement {ctx symbolic fn labels id amount fields tail body store locals witness runtime middle
    reserve env value scope kind result target hosts suffix final outcome}
    (adapted : CodeAdapted ctx symbolic fn labels (.dec id amount true false fields tail) body)
    (layout : LocalLayoutAligned ctx fn) (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (read : findLocalKind? scope id = some kind) (object : kind.isObjectLike = true)
    (calls : ConcreteRuntimeCallsAligned symbolic target hosts) (satisfied : hosts.env.Satisfies target.wasmModule hosts.spec)
    (state : ExecutionState unifiedProvider runtime store witness reserve) (frame : LocalFrame fn witness env locals)
    (found : lookup env id = some value) (source : decValue runtime value amount true = .ok middle)
    (next : ∀ {rest after}, CodeAdapted ctx symbolic fn labels tail rest →
      ExecutionState unifiedProvider middle after witness reserve →
      BodyRun target.wasmModule hosts fn labels result (rest ++ suffix) after locals witness final outcome remaining) :
    BodyRun target.wasmModule hosts fn labels result (body ++ suffix) store locals witness final outcome remaining := by
  obtain ⟨i, index, rest, slot, kindAt, called, compiled, rfl⟩ := CodeAdapted.dec_eq layout (align read) adapted
  obtain ⟨word, loaded, repr⟩ := frame.rcOperand found slot kindAt object
  obtain ⟨after, invoked, post⟩ := state.decrement (fields := fields) repr source
  obtain ⟨imp, imported, hi, contract, params, count⟩ := calls called
  obtain ⟨last, control, growth, finalState, ran⟩ := next compiled post
  refine ⟨last, control, growth, finalState, ?_⟩
  exact FirTalos.Concrete.wp_effect_localGets (indices := [i]) (physicalArgs := [physicalOfLane (.word32 word)])
    (tail := locals.values) (.cons loaded .nil) imported satisfied hi contract params count invoked ran

/-- A mixed-scalar derivation embeds with its original allocation charge.
Function calls reset the join environment as in unified source execution. -/
theorem ofScalarExecution {program : ImpureProgram} {runtime final : RuntimeState}
    {env : Env} {body : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (run : FirBlueprint.Targets.ScalarFragment.ScalarExecutionBudget program runtime env body final value bytes) :
    UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes := by
  induction run with
  | ret found => exact .ret found
  | lit eq _ ih => exact .letBind (.lit eq) ih
  | ctor eq operands allocated _ ih => exact .letBind (.ctor eq operands allocated) ih
  | box eq found boxed _ ih => exact .letBind (.box eq found boxed) ih
  | proj eq found projected _ ih => simpa using UnifiedExecutionBudget.letBind (.proj eq found projected) ih
  | unbox eq found got compatible _ ih =>
    simpa using UnifiedExecutionBudget.letBind (.unbox eq found got compatible) ih
  | caseOf chosen _ ih => exact .cases chosen ih
  | @call env args values name code calleeEnv runtime middle operand calleeBytes tail final value bytes binder target
      head operands found codeEq bound _ _ calleeIH tailIH =>
    have same : target.name = name := eq_of_beq (Array.find?_some (p := fun d : LCNF.Decl .impure => d.name == name) found)
    subst name
    exact .call head operands found codeEq bound calleeIH tailIH

end FirBlueprint.Targets.UnifiedFragment
