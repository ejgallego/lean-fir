import FirBlueprint.Targets.UnifiedFragmentAcceptance
import FirBlueprint.Targets.NatAddProvider
import FirBlueprint.Targets.ScalarFragmentUniversalPreservation
import FirTalos.ConcreteCompilerCorrectness
import FirTalos.ConcreteSupportedExportCorrectness

/-! Exact per-path allocation and compatibility premises for unified
source execution. Join transfers and calls compose the same resource
judgment across every ABI lane. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets (NatArgument decodeNaturalLane decodeNaturalLane_refines)
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

namespace FirBlueprint.Targets.UnifiedFragment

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

private def natRequest (target : LCNF.Decl .impure) (left right : Value) : ExternalRequest :=
  { name := target.name, args := #[left, right], paramTypes := target.params.map (·.type),
    resultType := target.type }

/-- Allocation and semantic compatibility for a reached nonlocal-call value.
The source runtime is exact, including the trace at a natural import. -/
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

namespace Examples

private def runShowcase (entry : Name) (args : List Wasm.Value) : Option (List Wasm.Value) := do
  let compiled ← (checkUnifiedCompilation showcaseProgram).toOption
  let wasm := compiled.target.wasmModule
  let index ← wasm.findExport entry.toString
  let initial := initialStore compiled.symbolic wasm natProvider
  match Wasm.run 4096 wasm index initial args compiled.hosts.env with
  | .Success values final => if final.host.failure?.isNone then some values else none
  | _ => none

-- Factorial's input and result use the tagged i32 representation.
#guard runShowcase factorialName [.i32 11] == some [.i32 241]
-- Wasm's call takes its arguments in operand-stack order.
#guard runShowcase showcaseName [.i32 11, .i64 0xfedcba9876543210] ==
  some [.i64 0xfedcba9876543210]

end Examples

end FirBlueprint.Targets.UnifiedFragment
