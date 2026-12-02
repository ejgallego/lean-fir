import Mathlib.Data.Nat.Factorial.Basic
import FirBlueprint.Targets.UnifiedFragmentShowcaseAcceptance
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

namespace Examples

open LCNF.ImpureType (tobject uint8)
open private factorialStep decideFactorial factorialDecl natImport showcaseDecl finish someInfo
  from FirBlueprint.Targets.UnifiedFragmentAcceptance
open private evalOne evalTwo codeOf from FirBlueprint.Targets.CoreFragmentPreservation
open FirBlueprint.Targets.NatFragment (literalNatArgument)

private abbrev flag (n : Nat) : UInt8 := if n = 0 then 1 else 0
private abbrev comparisonRuntime (runtime : RuntimeState) (input : Value) (n : Nat) :=
  semanticExternalRuntimeAfter
    (natRequest (natImport ``Nat.decEq uint8) input (.object (.tagged 0))) runtime
    (semanticScalarExternalResponse runtime (.uint8 (flag n)))

private abbrev decisionEnv (input : Value) (n : Nat) : Env :=
  [(⟨`isZero⟩, .scalar (.uint8 (flag n))), (⟨`condition⟩, .scalar (.uint8 (flag n))),
   (⟨`one⟩, .object (.tagged 1)), (⟨`zero⟩, .object (.tagged 0)), (⟨`n⟩, input)]

private theorem factorialPrefix {runtime final : RuntimeState} {input value : Value} {n bytes : Nat}
    (arg : NatArgument runtime input n)
    (branch : UnifiedExecutionBudget showcaseProgram [] (comparisonRuntime runtime input n)
      (decisionEnv input n) decideFactorial.value final (.returned value) bytes) :
    UnifiedExecutionBudget showcaseProgram [] runtime [(⟨`n⟩, input)] (codeOf factorialDecl)
      final (.returned value) bytes := by
  suffices UnifiedExecutionBudget showcaseProgram [] runtime [(⟨`n⟩, input)] (codeOf factorialDecl)
      final (.returned value) (0 + (0 + (0 + (0 + bytes)))) by simpa using this
  refine .letBind (headBytes := 0) (.lit (lit := .nat 0) rfl) ?_
  refine .letBind (headBytes := 0) (.lit (lit := .nat 1) rfl) ?_
  refine .letBind (headBytes := 0) (.natExternal (op := .eq) (target := natImport ``Nat.decEq uint8)
    rfl (evalTwo rfl rfl) rfl rfl rfl arg (.tagged 0)) ?_
  exact .catch (.jump rfl (evalOne rfl) rfl) branch

/-- Each recursive call allocates the predecessor and the product according to
their concrete natural representations. Literals 0 and 1 and the test are free. -/
def factorialAllocationBytes : Nat → Nat
  | 0 => 0
  | n + 1 => naturalAllocationBytes n + (factorialAllocationBytes n +
      naturalAllocationBytes (n + 1).factorial)

private abbrev Fresh (runtime : RuntimeState) :=
  ∀ location cell, findCell? runtime.heap location = some cell → location < runtime.nextLocation

private abbrev Retains (before after : RuntimeState) :=
  ∀ location cell, findCell? before.heap location = some cell → findCell? after.heap location = some cell

private theorem retainedArgument {before after : RuntimeState} {value : Value} {n : Nat}
    (keep : Retains before after) (arg : NatArgument before value n) : NatArgument after value n := by
  cases arg with
  | tagged p => exact .tagged p
  | heap loc cell n live obj =>
    refine .heap loc cell n ?_ obj
    cases found : findCell? before.heap loc with
    | none => simp [getLiveCell, found] at live
    | some row => simpa only [getLiveCell, keep _ _ found] using
        (show (if row.live then Except.ok row else Except.error (RuntimeFault.deadObject loc)) = .ok cell
          from by simpa [getLiveCell, found] using live)

private theorem literalHeap {runtime : RuntimeState} (fresh : Fresh runtime) (n : Nat) :
    Fresh (literal runtime (.nat n)).1 ∧ Retains runtime (literal runtime (.nat n)).1 := by
  by_cases small : n ≤ maxTaggedPayload
  · exact ⟨by simpa [literal, small] using fresh, by simp [Retains, literal, small]⟩
  · constructor
    · intro loc cell found
      by_cases named : runtime.nextLocation = loc
      · simp [literal, small, alloc, named]
      · have old : findCell? runtime.heap loc = some cell := by
          simpa [literal, small, alloc, findCell?, named] using found
        simpa [literal, small, alloc] using Nat.lt_succ_of_lt (fresh _ _ old)
    · intro loc cell found
      have ne := Nat.ne_of_gt (fresh _ _ found)
      simp [literal, small, alloc, findCell?, ne, found]

private theorem factorialDerivation (n : Nat) {runtime : RuntimeState} {input : Value}
    (fresh : Fresh runtime) (arg : NatArgument runtime input n) :
    ∃ final value, UnifiedExecutionBudget showcaseProgram [] runtime [(⟨`n⟩, input)]
        (codeOf factorialDecl) final (.returned value) (factorialAllocationBytes n) ∧
      NatArgument final value n.factorial ∧
      (n.factorial ≤ maxTaggedPayload → value = .object (.tagged (UInt64.ofNat n.factorial))) ∧
      Fresh final ∧ Retains runtime final ∧
      (n.factorial ≤ maxTaggedPayload → final.heap = runtime.heap) := by
  induction n generalizing runtime input with
  | zero =>
    exact ⟨comparisonRuntime runtime input 0, .object (.tagged 1), factorialPrefix arg
      (.cases ⟨_, 1, rfl, rfl, rfl⟩ (.ret rfl)), .tagged 1, fun _ => rfl,
      fresh, (fun _ _ h => h), fun _ => rfl⟩
  | succ n ih =>
    let compared := comparisonRuntime runtime input (n + 1)
    let pred := literal compared (.nat n)
    let beforeCall := semanticExternalRuntimeAfter
      (natRequest (natImport ``Nat.sub tobject) input (.object (.tagged 1))) compared
      (semanticNaturalExternalResponse compared n)
    have hf := literalHeap (runtime := compared) fresh n
    have predArg : NatArgument beforeCall pred.2 n :=
      FirBlueprint.Targets.NatFragment.NatArgument.transportHeap (literalNatArgument compared n) rfl
    obtain ⟨middle, recur, recursive, recurArg, _, freshMiddle, keep, sameHeap⟩ :=
      ih (runtime := beforeCall) hf.1 predArg
    have keepInput : Retains runtime middle := fun loc cell old => keep loc cell (hf.2 loc cell old)
    let answer := literal middle (.nat (n + 1).factorial)
    let final := semanticExternalRuntimeAfter (natRequest (natImport ``Nat.mul tobject) input recur)
      middle (semanticNaturalExternalResponse middle (n + 1).factorial)
    have last := literalHeap freshMiddle (n + 1).factorial
    refine ⟨final, answer.2, factorialPrefix arg ?_, ?_, ?_, last.1,
      (fun loc cell old => last.2 loc cell (keepInput loc cell old)), ?_⟩
    · refine .cases (arm := factorialStep) ⟨_, 0, rfl, rfl, rfl⟩ ?_
      refine .letBind (headBytes := naturalAllocationBytes n)
        (.natExternal (op := .sub) (target := natImport ``Nat.sub tobject) rfl
          (evalTwo rfl rfl) rfl rfl rfl (FirBlueprint.Targets.NatFragment.NatArgument.transportHeap (after := compared) arg rfl) (.tagged 1)) ?_
      refine .call (target := factorialDecl) rfl (evalOne rfl) rfl rfl rfl recursive ?_
      exact .letBind (.natExternal (op := .mul) (target := natImport ``Nat.mul tobject) rfl
        (evalTwo rfl rfl) rfl rfl rfl (retainedArgument keepInput arg) recurArg) (.ret rfl)
    · exact FirBlueprint.Targets.NatFragment.NatArgument.transportHeap (literalNatArgument _ _) rfl
    · intro small
      simp [answer, literal, small]
    · intro small
      have midSmall := Nat.le_trans (Nat.factorial_le (Nat.le_succ n)) small
      have predSmall := Nat.le_trans (Nat.self_le_factorial n) midSmall
      change (literal middle (.nat (n + 1).factorial)).1.heap = runtime.heap
      simp only [literal, small, ite_true]
      rw [sameHeap midSmall]
      change (literal compared (.nat n)).1.heap = runtime.heap
      simp only [literal, predSmall, ite_true]
      rfl

/-- Every natural input has a finite source derivation for the recursive
showcase export, with the exact charge and mathematical factorial result. -/
theorem factorialSourceExecution (n : Nat) {runtime : RuntimeState} {input : Value}
    (fresh : ∀ location cell, findCell? runtime.heap location = some cell → location < runtime.nextLocation)
    (arg : NatArgument runtime input n) :
    ∃ (decl : LCNF.Decl .impure) (body : LCNF.Code .impure) (env : Env) (final : RuntimeState) (value : Value),
      showcaseProgram.findDecl? factorialName = some decl ∧ decl.value = .code body ∧
      bindParams decl.params #[input] = .ok env ∧
      UnifiedExecutionBudget showcaseProgram [] runtime env body final (.returned value)
        (factorialAllocationBytes n) ∧ NatArgument final value n.factorial ∧
      (n.factorial ≤ maxTaggedPayload → value = .object (.tagged (UInt64.ofNat n.factorial))) := by
  obtain ⟨final, value, run, natural, small, _, _⟩ := factorialDerivation n fresh arg
  exact ⟨factorialDecl, codeOf factorialDecl, _, final, value, rfl, rfl, rfl, run, natural, small⟩

/-- Even the final multiplication alone can exceed the entire Wasm32 heap.
A concrete factorial theorem for arbitrary inputs needs a capacity premise. -/
theorem factorialExceedsWasm32 (n : Nat) (large : 8 * wordModulus ≤ n)
    (heap : MemoryState) : ¬ heap.AddressSpaceBudget (naturalAllocationBytes (n + 1).factorial) := by
  intro fits
  set value := (n + 1).factorial with hv
  have lower : 2 ^ n ≤ value := by
    simpa [hv, Nat.add_comm] using (Nat.factorial_mul_pow_le_factorial (m := 1) (n := n))
  have exp : 64 ≤ n := by change 8 * 4294967296 ≤ n at large; omega
  have big : maxTaggedPayload < value :=
    calc maxTaggedPayload < 2 ^ 64 := by decide
         _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) exp
         _ ≤ value := lower
  have upper := naturalLimbsValue_lt_pow_length (naturalLimbs value)
  rw [naturalLimbs_value, show UInt64.size = 2 ^ 64 by rfl, ← Nat.pow_mul] at upper
  have lengthBound : n < 64 * (naturalLimbs value).length :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt lower upper)
  have size := fits.endWithinAddressSpace
  simp only [naturalAllocationBytes, Nat.not_le.mpr big, ite_false] at size
  have aligned := align8_ge (headerBytes + target.semanticSlotBytes * (naturalLimbs value).length)
  change 32 + 8 * (naturalLimbs value).length ≤ _ at aligned
  omega

open FirBlueprint.Targets.ScalarFragment.Examples (roundTripProgram roundTripEntry roundTripRuntime)
open private roundTripBudget from FirBlueprint.Targets.ScalarFragmentUniversalPreservation
open private roundTripBody roundTripDecl from FirBlueprint.Targets.ScalarFragmentLowering

set_option maxRecDepth 8192 in
theorem uint64BoxRoundTripAdmitted : UnifiedProgram roundTripProgram roundTripEntry := by
  apply (checkUnifiedProgram_iff _ _).mp
  cbv

/-- All input words follow the same box, constructor, function call, projection,
and unbox path, including values above the signed 64-bit range. -/
theorem uint64BoxRoundTripSourceExecution (x : UInt64) :
    ∃ (decl : LCNF.Decl .impure) (body : LCNF.Code .impure),
      roundTripProgram.findDecl? roundTripEntry = some decl ∧ decl.value = .code body ∧
      UnifiedExecutionBudget roundTripProgram [] {} [(⟨`input⟩, .scalar (.uint64 x))] body
        (roundTripRuntime x) (.returned (.scalar (.uint64 x)))
        (boxScalarAllocationBytes + constructorAllocationBytes FirBlueprint.Targets.ScalarFragment.Examples.someInfo) :=
  ⟨roundTripDecl, roundTripBody, rfl, rfl, ofScalarExecution (roundTripBudget x)⟩

/-- The box round trip executes with the unified natural provider installed.
Its source and target agree on the returned word and the final heap for
every UInt64 input. -/
theorem uint64BoxRoundTripUnifiedPreservation (x : UInt64) :
    let symbolic := FirBlueprint.Targets.ScalarFragment.Examples.roundTripSymbolic
    let target := FirBlueprint.Targets.ScalarFragment.Examples.roundTripTarget
    let hosts := FirBlueprint.Targets.ScalarFragment.Examples.roundTripHosts
    ConcreteExportTerminatesWith hosts.env target.wasmModule roundTripEntry.toString
      (initialStore symbolic target.wasmModule natProvider) [.i64 x]
      (RefinedReturnPost (roundTripRuntime x) (.scalar (.uint64 x)) .uint64 []) := by
  obtain ⟨symbolic, target, hosts, lowered, _, adapted, resolved, preserves⟩ :=
    FirBlueprint.Targets.ScalarFragment.wellTypedScalarUniversalPreservation
      FirBlueprint.Targets.ScalarFragment.Examples.uint64BoxRoundTripWellTyped
  obtain ⟨compiled, _, accepted, linked⟩ :=
    FirBlueprint.Targets.ScalarFragment.Examples.roundTripCompilerAcceptance
  obtain rfl := Except.ok.inj (compiled.symm.trans lowered)
  obtain rfl := Except.ok.inj (accepted.symm.trans adapted)
  obtain rfl := Except.ok.inj (linked.symm.trans resolved)
  exact preserves (witness := initialWitness #[] #[])
    (ConcreteRuntimeRel.moduleInitial #[] #[] []) (by simp [FirBlueprint.Targets.CoreFragment.AllObjectFields])
    rfl (by constructor <;> decide +kernel) (decl := roundTripDecl) rfl rfl
    (scope := [(`input, .uint64)]) rfl (result := .uint64) rfl rfl
    (.cons (.word64 .uint64) .nil) (roundTripBudget x)

/-- The combined example executes both decrements after the recursive factorial
call. Its only charged allocations are the UInt64 box and the Option cell. -/
theorem crossFeatureShowcaseSourceExecution (x : UInt64) :
    ∃ (decl : LCNF.Decl .impure) (body : LCNF.Code .impure) (env : Env) (final : RuntimeState),
      showcaseProgram.findDecl? showcaseName = some decl ∧ decl.value = .code body ∧
      bindParams decl.params #[.scalar (.uint64 x), .object (.tagged 5)] = .ok env ∧
      UnifiedExecutionBudget showcaseProgram [] {} env body final (.returned (.scalar (.uint64 x)))
        (boxScalarAllocationBytes + constructorAllocationBytes someInfo) := by
  let before := roundTripRuntime x
  have fresh : Fresh before := by
    intro loc cell found
    change loc < 2
    cases loc with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k => contradiction
  obtain ⟨middle, value, recursive, _, immediate, _, _, heap⟩ :=
    factorialDerivation 5 fresh (.tagged 5)
  have fits : (5 : Nat).factorial ≤ maxTaggedPayload := by decide
  have returned : value = .object (.tagged 120) := immediate fits
  subst value
  have heapEq := heap fits
  obtain ⟨final, dec⟩ : ∃ final, decValue middle (.object (.heap 1)) 1 true = .ok final := by
    cases middle
    subst_vars
    exact ⟨_, rfl⟩
  let env : Env := [(⟨`inputNat⟩, .object (.tagged 5)), (⟨`inputWord⟩, .scalar (.uint64 x))]
  refine ⟨showcaseDecl, codeOf showcaseDecl, env, final, rfl, rfl, rfl, ?_⟩
  refine .letBind (headBytes := boxScalarAllocationBytes)
    (.box (middle := semanticBoxResult {} (.uint64 x)) (value := .object (.heap 0)) rfl rfl rfl) ?_
  refine .letBind (tailBytes := 0)
    (.ctor (info := someInfo) (middle := before) (value := .object (.heap 1)) rfl (evalOne rfl) rfl) ?_
  let destination : Env := [(⟨`result⟩, .scalar (.uint64 x)), (⟨`unboxed⟩, .scalar (.uint64 x)),
    (⟨`field⟩, .object (.heap 0)), (⟨`option⟩, .object (.heap 1)), (⟨`box⟩, .object (.heap 0))] ++ env
  refine UnifiedExecutionBudget.catch (middle := before) (destination := destination)
    (entryBytes := 0) (bodyBytes := 0) (.cases ⟨_, 1, rfl, rfl, rfl⟩ ?_) ?_
  · refine .letBind (tailBytes := 0) (.proj (value := .object (.heap 0)) rfl rfl rfl) ?_
    refine .letBind (tailBytes := 0) (.unbox (value := .scalar (.uint64 x)) rfl rfl rfl ?_)
      (.jump rfl (evalOne rfl) rfl)
    intro kind type
    have same : kind = .uint64 := by
      cases kind <;> first | rfl | exact absurd (congrArg Expr.constName! type) (by decide +kernel)
    subst kind
    exact .heap _ (.uint64 x) rfl rfl rfl rfl
  · exact .call (target := factorialDecl) (tailBytes := 0) rfl (evalOne rfl) rfl rfl rfl
      recursive (.dec rfl rfl (.dec rfl dec (.ret rfl)))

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
