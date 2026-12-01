import FirBlueprint.Targets.NatFragmentLowering
import FirBlueprint.Targets.NatAddPreservation

/-! Source transitions and the concrete allocation budget for the Nat fragment. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open private validationExternals from Fir.Validation.LCNF
open private naturalLiteral_domain from FirBlueprint.Targets.NatAdd
open private binaryNaturalRequestRelated from FirBlueprint.Targets.NatAddPreservation

namespace FirBlueprint.Targets.NatFragment

set_option maxRecDepth 4096

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}

/-- Mathematical meanings of the live source binders. -/
def bindNatural (values : Name → Nat) (id : FVarId) (natural : Nat) : Name → Nat :=
  fun name => if name = id.name then natural else values name

/-- Total allocation charge for a straight-line body, including every literal
and addition even when its result is dead. The scope judgement ensures that
every operand consulted by this computation has been assigned a meaning. -/
def allocationBytes (values : Name → Nat) : LCNF.Code .impure → Nat
  | .let decl tail =>
      match decl.value with
      | .lit (.nat natural) =>
        naturalAllocationBytes natural + allocationBytes (bindNatural values decl.fvarId natural) tail
      | .fap _ args =>
        match args.toList with
        | [.fvar left, .fvar right] =>
          let natural := values left.name + values right.name
          naturalAllocationBytes natural + allocationBytes (bindNatural values decl.fvarId natural) tail
        | _ => 0
      | _ => 0
  | _ => 0

def inputNaturals (leftId rightId : FVarId) (left right : Nat) : Name → Nat :=
  bindNatural (bindNatural (fun _ => 0) leftId left) rightId right

/-- Sufficient entry headroom computed from the actual named body's
mathematical Nat inputs. This charge uses the production allocator's byte
costs, including its immediate and promoted representations. -/
def namedAllocationBytes (program : Fir.LeanIR.ImpureProgram) (entry : Name)
    (left right : Nat) : Nat :=
  match program.findDecl? entry with
  | some decl =>
      match decl.params.toList, decl.value with
      | [a, b], .code body => allocationBytes (inputNaturals a.fvarId b.fvarId left right) body
      | _, _ => 0
  | none => 0

theorem EntryProfile.allocationBytes_eq (profile : EntryProfile program entryName) (left right : Nat) :
    namedAllocationBytes program entryName left right =
      allocationBytes (inputNaturals profile.left.fvarId profile.right.fvarId left right) profile.code := by
  simp [namedAllocationBytes, profile.findEntry, profile.entryParams, profile.entryCode]

def bodyState (program : Fir.LeanIR.ImpureProgram) (runtime : RuntimeState) (env : Env)
    (code : LCNF.Code .impure) : MachineState :=
  { program, runtime, env, control := .code code }

theorem enteredBody (profile : EntryProfile program entryName)
    (runtime : RuntimeState) (left right : Value) :
    executeStep validationExternals (initialState program entryName #[left, right] runtime) =
      .next (bodyState program runtime
        (bind (bind [] profile.left.fvarId left) profile.right.fvarId right) profile.code) := by
  simp [executeStep, initialState, coreStep, invokeDecl, profile.findEntry, profile.entryParams,
    profile.entryCode, bindParams, bodyState]

theorem literalBodyStep {runtime : RuntimeState} {env : Env}
    {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure} {natural : Nat}
    (value : decl.value = .lit (.nat natural)) :
    let result := literal runtime (.nat natural)
    executeStep validationExternals (bodyState program runtime env (.let decl tail)) =
      .next (bodyState program result.1 (bind env decl.fvarId result.2) tail) := by
  simp [executeStep, coreStep, bodyState, evalLetValue, value, pure, Except.pure]

abbrev additionRequest (left right : Value) : ExternalRequest :=
  natAddExternalOperation.request #[left, right]

abbrev additionRuntime (runtime : RuntimeState) (left right : Value) (sum : Nat) :=
  semanticExternalRuntimeAfter (additionRequest left right) runtime
    (semanticNaturalExternalResponse runtime sum)

theorem prependStep {before after : MachineState} {observation : Observation}
    (step : executeStep validationExternals before = .next after)
    (evaluated : ExecEvaluates validationExternals after observation) :
    ExecEvaluates validationExternals before observation := by
  obtain ⟨count, final, steps, done⟩ := evaluated
  exact ⟨count + 1, final, .step step steps, done⟩

theorem additionBodySteps (profile : EntryProfile program entryName)
    {runtime : RuntimeState} {env : Env}
    {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure} {left right : FVarId}
    {leftValue rightValue : Value} {leftNat rightNat : Nat} {observation : Observation}
    (value : decl.value = .fap ``Nat.add #[.fvar left, .fvar right])
    (lookupLeft : lookup env left = some leftValue) (lookupRight : lookup env right = some rightValue)
    (leftArg : NatArgument runtime leftValue leftNat)
    (rightArg : NatArgument runtime rightValue rightNat)
    (continued : ExecEvaluates validationExternals
      (bodyState program (additionRuntime runtime leftValue rightValue (leftNat + rightNat))
        (bind env decl.fvarId (literal runtime (.nat (leftNat + rightNat))).2) tail) observation) :
    ExecEvaluates validationExternals (bodyState program runtime env (.let decl tail)) observation := by
  let before := bodyState program runtime env (.let decl tail)
  let staged := { pushBindFrame before decl tail with
    control := .invokeName ``Nat.add #[leftValue, rightValue] }
  let externalEnv := bind (bind [] profile.externalLeft.fvarId leftValue)
    profile.externalRight.fvarId rightValue
  let waiting := { staged with env := externalEnv }
  let request := additionRequest leftValue rightValue
  let response := semanticNaturalExternalResponse runtime (leftNat + rightNat)
  have arguments : evalArgs env #[.fvar left, .fvar right] = .ok #[leftValue, rightValue] := by
    simp [evalArgs, Array.mapM_eq_mapM_toList, List.mapM, List.mapM.loop, evalArg, lookupLeft, lookupRight,
      Bind.bind, Except.bind, pure, Except.pure]
  have staging : executeStep validationExternals before = .next staged := by
    simp [before, staged, bodyState, executeStep, coreStep, evalLetValue, value, arguments,
      Bind.bind, Except.bind, pure, Except.pure]
  have invoking : coreStep staged = .external request waiting := by
    simp [staged, waiting, externalEnv, before, request, bodyState, coreStep, invokeDecl, profile.findExternal,
      profile.externalParams, profile.externalValue, profile.externalType, profile.externalLeftType,
      profile.externalRightType, bindParams, pushBindFrame, natAddExternalOperation,
      ExternalOperation.request]
  have inputs : NatAddInputs request runtime leftNat rightNat :=
    ⟨rfl, leftValue, rightValue, rfl, leftArg, rightArg⟩
  have called : validationExternals.call request runtime = .ok response :=
    (validation_natAdd inputs).1
  have sameRuntime : waiting.runtime = runtime := rfl
  have calledWaiting : validationExternals.call request waiting.runtime = .ok response :=
    sameRuntime ▸ called
  have resuming : executeStep validationExternals staged = .next (resumeExternal request waiting response) := by
    simp only [executeStep, invoking, calledWaiting]
  have restored : executeStep validationExternals (resumeExternal request waiting response) =
      .next (bodyState program (additionRuntime runtime leftValue rightValue (leftNat + rightNat))
        (bind env decl.fvarId (literal runtime (.nat (leftNat + rightNat))).2) tail) := rfl
  exact prependStep staging (prependStep resuming (prependStep restored continued))

theorem returnBody {runtime : RuntimeState} {env : Env} {id : FVarId} {value : Value}
    (found : lookup env id = some value) :
    ExecEvaluates validationExternals (bodyState program runtime env (.return id))
      (ReturnedObservation runtime value) := by
  let final : MachineState := { program, runtime, env, control := .yielded value }
  have yielded : executeStep validationExternals (bodyState program runtime env (.return id)) =
      .next final := by simp [executeStep, coreStep, bodyState, lookupValue, found, final]
  exact ⟨1, final, .step yielded (.refl final), rfl⟩

theorem observationsEqual {before : MachineState} {first second : Observation}
    (a : ExecEvaluates validationExternals before first)
    (b : ExecEvaluates validationExternals before second) : first = second := by
  obtain ⟨_, finalA, stepsA, doneA⟩ := a
  obtain ⟨_, finalB, stepsB, doneB⟩ := b
  have same := ExecSteps.final_eq_of_done stepsA doneA stepsB doneB
  subst finalB
  exact ExecResult.done.inj (doneA.symm.trans doneB)

theorem literalNatArgument (runtime : RuntimeState) (natural : Nat) :
    NatArgument (literal runtime (.nat natural)).1 (literal runtime (.nat natural)).2 natural :=
  naturalLiteral_domain runtime natural

theorem NatArgument.transportHeap {before after : RuntimeState} {value : Value} {natural : Nat}
    (argument : NatArgument before value natural) (heap : after.heap = before.heap) :
    NatArgument after value natural := by
  cases argument with
  | tagged payload => exact .tagged payload
  | heap location cell n live obj =>
    exact .heap location cell _ (by simpa only [getLiveCell, heap] using live) obj

theorem NatArgument.afterLiteral {runtime : RuntimeState} {value : Value} {natural : Nat}
    (fresh : ∀ location cell, findCell? runtime.heap location = some cell → location < runtime.nextLocation)
    (argument : NatArgument runtime value natural) (allocated : Nat) :
    NatArgument (literal runtime (.nat allocated)).1 value natural := by
  cases argument with
  | tagged payload => exact .tagged payload
  | heap location cell n live obj =>
    apply NatArgument.heap location cell _ _ obj
    by_cases small : allocated ≤ maxTaggedPayload
    · simpa [literal, small] using live
    · cases found : findCell? runtime.heap location with
      | none => simp [getLiveCell, found] at live
      | some old =>
        have different := Nat.ne_of_gt (fresh location old found)
        simpa [literal, small, alloc, getLiveCell, findCell?, different, found] using
          (show (if old.live then Except.ok old else Except.error (RuntimeFault.deadObject location)) =
            .ok cell from by simpa [getLiveCell, found] using live)

/-- The concrete addition step retains the extended witness, the exact source
event, and the remaining budget for the next instruction. -/
theorem additionHostStep {runtime : RuntimeState} {initial : Wasm.Store Host}
    {witness : RefinementWitness} {leftValue rightValue : Value} {leftWord rightWord : Word32}
    {left right bytes : Nat}
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (installed : initial.host.externals = natAddProvider)
    (leftRelated : ValueRel witness .tobject (.word32 leftWord) leftValue)
    (rightRelated : ValueRel witness .tobject (.word32 rightWord) rightValue)
    (leftArg : NatArgument runtime leftValue left) (rightArg : NatArgument runtime rightValue right)
    (budget : initial.host.runtime.heap.AddressSpaceBudget bytes)
    (fits : naturalAllocationBytes (left + right) ≤ bytes) :
    ∃ final word nextWitness,
      witness.Extends nextWitness ∧
      (externalFn natAddExternalOperation .tobject).invoke initial
          [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)] =
        .Return [physicalOfLane (.word32 word)] final ∧
      ConcreteRuntimeRel final.host.runtime nextWitness (additionRuntime runtime leftValue rightValue (left + right)) ∧
      PhysicalValueRel nextWitness .tobject (physicalOfLane (.word32 word))
        (literal runtime (.nat (left + right))).2 ∧
      final.host.failure? = none ∧ final.host.externals = natAddProvider ∧
      final.host.runtime.heap.AddressSpaceBudget (bytes - naturalAllocationBytes (left + right)) := by
  have requestRelated := binaryNaturalRequestRelated natAddExternalOperation witness
    leftWord rightWord leftValue rightValue rfl rfl leftRelated rightRelated
  have inputs : NatAddInputs (additionRequest leftValue rightValue) runtime left right :=
    ⟨rfl, leftValue, rightValue, rfl, leftArg, rightArg⟩
  have handler : Contracts.NaturalImport.HandlerAt natAddProvider
      (concreteExternalRequest natAddExternalOperation .tobject
        #[.word32 leftWord, .word32 rightWord]) initial.host.runtime (left + right) :=
    natAddProvider_handlerAt related requestRelated rfl rfl inputs
  rw [← installed] at handler
  have decoded : decodePhysicalLanes 0 natAddExternalOperation.signature.params.toList
      [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)] =
      .ok [.word32 leftWord, .word32 rightWord] := by
    simp [natAddExternalOperation, decodePhysicalLanes, decodePhysicalLane, physicalOfLane,
      AbiKind.valueType, Word32.ofUInt32_ofNat_value, Bind.bind, Except.bind, pure, Except.pure]
  have semanticCalled : validationExternals.call
      (natAddExternalOperation.request #[leftValue, rightValue]) runtime =
      .ok (semanticNaturalExternalResponse runtime (left + right)) := (validation_natAdd inputs).1
  obtain ⟨heap, word, nextWitness, _, _, _, post, invocation, clear, remaining, _⟩ :=
    Contracts.NaturalImport.externalStep_of_budget natAddExternalOperation initial
      [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)]
      [.word32 leftWord, .word32 rightWord] #[leftValue, rightValue] witness runtime
      validationExternals (left + right) bytes decoded related requestRelated
      handler semanticCalled budget fits
  let final := replaceRuntime initial (initial.host.runtime.applyExternalResponse
    (concreteExternalRequest natAddExternalOperation .tobject
      #[.word32 leftWord, .word32 rightWord])
    (concreteNaturalExternalResponse initial.host.runtime heap word))
  refine ⟨final, word, nextWitness, post.witnessExtension, invocation, ?_,
    physicalOfLane_related post.value, clear, installed, remaining⟩
  exact post.runtime

end FirBlueprint.Targets.NatFragment
