import Fir.Compiler.LCNF.Reify
import FirBlueprint.Targets.NatAdd
import Fir.Wasm.WellFormed
import Lean.Elab.Command

/-!
# Actual parameterized Nat-add capture

The final impure artifact is captured from an ordinary binary source function,
then constructor-quoted and read back through the existing kernel-checked
reifier. This establishes structural capture provenance; it does not prove
correctness of Lean's compilation from the source function to final LCNF.
-/

open Lean Lean.Compiler Elab Command
open Fir.LeanIR.Impure

open private validationExternals from Fir.Validation.LCNF
open private naturalLiteral_domain from FirBlueprint.Targets.NatAdd

namespace FirBlueprint.Targets

/-- The source has two runtime natural arguments; neither operand is fixed. -/
def sourceNatAdd (left right : Nat) : Nat := left + right

local elab "capture_nat_add_program" id:ident : command => do
  let captured ← liftCoreM <| withoutModifyingEnv <|
    Fir.Compiler.Lcnf.compileEntry ``sourceNatAdd
  let fullName := `FirBlueprint.Targets ++ id.getId
  let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact fullName captured
  liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations
    fullName ``sourceNatAdd
    `FirBlueprint.Targets.natAddDeclaration
  liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations
    fullName ``Nat.add
    `FirBlueprint.Targets.natAddExternalDeclaration
  -- The generated definition's source is this capture invocation. Register
  -- its actual syntax range and identifier token for Blueprint source lookup.
  addDeclarationRangesFromSyntax fullName (← getRef) id

capture_nat_add_program natAddProgram

/-- Proof-only projections retain the generated binders. They are
noncomputable for the existing retained-projection codegen issue, as in the
UInt64 identity target; kernel reduction still checks all fields below. -/
noncomputable def natAddLeftParameter : LCNF.Param .impure :=
  natAddDeclaration.params[0]!

noncomputable def natAddRightParameter : LCNF.Param .impure :=
  natAddDeclaration.params[1]!

noncomputable def natAddExternalLeftParameter : LCNF.Param .impure :=
  natAddExternalDeclaration.params[0]!

noncomputable def natAddExternalRightParameter : LCNF.Param .impure :=
  natAddExternalDeclaration.params[1]!

noncomputable def natAddCall : LCNF.LetDecl .impure :=
  match natAddDeclaration.value with
  | .code (.let decl _) => decl
  | _ => default

/-- Exact closure and signatures of the checked capture. The source arguments
are mathematical naturals, while every retained impure signature uses `tobj`.
In particular, this theorem does not replace compiler classification by a
handwritten classifier. -/
theorem natAddCaptureSignatures :
    natAddProgram.decls = #[natAddDeclaration, natAddExternalDeclaration] ∧
    natAddDeclaration.name = ``sourceNatAdd ∧
    natAddExternalDeclaration.name = ``Nat.add ∧
    natAddDeclaration.params = #[natAddLeftParameter, natAddRightParameter] ∧
    natAddExternalDeclaration.params =
      #[natAddExternalLeftParameter, natAddExternalRightParameter] ∧
    natAddDeclaration.type = LCNF.ImpureType.tobject ∧
    natAddExternalDeclaration.type = LCNF.ImpureType.tobject ∧
    natAddLeftParameter.type = LCNF.ImpureType.tobject ∧
    natAddRightParameter.type = LCNF.ImpureType.tobject ∧
    natAddExternalLeftParameter.type = LCNF.ImpureType.tobject ∧
    natAddExternalRightParameter.type = LCNF.ImpureType.tobject := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Borrowing is inferred by the actual compiler from the ordinary source
definition. Neither the source nor the captured body was rewritten to obtain
it. Both declarations are safe, nonrecursive and monomorphic. -/
theorem natAddCaptureOwnership :
    natAddLeftParameter.borrow = true ∧
    natAddRightParameter.borrow = true ∧
    natAddExternalLeftParameter.borrow = true ∧
    natAddExternalRightParameter.borrow = true ∧
    natAddDeclaration.safe = true ∧
    natAddExternalDeclaration.safe = true ∧
    natAddDeclaration.recursive = false ∧
    natAddExternalDeclaration.recursive = false ∧
    natAddDeclaration.levelParams = [] ∧
    natAddExternalDeclaration.levelParams = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The complete body is one binary call and its return: there are no literal
bindings, increments, decrements, joins or hidden continuation instructions.
The external symbol and backend metadata are retained without abstraction. -/
theorem natAddCaptureBody :
    natAddDeclaration.value = .code (.let natAddCall (.return natAddCall.fvarId)) ∧
    natAddCall.value = .fap ``Nat.add
      #[.fvar natAddLeftParameter.fvarId, .fvar natAddRightParameter.fvarId] ∧
    natAddCall.type = LCNF.ImpureType.tobject ∧
    natAddExternalDeclaration.value =
      .extern { entries := [.standard `all "lean_nat_add"] } := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The captured source parameter binders are distinct, and the result binder
is fresh for both. No choice of arbitrary handwritten local names is needed. -/
theorem natAddCaptureDistinct :
    natAddRightParameter.fvarId.name ≠ natAddLeftParameter.fvarId.name ∧
    natAddCall.fvarId.name ≠ natAddLeftParameter.fvarId.name ∧
    natAddCall.fvarId.name ≠ natAddRightParameter.fvarId.name := by
  decide

/-- The actual retained binary call passes the production closure-flow
check. The external declaration and the source call/return body are checked
at their captured identities; no replacement program or classifier is used. -/
theorem natAddClosureFlow :
    Fir.Wasm.closureFlowSafeProgram natAddProgram = true := by
  simp [Fir.Wasm.closureFlowSafeProgram, natAddCaptureSignatures.1,
    natAddCaptureBody.1, natAddCaptureBody.2.2.2,
    Fir.Wasm.closureFlowSafeCode_let, natAddCaptureBody.2.1,
    Fir.Wasm.closureApplicationSafe]

/-- The same captured program passes the production reuse-capacity check.
Its call/return body creates no reuse token and performs no reset or reuse.
This is the static check consumed by supported-program admission. -/
theorem natAddReuseCapacity :
    Fir.Wasm.reuseCapacitySafeProgram natAddProgram = true := by
  simp [Fir.Wasm.reuseCapacitySafeProgram, natAddCaptureSignatures.1,
    natAddCaptureBody.1, natAddCaptureBody.2.2.2,
    Fir.Wasm.reuseCapacitySafeCode, Fir.Wasm.reuseCapacityLetFacts?,
    natAddCaptureBody.2.1]

/-- The actual external declaration cannot refine either natural operand
to a physical erased lane: production erasure checking rejects external
carriers directly, without entering its recursive forwarding traversal.
Its ABI classification is a separate production equation. -/
theorem natAddExternalParameterRetention :
    Fir.Wasm.erasedOnlyParameter natAddProgram natAddExternalDeclaration
      natAddExternalLeftParameter = false ∧
    Fir.Wasm.erasedOnlyParameter natAddProgram natAddExternalDeclaration
      natAddExternalRightParameter = false := by
  simp [Fir.Wasm.erasedOnlyParameter, natAddCaptureBody.2.2.2]

/-- Named entry binds both actual arguments and enters the retained body in
one internal step. It retains the entire runtime, with no cache frame for this
nonnullary entry. The theorem accepts arbitrary semantic values; natural-value
decoding and a concrete backend entry relation are separate obligations. -/
theorem natAddNamedEntryStep
    (externals : ExternalImpl) (runtime : RuntimeState) (left right : Value) :
    executeStep externals
      (initialState natAddProgram natAddDeclaration.name #[left, right] runtime) =
      .next {
        program := natAddProgram
        control := .code (.let natAddCall (.return natAddCall.fvarId))
        env := bind (bind [] natAddLeftParameter.fvarId left)
          natAddRightParameter.fvarId right
        runtime } := by
  rfl

/-- Once parameters have been bound, the actual captured call stages exactly
the two input values and saves its return continuation. This step has not yet
called the external handler. No successful-handler assumption is hidden in it. -/
theorem natAddCapturedCallStage
    (externals : ExternalImpl) (runtime : RuntimeState) (left right : Value) :
    let state : MachineState := {
      program := natAddProgram
      control := .code (.let natAddCall (.return natAddCall.fvarId))
      env := bind (bind [] natAddLeftParameter.fvarId left)
        natAddRightParameter.fvarId right
      runtime }
    executeStep externals state = .next
      { pushBindFrame state natAddCall (.return natAddCall.fvarId) with
        control := .invokeName ``Nat.add #[left, right] } := by
  dsimp only
  apply natAddSourceStage externals _ natAddCall (.return natAddCall.fvarId)
    #[.fvar natAddLeftParameter.fvarId, .fvar natAddRightParameter.fvarId]
    #[left, right] rfl natAddCaptureBody.2.1
  simp [evalArgs, evalArg, Fir.LeanIR.Impure.bind, lookup, natAddCaptureDistinct.1,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map]

/-- The canonical source literal representing the mathematical sum. -/
def natAddCapturedFinalValue (before : RuntimeState) (left right : Nat) : Value :=
  (literal before (.nat (left + right))).2

/-- The actual external resumption changes the canonical result heap/cursor
and appends exactly the Nat.add event, retaining globals and world. -/
def natAddCapturedFinalRuntime (before : RuntimeState) (leftValue rightValue : Value)
    (left right : Nat) : RuntimeState :=
  let response := FirTalos.Concrete.semanticNaturalExternalResponse before (left + right)
  { before with
    heap := response.heap
    nextLocation := response.nextLocation
    world := response.world
    trace := before.trace.push
      { name := ``Nat.add, args := #[leftValue, rightValue], result := response.value } }

/-- After the return, the caller's parameter bindings and fresh result binder
remain in its environment; the external parameter environment has been left. -/
noncomputable def natAddCapturedFinalState (before : RuntimeState)
    (leftValue rightValue : Value) (left right : Nat) : MachineState := {
  program := natAddProgram
  control := .yielded (natAddCapturedFinalValue before left right)
  env := bind
    (bind (bind [] natAddLeftParameter.fvarId leftValue)
      natAddRightParameter.fvarId rightValue)
    natAddCall.fvarId (natAddCapturedFinalValue before left right)
  runtime := natAddCapturedFinalRuntime before leftValue rightValue left right }

private theorem NatArgument.sameHeap {before after : RuntimeState}
    {value : Value} {natural : Nat} (argument : NatArgument before value natural)
    (heap : after.heap = before.heap) : NatArgument after value natural := by
  cases argument with
  | tagged payload => exact .tagged payload
  | heap location cell value live natural =>
    exact .heap location cell _ (by simpa only [getLiveCell, heap] using live) natural

/-- Pure Nat addition retains globals and world and adds exactly one trace
event. These effects do not require heap freshness. -/
theorem natAddCapturedRuntimeEffects (before : RuntimeState)
    (leftValue rightValue : Value) (left right : Nat) :
    (natAddCapturedFinalRuntime before leftValue rightValue left right).globals =
      before.globals ∧
    (natAddCapturedFinalRuntime before leftValue rightValue left right).world =
      before.world ∧
    (natAddCapturedFinalRuntime before leftValue rightValue left right).trace =
      before.trace.push
        { name := ``Nat.add
          args := #[leftValue, rightValue]
          result := natAddCapturedFinalValue before left right } := by
  exact ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 2048 in
/-- The captured binary function executes completely from two live natural
arguments. Named entry, call staging, invocation/handler/resumption, caller
restoration and return take five steps, followed by a successful observation.
No handler-success, execution or heap-freshness premise is required. -/
theorem natAddCapturedExecution (before : RuntimeState)
    (leftValue rightValue : Value) (left right : Nat)
    (leftArgument : NatArgument before leftValue left)
    (rightArgument : NatArgument before rightValue right) :
    ExecSteps validationExternals 5
      (initialState natAddProgram natAddDeclaration.name #[leftValue, rightValue] before)
      (natAddCapturedFinalState before leftValue rightValue left right) ∧
    executeStep validationExternals
      (natAddCapturedFinalState before leftValue rightValue left right) =
      .done (observe (natAddCapturedFinalState before leftValue rightValue left right)
        (.returned (natAddCapturedFinalValue before left right))) ∧
    NatArgument (natAddCapturedFinalRuntime before leftValue rightValue left right)
      (natAddCapturedFinalValue before left right) (left + right) := by
  let entered : MachineState := {
    program := natAddProgram
    control := .code (.let natAddCall (.return natAddCall.fvarId))
    env := bind (bind [] natAddLeftParameter.fvarId leftValue)
      natAddRightParameter.fvarId rightValue
    runtime := before }
  let staged : MachineState :=
    { pushBindFrame entered natAddCall (.return natAddCall.fvarId) with
      control := .invokeName ``Nat.add #[leftValue, rightValue] }
  let request : ExternalRequest := {
    name := ``Nat.add
    paramTypes := natAddExternalDeclaration.params.map (·.type)
    resultType := natAddExternalDeclaration.type
    args := #[leftValue, rightValue] }
  let waiting : MachineState := { staged with
    env := bind (bind [] natAddExternalLeftParameter.fvarId leftValue)
      natAddExternalRightParameter.fvarId rightValue }
  let response := FirTalos.Concrete.semanticNaturalExternalResponse before (left + right)
  let resumed := resumeExternal request waiting response
  let restored : MachineState := {
    natAddCapturedFinalState before leftValue rightValue left right with
    control := .code (.return natAddCall.fvarId) }
  have invoked : coreStep staged = .external request waiting := by rfl
  have handled : validationExternals.call request waiting.runtime = .ok response :=
    (validation_natAdd ⟨rfl, leftValue, rightValue, rfl, leftArgument, rightArgument⟩).1
  have invocation : executeStep validationExternals staged = .next resumed := by
    simp only [executeStep, invoked, handled, resumed]
  have restoration : executeStep validationExternals resumed = .next restored := by rfl
  have returned : executeStep validationExternals restored =
      .next (natAddCapturedFinalState before leftValue rightValue left right) := by
    simp [executeStep, coreStep, restored, natAddCapturedFinalState, lookupValue]
  refine ⟨.step (natAddNamedEntryStep _ _ _ _)
    (.step (natAddCapturedCallStage _ _ _ _)
      (.step invocation (.step restoration (.step returned (.refl _))))), rfl, ?_⟩
  exact (naturalLiteral_domain before (left + right)).sameHeap rfl

/-- Source allocation never reuses an old key when all heap keys are distinct
and strictly below the next allocation location. Dead cells are included. -/
structure SourceHeapFresh (runtime : RuntimeState) : Prop where
  keysNodup : (runtime.heap.map Prod.fst).Nodup
  belowCursor : ∀ location cell, (location, cell) ∈ runtime.heap →
    location < runtime.nextLocation

private theorem findCell_mem {heap : Heap} {location : Location} {cell : HeapCell}
    (found : findCell? heap location = some cell) : (location, cell) ∈ heap := by
  induction heap with
  | nil => simp [findCell?] at found
  | cons entry rest ih =>
    obtain ⟨candidate, current⟩ := entry
    by_cases here : candidate = location
    · subst candidate
      simp only [findCell?, BEq.rfl, ↓reduceIte, Option.some.injEq] at found
      subst current
      exact List.mem_cons_self
    · have tail : findCell? rest location = some cell := by
        simpa [findCell?, here] using found
      exact List.mem_cons_of_mem _ (ih tail)

/-- Fresh source heaps retain every old lookup, including dead cells and
their complete metadata. The borrowed operand meanings and source allocation
invariant survive the call. Freshness is separate from total execution. -/
theorem natAddCapturedPreservation (before : RuntimeState)
    (leftValue rightValue : Value) (left right : Nat)
    (leftArgument : NatArgument before leftValue left)
    (rightArgument : NatArgument before rightValue right)
    (fresh : SourceHeapFresh before) :
    (∀ location cell, findCell? before.heap location = some cell →
      findCell? (natAddCapturedFinalRuntime before leftValue rightValue left right).heap
        location = some cell) ∧
    (∀ location cell, getLiveCell before location = .ok cell →
      getLiveCell (natAddCapturedFinalRuntime before leftValue rightValue left right)
        location = .ok cell) ∧
    NatArgument (natAddCapturedFinalRuntime before leftValue rightValue left right)
      leftValue left ∧
    NatArgument (natAddCapturedFinalRuntime before leftValue rightValue left right)
      rightValue right ∧
    SourceHeapFresh (natAddCapturedFinalRuntime before leftValue rightValue left right) := by
  have frame : ∀ location, location < before.nextLocation →
      findCell? (natAddCapturedFinalRuntime before leftValue rightValue left right).heap
        location = findCell? before.heap location := by
    intro location below
    by_cases small : left + right ≤ maxTaggedPayload
    · simp [natAddCapturedFinalRuntime, FirTalos.Concrete.semanticNaturalExternalResponse,
        literal, small]
    · simp [natAddCapturedFinalRuntime, FirTalos.Concrete.semanticNaturalExternalResponse,
        literal, alloc, small, findCell?, Nat.ne_of_gt below]
  have oldFind : ∀ location cell, findCell? before.heap location = some cell →
      findCell? (natAddCapturedFinalRuntime before leftValue rightValue left right).heap
        location = some cell := by
    intro location cell found
    rw [frame location (fresh.belowCursor location cell (findCell_mem found)), found]
  have oldLive : ∀ location cell, getLiveCell before location = .ok cell →
      getLiveCell (natAddCapturedFinalRuntime before leftValue rightValue left right)
        location = .ok cell := by
    intro location cell live
    cases found : findCell? before.heap location with
    | none => simp [getLiveCell, found] at live
    | some old => simpa only [getLiveCell, found, oldFind location old found] using live
  have operands : ∀ value natural, NatArgument before value natural →
      NatArgument (natAddCapturedFinalRuntime before leftValue rightValue left right)
        value natural := by
    intro value natural argument
    cases argument with
    | tagged payload => exact .tagged payload
    | heap location cell value live natural =>
      exact .heap location cell _ (oldLive location cell live) natural
  refine ⟨oldFind, oldLive, operands _ _ leftArgument, operands _ _ rightArgument, ?_⟩
  by_cases small : left + right ≤ maxTaggedPayload
  · have heap : (natAddCapturedFinalRuntime before leftValue rightValue left right).heap =
        before.heap := by
      simp [natAddCapturedFinalRuntime, FirTalos.Concrete.semanticNaturalExternalResponse,
        literal, small]
    have cursor : (natAddCapturedFinalRuntime before leftValue rightValue left right).nextLocation =
        before.nextLocation := by
      simp [natAddCapturedFinalRuntime, FirTalos.Concrete.semanticNaturalExternalResponse,
        literal, small]
    constructor
    · rw [heap]
      exact fresh.keysNodup
    · intro location cell member
      rw [heap] at member
      rw [cursor]
      exact fresh.belowCursor location cell member
  · have heap : (natAddCapturedFinalRuntime before leftValue rightValue left right).heap =
        (before.nextLocation, { object := .natural (left + right), rc := 1 }) :: before.heap := by
      simp [natAddCapturedFinalRuntime, FirTalos.Concrete.semanticNaturalExternalResponse,
        literal, alloc, small]
    have cursor : (natAddCapturedFinalRuntime before leftValue rightValue left right).nextLocation =
        before.nextLocation + 1 := by
      simp [natAddCapturedFinalRuntime, FirTalos.Concrete.semanticNaturalExternalResponse,
        literal, alloc, small]
    constructor
    · rw [heap]
      change (before.nextLocation :: before.heap.map Prod.fst).Nodup
      refine List.nodup_cons.mpr ⟨?_, fresh.keysNodup⟩
      intro member
      obtain ⟨⟨location, cell⟩, inHeap, equality⟩ := List.mem_map.mp member
      have below := fresh.belowCursor location cell inHeap
      exact (Nat.ne_of_lt below) equality
    · intro location cell member
      rw [heap] at member
      rw [cursor]
      rcases List.mem_cons.mp member with same | old
      · cases same
        exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (fresh.belowCursor location cell old)

end FirBlueprint.Targets
