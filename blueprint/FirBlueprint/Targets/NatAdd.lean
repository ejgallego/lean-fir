import Batteries.Tactic.OpenPrivate
import Fir.Validation.LCNF
import FirTalos.ConcreteRuntime

/-! A source-handler contract slice, independent of the draft global external
specification. Production modules must not import Blueprint targets. -/

open private externalNat natBinaryExternal natAddExternal validationExternals
  from Fir.Validation.LCNF

namespace FirBlueprint.Targets

open Fir.LeanIR.Impure FirTalos.Concrete

/-- Mathematical natural arguments accepted by the source validation decoder.
The heap case requires an actual successful live-cell lookup. This is not yet
a claim that every such value satisfies a compiler ABI or runtime invariant. -/
inductive NatArgument (before : RuntimeState) : Value → Nat → Prop where
  | tagged (payload : UInt64) :
      NatArgument before (.object (.tagged payload)) payload.toNat
  | heap (location : Location) (cell : HeapCell) (value : Nat)
      (live : getLiveCell before location = .ok cell)
      (natural : cell.object = .natural value) :
      NatArgument before (.object (.heap location)) value

/-- The arithmetic request domain, defined without calling the implementation.
Metadata is deliberately unrestricted: the source handler ignores it. Compiler
metadata alignment is a separate obligation, not a consequence of this domain. -/
def NatAddInputs (request : ExternalRequest) (before : RuntimeState)
    (left right : Nat) : Prop :=
  request.name = ``Nat.add ∧
    ∃ leftValue rightValue,
      request.args = #[leftValue, rightValue] ∧
      NatArgument before leftValue left ∧ NatArgument before rightValue right

/-- Precise successful-response clause for source Nat addition. It specifies
the sum and the complete canonical response, including allocation and world.
It is a clause for one operation, not a specification of all external calls. -/
def NatAddResponse (request : ExternalRequest) (before : RuntimeState)
    (response : ExternalResponse) : Prop :=
  ∃ left right, NatAddInputs request before left right ∧
    response = semanticNaturalExternalResponse before (left + right)

private theorem NatArgument.decode {before : RuntimeState} {value : Value}
    {natural : Nat} (request : ExternalRequest)
    (argument : NatArgument before value natural) :
    externalNat request before value = .ok natural := by
  cases argument with
  | tagged payload => rfl
  | heap location cell value live natural =>
    simp [externalNat, live, natural, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The actual validation dispatcher succeeds on every request in the
arithmetic domain and returns its specified response. This supplies both
availability and response correctness, not only correctness conditional on
an assumed successful call. Private handler access is confined to this adapter. -/
theorem validation_natAdd {request : ExternalRequest} {before : RuntimeState}
    {left right : Nat} (inputs : NatAddInputs request before left right) :
    let response := semanticNaturalExternalResponse before (left + right)
    validationExternals.call request before = .ok response ∧
      NatAddResponse request before response := by
  constructor
  · obtain ⟨name, leftValue, rightValue, arguments, leftArg, rightArg⟩ := inputs
    have world : (literal before (.nat (left + right))).1.world = before.world := by
      by_cases small : left + right ≤ maxTaggedPayload <;> simp [literal, alloc, small]
    simp [validationExternals, name, natAddExternal, natBinaryExternal,
      arguments, leftArg.decode request, rightArg.decode request,
      semanticNaturalExternalResponse, Bind.bind, Except.bind, Pure.pure, Except.pure, world]
  · exact ⟨left, right, inputs, rfl⟩

/-- A successful decoder call supplies exactly the mathematical natural-value
relation, including liveness of a heap argument. This is the converse of the
existing domain-to-decoder lemma, not a new implementation. -/
private theorem NatArgument.of_decode {before : RuntimeState} {value : Value}
    {natural : Nat} (request : ExternalRequest)
    (decoded : externalNat request before value = .ok natural) :
    NatArgument before value natural := by
  cases value with
  | object reference =>
    cases reference with
    | tagged payload =>
      simp [externalNat, Pure.pure, Except.pure] at decoded
      subst natural
      exact .tagged payload
    | heap location =>
      cases live : getLiveCell before location with
      | error fault => simp [externalNat, live, Bind.bind, Except.bind] at decoded
      | ok cell =>
        cases object : cell.object <;>
          simp [externalNat, live, object, Bind.bind, Except.bind,
            Pure.pure, Except.pure] at decoded
        subst natural
        exact .heap location cell _ live object
  | scalar scalar => simp [externalNat] at decoded
  | usize size => simp [externalNat] at decoded
  | erased => simp [externalNat] at decoded
  | reuseToken token => simp [externalNat] at decoded

/-- For requests named Nat.add, the mathematical response contract is also
necessary for success of the actual source validation handler. Thus its two
live natural arguments describe the exact success domain, not merely a
sufficient subset. Declaration metadata remains unrestricted. -/
theorem validation_natAdd_iff {request : ExternalRequest} {before : RuntimeState}
    {response : ExternalResponse} (name : request.name = ``Nat.add) :
    validationExternals.call request before = .ok response ↔
      NatAddResponse request before response := by
  constructor
  · intro success
    have called : natBinaryExternal (· + ·) request before = .ok response := by
      simpa [validationExternals, name, natAddExternal] using success
    cases arguments : request.args.toList with
    | nil => simp [natBinaryExternal, arguments] at called
    | cons leftValue rest =>
      cases rest with
      | nil => simp [natBinaryExternal, arguments] at called
      | cons rightValue rest =>
        cases rest with
        | cons extra tail => simp [natBinaryExternal, arguments] at called
        | nil =>
          cases leftDecode : externalNat request before leftValue with
          | error fault =>
            simp [natBinaryExternal, arguments, leftDecode, Bind.bind, Except.bind] at called
          | ok left =>
            cases rightDecode : externalNat request before rightValue with
            | error fault =>
              simp [natBinaryExternal, arguments, leftDecode, rightDecode,
                Bind.bind, Except.bind] at called
            | ok right =>
              have inputs : NatAddInputs request before left right := by
                refine ⟨name, leftValue, rightValue, ?_,
                  NatArgument.of_decode request leftDecode,
                  NatArgument.of_decode request rightDecode⟩
                simpa using congrArg List.toArray arguments
              have canonical := (validation_natAdd inputs).1
              exact ⟨left, right, inputs, Except.ok.inj (success.symm.trans canonical)⟩
  · rintro ⟨left, right, inputs, rfl⟩
    exact (validation_natAdd inputs).1

/-- A named Nat.add let first evaluates its arguments and saves its caller.
This transition is independent of the external implementation: neither
declaration lookup nor the Nat decoder has run yet. In particular, success of
this staging step is not the successful-handler premise of a call shape. -/
theorem natAddSourceStage (externals : ExternalImpl) (state : MachineState)
    (decl : Lean.Compiler.LCNF.LetDecl .impure)
    (continuation : Lean.Compiler.LCNF.Code .impure)
    (args : Array (Lean.Compiler.LCNF.Arg .impure)) (values : Array Value)
    (source : state.control = .code (.let decl continuation))
    (call : decl.value = .fap ``Nat.add args)
    (evaluated : evalArgs state.env args = .ok values) :
    executeStep externals state = .next
      { pushBindFrame state decl continuation with control := .invokeName ``Nat.add values } := by
  simp [executeStep, coreStep, source, evalLetValue, call, evaluated, pushBindFrame,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- At an actual external request, success of the executable source step
provides the handler equation, exact Nat response, and complete resumption
state. The contract is evaluated in the prepared waiting runtime. This is a
current external-step result, not an inference from the earlier let staging. -/
theorem natAddResponseOfExternalStep
    {before waiting after : MachineState} {request : ExternalRequest}
    (classified : coreStep before = .external request waiting)
    (name : request.name = ``Nat.add)
    (stepped : executeStep validationExternals before = .next after) :
    ∃ response,
      validationExternals.call request waiting.runtime = .ok response ∧
      NatAddResponse request waiting.runtime response ∧
      after = resumeExternal request waiting response := by
  cases called : validationExternals.call request waiting.runtime with
  | error fault => simp [executeStep, classified, called] at stepped
  | ok response =>
    have resumed : resumeExternal request waiting response = after := by
      simpa [executeStep, classified, called] using stepped
    exact ⟨response, rfl, (validation_natAdd_iff name).mp called, resumed.symm⟩

private theorem naturalLiteral_tagged_payload (value : Nat)
    (small : value ≤ maxTaggedPayload) : (UInt64.ofNat value).toNat = value := by
  apply UInt64.toNat_ofNat_of_lt'
  exact Nat.lt_of_le_of_lt small (by decide : maxTaggedPayload < UInt64.size)

private theorem naturalLiteral_domain (before : RuntimeState) (value : Nat) :
    NatArgument (literal before (.nat value)).1
      (literal before (.nat value)).2 value := by
  by_cases small : value ≤ maxTaggedPayload
  · simpa [literal, small, naturalLiteral_tagged_payload value small] using
      NatArgument.tagged (before := before) (UInt64.ofNat value)
  · simp only [literal, small, ↓reduceIte]
    exact .heap before.nextLocation { object := .natural value, rc := 1 } value
      (by simp [alloc, getLiveCell, findCell?]) rfl

/-- Two successive source literal allocations establish the Nat.add operand
    domain, including when both values are heap-backed. The first value remains
    live after the second allocation. No prior heap invariant, successful handler
    call, ABI certificate or operand-domain premise is assumed. -/
theorem natAddInputsOfLiterals (before : RuntimeState) (left right : Nat)
    (metadata : ExternalRequest) :
    let first := literal before (.nat left)
    let second := literal first.1 (.nat right)
    NatAddInputs { metadata with name := ``Nat.add, args := #[first.2, second.2] }
      second.1 left right := by
  dsimp only
  refine ⟨rfl, _, _, rfl, ?_, naturalLiteral_domain _ right⟩
  by_cases leftSmall : left ≤ maxTaggedPayload
  · simp only [literal, leftSmall, ↓reduceIte]
    simpa [literal, naturalLiteral_tagged_payload left leftSmall] using
      NatArgument.tagged
        (before := (literal before (.nat right)).1) (UInt64.ofNat left)
  · by_cases rightSmall : right ≤ maxTaggedPayload
    · simpa only [literal, rightSmall, ↓reduceIte] using naturalLiteral_domain before left
    · simp only [literal, leftSmall, rightSmall, ↓reduceIte]
      exact .heap before.nextLocation { object := .natural left, rc := 1 } left
        (by simp [alloc, getLiveCell, findCell?]) rfl

/-- The actual source machine reaches a staged Nat.add in three steps after
    two literal bindings. Its operands satisfy the arithmetic domain at that
    point, without assuming handler success. The two binder names must differ;
    all caller state and the continuation are retained. This is a source prefix,
    not a captured-program or source-to-Wasm correctness theorem. -/
theorem natAddLiteralPrefix (externals : ExternalImpl) (state : MachineState)
    (leftDecl rightDecl callDecl : Lean.Compiler.LCNF.LetDecl .impure)
    (continuation : Lean.Compiler.LCNF.Code .impure) (left right : Nat)
    (metadata : ExternalRequest)
    (source : state.control = .code (.let leftDecl (.let rightDecl (.let callDecl continuation))))
    (leftLiteral : leftDecl.value = .lit (.nat left))
    (rightLiteral : rightDecl.value = .lit (.nat right))
    (distinct : rightDecl.fvarId.name ≠ leftDecl.fvarId.name)
    (call : callDecl.value = .fap ``Nat.add #[.fvar leftDecl.fvarId, .fvar rightDecl.fvarId]) :
    let first := literal state.runtime (.nat left)
    let second := literal first.1 (.nat right)
    let callState : MachineState := { state with
      runtime := second.1
      env := bind (bind state.env leftDecl.fvarId first.2) rightDecl.fvarId second.2,
      control := .code (.let callDecl continuation) }
    let request : ExternalRequest :=
      { metadata with name := ``Nat.add, args := #[first.2, second.2] }
    ExecSteps externals 3 state
      { pushBindFrame callState callDecl continuation with
        control := .invokeName ``Nat.add request.args } ∧
    NatAddInputs request callState.runtime left right ∧
    validationExternals.call request callState.runtime =
      .ok (semanticNaturalExternalResponse callState.runtime (left + right)) := by
  dsimp only
  let first := literal state.runtime (.nat left)
  let second := literal first.1 (.nat right)
  let middle : MachineState := { state with
    runtime := first.1
    env := bind state.env leftDecl.fvarId first.2,
    control := .code (.let rightDecl (.let callDecl continuation)) }
  let callState : MachineState := { state with
    runtime := second.1
    env := bind middle.env rightDecl.fvarId second.2,
    control := .code (.let callDecl continuation) }
  have firstStep : executeStep externals state = .next middle := by
    simp [executeStep, coreStep, source, evalLetValue, leftLiteral, first, middle, Pure.pure, Except.pure]
  have secondStep : executeStep externals middle = .next callState := by
    simp [executeStep, coreStep, middle, evalLetValue, rightLiteral,
      first, second, callState, Pure.pure, Except.pure]
  have evaluated : evalArgs callState.env #[.fvar leftDecl.fvarId, .fvar rightDecl.fvarId] =
      .ok #[first.2, second.2] := by
    simp [evalArgs, evalArg, callState, middle, Fir.LeanIR.Impure.bind, lookup, distinct,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map]
  have staged := natAddSourceStage externals callState callDecl continuation
    #[.fvar leftDecl.fvarId, .fvar rightDecl.fvarId] #[first.2, second.2]
    rfl call evaluated
  have inputs := natAddInputsOfLiterals state.runtime left right metadata
  exact ⟨.step firstStep (.step secondStep (.step staged (.refl _))),
    inputs, (validation_natAdd inputs).1⟩

end FirBlueprint.Targets
