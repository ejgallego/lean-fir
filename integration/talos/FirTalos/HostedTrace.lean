import FirTalos.ConcreteResolver
import FirTalos.ConcreteRuntimeAlignment
import FirTalos.GenericTargetMachine
import FirTalos.Simulation

/-! # Trace laws for the concrete hosted machine

The structured machine changes only control data outside atomic Wasm
instructions and imports. This module records the exact one-step facts needed
at those two boundaries, then derives the generic append-only trace law.
-/

namespace FirTalos.HostedTrace

open Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Simulation
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine

def hostedTrace (state : StructuredWasmState Host) : Array ConcreteExternalEvent :=
  state.store.host.runtime.trace

def hostedWorld (state : StructuredWasmState Host) : Nat :=
  state.store.host.runtime.world

/-- A concrete store update is admissible when it appends events and keeps
the world fixed on a transition with no visible event. -/
def StoreObservationLaw (before after : Wasm.Store Host) : Prop :=
  TracePrefixRel Eq before.host.runtime.trace after.host.runtime.trace ∧
    ((before.host.runtime.trace).size = (after.host.runtime.trace).size →
      after.host.runtime.world = before.host.runtime.world)

theorem StoreObservationLaw.of_same
    {before after : Wasm.Store Host}
    (traceEq : after.host.runtime.trace = before.host.runtime.trace)
    (worldEq : after.host.runtime.world = before.host.runtime.world) :
    StoreObservationLaw before after := by
  constructor
  · refine ⟨by simp [traceEq], ?_⟩
    intro i hiBefore hiAfter
    simp [traceEq]
  · intro _
    exact worldEq

theorem StoreObservationLaw.of_push
    {before after : Wasm.Store Host} (event : ConcreteExternalEvent)
    (traceEq : after.host.runtime.trace = before.host.runtime.trace.push event) :
    StoreObservationLaw before after := by
  constructor
  · constructor
    · simp [traceEq]
    · intro i hiBefore hiAfter
      have hiNe : i ≠ before.host.runtime.trace.size := Nat.ne_of_lt hiBefore
      have same : before.host.runtime.trace[i]? = after.host.runtime.trace[i]? := by
        simp [traceEq, Array.getElem?_push, hiBefore, hiNe]
      rw [Array.getElem?_eq_getElem hiBefore,
        Array.getElem?_eq_getElem hiAfter] at same
      exact Option.some.inj same
  · intro sameSize
    have grown := congrArg Array.size traceEq
    simp at grown
    omega

/-- Exact observation premise for one returning concrete host function. -/
def HostReturnLaw (function : Wasm.HostFn Host) : Prop :=
  ∀ {before args values after},
    function.invoke before args = .Return values after →
      StoreObservationLaw before after

/-- Per-slot successful-return observations for the exact host list produced
by the concrete resolver. -/
def ResolvedHostReturnLaw (hosts : FirTalos.Concrete.ResolvedHosts) : Prop :=
  ∀ {index : Nat} {function : Wasm.HostFn Host},
    hosts.env.funcs[index]? = some function → HostReturnLaw function

theorem StoreObservationLaw.of_replaceHeap (before : Wasm.Store Host)
    (heap : MemoryState) :
    StoreObservationLaw before (replaceHeap (clearFailure before) heap) := by
  apply StoreObservationLaw.of_same <;> simp [replaceHeap, clearFailure]

/-- Natural literal imports change only the concrete heap on success. -/
theorem naturalLiteralFn_return_law (value : Nat) :
    HostReturnLaw (naturalLiteralFn value) := by
  intro before args values after returned
  cases args with
  | nil =>
      cases allocated : allocateNatural (clearFailure before).host.runtime.heap value with
      | error failure =>
          simp [naturalLiteralFn, naturalLiteralStep, allocated, trap] at returned
      | ok result =>
          cases result with
          | mk heap word =>
              simp only [naturalLiteralFn, naturalLiteralStep, allocated] at returned
              rcases returned with ⟨_, rfl⟩
              exact StoreObservationLaw.of_replaceHeap before heap
  | cons arg rest =>
      simp [naturalLiteralFn, naturalLiteralStep, trap] at returned

/-- String literal imports change only the concrete heap on success. -/
theorem stringLiteralFn_return_law (value : String) :
    HostReturnLaw (stringLiteralFn value) := by
  intro before args values after returned
  cases args with
  | nil =>
      cases allocated : allocateString (clearFailure before).host.runtime.heap value with
      | error failure =>
          simp [stringLiteralFn, stringLiteralStep, allocated, trap] at returned
      | ok result =>
          cases result with
          | mk heap word =>
              simp only [stringLiteralFn, stringLiteralStep, allocated] at returned
              rcases returned with ⟨_, rfl⟩
              exact StoreObservationLaw.of_replaceHeap before heap
  | cons arg rest =>
      simp [stringLiteralFn, stringLiteralStep, trap] at returned

/-- A successful constructor call only replaces the host heap; this covers
arbitrary constructor layouts and all physical field lists. -/
theorem allocCtorFn_return_law (info : Lean.Compiler.LCNF.CtorInfo)
    (fieldKinds : Array AbiKind) (resultKind : AbiKind) :
    HostReturnLaw (allocCtorFn info fieldKinds resultKind) := by
  intro before args values after returned
  simp only [allocCtorFn] at returned
  unfold allocCtorStep at returned
  split at returned
  · cases decoded : decodeConstructorWords 0 args with
    | error failure => simp [decoded, trap] at returned
    | ok fields =>
        cases allocated : allocateConstructor
            (clearFailure before).host.runtime.heap info fields.toArray with
        | error failure => simp [decoded, allocated, trap] at returned
        | ok result =>
            cases result with
            | mk heap word =>
                have resultEq : [.i32 (UInt32.ofNat word.value)] = values ∧
                    replaceHeap (clearFailure before) heap = after := by
                  simpa [decoded, allocated] using returned
                rcases resultEq with ⟨_, rfl⟩
                exact StoreObservationLaw.of_replaceHeap before heap
  · simp [trap] at returned

/-- Read-only object projections clear only the private failure marker. -/
theorem objectProjFn_return_law (index : Nat) :
    HostReturnLaw (objectProjFn index) := by
  intro before args values after returned
  unfold objectProjFn objectProjStep at returned
  split at returned
  · dsimp only at returned
    split at returned
    · cases returned
      exact StoreObservationLaw.of_same rfl rfl
    · simp [trap] at returned
  · simp [trap] at returned
  · simp [trap] at returned

/-- USize projections also return the just-cleared input store. -/
theorem usizeProjFn_return_law (index : Nat) :
    HostReturnLaw (usizeProjFn index) := by
  intro before args values after returned
  unfold usizeProjFn usizeProjStep at returned
  split at returned
  · dsimp only at returned
    split at returned
    · cases returned
      exact StoreObservationLaw.of_same rfl rfl
    · simp [trap] at returned
  · simp [trap] at returned
  · simp [trap] at returned

/-- Sharing tests inspect the host heap and preserve trace and world. -/
theorem isSharedFn_return_law : HostReturnLaw isSharedFn := by
  intro before args values after returned
  unfold isSharedFn isSharedStep at returned
  split at returned
  · dsimp only at returned
    split at returned
    · cases returned
      exact StoreObservationLaw.of_same rfl rfl
    · simp [trap] at returned
  · simp [trap] at returned
  · simp [trap] at returned

/-- Tag reads preserve observations on successful concrete returns. -/
theorem getTagFn_return_law : HostReturnLaw getTagFn := by
  intro before args values after returned
  unfold getTagFn getTagStep at returned
  split at returned
  · dsimp only at returned
    split at returned
    · cases returned
      exact StoreObservationLaw.of_same rfl rfl
    · simp [trap] at returned
  · simp [trap] at returned
  · simp [trap] at returned

/-- Packed integer and floating projections return the unchanged concrete
store; unsupported layouts trap before producing a successful return. -/
theorem scalarProjFn_return_law (width offset : Nat) (kind : AbiKind) :
    HostReturnLaw (scalarProjFn width offset kind) := by
  intro before args values after returned
  unfold scalarProjFn scalarProjStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  all_goals exact StoreObservationLaw.of_same rfl rfl

/-- Typed unboxing reads the box payload and returns the unchanged concrete
store on every successful lane. -/
theorem unboxFn_return_law (kind : Fir.Wasm.Concrete.BoxedScalarKind) :
    HostReturnLaw (unboxFn kind) := by
  intro before args values after returned
  unfold unboxFn unboxStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  exact StoreObservationLaw.of_same rfl rfl

/-- The resolver's supported literal imports have concrete heap-only return
laws, with the selected function checked against its actual runtime key. -/
theorem literalHostReturnLaw
    {value : Lean.Compiler.LCNF.LitValue} {result : AbiKind}
    {function : Wasm.HostFn Host}
    (selected : FirTalos.Concrete.hostFn? (.literal value result) = some function) :
    HostReturnLaw function := by
  cases value with
  | nat value =>
      have functionEq : function = naturalLiteralFn value := by
        exact (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact naturalLiteralFn_return_law value returned
  | str value =>
      have functionEq : function = stringLiteralFn value := by
        exact (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact stringLiteralFn_return_law value returned
  | uint8 value => simp [FirTalos.Concrete.hostFn?] at selected
  | uint16 value => simp [FirTalos.Concrete.hostFn?] at selected
  | uint32 value => simp [FirTalos.Concrete.hostFn?] at selected
  | uint64 value => simp [FirTalos.Concrete.hostFn?] at selected
  | usize value => simp [FirTalos.Concrete.hostFn?] at selected

/-- Every constructor allocation host selected from an exact constructor
runtime identity preserves the observations on successful return. -/
theorem constructorHostReturnLaw
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : Array AbiKind} {result : AbiKind}
    {function : Wasm.HostFn Host}
    (selected : FirTalos.Concrete.hostFn? (.allocCtor info fields result) = some function) :
    HostReturnLaw function := by
  have functionEq : function = allocCtorFn info fields result :=
    (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using selected)).symm
  rw [functionEq]
  intro before args values after returned
  exact allocCtorFn_return_law info fields result returned

/-- A successful retain updates the heap header while keeping world and trace. -/
theorem incrementFn_return_law (amount : Nat) (check : Bool) :
    HostReturnLaw (incrementFn amount check) := by
  intro before args values after returned
  simp only [incrementFn, incrementStep] at returned
  split at returned <;> try contradiction
  split at returned <;> try contradiction
  cases returned
  exact StoreObservationLaw.of_replaceHeap _ _

/-- Recursive release can update more than one header. Its host response
still leaves the world and all earlier events unchanged. -/
theorem decrementFn_return_law (amount : Nat) (check : Bool) (fields : Option Nat) :
    HostReturnLaw (decrementFn amount check fields) := by
  intro before args values after returned
  simp only [decrementFn, decrementStep] at returned
  split at returned <;> try contradiction
  split at returned <;> try contradiction
  cases returned
  exact StoreObservationLaw.of_replaceHeap _ _

/-- Runtime import identities for local execution and reference updates in the
binding cases. The scalar lane list matches the concrete resolver's packed
projection subset; unboxes use one of its typed boxed-scalar identities. -/
inductive LocalControlRuntimeOp : RuntimeOp → Prop where
  | naturalLiteral (value : Nat) (result : AbiKind) :
      LocalControlRuntimeOp (.literal (.nat value) result)
  | stringLiteral (value : String) (result : AbiKind) :
      LocalControlRuntimeOp (.literal (.str value) result)
  | constructorAllocation (info : Lean.Compiler.LCNF.CtorInfo)
      (fields : Array AbiKind) (result : AbiKind) :
      LocalControlRuntimeOp (.allocCtor info fields result)
  | objectProjection (index : Nat) (result : AbiKind) :
      LocalControlRuntimeOp (.objectProj index result)
  | usizeProjection (index : Nat) :
      LocalControlRuntimeOp (.usizeProj index)
  | scalarProjection (width offset : Nat) (kind : AbiKind)
      (supported : kind = .uint8 ∨ kind = .uint16 ∨ kind = .uint32 ∨
        kind = .uint64 ∨ kind = .float32 ∨ kind = .float) :
      LocalControlRuntimeOp (.scalarProj width offset kind)
  | unbox (kind : Fir.Wasm.Concrete.BoxedScalarKind) :
      LocalControlRuntimeOp (.unbox kind.abiKind)
  | sharing : LocalControlRuntimeOp .isShared
  | increment (amount : Nat) (check : Bool) : LocalControlRuntimeOp (.inc amount check)
  | decrement (amount : Nat) (check : Bool) (fields : Option Nat) :
      LocalControlRuntimeOp (.dec amount check fields)

/-- Each admitted local-control runtime identity selects an observation-safe
host function through the exact concrete resolver table. -/
theorem localControlRuntimeReturnLaw
    {operation : RuntimeOp} {function : Wasm.HostFn Host}
    (allowed : LocalControlRuntimeOp operation)
    (selected : FirTalos.Concrete.hostFn? operation = some function) :
    HostReturnLaw function := by
  cases allowed with
  | increment amount check =>
      have eq : incrementFn amount check = function := Option.some.inj selected
      rw [← eq]
      intro before args values after returned
      exact incrementFn_return_law amount check returned
  | decrement amount check fields =>
      have eq : decrementFn amount check fields = function := Option.some.inj selected
      rw [← eq]
      intro before args values after returned
      exact decrementFn_return_law amount check fields returned
  | naturalLiteral value result =>
      intro before args values after returned
      exact literalHostReturnLaw selected returned
  | stringLiteral value result =>
      intro before args values after returned
      exact literalHostReturnLaw selected returned
  | constructorAllocation info fields result =>
      intro before args values after returned
      exact constructorHostReturnLaw selected returned
  | objectProjection index result =>
      have functionEq : function = objectProjFn index :=
        (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact objectProjFn_return_law index returned
  | usizeProjection index =>
      have functionEq : function = usizeProjFn index :=
        (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact usizeProjFn_return_law index returned
  | scalarProjection width offset kind supported =>
      have selectedConcrete :=
        FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar
          (slotIndex := width) (byteOffset := offset) supported
      have functionEq : function = scalarProjFn width offset kind :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact scalarProjFn_return_law width offset kind returned
  | unbox kind =>
      have selectedConcrete :
          FirTalos.Concrete.hostFn? (.unbox kind.abiKind) = some (unboxFn kind) :=
        FirTalos.Concrete.hostFn?_unbox_abiKind kind
      have functionEq : function = unboxFn kind :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact unboxFn_return_law kind returned
  | sharing =>
      have functionEq : function = isSharedFn :=
        (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact isSharedFn_return_law returned

/-- Every runtime import in a `LocalControl` source segment belongs to the
small concrete operation domain above. External imports remain unrestricted. -/
def LocalControlRuntimeOps (source : Fir.Wasm.Module) : Prop :=
  ∀ {index : Nat} {imp : Fir.Wasm.Import},
    source.imports[index]? = some imp →
      match imp.key with
      | .runtime operation => LocalControlRuntimeOp operation
      | .external _ => True

/-- A successful external response appends exactly its event. The returned
world is the response world, so no equal-length world claim is needed. -/
theorem StoreObservationLaw.of_externalResponse (before : Wasm.Store Host)
    (request : ConcreteExternalRequest) (response : ConcreteExternalResponse) :
    StoreObservationLaw before
      (replaceRuntime before
        (before.host.runtime.applyExternalResponse request response)) := by
  apply StoreObservationLaw.of_push
    (request.event before.host.runtime.heap before.host.runtime.world response.value response.world)
  simp [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse]

/-- Every successful concrete external function appends one actual request
event, including an implementation that changes the heap and world. -/
theorem externalFn_return_law (operation : ExternalOperation) (resultKind : AbiKind) :
    HostReturnLaw (externalFn operation resultKind) := by
  intro before args values after returned
  change externalStep operation resultKind before args = .Return values after at returned
  unfold externalStep at returned
  cases decoded : decodePhysicalLanes 0 operation.signature.params.toList args with
  | error failure => simp [decoded, trap] at returned
  | ok concreteArgs =>
      let request := concreteExternalRequest operation resultKind concreteArgs.toArray
      cases called : before.host.externals.call request before.host.runtime with
      | error failure =>
          simp [decoded, request, ConcreteExternalImpl.invoke, called, trap] at returned
      | ok response =>
          by_cases laneMatches : response.value.valueType == resultKind.valueType
          · have returnedEq : [physicalOfLane response.value] = values ∧
                replaceRuntime before
                  (before.host.runtime.applyExternalResponse request response) = after := by
              simpa [decoded, request, ConcreteExternalImpl.invoke, called, laneMatches]
                using returned
            rcases returnedEq with ⟨_, rfl⟩
            exact StoreObservationLaw.of_externalResponse before request response
          · simp [decoded, request, ConcreteExternalImpl.invoke, called,
              laneMatches, trap] at returned

/-- Every successful concrete zero-result external function appends one actual
request event. -/
theorem externalVoidFn_return_law (operation : ExternalOperation) :
    HostReturnLaw (externalVoidFn operation) := by
  intro before args values after returned
  change externalVoidStep operation before args = .Return values after at returned
  unfold externalVoidStep at returned
  cases decoded : decodePhysicalLanes 0 operation.signature.params.toList args with
  | error failure => simp [decoded, trap] at returned
  | ok concreteArgs =>
      let request := concreteExternalRequest operation .erased concreteArgs.toArray
      cases called : before.host.externals.call request before.host.runtime with
      | error failure =>
          simp [decoded, request, ConcreteExternalImpl.invoke, called, trap] at returned
      | ok response =>
          by_cases laneMatches : response.value.valueType == AbiKind.erased.valueType
          · have returnedEq : [] = values ∧
                replaceRuntime before
                  (before.host.runtime.applyExternalResponse request response) = after := by
              simpa [decoded, request, ConcreteExternalImpl.invoke, called, laneMatches]
                using returned
            rcases returnedEq with ⟨_, rfl⟩
            exact StoreObservationLaw.of_externalResponse before request response
          · simp [decoded, request, ConcreteExternalImpl.invoke, called,
              laneMatches, trap] at returned

/-! The generic step proof below accepts a store-observation fact for each
successful imported call. Concrete resolver lemmas later specialize that
premise to the selected host function and its actual `HostFn.invoke`. -/

/-- Atomic Wasm operations emitted around hosted calls and lazy cache guards.
These operations update only the Wasm value stack, locals, or Wasm globals
(never the host state). -/
def hostedAtomic : Wasm.Instruction → Bool
  | .localGet _ | .localSet _ | .globalGet _ | .globalSet _
  | .f32ReinterpretI32 | .f64Const _
  | .const _ | .constI64 _ | .eq | .eqI64 | .unreachable => true
  | _ => false

private theorem hostedAtomic_emitted {inst : Wasm.Instruction}
    (accepted : hostedAtomic inst = true) : IsEmittedAtomicInstruction inst := by
  cases inst <;> simp [hostedAtomic] at accepted <;> trivial

private theorem emitted_ne_call {inst : Wasm.Instruction}
    (emitted : IsEmittedAtomicInstruction inst) (id : Nat) : inst ≠ .call id := by
  cases inst <;> simp [IsEmittedAtomicInstruction] at emitted ⊢

private theorem execOne_hostedAtomic_preserves_host
    {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {before after : Wasm.Store Host} {locals nextLocals : Wasm.Locals}
    {inst : Wasm.Instruction}
    (accepted : hostedAtomic inst = true)
    (executed : Wasm.execOne 1 mod before locals inst env =
      .Fallthrough after nextLocals) : after.host = before.host := by
  cases inst with
  | localGet idx =>
      unfold Wasm.execOne at executed
      cases h : locals.get idx <;> rw [h] at executed <;> cases executed; rfl
  | localSet idx =>
      unfold Wasm.execOne at executed
      cases hv : locals.values with
      | nil => rw [hv] at executed; cases executed
      | cons v vs =>
          rw [hv] at executed
          dsimp only at executed
          cases hs : locals.set? idx v <;> rw [hs] at executed <;> cases executed; rfl
  | globalGet idx =>
      unfold Wasm.execOne at executed
      cases hg : before.globals.globals[idx]? <;> rw [hg] at executed <;> cases executed; rfl
  | globalSet idx =>
      unfold Wasm.execOne at executed
      cases hv : locals.values with
      | nil => rw [hv] at executed; cases executed
      | cons v vs =>
          rw [hv] at executed
          dsimp only at executed
          cases hg : before.globals.globals[idx]? <;> rw [hg] at executed <;> cases executed; rfl
  | const _ => unfold Wasm.execOne at executed; cases executed; rfl
  | constI64 _ => unfold Wasm.execOne at executed; cases executed; rfl
  | f64Const _ => unfold Wasm.execOne at executed; cases executed; rfl
  | f32ReinterpretI32 =>
      unfold Wasm.execOne at executed
      cases hv : locals.values with
      | nil => rw [hv] at executed; cases executed
      | cons v vs => rw [hv] at executed; cases v <;> cases executed; rfl
  | eq =>
      unfold Wasm.execOne at executed
      cases hv : locals.values with
      | nil => rw [hv] at executed; cases executed
      | cons v1 rest1 =>
          rw [hv] at executed
          cases v1 <;> try cases executed
          cases rest1 with
          | nil => cases executed
          | cons v2 rest2 => cases v2 <;> cases executed; rfl
  | eqI64 =>
      unfold Wasm.execOne at executed
      cases hv : locals.values with
      | nil => rw [hv] at executed; cases executed
      | cons v1 rest1 =>
          rw [hv] at executed
          cases v1 <;> try cases executed
          cases rest1 with
          | nil => cases executed
          | cons v2 rest2 => cases v2 <;> cases executed; rfl
  | unreachable => unfold Wasm.execOne at executed; cases executed
  | _ => cases accepted

theorem hostedAtomic_observation
    {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {before after : Wasm.Store Host} {locals nextLocals : Wasm.Locals}
    {inst : Wasm.Instruction}
    (accepted : hostedAtomic inst = true)
    (executed : Wasm.execOne 1 mod before locals inst env =
      .Fallthrough after nextLocals) : StoreObservationLaw before after := by
  apply StoreObservationLaw.of_same
  · simpa using congrArg (fun host : Host => host.runtime.trace)
      (execOne_hostedAtomic_preserves_host accepted executed)
  · simpa using congrArg (fun host : Host => host.runtime.world)
      (execOne_hostedAtomic_preserves_host accepted executed)

/-- The imported-call boundary states only the concrete successful one-step
property used by the target machine. The exact module and resolved host env
are parameters, so the premise cannot silently refer to a model host. -/
def ImportedCallObservationLaw (mod : Wasm.Module) (env : Wasm.HostEnv Host) : Prop :=
  ∀ {id : Nat} {imp : Wasm.ImportDecl} {before after : Wasm.Store Host}
    {locals nextLocals : Wasm.Locals},
    mod.imports[id]? = some imp →
    Wasm.execOne 1 mod before locals (.call id) env =
      .Fallthrough after nextLocals →
    StoreObservationLaw before after

/-- The Wasm call dispatcher preserves the host function's returned store.
This exposes the exact invocation arguments computed from the actual import
signature and stack, without a parallel call model. -/
theorem importedCall_observation_of_hostReturn
    {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {id : Nat} {imp : Wasm.ImportDecl} {function : Wasm.HostFn Host}
    {before after : Wasm.Store Host} {locals nextLocals : Wasm.Locals}
    (imported : mod.imports[id]? = some imp)
    (selected : env.funcs[id]? = some function)
    (returned : HostReturnLaw function)
    (executed : Wasm.execOne 1 mod before locals (.call id) env =
      .Fallthrough after nextLocals) : StoreObservationLaw before after := by
  cases invoked : function.invoke before
      (locals.values.take imp.params.length).reverse with
  | Return values final =>
      have chosen : function.invoke before
          (locals.values.take imp.params.length).reverse = .Return values final := invoked
      simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, imported, selected, invoked] at executed
      cases executed
      exact returned chosen
  | Trap final message =>
      simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, imported, selected, invoked] at executed
      cases executed
  | Throw final tag arguments =>
      simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, imported, selected, invoked] at executed
      cases executed

/-- Successful adaptation and concrete host resolution lift per-slot host
return laws to the imported-call premise for the real target module/env. -/
theorem resolvedImportedCallObservationLaw
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {spell : Lean.Name → String}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {reuse : Bool} (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (returns : ResolvedHostReturnLaw hosts) :
    ImportedCallObservationLaw target.wasmModule hosts.env := by
  intro id imp before after locals nextLocals imported executed
  obtain ⟨_, _, layout⟩ := adapt_preserves_module_layout adapted
  have targetLength : target.wasmModule.imports.length = source.imports.size := by
    rw [layout]
    simp
  have inSource : id < source.imports.size := by
    have inTarget := (List.getElem?_eq_some_iff.mp imported).1
    omega
  let sourceImport := source.imports[id]'inSource
  have sourceAt : source.imports[id]? = some sourceImport :=
    Array.getElem?_eq_getElem inSource
  obtain ⟨host, hostAt, keyMatches⟩ :=
    FirTalos.Concrete.resolveHosts_import_key_at resolved sourceAt
  have selected : hosts.env.funcs[id]? = some host.function := by
    simpa [FirTalos.Concrete.ResolvedHosts.env] using
      congrArg (Option.map FirTalos.Concrete.ResolvedHost.function) hostAt
  exact importedCall_observation_of_hostReturn imported selected
    (returns selected) executed

/-- Operation-indexed facts for successful concrete runtime imports. These
facts concern only the exact executable selected by the resolver; all
external functions are handled separately below. -/
def RuntimeHostReturnLaws (reuse : Bool := false) : Prop :=
  ∀ {operation : RuntimeOp} {function : Wasm.HostFn Host},
    FirTalos.Concrete.hostFnIn? reuse operation = some function → HostReturnLaw function

theorem forgetting_return_law {function : Wasm.HostFn Host} (law : HostReturnLaw function) (reuse : Bool) :
    HostReturnLaw (forgetting reuse function) := by
  cases reuse
  · exact law
  · intro before args values after returned
    exact law (before := { before with host := { before.host with blocks := [] } }) returned

/-- Resolve each source import slot back to its concrete executable. Runtime
slots use the supplied operation law, while external slots inherit the
append-only response law proved from the concrete implementation. -/
theorem resolvedHostReturnLaw_of_runtimeReturns
    {reuse : Bool} {source : Fir.Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (runtimeReturns : RuntimeHostReturnLaws reuse) :
    ResolvedHostReturnLaw hosts := by
  intro index function selected
  have count := FirTalos.Concrete.resolveHosts_preserves_import_count resolved
  have inSource : index < source.imports.size := by
    have inHosts : index < hosts.env.funcs.length :=
      (List.getElem?_eq_some_iff.mp selected).1
    simpa [FirTalos.Concrete.ResolvedHosts.env, count] using inHosts
  let sourceImport := source.imports[index]'inSource
  have sourceAt : source.imports[index]? = some sourceImport :=
    Array.getElem?_eq_getElem inSource
  obtain ⟨host, hostAt, _keyMatches⟩ :=
    FirTalos.Concrete.resolveHosts_import_key_at resolved sourceAt
  have functionEq : function = host.function := by
    have selected' : some host.function = some function := by
      simpa [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
        using selected
    exact (Option.some.inj selected').symm
  cases sourceKey : sourceImport.key with
  | runtime operation =>
      obtain ⟨selectedHost, selectedAt, hostFnSelected, _signature⟩ :=
        FirTalos.Concrete.resolveHostsIn_runtime_at resolved sourceAt sourceKey
      have sameHost : selectedHost = host := by
        exact (Option.some.inj (hostAt.symm.trans selectedAt)).symm
      have hostFnAt : FirTalos.Concrete.hostFnIn? reuse operation = some host.function := by
        simpa [sameHost] using hostFnSelected
      rw [functionEq]
      intro before args values after returned
      exact runtimeReturns hostFnAt returned
  | external name =>
      obtain ⟨types, resultKind?, selectedHost, _typesSelected, _resultSelected,
          _paramsSize, selectedAt, functionSelected⟩ :=
        FirTalos.Concrete.resolveHostsIn_external_at resolved sourceAt sourceKey
      have sameHost : selectedHost = host := by
        exact (Option.some.inj (hostAt.symm.trans selectedAt)).symm
      rw [sameHost] at functionSelected
      cases resultKind? with
      | none =>
          rw [functionEq, functionSelected]
          intro before args values after returned
          refine forgetting_return_law ?_ reuse returned
          intro before args values after returned
          exact externalVoidFn_return_law {
            name
            paramTypes := types.params
            resultType := types.result
            signature := sourceImport.signature
            isPanicCore := types.isPanicCore } returned
      | some resultKind =>
          rw [functionEq, functionSelected]
          intro before args values after returned
          refine forgetting_return_law ?_ reuse returned
          intro before args values after returned
          exact externalFn_return_law {
            name
            paramTypes := types.params
            resultType := types.result
            signature := sourceImport.signature
            isPanicCore := types.isPanicCore } resultKind returned

/-- The local-control operation domain suffices for the imported-call law
when every runtime import in the source module has one of those identities. -/
theorem resolvedHostReturnLaw_of_localControlRuntimeOps
    {source : Fir.Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (runtimeOps : LocalControlRuntimeOps source) :
    ResolvedHostReturnLaw hosts := by
  intro index function selected
  have count := FirTalos.Concrete.resolveHosts_preserves_import_count resolved
  have inSource : index < source.imports.size := by
    have inHosts : index < hosts.env.funcs.length :=
      (List.getElem?_eq_some_iff.mp selected).1
    simpa [FirTalos.Concrete.ResolvedHosts.env, count] using inHosts
  let sourceImport := source.imports[index]'inSource
  have sourceAt : source.imports[index]? = some sourceImport :=
    Array.getElem?_eq_getElem inSource
  obtain ⟨host, hostAt, _keyMatches⟩ :=
    FirTalos.Concrete.resolveHosts_import_key_at resolved sourceAt
  have functionEq : function = host.function := by
    have selected' : some host.function = some function := by
      simpa [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
        using selected
    exact (Option.some.inj selected').symm
  cases sourceKey : sourceImport.key with
  | runtime operation =>
      have allowed : LocalControlRuntimeOp operation := by
        simpa [sourceKey] using runtimeOps sourceAt
      obtain ⟨selectedHost, selectedAt, hostFnSelected, _signature⟩ :=
        FirTalos.Concrete.resolveHosts_runtime_at resolved sourceAt sourceKey
      have sameHost : selectedHost = host := by
        exact (Option.some.inj (hostAt.symm.trans selectedAt)).symm
      have hostFnAt : FirTalos.Concrete.hostFn? operation = some host.function := by
        simpa [sameHost] using hostFnSelected
      rw [functionEq]
      intro before args values after returned
      exact localControlRuntimeReturnLaw allowed hostFnAt returned
  | external name =>
      obtain ⟨types, resultKind?, selectedHost, _typesSelected, _resultSelected,
          _paramsSize, selectedAt, functionSelected⟩ :=
        FirTalos.Concrete.resolveHosts_external_at resolved sourceAt sourceKey
      have sameHost : selectedHost = host := by
        exact (Option.some.inj (hostAt.symm.trans selectedAt)).symm
      rw [sameHost] at functionSelected
      cases resultKind? with
      | none =>
          rw [functionEq, functionSelected]
          intro before args values after returned
          exact externalVoidFn_return_law {
            name
            paramTypes := types.params
            resultType := types.result
            signature := sourceImport.signature
            isPanicCore := types.isPanicCore } returned
      | some resultKind =>
          rw [functionEq, functionSelected]
          intro before args values after returned
          exact externalFn_return_law {
            name
            paramTypes := types.params
            resultType := types.result
            signature := sourceImport.signature
            isPanicCore := types.isPanicCore } resultKind returned


/-- For the actual shared machine, all control/frame and direct-call steps
preserve the store. Successful ordinary steps are restricted to the explicit
atomic subset, whose host invariance is proved above. Imported calls use the
actual resolved environment's one-step observation premise. -/
theorem targetStepWithTerminal_observes
    {R : Type} {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    (imported : ImportedCallObservationLaw mod env)
    {n : Nat} {before after : StructuredWasmState Host}
    (step : targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
      terminal classifyTrap mod env n before = .inr after) :
    StoreObservationLaw before.store after.store := by
  rcases before with ⟨store, control, frames⟩
  cases control with
  | halted values => cases frames <;> simp [targetStepWithTerminal] at step
  | breaking level locals =>
      cases frames with
      | nil => cases level <;> simp [targetStepWithTerminal] at step
      | cons frame rest =>
          cases frame with
          | label r below body =>
              cases level with
              | zero =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact StoreObservationLaw.of_same rfl rfl
              | succ level =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact StoreObservationLaw.of_same rfl rfl
          | loop p r below body restProgram =>
              cases level with
              | zero =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact StoreObservationLaw.of_same rfl rfl
              | succ level =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact StoreObservationLaw.of_same rfl rfl
          | call _ _ _ _ => cases level <;> simp [targetStepWithTerminal] at step
  | returning values =>
      cases frames with
      | nil =>
          simp only [targetStepWithTerminal, Sum.inr.injEq] at step
          subst step; exact StoreObservationLaw.of_same rfl rfl
      | cons frame rest =>
          cases frame with
          | label _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
          | loop _ _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
          | call _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
  | running locals program =>
      cases program with
      | nil =>
          cases frames with
          | nil => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
          | cons frame rest =>
              cases frame with
              | label _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
              | loop _ _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
              | call _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact StoreObservationLaw.of_same rfl rfl
      | cons inst rest =>
          cases inst with
          | block p r body pt rt =>
              cases pt <;> cases rt <;> simp [targetStepWithTerminal] at step
              subst step; exact StoreObservationLaw.of_same rfl rfl
          | loop p r body pt rt =>
              cases pt <;> cases rt <;> simp [targetStepWithTerminal] at step
              subst step; exact StoreObservationLaw.of_same rfl rfl
          | iff p r thenBody elseBody pt rt =>
              cases pt with
              | cons _ _ => simp [targetStepWithTerminal] at step
              | nil =>
                  cases rt with
                  | cons _ _ => simp [targetStepWithTerminal] at step
                  | nil =>
                      rcases locals with ⟨ps, ls, values⟩
                      cases values with
                      | nil => simp [targetStepWithTerminal] at step
                      | cons value values =>
                          cases value with
                          | i32 c =>
                              by_cases hc : c = 0
                              · subst hc
                                simp only [targetStepWithTerminal, ↓reduceIte,
                                  Sum.inr.injEq] at step
                                subst step; exact StoreObservationLaw.of_same rfl rfl
                              · simp only [targetStepWithTerminal, hc, ↓reduceIte,
                                  Sum.inr.injEq] at step
                                subst step; exact StoreObservationLaw.of_same rfl rfl
                          | _ => simp [targetStepWithTerminal] at step
          | br level =>
              simp only [targetStepWithTerminal, Sum.inr.injEq] at step
              subst step; exact StoreObservationLaw.of_same rfl rfl
          | ret =>
              simp only [targetStepWithTerminal, Sum.inr.injEq] at step
              subst step; exact StoreObservationLaw.of_same rfl rfl
          | call id =>
              simp only [targetStepWithTerminal] at step
              cases found : mod.imports[id]? with
              | some imp =>
                  rw [found] at step
                  cases executed : Wasm.execOne 1 mod store locals (.call id) env with
                  | Fallthrough nextStore nextLocals =>
                      rw [executed] at step
                      cases step
                      exact imported found executed
                  | _ => rw [executed] at step; cases step
              | none =>
                  rw [found] at step
                  cases foundFunction : mod.funcs[id - mod.imports.length]? with
                  | none => rw [foundFunction] at step; cases step
                  | some function =>
                      rw [foundFunction] at step
                      simp only [Sum.inr.injEq] at step
                      subst step
                      exact StoreObservationLaw.of_same rfl rfl
          | _ =>
              simp only [targetStepWithTerminal] at step
              split at step
              · rename_i accepted
                cases executed : Wasm.execOne 1 mod store locals _ env with
                | Fallthrough nextStore nextLocals =>
                    rw [executed] at step
                    cases step
                    exact hostedAtomic_observation accepted executed
                | _ => rw [executed] at step; cases step
              · cases step

/-- The actual structured machine step law needed by Tier 1. It is derived
from a real successful step and an observation law for the exact imported
call; no terminal or whole-run behavior is assumed. -/
theorem targetTraceStepLaw
    {R : Type} {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    (imported : ImportedCallObservationLaw mod env) :
    TraceStepLaw
      (fun n s => targetStepWithTerminal hostedAtomic
        (fun store => store.host.runtime.trace) terminal classifyTrap mod env n s)
      hostedTrace hostedWorld := by
  intro n before after executed
  obtain ⟨prefixRel, stable⟩ := targetStepWithTerminal_observes imported executed
  obtain ⟨sizeLe, entries⟩ := prefixRel
  refine ⟨sizeLe, ?_, ?_⟩
  · intro i hi
    change after.store.host.runtime.trace[i]? = before.store.host.runtime.trace[i]?
    change i < before.store.host.runtime.trace.size at hi
    have hAfter : i < after.store.host.runtime.trace.size :=
      Nat.lt_of_lt_of_le hi sizeLe
    have point := entries i hi hAfter
    calc
      after.store.host.runtime.trace[i]? = some after.store.host.runtime.trace[i] :=
        Array.getElem?_eq_getElem hAfter
      _ = some before.store.host.runtime.trace[i] := congrArg some point.symm
      _ = before.store.host.runtime.trace[i]? :=
        (Array.getElem?_eq_getElem hi).symm
  · intro sameSize
    have sameTrace : hostedTrace after = hostedTrace before := by
      apply Array.ext
      · omega
      · intro i hiAfter hiBefore
        exact (entries i hiBefore hiAfter).symm
    exact ⟨sameTrace, stable sameSize⟩

/-- Successful adaptation with the designated export spelling and concrete
resolution derive the shared-machine trace law for every runtime import in
the local-control domain. External responses are handled by their actual
append-event host law. -/
theorem resolvedTargetTraceStepLaw
    {R : Type} {source : Fir.Wasm.Module} {spell : Lean.Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (runtimeOps : LocalControlRuntimeOps source) :
    TraceStepLaw
      (fun n s => targetStepWithTerminal hostedAtomic
        (fun store => store.host.runtime.trace) terminal classifyTrap
        target.wasmModule hosts.env n s)
      hostedTrace hostedWorld := by
  exact targetTraceStepLaw
    (resolvedImportedCallObservationLaw adapted resolved
      (resolvedHostReturnLaw_of_localControlRuntimeOps resolved runtimeOps))

/-- The resolved local-control pipeline is total on the same actual target
machine because its one-step law feeds `TraceRuns.total`. -/
theorem resolvedHostedTraceRuns_total
    {R : Type} {source : Fir.Wasm.Module} {spell : Lean.Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (runtimeOps : LocalControlRuntimeOps source)
    (start : StructuredWasmState Host) :
    ∃ b, TraceRuns
      (fun n s => targetStepWithTerminal hostedAtomic
        (fun store => store.host.runtime.trace) terminal classifyTrap
        target.wasmModule hosts.env n s)
      hostedTrace hostedWorld start b := by
  exact TraceRuns.total start (resolvedTargetTraceStepLaw adapted resolved runtimeOps)

/-- The step law feeds the generic total-run consumer for the concrete hosted
machine, including its finite terminal, trap, and wrong outcomes. -/
theorem hostedTraceRuns_total
    {R : Type} {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    (imported : ImportedCallObservationLaw mod env)
    (start : StructuredWasmState Host) :
    ∃ b, TraceRuns
      (fun n s => targetStepWithTerminal hostedAtomic
        (fun store => store.host.runtime.trace) terminal classifyTrap mod env n s)
      hostedTrace hostedWorld start b :=
  TraceRuns.total start (targetTraceStepLaw imported)

/-- The same concrete step law makes the observable behavior unique. -/
theorem hostedTraceRuns_unique
    {R : Type} {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    (imported : ImportedCallObservationLaw mod env)
    {start : StructuredWasmState Host} {left right}
    (x : TraceRuns
      (fun n s => targetStepWithTerminal hostedAtomic
        (fun store => store.host.runtime.trace) terminal classifyTrap mod env n s)
      hostedTrace hostedWorld start left)
    (y : TraceRuns
      (fun n s => targetStepWithTerminal hostedAtomic
        (fun store => store.host.runtime.trace) terminal classifyTrap mod env n s)
      hostedTrace hostedWorld start right) : left = right :=
  TraceRuns.unique (targetTraceStepLaw imported) x y

/-- A successful target step is a genuine structured step for the actual
module and environment. Only the seven explicit atomic instructions and
actual imported/direct calls can advance execution. -/
theorem targetStepWithTerminal_sound
    {R : Type} {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {n : Nat} {before after : StructuredWasmState Host}
    (step : targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
      terminal classifyTrap mod env n before = .inr after) :
    StructuredWasmStep mod env before after := by
  rcases before with ⟨store, control, frames⟩
  cases control with
  | halted values => cases frames <;>
      simp [targetStepWithTerminal] at step
  | breaking level locals =>
      cases frames with
      | nil => cases level <;> simp [targetStepWithTerminal] at step
      | cons frame rest =>
          cases frame with
          | label r below body =>
              cases level with
              | zero =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact .breakLabelZero
              | succ level =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact .breakLabelSucc
          | loop p r below body restProgram =>
              cases level with
              | zero =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact .breakLoopZero
              | succ level =>
                  simp only [targetStepWithTerminal, Sum.inr.injEq] at step
                  subst step; exact .breakLoopSucc
          | call _ _ _ _ => cases level <;> simp [targetStepWithTerminal] at step
  | returning values =>
      cases frames with
      | nil =>
          simp only [targetStepWithTerminal, Sum.inr.injEq] at step
          subst step; exact .haltReturn
      | cons frame rest =>
          cases frame with
          | label _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .returnLabel
          | loop _ _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .returnLoop
          | call _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .returnCall
  | running locals program =>
      cases program with
      | nil =>
          cases frames with
          | nil => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .haltFallthrough
          | cons frame rest =>
              cases frame with
              | label _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .leaveLabel
              | loop _ _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .leaveLoop
              | call _ _ _ _ => simp only [targetStepWithTerminal, Sum.inr.injEq] at step; subst step; exact .leaveCall
      | cons inst rest =>
          cases inst with
          | block p r body pt rt =>
              cases pt <;> cases rt <;> simp [targetStepWithTerminal] at step
              subst step; exact .enterBlock
          | loop p r body pt rt =>
              cases pt <;> cases rt <;> simp [targetStepWithTerminal] at step
              subst step; exact .enterLoop
          | iff p r thenBody elseBody pt rt =>
              cases pt with
              | cons _ _ => simp [targetStepWithTerminal] at step
              | nil =>
                  cases rt with
                  | cons _ _ => simp [targetStepWithTerminal] at step
                  | nil =>
                      rcases locals with ⟨ps, ls, values⟩
                      cases values with
                      | nil => simp [targetStepWithTerminal] at step
                      | cons value values =>
                          cases value with
                          | i32 c =>
                              by_cases hc : c = 0
                              · subst hc
                                simp only [targetStepWithTerminal, ↓reduceIte,
                                  Sum.inr.injEq] at step
                                subst step
                                exact StructuredWasmStep.enterIffElse
                                  (locals := { params := ps, locals := ls, values := values })
                              · simp only [targetStepWithTerminal, hc, ↓reduceIte,
                                  Sum.inr.injEq] at step
                                subst step
                                exact StructuredWasmStep.enterIffThen
                                  (locals := { params := ps, locals := ls, values := values }) hc
                          | _ => simp [targetStepWithTerminal] at step
          | br level =>
              simp only [targetStepWithTerminal, Sum.inr.injEq] at step
              subst step; exact .beginBreak
          | ret =>
              simp only [targetStepWithTerminal, Sum.inr.injEq] at step
              subst step; exact .beginReturn
          | call id =>
              simp only [targetStepWithTerminal] at step
              cases found : mod.imports[id]? with
              | some imp =>
                  rw [found] at step
                  cases executed : Wasm.execOne 1 mod store locals (.call id) env <;>
                    rw [executed] at step <;> cases step
                  exact .importedCall found executed
              | none =>
                  rw [found] at step
                  cases foundFunction : mod.funcs[id - mod.imports.length]? with
                  | none => rw [foundFunction] at step; cases step
                  | some function =>
                      rw [foundFunction] at step
                      simp only [Sum.inr.injEq] at step
                      subst step
                      exact .enterCall found foundFunction
          | _ =>
              simp only [targetStepWithTerminal] at step
              split at step
              · rename_i accepted
                cases executed : Wasm.execOne 1 mod store locals _ env <;>
                  rw [executed] at step <;> cases step
                exact .atomic (hostedAtomic_emitted accepted) executed
              · cases step

end FirTalos.HostedTrace
