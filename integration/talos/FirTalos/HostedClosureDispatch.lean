import Fir.Compiler.HeapClosureCall
import FirTalos.ConcreteClosureDispatch
import FirTalos.ConcreteReuseCapacityCacheCorrectness
import FirTalos.HostedContinuation

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-!
# Executable closure matcher dispatch

This module follows the actual target machine through generated `.fvar`
dispatch. The candidate body and its saved suffix are exposed at the endpoint;
projection, argument loading, and the callee call remain consumer work.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine

abbrev DispatcherHost := FirTalos.Concrete.Host

/-- The actual host callback is determined by the typed header decoded from
the pre-apply heap and by the transfer snapshot returned by the source-step
heap theorem. A miss is a pure read; a hit installs exactly that snapshot. -/
private theorem closureMatchesStep_of_decoded
    {tables : ClosureTables} {initial : Wasm.Store DispatcherHost}
    {memory nextMemory : MemoryState} {address : Word32}
    {mapping : AddrMap}
    {cell : Spec.HeapCell .bits32} {function : Name} {arity : Nat}
    {captures : Array (Spec.Value .bits32)} {metadata : ClosureMetadata}
    {application : ClosureApplication}
    (dispatchEq : initial.host.closureDispatch = tables.dispatch)
    (descriptorsEq : initial.host.closureDescriptors = tables.descriptors)
    (failureClear : clearFailure initial = initial)
    (memoryEq : initial.host.runtime.heap = memory)
    (decoded : Decoded tables memory mapping address cell function arity captures metadata)
    (taken : takeClosureApplication memory tables.dispatch tables.descriptors address =
      .ok (nextMemory, application))
    (candidateFunction : Name) (candidateArity candidateFixed : Nat) :
    closureMatchesStep candidateFunction candidateArity candidateFixed initial
        [.i32 (UInt32.ofNat address.value)] =
      .Return
        [.i32 (if function == candidateFunction && arity == candidateArity &&
          captures.size == candidateFixed then 1 else 0)]
        (if function == candidateFunction && arity == candidateArity &&
            captures.size == candidateFixed then
          let store := replaceHeap initial nextMemory
          { store with host := { store.host with closureApplication? := some application } }
        else initial) := by
  unfold closureMatchesStep
  simp only [failureClear, Word32.ofUInt32_ofNat_value]
  rw [memoryEq, dispatchEq, descriptorsEq]
  rw [decoded.matches]
  by_cases identity :
      (function == candidateFunction && arity == candidateArity &&
        captures.size == candidateFixed) = true
  · simp only [identity, ↓reduceIte]
    rw [taken]
    rfl
  · have identityFalse :
        (function == candidateFunction && arity == candidateArity &&
          captures.size == candidateFixed) = false :=
      Bool.eq_false_of_not_eq_true identity
    simp [identityFalse]

/-- Instantiate a static compiler/adaptation row with the callback result
computed from the decoded closure and the heap transfer actually taken by the
source apply. -/
def closureCandidateWithTransfer
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {module : Wasm.Module}
    {spec : Wasm.HostSpec DispatcherHost} {closureId : FVarId}
    {initial : Wasm.Store DispatcherHost} {closureIndex : Nat} {address : Word32}
    {tables : ClosureTables} {memory nextMemory : MemoryState}
    {mapping : AddrMap} {cell : Spec.HeapCell .bits32}
    {function : Name} {arity : Nat} {captures : Array (Spec.Value .bits32)}
    {metadata : ClosureMetadata} {application : ClosureApplication}
    (row : ClosureCandidateAdapterCase sourceModule sourceFunction labels
      module spec closureId)
    (dispatchEq : initial.host.closureDispatch = tables.dispatch)
    (descriptorsEq : initial.host.closureDescriptors = tables.descriptors)
    (failureClear : clearFailure initial = initial)
    (memoryEq : initial.host.runtime.heap = memory)
    (decoded : Decoded tables memory mapping address cell function arity captures metadata)
    (taken : takeClosureApplication memory tables.dispatch tables.descriptors address =
      .ok (nextMemory, application)) :
    ClosureCandidateCase sourceModule sourceFunction labels module spec initial
      closureId closureIndex address := by
  let same := function == row.function && arity == row.arity && captures.size == row.fixed
  let matched : UInt32 := if same then 1 else 0
  let nextStore := if same then
      let store := replaceHeap initial nextMemory
      { store with host := { store.host with closureApplication? := some application } }
    else initial
  have operation := closureMatchesStep_of_decoded dispatchEq descriptorsEq failureClear
    memoryEq decoded taken row.function row.arity row.fixed
  have operation' : closureMatchesStep row.function row.arity row.fixed initial
      [.i32 (UInt32.ofNat address.value)] = .Return [.i32 matched] nextStore := by
    simpa [matched, nextStore, same] using operation
  exact {
    source := row.source
    targetBody := row.targetBody
    function := row.function
    arity := row.arity
    fixed := row.fixed
    matcherIndex := row.matcherIndex
    matched := matched
    nextStore := nextStore
    imp := row.imp
    sourceMatcher := row.sourceMatcher
    bodyAdapted := row.bodyAdapted
    bodyLabelIndependent := row.bodyLabelIndependent
    matcherFound := row.matcherFound
    importFound := row.importFound
    importInBounds := row.importInBounds
    contractFound := row.contractFound
    parameterCount := row.parameterCount
    resultCount := row.resultCount
    operation := operation'
  }

/-- Instantiate every static row with the same decoded closure transfer. -/
def instantiateClosureCandidates
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {module : Wasm.Module}
    {spec : Wasm.HostSpec DispatcherHost} {closureId : FVarId}
    {initial : Wasm.Store DispatcherHost} {closureIndex : Nat} {address : Word32}
    {tables : ClosureTables} {memory nextMemory : MemoryState}
    {mapping : AddrMap} {cell : Spec.HeapCell .bits32}
    {function : Name} {arity : Nat} {captures : Array (Spec.Value .bits32)}
    {metadata : ClosureMetadata} {application : ClosureApplication}
    (rows : List (ClosureCandidateAdapterCase sourceModule sourceFunction labels
      module spec closureId))
    (dispatchEq : initial.host.closureDispatch = tables.dispatch)
    (descriptorsEq : initial.host.closureDescriptors = tables.descriptors)
    (failureClear : clearFailure initial = initial)
    (memoryEq : initial.host.runtime.heap = memory)
    (decoded : Decoded tables memory mapping address cell function arity captures metadata)
    (taken : takeClosureApplication memory tables.dispatch tables.descriptors address =
      .ok (nextMemory, application)) :
    List (ClosureCandidateCase sourceModule sourceFunction labels module spec initial
      closureId closureIndex address) :=
  rows.map fun row => closureCandidateWithTransfer row dispatchEq descriptorsEq failureClear
    memoryEq decoded taken

@[simp] theorem instantiateClosureCandidates_source
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {module : Wasm.Module}
    {spec : Wasm.HostSpec DispatcherHost} {closureId : FVarId}
    {initial : Wasm.Store DispatcherHost} {closureIndex : Nat} {address : Word32}
    {tables : ClosureTables} {memory nextMemory : MemoryState}
    {mapping : AddrMap} {cell : Spec.HeapCell .bits32}
    {function : Name} {arity : Nat} {captures : Array (Spec.Value .bits32)}
    {metadata : ClosureMetadata} {application : ClosureApplication}
    (rows : List (ClosureCandidateAdapterCase sourceModule sourceFunction labels
      module spec closureId))
    (dispatchEq : initial.host.closureDispatch = tables.dispatch)
    (descriptorsEq : initial.host.closureDescriptors = tables.descriptors)
    (failureClear : clearFailure initial = initial)
    (memoryEq : initial.host.runtime.heap = memory)
    (decoded : Decoded tables memory mapping address cell function arity captures metadata)
    (taken : takeClosureApplication memory tables.dispatch tables.descriptors address =
      .ok (nextMemory, application)) :
    (instantiateClosureCandidates (closureIndex := closureIndex) rows dispatchEq
      descriptorsEq failureClear memoryEq decoded taken).map (·.source) =
      rows.map (·.source) := by
  unfold instantiateClosureCandidates
  rw [List.map_map]
  apply List.map_congr_left
  intro row member
  rfl

/-- A static row that disagrees with the decoded header is an actual zero
result and leaves the caller store untouched. -/
theorem instantiateClosureCandidates_miss
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {module : Wasm.Module}
    {spec : Wasm.HostSpec DispatcherHost} {closureId : FVarId}
    {initial : Wasm.Store DispatcherHost} {closureIndex : Nat} {address : Word32}
    {tables : ClosureTables} {memory nextMemory : MemoryState}
    {mapping : AddrMap} {cell : Spec.HeapCell .bits32}
    {function : Name} {arity : Nat} {captures : Array (Spec.Value .bits32)}
    {metadata : ClosureMetadata} {application : ClosureApplication}
    (rows : List (ClosureCandidateAdapterCase sourceModule sourceFunction labels
      module spec closureId))
    (dispatchEq : initial.host.closureDispatch = tables.dispatch)
    (descriptorsEq : initial.host.closureDescriptors = tables.descriptors)
    (failureClear : clearFailure initial = initial)
    (memoryEq : initial.host.runtime.heap = memory)
    (decoded : Decoded tables memory mapping address cell function arity captures metadata)
    (taken : takeClosureApplication memory tables.dispatch tables.descriptors address =
      .ok (nextMemory, application))
    (mismatch : ∀ row, row ∈ rows →
      (function == row.function && arity == row.arity && captures.size == row.fixed) = false) :
    ∀ candidate, candidate ∈ instantiateClosureCandidates (closureIndex := closureIndex)
      rows dispatchEq descriptorsEq
      failureClear memoryEq decoded taken → candidate.matched = 0 := by
  intro candidate member
  obtain ⟨row, rowMember, candidateEq⟩ := List.mem_map.mp member
  subst candidate
  simp [closureCandidateWithTransfer, mismatch row rowMember]

/-- Every miss leaves the pre-call store in place, including the pending
caller fields represented by the matcher stack and heap snapshot. -/
theorem instantiateClosureCandidates_frame
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {module : Wasm.Module}
    {spec : Wasm.HostSpec DispatcherHost} {closureId : FVarId}
    {initial : Wasm.Store DispatcherHost} {closureIndex : Nat} {address : Word32}
    {tables : ClosureTables} {memory nextMemory : MemoryState}
    {mapping : AddrMap} {cell : Spec.HeapCell .bits32}
    {function : Name} {arity : Nat} {captures : Array (Spec.Value .bits32)}
    {metadata : ClosureMetadata} {application : ClosureApplication}
    (rows : List (ClosureCandidateAdapterCase sourceModule sourceFunction labels
      module spec closureId))
    (dispatchEq : initial.host.closureDispatch = tables.dispatch)
    (descriptorsEq : initial.host.closureDescriptors = tables.descriptors)
    (failureClear : clearFailure initial = initial)
    (memoryEq : initial.host.runtime.heap = memory)
    (decoded : Decoded tables memory mapping address cell function arity captures metadata)
    (taken : takeClosureApplication memory tables.dispatch tables.descriptors address =
      .ok (nextMemory, application))
    (mismatch : ∀ row, row ∈ rows →
      (function == row.function && arity == row.arity && captures.size == row.fixed) = false) :
    ∀ candidate, candidate ∈ instantiateClosureCandidates (closureIndex := closureIndex)
      rows dispatchEq descriptorsEq
      failureClear memoryEq decoded taken → candidate.nextStore = initial := by
  intro candidate member
  obtain ⟨row, rowMember, candidateEq⟩ := List.mem_map.mp member
  subst candidate
  simp [closureCandidateWithTransfer, mismatch row rowMember]

set_option maxHeartbeats 1000000 in
private theorem targetStep_closureMatcherCall
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {spell : Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {initial : Wasm.Store DispatcherHost} {closureId : FVarId} {closureIndex : Nat}
    {address : Word32} {locals : Wasm.Locals} {tail : List Wasm.Value}
    {rest : Wasm.Program} {frames : List FirTalos.Correctness.StructuredWasmFrame}
    {E R : Type}
    (adapted : adapt sourceModule spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sourceModule = .ok hosts)
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store DispatcherHost → Array E)
    (terminal : Wasm.Store DispatcherHost → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store DispatcherHost → Behavior E R ExhaustionWitness)
    (candidate : ClosureCandidateCase sourceModule sourceFunction labels
      target.wasmModule hosts.spec
      initial closureId closureIndex address)
    : targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env 7
      ⟨initial, .running { locals with values := .i32 (UInt32.ofNat address.value) :: tail }
        (.call candidate.matcherIndex :: rest), frames⟩ =
      .inr ⟨candidate.nextStore,
        .running { locals with values := .i32 candidate.matched :: tail } rest, frames⟩ := by
  have selected : FirTalos.Concrete.hostFn?
      (.closureMatches candidate.function candidate.arity candidate.fixed) =
      some (closureMatchesFn candidate.function candidate.arity candidate.fixed) := rfl
  have params :
      (RuntimeOp.closureMatches candidate.function candidate.arity candidate.fixed).signature.params.size =
        [Wasm.ValueType.i32].length := by simp [RuntimeOp.signature]
  have output :
      (RuntimeOp.closureMatches candidate.function candidate.arity candidate.fixed).signature.results.size =
        [Wasm.ValueType.i32].length := by simp [RuntimeOp.signature]
  have invocation :
      (closureMatchesFn candidate.function candidate.arity candidate.fixed).invoke initial
        [.i32 (UInt32.ofNat address.value)] =
        .Return [.i32 candidate.matched] candidate.nextStore := by
    simpa [closureMatchesFn] using candidate.operation
  have run := (return_step (source := sourceModule) (spell := spell)
      (target := target) (hosts := hosts)
      (isAtomic := isAtomic) (trace := trace) (terminal := terminal)
      (classify := classifyTrap)
      adapted resolved candidate.matcherFound selected params output invocation
      locals tail rest frames).2 7
  simpa [Wasm.Locals.get] using run

/-- Target machine step for the first local read in an adapted matcher. -/
private theorem targetStep_closureMatcherLocalGet
    {module : Wasm.Module} {hostEnv : Wasm.HostEnv DispatcherHost}
    {store : Wasm.Store DispatcherHost} {closureIndex : Nat} {address : Word32}
    {locals : Wasm.Locals} {tail : List Wasm.Value} {rest : Wasm.Program}
    {frames : List FirTalos.Correctness.StructuredWasmFrame} {E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store DispatcherHost → Array E)
    (terminal : Wasm.Store DispatcherHost → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store DispatcherHost → Behavior E R ExhaustionWitness)
    (moduleOk : isAtomic (.localGet closureIndex) = true)
    (localsGet : locals.get closureIndex = some (.i32 (UInt32.ofNat address.value))) :
    targetStepWithTerminal isAtomic trace terminal classifyTrap module hostEnv 7
      ⟨store, .running { locals with values := tail }
        (.localGet closureIndex :: rest), frames⟩ =
      .inr ⟨store, .running { locals with values := .i32 (UInt32.ofNat address.value) :: tail }
        rest, frames⟩ := by
  have localsGetTail :
      ({ locals with values := tail } : Wasm.Locals).get closureIndex =
        some (.i32 (UInt32.ofNat address.value)) := by
    simpa [Wasm.Locals.get] using localsGet
  have getExec : Wasm.execOne 1 module store
      { locals with values := tail } (.localGet closureIndex) hostEnv =
      .Fallthrough store
        { locals with values := .i32 (UInt32.ofNat address.value) :: tail } := by
    unfold Wasm.execOne
    rw [localsGetTail]
  dsimp [targetStepWithTerminal]
  simp only [moduleOk, ite_true, getExec]

/-- A zero matcher result enters the remaining candidate chain while saving
the current chain's suffix in a real conditional label frame. -/
private theorem targetStep_closureMatcherIf_miss
    {module : Wasm.Module} {hostEnv : Wasm.HostEnv DispatcherHost}
    {store : Wasm.Store DispatcherHost} {matched : UInt32}
    {locals : Wasm.Locals} {tail : List Wasm.Value}
    {thenBody elseBody rest : Wasm.Program}
    {frames : List FirTalos.Correctness.StructuredWasmFrame} {E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store DispatcherHost → Array E)
    (terminal : Wasm.Store DispatcherHost → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store DispatcherHost → Behavior E R ExhaustionWitness)
    (zero : matched = 0) :
    targetStepWithTerminal isAtomic trace terminal classifyTrap module hostEnv 7
      ⟨store, .running { locals with values := .i32 matched :: tail }
        (.iff 0 0 thenBody elseBody :: rest), frames⟩ =
      .inr ⟨store, .running { locals with values := tail } elseBody,
        .label 0 tail rest :: frames⟩ := by
  dsimp [targetStepWithTerminal]
  simp [zero]

/-- A nonzero matcher result enters its candidate body and saves the actual
post-dispatch suffix in the corresponding label frame. -/
private theorem targetStep_closureMatcherIf_hit
    {module : Wasm.Module} {hostEnv : Wasm.HostEnv DispatcherHost}
    {store : Wasm.Store DispatcherHost} {matched : UInt32}
    {locals : Wasm.Locals} {tail : List Wasm.Value}
    {thenBody elseBody rest : Wasm.Program}
    {frames : List FirTalos.Correctness.StructuredWasmFrame} {E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store DispatcherHost → Array E)
    (terminal : Wasm.Store DispatcherHost → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store DispatcherHost → Behavior E R ExhaustionWitness)
    (nonzero : matched ≠ 0) :
    targetStepWithTerminal isAtomic trace terminal classifyTrap module hostEnv 7
      ⟨store, .running { locals with values := .i32 matched :: tail }
        (.iff 0 0 thenBody elseBody :: rest), frames⟩ =
      .inr ⟨store, .running { locals with values := tail } thenBody,
        .label 0 tail rest :: frames⟩ := by
  dsimp [targetStepWithTerminal]
  simp [nonzero]

private theorem atTime_three
    {E R : Type}
    {step : Nat → FirTalos.Correctness.StructuredWasmState DispatcherHost →
      Sum (Behavior E R ExhaustionWitness) (FirTalos.Correctness.StructuredWasmState DispatcherHost)}
    {origin first second third fourth : FirTalos.Correctness.StructuredWasmState DispatcherHost}
    {time : Nat}
    (stepStable : ∀ i j st next, step i st = .inr next → step j st = .inr next)
    (startAt : atTime step origin time = .inr first)
    (edge0 : step 7 first = .inr second)
    (edge1 : step 7 second = .inr third)
    (edge2 : step 7 third = .inr fourth) :
    atTime step origin (time + 3) = .inr fourth := by
  have edge0' := stepStable 7 time first second edge0
  have edge1' := stepStable 7 (time + 1) second third edge1
  have edge2' := stepStable 7 (time + 2) third fourth edge2
  have at1 : atTime step origin (time + 1) = .inr second := by
    rw [atTime_succ, startAt]
    exact edge0'
  have at2 : atTime step origin (time + 2) = .inr third := by
    rw [show time + 2 = (time + 1) + 1 by omega, atTime_succ, at1]
    exact edge1'
  rw [show time + 3 = (time + 2) + 1 by omega, atTime_succ, at2]
  exact edge2'

/-- Run one real matcher and its following conditional from an already
reached target state. The branch frame records the exact instruction suffix. -/
private theorem closureCandidate_miss_atTime
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {spell : Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {initial : Wasm.Store DispatcherHost} {closureId : FVarId} {closureIndex : Nat}
    {address : Word32} {locals : Wasm.Locals} {tail : List Wasm.Value}
    {thenBody elseBody rest : Wasm.Program}
    {frames : List FirTalos.Correctness.StructuredWasmFrame}
    {E R : Type} {origin : FirTalos.Correctness.StructuredWasmState DispatcherHost}
    {time : Nat}
    (adapted : adapt sourceModule spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sourceModule = .ok hosts)
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store DispatcherHost → Array E)
    (terminal : Wasm.Store DispatcherHost → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store DispatcherHost → Behavior E R ExhaustionWitness)
    (candidate : ClosureCandidateCase sourceModule sourceFunction labels
      target.wasmModule hosts.spec
      initial closureId closureIndex address)
    (localGetAtomic : isAtomic (.localGet closureIndex) = true)
    (closureLocal : locals.get closureIndex =
      some (.i32 (UInt32.ofNat address.value)))
    (miss : candidate.matched = 0)
    (storeFrame : candidate.nextStore = initial)
    (startAt : atTime
      (targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env)
      origin time = .inr
        ⟨initial, .running { locals with values := tail }
          (.localGet closureIndex :: .call candidate.matcherIndex ::
            .iff 0 0 thenBody elseBody :: rest), frames⟩) :
    atTime (targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env)
      origin (time + 3) = .inr
        ⟨initial, .running { locals with values := tail } elseBody,
          .label 0 tail rest :: frames⟩ := by
  let step := targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env
  let start : FirTalos.Correctness.StructuredWasmState DispatcherHost :=
    ⟨initial, .running { locals with values := tail }
      (.localGet closureIndex :: .call candidate.matcherIndex ::
        .iff 0 0 thenBody elseBody :: rest), frames⟩
  let first : FirTalos.Correctness.StructuredWasmState DispatcherHost :=
    ⟨initial, .running { locals with values := .i32 (UInt32.ofNat address.value) :: tail }
      (.call candidate.matcherIndex :: .iff 0 0 thenBody elseBody :: rest), frames⟩
  let second : FirTalos.Correctness.StructuredWasmState DispatcherHost :=
    ⟨candidate.nextStore,
      .running { locals with values := .i32 candidate.matched :: tail }
        (.iff 0 0 thenBody elseBody :: rest), frames⟩
  let third : FirTalos.Correctness.StructuredWasmState DispatcherHost :=
    ⟨initial, .running { locals with values := tail } elseBody,
      .label 0 tail rest :: frames⟩
  have edge0 : step 7 start = .inr first := by
    simpa [step, start, first] using
      targetStep_closureMatcherLocalGet isAtomic trace terminal classifyTrap
        localGetAtomic closureLocal
  have edge1 : step 7 first = .inr second := by
    simpa [step, first, second] using
      targetStep_closureMatcherCall adapted resolved isAtomic trace terminal classifyTrap
        candidate
  have edge2 : step 7 second = .inr third := by
    simpa [step, second, third, storeFrame] using
      targetStep_closureMatcherIf_miss isAtomic trace terminal classifyTrap miss
  have stable : ∀ i j st next, step i st = .inr next → step j st = .inr next := by
    intro i j st next edge
    exact success_at_time edge j
  have startAt' : atTime step origin time = .inr start := by
    simpa [start] using startAt
  exact atTime_three stable startAt' edge0 edge1 edge2

/-- Run a matching candidate through the actual host call and Wasm `if`.
Its body begins with the closure transfer snapshot already installed. -/
private theorem closureCandidate_hit_atTime
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {spell : Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {initial : Wasm.Store DispatcherHost} {closureId : FVarId} {closureIndex : Nat}
    {address : Word32} {locals : Wasm.Locals} {tail : List Wasm.Value}
    {thenBody elseBody rest : Wasm.Program}
    {frames : List FirTalos.Correctness.StructuredWasmFrame}
    {E R : Type} {origin : FirTalos.Correctness.StructuredWasmState DispatcherHost}
    {time : Nat}
    (adapted : adapt sourceModule spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sourceModule = .ok hosts)
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store DispatcherHost → Array E)
    (terminal : Wasm.Store DispatcherHost → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store DispatcherHost → Behavior E R ExhaustionWitness)
    (candidate : ClosureCandidateCase sourceModule sourceFunction labels
      target.wasmModule hosts.spec
      initial closureId closureIndex address)
    (localGetAtomic : isAtomic (.localGet closureIndex) = true)
    (closureLocal : locals.get closureIndex =
      some (.i32 (UInt32.ofNat address.value)))
    (hit : candidate.matched ≠ 0)
    (startAt : atTime
      (targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env)
      origin time = .inr
        ⟨initial, .running { locals with values := tail }
          (.localGet closureIndex :: .call candidate.matcherIndex ::
            .iff 0 0 thenBody elseBody :: rest), frames⟩) :
    atTime (targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env)
      origin (time + 3) = .inr
        ⟨candidate.nextStore, .running { locals with values := tail } thenBody,
          .label 0 tail rest :: frames⟩ := by
  let step := targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env
  let start : FirTalos.Correctness.StructuredWasmState DispatcherHost :=
    ⟨initial, .running { locals with values := tail }
      (.localGet closureIndex :: .call candidate.matcherIndex ::
        .iff 0 0 thenBody elseBody :: rest), frames⟩
  let first : FirTalos.Correctness.StructuredWasmState DispatcherHost :=
    ⟨initial, .running { locals with values := .i32 (UInt32.ofNat address.value) :: tail }
      (.call candidate.matcherIndex :: .iff 0 0 thenBody elseBody :: rest), frames⟩
  let second : FirTalos.Correctness.StructuredWasmState DispatcherHost :=
    ⟨candidate.nextStore,
      .running { locals with values := .i32 candidate.matched :: tail }
        (.iff 0 0 thenBody elseBody :: rest), frames⟩
  let third : FirTalos.Correctness.StructuredWasmState DispatcherHost :=
    ⟨candidate.nextStore, .running { locals with values := tail } thenBody,
      .label 0 tail rest :: frames⟩
  have edge0 : step 7 start = .inr first := by
    simpa [step, start, first] using
      targetStep_closureMatcherLocalGet isAtomic trace terminal classifyTrap
        localGetAtomic closureLocal
  have edge1 : step 7 first = .inr second := by
    simpa [step, first, second] using
      targetStep_closureMatcherCall adapted resolved isAtomic trace terminal classifyTrap
        candidate
  have edge2 : step 7 second = .inr third := by
    simpa [step, second, third] using
      targetStep_closureMatcherIf_hit isAtomic trace terminal classifyTrap hit
  have stable : ∀ i j st next, step i st = .inr next → step j st = .inr next := by
    intro i j st next edge
    exact success_at_time edge j
  have startAt' : atTime step origin time = .inr start := by
    simpa [start] using startAt
  exact atTime_three stable startAt' edge0 edge1 edge2

/-- Execute the compiler-shaped matcher chain through its first successful
candidate. Earlier misses are actual read-only host calls, and each nested
conditional contributes its real label frame to the target state. -/
theorem closureCandidateChain_selected_atTime
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {spell : Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {initial : Wasm.Store DispatcherHost} {closureId : FVarId} {closureIndex : Nat}
    {address : Word32} {locals : Wasm.Locals} {tail : List Wasm.Value}
    {postSelectedSuffix : Wasm.Program}
    {frames : List FirTalos.Correctness.StructuredWasmFrame}
    {E R : Type} {origin : FirTalos.Correctness.StructuredWasmState DispatcherHost}
    {time : Nat}
    (before : List (ClosureCandidateCase sourceModule sourceFunction labels
      target.wasmModule hosts.spec initial closureId closureIndex address))
    (selected : ClosureCandidateCase sourceModule sourceFunction labels
      target.wasmModule hosts.spec initial closureId closureIndex address)
    (suffix : List (ClosureCandidateCase sourceModule sourceFunction labels
      target.wasmModule hosts.spec initial closureId closureIndex address))
    (adapted : adapt sourceModule spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sourceModule = .ok hosts)
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store DispatcherHost → Array E)
    (terminal : Wasm.Store DispatcherHost → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store DispatcherHost → Behavior E R ExhaustionWitness)
    (localGetAtomic : isAtomic (.localGet closureIndex) = true)
    (closureLocal : locals.get closureIndex =
      some (.i32 (UInt32.ofNat address.value)))
    (beforeMiss : ∀ candidate, candidate ∈ before → candidate.matched = 0)
    (beforeFrame : ∀ candidate, candidate ∈ before → candidate.nextStore = initial)
    (selectedHit : selected.matched ≠ 0)
    (startAt : atTime
      (targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env)
      origin time = .inr
        ⟨initial, .running { locals with values := tail }
          (resolvedClosureCandidateChain (before ++ selected :: suffix) ++
            postSelectedSuffix), frames⟩) :
    atTime (targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env)
      origin (time + 3 * (before.length + 1)) = .inr
        ⟨selected.nextStore, .running { locals with values := tail } selected.targetBody,
          List.replicate before.length (.label 0 tail []) ++
            .label 0 tail postSelectedSuffix :: frames⟩ := by
  induction before generalizing time frames postSelectedSuffix with
  | nil =>
      have startAt' : atTime
          (targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env)
          origin time = .inr
            ⟨initial, .running { locals with values := tail }
              (.localGet closureIndex :: .call selected.matcherIndex ::
                .iff 0 0 selected.targetBody
                  (resolvedClosureCandidateChain suffix) :: postSelectedSuffix), frames⟩ := by
        simpa [resolvedClosureCandidateChain] using startAt
      have run := closureCandidate_hit_atTime adapted resolved isAtomic trace terminal classifyTrap
        selected localGetAtomic closureLocal selectedHit startAt'
      simpa using run
  | cons candidate before ih =>
      have headMiss : candidate.matched = 0 := beforeMiss candidate (by simp)
      have headFrame : candidate.nextStore = initial := beforeFrame candidate (by simp)
      have startAt' : atTime
          (targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env)
          origin time = .inr
            ⟨initial, .running { locals with values := tail }
              (.localGet closureIndex :: .call candidate.matcherIndex ::
                .iff 0 0 candidate.targetBody
                  (resolvedClosureCandidateChain (before ++ selected :: suffix)) ::
                postSelectedSuffix), frames⟩ := by
        simpa [resolvedClosureCandidateChain] using startAt
      have afterHead := closureCandidate_miss_atTime adapted resolved isAtomic trace terminal classifyTrap
        candidate localGetAtomic closureLocal headMiss headFrame startAt'
      have tailMiss : ∀ next, next ∈ before → next.matched = 0 := by
        intro next member
        apply beforeMiss next
        exact List.mem_cons_of_mem candidate member
      have tailFrame : ∀ next, next ∈ before → next.nextStore = initial := by
        intro next member
        apply beforeFrame next
        exact List.mem_cons_of_mem candidate member
      have restRun := ih (postSelectedSuffix := []) (time := time + 3)
        (frames := .label 0 tail postSelectedSuffix :: frames)
        tailMiss tailFrame (by simpa using afterHead)
      have timeEq : time + 3 * ((before.length + 1) + 1) =
          (time + 3) + 3 * (before.length + 1) := by omega
      rw [List.length_cons]
      rw [timeEq]
      simpa [List.replicate_succ', List.append_assoc] using restRun

/-- Bridge a static adapter-row split and a reached compiled chain to the
actual closure header transfer. The static mismatch and selected-row
equalities determine every matcher result; no callback execution premise is
left for the caller. -/
theorem closureCandidateRows_selected_atTime
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {spell : Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {initial : Wasm.Store DispatcherHost} {closureId : FVarId} {closureIndex : Nat}
    {address : Word32} {locals : Wasm.Locals} {tail : List Wasm.Value}
    {postSelectedSuffix : Wasm.Program}
    {tables : ClosureTables} {memory nextMemory : MemoryState}
    {mapping : AddrMap} {cell : Spec.HeapCell .bits32}
    {function : Name} {arity : Nat} {captures : Array (Spec.Value .bits32)}
    {metadata : ClosureMetadata} {application : ClosureApplication}
    {frames : List FirTalos.Correctness.StructuredWasmFrame}
    {E R : Type} {origin : FirTalos.Correctness.StructuredWasmState DispatcherHost}
    {time : Nat} {chain : Wasm.Program}
    (rows : List (ClosureCandidateAdapterCase sourceModule sourceFunction labels
      target.wasmModule hosts.spec closureId))
    (beforeRows : List (ClosureCandidateAdapterCase sourceModule sourceFunction labels
      target.wasmModule hosts.spec closureId))
    (selectedRow : ClosureCandidateAdapterCase sourceModule sourceFunction labels
      target.wasmModule hosts.spec closureId)
    (suffixRows : List (ClosureCandidateAdapterCase sourceModule sourceFunction labels
      target.wasmModule hosts.spec closureId))
    (split : rows = beforeRows ++ selectedRow :: suffixRows)
    (dispatchEq : initial.host.closureDispatch = tables.dispatch)
    (descriptorsEq : initial.host.closureDescriptors = tables.descriptors)
    (failureClear : clearFailure initial = initial)
    (memoryEq : initial.host.runtime.heap = memory)
    (decoded : Decoded tables memory mapping address cell function arity captures metadata)
    (taken : takeClosureApplication memory tables.dispatch tables.descriptors address =
      .ok (nextMemory, application))
    (sourceModuleAdapted : adapt sourceModule spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sourceModule = .ok hosts)
    (closureFound : findFVar? (functionBindings sourceFunction) closureId =
      some closureIndex)
    (chainAdapted : instructions sourceModule sourceFunction labels
      (compileClosureCandidateChain (rows.map (·.source))) = .ok chain)
    (beforeMismatch : ∀ row, row ∈ beforeRows →
      ¬ (function = row.function ∧ arity = row.arity ∧ captures.size = row.fixed))
    (selectedFunction : function = selectedRow.function)
    (selectedArity : arity = selectedRow.arity)
    (selectedFixed : captures.size = selectedRow.fixed)
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store DispatcherHost → Array E)
    (terminal : Wasm.Store DispatcherHost → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store DispatcherHost → Behavior E R ExhaustionWitness)
    (localGetAtomic : isAtomic (.localGet closureIndex) = true)
    (closureLocal : locals.get closureIndex =
      some (.i32 (UInt32.ofNat address.value)))
    (startAt : atTime
      (targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env)
      origin time = .inr
        ⟨initial, .running { locals with values := tail } (chain ++ postSelectedSuffix), frames⟩) :
    atTime (targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env)
      origin (time + 3 * (beforeRows.length + 1)) = .inr
        ⟨(closureCandidateWithTransfer (closureIndex := closureIndex) selectedRow
            dispatchEq descriptorsEq failureClear memoryEq decoded taken).nextStore,
          .running { locals with values := tail } selectedRow.targetBody,
          List.replicate beforeRows.length (.label 0 tail []) ++
            .label 0 tail postSelectedSuffix :: frames⟩ := by
  subst rows
  let before := instantiateClosureCandidates (closureIndex := closureIndex) beforeRows
    dispatchEq descriptorsEq failureClear memoryEq decoded taken
  let selected := closureCandidateWithTransfer (closureIndex := closureIndex) selectedRow
    dispatchEq descriptorsEq failureClear memoryEq decoded taken
  let suffix := instantiateClosureCandidates (closureIndex := closureIndex) suffixRows
    dispatchEq descriptorsEq failureClear memoryEq decoded taken
  have compiledDynamic := instructions_compileClosureCandidateChain
    (labels := labels) (candidates := before ++ selected :: suffix) closureFound
  have beforeSource : before.map (·.source) = beforeRows.map (·.source) := by
    simpa [before] using instantiateClosureCandidates_source (closureIndex := closureIndex)
      beforeRows dispatchEq descriptorsEq failureClear memoryEq decoded taken
  have suffixSource : suffix.map (·.source) = suffixRows.map (·.source) := by
    simpa [suffix] using instantiateClosureCandidates_source (closureIndex := closureIndex)
      suffixRows dispatchEq descriptorsEq failureClear memoryEq decoded taken
  have sourceRows : (before ++ selected :: suffix).map (·.source) =
      (beforeRows ++ selectedRow :: suffixRows).map (·.source) := by
    simp only [List.map_append, List.map_cons]
    rw [beforeSource, suffixSource]
    rfl
  rw [sourceRows] at compiledDynamic
  have chainEq : chain = resolvedClosureCandidateChain (before ++ selected :: suffix) :=
    Except.ok.inj (chainAdapted.symm.trans compiledDynamic)
  have mismatchBool : ∀ row, row ∈ beforeRows →
      (function == row.function && arity == row.arity && captures.size == row.fixed) = false := by
    intro row member
    cases keyEq : (function == row.function && arity == row.arity &&
        captures.size == row.fixed) with
    | false => rfl
    | true =>
        have parts : (function == row.function && arity == row.arity) = true ∧
            (captures.size == row.fixed) = true := by
          simpa only [Bool.and_eq_true] using keyEq
        have firstPair : (function == row.function) = true ∧
            (arity == row.arity) = true := by
          simpa only [Bool.and_eq_true] using parts.1
        have equalities : function = row.function ∧ arity = row.arity ∧
            captures.size = row.fixed :=
          ⟨beq_iff_eq.mp firstPair.1, beq_iff_eq.mp firstPair.2,
            beq_iff_eq.mp parts.2⟩
        exact False.elim (beforeMismatch row member equalities)
  have beforeMiss := instantiateClosureCandidates_miss (closureIndex := closureIndex)
    beforeRows dispatchEq descriptorsEq failureClear memoryEq decoded taken mismatchBool
  have beforeFrame := instantiateClosureCandidates_frame (closureIndex := closureIndex)
    beforeRows dispatchEq descriptorsEq failureClear memoryEq decoded taken mismatchBool
  have selectedHit : selected.matched ≠ 0 := by
    simp [selected, closureCandidateWithTransfer, selectedFunction, selectedArity,
      selectedFixed]
  have startAt' : atTime
      (targetStepWithTerminal isAtomic trace terminal classifyTrap target.wasmModule hosts.env)
      origin time = .inr
        ⟨initial, .running { locals with values := tail }
          (resolvedClosureCandidateChain (before ++ selected :: suffix) ++ postSelectedSuffix),
          frames⟩ := by
    simpa [chainEq] using startAt
  have result := closureCandidateChain_selected_atTime before selected suffix
    sourceModuleAdapted resolved isAtomic trace terminal classifyTrap localGetAtomic
    closureLocal beforeMiss beforeFrame selectedHit startAt'
  have beforeLength : before.length = beforeRows.length := by
    simp [before, instantiateClosureCandidates]
  rw [beforeLength] at result
  simpa [selected, closureCandidateWithTransfer] using result

end FirTalos.HostedSteps
