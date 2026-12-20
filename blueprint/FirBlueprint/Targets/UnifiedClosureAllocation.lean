import FirBlueprint.Targets.UnifiedFragmentPreservationCore
import FirTalos.ConcreteReuseCapacityCorrectness

/-! Allocating a closure for a selected underapplication candidate.
The caller supplies the descriptor, related arguments and current reserve. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A PAP allocation, including one made by an underapplication candidate,
requires exactly its header and typed capture slots. A successful descriptor
lookup and the Wasm32 budget suffice to allocate and retain the tail reserve. -/
theorem allocateClosure_withReserve
    {state : MemoryState} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {function : Name} {arity reserve : Nat} {fieldKinds : Array AbiKind}
    {captures : Array LaneValue} {targetId descriptorId : UInt32}
    (valid : state.FrontierInvariant)
    (budget : state.AddressSpaceBudget ((ClosureLayout.ofCaptures fieldKinds).allocationBytes + reserve))
    (targetIdEq : closureTargetId dispatch function = .ok targetId)
    (descriptorIdEq : closureDescriptorId descriptors fieldKinds = .ok descriptorId)
    (count : fieldKinds.size = captures.size)
    (under : captures.size < arity) (arityFits : arity < UInt32.size)
    (typed : ∀ (index : Nat) (kind : AbiKind) (lane : LaneValue),
      fieldKinds[index]? = some kind → captures[index]? = some lane →
      lane.valueType = kind.valueType) :
    ∃ result address,
      allocateClosure state dispatch descriptors function arity fieldKinds captures =
        .ok (result, address) ∧ result.AddressSpaceBudget reserve := by
  let bytes := (ClosureLayout.ofCaptures fieldKinds).allocationBytes
  let payload := bytes - headerBytes
  have minimum : headerBytes ≤ bytes := by
    exact Nat.le_trans (Nat.le_add_right ..) (align8_ge _)
  have aligned : align8 bytes = bytes :=
    Fir.Wasm.Concrete.align8_eq_of_mod_eq_zero bytes (ClosureLayout.ofCaptures_aligned fieldKinds)
  have sizeEq : align8 (headerBytes + payload) = bytes := by
    dsimp only [payload]
    rw [Nat.add_sub_of_le minimum, aligned]
  have capacity : state.AllocationCapacity (align8 (headerBytes + payload)) := by
    apply budget.allocationCapacity
    rw [sizeEq, aligned]
    exact Nat.le_add_right ..
  obtain ⟨headerState, address, allocated⟩ := state.allocateObject_eq_ok_of_capacity
    .closure payload false targetId (UInt32.ofNat arity) (UInt32.ofNat captures.size)
    descriptorId valid.cursorAligned capacity
  let fields := fieldKinds.toList.zip captures.toList
  have bounds : closureCaptureAddress address.value (0 + fields.length) ≤ headerState.memory.size := by
    have length : fields.length = fieldKinds.size := by simp [fields, ← count]
    have extent := MemoryState.allocateObject_extent allocated
    rw [sizeEq] at extent
    have needed : headerBytes + target.semanticSlotBytes * fieldKinds.size ≤ bytes := align8_ge _
    have inBounds := (valid.allocateObject allocated).cursorInBounds
    simp only [Nat.zero_add, length, closureCaptureAddress]
    omega
  obtain ⟨memory, written, _⟩ := headerState.memory.writeClosureCaptures_spec address.value 0 fields
    (fun index kind lane found => by
      obtain ⟨kindAt, laneAt⟩ := Array.lookup_zip_toList found
      exact typed index kind lane kindAt laneAt) bounds
  have fixedFits : captures.size < UInt32.size := Nat.lt_trans under arityFits
  have remaining := budget.allocateObject valid.cursorAligned
    (show align8 (headerBytes + payload) ≤ bytes + reserve by rw [sizeEq]; exact Nat.le_add_right ..)
    allocated
  rw [sizeEq, Nat.add_sub_cancel_left] at remaining
  refine ⟨{ headerState with memory }, address, ?_, remaining.of_heapCursor_eq rfl⟩
  simp [allocateClosure, count, under, targetIdEq, descriptorIdEq, uint32Field, arityFits,
    fixedFits, allocated, liftMemory, written, fields, bytes, payload, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The compiler emits the matcher for this exact target and capture count when
the target is in the selected table and the new arguments fit its ABI suffix.
The branch allocates a closure whose descriptor is the combined parameter prefix. -/
theorem underapplicationCandidate_mem
    {context : Fir.Wasm.Context} {target : LCNF.Decl .impure}
    {resultId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Fir.Wasm.Instruction} {argumentKinds parameterKinds : Array AbiKind}
    {fixed : Nat}
    (selected : target ∈ (context.closureCandidates?.getD context.program.decls).toList)
    (parameters : declarationParameterKinds? context.program target = some parameterKinds)
    (nonempty : argumentKinds.isEmpty = false)
    (under : fixed + argumentKinds.size < parameterKinds.size)
    (arguments : kindsLeanCompatible argumentKinds
      (parameterKinds.extract fixed (fixed + argumentKinds.size)) = true)
    (heapResult : resultKind = .object ∨ resultKind = .tobject) :
    ([.localGet closureId, .call (.runtime (.closureMatches target.name parameterKinds.size fixed))],
      compileFixedClosureFields closureId target parameterKinds.size fixed parameterKinds ++
        argumentCode ++ [.call (.runtime (.partialApply target.name parameterKinds.size
          (fixed + argumentKinds.size) (parameterKinds.extract 0 (fixed + argumentKinds.size))
          resultKind)), .localSet resultId]) ∈
    (context.closureCandidates?.getD context.program.decls).toList.flatMap (fun callee =>
      compileClosureCandidatesForTarget context.program resultId closureId resultKind
        argumentCode argumentKinds callee) := by
  have heapLike : resultKind.isObjectLike = true := by
    rcases heapResult with rfl | rfl <;> rfl
  have fixedLt : fixed < parameterKinds.size := by omega
  have arityFits : argumentKinds.size ≤ parameterKinds.size := by omega
  have combinedFits : fixed + argumentKinds.size ≤ parameterKinds.size := by omega
  refine List.mem_flatMap.mpr ⟨target, selected, ?_⟩
  simp only [compileClosureCandidatesForTarget, parameters, nonempty, arityFits,
    Nat.not_lt_of_ge, Bool.false_or]
  refine List.mem_filterMap.mpr ⟨fixed, List.mem_range.mpr (by omega), ?_⟩
  simp [compileClosureCandidateAt, Nat.not_le.mpr fixedLt, Nat.not_lt.mpr combinedFits,
    arguments, under, heapLike, List.append_assoc]

/-- A closure allocation from related Wasm operands extends the unified runtime
frame. It spends the aligned closure extent, retains the continuation reserve,
and preserves the header capacities needed by subsequent tracked reset and reuse. -/
theorem partialApply_preservesExecutionState
    {provider runtime store witness reserve function arity fieldKinds resultKind}
    {physicalArgs : List Wasm.Value} {semantic : Array Value}
    {targetId descriptorId : UInt32}
    (state : ExecutionState provider runtime store witness
      ((ClosureLayout.ofCaptures fieldKinds).allocationBytes + reserve))
    (heapResult : resultKind = .object ∨ resultKind = .tobject)
    (operands : ConstructorArgumentsRelated witness fieldKinds.toList physicalArgs semantic.toList)
    (under : fieldKinds.size < arity) (arityFits : arity < UInt32.size)
    (targetIdEq : closureTargetId store.host.closureDispatch function = .ok targetId)
    (targetLookup : store.host.closureDispatch.lookup? targetId = some function)
    (descriptorIdEq : closureDescriptorId store.host.closureDescriptors fieldKinds = .ok descriptorId)
    (descriptorLookup : store.host.closureDescriptors.lookup? descriptorId = some fieldKinds) :
    ∃ (next : Wasm.Store Host) (word : Word32) (nextWitness : RefinementWitness),
      (partialApplyFn function arity fieldKinds.size fieldKinds resultKind).invoke store physicalArgs =
        .Return [.i32 (UInt32.ofNat word.value)] next ∧
      ExecutionState provider (semanticClosureResult runtime function arity semantic)
        next nextWitness reserve ∧
      PhysicalValueRel nextWitness resultKind (.i32 (UInt32.ofNat word.value))
        (.object (.heap runtime.nextLocation)) ∧
      witness.Extends nextWitness ∧
      HeaderCapacityTransport store.host.runtime.heap next.host.runtime.heap witness ∧
      nextWitness = witness.bindClosure runtime.nextLocation word function arity fieldKinds := by
  obtain ⟨captures, decoded, length, semanticLength, related⟩ := operands.decodePhysicalLanes 0
  have count : fieldKinds.size = captures.toArray.size := by simpa using length.symm
  have semanticCount : semantic.size = captures.toArray.size := by
    rw [← count]
    simpa using semanticLength
  have capturesRelated (index : Nat) (kind : AbiKind) (lane : LaneValue) (value : Value)
      (kindAt : fieldKinds[index]? = some kind) (laneAt : captures.toArray[index]? = some lane)
      (valueAt : semantic[index]? = some value) : ValueRel witness kind lane value := by
    exact related index kind lane value (by simpa using kindAt) (by simpa using laneAt)
      (by simpa using valueAt)
  have typed (index : Nat) (kind : AbiKind) (lane : LaneValue)
      (kindAt : fieldKinds[index]? = some kind) (laneAt : captures.toArray[index]? = some lane) :
      lane.valueType = kind.valueType := by
    have inBounds : index < semantic.size :=
      semanticCount.symm ▸ (getElem?_eq_some_iff.mp laneAt).choose
    obtain ⟨value, valueAt⟩ : ∃ value, semantic[index]? = some value :=
      ⟨_, getElem?_pos semantic index inBounds⟩
    cases capturesRelated index kind lane value kindAt laneAt valueAt <;> rfl
  have capturesUnder : captures.toArray.size < arity := count ▸ under
  obtain ⟨heap, word, allocated, budget⟩ :=
    allocateClosure_withReserve state.related.heap.frontier state.budget targetIdEq
      descriptorIdEq count capturesUnder arityFits typed
  obtain ⟨growth, invoked, post, clear, result, capacity, _⟩ :=
    partialApplyStep_of_capacityPreservingRefines state.related heapResult
      (show physicalArgs.length = fieldKinds.size by simpa using operands.physicalLength)
      decoded count semanticCount capturesUnder targetIdEq targetLookup descriptorIdEq
      descriptorLookup state.tables.dispatch state.tables.descriptors.symm arityFits
      (Nat.lt_trans capturesUnder arityFits) typed capturesRelated allocated
  have fields : FirBlueprint.Targets.CoreFragment.AllObjectFields
      (semanticClosureResult runtime function arity semantic) := by
    intro location cell ctor member objectEq
    rcases List.mem_cons.mp member with new | old
    · cases new
      cases objectEq
    · exact state.objects location cell ctor old objectEq
  refine ⟨_, word, _, invoked, ⟨post, fields, state.installed, clear, ?_, budget⟩,
    result, growth, capacity, rfl⟩
  exact ⟨growth.closureDispatch.trans state.tables.dispatch,
    state.tables.descriptors.trans growth.closureDescriptors.symm⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
