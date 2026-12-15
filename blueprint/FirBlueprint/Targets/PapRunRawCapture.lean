import Fir.Wasm.Concrete.ClosureRuntime
import Fir.Wasm.Concrete.ClosureAllocationCorrectness
import FirTalos.ConcreteRuntime

/-! Exact byte-level closure-capture recovery from a successful concrete
`partialApplyStep` invocation with a single `.tobject` capture. -/

open Lean Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem partialApplyStep_single_tobject_decompose
    {function : Name} {arity : Nat} {resultKind : AbiKind}
    {st live : Wasm.Store Host} {bits v : UInt32}
    (step : partialApplyStep function arity 1 #[.tobject] resultKind st [.i32 bits] =
      .Return [.i32 v] live) :
    ∃ heap word,
      allocateClosure st.host.runtime.heap st.host.closureDispatch
        st.host.closureDescriptors function arity #[.tobject]
        #[.word32 (Word32.ofUInt32 bits)] = .ok (heap, word) ∧
      v = UInt32.ofNat word.value ∧
      word = Word32.ofUInt32 v ∧
      live = replaceHeap st heap := by
  unfold partialApplyStep at step
  dsimp only at step
  have hDecode : decodePhysicalLanes 0 #[.tobject].toList [.i32 bits] =
      .ok [.word32 (Word32.ofUInt32 bits)] := rfl
  simp only [List.length_singleton, ↓reduceIte, hDecode] at step
  cases hAlloc : allocateClosure (clearFailure st).host.runtime.heap
      (clearFailure st).host.closureDispatch
      (clearFailure st).host.closureDescriptors function arity #[.tobject]
      #[.word32 (Word32.ofUInt32 bits)] with
  | error failure =>
      rw [hAlloc] at step
      simp [trap] at step
  | ok pair =>
      rcases pair with ⟨heap, word⟩
      rw [hAlloc] at step
      simp only [Wasm.HostResult.Return.injEq, List.cons.injEq,
        Wasm.Value.i32.injEq, and_true] at step
      rcases step with ⟨hv, hLive⟩
      have hAlloc' : allocateClosure st.host.runtime.heap st.host.closureDispatch
          st.host.closureDescriptors function arity #[.tobject]
          #[.word32 (Word32.ofUInt32 bits)] = .ok (heap, word) := by
        simpa [clearFailure] using hAlloc
      have hWord : word = Word32.ofUInt32 v := by
        rw [← hv, Word32.ofUInt32_ofNat_value]
      refine ⟨heap, word, hAlloc', hv.symm, hWord, ?_⟩
      simpa [replaceHeap, clearFailure] using hLive.symm

private theorem allocateClosure_single_tobject_guards
    {state heap : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    {function : Name} {arity : Nat} {captureWord addr : Word32}
    (allocated : allocateClosure state dispatch descriptors function arity
      #[.tobject] #[.word32 captureWord] = .ok (heap, addr)) :
    ∃ targetId descriptorId,
      (#[LaneValue.word32 captureWord]).size < arity ∧
      closureTargetId dispatch function = .ok targetId ∧
      closureDescriptorId descriptors #[.tobject] = .ok descriptorId ∧
      arity < UInt32.size := by
  unfold allocateClosure at allocated
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at allocated
  split at allocated <;> try contradiction
  split at allocated <;> try contradiction
  rename_i hLt
  cases hTarget : closureTargetId dispatch function with
  | error _ => rw [hTarget] at allocated; contradiction
  | ok targetId =>
      rw [hTarget] at allocated
      cases hDesc : closureDescriptorId descriptors #[.tobject] with
      | error _ => rw [hDesc] at allocated; contradiction
      | ok descriptorId =>
          rw [hDesc] at allocated
          cases hArity : uint32Field "closure arity" arity with
          | error _ => rw [hArity] at allocated; contradiction
          | ok arityField =>
              unfold uint32Field at hArity
              split at hArity
              · rename_i hArityLt
                exact ⟨targetId, descriptorId, hLt, rfl, rfl, hArityLt⟩
              · contradiction

private theorem allocateClosure_single_tobject_readClosureCapture
    {state heap : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    {function : Name} {arity : Nat} {captureWord addr : Word32}
    (allocated : allocateClosure state dispatch descriptors function arity
      #[.tobject] #[.word32 captureWord] = .ok (heap, addr)) :
    heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject =
      .ok (.word32 captureWord) := by
  obtain ⟨targetId, descriptorId, hCapturesLt, hTarget, hDesc, hArityFits⟩ :=
    allocateClosure_single_tobject_guards allocated
  have hCount : (#[.tobject] : Array AbiKind).size =
      (#[.word32 captureWord] : Array LaneValue).size := rfl
  have hFixedFits : (#[.word32 captureWord] : Array LaneValue).size < UInt32.size := by
    show 1 < UInt32.size
    decide
  obtain ⟨middle, hObj, hWrite, _⟩ :=
    allocateClosure_decompose state heap dispatch descriptors function arity
      #[.tobject] #[.word32 captureWord] addr targetId descriptorId
      hCount hCapturesLt hTarget hDesc hArityFits hFixedFits allocated
  obtain ⟨raw, hRaw, hHeaderWrite, _, _⟩ :=
    MemoryState.allocateObject_header state middle .closure
      ((ClosureLayout.ofCaptures #[.tobject]).allocationBytes - headerBytes)
      false targetId (UInt32.ofNat arity)
      (UInt32.ofNat (#[.word32 captureWord] : Array LaneValue).size)
      descriptorId addr hObj
  have hRawPost :=
    MemoryState.allocate_spec state raw
      (align8 (headerBytes +
        ((ClosureLayout.ofCaptures #[.tobject]).allocationBytes - headerBytes)))
      addr hRaw
  have hAlign40 :
      align8 (align8 (headerBytes +
        ((ClosureLayout.ofCaptures #[.tobject]).allocationBytes - headerBytes))) = 40 := by
    decide
  have hRawEnd : addr.value + 40 ≤ raw.memory.size := by
    have hEnd := hRawPost.endInBounds
    rw [hAlign40] at hEnd
    exact hEnd
  have hHeaderInBounds : addr.value + headerBytes ≤ raw.memory.size := by
    simp only [headerBytes] at *
    omega
  have hMiddleSize : middle.memory.size = raw.memory.size :=
    Header.write_preserves_size raw.memory middle.memory addr _ hHeaderInBounds hHeaderWrite
  have hTyped :
      ∀ (offset : Nat) (kind : AbiKind) (value : LaneValue),
        (#[.tobject].toList.zip #[.word32 captureWord].toList)[offset]? =
          some (kind, value) →
        value.valueType = kind.valueType := by
    intro offset kind value hAt
    cases offset with
    | zero =>
        simp at hAt
        rcases hAt with ⟨rfl, rfl⟩
        rfl
    | succ n =>
        simp at hAt
  have hInBounds :
      closureCaptureAddress addr.value
        (0 + (#[AbiKind.tobject].toList.zip #[LaneValue.word32 captureWord].toList).length) ≤
        middle.memory.size := by
    rw [hMiddleSize]
    change addr.value + 32 + 8 * 1 ≤ raw.memory.size
    omega
  obtain ⟨writtenMem, hSpecWrite, hPost⟩ :=
    LinearMemory.writeClosureCaptures_spec middle.memory addr.value 0
      (#[AbiKind.tobject].toList.zip #[LaneValue.word32 captureWord].toList) hTyped hInBounds
  rw [hSpecWrite] at hWrite
  have hMemEq : writtenMem = heap.memory := Except.ok.inj hWrite
  rw [← hMemEq]
  have hRead := hPost.captureAt 0 .tobject (.word32 captureWord) rfl
  simpa only [Nat.add_zero] using hRead

/-- From any successful concrete `partialApplyStep` with a single `.tobject`
capture returning `addr : Word32`, the capture slot at index `0` in `live`
decodes to `.word32 (Word32.ofUInt32 bits)`. -/
theorem papRun_partialApply_single_tobject_readClosureCapture
    {function : Name} {arity : Nat} {resultKind : AbiKind}
    {st live : Wasm.Store Host} {bits : UInt32} {addr : Word32}
    (step : partialApplyStep function arity 1 #[.tobject] resultKind st [.i32 bits] =
      .Return [.i32 (UInt32.ofNat addr.value)] live) :
    live.host.runtime.heap.memory.readClosureCapture
      (closureCaptureAddress addr.value 0) .tobject =
      .ok (.word32 (Word32.ofUInt32 bits)) := by
  obtain ⟨heap, word, hAlloc, _, hWord, hLive⟩ :=
    partialApplyStep_single_tobject_decompose step
  have hAddr : word = addr := by
    simpa [Word32.ofUInt32_ofNat_value] using hWord
  subst hAddr
  subst hLive
  exact allocateClosure_single_tobject_readClosureCapture hAlloc


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
