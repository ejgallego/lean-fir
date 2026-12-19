import FirBlueprint.Targets.ClosureAllocation

/-! Exact byte-level closure-capture recovery from a successful concrete
`partialApplyStep` invocation with a single `.tobject` capture. -/

open Lean Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem allocateClosure_single_tobject_readClosureCapture
    {state heap : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    {function : Name} {arity : Nat} {captureWord addr : Word32}
    (allocated : allocateClosure state dispatch descriptors function arity
      #[.tobject] #[.word32 captureWord] = .ok (heap, addr)) :
    heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject =
      .ok (.word32 captureWord) := by
  obtain ⟨targetId, descriptorId, hCount, hCapturesLt, hTarget, hDesc, hArityFits⟩ :=
    allocateClosure_guards allocated
  have hFixedFits := hCapturesLt.trans hArityFits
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
  obtain ⟨caps, heap, decoded, alloc, rfl⟩ := partialApplyStep_return_word step
  have eq : caps = [.word32 (Word32.ofUInt32 bits)] := (Except.ok.inj decoded).symm
  subst caps
  exact allocateClosure_single_tobject_readClosureCapture alloc

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
