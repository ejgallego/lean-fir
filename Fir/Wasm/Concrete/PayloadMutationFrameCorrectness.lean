module

public import Fir.Wasm.Concrete.OwnershipFrameCorrectness

@[expose] public section

namespace Fir.Wasm.Concrete

open Lean.Compiler
open Fir.LeanIR.Impure

/-- Spatial postcondition for a mutation contained in one allocation. The
target header is unchanged and every physically disjoint allocation retains
all of its bytes. -/
structure MemoryState.TargetMutationFrame (before after : MemoryState)
    (targetAddress : Word32) (targetBytes : Nat) : Prop where
  cursor : after.heapCursor = before.heapCursor
  memorySize : after.memory.size = before.memory.size
  targetHeader :
    Header.read after.memory targetAddress = Header.read before.memory targetAddress
  other : ∀ otherAddress otherBytes,
    targetAddress.value + targetBytes ≤ otherAddress.value ∨
      otherAddress.value + otherBytes ≤ targetAddress.value →
    before.AllocationFrame after otherAddress otherBytes

/-- Sequential mutations contained in the same allocation compose into one
target frame. This is the shared proof boundary for multi-store helpers such
as resident Array swap and later header-plus-payload updates. -/
theorem MemoryState.TargetMutationFrame.trans
    {first second third : MemoryState} {targetAddress : Word32}
    {targetBytes : Nat}
    (left : first.TargetMutationFrame second targetAddress targetBytes)
    (right : second.TargetMutationFrame third targetAddress targetBytes) :
    first.TargetMutationFrame third targetAddress targetBytes := by
  refine {
    cursor := right.cursor.trans left.cursor
    memorySize := right.memorySize.trans left.memorySize
    targetHeader := right.targetHeader.trans left.targetHeader
    other := ?_ }
  intro otherAddress otherBytes disjoint
  have leftFrame := left.other otherAddress otherBytes disjoint
  have rightFrame := right.other otherAddress otherBytes disjoint
  exact {
    cursor := rightFrame.cursor.trans leftFrame.cursor
    memorySize := rightFrame.memorySize.trans leftFrame.memorySize
    readByte := fun offset within =>
      (rightFrame.readByte offset within).trans (leftFrame.readByte offset within) }

theorem MemoryState.TargetMutationFrame.targetLiveHeader
    {before after : MemoryState} {targetAddress : Word32} {targetBytes : Nat}
    (frame : before.TargetMutationFrame after targetAddress targetBytes) :
    after.readLiveHeader targetAddress = before.readLiveHeader targetAddress := by
  unfold MemoryState.readLiveHeader
  rw [frame.targetHeader, frame.memorySize]

/-- A mutation framed inside a logical target prefix is also framed by any
larger retained physical extent for the same allocation. -/
theorem MemoryState.TargetMutationFrame.widen
    {before after : MemoryState} {targetAddress : Word32}
    {targetBytes largerBytes : Nat}
    (frame : before.TargetMutationFrame after targetAddress targetBytes)
    (contained : targetBytes ≤ largerBytes) :
    before.TargetMutationFrame after targetAddress largerBytes := by
  refine ⟨frame.cursor, frame.memorySize, frame.targetHeader, ?_⟩
  intro otherAddress otherBytes disjoint
  apply frame.other
  rcases disjoint with targetBefore | otherBefore
  · exact .inl (Nat.le_trans (Nat.add_le_add_left contained targetAddress.value)
      targetBefore)
  · exact .inr otherBefore

/-- A checked 64-bit payload write wholly inside the target allocation
provides the generic target-mutation frame. -/
theorem MemoryState.TargetMutationFrame.ofWriteUInt64
    {before after : MemoryState} {targetAddress : Word32} {targetBytes : Nat}
    {offset : Nat} {value : UInt64} {memory : LinearMemory}
    (resultEq : after = { before with memory })
    (writeInBounds : offset + 7 < before.memory.size)
    (written : before.memory.writeUInt64 offset value = .ok memory)
    (afterHeader : targetAddress.value + headerBytes ≤ offset)
    (insideTarget : offset + 8 ≤ targetAddress.value + targetBytes) :
    before.TargetMutationFrame after targetAddress targetBytes := by
  subst after
  have memorySize : memory.size = before.memory.size :=
    LinearMemory.size_of_writeUInt64_eq_ok before.memory memory offset value
      writeInBounds written
  have headerFrame : before.AllocationFrame ({ before with memory } : MemoryState)
      targetAddress headerBytes := by
    refine ⟨rfl, memorySize, ?_⟩
    intro byte byteWithin
    apply LinearMemory.readByte_of_writeUInt64_eq_ok_other before.memory memory
      offset value writeInBounds written
    left
    omega
  refine ⟨rfl, memorySize, headerFrame.readHeader (by omega), ?_⟩
  intro otherAddress otherBytes disjoint
  refine ⟨rfl, memorySize, ?_⟩
  intro byte byteWithin
  apply LinearMemory.readByte_of_writeUInt64_eq_ok_other before.memory memory
    offset value writeInBounds written
  rcases disjoint with targetBefore | otherBefore
  · right
    omega
  · left
    omega

/-- A checked 32-bit payload write wholly inside the target allocation
provides the generic target-mutation frame. -/
theorem MemoryState.TargetMutationFrame.ofWriteUInt32
    {before after : MemoryState} {targetAddress : Word32} {targetBytes : Nat}
    {offset : Nat} {value : UInt32} {memory : LinearMemory}
    (resultEq : after = { before with memory })
    (writeInBounds : offset + 3 < before.memory.size)
    (written : before.memory.writeUInt32 offset value = .ok memory)
    (afterHeader : targetAddress.value + headerBytes ≤ offset)
    (insideTarget : offset + 4 ≤ targetAddress.value + targetBytes) :
    before.TargetMutationFrame after targetAddress targetBytes := by
  subst after
  obtain ⟨actual, actualWrite, memorySize, _, _, _, _, byteFrame⟩ :=
    LinearMemory.writeUInt32_spec before.memory offset value writeInBounds
  rw [actualWrite] at written
  have memoryEq := Except.ok.inj written
  subst memory
  have headerFrame : before.AllocationFrame ({ before with memory := actual } : MemoryState)
      targetAddress headerBytes := by
    refine ⟨rfl, memorySize, ?_⟩
    intro byte byteWithin
    exact byteFrame (targetAddress.value + byte) (by omega) (by omega) (by omega)
      (by omega)
  refine ⟨rfl, memorySize, headerFrame.readHeader (by omega), ?_⟩
  intro otherAddress otherBytes disjoint
  refine ⟨rfl, memorySize, ?_⟩
  intro byte byteWithin
  apply byteFrame (otherAddress.value + byte) <;> omega

/-- A checked 16-bit payload write wholly inside the target allocation
provides the generic target-mutation frame. -/
theorem MemoryState.TargetMutationFrame.ofWriteUInt16
    {before after : MemoryState} {targetAddress : Word32} {targetBytes : Nat}
    {offset : Nat} {value : UInt16} {memory : LinearMemory}
    (resultEq : after = { before with memory })
    (writeInBounds : offset + 1 < before.memory.size)
    (written : before.memory.writeUInt16 offset value = .ok memory)
    (afterHeader : targetAddress.value + headerBytes ≤ offset)
    (insideTarget : offset + 2 ≤ targetAddress.value + targetBytes) :
    before.TargetMutationFrame after targetAddress targetBytes := by
  subst after
  obtain ⟨actual, actualWrite, memorySize, _, _, byteFrame⟩ :=
    LinearMemory.writeUInt16_spec before.memory offset value writeInBounds
  rw [actualWrite] at written
  have memoryEq := Except.ok.inj written
  subst memory
  have headerFrame : before.AllocationFrame ({ before with memory := actual } : MemoryState)
      targetAddress headerBytes := by
    refine ⟨rfl, memorySize, ?_⟩
    intro byte byteWithin
    exact byteFrame (targetAddress.value + byte) (by omega) (by omega)
  refine ⟨rfl, memorySize, headerFrame.readHeader (by omega), ?_⟩
  intro otherAddress otherBytes disjoint
  refine ⟨rfl, memorySize, ?_⟩
  intro byte byteWithin
  apply byteFrame (otherAddress.value + byte) <;> omega

/-- A checked byte payload write wholly inside the target allocation provides
the generic target-mutation frame. -/
theorem MemoryState.TargetMutationFrame.ofWriteByte
    {before after : MemoryState} {targetAddress : Word32} {targetBytes : Nat}
    {offset : Nat} {value : UInt8} {memory : LinearMemory}
    (resultEq : after = { before with memory })
    (writeInBounds : offset < before.memory.size)
    (written : before.memory.writeByte offset value = .ok memory)
    (afterHeader : targetAddress.value + headerBytes ≤ offset)
    (insideTarget : offset + 1 ≤ targetAddress.value + targetBytes) :
    before.TargetMutationFrame after targetAddress targetBytes := by
  subst after
  unfold LinearMemory.writeByte at written
  rw [dif_pos writeInBounds] at written
  have memoryEq := Except.ok.inj written
  subst memory
  have memorySize : (before.memory.set offset value writeInBounds).size =
      before.memory.size := by simp
  have headerFrame : before.AllocationFrame
      ({ before with memory := before.memory.set offset value writeInBounds } : MemoryState)
      targetAddress headerBytes := by
    refine ⟨rfl, memorySize, ?_⟩
    intro byte byteWithin
    exact LinearMemory.readByte_set_other before.memory offset
      (targetAddress.value + byte) value writeInBounds (by omega)
  refine ⟨rfl, memorySize, headerFrame.readHeader (by omega), ?_⟩
  intro otherAddress otherBytes disjoint
  refine ⟨rfl, memorySize, ?_⟩
  intro byte byteWithin
  exact LinearMemory.readByte_set_other before.memory offset
    (otherAddress.value + byte) value writeInBounds (by omega)

/-- A successful 64-bit payload write below the allocation frontier preserves
the zero suffix and therefore the complete frontier invariant. -/
theorem MemoryState.FrontierInvariant.writeUInt64
    {state : MemoryState} {memory : LinearMemory} {offset : Nat} {value : UInt64}
    (valid : state.FrontierInvariant)
    (beforeFrontier : offset + 8 ≤ state.heapCursor)
    (written : state.memory.writeUInt64 offset value = .ok memory) :
    ({ state with memory } : MemoryState).FrontierInvariant := by
  have writeInBounds : offset + 7 < state.memory.size :=
    Nat.lt_of_lt_of_le (by omega) valid.cursorInBounds
  have memorySize := LinearMemory.size_of_writeUInt64_eq_ok state.memory memory
    offset value writeInBounds written
  refine {
    cursorAligned := valid.cursorAligned
    cursorInBounds := by simpa [memorySize] using valid.cursorInBounds
    unusedZero := ?_ }
  intro byte afterCursor finalInBounds
  change state.heapCursor ≤ byte at afterCursor
  change byte < memory.size at finalInBounds
  have oldInBounds : byte < state.memory.size := by
    rw [← memorySize]
    exact finalInBounds
  have oldZero := valid.unusedZero byte afterCursor oldInBounds
  have framed := LinearMemory.readByte_of_writeUInt64_eq_ok_other state.memory
    memory offset value writeInBounds written byte (.inr (by omega))
  cases memoryByte : memory[byte]? with
  | none => simp [LinearMemory.readByte, memoryByte, oldZero] at framed
  | some actual =>
      simp [LinearMemory.readByte, memoryByte, oldZero] at framed
      subst actual
      rfl

/-- A successful 32-bit payload write below the allocation frontier preserves
the zero suffix and therefore the complete frontier invariant. -/
theorem MemoryState.FrontierInvariant.writeUInt32
    {state : MemoryState} {memory : LinearMemory} {offset : Nat} {value : UInt32}
    (valid : state.FrontierInvariant)
    (beforeFrontier : offset + 4 ≤ state.heapCursor)
    (written : state.memory.writeUInt32 offset value = .ok memory) :
    ({ state with memory } : MemoryState).FrontierInvariant := by
  have writeInBounds : offset + 3 < state.memory.size :=
    Nat.lt_of_lt_of_le (by omega) valid.cursorInBounds
  obtain ⟨actual, actualWrite, memorySize, _, _, _, _, byteFrame⟩ :=
    LinearMemory.writeUInt32_spec state.memory offset value writeInBounds
  rw [actualWrite] at written
  have memoryEq := Except.ok.inj written
  subst memory
  refine {
    cursorAligned := valid.cursorAligned
    cursorInBounds := by simpa [memorySize] using valid.cursorInBounds
    unusedZero := ?_ }
  intro byte afterCursor finalInBounds
  change state.heapCursor ≤ byte at afterCursor
  change byte < actual.size at finalInBounds
  have oldInBounds : byte < state.memory.size := by
    rw [← memorySize]
    exact finalInBounds
  have oldZero := valid.unusedZero byte afterCursor oldInBounds
  have framed := byteFrame byte (by omega) (by omega) (by omega) (by omega)
  cases actualByte : actual[byte]? with
  | none => simp [LinearMemory.readByte, actualByte, oldZero] at framed
  | some value =>
      simp [LinearMemory.readByte, actualByte, oldZero] at framed
      subst value
      rfl

/-- A successful 16-bit payload write below the allocation frontier preserves
the zero suffix and therefore the complete frontier invariant. -/
theorem MemoryState.FrontierInvariant.writeUInt16
    {state : MemoryState} {memory : LinearMemory} {offset : Nat} {value : UInt16}
    (valid : state.FrontierInvariant)
    (beforeFrontier : offset + 2 ≤ state.heapCursor)
    (written : state.memory.writeUInt16 offset value = .ok memory) :
    ({ state with memory } : MemoryState).FrontierInvariant := by
  have writeInBounds : offset + 1 < state.memory.size :=
    Nat.lt_of_lt_of_le (by omega) valid.cursorInBounds
  obtain ⟨actual, actualWrite, memorySize, _, _, byteFrame⟩ :=
    LinearMemory.writeUInt16_spec state.memory offset value writeInBounds
  rw [actualWrite] at written
  have memoryEq := Except.ok.inj written
  subst memory
  refine {
    cursorAligned := valid.cursorAligned
    cursorInBounds := by simpa [memorySize] using valid.cursorInBounds
    unusedZero := ?_ }
  intro byte afterCursor finalInBounds
  change state.heapCursor ≤ byte at afterCursor
  change byte < actual.size at finalInBounds
  have oldInBounds : byte < state.memory.size := by
    rw [← memorySize]
    exact finalInBounds
  have oldZero := valid.unusedZero byte afterCursor oldInBounds
  have framed := byteFrame byte (by omega) (by omega)
  cases actualByte : actual[byte]? with
  | none => simp [LinearMemory.readByte, actualByte, oldZero] at framed
  | some value =>
      simp [LinearMemory.readByte, actualByte, oldZero] at framed
      subst value
      rfl

/-- A successful byte payload write below the allocation frontier preserves
the zero suffix and therefore the complete frontier invariant. -/
theorem MemoryState.FrontierInvariant.writeByte
    {state : MemoryState} {memory : LinearMemory} {offset : Nat} {value : UInt8}
    (valid : state.FrontierInvariant)
    (beforeFrontier : offset + 1 ≤ state.heapCursor)
    (written : state.memory.writeByte offset value = .ok memory) :
    ({ state with memory } : MemoryState).FrontierInvariant := by
  have writeInBounds : offset < state.memory.size :=
    Nat.lt_of_lt_of_le (by omega) valid.cursorInBounds
  unfold LinearMemory.writeByte at written
  rw [dif_pos writeInBounds] at written
  have memoryEq := Except.ok.inj written
  subst memory
  refine {
    cursorAligned := valid.cursorAligned
    cursorInBounds := by simpa using valid.cursorInBounds
    unusedZero := ?_ }
  intro byte afterCursor finalInBounds
  change state.heapCursor ≤ byte at afterCursor
  change byte < (state.memory.set offset value writeInBounds).size at finalInBounds
  have oldInBounds : byte < state.memory.size := by simpa using finalInBounds
  have oldZero := valid.unusedZero byte afterCursor oldInBounds
  have framed := LinearMemory.readByte_set_other state.memory offset byte value
    writeInBounds (by omega)
  cases actualByte : (state.memory.set offset value writeInBounds)[byte]? with
  | none => simp [LinearMemory.readByte, actualByte, oldZero] at framed
  | some actual =>
      simp [LinearMemory.readByte, actualByte, oldZero] at framed
      subst actual
      rfl

/-- A target-local payload mutation preserves the retained allocation word of
every mapped semantic location. The target header is unchanged by definition;
descriptor disjointness places every other mapped allocation inside the
frame's preserved regions. -/
theorem LiveHeapRel.mappedHeaderCapacity_of_targetMutation
    {before after : MemoryState} {witness : RefinementWitness}
    {runtime : RuntimeState} {targetAddress : Word32}
    {targetDescriptor : AllocationDescriptor} {targetHeader : Header}
    (related : LiveHeapRel before witness runtime)
    (targetFound :
      witness.descriptors.lookup? targetAddress = some targetDescriptor)
    (targetRead :
      Header.read before.memory targetAddress = .ok targetHeader)
    (frame : before.TargetMutationFrame after targetAddress
      targetHeader.allocationBytes.toNat) :
    MappedHeaderCapacityTransport before after witness := by
  intro address location header mapped headerRead owned
  obtain ⟨cell, _, cellRelated⟩ :=
    related.concreteToSemantic location address mapped
  obtain ⟨descriptor, descriptorFound⟩ := cellRelated.descriptor
  by_cases different : targetAddress.value ≠ address.value
  · obtain ⟨regionHeader, regionRead, minimum, _, _⟩ :=
      related.descriptorRegion address descriptor descriptorFound
    rw [headerRead] at regionRead
    have regionHeaderEq := Except.ok.inj regionRead
    subst regionHeader
    have disjoint := related.descriptorDisjoint targetAddress address
      targetDescriptor descriptor targetFound descriptorFound different
        targetHeader header targetRead headerRead
    have allocationFrame :=
      frame.other address header.allocationBytes.toNat disjoint
    exact ⟨header, by
      rw [allocationFrame.readHeader minimum]
      exact headerRead,
      rfl, by
        rw [frame.cursor]
        exact owned⟩
  · have sameValue : targetAddress.value = address.value := by omega
    have sameAddress : targetAddress = address := by
      cases targetAddress
      cases address
      simp_all
    subst address
    rw [targetRead] at headerRead
    have headerEq := Except.ok.inj headerRead
    subst header
    exact ⟨targetHeader, by
      rw [frame.targetHeader]
      exact targetRead,
      rfl, by
        rw [frame.cursor]
        exact owned⟩

/-- A target-mutation frame preserves the descriptor-region and pairwise
disjointness invariants for the complete concrete heap. -/
theorem LiveHeapRel.descriptorSpatial_of_targetMutation
    {before after : MemoryState} {witness : RefinementWitness}
    {runtime : RuntimeState} {targetAddress : Word32}
    {targetDescriptor : AllocationDescriptor} {targetHeader : Header}
    (related : LiveHeapRel before witness runtime)
    (targetFound : witness.descriptors.lookup? targetAddress = some targetDescriptor)
    (targetRead : Header.read before.memory targetAddress = .ok targetHeader)
    (frame : before.TargetMutationFrame after targetAddress
      targetHeader.allocationBytes.toNat) :
    (∀ address descriptor,
      witness.descriptors.lookup? address = some descriptor →
      ∃ header,
        Header.read after.memory address = .ok header ∧
        headerBytes ≤ header.allocationBytes.toNat ∧
        header.allocationBytes.toNat % target.heapAlignment = 0 ∧
        address.value + header.allocationBytes.toNat ≤ after.heapCursor) ∧
    (∀ left right leftDescriptor rightDescriptor,
      witness.descriptors.lookup? left = some leftDescriptor →
      witness.descriptors.lookup? right = some rightDescriptor →
      left.value ≠ right.value →
      ∀ leftHeader rightHeader,
        Header.read after.memory left = .ok leftHeader →
        Header.read after.memory right = .ok rightHeader →
        left.value + leftHeader.allocationBytes.toNat ≤ right.value ∨
          right.value + rightHeader.allocationBytes.toNat ≤ left.value) := by
  have wordEq : ∀ left right : Word32, left.value = right.value → left = right := by
    intro left right equal
    cases left
    cases right
    simp_all
  obtain ⟨regionHeader, regionRead, targetMinimum, targetAligned, targetExtent⟩ :=
    related.descriptorRegion targetAddress targetDescriptor targetFound
  rw [targetRead] at regionRead
  have regionHeaderEq := Except.ok.inj regionRead
  subst regionHeader
  have targetReadAfter : Header.read after.memory targetAddress = .ok targetHeader := by
    rw [frame.targetHeader]
    exact targetRead
  have otherFrame : ∀ other otherDescriptor,
      witness.descriptors.lookup? other = some otherDescriptor →
      targetAddress.value ≠ other.value →
      ∀ otherHeader,
        Header.read before.memory other = .ok otherHeader →
        before.AllocationFrame after other otherHeader.allocationBytes.toNat := by
    intro other otherDescriptor otherFound different otherHeader otherRead
    have disjoint := related.descriptorDisjoint targetAddress other
      targetDescriptor otherDescriptor targetFound otherFound different
        targetHeader otherHeader targetRead otherRead
    exact frame.other other otherHeader.allocationBytes.toNat disjoint
  refine ⟨?_, ?_⟩
  · intro address descriptor found
    by_cases isTarget : targetAddress.value = address.value
    · have addressEq : address = targetAddress :=
        wordEq address targetAddress isTarget.symm
      subst address
      exact ⟨targetHeader, targetReadAfter, targetMinimum, targetAligned, by
        rw [frame.cursor]
        exact targetExtent⟩
    · obtain ⟨header, headerRead, minimum, aligned, extent⟩ :=
        related.descriptorRegion address descriptor found
      have allocationFrame := otherFrame address descriptor found isTarget header
        headerRead
      exact ⟨header, by rw [allocationFrame.readHeader minimum]; exact headerRead,
        minimum, aligned, by rw [allocationFrame.cursor]; exact extent⟩
  · intro left right leftDescriptor rightDescriptor leftFound rightFound different
      leftHeader rightHeader leftRead rightRead
    by_cases leftTarget : targetAddress.value = left.value
    · by_cases rightTarget : targetAddress.value = right.value
      · exact False.elim (different (leftTarget.symm.trans rightTarget))
      · have leftEq : left = targetAddress :=
          wordEq left targetAddress leftTarget.symm
        subst left
        rw [targetReadAfter] at leftRead
        have leftHeaderEq := Except.ok.inj leftRead
        subst leftHeader
        obtain ⟨oldRightHeader, oldRightRead, rightMinimum, _, _⟩ :=
          related.descriptorRegion right rightDescriptor rightFound
        have rightFrame := otherFrame right rightDescriptor rightFound rightTarget
          oldRightHeader oldRightRead
        rw [rightFrame.readHeader rightMinimum] at rightRead
        exact related.descriptorDisjoint targetAddress right targetDescriptor
          rightDescriptor targetFound rightFound rightTarget targetHeader rightHeader
            targetRead rightRead
    · by_cases rightTarget : targetAddress.value = right.value
      · have rightEq : right = targetAddress :=
          wordEq right targetAddress rightTarget.symm
        subst right
        rw [targetReadAfter] at rightRead
        have rightHeaderEq := Except.ok.inj rightRead
        subst rightHeader
        obtain ⟨oldLeftHeader, oldLeftRead, leftMinimum, _, _⟩ :=
          related.descriptorRegion left leftDescriptor leftFound
        have leftFrame := otherFrame left leftDescriptor leftFound leftTarget
          oldLeftHeader oldLeftRead
        rw [leftFrame.readHeader leftMinimum] at leftRead
        exact related.descriptorDisjoint left targetAddress leftDescriptor
          targetDescriptor leftFound targetFound (Ne.symm leftTarget) leftHeader
            targetHeader leftRead targetRead
      · obtain ⟨oldLeftHeader, oldLeftRead, leftMinimum, _, _⟩ :=
          related.descriptorRegion left leftDescriptor leftFound
        obtain ⟨oldRightHeader, oldRightRead, rightMinimum, _, _⟩ :=
          related.descriptorRegion right rightDescriptor rightFound
        have leftFrame := otherFrame left leftDescriptor leftFound leftTarget
          oldLeftHeader oldLeftRead
        have rightFrame := otherFrame right rightDescriptor rightFound rightTarget
          oldRightHeader oldRightRead
        rw [leftFrame.readHeader leftMinimum] at leftRead
        rw [rightFrame.readHeader rightMinimum] at rightRead
        exact related.descriptorDisjoint left right leftDescriptor rightDescriptor
          leftFound rightFound different leftHeader rightHeader leftRead rightRead

/-- One target-allocation mutation frame plus a new target-cell relation is
enough to perform the matching semantic replacement and rebuild the complete
whole-heap refinement. -/
theorem LiveHeapRel.setCell_of_targetMutation
    {before after : MemoryState} {witness : RefinementWitness}
    {runtime : RuntimeState} {location : Location} {address : Word32}
    {cell replacement : HeapCell} {targetDescriptor : AllocationDescriptor}
    {targetHeader : Header}
    (related : LiveHeapRel before witness runtime)
    (mapped : witness.locations.lookup? location = some address)
    (found : findCell? runtime.heap location = some cell)
    (targetFound : witness.descriptors.lookup? address = some targetDescriptor)
    (targetRead : Header.read before.memory address = .ok targetHeader)
    (frame : before.TargetMutationFrame after address
      targetHeader.allocationBytes.toNat)
    (finalValid : after.FrontierInvariant)
    (targetRelated : CellRel after witness address replacement) :
    ∃ nextRuntime,
      setCell runtime location replacement = .ok nextRuntime ∧
      LiveHeapRel after witness nextRuntime := by
  obtain ⟨descriptorRegion, descriptorDisjoint⟩ :=
    related.descriptorSpatial_of_targetMutation targetFound targetRead frame
  have wordEq : ∀ left right : Word32, left.value = right.value → left = right := by
    intro left right equal
    cases left
    cases right
    simp_all
  have cellFrame : ∀ other otherAddress otherCell,
      other ≠ location →
      findCell? runtime.heap other = some otherCell →
      witness.locations.lookup? other = some otherAddress →
      CellRel before witness otherAddress otherCell →
      CellRel after witness otherAddress otherCell := by
    intro other otherAddress otherCell otherNe foundOther mappedOther otherRelated
    obtain ⟨otherDescriptor, otherDescriptorFound⟩ := otherRelated.descriptor
    have different : address.value ≠ otherAddress.value := by
      intro equal
      have addressEq : address = otherAddress := wordEq address otherAddress equal
      subst otherAddress
      have locationEq := related.witnessWellFormed.locationInjective location other
        address mapped mappedOther
      exact otherNe locationEq.symm
    obtain ⟨otherHeader, otherHeaderRead, otherMinimum, _, _⟩ :=
      related.descriptorRegion otherAddress otherDescriptor otherDescriptorFound
    have disjoint := related.descriptorDisjoint address otherAddress
      targetDescriptor otherDescriptor targetFound otherDescriptorFound different
        targetHeader otherHeader targetRead otherHeaderRead
    have allocationFrame := frame.other otherAddress
      otherHeader.allocationBytes.toNat disjoint
    exact otherRelated.allocationFrame otherHeaderRead allocationFrame
  have promotedFrame : ∀ payload other,
      witness.promotedTags.Contains payload other →
      PromotedTagRel after witness payload other := by
    intro payload other promotedMapped
    have promoted := related.promoted payload other promotedMapped
    obtain ⟨promotedHeader, promotedHeaderRead, _, _, _, _, _, _⟩ :=
      promoted.header
    obtain ⟨_, promotedRawRead, _, promotedMinimum, _, _⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts before other promotedHeader
        promotedHeaderRead
    have differentWord : address ≠ other :=
      related.witnessWellFormed.locationPromotionDisjoint location payload address
        other mapped promotedMapped
    have different : address.value ≠ other.value := by
      intro equal
      exact differentWord (wordEq address other equal)
    have disjoint := related.descriptorDisjoint address other targetDescriptor
      (.promotedTag payload) targetFound promoted.descriptor different targetHeader
        promotedHeader targetRead promotedRawRead
    have allocationFrame := frame.other other
      promotedHeader.allocationBytes.toNat disjoint
    exact promoted.allocationFrame promotedHeaderRead allocationFrame
  have replacementFinite :
      replacement.live = true → replacement.rc ≤ stickyRefCountThreshold := by
    intro replacementLive
    have liveTarget := targetRelated.live_of_eq_true replacementLive
    obtain ⟨afterHeader, afterHeaderRead, afterRefCount, _⟩ :=
      liveTarget.sharingHeader
    rw [frame.targetLiveHeader] at afterHeaderRead
    obtain ⟨mappedCell, mappedFound, cellRelation⟩ :=
      related.concreteToSemantic location address mapped
    rw [found] at mappedFound
    have cellEq := Option.some.inj mappedFound
    subst mappedCell
    cases cellRelation with
    | live beforeLive =>
        obtain ⟨beforeHeader, beforeHeaderRead, beforeRefCount, _⟩ :=
          beforeLive.sharingHeader
        rw [afterHeaderRead] at beforeHeaderRead
        have headerEq := Except.ok.inj beforeHeaderRead
        rw [← afterRefCount, headerEq, beforeRefCount]
        exact related.finiteRefCounts location cell found beforeLive.live_eq_true
    | dead _ _ _ deadCell =>
        rw [deadCell.readLiveHeader_eq] at afterHeaderRead
        contradiction
  exact related.setCell_of_frames mapped found frame.cursor finalValid targetRelated
    descriptorRegion descriptorDisjoint cellFrame promotedFrame replacementFinite

end Fir.Wasm.Concrete
