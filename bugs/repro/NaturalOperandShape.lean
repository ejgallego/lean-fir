import Fir.Compiler.ReuseBoundary
import Fir.Wasm.Concrete.SpecHeapFrame
import Fir.Wasm.Concrete.SpecHeapCanonicalAlloc
import Fir.Wasm.Concrete.HeapRefinement
import FirTalos.Binary.BinaryModel
import Fir.Compiler.PrimitiveTable
import FirTalos.Binary.ExternalOperations
import Fir.Validation.LCNF
import Lean.Elab.Command

set_option autoImplicit false

namespace FirTalos.Linking.NatBinaryGap

open Fir.Compiler.Contract
open Fir.Compiler.Primitives
open Fir.Wasm.Concrete
open Fir.Wasm.Concrete.SpecHeap
open Fir.LeanIR
open FirTalos.Binary.BinaryModel

private def badValue : Nat := 2147483648
private def badLimbs : List UInt64 := [UInt64.ofNat badValue, 0]

private theorem readNaturalFromHeader {state : MemoryState} {address : Word32}
    {value : Nat} {header : Header}
    (heap : address.classify = .heap)
    (headerRead : state.readLiveHeader address = .ok header)
    (kind : header.kind = .natural)
    (marker : header.aux0 = bigNaturalMarker)
    (limbs : readNaturalLimbs state.memory address.value 0 header.aux1.toNat = .ok value) :
    readNatural state address = .ok value := by
  have kindOk : (header.kind == ObjectKind.natural) = true := by
    rw [kind]
    rfl
  have markerOk : (header.aux0 == bigNaturalMarker) = true := beq_iff_eq.mpr marker
  unfold readNatural
  simp only [heap, ↓reduceIte, Bind.bind, Except.bind]
  rw [headerRead]
  simp only [liftMemory]
  simp [kindOk, markerOk, limbs]

private def emptyAt (base : Nat) : MemoryState :=
  { memory := Array.replicate (base + 48) 0, heapCursor := base }

private theorem emptyAt_frontier (base : Nat) (aligned : base % 8 = 0) :
    (emptyAt base).FrontierInvariant := by
  refine {
    cursorAligned := ?_
    cursorInBounds := ?_
    unusedZero := ?_ }
  · simpa [emptyAt, target] using aligned
  · simp [emptyAt]
  · intro byte afterCursor inBounds
    change base ≤ byte at afterCursor
    simp only [emptyAt, Array.size_replicate] at inBounds
    change (Array.replicate (base + 48) (0 : UInt8))[byte]? = some 0
    simp [inBounds]

private theorem emptyAt_heapRel (tables : ClosureTables) (base : Nat)
    (positive : 0 < base) (aligned : base % 8 = 0) :
    HeapRel tables (#[] : Spec.Heap .bits32) (emptyAt base) AddrMap.empty := by
  refine {
    frontier := emptyAt_frontier base aligned
    cursorPos := positive
    domainBound := ?_
    live := ?_
    disjoint := ?_ }
  · intro _ _ mapped
    simp [AddrMap.empty] at mapped
  · intro _ _ present
    simp at present
  · intro _ _ _ _ _ _ _ _ _ distinct
    simp at distinct

private theorem emptyAt_canonical (base : Nat) :
    CanonicalFrom 0 (#[] : Spec.Heap .bits32) (emptyAt base) AddrMap.empty := by
  refine ⟨Nat.zero_le _, ?_⟩
  intro loc cell addr hdr atCell live mapped read
  simp at atCell

/-- A two-limb natural can satisfy the binary start relation even though the
resident natural decision rejects its leading zero limb. -/
theorem binary_noncanonical_natural_witness (art : BinaryArtifact)
    (fits : linkedReportFinish art.linked + floorBytes < wordModulus) :
    ∃ (mem : MemoryState) (addrMap : AddrMap) (address : Word32),
      binaryHeapRel art (#[( { object := .natural (2 ^ 31) } : Spec.HeapCell .bits32)]) mem addrMap ∧
      addrMap 0 = some address ∧
      address.value = linkedReportFinish art.linked ∧
      readNatural mem address = .ok (2 ^ 31) ∧
      ∃ header,
        mem.readLiveHeader address = .ok header ∧
        header.aux1.toNat = 2 ∧
        header.aux2 = 0 ∧
        header.aux3 = 0 ∧
        header.allocationBytes.toNat = 48 ∧
        mem.memory.readUInt64 (address.value + headerBytes + naturalLimbBytes) = .ok 0 ∧
        ¬ ∃ other, NaturalValidatorAdmission mem address (2 ^ 31) other := by
  let base := linkedReportFinish art.linked
  let start := emptyAt base
  let payloadBytes := naturalLimbBytes * badLimbs.length
  have basePositive : 0 < base := linkedReportFinish_pos art.linked
  have baseAligned : base % 8 = 0 := by
    exact linkedReportFinish_mod art.linked
  have startFrontier : start.FrontierInvariant := by
    simpa [start] using emptyAt_frontier base baseAligned
  have budget : start.AddressSpaceBudget (align8 (headerBytes + payloadBytes)) := by
    refine ⟨?_, ?_⟩
    · simpa [start, emptyAt] using basePositive
    · have floorLarge : align8 (headerBytes + payloadBytes) ≤ floorBytes := by
        norm_num [payloadBytes, badLimbs, naturalLimbBytes, headerBytes, align8,
          floorBytes]
      exact Nat.le_trans (Nat.add_le_add_left floorLarge base) (by
        simpa [start, emptyAt, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          (show base + floorBytes < wordModulus from fits).le)
  have capacity : start.AllocationCapacity (align8 (headerBytes + payloadBytes)) := by
    simpa [MemoryState.AllocationCapacity] using budget
  obtain ⟨middle, address, allocated⟩ :=
    MemoryState.allocateObject_eq_ok_of_capacity start .natural payloadBytes false
      bigNaturalMarker (UInt32.ofNat badLimbs.length) 0 0
      (by simpa [start, emptyAt, target] using baseAligned) capacity
  have middleFrontier := startFrontier.allocateObject allocated
  have addressEq : address.value = base := by
    simpa [start, emptyAt] using startFrontier.allocateObject_address allocated
  have limbBound : address.value + headerBytes + naturalLimbBytes * badLimbs.length ≤
      middle.memory.size := by
    have cursor := middleFrontier.cursorInBounds
    rw [MemoryState.allocateObject_extent allocated] at cursor
    have aligned : align8 (headerBytes + payloadBytes) = headerBytes + payloadBytes := by
      norm_num [payloadBytes, badLimbs, naturalLimbBytes, headerBytes, align8]
    rw [aligned] at cursor
    rw [addressEq] at cursor ⊢
    simp [payloadBytes, badLimbs, naturalLimbBytes, headerBytes] at cursor ⊢
    omega
  obtain ⟨memory, written, writePost⟩ :=
    writeNaturalLimbs_spec middle.memory address.value 0 badLimbs limbBound
  let final : MemoryState := { middle with memory }
  let header := Header.forAllocation .natural (align8 (headerBytes + payloadBytes))
    false bigNaturalMarker (UInt32.ofNat badLimbs.length) 0 0
  have middleHeader : middle.readLiveHeader address = .ok header := by
    exact MemoryState.readLiveHeader_of_allocateObject_eq_ok start middle .natural
      payloadBytes false bigNaturalMarker (UInt32.ofNat badLimbs.length) 0 0 address allocated
  have headerRead : final.readLiveHeader address = .ok header := by
    change ({ middle with memory := memory } : MemoryState).readLiveHeader address = .ok header
    rw [MemoryState.readLiveHeader_of_writeNaturalLimbs middle memory address badLimbs
      writePost]
    exact middleHeader
  have decoded : readNaturalLimbs memory address.value 0 badLimbs.length = .ok badValue := by
    rw [readNaturalLimbs_of_write_eq_ok middle.memory memory address.value 0 badLimbs
      limbBound written]
    norm_num [naturalLimbsValue, badLimbs, badValue, UInt64.toNat_ofNat']
  have countLt : badLimbs.length < UInt32.size := by decide
  have headerCount : header.aux1.toNat = badLimbs.length := by
    change (UInt32.ofNat badLimbs.length).toNat = badLimbs.length
    exact UInt32.toNat_ofNat_of_lt' countLt
  have addressHeap : address.classify = .heap :=
    (MemoryState.PrefixExtension.readLiveHeader_facts middle address header middleHeader).1
  have naturalRead : readNatural final address = .ok badValue :=
    readNaturalFromHeader addressHeap headerRead rfl rfl (by
      rw [headerCount]
      simpa [header, payloadBytes] using decoded)
  let heap : Spec.Heap .bits32 :=
    (Spec.alloc (#[] : Spec.Heap .bits32) (.natural badValue)).1
  let addresses : AddrMap := AddrMap.empty.extend 0 address
  have cell : CellRel (ClosureTables.ofModule art.source) final addresses address
      { object := .natural badValue } := by
    refine ⟨header, headerRead, ?_, ?_, ?_⟩
    · have extent := MemoryState.allocateObject_extent allocated
      rw [show final.heapCursor = middle.heapCursor by rfl, extent]
      have allocBytes : header.allocationBytes.toNat = 48 := by
        have aligned : align8 (headerBytes + payloadBytes) = 48 := by
          norm_num [payloadBytes, badLimbs, naturalLimbBytes, headerBytes, align8]
        change (UInt32.ofNat (align8 (headerBytes + payloadBytes))).toNat = 48
        rw [aligned]
        exact UInt32.toNat_ofNat_of_lt' (by decide)
      rw [allocBytes]
      norm_num [payloadBytes, badLimbs, naturalLimbBytes, headerBytes, align8]
    · exact SpecRcRel.fresh _ _ (by rfl) (by decide) rfl rfl rfl
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · rw [headerCount]
        have allocBytes : header.allocationBytes.toNat = 48 := by
          have aligned : align8 (headerBytes + payloadBytes) = 48 := by
            norm_num [payloadBytes, badLimbs, naturalLimbBytes, headerBytes, align8]
          change (UInt32.ofNat (align8 (headerBytes + payloadBytes))).toNat = 48
          rw [aligned]
          exact UInt32.toNat_ofNat_of_lt' (by decide)
        rw [allocBytes]
        norm_num [badLimbs, naturalLimbBytes, headerBytes]
      · rw [headerCount]
        simpa [payloadBytes] using decoded
  have growth : start.PrefixExtension final := by
    have allocatedGrowth := startFrontier.allocateObject_prefixExtension allocated
    refine ⟨?_, ?_, ?_⟩
    · exact Nat.le_trans allocatedGrowth.cursor (by rfl)
    · rw [show final.memory.size = middle.memory.size by exact writePost.size]
      exact Nat.le_trans allocatedGrowth.memorySize (by omega)
    · intro byte below
      have headerBelow : byte < address.value + headerBytes := by
        rw [addressEq]
        have belowBase : byte < base := by simpa [start, emptyAt] using below
        omega
      rw [writePost.byteFrame byte (Or.inl headerBelow)]
      exact allocatedGrowth.readByte byte (by simpa [start, emptyAt] using below)
  have objectFrontier : final.FrontierInvariant := by
    have next := middleFrontier.writeNaturalLimbs
      (by
        have extent := MemoryState.allocateObject_extent allocated
        rw [extent]
        norm_num [payloadBytes, badLimbs, naturalLimbBytes, headerBytes, align8])
      written
    simpa [final] using next
  have initialRel : HeapRel (ClosureTables.ofModule art.source)
      (#[] : Spec.Heap .bits32) start AddrMap.empty := by
    simpa [start] using emptyAt_heapRel (ClosureTables.ofModule art.source)
      base basePositive baseAligned
  have heapRel : HeapRel (ClosureTables.ofModule art.source) heap final addresses := by
    have allocatedRel := initialRel.alloc objectFrontier growth
      (by rw [addressEq]; exact Nat.le_refl _) addressHeap cell
    simpa [heap, Spec.alloc] using allocatedRel.2.1
  have initialCanonical : CanonicalFrom 0 (#[] : Spec.Heap .bits32) start AddrMap.empty := by
    simpa [start] using emptyAt_canonical base
  have valueRel : SpecValueRel addresses (.word32 address)
      (Spec.alloc (#[] : Spec.Heap .bits32) (.natural badValue)).2 := by
    exact .heap 0 address (by simp [addresses]) addressHeap
  have canonical : CanonicalFrom 0 heap final addresses := by
    simpa [heap, Spec.alloc] using initialCanonical.object initialRel allocated growth
      writePost.size (fun off high => writePost.byteFrame off (Or.inl high))
      (by simpa [addresses] using AddrMap.extend_extends AddrMap.empty 0 address (by rfl))
      valueRel
  have liveMapped : LiveMappedHeapRel (ClosureTables.ofModule art.source)
      heap final addresses := by
    refine ⟨heapRel, ?_⟩
    intro loc addr found
    have locZero : loc = 0 := by
      by_contra ne
      change (if loc = 0 then some address else AddrMap.empty loc) = some addr at found
      have emptyEq : AddrMap.empty loc = some addr := by simpa [ne] using found
      simp [AddrMap.empty] at emptyEq
    subst loc
    refine ⟨{ object := .natural badValue }, ?_, rfl⟩
    · simp [heap, Spec.alloc]
  have cursorEq : final.heapCursor = base + 48 := by
    rw [show final.heapCursor = middle.heapCursor by rfl,
      MemoryState.allocateObject_extent allocated]
    have aligned : align8 (headerBytes + payloadBytes) = 48 := by
      norm_num [payloadBytes, badLimbs, naturalLimbBytes, headerBytes, align8]
    rw [addressEq, aligned]
  have cursorLt : final.heapCursor < wordModulus := by
    rw [cursorEq]
    have floorLarge : 48 ≤ floorBytes := by norm_num [floorBytes]
    omega
  have memorySizeEq : final.memory.size = final.heapCursor := by
    obtain ⟨raw, rawAllocated, headerWrite, rawCursor, _⟩ :=
      MemoryState.allocateObject_header start middle .natural payloadBytes false
        bigNaturalMarker (UInt32.ofNat badLimbs.length) 0 0 address allocated
    have rawPost := MemoryState.allocate_spec start raw
      (align8 (headerBytes + payloadBytes)) address rawAllocated
    have aligned : align8 (headerBytes + payloadBytes) = 48 := by
      norm_num [payloadBytes, badLimbs, naturalLimbBytes, headerBytes, align8]
    have doubleAligned : align8 (align8 (headerBytes + payloadBytes)) = 48 := by
      calc
        _ = align8 (headerBytes + payloadBytes) := align8_align8 _
        _ = 48 := aligned
    have required : align8 start.heapCursor + align8 (align8 (headerBytes + payloadBytes)) =
        start.memory.size := by
      have alignBase : align8 start.heapCursor = base := by
        rw [show start.heapCursor = base by rfl]
        exact align8_eq_of_mod_eq_zero base baseAligned
      rw [alignBase, doubleAligned, show start.memory.size = base + 48 by simp [start, emptyAt]]
    have rawMemory : raw.memory = start.memory := by
      rw [rawPost.memory, required]
      rw [LinearMemory.growToFit]
      split
      · rfl
      · omega
    have rawSize : raw.memory.size = base + 48 := by
      rw [rawMemory]
      simp [start, emptyAt]
    have headerBound : address.value + headerBytes ≤ raw.memory.size := by
      rw [addressEq, rawSize]
      norm_num [headerBytes]
    have middleSize : middle.memory.size = raw.memory.size :=
      Header.write_preserves_size raw.memory middle.memory address
        (Header.forAllocation .natural (align8 (headerBytes + payloadBytes)) false
          bigNaturalMarker (UInt32.ofNat badLimbs.length) 0 0) headerBound headerWrite
    rw [show final.memory.size = middle.memory.size by exact writePost.size, cursorEq]
    rw [middleSize, rawSize]
  have zeroBelow : ∀ n < heapBase, final.memory[n]? = some 0 := by
    intro n below
    have belowBase : n < base := Nat.lt_of_lt_of_le below (linkedReportFinish_ge_heapBase art.linked)
    have frame := writePost.byteFrame n (Or.inl (by rw [addressEq]; omega))
    have allocFrame := startFrontier.allocateObject_prefixExtension allocated
    have old : middle.memory.readByte n = start.memory.readByte n :=
      allocFrame.readByte n (by simpa [start, emptyAt] using belowBase)
    have finalByte : final.memory.readByte n = start.memory.readByte n := by
      simp only [final, LinearMemory.readByte]
      exact frame.trans old
    have startGet : start.memory[n]? = some 0 := by
      simp only [start, emptyAt, Array.getElem?_replicate]
      have inRange : n < base + 48 := by omega
      simp [inRange]
    have byteZero : start.memory.readByte n = .ok 0 := by
      simp only [LinearMemory.readByte, startGet]
    have readEq : final.memory.readByte n = .ok 0 := finalByte.trans byteZero
    change (match final.memory[n]? with
      | some byte => Except.ok byte
      | none => Except.error (MemoryError.outOfBounds n 1 final.memory.size)) = .ok 0 at readEq
    cases get : final.memory[n]? with
    | none => simp [get] at readEq
    | some byte =>
        have byteEq : byte = 0 := by simpa [get] using readEq
        exact congrArg some byteEq
  have binaryRel : binaryHeapRel art heap final addresses := by
    refine ⟨[], ?_⟩
    refine ⟨liveMapped, ?_⟩
    intro fits'
    refine ⟨?_, cursorLt, ?_, ?_, ?_, canonical⟩
    · rw [cursorEq]
      omega
    · rw [memorySizeEq]
      exact Nat.le_of_lt cursorLt
    · intro loc addr found
      have locZero : loc = 0 := by
        by_contra ne
        change (if loc = 0 then some address else AddrMap.empty loc) = some addr at found
        have emptyEq : AddrMap.empty loc = some addr := by simpa [ne] using found
        simp [AddrMap.empty] at emptyEq
      subst loc
      have addrEq : addr = address := by simpa [addresses, AddrMap.extend] using found.symm
      subst addr
      rw [addressEq]
    · exact ReleasedBlocks.empty cursorLt zeroBelow
  have noncanonical : ¬ ∃ other, NaturalValidatorAdmission final address badValue other := by
    intro admitted
    obtain ⟨other, admission⟩ := admitted
    have same : other = header := Except.ok.inj (admission.headerRead.symm.trans headerRead)
    subst other
    have count := admission.limbCount
    have canonicalLen : (naturalLimbs badValue).length = 1 := by
      simp [naturalLimbs, badValue, UInt64.size]
    have mismatch : badLimbs.length = (naturalLimbs badValue).length := by
      rw [← headerCount]
      exact count
    norm_num [badLimbs, canonicalLen] at mismatch
  have topZero : final.memory.readUInt64
      (address.value + headerBytes + naturalLimbBytes) = .ok 0 := by
    have top := writePost.limbAt 1 0 (by simp [badLimbs])
    simpa [final, naturalLimbBytes] using top
  refine ⟨final, addresses, address, ?_, ?_, addressEq, naturalRead, ?_⟩
  · simpa [badValue, heap, Spec.alloc] using binaryRel
  · simp [addresses]
  · exact ⟨header, headerRead, by rw [headerCount]; norm_num [badLimbs], rfl, rfl,
      by
        have aligned : align8 (headerBytes + payloadBytes) = 48 := by
          norm_num [payloadBytes, badLimbs, naturalLimbBytes, headerBytes, align8]
        change (UInt32.ofNat (align8 (headerBytes + payloadBytes))).toNat = 48
        rw [aligned]
        exact UInt32.toNat_ofNat_of_lt' (by decide), topZero, noncanonical⟩

end FirTalos.Linking.NatBinaryGap

#print axioms FirTalos.Linking.NatBinaryGap.binary_noncanonical_natural_witness

namespace FirTalos.Binary.NaturalOperandShape

open Lean Elab Command Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.Primitives FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

@[noinline] def eqZero (x y : @& Nat) : Bool := decide (x = y)

run_cmd do
  let art ← liftCoreM <| withoutModifyingEnv <| Fir.Validation.Lcnf.compileEntry ``eqZero
  let module := Spec.Module.ofProgram art.program
    (fun _ => { initClass := .regular, publicIO := false })
  let .ok _ ← pure (Spec.checkTier1Ownership .bits32 module ``eqZero)
    | throwError "Tier 1 rejected the eqZero control"
  unless (module.metaOf ``Nat.decEq).publicIO == false do
    throwError "Nat.decEq unexpectedly became publicIO"
  let .ok compiled := typedBinaryBackend.compile art.program #[``eqZero]
    | throwError "binary compilation failed"
  unless compiled.source.imports.size == 1 do
    throwError "the control did not have exactly one source import"
  unless compiled.source.imports.any (fun i => i.key == .external ``Nat.decEq) do
    throwError "the control did not capture Nat.decEq as a source import"
  unless compiled.linked.functions.any
      (fun f => f.name == Fir.Wasm.Emit.ResidentBigNumeric.externalName `Nat.decEq) do
    throwError "the linked big-numeric Nat.decEq body is missing"
  unless compiled.linked.imports.isEmpty do
    throwError "the linked control retained imports"
  let .ok decoded := decodeWasmModule compiled.bytes | throwError "decode failed"
  let some (exp, _) := typedBinaryBackend.lookupExport compiled ``eqZero
    | throwError "export missing"
  let badNat := 2 ^ 31
  let base := linkedReportFinish compiled.linked
  unless base + floorBytes < wordModulus do
    throwError "the control lacks the binaryHeapRel report-floor budget"
  logInfo m!"Tier 1 accepted eqZero; Nat.decEq is private and captured as one source import"
  logInfo m!"binary linked the big-numeric Nat.decEq body with no imports; report finish {base}"

  let rt : Spec.Runtime .bits32 := { heap := #[{ object := .natural badNat }] }
  let source := Spec.atTime module (Spec.stickyRcPolicy .bits32)
    Fir.Compiler.Primitives.scalarPrimitives.meaning
    (Spec.start module ``eqZero #[.object (.heap 0), .object (.tagged 0 (by decide))] rt) 24
  let sourceFalse := match source with
    | .inl (.terminates _ _ (.scalar (.uint8 result))) => result.toNat == 0
    | _ => false
  unless sourceFalse do
    throwError "the FIR Nat.decEq control did not return false for 2^31 versus 0"
  logInfo "FIR control: Nat.decEq(2^31, 0) returned false"

  let baseState : MemoryState := {
    memory := Array.replicate (base + 48) 0
    heapCursor := base }
  let .ok (allocated, address) :=
      baseState.allocateObject .natural 16 false bigNaturalMarker 2 0 0
    | throwError "noncanonical allocation failed"
  let .ok memory := writeNaturalLimbs allocated.memory address.value 0
      [UInt64.ofNat badNat, 0]
    | throwError "noncanonical limb writes failed"
  let noncanonical : MemoryState := { allocated with memory }
  let w6Read := match readNatural noncanonical address with
    | .ok value => value == badNat
    | .error _ => false
  unless w6Read do
    throwError "W6 readNatural rejected the extra-zero-limb representation"
  let .ok header := noncanonical.readLiveHeader address
    | throwError "noncanonical W6 header could not be read"
  unless header.aux1.toNat == 2 && header.aux2 == 0 && header.aux3 == 0 &&
      header.allocationBytes.toNat == 48 do
    throwError "noncanonical W6 header does not have the expected shape"
  let highZero := match noncanonical.memory.readUInt64
      (address.value + headerBytes + naturalLimbBytes) with
    | .ok value => value == 0
    | .error _ => false
  unless highZero do
    throwError "the extra high natural limb was not zero"
  logInfo "W6 readNatural accepts the 48-byte, count-2 natural with high limb zero"

  let initBad : TargetInit := {
    args := #[.word32 address, .word32 (Word32.encodeImmediate 0 (by decide))]
    hostAddrs := []
    world := 0
    state := { mem := noncanonical, caches := [] } }
  let badStore := binaryInitialStore decoded (binarySlots compiled) initBad
  let badRun := Wasm.run 50000 decoded exp badStore (binaryEntryArgs initBad) {}
  let badTrap := match badRun with
    | .Trap trapped message =>
      let after := readMemoryState decoded trapped noncanonical.heapCursor
      let postRead := match readNatural after address with
        | .ok value => value == badNat
        | .error _ => false
      message == "unreachable" && postRead &&
        (match trappedBehavior decoded initBad 0 trapped with
        | .goesWrong _ => true
        | _ => false)
    | _ => false
  unless badTrap do
    throwError "binary Nat.decEq did not trap on the noncanonical two-limb input"
  logInfo "binary noncanonical input: trapped (goesWrong), while post-trap readNatural still succeeds"

  let .ok (canonical, canonicalAddress) := allocateNatural baseState badNat
    | throwError "canonical allocation failed"
  let canonicalRead := match readNatural canonical canonicalAddress with
    | .ok value => value == badNat
    | .error _ => false
  unless canonicalRead do
    throwError "ordinary allocateNatural did not create a readable value"
  let .ok canonicalHeader := canonical.readLiveHeader canonicalAddress
    | throwError "ordinary allocateNatural did not create a header"
  unless canonicalHeader.aux1.toNat == 1 && canonicalHeader.allocationBytes.toNat == 40 do
    throwError "ordinary allocateNatural did not create the canonical one-limb shape"
  let initGood : TargetInit := {
    args := #[.word32 canonicalAddress, .word32 (Word32.encodeImmediate 0 (by decide))]
    hostAddrs := []
    world := 0
    state := { mem := canonical, caches := [] } }
  let goodRun := Wasm.run 50000 decoded exp
    (binaryInitialStore decoded (binarySlots compiled) initGood) (binaryEntryArgs initGood) {}
  let canonicalFalse := match goodRun with
    | .Success [.i32 value] _ => value.toNat == 0
    | _ => false
  unless canonicalFalse do
    throwError "binary Nat.decEq failed on the ordinary canonical allocateNatural input"
  logInfo "ordinary allocateNatural input: binary Nat.decEq returned false without trapping"

  let immediate := Word32.encodeImmediate 0 (by decide)
  let initImmediate : TargetInit := {
    args := #[.word32 immediate, .word32 immediate]
    hostAddrs := []
    world := 0
    state := { mem := baseState, caches := [] } }
  let immediateRun := Wasm.run 50000 decoded exp
    (binaryInitialStore decoded (binarySlots compiled) initImmediate)
    (binaryEntryArgs initImmediate) {}
  let immediateTrue := match immediateRun with
    | .Success [.i32 value] _ => value.toNat == 1
    | _ => false
  unless immediateTrue do
    throwError "binary Nat.decEq failed on the immediate-only input"
  logInfo "immediate-only binary control: Nat.decEq returned true without trapping"

end FirTalos.Binary.NaturalOperandShape
