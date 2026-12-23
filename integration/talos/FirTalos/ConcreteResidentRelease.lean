import Fir.Wasm.Emit.ResidentRelease
import Fir.Wasm.Concrete.OwnershipFrameCorrectness
import Fir.Wasm.Concrete.PayloadMutationFrameCorrectness
import FirTalos.ConcreteResidentAllocator
import FirTalos.ConcreteResidentMemory
import FirTalos.Correctness.Adapter
import FirTalos.Correctness.Function
import Interpreter.Wasm.Wp.Loop
import Interpreter.Wasm.Wp.Tactic

namespace FirTalos.Concrete

open Fir.Wasm.Concrete

/-!
# Resident release refinement

This module verifies the Wasm-resident ownership-release helpers.  The first
slice isolates their hot shared-reference path: a full-header bounds probe is
followed by a single reference-count store, without interpreting object kind
or auxiliary metadata.
-/

namespace ResidentRelease

/-- Numeric local layout of W7's resident one-step decrement helper. -/
def objectIndex : Nat := 0
def checkIndex : Nat := 1
def addressIndex : Nat := 2
def kindIndex : Nat := 3
def countIndex : Nat := 4
def captureCountIndex : Nat := 5
def descriptorIndex : Nat := 6
def refCountIndex : Nat := 7
def flagsIndex : Nat := 8
def markerIndex : Nat := 9
def arrayCursorIndex : Nat := 10
def arrayIndex : Nat := 11

/-- Concrete frame at the entry of W7's live-object arm.  The preceding
alignment prefix has cached the object address and exact raw flags; every
other helper local still contains its declared zero value. -/
def liveEntry (object check flags : UInt32) : Wasm.Locals := {
  params := [.i32 object, .i32 check]
  locals := [
    .i32 object,
    .i32 0,
    .i32 0,
    .i32 0,
    .i32 0,
    .i32 0,
    .i32 flags,
    .i32 0,
    .i32 0,
    .i32 0]
  values := [] }

/-- Live-arm frame after the terminal header word has been probed. -/
def probedLocals (object check flags descriptor : UInt32) : Wasm.Locals := {
  params := [.i32 object, .i32 check]
  locals := [
    .i32 object,
    .i32 0,
    .i32 0,
    .i32 0,
    .i32 descriptor,
    .i32 0,
    .i32 flags,
    .i32 0,
    .i32 0,
    .i32 0]
  values := [] }

/-- Persistent arm after loading the concrete object-kind lane. -/
def persistentKindLocals
    (object check flags descriptor kind : UInt32) : Wasm.Locals := {
  params := [.i32 object, .i32 check]
  locals := [
    .i32 object,
    .i32 kind,
    .i32 0,
    .i32 0,
    .i32 descriptor,
    .i32 0,
    .i32 flags,
    .i32 0,
    .i32 0,
    .i32 0]
  values := [] }

/-- Persistent arm after loading both physical lanes used to distinguish a
promoted tagged natural from an ordinary persistent allocation. -/
def persistentMarkerLocals
    (object check flags descriptor kind marker : UInt32) : Wasm.Locals := {
  params := [.i32 object, .i32 check]
  locals := [
    .i32 object,
    .i32 kind,
    .i32 0,
    .i32 0,
    .i32 descriptor,
    .i32 0,
    .i32 flags,
    .i32 marker,
    .i32 0,
    .i32 0]
  values := [] }

/-- Ordinary-arm frame after the reference count has been loaded. -/
def countedLocals (object check flags descriptor refCount : UInt32) :
    Wasm.Locals := {
  params := [.i32 object, .i32 check]
  locals := [
    .i32 object,
    .i32 0,
    .i32 0,
    .i32 0,
    .i32 descriptor,
    .i32 refCount,
    .i32 flags,
    .i32 0,
    .i32 0,
    .i32 0]
  values := [] }

/-- Concrete entry frame of the one-parameter `fir_release_header` helper. -/
def releaseHeaderEntry (object : UInt32) : Wasm.Locals := {
  params := [.i32 object]
  locals := []
  values := [] }

/-- Last-reference frame after loading all four lanes used by object-kind
dispatch and recursive child release.  Zero arguments describe the successive
intermediate frames before each lane is populated. -/
def ownedEntry (object check flags descriptor refCount kind marker count
    captureCount : UInt32) : Wasm.Locals := {
  params := [.i32 object, .i32 check]
  locals := [
    .i32 object,
    .i32 kind,
    .i32 count,
    .i32 captureCount,
    .i32 descriptor,
    .i32 refCount,
    .i32 flags,
    .i32 marker,
    .i32 0,
    .i32 0]
  values := [] }

/-- The exact common-header invariant required when resident Wasm preserves
raw lanes that the decoded W6 host may otherwise canonicalize on rewrite.
This is state, not compiler evidence: clients establish it once for an
allocation and preserve it across verified resident transitions. -/
def CanonicalLiveHeaderRel (state : MemoryState) (address : Word32) : Prop :=
  ∀ header, state.readLiveHeader address = .ok header →
    Header.ExactWords state.memory address header

/-- Global raw-header admission for every semantic location tracked by the
refinement witness.  Dead locations satisfy the live-header clause
vacuously; if a later transition observes a mapped address as live, all eight
physical header words must be canonical. -/
def CanonicalMappedHeadersRel
    (state : MemoryState) (witness : RefinementWitness) : Prop :=
  ∀ {location address},
    witness.locations.lookup? location = some address →
    CanonicalLiveHeaderRel state address

/-- A full-header ownership write preserves global raw-header admission.  The
target obtains exact words from the write itself; descriptor disjointness
frames every other mapped allocation. -/
theorem CanonicalMappedHeadersRel.ofHeaderWrite
    {before after : MemoryState} {witness : RefinementWitness}
    {runtime : Fir.LeanIR.Impure.RuntimeState}
    {targetAddress : Word32} {targetDescriptor : AllocationDescriptor}
    {oldHeader updatedHeader : Header} {memory : LinearMemory}
    (canonical : CanonicalMappedHeadersRel before witness)
    (related : LiveHeapRel before witness runtime)
    (targetFound :
      witness.descriptors.lookup? targetAddress = some targetDescriptor)
    (oldRead : Header.read before.memory targetAddress = .ok oldHeader)
    (resultEq : after = { before with memory })
    (headerInBounds :
      targetAddress.value + headerBytes ≤ before.memory.size)
    (written : updatedHeader.write before.memory targetAddress = .ok memory) :
    CanonicalMappedHeadersRel after witness := by
  intro location address mapped header headerRead
  obtain ⟨cell, _, cellRelated⟩ :=
    related.concreteToSemantic location address mapped
  obtain ⟨descriptor, descriptorFound⟩ := cellRelated.descriptor
  by_cases different : targetAddress.value ≠ address.value
  · obtain ⟨otherHeader, otherRead, minimum, _, _⟩ :=
      related.descriptorRegion address descriptor descriptorFound
    have frame := related.allocationFrame_of_headerWrite_other targetFound
      descriptorFound different oldRead otherRead resultEq headerInBounds written
    have beforeRead : before.readLiveHeader address = .ok header := by
      rw [frame.readLiveHeader minimum] at headerRead
      exact headerRead
    exact (canonical mapped header beforeRead).allocationFrame frame minimum
  · have sameValue : targetAddress.value = address.value := by omega
    have sameAddress : targetAddress = address := by
      cases targetAddress
      cases address
      simp_all
    subst address
    obtain ⟨_, decodedRead, _, _, _, _⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts after targetAddress header
        headerRead
    have updatedRead : Header.read after.memory targetAddress = .ok updatedHeader := by
      rw [resultEq]
      exact Header.read_of_write_eq_ok before.memory memory targetAddress
        updatedHeader headerInBounds written
    have headerEq : header = updatedHeader :=
      Except.ok.inj (decodedRead.symm.trans updatedRead)
    subst header
    rw [resultEq]
    exact Header.ExactWords.ofWrite_eq_ok headerInBounds written

/-- A framed payload mutation preserves global raw-header admission once the
target's exact header words are supplied.  The extra target premise is
essential: equality of decoded `Header`s alone does not remember unsupported
raw flag bits. -/
theorem CanonicalMappedHeadersRel.ofTargetMutation
    {before after : MemoryState} {witness : RefinementWitness}
    {runtime : Fir.LeanIR.Impure.RuntimeState}
    {targetAddress : Word32} {targetDescriptor : AllocationDescriptor}
    {targetHeader : Header}
    (canonical : CanonicalMappedHeadersRel before witness)
    (related : LiveHeapRel before witness runtime)
    (targetFound :
      witness.descriptors.lookup? targetAddress = some targetDescriptor)
    (targetRead : Header.read before.memory targetAddress = .ok targetHeader)
    (targetLive : before.readLiveHeader targetAddress = .ok targetHeader)
    (frame : before.TargetMutationFrame after targetAddress
      targetHeader.allocationBytes.toNat)
    (targetExactAfter :
      Header.ExactWords after.memory targetAddress targetHeader) :
    CanonicalMappedHeadersRel after witness := by
  intro location address mapped header headerRead
  obtain ⟨cell, _, cellRelated⟩ :=
    related.concreteToSemantic location address mapped
  obtain ⟨descriptor, descriptorFound⟩ := cellRelated.descriptor
  by_cases different : targetAddress.value ≠ address.value
  · obtain ⟨otherHeader, otherRead, minimum, _, _⟩ :=
      related.descriptorRegion address descriptor descriptorFound
    have disjoint := related.descriptorDisjoint targetAddress address
      targetDescriptor descriptor targetFound descriptorFound different
      targetHeader otherHeader targetRead otherRead
    have allocationFrame :=
      frame.other address otherHeader.allocationBytes.toNat disjoint
    have beforeRead : before.readLiveHeader address = .ok header := by
      rw [allocationFrame.readLiveHeader minimum] at headerRead
      exact headerRead
    exact (canonical mapped header beforeRead).allocationFrame allocationFrame
      minimum
  · have sameValue : targetAddress.value = address.value := by omega
    have sameAddress : targetAddress = address := by
      cases targetAddress
      cases address
      simp_all
    subst address
    rw [frame.targetLiveHeader, targetLive] at headerRead
    have headerEq : header = targetHeader :=
      (Except.ok.inj headerRead).symm
    subst header
    exact targetExactAfter

/-- Branch-independent physical facts for entering resident release on one
canonical live heap header.  Packaging these once keeps the semantic branch
proofs focused on ownership behavior rather than bit-level address gates. -/
structure LiveHeaderResidentFacts
    (memory : Wasm.Mem) (address : Word32) (header : Header) : Prop where
  taggedClear :
    (1 : UInt32) &&& UInt32.ofNat address.value = 0
  objectNonzero : UInt32.ofNat address.value ≠ 0
  alignmentClear :
    UInt32.ofNat (target.heapAlignment - 1) &&&
      UInt32.ofNat address.value = 0
  flagsInBounds :
    ¬((UInt32.ofNat address.value).toNat +
      (UInt32.ofNat headerFlagsOffset).toNat + 4 >
      memory.pages * wasmPageBytes)
  flagsRead : memory.read32
    (UInt32.ofNat address.value + UInt32.ofNat headerFlagsOffset) =
      header.flags
  liveSet : liveFlag &&& header.flags = liveFlag
  kindInBounds :
    ¬((UInt32.ofNat address.value).toNat +
      (UInt32.ofNat headerKindOffset).toNat + 4 >
      memory.pages * wasmPageBytes)
  kindRead : memory.read32
    (UInt32.ofNat address.value + UInt32.ofNat headerKindOffset) =
      header.kind.code
  refCountInBounds :
    ¬((UInt32.ofNat address.value).toNat +
      (UInt32.ofNat headerRefCountOffset).toNat + 4 >
      memory.pages * wasmPageBytes)
  refCountRead : memory.read32
    (UInt32.ofNat address.value + UInt32.ofNat headerRefCountOffset) =
      header.refCount
  aux0InBounds :
    ¬((UInt32.ofNat address.value).toNat +
      (UInt32.ofNat headerAux0Offset).toNat + 4 >
      memory.pages * wasmPageBytes)
  aux0Read : memory.read32
    (UInt32.ofNat address.value + UInt32.ofNat headerAux0Offset) =
      header.aux0
  aux1InBounds :
    ¬((UInt32.ofNat address.value).toNat +
      (UInt32.ofNat headerAux1Offset).toNat + 4 >
      memory.pages * wasmPageBytes)
  aux1Read : memory.read32
    (UInt32.ofNat address.value + UInt32.ofNat headerAux1Offset) =
      header.aux1
  aux2InBounds :
    ¬((UInt32.ofNat address.value).toNat +
      (UInt32.ofNat headerAux2Offset).toNat + 4 >
      memory.pages * wasmPageBytes)
  aux2Read : memory.read32
    (UInt32.ofNat address.value + UInt32.ofNat headerAux2Offset) =
      header.aux2
  aux3InBounds :
    ¬((UInt32.ofNat address.value).toNat +
      (UInt32.ofNat headerAux3Offset).toNat + 4 >
      memory.pages * wasmPageBytes)
  aux3Read : memory.read32
    (UInt32.ofNat address.value + UInt32.ofNat headerAux3Offset) =
      header.aux3

/-- Exact Talos spelling of W7's full-header terminal-word probe. -/
def probeCompleteHeaderProgram : Wasm.Program := [
  .localGet addressIndex,
  .load32 (UInt32.ofNat headerAux3Offset),
  .localSet descriptorIndex]

/-- Exact hot-path store for an ordinary object with more than one owner;
sticky-frozen reference counts (`> 2^31 - 1`) return without mutating memory. -/
def decrementAboveOneProgram : Wasm.Program := [
  .const stickyRefCountThresholdU32,
  .localGet refCountIndex,
  .ltU,
  .iff 0 0 [.ret] [
    .localGet addressIndex,
    .localGet refCountIndex,
    .const 1,
    .sub,
    .store32 (UInt32.ofNat headerRefCountOffset),
    .ret]]

/-- Exact Talos body of W7's nonrecursive header-release helper.  The
allocation-size lane is intentionally retained while kind, ownership flags,
reference count, and auxiliary metadata are cleared. -/
def releaseHeaderProgram : Wasm.Program := [
  .localGet 0,
  .const ObjectKind.freed.code,
  .store32 (UInt32.ofNat headerKindOffset),
  .localGet 0,
  .const 0,
  .store32 (UInt32.ofNat headerFlagsOffset),
  .localGet 0,
  .const 0,
  .store32 (UInt32.ofNat headerRefCountOffset),
  .localGet 0,
  .const 0,
  .store32 (UInt32.ofNat headerAux0Offset),
  .localGet 0,
  .const 0,
  .store32 (UInt32.ofNat headerAux1Offset),
  .localGet 0,
  .const 0,
  .store32 (UInt32.ofNat headerAux2Offset),
  .localGet 0,
  .const 0,
  .store32 (UInt32.ofNat headerAux3Offset),
  .ret]

/-- The public W7 header-release helper adapts to the exact Talos program
used by the concrete-runtime proof. -/
theorem instructions_releaseHeaderFunction
    {sourceModule : Fir.Wasm.Module} :
    FirTalos.instructions sourceModule
      Fir.Wasm.Emit.ResidentRelease.releaseHeaderFunction []
      Fir.Wasm.Emit.ResidentRelease.releaseHeaderFunction.body =
        .ok releaseHeaderProgram := by
  simp [Fir.Wasm.Emit.ResidentRelease.releaseHeaderFunction,
    Fir.Wasm.Emit.ResidentRelease.releaseHeaderBody,
    releaseHeaderProgram, FirTalos.instructions, FirTalos.instruction,
    FirTalos.findFVar?, Bind.bind, Except.bind, pure, Except.pure]
  decide

/-- Canonical adapted target shape of W7's public header-release helper. -/
def releaseHeaderTargetFunction (suffix : Wasm.Program) : Wasm.Function := {
  params := [.i32]
  locals := []
  results := []
  body := releaseHeaderProgram ++ suffix }

/-- Successful adaptation installs the verified header-release body followed
only by the adapter's standard unreachable-marker suffix, if one is needed. -/
theorem adaptedReleaseHeaderFunction_eq
    {sourceModule : Fir.Wasm.Module} {targetFunction : Wasm.Function}
    (adapted : FirTalos.function sourceModule
      Fir.Wasm.Emit.ResidentRelease.releaseHeaderFunction =
        .ok targetFunction) :
    targetFunction = releaseHeaderTargetFunction
      (FirTalos.functionTerminal sourceModule
        Fir.Wasm.Emit.ResidentRelease.releaseHeaderFunction) := by
  unfold FirTalos.function at adapted
  rw [instructions_releaseHeaderFunction] at adapted
  simp only [Bind.bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at adapted
  simpa [releaseHeaderTargetFunction,
    Fir.Wasm.Emit.ResidentRelease.releaseHeaderFunction, FirTalos.abiKind,
    Fir.Wasm.AbiKind.valueType, FirTalos.valueType] using adapted.symm

/-- Successful generation fixes the physical signature of the public
one-step decrement helper.  This is derived from the production generator;
callers do not supply a separately copied function shape. -/
theorem generatedDecrementOnceFunction_signature
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction) :
    sourceFunction.params.toList.map (FirTalos.abiKind ∘ Prod.snd) =
        [.i32, .i32] ∧
      sourceFunction.locals.toList.map (FirTalos.abiKind ∘ Prod.snd) =
        List.replicate 10 .i32 ∧
      sourceFunction.results.toList.map FirTalos.abiKind = [] := by
  unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
  split at generated
  · change Except.error
      (Fir.Wasm.Emit.ResidentRelease.LinkError.descriptorOverflow
        descriptors.size) = .ok sourceFunction at generated
    contradiction
  · simp only [Bind.bind, Except.bind] at generated
    split at generated
    · contradiction
    · simp only [pure, Except.pure, Except.ok.injEq] at generated
      constructor
      · simpa [FirTalos.abiKind, FirTalos.valueType,
          Fir.Wasm.AbiKind.valueType, Function.comp_def] using
          congrArg (fun f : Fir.Wasm.Function =>
            f.params.toList.map (FirTalos.abiKind ∘ Prod.snd)) generated.symm
      constructor
      · simpa [FirTalos.abiKind, FirTalos.valueType,
          Fir.Wasm.AbiKind.valueType, Function.comp_def] using
          congrArg (fun f : Fir.Wasm.Function =>
            f.locals.toList.map (FirTalos.abiKind ∘ Prod.snd)) generated.symm
      · simpa using congrArg (fun f : Fir.Wasm.Function =>
          f.results.toList.map FirTalos.abiKind) generated.symm

/-- Every generated decrement parameter resolves at its declared positional
index.  Stating this over `Fin` makes the fact reusable by all exact staged
body adaptations without exposing W7's private symbolic names. -/
theorem generatedDecrementOnceFunction_parameterFound
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (index : Fin 2) :
    FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.params[index]!.1 = some index := by
  unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
  split at generated
  · contradiction
  · simp only [Bind.bind, Except.bind] at generated
    split at generated
    · contradiction
    · simp only [pure, Except.pure, Except.ok.injEq] at generated
      subst sourceFunction
      fin_cases index <;> rfl

/-- Every generated decrement local resolves immediately after the two
parameters.  This is the complete production-local map used by exact adapter
proofs, derived from generation rather than copied as a premise. -/
theorem generatedDecrementOnceFunction_localFound
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (index : Fin 10) :
    FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[index]!.1 = some ((index : Nat) + 2) := by
  unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
  split at generated
  · contradiction
  · simp only [Bind.bind, Except.bind] at generated
    split at generated
    · contradiction
    · simp only [pure, Except.pure, Except.ok.injEq] at generated
      subst sourceFunction
      fin_cases index <;> rfl

/-- W7's terminal-word header probe adapts exactly to the Talos hot-path
prefix used by the resident-memory proof. -/
theorem instructions_probeCompleteHeader
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction) :
    FirTalos.instructions sourceModule sourceFunction labels
      Fir.Wasm.Emit.ResidentRelease.probeCompleteHeader =
        .ok probeCompleteHeaderProgram := by
  have addressFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[0]!.1 = some addressIndex := by
    simpa [addressIndex] using
      generatedDecrementOnceFunction_localFound generated (0 : Fin 10)
  have descriptorFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[4]!.1 = some descriptorIndex := by
    simpa [descriptorIndex] using
      generatedDecrementOnceFunction_localFound generated (4 : Fin 10)
  have sourceShape : Fir.Wasm.Emit.ResidentRelease.probeCompleteHeader = [
      .localGet sourceFunction.locals[0]!.1,
      .i32Load .uint32
        (Fir.Wasm.Emit.ResidentRelease.u32 headerAux3Offset),
      .localSet sourceFunction.locals[4]!.1] := by
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
    split at generated
    · contradiction
    · simp only [Bind.bind, Except.bind] at generated
      split at generated
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generated
        subst sourceFunction
        rfl
  rw [sourceShape]
  simp [probeCompleteHeaderProgram, Fir.Wasm.Emit.ResidentRelease.u32,
    FirTalos.instructions, FirTalos.instruction, addressFound,
    descriptorFound, Bind.bind, Except.bind, pure, Except.pure]

/-- W7's shared-reference decrement-and-return branch adapts exactly to the
Talos store program whose execution and refinement are already proved. -/
theorem instructions_decrementAboveOneBody
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction) :
    FirTalos.instructions sourceModule sourceFunction labels
      Fir.Wasm.Emit.ResidentRelease.decrementAboveOneBody =
        .ok decrementAboveOneProgram := by
  have addressFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[0]!.1 = some addressIndex := by
    simpa [addressIndex] using
      generatedDecrementOnceFunction_localFound generated (0 : Fin 10)
  have refCountFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[5]!.1 = some refCountIndex := by
    simpa [refCountIndex] using
      generatedDecrementOnceFunction_localFound generated (5 : Fin 10)
  have sourceShape :
      Fir.Wasm.Emit.ResidentRelease.decrementAboveOneBody = [
        .i32Const .uint32 stickyRefCountThresholdU32,
        .localGet sourceFunction.locals[5]!.1,
        .i32LtU,
        .ifElse
          [.ret]
          [.localGet sourceFunction.locals[0]!.1,
            .localGet sourceFunction.locals[5]!.1,
            .i32Const .uint32 1,
            .i32Sub,
            .i32Store .uint32
              (Fir.Wasm.Emit.ResidentRelease.u32 headerRefCountOffset),
            .ret]] := by
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
    split at generated
    · contradiction
    · simp only [Bind.bind, Except.bind] at generated
      split at generated
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generated
        subst sourceFunction
        rfl
  rw [sourceShape]
  simp [decrementAboveOneProgram, Fir.Wasm.Emit.ResidentRelease.u32,
    FirTalos.instructions, FirTalos.instruction, addressFound, refCountFound,
    Bind.bind, Except.bind, pure, Except.pure]

/-- The Talos adapter preserves the production decrement helper's exact
two-parameter, ten-local, result-free physical signature. -/
theorem adaptedDecrementOnceFunction_signature
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {targetFunction : Wasm.Function}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (adapted : FirTalos.function sourceModule sourceFunction =
      .ok targetFunction) :
    targetFunction.params = [.i32, .i32] ∧
      targetFunction.locals = List.replicate 10 .i32 ∧
      targetFunction.results = [] := by
  obtain ⟨params, locals, results⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  obtain ⟨sourceParams, sourceLocals, sourceResults⟩ :=
    generatedDecrementOnceFunction_signature generated
  exact ⟨params.trans sourceParams, locals.trans sourceLocals,
    results.trans sourceResults⟩

/-- Static compiler, adapter, and module-installation evidence for the public
resident decrement helper and its header-release callee.  This record only
identifies the production functions and call indices; the refinement theorem
supplies their runtime semantics separately. -/
structure DecrementOnceInstallation
    (sourceModule : Fir.Wasm.Module) (module : Wasm.Module)
    (descriptors : Array (Array Fir.Wasm.AbiKind)) where
  sourceFunction : Fir.Wasm.Function
  targetFunction : Wasm.Function
  index : Nat
  releaseHeaderTarget : Wasm.Function
  releaseHeaderIndex : Nat
  generated :
    Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
      .ok sourceFunction
  adapted : FirTalos.function sourceModule sourceFunction = .ok targetFunction
  selfFound : FirTalos.callIndex? sourceModule
    (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) = some index
  notImport : module.imports[index]? = none
  installed : module.funcs[index - module.imports.length]? =
    some targetFunction
  releaseHeaderAdapted : FirTalos.function sourceModule
    Fir.Wasm.Emit.ResidentRelease.releaseHeaderFunction =
      .ok releaseHeaderTarget
  releaseHeaderFound : FirTalos.callIndex? sourceModule
    (.declaration Fir.Wasm.Emit.ResidentRelease.releaseHeaderName) =
      some releaseHeaderIndex
  releaseHeaderNotImport : module.imports[releaseHeaderIndex]? = none
  releaseHeaderInstalled :
    module.funcs[releaseHeaderIndex - module.imports.length]? =
      some releaseHeaderTarget

/-- The installed decrement target has the production physical signature. -/
theorem DecrementOnceInstallation.signature
    {sourceModule : Fir.Wasm.Module} {module : Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors) :
    installation.targetFunction.params = [.i32, .i32] ∧
      installation.targetFunction.locals = List.replicate 10 .i32 ∧
      installation.targetFunction.results = [] :=
  adaptedDecrementOnceFunction_signature installation.generated
    installation.adapted

/-- Physical memory produced by the seven resident header-release stores. -/
def releaseHeaderMemory (memory : Wasm.Mem) (object : UInt32) : Wasm.Mem :=
  let memory := memory.write32
    (object + UInt32.ofNat headerKindOffset) ObjectKind.freed.code
  let memory := memory.write32
    (object + UInt32.ofNat headerFlagsOffset) 0
  let memory := memory.write32
    (object + UInt32.ofNat headerRefCountOffset) 0
  let memory := memory.write32
    (object + UInt32.ofNat headerAux0Offset) 0
  let memory := memory.write32
    (object + UInt32.ofNat headerAux1Offset) 0
  let memory := memory.write32
    (object + UInt32.ofNat headerAux2Offset) 0
  memory.write32 (object + UInt32.ofNat headerAux3Offset) 0

/-- Store-level spelling of `releaseHeaderMemory`. -/
def releaseHeaderStore (store : Wasm.Store host) (object : UInt32) :
    Wasm.Store host :=
  { store with mem := releaseHeaderMemory store.mem object }

/-- Exact common prefix of W7's last-reference branch.  Descriptor-dependent
owned-field traversal remains the supplied suffix. -/
def lastReferenceProgram (releaseHeaderIndex : Nat) (owned : Wasm.Program) :
    Wasm.Program := [
  .localGet addressIndex,
  .load32 (UInt32.ofNat headerKindOffset),
  .localSet kindIndex,
  .localGet addressIndex,
  .load32 (UInt32.ofNat headerAux0Offset),
  .localSet markerIndex,
  .localGet addressIndex,
  .load32 (UInt32.ofNat headerAux1Offset),
  .localSet countIndex,
  .localGet addressIndex,
  .load32 (UInt32.ofNat headerAux2Offset),
  .localSet captureCountIndex,
  .localGet addressIndex,
  .call releaseHeaderIndex] ++ owned

/-- Exact object-kind dispatcher used after the last-reference header has
already been released.  Recursive constructor, closure, and opaque traversal
remain explicit parameters; every other live representation is a leaf. -/
def ownedReleaseProgram (constructorBody closureBody opaqueBody : Wasm.Program) :
    Wasm.Program := [
  .localGet kindIndex,
  .const ObjectKind.constructor.code,
  .eq,
  .iff 0 0 constructorBody [
    .localGet kindIndex,
    .const ObjectKind.closure.code,
    .eq,
    .iff 0 0 closureBody [
      .localGet kindIndex,
      .const ObjectKind.opaque.code,
      .eq,
      .iff 0 0 opaqueBody [.ret]]]]

/-- One recursively owned payload release.  The child word is loaded from the
parent payload and passed to `fir_dec_once` with physical check word one. -/
def releaseChildProgramAt (stride decrementIndex index : Nat) : Wasm.Program := [
  .localGet addressIndex,
  .load32 (UInt32.ofNat (headerBytes + stride * index)),
  .const 1,
  .call decrementIndex]

abbrev releaseChildProgram (decrementIndex index : Nat) : Wasm.Program :=
  releaseChildProgramAt objectSlotBytes decrementIndex index

/-- Direct sequential traversal used by closure descriptors and by the
selected-field core of constructor release. -/
def releaseChildrenProgramAt (stride decrementIndex : Nat) : List Nat → Wasm.Program
  | [] => []
  | index :: rest =>
      releaseChildProgramAt stride decrementIndex index ++
        releaseChildrenProgramAt stride decrementIndex rest

abbrev releaseChildrenProgram (decrementIndex : Nat) : List Nat → Wasm.Program :=
  releaseChildrenProgramAt objectSlotBytes decrementIndex

/-- Exact source-state payload reads paired with the physical indices visited
by resident ownership release.  The retained-allocation and memory bounds are
recorded at each lane so the relation applies uniformly to constructor
fields, selected closure captures, and the live prefix of resident Arrays. -/
inductive OwnedPayloadWordsRelAt (stride : Nat) (state : MemoryState) (object : Word32)
    (header : Header) : List Nat → List Word32 → Prop where
  | nil : OwnedPayloadWordsRelAt stride state object header [] []
  | cons {index : Nat} {indices : List Nat} {word : Word32}
      {words : List Word32}
      (within :
        headerBytes + stride * index + 4 ≤
          header.allocationBytes.toNat)
      (inBounds :
        object.value + headerBytes + stride * index + 3 <
          state.memory.size)
      (read : state.memory.readWord32
        (object.value + headerBytes + stride * index) =
          .ok word)
      (tail : OwnedPayloadWordsRelAt stride state object header indices words) :
      OwnedPayloadWordsRelAt stride state object header
        (index :: indices) (word :: words)

abbrev OwnedPayloadWordsRel (state : MemoryState) (object : Word32)
    (header : Header) : List Nat → List Word32 → Prop :=
  OwnedPayloadWordsRelAt objectSlotBytes state object header

/-- A successful finite monadic decoder yields the indexed payload relation
whenever each successful lane exposes the corresponding raw word and bounds.
Keeping the physical-index function explicit makes the same induction usable
for contiguous constructors/Arrays and descriptor-filtered closure captures. -/
theorem OwnedPayloadWordsRel.ofFnM
    {state : MemoryState} {object : Word32} {header : Header}
    {n : Nat} {words : List Word32}
    {read : Fin n → Except ConcreteError Word32}
    {index : Fin n → Nat}
    (operation : List.ofFnM read = .ok words)
    (each : ∀ position word,
      read position = .ok word →
      headerBytes + target.semanticSlotBytes * index position + 4 ≤
          header.allocationBytes.toNat ∧
        object.value + headerBytes +
              target.semanticSlotBytes * index position + 3 <
            state.memory.size ∧
        state.memory.readWord32
            (object.value + headerBytes +
              target.semanticSlotBytes * index position) = .ok word) :
    OwnedPayloadWordsRel state object header (List.ofFn index) words := by
  induction n generalizing words with
  | zero =>
      rw [List.ofFnM_zero] at operation
      have wordsEq := Except.ok.inj operation
      subst words
      exact .nil
  | succ n ih =>
      rw [List.ofFnM_succ] at operation
      cases headRead : read 0 with
      | error failure =>
          simp [headRead] at operation
          contradiction
      | ok word =>
          rw [headRead] at operation
          cases tailRead : List.ofFnM (fun position => read position.succ) with
          | error failure =>
              rw [tailRead] at operation
              contradiction
          | ok tailWords =>
              rw [tailRead] at operation
              have wordsEq := Except.ok.inj operation
              subst words
              obtain ⟨within, inBounds, rawRead⟩ := each 0 word headRead
              rw [List.ofFn_succ]
              exact .cons within inBounds rawRead
                (ih tailRead (by
                  intro position tailWord tailOperation
                  exact each position.succ tailWord tailOperation))

/-- Successful checked constructor-field decoding exposes its raw low wasm32
payload word.  Header and padding validation remain part of the checked
operation; this projection is used only after those gates have succeeded. -/
theorem readObjectField_word_of_eq_ok
    {state : MemoryState} {object : Word32} {header : Header}
    {index : Nat} {word : Word32}
    (headerRead : state.readLiveHeader object = .ok header)
    (headerKind : header.kind = .constructor)
    (indexValid : index < header.aux1.toNat)
    (operation : readObjectField state object index = .ok word) :
    state.memory.readWord32
        (object.value + headerBytes + target.semanticSlotBytes * index) =
      .ok word := by
  have constructorHeader :=
    readConstructorHeader_eq_ok_of_readLiveHeader state object header
      headerRead headerKind
  unfold readObjectField at operation
  rw [constructorHeader] at operation
  simp only [Bind.bind, Except.bind] at operation
  rw [if_pos indexValid] at operation
  cases rawRead : state.memory.readWord32
      (object.value + headerBytes + target.semanticSlotBytes * index) with
  | error failure => simp [liftMemory, rawRead] at operation
  | ok actual =>
      simp only [liftMemory, rawRead, Except.ok.injEq] at operation
      subst actual
      rfl

/-- A related constructor's public ownership decoder supplies both semantic
ownership values and the exact contiguous payload lanes consumed by W7's
constructor traversal. -/
theorem ConstructorObjectRel.readOwnedPayloadWords
    {state : MemoryState} {witness : RefinementWitness} {address : Word32}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {fieldKinds : Array Fir.Wasm.AbiKind}
    {semantic : Fir.LeanIR.Impure.ConstructorObject} {header : Header}
    (related : ConstructorObjectRel state witness address info fieldKinds semantic)
    (valid : state.FrontierInvariant)
    (headerRead : state.readLiveHeader address = .ok header) :
    ∃ words,
      readOwnedReferences state address header = .ok words ∧
      OwnershipValuesRel witness words semantic.objectFields.toList ∧
      OwnedPayloadWordsRel state address header (List.range info.size) words := by
  obtain ⟨actualHeader, actualRead, headerKind, allocationBytes, _,
      objectCount, _, _⟩ := related.header
  rw [headerRead] at actualRead
  have actualEq := Except.ok.inj actualRead
  subst actualHeader
  obtain ⟨words, wordsRead, ownership⟩ :=
    related.readOwnedReferences headerRead
  have decoded := wordsRead
  unfold readOwnedReferences at decoded
  rw [headerKind, objectCount] at decoded
  have payload : OwnedPayloadWordsRel state address header
      (List.ofFn (fun position : Fin info.size => position.val)) words :=
    OwnedPayloadWordsRel.ofFnM decoded (by
      intro position word operation
      have indexValid : position.val < header.aux1.toNat := by
        rw [objectCount]
        exact position.isLt
      have withinLayout :
          headerBytes + target.semanticSlotBytes * position.val + 4 ≤
            (ConstructorLayout.ofInfo info).allocationBytes := by
        have aligned := align8_ge
          (headerBytes +
            target.semanticSlotBytes * (info.size + info.usize) + info.ssize)
        have slotWidth : 4 ≤ target.semanticSlotBytes := by decide
        simp only [ConstructorLayout.ofInfo]
        simp [target] at aligned ⊢
        omega
      have within :
          headerBytes + target.semanticSlotBytes * position.val + 4 ≤
            header.allocationBytes.toNat :=
        Nat.le_trans withinLayout allocationBytes
      have inBounds :
          address.value + headerBytes +
                target.semanticSlotBytes * position.val + 3 <
              state.memory.size := by
        have extent := related.extent
        have cursorInBounds := valid.cursorInBounds
        omega
      exact ⟨within, inBounds,
        readObjectField_word_of_eq_ok headerRead headerKind indexValid
          operation⟩)
  have indicesEq :
      List.ofFn (fun position : Fin info.size => position.val) =
        List.range info.size := by
    apply List.ext_getElem?
    intro index
    by_cases inRange : index < info.size
    · simp [inRange]
    · simp [inRange]
  rw [indicesEq] at payload
  exact ⟨words, wordsRead, ownership, payload⟩

/-- A related resident Array exposes exactly its live owned prefix as both
semantic ownership values and contiguous physical payload lanes.  Capacity
remains a framing fact: spare retained slots never enter the relation. -/
theorem ResidentArrayObjectRel.readOwnedPayloadWords
    {state : MemoryState} {witness : RefinementWitness} {address : Word32}
    {elements : Array Fir.LeanIR.Impure.Value} {capacity : Nat}
    {header : Header}
    (related :
      ResidentArrayObjectRel state witness address elements capacity header)
    (valid : state.FrontierInvariant) :
    ∃ words,
      readOwnedReferences state address header = .ok words ∧
      OwnershipValuesRel witness words elements.toList ∧
      OwnedPayloadWordsRel state address header
        (List.range elements.size) words := by
  obtain ⟨words, wordsRead, ownership⟩ := related.readOwnedReferences
  have headerValid :
      header.kind == ObjectKind.opaque &&
        header.aux0 == residentArrayMarker && header.aux3 == 0 &&
        header.aux1.toNat ≤ header.aux2.toNat &&
        header.allocationBytes.toNat ==
          residentArrayAllocationBytes header.aux2.toNat := by
    have opaqueEq :
        (ObjectKind.opaque == ObjectKind.opaque) = true := by decide
    simp [opaqueEq, related.headerKind, related.marker, related.reserved,
      related.logicalSize, related.physicalCapacity, related.sizeCapacity,
      related.allocationBytes]
  have decoded := wordsRead
  unfold readOwnedReferences at decoded
  rw [related.headerKind] at decoded
  simp only at decoded
  rw [if_pos (by simp [related.marker])] at decoded
  unfold readResidentArrayOwnedReferences at decoded
  simp only [headerValid, ↓reduceIte] at decoded
  rw [related.logicalSize] at decoded
  have payload : OwnedPayloadWordsRel state address header
      (List.ofFn (fun position : Fin elements.size => position.val)) words :=
    OwnedPayloadWordsRel.ofFnM decoded (by
      intro position word operation
      have rawRead :
          state.memory.readWord32
              (address.value + headerBytes +
                target.semanticSlotBytes * position.val) = .ok word := by
        unfold liftMemory at operation
        cases read : state.memory.readWord32
            (address.value + headerBytes +
              target.semanticSlotBytes * position.val) <;>
            simp_all
      have withinLayout :
          headerBytes + target.semanticSlotBytes * position.val + 4 ≤
            residentArrayAllocationBytes capacity := by
        have aligned := align8_ge
          (headerBytes + target.semanticSlotBytes * capacity)
        have slotWidth : 4 ≤ target.semanticSlotBytes := by decide
        have positionLt := position.isLt
        have sizeCapacity := related.sizeCapacity
        simp [residentArrayAllocationBytes, target] at aligned ⊢
        omega
      have within :
          headerBytes + target.semanticSlotBytes * position.val + 4 ≤
            header.allocationBytes.toNat := by
        rw [related.allocationBytes]
        exact withinLayout
      have inBounds :
          address.value + headerBytes +
                target.semanticSlotBytes * position.val + 3 <
              state.memory.size := by
        have extent := related.extent
        have cursorInBounds := valid.cursorInBounds
        omega
      exact ⟨within, inBounds, rawRead⟩)
  have indicesEq :
      List.ofFn (fun position : Fin elements.size => position.val) =
        List.range elements.size := by
    apply List.ext_getElem?
    intro index
    by_cases inRange : index < elements.size
    · simp [inRange]
    · simp [inRange]
  rw [indicesEq] at payload
  exact ⟨words, wordsRead, ownership, payload⟩

/-- Physical capture indices selected by the closure ownership filter. -/
def closureOwnedCaptureIndices (index : Nat) : List Fir.Wasm.AbiKind →
    List Nat
  | [] => []
  | kind :: rest =>
      if kind.isObjectField then
        index :: closureOwnedCaptureIndices (index + 1) rest
      else
        closureOwnedCaptureIndices (index + 1) rest

/-- The emitter's indexed descriptor filter selects the same physical capture
list used by the semantic ownership relation. -/
theorem descriptorOwnedFieldsFrom_eq
    (kinds : List Fir.Wasm.AbiKind) (index : Nat) :
    (kinds.zipIdx index).flatMap (fun (kind, position) =>
      if kind.isObjectField then
        Fir.Wasm.Emit.ResidentRelease.releaseCaptureChild position
      else []) =
    (closureOwnedCaptureIndices index kinds).flatMap
      Fir.Wasm.Emit.ResidentRelease.releaseCaptureChild := by
  induction kinds generalizing index with
  | nil => simp [closureOwnedCaptureIndices]
  | cons kind kinds ih =>
      cases found : kind.isObjectField <;>
        simp [closureOwnedCaptureIndices, found, ih]

/-- A successful checked object-like closure capture exposes its raw low
word.  Canonical padding remains part of the checked read. -/
theorem readClosureCapture_word_of_eq_ok
    {memory : LinearMemory} {address : Nat} {kind : Fir.Wasm.AbiKind}
    {word : Word32} (admissible : kind.isObjectField = true)
    (operation :
      memory.readClosureCapture address kind = .ok (.word32 word)) :
    memory.readWord32 address = .ok word := by
  cases kind <;> simp [Fir.Wasm.AbiKind.isObjectField] at admissible
  all_goals
    unfold LinearMemory.readClosureCapture at operation
    simp only [Fir.Wasm.AbiKind.valueType] at operation
    cases rawRead : memory.readWord32 address with
    | error failure =>
        rw [rawRead] at operation
        contradiction
    | ok actual =>
        rw [rawRead] at operation
        simp only [Bind.bind, Except.bind] at operation
        cases paddingRead : memory.readUInt32 (address + 4) with
        | error failure =>
            rw [paddingRead] at operation
            contradiction
        | ok padding =>
            rw [paddingRead] at operation
            by_cases zero : padding = 0
            · subst padding
              simp only [beq_self_eq_true, ↓reduceIte,
                pure, Except.pure] at operation
              have actualEq := Except.ok.inj operation
              cases actualEq
              rfl
            · simp [zero] at operation

/-- Descriptor-filtered closure decoding retains the exact physical payload
indices consumed by W7.  Scalar captures advance the physical slot without
adding a recursive child. -/
theorem readClosureOwnedReferences_payload
    {state : MemoryState} {address : Word32} {header : Header}
    {index captureCount : Nat} {kinds : List Fir.Wasm.AbiKind}
    {words : List Word32}
    (operation : readClosureOwnedReferences state address index kinds =
      .ok words)
    (fits : index + kinds.length ≤ captureCount)
    (allocationFits :
      headerBytes + captureSlotBytes * captureCount ≤
        header.allocationBytes.toNat)
    (extent :
      closureCaptureAddress address.value captureCount ≤ state.heapCursor)
    (valid : state.FrontierInvariant) :
    OwnedPayloadWordsRelAt captureSlotBytes state address header
      (closureOwnedCaptureIndices index kinds) words := by
  induction kinds generalizing index words with
  | nil =>
      simp only [readClosureOwnedReferences] at operation
      have wordsEq := Except.ok.inj operation
      subst words
      exact .nil
  | cons kind rest ih =>
      simp only [List.length_cons] at fits
      unfold readClosureOwnedReferences at operation
      by_cases admissible : kind.isObjectField = true
      · rw [if_pos admissible] at operation
        cases captureRead : state.memory.readClosureCapture
            (closureCaptureAddress address.value index) kind with
        | error failure =>
            rw [captureRead] at operation
            contradiction
        | ok lane =>
            simp only [liftMemory, captureRead, Bind.bind, Except.bind]
              at operation
            cases lane with
            | word32 word =>
                cases tailRead : readClosureOwnedReferences state address
                    (index + 1) rest with
                | error failure =>
                    rw [tailRead] at operation
                    contradiction
                | ok tailWords =>
                    rw [tailRead] at operation
                    have wordsEq := Except.ok.inj operation
                    subst words
                    have rawRead := readClosureCapture_word_of_eq_ok
                      admissible captureRead
                    have tailPayload := ih tailRead (by omega)
                    have currentLt : index < captureCount := by omega
                    have within :
                        headerBytes + captureSlotBytes * index + 4 ≤
                          header.allocationBytes.toNat := by
                      have allocationFits' := allocationFits
                      simp [captureSlotBytes] at allocationFits' ⊢
                      omega
                    have inBounds :
                        address.value + headerBytes +
                              captureSlotBytes * index + 3 <
                            state.memory.size := by
                      have cursorInBounds := valid.cursorInBounds
                      have extent' := extent
                      simp [closureCaptureAddress, captureSlotBytes] at extent' ⊢
                      omega
                    simp only [closureOwnedCaptureIndices, admissible,
                      if_true]
                    exact .cons within inBounds
                      (by simpa [closureCaptureAddress] using rawRead)
                      tailPayload
            | word64 value | float32Bits value | float64Bits value =>
                simp at operation
      · have rejected : kind.isObjectField = false := by
          cases found : kind.isObjectField <;> simp_all
        rw [if_neg (by simpa using rejected)] at operation
        simpa [closureOwnedCaptureIndices, rejected] using
          ih operation (by omega)

/-- A related closure's public ownership decoder supplies the filtered
semantic captures and the exact physical indices consumed by W7. -/
theorem ClosureObjectRel.readOwnedPayloadWords
    {state : MemoryState} {witness : RefinementWitness}
    {address : Word32} {function : Lean.Name} {arity : Nat}
    {captureKinds : Array Fir.Wasm.AbiKind}
    {captures : Array Fir.LeanIR.Impure.Value} {header : Header}
    (related : ClosureObjectRel state witness witness.closureDispatch
      witness.closureDescriptors address function arity captureKinds captures)
    (headerRead : state.readLiveHeader address = .ok header)
    (headerKind : header.kind = .closure)
    (fixedCount : header.aux2.toNat = captures.size)
    (extent : closureCaptureAddress address.value captures.size ≤
      state.heapCursor)
    (valid : state.FrontierInvariant) :
    ∃ words,
      readClosureOwnedReferences state address 0 captureKinds.toList =
        .ok words ∧
      OwnershipValuesRel witness words
        (closureOwnedValues captureKinds.toList captures.toList) ∧
      OwnedPayloadWordsRelAt captureSlotBytes state address header
        (closureOwnedCaptureIndices 0 captureKinds.toList) words := by
  obtain ⟨words, wordsRead, ownership⟩ :=
    related.readClosureOwnedReferences
  obtain ⟨metadata, metadataRead, _, _, _, _⟩ := related.metadata
  have heap :=
    (MemoryState.PrefixExtension.readLiveHeader_facts state address header
      headerRead).1
  have closureHeaderSuccess : ∃ decoded,
      readClosureHeader state address = .ok decoded := by
    cases result : readClosureHeader state address with
    | error failure =>
        unfold readClosureMetadata at metadataRead
        simp only [result, Bind.bind, Except.bind] at metadataRead
        contradiction
    | ok decoded => exact ⟨decoded, rfl⟩
  obtain ⟨decoded, decodedRead⟩ := closureHeaderSuccess
  have decodedEq : decoded = header := by
    have check := decodedRead
    unfold readClosureHeader at check
    simp only [heap, if_true] at check
    rw [headerRead] at check
    simp only [liftMemory, Bind.bind, Except.bind] at check
    split at check <;> split at check
    · simpa using (Except.ok.inj check).symm
    · contradiction
    · contradiction
    · contradiction
  subst decoded
  have kindCheck : (header.kind == ObjectKind.closure) = true := by
    rw [headerKind]
    decide
  have requiredFits :
      align8 (headerBytes +
        captureSlotBytes * header.aux2.toNat) ≤
          header.allocationBytes.toNat := by
    have check := decodedRead
    unfold readClosureHeader at check
    simp only [heap, if_true] at check
    rw [headerRead] at check
    simp only [liftMemory, Bind.bind, Except.bind] at check
    rw [kindCheck] at check
    simp only [if_true] at check
    split at check
    · rename_i validCheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at validCheck
      exact validCheck.2
    · contradiction
  have allocationFits :
      headerBytes + captureSlotBytes * captures.size ≤
        header.allocationBytes.toNat := by
    rw [← fixedCount]
    exact Nat.le_trans (align8_ge _) requiredFits
  have captureKindsSize : captureKinds.toList.length = captures.size := by
    simpa using related.captureKindsSize
  have payload := readClosureOwnedReferences_payload wordsRead
    (captureCount := captures.size) (by simp [captureKindsSize])
    allocationFits extent valid
  exact ⟨words, wordsRead, ownership, payload⟩

/-- A mapped-payload frame plus the current resident-memory relation exposes
an original owned word as the exact lazy `i32.load` result in the current
Wasm store.  This is the key bridge that allows earlier recursive releases
to modify headers while later parent payload lanes are loaded on demand. -/
theorem MappedPayloadFrameTransport.residentRead32
    {source current : MemoryState} {witness : RefinementWitness}
    (frame : MappedPayloadFrameTransport source current witness)
    {memory : Wasm.Mem} (memoryRelated : ResidentMemoryRel current memory)
    {location : Fir.LeanIR.Impure.Location} {object : Word32}
    {header : Header} {offset : Nat} {word : Word32}
    (mapped : witness.locations.lookup? location = some object)
    (headerRead : Header.read source.memory object = .ok header)
    (headerOwned : object.value + headerBytes ≤ source.heapCursor)
    (afterHeader : headerBytes ≤ offset)
    (within : offset + 4 ≤ header.allocationBytes.toNat)
    (sourceInBounds : object.value + offset + 3 < source.memory.size)
    (sourceRead : source.memory.readWord32 (object.value + offset) = .ok word) :
    ¬((UInt32.ofNat object.value).toNat +
        (UInt32.ofNat offset).toNat + 4 > memory.pages * wasmPageBytes) ∧
      memory.read32
        (UInt32.ofNat object.value + UInt32.ofNat offset) =
          UInt32.ofNat word.value := by
  have currentInBounds :
      object.value + offset + 3 < current.memory.size := by
    rw [frame.memorySize]
    exact sourceInBounds
  have currentRead :
      current.memory.readWord32 (object.value + offset) = .ok word := by
    rw [frame.readWord32 mapped headerRead headerOwned offset afterHeader within]
    exact sourceRead
  have residentRead :=
    memoryRelated.readWord32_eq_read32 currentInBounds currentRead
  have objectFits : object.value < UInt32.size := by
    simpa [wordModulus] using object.isLt
  have offsetFits : offset < UInt32.size := by
    have addressFits : object.value + offset + 3 < UInt32.size :=
      Nat.lt_of_lt_of_le currentInBounds memoryRelated.size_le
    omega
  constructor
  · rw [UInt32.toNat_ofNat_of_lt' objectFits,
      UInt32.toNat_ofNat_of_lt' offsetFits, ← memoryRelated.size_eq]
    omega
  · simpa [UInt32.ofNat_add] using residentRead

/-- Fuel-free semantic call chain for direct child traversal.  Each later
payload read is stated in the store produced by the preceding child release;
this is the exact framing obligation later discharged by the heap relation. -/
inductive ReleaseChildrenRunAt (stride : Nat)
    {host : Type} (env : Wasm.HostEnv host) (module : Wasm.Module)
    (decrementIndex : Nat) (object : UInt32) :
    List Nat → Wasm.Store host → Wasm.Store host → Prop where
  | nil (store : Wasm.Store host) :
      ReleaseChildrenRunAt stride env module decrementIndex object [] store store
  | cons {index : Nat} {indices : List Nat}
      {initial middle final : Wasm.Store host} {child : UInt32}
      (inBounds :
        ¬(object.toNat +
          (UInt32.ofNat (headerBytes + stride * index)).toNat + 4 >
          initial.mem.pages * wasmPageBytes))
      (memoryBound :
        initial.mem.pages * wasmPageBytes ≤ UInt32.size)
      (read : initial.mem.read32
        (object + UInt32.ofNat (headerBytes + stride * index)) = child)
      (call : Wasm.TerminatesWith env module decrementIndex initial
        [.i32 1, .i32 child]
        (fun next values => next = middle ∧ values = []))
      (tail : ReleaseChildrenRunAt stride env module decrementIndex object
        indices middle final) :
      ReleaseChildrenRunAt stride env module decrementIndex object
        (index :: indices) initial final

abbrev ReleaseChildrenRun
    {host : Type} (env : Wasm.HostEnv host) (module : Wasm.Module)
    (decrementIndex : Nat) (object : UInt32) :
    List Nat → Wasm.Store host → Wasm.Store host → Prop :=
  ReleaseChildrenRunAt objectSlotBytes env module decrementIndex object

/-- One smaller recursive resident ownership step, shared by constructor,
closure, and Array folds.  The relation covers both mapped heap children and
checked tagged/erased no-ops, and returns every invariant needed by the next
lazy payload load. -/
def ResidentOwnershipStep
    {host : Type} (env : Wasm.HostEnv host) (module : Wasm.Module)
    (decrementIndex fuel : Nat) (witness : RefinementWitness) : Prop :=
  ∀ {before : MemoryState} {beforeStore : Wasm.Store host}
      {semantic nextSemantic : Fir.LeanIR.Impure.RuntimeState}
      {word : Word32} {value : Fir.LeanIR.Impure.Value},
    OwnershipValueRel witness word value →
    LiveHeapRel before witness semantic →
    ResidentMemoryRel before beforeStore.mem →
    CanonicalMappedHeadersRel before witness →
    (match value with
    | .object (.heap child) =>
        Fir.LeanIR.Impure.decLocationFuel fuel semantic child
    | _ => .ok semantic) = .ok nextSemantic →
    ∃ after middleStore,
      decrementReferenceOnceFuel fuel before word true
          witness.closureDescriptors = .ok after ∧
      LiveHeapRel after witness nextSemantic ∧
      ResidentMemoryRel after middleStore.mem ∧
      CanonicalMappedHeadersRel after witness ∧
      MappedPayloadFrameTransport before after witness ∧
      Wasm.TerminatesWith env module decrementIndex beforeStore
        [.i32 1, .i32 (UInt32.ofNat word.value)]
        (fun next results => next = middleStore ∧ results = [])

/-- Common successful outcome of one fuel-indexed decrement across the
concrete heap and resident Wasm memory.  Constructor, closure, and Array
admission theorems differ only in how they establish this relation; the
installed call boundary can therefore be proved once. -/
def DecrementOnceSuccess
    {host : Type} (fuel : Nat) (state : MemoryState)
    (witness : RefinementWitness)
    (nextRuntime : Fir.LeanIR.Impure.RuntimeState)
    (address : Word32) (check : Bool)
    (result : MemoryState) (finalStore : Wasm.Store host) : Prop :=
  decrementReferenceOnceFuel fuel state address check
      witness.closureDescriptors = .ok result ∧
    LiveHeapRel result witness nextRuntime ∧
    ResidentMemoryRel result finalStore.mem ∧
    CanonicalMappedHeadersRel result witness ∧
    MappedPayloadFrameTransport state result witness

/-- Paired source/concrete/resident induction for a direct owned-child list.
The parent payload lanes are read from `source`; `sourceFrame` proves that all
earlier recursive ownership steps preserve them until each lazy Wasm load.
The abstract `step` premise is precisely the smaller recursive theorem needed
later by the full `fir_dec_once` fuel induction, including tagged and erased
no-op calls as well as mapped heap children. -/
theorem OwnershipValuesRel.releaseChildrenRun_refines
    {stride : Nat} {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {decrementIndex fuel : Nat}
    {source current : MemoryState} {witness : RefinementWitness}
    {runtime finalRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {object : Word32}
    {header : Header} {indices : List Nat} {words : List Word32}
    {values : List Fir.LeanIR.Impure.Value}
    {initial : Wasm.Store host}
    (ownership : OwnershipValuesRel witness words values)
    (payload : OwnedPayloadWordsRelAt stride source object header indices words)
    (mapped : witness.locations.lookup? location = some object)
    (headerRead : Header.read source.memory object = .ok header)
    (headerOwned : object.value + headerBytes ≤ source.heapCursor)
    (heap : LiveHeapRel current witness runtime)
    (memoryRelated : ResidentMemoryRel current initial.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel current witness)
    (sourceFrame : MappedPayloadFrameTransport source current witness)
    (step : ResidentOwnershipStep env module decrementIndex fuel witness)
    (semanticOperation :
      values.foldlM (init := runtime) (fun next value =>
        match value with
        | .object (.heap child) =>
            Fir.LeanIR.Impure.decLocationFuel fuel next child
        | _ => .ok next) = .ok finalRuntime) :
    ∃ finalState finalStore,
      words.foldlM (init := current) (fun next word =>
        decrementReferenceOnceFuel fuel next word true
          witness.closureDescriptors) = .ok finalState ∧
      LiveHeapRel finalState witness finalRuntime ∧
      ResidentMemoryRel finalState finalStore.mem ∧
      CanonicalMappedHeadersRel finalState witness ∧
      MappedPayloadFrameTransport source finalState witness ∧
      ReleaseChildrenRunAt stride env module decrementIndex
        (UInt32.ofNat object.value) indices initial finalStore := by
  induction ownership generalizing indices current initial runtime finalRuntime with
  | nil =>
      cases payload
      simp only [List.foldlM_nil] at semanticOperation ⊢
      have runtimeEq := Except.ok.inj semanticOperation
      subst finalRuntime
      exact ⟨current, initial, rfl, heap, memoryRelated, canonicalHeaders,
        sourceFrame, .nil initial⟩
  | @cons word value words values head tail ih =>
      cases payload with
      | @cons index indices _ _ within sourceInBounds sourceRead payloadTail =>
          simp only [List.foldlM_cons, Bind.bind, Except.bind]
            at semanticOperation
          cases headSemantic :
              (match value with
              | .object (.heap child) =>
                  Fir.LeanIR.Impure.decLocationFuel fuel runtime child
              | _ => .ok runtime) with
          | error fault =>
              rw [headSemantic] at semanticOperation
              contradiction
          | ok nextRuntime =>
              rw [headSemantic] at semanticOperation
              obtain ⟨nextState, middleStore, concreteHead, nextHeap,
                  nextMemory, nextCanonical, stepFrame, targetCall⟩ :=
                step head heap memoryRelated canonicalHeaders headSemantic
              obtain ⟨finalState, finalStore, concreteTail, finalHeap,
                  finalMemory, finalCanonical, finalFrame, tailRun⟩ :=
                ih payloadTail nextHeap nextMemory nextCanonical
                  (sourceFrame.trans stepFrame) semanticOperation
              have residentHead :=
                FirTalos.Concrete.ResidentRelease.MappedPayloadFrameTransport.residentRead32
                sourceFrame memoryRelated mapped headerRead headerOwned
                (offset := headerBytes + stride * index)
                (by omega) within
                (by simpa [Nat.add_assoc] using sourceInBounds)
                (by simpa [Nat.add_assoc] using sourceRead)
              refine ⟨finalState, finalStore, ?_, finalHeap, finalMemory,
                finalCanonical, finalFrame, ?_⟩
              · simp only [List.foldlM_cons, Bind.bind, Except.bind]
                rw [concreteHead]
                exact concreteTail
              · exact ReleaseChildrenRunAt.cons residentHead.1
                  (by rw [← memoryRelated.size_eq]; exact memoryRelated.size_le)
                  residentHead.2 targetCall tailRun

/-- Per-index guard used by the fixed-width constructor release frontier. -/
def guardedReleaseChildProgram
    (decrementIndex countLocal index : Nat) : Wasm.Program := [
  .const (UInt32.ofNat index),
  .localGet countLocal,
  .ltU,
  .iff 0 0 (releaseChildProgram decrementIndex index) []]

/-- Guarded traversal of a finite physical index frontier. -/
def guardedReleaseChildrenProgram
    (decrementIndex countLocal : Nat) : List Nat → Wasm.Program
  | [] => []
  | index :: rest =>
      guardedReleaseChildProgram decrementIndex countLocal index ++
        guardedReleaseChildrenProgram decrementIndex countLocal rest

/-- Exact fixed-frontier constructor-owned release body. -/
def constructorReleaseProgram (decrementIndex : Nat) : Wasm.Program := [
  .const (UInt32.ofNat
    Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit),
  .localGet countIndex,
  .ltU,
  .iff 0 0 [.unreachable]
    (guardedReleaseChildrenProgram decrementIndex countIndex
      (List.range Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit) ++
      [.ret])]

/-- Store-indexed execution evidence for a guarded child frontier.  Taken
entries carry the same exact load/call contract as direct descriptor fields;
skipped entries preserve the current store. -/
inductive GuardedReleaseChildrenRun
    {host : Type} (env : Wasm.HostEnv host) (module : Wasm.Module)
    (decrementIndex : Nat) (object count : UInt32) :
    List Nat → Wasm.Store host → Wasm.Store host → Prop where
  | nil (store : Wasm.Store host) :
      GuardedReleaseChildrenRun env module decrementIndex object count
        [] store store
  | skip {index : Nat} {indices : List Nat}
      {initial final : Wasm.Store host}
      (notTaken : ¬(UInt32.ofNat index < count))
      (tail : GuardedReleaseChildrenRun env module decrementIndex object count
        indices initial final) :
      GuardedReleaseChildrenRun env module decrementIndex object count
        (index :: indices) initial final
  | take {index : Nat} {indices : List Nat}
      {initial middle final : Wasm.Store host} {child : UInt32}
      (taken : UInt32.ofNat index < count)
      (inBounds :
        ¬(object.toNat +
          (UInt32.ofNat
            (headerBytes + target.semanticSlotBytes * index)).toNat + 4 >
          initial.mem.pages * wasmPageBytes))
      (read : initial.mem.read32
        (object + UInt32.ofNat
          (headerBytes + target.semanticSlotBytes * index)) = child)
      (call : Wasm.TerminatesWith env module decrementIndex initial
        [.i32 1, .i32 child]
        (fun next values => next = middle ∧ values = []))
      (tail : GuardedReleaseChildrenRun env module decrementIndex object count
        indices middle final) :
      GuardedReleaseChildrenRun env module decrementIndex object count
        (index :: indices) initial final

/-- Direct child-call evidence embeds into guarded traversal when every named
index is below the physical count. -/
theorem ReleaseChildrenRun.toGuarded
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {decrementIndex : Nat} {object count : UInt32}
    {indices : List Nat} {initial final : Wasm.Store host}
    (runs : ReleaseChildrenRun env module decrementIndex object
      indices initial final)
    (taken : ∀ index ∈ indices, UInt32.ofNat index < count) :
    GuardedReleaseChildrenRun env module decrementIndex object count
      indices initial final := by
  induction runs with
  | nil store => exact .nil store
  | @cons index indices initial middle final child inBounds _ read call tail ih =>
      apply GuardedReleaseChildrenRun.take (taken index (by simp))
        inBounds read call
      exact ih (by
        intro next member
        exact taken next (by simp [member]))

/-- A list of uniformly out-of-range indices forms a store-preserving guarded
suffix. -/
theorem GuardedReleaseChildrenRun.skipAll
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {decrementIndex : Nat} {object count : UInt32}
    (indices : List Nat) (store : Wasm.Store host)
    (notTaken : ∀ index ∈ indices, ¬(UInt32.ofNat index < count)) :
    GuardedReleaseChildrenRun env module decrementIndex object count
      indices store store := by
  induction indices with
  | nil => exact .nil store
  | cons index indices ih =>
      apply GuardedReleaseChildrenRun.skip (notTaken index (by simp))
      exact ih (by
        intro next member
        exact notTaken next (by simp [member]))

/-- Guarded child-call chains compose at their exact intermediate store. -/
theorem GuardedReleaseChildrenRun.append
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {decrementIndex : Nat} {object count : UInt32}
    {left right : List Nat} {initial middle final : Wasm.Store host}
    (leftRun : GuardedReleaseChildrenRun env module decrementIndex object count
      left initial middle)
    (rightRun : GuardedReleaseChildrenRun env module decrementIndex object count
      right middle final) :
    GuardedReleaseChildrenRun env module decrementIndex object count
      (left ++ right) initial final := by
  induction leftRun with
  | nil store => simpa using rightRun
  | skip notTaken tail ih =>
      exact .skip notTaken (ih rightRun)
  | take taken inBounds read call tail ih =>
      exact .take taken inBounds read call (ih rightRun)

/-- Complete the fixed constructor frontier from exact evidence for its live
fields.  Indices below `fieldCount` execute recursive decrements; every
remaining physical slot up to W7's limit is skipped without touching the
store. -/
theorem ReleaseChildrenRun.completeConstructorFrontier
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {decrementIndex fieldCount : Nat} {object count : UInt32}
    {initial final : Wasm.Store host}
    (runs : ReleaseChildrenRun env module decrementIndex object
      (List.range fieldCount) initial final)
    (fieldCountFits : fieldCount < UInt32.size)
    (withinLimit :
      fieldCount ≤ Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit)
    (countEq : count = UInt32.ofNat fieldCount) :
    GuardedReleaseChildrenRun env module decrementIndex object count
      (List.range Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit)
      initial final := by
  have active :
      GuardedReleaseChildrenRun env module decrementIndex object count
        (List.range fieldCount) initial final :=
    runs.toGuarded (by
      intro index member
      have indexLt : index < fieldCount := List.mem_range.mp member
      rw [UInt32.lt_iff_toNat_lt,
        UInt32.toNat_ofNat_of_lt' (indexLt.trans fieldCountFits), countEq,
        UInt32.toNat_ofNat_of_lt' fieldCountFits]
      exact indexLt)
  let remaining :=
    List.map (fun offset => fieldCount + offset)
      (List.range
        (Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit - fieldCount))
  have skipped :
      GuardedReleaseChildrenRun env module decrementIndex object count
        remaining final final :=
    GuardedReleaseChildrenRun.skipAll remaining final (by
      intro index member below
      rcases List.mem_map.mp member with ⟨offset, offsetMember, rfl⟩
      have offsetLt :
          offset <
            Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit - fieldCount :=
        List.mem_range.mp offsetMember
      have indexLt :
          fieldCount + offset <
            Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit := by
        omega
      have indexFits : fieldCount + offset < UInt32.size :=
        indexLt.trans (by decide)
      rw [countEq, UInt32.lt_iff_toNat_lt,
        UInt32.toNat_ofNat_of_lt' indexFits,
        UInt32.toNat_ofNat_of_lt' fieldCountFits] at below
      omega)
  have combined := active.append skipped
  have frontierEq :
      List.range Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit =
        List.range fieldCount ++ remaining := by
    rw [show Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit =
      fieldCount +
        (Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit - fieldCount) by
          omega,
      List.range_add]
  rw [frontierEq]
  exact combined

/-- Ordinary release control flow.  The count-zero and last-reference paths
remain explicit but opaque: the hot theorem below proves they are not entered. -/
def ordinaryReleaseProgram (lastReference : Wasm.Program) : Wasm.Program := [
  .localGet addressIndex,
  .load32 (UInt32.ofNat headerRefCountOffset),
  .localSet refCountIndex,
  .localGet refCountIndex,
  .const 0,
  .eq,
  .iff 0 0 [.unreachable] [
    .const 1,
    .localGet refCountIndex,
    .ltU,
    .iff 0 0 decrementAboveOneProgram lastReference]]

/-- Shared live-object dispatch with both cold branches supplied by the
caller.  Its hot path is independent of closure descriptors and payload kind. -/
def liveReleaseProgram (persistent lastReference : Wasm.Program) : Wasm.Program :=
  probeCompleteHeaderProgram ++ [
    .localGet flagsIndex,
    .const persistentFlag,
    .and,
    .const persistentFlag,
    .eq,
    .iff 0 0 persistent (ordinaryReleaseProgram lastReference)]

/-- Concrete function-entry frame of `fir_dec_once`. -/
def decrementEntry (object check : UInt32) : Wasm.Locals := {
  params := [.i32 object, .i32 check]
  locals := List.replicate 10 (.i32 0)
  values := [] }

/-- Calling the successfully generated and adapted decrement helper with the
physical Wasm argument stack constructs exactly the canonical proof frame.
The public call convention places the last source argument at the stack head,
so Talos reverses `[check, object]` into parameter order. -/
theorem adaptedDecrementOnceFunction_entry
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {targetFunction : Wasm.Function}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (adapted : FirTalos.function sourceModule sourceFunction =
      .ok targetFunction)
    (object check : UInt32) (tail : List Wasm.Value) :
    targetFunction.toLocals
        (([Wasm.Value.i32 check, Wasm.Value.i32 object] ++ tail).take
          targetFunction.numParams).reverse =
      decrementEntry object check := by
  obtain ⟨params, locals, _results⟩ :=
    adaptedDecrementOnceFunction_signature generated adapted
  simp [Wasm.Function.toLocals, Wasm.Function.numParams, params, locals,
    decrementEntry, Wasm.ValueType.zero]

/-- Entry-frame specialization for a decrement helper identified by one
coherent production installation. -/
theorem DecrementOnceInstallation.entry
    {sourceModule : Fir.Wasm.Module} {module : Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (object check : UInt32) (tail : List Wasm.Value) :
    installation.targetFunction.toLocals
        (([Wasm.Value.i32 check, Wasm.Value.i32 object] ++ tail).take
          installation.targetFunction.numParams).reverse =
      decrementEntry object check :=
  adaptedDecrementOnceFunction_entry installation.generated
    installation.adapted object check tail

/-- Lift an exact body-level return proof for the production decrement helper
to its installed public call.  The helper has no result lanes, so the caller's
operand tail is preserved exactly. -/
theorem DecrementOnceInstallation.terminatesWith_of_return_wp
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {store final : Wasm.Store host}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (object check : UInt32) (tail : List Wasm.Value)
    (bodyWP : Wasm.wp module installation.targetFunction.body
      (fun continuation => continuation = .Return final [])
      store (decrementEntry object check) env) :
    Wasm.TerminatesWith env module installation.index store
      ([Wasm.Value.i32 check, Wasm.Value.i32 object] ++ tail)
      (fun final' values => final' = final ∧ values = tail) := by
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    installation.notImport installation.installed
  rw [installation.entry object check tail]
  apply Wasm.wp.conseq _ bodyWP
  intro completion completed
  subst completion
  obtain ⟨params, _locals, results⟩ := installation.signature
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
    params, results]

/-- Checked no-op/trap gate shared by tagged and erased inputs. -/
def checkedNoopProgram : Wasm.Program := [
  .localGet checkIndex,
  .iff 0 0 [.ret] [.unreachable]]

/-- Exact Talos spelling of W7's caller-local checked decrement gate.  Tagged
words and zero fall through locally; only a nonzero untagged word calls the
stable recursive decrement helper. -/
def checkedDecrementLocalProgram
    (valueIndex decrementIndex : Nat) : Wasm.Program := [
  .localGet valueIndex,
  .const 1,
  .and,
  .iff 0 0 [] [
    .localGet valueIndex,
    .const 0,
    .eq,
    .iff 0 0 [] [
      .localGet valueIndex,
      .const 1,
      .call decrementIndex]]]

/-- The public caller-local gate adapts exactly for any production local.
This is the single syntactic bridge shared by the Array, ByteArray, Nat, and
String resident call sites. -/
theorem instructions_checkedDecrementLocal
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {value : Lean.FVarId} {valueIndex decrementIndex : Nat}
    (valueFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList) value =
        some valueIndex)
    (decrementFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) =
        some decrementIndex) :
    FirTalos.instructions sourceModule sourceFunction labels
      (Fir.Wasm.Emit.ResidentRelease.checkedDecrementLocal value) =
        .ok (checkedDecrementLocalProgram valueIndex decrementIndex) := by
  have sourceShape :
      Fir.Wasm.Emit.ResidentRelease.checkedDecrementLocal value = [
        .localGet value,
        .i32Const .uint32 1,
        .i32And,
        .ifElse [] [
          .localGet value,
          .i32Const .tobject 0,
          .i32Eq,
          .ifElse [] [
            .localGet value,
            .i32Const .uint32 1,
            .call (.declaration
              Fir.Wasm.Emit.ResidentRelease.decrementOnceName)]]] := by
    rfl
  rw [sourceShape]
  simp [checkedDecrementLocalProgram, FirTalos.instructions,
    FirTalos.instruction, valueFound, decrementFound, Bind.bind, Except.bind,
    pure, Except.pure]

/-- A tagged word is rejected by the caller-local heap test and falls through
without entering `fir_dec_once` or touching memory. -/
theorem wp_checkedDecrementLocalProgram_tagged
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {locals : Wasm.Locals} {valueIndex decrementIndex : Nat}
    {word : UInt32}
    (valueFound : locals.get valueIndex = some (.i32 word))
    (tagged : (1 : UInt32) &&& word ≠ 0)
    (continued : Q (.Fallthrough store locals)) :
    Wasm.wp module
      (checkedDecrementLocalProgram valueIndex decrementIndex)
      Q store locals env := by
  have valueFound' (values : List Wasm.Value) :
      ({ locals with values } : Wasm.Locals).get valueIndex =
        some (.i32 word) := by
    simpa using valueFound
  unfold checkedDecrementLocalProgram
  simp only [Wasm.wp_localGet_cons, valueFound', Wasm.wp_const_cons,
    Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos tagged]
  simpa only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    using continued

/-- Sequencing form of the tagged no-op gate.  The suffix resumes in exactly
the original store and locals because no ownership helper is called. -/
theorem wp_checkedDecrementLocalProgram_tagged_then
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {locals : Wasm.Locals} {valueIndex decrementIndex : Nat}
    {word : UInt32} {rest : Wasm.Program}
    (valueFound : locals.get valueIndex = some (.i32 word))
    (tagged : (1 : UInt32) &&& word ≠ 0)
    (continued : Wasm.wp module rest Q store locals env) :
    Wasm.wp module
      (checkedDecrementLocalProgram valueIndex decrementIndex ++ rest)
      Q store locals env := by
  have valueFound' (values : List Wasm.Value) :
      ({ locals with values } : Wasm.Locals).get valueIndex =
        some (.i32 word) := by
    simpa using valueFound
  unfold checkedDecrementLocalProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    valueFound', Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos tagged]
  simpa only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    using continued

/-- Physical zero takes the second caller-local no-op gate.  This is the
erased-value case and likewise leaves the store, locals, and operand stack
unchanged. -/
theorem wp_checkedDecrementLocalProgram_sentinel
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {locals : Wasm.Locals} {valueIndex decrementIndex : Nat}
    (valueFound : locals.get valueIndex = some (.i32 0))
    (continued : Q (.Fallthrough store locals)) :
    Wasm.wp module
      (checkedDecrementLocalProgram valueIndex decrementIndex)
      Q store locals env := by
  have valueFound' (values : List Wasm.Value) :
      ({ locals with values } : Wasm.Locals).get valueIndex =
        some (.i32 0) := by
    simpa using valueFound
  unfold checkedDecrementLocalProgram
  simp only [Wasm.wp_localGet_cons, valueFound', Wasm.wp_const_cons,
    Wasm.wp_and_cons]
  rw [show (1 : UInt32) &&& 0 = 0 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, valueFound', Wasm.wp_const_cons, Wasm.wp_eq_cons,
    if_true]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  simpa only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    using continued

/-- A nonzero untagged word reaches exactly one checked helper call.  The
caller-local proof is parameterized by that call's public `TerminatesWith`
theorem, so it reuses `fir_dec_once` rather than duplicating its body proof. -/
theorem wp_checkedDecrementLocalProgram_heap
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {locals : Wasm.Locals} {valueIndex decrementIndex : Nat}
    {word : UInt32}
    (valueFound : locals.get valueIndex = some (.i32 word))
    (taggedClear : (1 : UInt32) &&& word = 0)
    (nonzero : word ≠ 0)
    (callRun : Wasm.TerminatesWith env module decrementIndex store
      ([.i32 1, .i32 word] ++ locals.values)
      (fun final _ =>
        Q (.Fallthrough final { locals with values := locals.values }))) :
    Wasm.wp module
      (checkedDecrementLocalProgram valueIndex decrementIndex)
      Q store locals env := by
  have valueFound' (values : List Wasm.Value) :
      ({ locals with values } : Wasm.Locals).get valueIndex =
        some (.i32 word) := by
    simpa using valueFound
  unfold checkedDecrementLocalProgram
  simp only [Wasm.wp_localGet_cons, valueFound', Wasm.wp_const_cons,
    Wasm.wp_and_cons]
  rw [taggedClear]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, valueFound', Wasm.wp_const_cons, Wasm.wp_eq_cons,
    if_neg nonzero]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, valueFound', Wasm.wp_const_cons]
  apply Wasm.wp_call_tw callRun
  intro final values completed
  simpa only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    using completed

/-- Heap classification supplies both physical admission facts required by
the caller gate.  Consumers can therefore work with `Word32.classify` rather
than repeat low-bit and nonzero arithmetic. -/
theorem wp_checkedDecrementLocalProgram_classifiedHeap
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {locals : Wasm.Locals} {valueIndex decrementIndex : Nat}
    {word : Word32}
    (valueFound : locals.get valueIndex =
      some (.i32 (UInt32.ofNat word.value)))
    (heap : word.classify = .heap)
    (callRun : Wasm.TerminatesWith env module decrementIndex store
      ([.i32 1, .i32 (UInt32.ofNat word.value)] ++ locals.values)
      (fun final _ =>
        Q (.Fallthrough final { locals with values := locals.values }))) :
    Wasm.wp module
      (checkedDecrementLocalProgram valueIndex decrementIndex)
      Q store locals env := by
  have wordFits : word.value < UInt32.size := by
    simpa [UInt32.size, wordModulus] using word.isLt
  have wordNonzero : word.value ≠ 0 := by
    intro zero
    simp [Word32.classify, zero] at heap
  have physicalNonzero : UInt32.ofNat word.value ≠ 0 := by
    intro zero
    have zeroNat := congrArg UInt32.toNat zero
    rw [UInt32.toNat_ofNat_of_lt' wordFits] at zeroNat
    simp at zeroNat
    exact wordNonzero zeroNat
  have objectLowBit : UInt32.ofNat word.value &&& 1 = 0 := by
    have even : word.value % 2 = 0 := by
      by_contra notEven
      have modLt : word.value % 2 < 2 := Nat.mod_lt _ (by omega)
      have odd : word.value % 2 = 1 := by omega
      simp [Word32.classify, wordNonzero, odd] at heap
    apply UInt32.toNat_inj.mp
    simpa [Nat.and_one_is_mod] using even
  have taggedClear :
      (1 : UInt32) &&& UInt32.ofNat word.value = 0 := by
    simpa [UInt32.and_comm] using objectLowBit
  exact wp_checkedDecrementLocalProgram_heap valueFound taggedClear
    physicalNonzero callRun

/-- Sequencing form of the heap-classified checked-decrement rule.  It keeps
the caller's operand tail explicit and resumes an arbitrary suffix from the
callee's exact final store, so resident helpers can compose ownership effects
without reopening the decrement implementation. -/
theorem wp_checkedDecrementLocalProgram_classifiedHeap_then
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store final : Wasm.Store host}
    {locals : Wasm.Locals} {valueIndex decrementIndex : Nat}
    {word : Word32} {rest : Wasm.Program}
    (valueFound : locals.get valueIndex =
      some (.i32 (UInt32.ofNat word.value)))
    (heap : word.classify = .heap)
    (callRun : Wasm.TerminatesWith env module decrementIndex store
      ([.i32 1, .i32 (UInt32.ofNat word.value)] ++ locals.values)
      (fun next values => next = final ∧ values = locals.values))
    (continued : Wasm.wp module rest Q final locals env) :
    Wasm.wp module
      (checkedDecrementLocalProgram valueIndex decrementIndex ++ rest)
      Q store locals env := by
  have wordFits : word.value < UInt32.size := by
    simpa [UInt32.size, wordModulus] using word.isLt
  have wordNonzero : word.value ≠ 0 := by
    intro zero
    simp [Word32.classify, zero] at heap
  have physicalNonzero : UInt32.ofNat word.value ≠ 0 := by
    intro zero
    have zeroNat := congrArg UInt32.toNat zero
    rw [UInt32.toNat_ofNat_of_lt' wordFits] at zeroNat
    simp at zeroNat
    exact wordNonzero zeroNat
  have objectLowBit : UInt32.ofNat word.value &&& 1 = 0 := by
    have even : word.value % 2 = 0 := by
      by_contra notEven
      have modLt : word.value % 2 < 2 := Nat.mod_lt _ (by omega)
      have odd : word.value % 2 = 1 := by omega
      simp [Word32.classify, wordNonzero, odd] at heap
    apply UInt32.toNat_inj.mp
    simpa [Nat.and_one_is_mod] using even
  have taggedClear :
      (1 : UInt32) &&& UInt32.ofNat word.value = 0 := by
    simpa [UInt32.and_comm] using objectLowBit
  have valueFound' (values : List Wasm.Value) :
      ({ locals with values } : Wasm.Locals).get valueIndex =
        some (.i32 (UInt32.ofNat word.value)) := by
    simpa using valueFound
  unfold checkedDecrementLocalProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    valueFound', Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [taggedClear]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, valueFound', Wasm.wp_const_cons, Wasm.wp_eq_cons,
    if_neg physicalNonzero]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, valueFound', Wasm.wp_const_cons]
  apply Wasm.wp_call_tw callRun
  intro next values completed
  obtain ⟨rfl, rfl⟩ := completed
  simpa only [Wasm.wp_nil] using continued

/-- Complete `.tobject` caller classification.  Canonical immediates take the
local no-op; mapped objects and promoted tags are heap-classified and reuse
the supplied installed-helper theorem.  These are the only inhabitants of a
well-typed production `.tobject` local. -/
theorem ValueRel.wp_checkedDecrementLocalProgram_tobject
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {locals : Wasm.Locals} {valueIndex decrementIndex : Nat}
    {witness : RefinementWitness} {word : Word32}
    {semantic : Fir.LeanIR.Impure.Value}
    (valueRelated : ValueRel witness .tobject (.word32 word) semantic)
    (valid : witness.WellFormed)
    (valueFound : locals.get valueIndex =
      some (.i32 (UInt32.ofNat word.value)))
    (noop : Q (.Fallthrough store locals))
    (heapCall : word.classify = .heap →
      Wasm.TerminatesWith env module decrementIndex store
        ([.i32 1, .i32 (UInt32.ofNat word.value)] ++ locals.values)
        (fun final _ =>
          Q (.Fallthrough final { locals with values := locals.values }))) :
    Wasm.wp module
      (checkedDecrementLocalProgram valueIndex decrementIndex)
      Q store locals env := by
  cases valueRelated with
  | tobject referenceRelated =>
      cases referenceRelated with
      | heap heapRelated =>
          have classified := heapRelated.is_heap valid
          exact wp_checkedDecrementLocalProgram_classifiedHeap valueFound
            classified (heapCall classified)
      | tagged taggedRelated =>
          cases taggedRelated with
          | immediate payload fits =>
              apply wp_checkedDecrementLocalProgram_tagged valueFound
              · rw [UInt32.and_comm (1 : UInt32), ne_eq, ← UInt32.toNat_inj]
                simp [Word32.encodeImmediate]
              · exact noop
          | promoted found =>
              have classified := valid.promotedHeap _ _ found
              exact wp_checkedDecrementLocalProgram_classifiedHeap valueFound
                classified (heapCall classified)

/-- Complete sequencing rule for a well-typed `.tobject` local.  Immediate
values resume the suffix in the original store; heap values resume it in the
exact store returned by the public decrement theorem. -/
theorem ValueRel.wp_checkedDecrementLocalProgram_tobject_then
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {locals : Wasm.Locals} {valueIndex decrementIndex : Nat}
    {witness : RefinementWitness} {word : Word32}
    {semantic : Fir.LeanIR.Impure.Value} {rest : Wasm.Program}
    (valueRelated : ValueRel witness .tobject (.word32 word) semantic)
    (valid : witness.WellFormed)
    (valueFound : locals.get valueIndex =
      some (.i32 (UInt32.ofNat word.value)))
    (noop : Wasm.wp module rest Q store locals env)
    (heapCall : word.classify = .heap →
      ∃ final,
        Wasm.TerminatesWith env module decrementIndex store
          ([.i32 1, .i32 (UInt32.ofNat word.value)] ++ locals.values)
          (fun next values => next = final ∧ values = locals.values) ∧
        Wasm.wp module rest Q final locals env) :
    Wasm.wp module
      (checkedDecrementLocalProgram valueIndex decrementIndex ++ rest)
      Q store locals env := by
  cases valueRelated with
  | tobject referenceRelated =>
      cases referenceRelated with
      | heap heapRelated =>
          have classified := heapRelated.is_heap valid
          obtain ⟨final, callRun, continued⟩ := heapCall classified
          exact wp_checkedDecrementLocalProgram_classifiedHeap_then valueFound
            classified callRun continued
      | tagged taggedRelated =>
          cases taggedRelated with
          | immediate payload fits =>
              apply wp_checkedDecrementLocalProgram_tagged_then valueFound
              · rw [UInt32.and_comm (1 : UInt32), ne_eq, ← UInt32.toNat_inj]
                simp [Word32.encodeImmediate]
              · exact noop
          | promoted found =>
              have classified := valid.promotedHeap _ _ found
              obtain ⟨final, callRun, continued⟩ := heapCall classified
              exact wp_checkedDecrementLocalProgram_classifiedHeap_then
                valueFound classified callRun continued

/-- Consume one semantic/concrete/resident ownership step at a caller-local
checked decrement.  This is the common heap-valued bridge used by container
mutations: recursive release stays behind `ResidentOwnershipStep`, while the
caller receives every relation needed to continue safely in the returned
store. -/
theorem ResidentOwnershipStep.wp_checkedDecrementLocalProgram_heap_then
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {decrementIndex fuel : Nat} {witness : RefinementWitness}
    {before : MemoryState} {beforeStore : Wasm.Store host}
    {semantic nextSemantic : Fir.LeanIR.Impure.RuntimeState}
    {word : Word32} {value : Fir.LeanIR.Impure.Value}
    {locals : Wasm.Locals} {valueIndex : Nat}
    {rest : Wasm.Program} {Q : Wasm.Assertion host}
    (step : ResidentOwnershipStep env module decrementIndex fuel witness)
    (ownership : OwnershipValueRel witness word value)
    (related : LiveHeapRel before witness semantic)
    (memoryRelated : ResidentMemoryRel before beforeStore.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel before witness)
    (semanticOperation :
      (match value with
      | .object (.heap child) =>
          Fir.LeanIR.Impure.decLocationFuel fuel semantic child
      | _ => .ok semantic) = .ok nextSemantic)
    (valueFound : locals.get valueIndex =
      some (.i32 (UInt32.ofNat word.value)))
    (stackEmpty : locals.values = [])
    (heap : word.classify = .heap)
    (continued : ∀ after middleStore,
      decrementReferenceOnceFuel fuel before word true
          witness.closureDescriptors = .ok after →
      LiveHeapRel after witness nextSemantic →
      ResidentMemoryRel after middleStore.mem →
      CanonicalMappedHeadersRel after witness →
      MappedPayloadFrameTransport before after witness →
      Wasm.wp module rest Q middleStore locals env) :
    Wasm.wp module
      (checkedDecrementLocalProgram valueIndex decrementIndex ++ rest)
      Q beforeStore locals env := by
  obtain ⟨after, middleStore, concreteOperation, finalRelated,
      finalMemory, canonicalAfter, payloadFrame, callRun⟩ :=
    step ownership related memoryRelated canonicalHeaders semanticOperation
  have callRun' : Wasm.TerminatesWith env module decrementIndex beforeStore
      ([.i32 1, .i32 (UInt32.ofNat word.value)] ++ locals.values)
      (fun next values => next = middleStore ∧ values = locals.values) := by
    simpa [stackEmpty] using callRun
  exact wp_checkedDecrementLocalProgram_classifiedHeap_then valueFound heap
    callRun' (continued after middleStore concreteOperation finalRelated
      finalMemory canonicalAfter payloadFrame)

/-- Exact `.object` lanes are already heap-only.  Resident call sites typed
this way retain their existing direct helper path and need no scalar gate. -/
theorem ValueRel.object_classify_heap
    {witness : RefinementWitness} {word : Word32}
    {semantic : Fir.LeanIR.Impure.Value}
    (related : ValueRel witness .object (.word32 word) semantic)
    (valid : witness.WellFormed) :
    word.classify = .heap := by
  cases related with
  | object heapRelated => exact heapRelated.is_heap valid

/-- Exact erased typing justifies the zero no-op semantically; an arbitrary
physical zero is not admitted through the `.tobject` relation. -/
theorem ValueRel.wp_checkedDecrementLocalProgram_erased
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {locals : Wasm.Locals} {valueIndex decrementIndex : Nat}
    {witness : RefinementWitness} {word : Word32}
    {semantic : Fir.LeanIR.Impure.Value}
    (valueRelated : ValueRel witness .erased (.word32 word) semantic)
    (valueFound : locals.get valueIndex =
      some (.i32 (UInt32.ofNat word.value)))
    (noop : Q (.Fallthrough store locals)) :
    Wasm.wp module
      (checkedDecrementLocalProgram valueIndex decrementIndex)
      Q store locals env := by
  cases valueRelated with
  | erased =>
      apply wp_checkedDecrementLocalProgram_sentinel
      · simpa [Word32.zero] using valueFound
      · exact noop

/-- The checked no-op fragment in the production decrement body adapts
exactly.  Its symbolic parameter is recovered from the generated function,
so this theorem neither exposes private emitter identifiers nor accepts a
caller-supplied body shape. -/
theorem instructions_checkedNoop
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction) :
    FirTalos.instructions sourceModule sourceFunction labels
      Fir.Wasm.Emit.ResidentRelease.checkedNoop =
        .ok checkedNoopProgram := by
  have checkFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.params[1]!.1 = some checkIndex := by
    simpa [checkIndex] using
      generatedDecrementOnceFunction_parameterFound generated (1 : Fin 2)
  have checkedShape : Fir.Wasm.Emit.ResidentRelease.checkedNoop =
      [.localGet sourceFunction.params[1]!.1,
        .ifElse [.ret] [.unreachable]] := by
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
    split at generated
    · contradiction
    · simp only [Bind.bind, Except.bind] at generated
      split at generated
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generated
        subst sourceFunction
        rfl
  rw [checkedShape]
  simp [checkedNoopProgram, FirTalos.instructions, FirTalos.instruction,
    checkFound, Bind.bind, Except.bind, pure, Except.pure]

/-- Exact Talos spelling of W7's persistent-object branch.  Ordinary
persistent objects return unchanged; the distinguished promoted-Nat encoding
retains the checked tagged-value behavior. -/
def persistentReleaseProgram : Wasm.Program := [
  .localGet addressIndex,
  .load32 (UInt32.ofNat headerKindOffset),
  .localSet kindIndex,
  .localGet addressIndex,
  .load32 (UInt32.ofNat headerAux0Offset),
  .localSet markerIndex,
  .localGet kindIndex,
  .const ObjectKind.natural.code,
  .eq,
    .iff 0 0 [
      .localGet addressIndex,
      .load32 (UInt32.ofNat headerAux0Offset),
      .const promotedTagMarker,
      .eq,
      .iff 0 0 checkedNoopProgram [.ret]] [.ret]]

/-- Computation-level adaptation of W7's production last-reference prefix.
The symbolic header-release call resolves to the recorded module index, and
all remaining success or failure is exactly that of the descriptor-dependent
owned-object dispatcher. -/
theorem instructions_lastReferenceReleaseBody_eq
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {ownedSource lastSource : List Fir.Wasm.Instruction}
    {releaseHeaderIndex : Nat}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (ownedGenerated :
      Fir.Wasm.Emit.ResidentRelease.ownedReleaseBody descriptors =
        .ok ownedSource)
    (lastGenerated :
      Fir.Wasm.Emit.ResidentRelease.lastReferenceReleaseBody descriptors =
        .ok lastSource)
    (releaseHeaderFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.releaseHeaderName) =
        some releaseHeaderIndex) :
    FirTalos.instructions sourceModule sourceFunction labels lastSource = (do
      let ownedTarget ←
        FirTalos.instructions sourceModule sourceFunction labels ownedSource
      pure (lastReferenceProgram releaseHeaderIndex ownedTarget)) := by
  have addressFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[0]!.1 = some addressIndex := by
    simpa [addressIndex] using
      generatedDecrementOnceFunction_localFound generated (0 : Fin 10)
  have kindFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[1]!.1 = some kindIndex := by
    simpa [kindIndex] using
      generatedDecrementOnceFunction_localFound generated (1 : Fin 10)
  have countFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[2]!.1 = some countIndex := by
    simpa [countIndex] using
      generatedDecrementOnceFunction_localFound generated (2 : Fin 10)
  have captureCountFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[3]!.1 = some captureCountIndex := by
    simpa [captureCountIndex] using
      generatedDecrementOnceFunction_localFound generated (3 : Fin 10)
  have markerFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[7]!.1 = some markerIndex := by
    simpa [markerIndex] using
      generatedDecrementOnceFunction_localFound generated (7 : Fin 10)
  have sourceShape : lastSource = [
      .localGet sourceFunction.locals[0]!.1,
      .i32Load .uint32
        (Fir.Wasm.Emit.ResidentRelease.u32 headerKindOffset),
      .localSet sourceFunction.locals[1]!.1,
      .localGet sourceFunction.locals[0]!.1,
      .i32Load .uint32
        (Fir.Wasm.Emit.ResidentRelease.u32 headerAux0Offset),
      .localSet sourceFunction.locals[7]!.1,
      .localGet sourceFunction.locals[0]!.1,
      .i32Load .uint32
        (Fir.Wasm.Emit.ResidentRelease.u32 headerAux1Offset),
      .localSet sourceFunction.locals[2]!.1,
      .localGet sourceFunction.locals[0]!.1,
      .i32Load .uint32
        (Fir.Wasm.Emit.ResidentRelease.u32 headerAux2Offset),
      .localSet sourceFunction.locals[3]!.1,
      .localGet sourceFunction.locals[0]!.1,
      .call (.declaration
        Fir.Wasm.Emit.ResidentRelease.releaseHeaderName)] ++ ownedSource := by
    have generatedEq := generated
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generatedEq
    split at generatedEq
    · contradiction
    · simp only [Bind.bind, Except.bind] at generatedEq
      split at generatedEq
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generatedEq
        subst sourceFunction
        unfold Fir.Wasm.Emit.ResidentRelease.lastReferenceReleaseBody at lastGenerated
        rw [ownedGenerated] at lastGenerated
        simpa using lastGenerated.symm
  rw [sourceShape, FirTalos.Correctness.instructions_append]
  cases ownedAdapted :
      FirTalos.instructions sourceModule sourceFunction labels ownedSource <;>
    simp [lastReferenceProgram, Fir.Wasm.Emit.ResidentRelease.u32,
      FirTalos.instructions, FirTalos.instruction, addressFound, kindFound,
      countFound, captureCountFound, markerFound, releaseHeaderFound,
      Bind.bind, Except.bind, pure, Except.pure]

/-- Successful owned-dispatch adaptation specializes the computation-level
last-reference boundary to the exact Talos prefix used by semantic proofs. -/
theorem instructions_lastReferenceReleaseBody
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {ownedSource lastSource : List Fir.Wasm.Instruction}
    {ownedTarget : Wasm.Program} {releaseHeaderIndex : Nat}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (ownedGenerated :
      Fir.Wasm.Emit.ResidentRelease.ownedReleaseBody descriptors =
        .ok ownedSource)
    (lastGenerated :
      Fir.Wasm.Emit.ResidentRelease.lastReferenceReleaseBody descriptors =
        .ok lastSource)
    (releaseHeaderFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.releaseHeaderName) =
        some releaseHeaderIndex)
    (ownedAdapted :
      FirTalos.instructions sourceModule sourceFunction labels ownedSource =
        .ok ownedTarget) :
    FirTalos.instructions sourceModule sourceFunction labels lastSource =
      .ok (lastReferenceProgram releaseHeaderIndex ownedTarget) := by
  rw [instructions_lastReferenceReleaseBody_eq generated ownedGenerated
    lastGenerated releaseHeaderFound, ownedAdapted]
  rfl

/-- Computation-level form of local equality dispatch.  This exposes exact
adapter failure and success while keeping the proof independent of the size
of either branch. -/
theorem instructions_localEqDispatch_eq
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {sourceLocal : Lean.FVarId} {targetLocal : Nat} {code : UInt32}
    {thenSource elseSource : List Fir.Wasm.Instruction}
    (localFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceLocal = some targetLocal) :
    FirTalos.instructions sourceModule sourceFunction labels
      [.localGet sourceLocal, .i32Const .uint32 code, .i32Eq,
        .ifElse thenSource elseSource] = (do
      let thenTarget ← FirTalos.instructions sourceModule sourceFunction
        (none :: labels)
        thenSource
      let elseTarget ← FirTalos.instructions sourceModule sourceFunction
        (none :: labels)
        elseSource
      pure [.localGet targetLocal, .const code, .eq,
        .iff 0 0 thenTarget elseTarget]) := by
  cases thenAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: labels)
      thenSource <;>
    cases elseAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: labels)
      elseSource <;>
    simp [FirTalos.instructions, FirTalos.instruction, localFound,
      thenAdapted, elseAdapted, Bind.bind, Except.bind, pure, Except.pure]

/-- A resolved local equality test adapts compositionally from its two
branches.  Object-kind, closure-descriptor, and capture-count dispatch all
share this four-instruction boundary. -/
theorem instructions_localEqDispatch
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {sourceLocal : Lean.FVarId} {targetLocal : Nat} {code : UInt32}
    {thenSource elseSource : List Fir.Wasm.Instruction}
    {thenTarget elseTarget : Wasm.Program}
    (localFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceLocal = some targetLocal)
    (thenAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: labels)
      thenSource = .ok thenTarget)
    (elseAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: labels)
      elseSource = .ok elseTarget) :
    FirTalos.instructions sourceModule sourceFunction labels
      [.localGet sourceLocal, .i32Const .uint32 code, .i32Eq,
        .ifElse thenSource elseSource] = .ok [
      .localGet targetLocal, .const code, .eq,
      .iff 0 0 thenTarget elseTarget] := by
  rw [instructions_localEqDispatch_eq localFound, thenAdapted, elseAdapted]
  rfl

/-- A source object-kind test adapts compositionally from its two branches.
This is the common adapter boundary for constructor, closure, and opaque
dispatch in the resident release helper. -/
theorem instructions_kindDispatch
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {kindLocal : Lean.FVarId} {kindCode : UInt32}
    {thenSource elseSource : List Fir.Wasm.Instruction}
    {thenTarget elseTarget : Wasm.Program}
    (kindFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      kindLocal = some kindIndex)
    (thenAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: labels)
      thenSource = .ok thenTarget)
    (elseAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: labels)
      elseSource = .ok elseTarget) :
    FirTalos.instructions sourceModule sourceFunction labels
      [.localGet kindLocal, .i32Const .uint32 kindCode, .i32Eq,
        .ifElse thenSource elseSource] = .ok [
      .localGet kindIndex, .const kindCode, .eq,
      .iff 0 0 thenTarget elseTarget] := by
  exact instructions_localEqDispatch kindFound thenAdapted elseAdapted

/-- Computation-level adaptation of the generated three-way owned dispatcher.
Exact success and failure are inherited from the three branch adaptations. -/
theorem instructions_ownedReleaseBody_eq
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {closureSource ownedSource : List Fir.Wasm.Instruction}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (closureGenerated :
      Fir.Wasm.Emit.ResidentRelease.descriptorReleaseBody
          (recycle := false) descriptors.toList 0 = .ok closureSource)
    (ownedGenerated :
      Fir.Wasm.Emit.ResidentRelease.ownedReleaseBody descriptors =
        .ok ownedSource) :
    FirTalos.instructions sourceModule sourceFunction labels ownedSource = (do
      let constructorTarget ← FirTalos.instructions sourceModule sourceFunction
        (none :: labels) Fir.Wasm.Emit.ResidentRelease.constructorReleaseBody
      let closureTarget ← FirTalos.instructions sourceModule sourceFunction
        (none :: none :: labels) closureSource
      let opaqueTarget ← FirTalos.instructions sourceModule sourceFunction
        (none :: none :: none :: labels)
          Fir.Wasm.Emit.ResidentRelease.opaqueReleaseBody
      pure (ownedReleaseProgram constructorTarget closureTarget opaqueTarget)) := by
  have kindFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[1]!.1 = some kindIndex := by
    simpa [kindIndex] using
      generatedDecrementOnceFunction_localFound generated (1 : Fin 10)
  have sourceShape : ownedSource =
      [.localGet sourceFunction.locals[1]!.1,
        .i32Const .uint32 ObjectKind.constructor.code,
        .i32Eq,
        .ifElse Fir.Wasm.Emit.ResidentRelease.constructorReleaseBody
          ([.localGet sourceFunction.locals[1]!.1,
            .i32Const .uint32 ObjectKind.closure.code,
            .i32Eq,
            .ifElse closureSource
              ([.localGet sourceFunction.locals[1]!.1,
                .i32Const .uint32 ObjectKind.opaque.code,
                .i32Eq,
                .ifElse Fir.Wasm.Emit.ResidentRelease.opaqueReleaseBody
                  [.ret]])])] := by
    have generatedEq := generated
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generatedEq
    split at generatedEq
    · contradiction
    · simp only [Bind.bind, Except.bind] at generatedEq
      split at generatedEq
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generatedEq
        subst sourceFunction
        unfold Fir.Wasm.Emit.ResidentRelease.ownedReleaseBody at ownedGenerated
        rw [closureGenerated] at ownedGenerated
        simpa [Fir.Wasm.Emit.ResidentRelease.equalsConst,
          Fir.Wasm.Emit.ResidentRelease.finishReleaseBody] using
          ownedGenerated.symm
  have opaqueEq := instructions_localEqDispatch_eq
    (sourceModule := sourceModule)
    (labels := none :: none :: labels)
    (code := ObjectKind.opaque.code)
    (thenSource := Fir.Wasm.Emit.ResidentRelease.opaqueReleaseBody)
    (elseSource := [.ret]) kindFound
  have closureEq := instructions_localEqDispatch_eq
    (sourceModule := sourceModule)
    (labels := none :: labels)
    (code := ObjectKind.closure.code) (thenSource := closureSource)
    (elseSource :=
      [.localGet sourceFunction.locals[1]!.1,
        .i32Const .uint32 ObjectKind.opaque.code,
        .i32Eq,
        .ifElse Fir.Wasm.Emit.ResidentRelease.opaqueReleaseBody [.ret]])
    kindFound
  have constructorEq := instructions_localEqDispatch_eq
    (sourceModule := sourceModule)
    (labels := labels)
    (code := ObjectKind.constructor.code)
    (thenSource := Fir.Wasm.Emit.ResidentRelease.constructorReleaseBody)
    (elseSource :=
      [.localGet sourceFunction.locals[1]!.1,
        .i32Const .uint32 ObjectKind.closure.code,
        .i32Eq,
        .ifElse closureSource
          ([.localGet sourceFunction.locals[1]!.1,
            .i32Const .uint32 ObjectKind.opaque.code,
            .i32Eq,
            .ifElse Fir.Wasm.Emit.ResidentRelease.opaqueReleaseBody
              [.ret]])]) kindFound
  have returnAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: none :: none :: labels) [.ret] = .ok [.ret] := by
    simp [FirTalos.instructions, FirTalos.instruction, Bind.bind,
      Except.bind, pure, Except.pure]
  rw [sourceShape, constructorEq, closureEq, opaqueEq, returnAdapted]
  cases constructorAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: labels) Fir.Wasm.Emit.ResidentRelease.constructorReleaseBody <;>
    cases closureAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: none :: labels) closureSource <;>
    cases opaqueAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: none :: none :: labels)
        Fir.Wasm.Emit.ResidentRelease.opaqueReleaseBody <;>
    simp [ownedReleaseProgram, Bind.bind, Except.bind, pure, Except.pure]

/-- Successful adaptation of the three object-kind branches determines the
exact resident owned-object dispatcher.  Generation supplies the symbolic
kind local and closure descriptor body; no body-shape certificate is exposed
to clients. -/
theorem instructions_ownedReleaseBody
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {closureSource ownedSource : List Fir.Wasm.Instruction}
    {constructorTarget closureTarget opaqueTarget : Wasm.Program}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (closureGenerated :
      Fir.Wasm.Emit.ResidentRelease.descriptorReleaseBody
          (recycle := false) descriptors.toList 0 = .ok closureSource)
    (ownedGenerated :
      Fir.Wasm.Emit.ResidentRelease.ownedReleaseBody descriptors =
        .ok ownedSource)
    (constructorAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: labels)
      Fir.Wasm.Emit.ResidentRelease.constructorReleaseBody =
        .ok constructorTarget)
    (closureAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: none :: labels)
      closureSource = .ok closureTarget)
    (opaqueAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: none :: none :: labels)
      Fir.Wasm.Emit.ResidentRelease.opaqueReleaseBody = .ok opaqueTarget) :
    FirTalos.instructions sourceModule sourceFunction labels ownedSource =
      .ok (ownedReleaseProgram constructorTarget closureTarget opaqueTarget) := by
  rw [instructions_ownedReleaseBody_eq generated closureGenerated
    ownedGenerated, constructorAdapted, closureAdapted, opaqueAdapted]
  rfl

/-- One generated owned-child release adapts to the exact recursive call.
The generated function fixes the address local while installation resolves
the recursive declaration to its concrete module index. -/
theorem instructions_releaseChild
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function} {decrementIndex index : Nat}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (selfFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) =
        some decrementIndex) :
    FirTalos.instructions sourceModule sourceFunction labels
      (Fir.Wasm.Emit.ResidentRelease.releaseChild index) =
        .ok (releaseChildProgram decrementIndex index) := by
  have addressFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[0]!.1 = some addressIndex := by
    simpa [addressIndex] using
      generatedDecrementOnceFunction_localFound generated (0 : Fin 10)
  have sourceShape : Fir.Wasm.Emit.ResidentRelease.releaseChild index =
      [.localGet sourceFunction.locals[0]!.1,
        .i32Load .tobject
          (Fir.Wasm.Emit.ResidentRelease.u32
            (headerBytes + target.semanticSlotBytes * index)),
        .i32Const .uint32 1,
        .call (.declaration
          Fir.Wasm.Emit.ResidentRelease.decrementOnceName)] := by
    have generatedEq := generated
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generatedEq
    split at generatedEq
    · contradiction
    · simp only [Bind.bind, Except.bind] at generatedEq
      split at generatedEq
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generatedEq
        subst sourceFunction
        rfl
  rw [sourceShape]
  simp [releaseChildProgram, releaseChildProgramAt, objectSlotBytes,
    Fir.Wasm.Emit.ResidentRelease.u32, FirTalos.instructions,
    FirTalos.instruction, addressFound, selfFound, Bind.bind, Except.bind,
    pure, Except.pure]

/-- One generated constructor-frontier guard adapts compositionally from its
recursive child release. -/
theorem instructions_guardedReleaseChild
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function} {decrementIndex index : Nat}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (selfFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) =
        some decrementIndex) :
    FirTalos.instructions sourceModule sourceFunction labels
      [.i32Const .uint32 (Fir.Wasm.Emit.ResidentRelease.u32 index),
        .localGet sourceFunction.locals[2]!.1,
        .i32LtU,
        .ifElse (Fir.Wasm.Emit.ResidentRelease.releaseChild index) []] =
      .ok (guardedReleaseChildProgram decrementIndex countIndex index) := by
  have countFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[2]!.1 = some countIndex := by
    simpa [countIndex] using
      generatedDecrementOnceFunction_localFound generated (2 : Fin 10)
  have childAdapted := instructions_releaseChild
    (sourceModule := sourceModule) (labels := none :: labels)
      (index := index) generated selfFound
  have emptyAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: labels) [] = .ok [] := by
    simp [FirTalos.instructions, pure, Except.pure]
  have branchAdapted := FirTalos.Correctness.instruction_ifElse
    childAdapted emptyAdapted
  simp [guardedReleaseChildProgram, Fir.Wasm.Emit.ResidentRelease.u32,
    FirTalos.instructions, FirTalos.instruction, countFound, branchAdapted,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Generated guarded child releases adapt homomorphically over any physical
field frontier. -/
theorem instructions_guardedReleaseChildren
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function} {decrementIndex : Nat}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (selfFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) =
        some decrementIndex)
    (indices : List Nat) :
    FirTalos.instructions sourceModule sourceFunction labels
      (indices.flatMap fun index =>
        [.i32Const .uint32 (Fir.Wasm.Emit.ResidentRelease.u32 index),
          .localGet sourceFunction.locals[2]!.1,
          .i32LtU,
          .ifElse (Fir.Wasm.Emit.ResidentRelease.releaseChild index) []]) =
      .ok (guardedReleaseChildrenProgram decrementIndex countIndex indices) := by
  induction indices with
  | nil =>
      simp [guardedReleaseChildrenProgram, FirTalos.instructions,
        pure, Except.pure]
  | cons index indices ih =>
      simp only [List.flatMap_cons]
      rw [FirTalos.Correctness.instructions_append_of_success
        (instructions_guardedReleaseChild
          (sourceModule := sourceModule) (index := index) generated selfFound)
        ih]
      rfl

/-- The generated fixed constructor frontier adapts to the exact target body
used by the constructor ownership proof. -/
theorem instructions_constructorReleaseBody
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function} {decrementIndex : Nat}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (selfFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) =
        some decrementIndex) :
    FirTalos.instructions sourceModule sourceFunction labels
      Fir.Wasm.Emit.ResidentRelease.constructorReleaseBody =
        .ok (constructorReleaseProgram decrementIndex) := by
  have countFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[2]!.1 = some countIndex := by
    simpa [countIndex] using
      generatedDecrementOnceFunction_localFound generated (2 : Fin 10)
  have sourceShape : Fir.Wasm.Emit.ResidentRelease.constructorReleaseBody =
      [.i32Const .uint32 (Fir.Wasm.Emit.ResidentRelease.u32
          Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit),
        .localGet sourceFunction.locals[2]!.1,
        .i32LtU,
        .ifElse [.unreachable]
          (((List.range Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit).flatMap
            fun index =>
              [.i32Const .uint32 (Fir.Wasm.Emit.ResidentRelease.u32 index),
                .localGet sourceFunction.locals[2]!.1,
                .i32LtU,
                .ifElse (Fir.Wasm.Emit.ResidentRelease.releaseChild index) []]) ++
            [.ret])] := by
    have generatedEq := generated
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generatedEq
    split at generatedEq
    · contradiction
    · simp only [Bind.bind, Except.bind] at generatedEq
      split at generatedEq
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generatedEq
        subst sourceFunction
        rfl
  have fieldsAdapted := instructions_guardedReleaseChildren
    (sourceModule := sourceModule) (labels := none :: labels)
      generated selfFound
      (List.range Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit)
  have returnAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: labels) [.ret] = .ok [.ret] := by
    simp [FirTalos.instructions, FirTalos.instruction, Bind.bind,
      Except.bind, pure, Except.pure]
  have fieldsReturned := FirTalos.Correctness.instructions_append_of_success
    fieldsAdapted returnAdapted
  have trapAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: labels) [.unreachable] = .ok [.unreachable] := by
    simp [FirTalos.instructions, FirTalos.instruction, Bind.bind,
      Except.bind, pure, Except.pure]
  have branchAdapted := FirTalos.Correctness.instruction_ifElse
    trapAdapted fieldsReturned
  rw [sourceShape]
  have limitAdapted : FirTalos.instruction sourceModule sourceFunction labels
      (.i32Const .uint32 (Fir.Wasm.Emit.ResidentRelease.u32
        Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit)) =
      .ok (.const (Fir.Wasm.Emit.ResidentRelease.u32
        Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit)) := by
    simp [FirTalos.instruction, pure, Except.pure]
  have countAdapted := FirTalos.Correctness.instruction_localGet
    (sourceModule := sourceModule) (labels := labels) countFound
  have lessAdapted : FirTalos.instruction sourceModule sourceFunction labels
      .i32LtU = .ok .ltU := by
    simp [FirTalos.instruction, pure, Except.pure]
  simp only [FirTalos.instructions, limitAdapted, countAdapted, lessAdapted,
    branchAdapted, Bind.bind, Except.bind, pure, Except.pure]
  rfl

/-- Generated direct child releases adapt homomorphically over any physical
index list.  Closure descriptors reuse this theorem after filtering their
object-valued captures. -/
theorem instructions_releaseChildren
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function} {decrementIndex : Nat}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (selfFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) =
        some decrementIndex)
    (indices : List Nat) :
    FirTalos.instructions sourceModule sourceFunction labels
      (indices.flatMap Fir.Wasm.Emit.ResidentRelease.releaseChild) =
        .ok (releaseChildrenProgram decrementIndex indices) := by
  induction indices with
  | nil =>
      simp [releaseChildrenProgram, releaseChildrenProgramAt,
        FirTalos.instructions, pure, Except.pure]
  | cons index indices ih =>
      simp only [List.flatMap_cons]
      rw [FirTalos.Correctness.instructions_append_of_success
        (instructions_releaseChild
          (sourceModule := sourceModule) (index := index) generated selfFound)
        ih]
      rfl

theorem instructions_releaseCaptureChild
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function} {decrementIndex index : Nat}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (selfFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) =
        some decrementIndex) :
    FirTalos.instructions sourceModule sourceFunction labels
      (Fir.Wasm.Emit.ResidentRelease.releaseCaptureChild index) =
        .ok (releaseChildProgramAt captureSlotBytes decrementIndex index) := by
  have addressFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[0]!.1 = some addressIndex := by
    simpa [addressIndex] using
      generatedDecrementOnceFunction_localFound generated (0 : Fin 10)
  have sourceShape : Fir.Wasm.Emit.ResidentRelease.releaseCaptureChild index =
      [.localGet sourceFunction.locals[0]!.1,
        .i32Load .tobject
          (Fir.Wasm.Emit.ResidentRelease.u32
            (headerBytes + captureSlotBytes * index)),
        .i32Const .uint32 1,
        .call (.declaration
          Fir.Wasm.Emit.ResidentRelease.decrementOnceName)] := by
    have generatedEq := generated
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generatedEq
    split at generatedEq
    · contradiction
    · simp only [Bind.bind, Except.bind] at generatedEq
      split at generatedEq
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generatedEq
        subst sourceFunction
        rfl
  rw [sourceShape]
  simp [releaseChildProgramAt, Fir.Wasm.Emit.ResidentRelease.u32,
    FirTalos.instructions, FirTalos.instruction, addressFound, selfFound,
    Bind.bind, Except.bind, pure, Except.pure]

theorem instructions_releaseCaptureChildren
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function} {decrementIndex : Nat}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (selfFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) =
        some decrementIndex)
    (indices : List Nat) :
    FirTalos.instructions sourceModule sourceFunction labels
      (indices.flatMap Fir.Wasm.Emit.ResidentRelease.releaseCaptureChild) =
        .ok (releaseChildrenProgramAt captureSlotBytes decrementIndex indices) := by
  induction indices with
  | nil =>
      simp [releaseChildrenProgramAt, FirTalos.instructions, pure, Except.pure]
  | cons index indices ih =>
      simp only [List.flatMap_cons]
      rw [FirTalos.Correctness.instructions_append_of_success
        (instructions_releaseCaptureChild
          (sourceModule := sourceModule) (index := index) generated selfFound)
        ih]
      rfl

/-- Generated object-valued descriptor fields adapt to the exact filtered
child chain used by the closure semantic proof. -/
theorem instructions_descriptorOwnedFields
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function} {decrementIndex : Nat}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (selfFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) =
        some decrementIndex)
    (descriptor : Array Fir.Wasm.AbiKind) :
    FirTalos.instructions sourceModule sourceFunction labels
      (Fir.Wasm.Emit.ResidentRelease.descriptorOwnedFields descriptor) =
      .ok (releaseChildrenProgramAt captureSlotBytes decrementIndex
        (closureOwnedCaptureIndices 0 descriptor.toList)) := by
  rw [show Fir.Wasm.Emit.ResidentRelease.descriptorOwnedFields descriptor =
      (closureOwnedCaptureIndices 0 descriptor.toList).flatMap
        Fir.Wasm.Emit.ResidentRelease.releaseCaptureChild by
    unfold Fir.Wasm.Emit.ResidentRelease.descriptorOwnedFields
    exact descriptorOwnedFieldsFrom_eq descriptor.toList 0]
  exact instructions_releaseCaptureChildren
    (sourceModule := sourceModule) generated selfFound _

/-- The production persistent-object branch adapts to the exact program used
by its execution proof.  Generation determines both the symbolic local table
and the embedded checked-no-op fragment. -/
theorem instructions_persistentReleaseBody
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction) :
    FirTalos.instructions sourceModule sourceFunction labels
      Fir.Wasm.Emit.ResidentRelease.persistentReleaseBody =
        .ok persistentReleaseProgram := by
  have addressFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[0]!.1 = some addressIndex := by
    simpa [addressIndex] using
      generatedDecrementOnceFunction_localFound generated (0 : Fin 10)
  have kindFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[1]!.1 = some kindIndex := by
    simpa [kindIndex] using
      generatedDecrementOnceFunction_localFound generated (1 : Fin 10)
  have markerFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[7]!.1 = some markerIndex := by
    simpa [markerIndex] using
      generatedDecrementOnceFunction_localFound generated (7 : Fin 10)
  have sourceShape :
      Fir.Wasm.Emit.ResidentRelease.persistentReleaseBody = [
        .localGet sourceFunction.locals[0]!.1,
        .i32Load .uint32
          (Fir.Wasm.Emit.ResidentRelease.u32 headerKindOffset),
        .localSet sourceFunction.locals[1]!.1,
        .localGet sourceFunction.locals[0]!.1,
        .i32Load .uint32
          (Fir.Wasm.Emit.ResidentRelease.u32 headerAux0Offset),
        .localSet sourceFunction.locals[7]!.1,
        .localGet sourceFunction.locals[1]!.1,
        .i32Const .uint32 ObjectKind.natural.code,
        .i32Eq,
        .ifElse [
          .localGet sourceFunction.locals[0]!.1,
          .i32Load .uint32
            (Fir.Wasm.Emit.ResidentRelease.u32 headerAux0Offset),
          .i32Const .uint32 promotedTagMarker,
          .i32Eq,
          .ifElse Fir.Wasm.Emit.ResidentRelease.checkedNoop [.ret]]
          [.ret]] := by
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
    split at generated
    · contradiction
    · simp only [Bind.bind, Except.bind] at generated
      split at generated
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generated
        subst sourceFunction
        rfl
  rw [sourceShape]
  simp [persistentReleaseProgram, Fir.Wasm.Emit.ResidentRelease.u32,
    FirTalos.instructions, FirTalos.instruction, addressFound, kindFound,
    markerFound, instructions_checkedNoop generated, Bind.bind, Except.bind,
    pure, Except.pure]

/-- Once the descriptor-dependent last-reference fragment adapts, W7's
ordinary-reference dispatcher adapts compositionally around it.  In
particular, the verified shared-reference store is the exact hot branch of
the resulting production program. -/
theorem instructions_ordinaryReleaseBody
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {lastSource ordinarySource : List Fir.Wasm.Instruction}
    {lastTarget : Wasm.Program}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (lastGenerated :
      Fir.Wasm.Emit.ResidentRelease.lastReferenceReleaseBody descriptors =
        .ok lastSource)
    (ordinaryGenerated :
      Fir.Wasm.Emit.ResidentRelease.ordinaryReleaseBody descriptors =
        .ok ordinarySource)
    (lastAdapted :
      FirTalos.instructions sourceModule sourceFunction
        (none :: none :: labels) lastSource =
        .ok lastTarget) :
    FirTalos.instructions sourceModule sourceFunction labels ordinarySource =
      .ok (ordinaryReleaseProgram lastTarget) := by
  have addressFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[0]!.1 = some addressIndex := by
    simpa [addressIndex] using
      generatedDecrementOnceFunction_localFound generated (0 : Fin 10)
  have refCountFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[5]!.1 = some refCountIndex := by
    simpa [refCountIndex] using
      generatedDecrementOnceFunction_localFound generated (5 : Fin 10)
  have sourceShape : ordinarySource = [
      .localGet sourceFunction.locals[0]!.1,
      .i32Load .uint32
        (Fir.Wasm.Emit.ResidentRelease.u32 headerRefCountOffset),
      .localSet sourceFunction.locals[5]!.1,
      .localGet sourceFunction.locals[5]!.1,
      .i32Const .uint32 0,
      .i32Eq,
      .ifElse [.unreachable] [
        .i32Const .uint32 1,
        .localGet sourceFunction.locals[5]!.1,
        .i32LtU,
        .ifElse Fir.Wasm.Emit.ResidentRelease.decrementAboveOneBody
          lastSource]] := by
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
    split at generated
    · contradiction
    · simp only [Bind.bind, Except.bind] at generated
      split at generated
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generated
        subst sourceFunction
        unfold Fir.Wasm.Emit.ResidentRelease.ordinaryReleaseBody at ordinaryGenerated
        rw [lastGenerated] at ordinaryGenerated
        simpa [Fir.Wasm.Emit.ResidentRelease.equalsConst] using
          (Except.ok.inj ordinaryGenerated).symm
  rw [sourceShape]
  simp [ordinaryReleaseProgram, Fir.Wasm.Emit.ResidentRelease.u32,
    FirTalos.instructions, FirTalos.instruction, addressFound, refCountFound,
    instructions_decrementAboveOneBody generated, lastAdapted, Bind.bind,
    Except.bind, pure, Except.pure]

/-- Computation-level form of `instructions_ordinaryReleaseBody`: adapting
the ordinary dispatcher fails or succeeds exactly with its cold
last-reference arm, and otherwise only wraps that target program. -/
theorem instructions_ordinaryReleaseBody_eq
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {lastSource ordinarySource : List Fir.Wasm.Instruction}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (lastGenerated :
      Fir.Wasm.Emit.ResidentRelease.lastReferenceReleaseBody descriptors =
        .ok lastSource)
    (ordinaryGenerated :
      Fir.Wasm.Emit.ResidentRelease.ordinaryReleaseBody descriptors =
        .ok ordinarySource) :
    FirTalos.instructions sourceModule sourceFunction labels ordinarySource = (do
      let lastTarget ←
        FirTalos.instructions sourceModule sourceFunction
          (none :: none :: labels) lastSource
      pure (ordinaryReleaseProgram lastTarget)) := by
  have addressFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[0]!.1 = some addressIndex := by
    simpa [addressIndex] using
      generatedDecrementOnceFunction_localFound generated (0 : Fin 10)
  have refCountFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[5]!.1 = some refCountIndex := by
    simpa [refCountIndex] using
      generatedDecrementOnceFunction_localFound generated (5 : Fin 10)
  have sourceShape : ordinarySource = [
      .localGet sourceFunction.locals[0]!.1,
      .i32Load .uint32
        (Fir.Wasm.Emit.ResidentRelease.u32 headerRefCountOffset),
      .localSet sourceFunction.locals[5]!.1,
      .localGet sourceFunction.locals[5]!.1,
      .i32Const .uint32 0,
      .i32Eq,
      .ifElse [.unreachable] [
        .i32Const .uint32 1,
        .localGet sourceFunction.locals[5]!.1,
        .i32LtU,
        .ifElse Fir.Wasm.Emit.ResidentRelease.decrementAboveOneBody
          lastSource]] := by
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
    split at generated
    · contradiction
    · simp only [Bind.bind, Except.bind] at generated
      split at generated
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generated
        subst sourceFunction
        unfold Fir.Wasm.Emit.ResidentRelease.ordinaryReleaseBody at ordinaryGenerated
        rw [lastGenerated] at ordinaryGenerated
        simpa [Fir.Wasm.Emit.ResidentRelease.equalsConst] using
          (Except.ok.inj ordinaryGenerated).symm
  rw [sourceShape]
  cases lastAdapted :
      FirTalos.instructions sourceModule sourceFunction
        (none :: none :: labels) lastSource <;>
    simp [ordinaryReleaseProgram, Fir.Wasm.Emit.ResidentRelease.u32,
      FirTalos.instructions, FirTalos.instruction, addressFound,
      refCountFound, instructions_decrementAboveOneBody generated,
      lastAdapted, Bind.bind, Except.bind, pure, Except.pure]

/-- The live-object dispatcher adapts compositionally once its ordinary
branch has been adapted.  The exact header probe and persistent branch are
discharged by their production lemmas. -/
theorem instructions_liveReleaseBody
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {ordinarySource liveSource : List Fir.Wasm.Instruction}
    {lastTarget : Wasm.Program}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (ordinaryGenerated :
      Fir.Wasm.Emit.ResidentRelease.ordinaryReleaseBody descriptors =
        .ok ordinarySource)
    (liveGenerated :
      Fir.Wasm.Emit.ResidentRelease.liveReleaseBody descriptors =
        .ok liveSource)
    (ordinaryAdapted :
      FirTalos.instructions sourceModule sourceFunction
        (none :: labels) ordinarySource =
        .ok (ordinaryReleaseProgram lastTarget)) :
    FirTalos.instructions sourceModule sourceFunction labels liveSource =
      .ok (liveReleaseProgram persistentReleaseProgram lastTarget) := by
  have flagsFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[6]!.1 = some flagsIndex := by
    simpa [flagsIndex] using
      generatedDecrementOnceFunction_localFound generated (6 : Fin 10)
  have sourceShape : liveSource =
      Fir.Wasm.Emit.ResidentRelease.probeCompleteHeader ++ [
        .localGet sourceFunction.locals[6]!.1,
        .i32Const .uint32 persistentFlag,
        .i32And,
        .i32Const .uint32 persistentFlag,
        .i32Eq,
        .ifElse Fir.Wasm.Emit.ResidentRelease.persistentReleaseBody
          ordinarySource] := by
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
    split at generated
    · contradiction
    · simp only [Bind.bind, Except.bind] at generated
      split at generated
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generated
        subst sourceFunction
        unfold Fir.Wasm.Emit.ResidentRelease.liveReleaseBody at liveGenerated
        rw [ordinaryGenerated] at liveGenerated
        simpa [Fir.Wasm.Emit.ResidentRelease.equalsConst] using
          (Except.ok.inj liveGenerated).symm
  rw [sourceShape, FirTalos.Correctness.instructions_append]
  simp [liveReleaseProgram, FirTalos.instructions, FirTalos.instruction,
    flagsFound, instructions_probeCompleteHeader generated,
    instructions_persistentReleaseBody generated, ordinaryAdapted,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Computation-level live-dispatch composition: every adapter failure below
this point comes from the last-reference arm, and a successful arm is wrapped
in the exact live program. -/
theorem instructions_liveReleaseBody_eq
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {lastSource ordinarySource liveSource : List Fir.Wasm.Instruction}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (lastGenerated :
      Fir.Wasm.Emit.ResidentRelease.lastReferenceReleaseBody descriptors =
        .ok lastSource)
    (ordinaryGenerated :
      Fir.Wasm.Emit.ResidentRelease.ordinaryReleaseBody descriptors =
        .ok ordinarySource)
    (liveGenerated :
      Fir.Wasm.Emit.ResidentRelease.liveReleaseBody descriptors =
        .ok liveSource) :
    FirTalos.instructions sourceModule sourceFunction labels liveSource = (do
      let lastTarget ←
        FirTalos.instructions sourceModule sourceFunction
          (none :: none :: none :: labels) lastSource
      pure (liveReleaseProgram persistentReleaseProgram lastTarget)) := by
  have flagsFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[6]!.1 = some flagsIndex := by
    simpa [flagsIndex] using
      generatedDecrementOnceFunction_localFound generated (6 : Fin 10)
  have sourceShape : liveSource =
      Fir.Wasm.Emit.ResidentRelease.probeCompleteHeader ++ [
        .localGet sourceFunction.locals[6]!.1,
        .i32Const .uint32 persistentFlag,
        .i32And,
        .i32Const .uint32 persistentFlag,
        .i32Eq,
        .ifElse Fir.Wasm.Emit.ResidentRelease.persistentReleaseBody
          ordinarySource] := by
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
    split at generated
    · contradiction
    · simp only [Bind.bind, Except.bind] at generated
      split at generated
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generated
        subst sourceFunction
        unfold Fir.Wasm.Emit.ResidentRelease.liveReleaseBody at liveGenerated
        rw [ordinaryGenerated] at liveGenerated
        simpa [Fir.Wasm.Emit.ResidentRelease.equalsConst] using
          (Except.ok.inj liveGenerated).symm
  rw [sourceShape, FirTalos.Correctness.instructions_append]
  rw [instructions_probeCompleteHeader generated]
  cases lastAdapted :
      FirTalos.instructions sourceModule sourceFunction
        (none :: none :: none :: labels) lastSource <;>
    simp [liveReleaseProgram, FirTalos.instructions, FirTalos.instruction,
      flagsFound, instructions_persistentReleaseBody generated,
      instructions_ordinaryReleaseBody_eq generated lastGenerated
        ordinaryGenerated,
      lastAdapted, Bind.bind, Except.bind, pure, Except.pure]

/-- Exact target spelling of the aligned live-object dispatch. -/
def alignedReleaseProgram (persistent lastReference : Wasm.Program) :
    Wasm.Program := [
  .localGet objectIndex,
  .const 0,
  .add,
  .localSet addressIndex,
  .localGet addressIndex,
  .load32 (UInt32.ofNat headerFlagsOffset),
  .localSet flagsIndex,
  .localGet flagsIndex,
  .const liveFlag,
  .and,
  .const liveFlag,
  .eq,
  .iff 0 0 (liveReleaseProgram persistent lastReference) [.unreachable]]

/-- The alignment/live-header prefix adapts exactly around an already adapted
live-object dispatcher. -/
theorem instructions_alignedReleaseBody
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {liveSource alignedSource : List Fir.Wasm.Instruction}
    {lastTarget : Wasm.Program}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (liveGenerated :
      Fir.Wasm.Emit.ResidentRelease.liveReleaseBody descriptors =
        .ok liveSource)
    (alignedGenerated :
      Fir.Wasm.Emit.ResidentRelease.alignedReleaseBody descriptors =
        .ok alignedSource)
    (liveAdapted :
      FirTalos.instructions sourceModule sourceFunction
        (none :: labels) liveSource =
        .ok (liveReleaseProgram persistentReleaseProgram lastTarget)) :
    FirTalos.instructions sourceModule sourceFunction labels alignedSource =
      .ok (alignedReleaseProgram persistentReleaseProgram lastTarget) := by
  have objectFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.params[0]!.1 = some objectIndex := by
    simpa [objectIndex] using
      generatedDecrementOnceFunction_parameterFound generated (0 : Fin 2)
  have addressFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[0]!.1 = some addressIndex := by
    simpa [addressIndex] using
      generatedDecrementOnceFunction_localFound generated (0 : Fin 10)
  have flagsFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[6]!.1 = some flagsIndex := by
    simpa [flagsIndex] using
      generatedDecrementOnceFunction_localFound generated (6 : Fin 10)
  have sourceShape : alignedSource = [
      .localGet sourceFunction.params[0]!.1,
      .i32Const .uint32 0,
      .i32Add,
      .localSet sourceFunction.locals[0]!.1,
      .localGet sourceFunction.locals[0]!.1,
      .i32Load .uint32
        (Fir.Wasm.Emit.ResidentRelease.u32 headerFlagsOffset),
      .localSet sourceFunction.locals[6]!.1,
      .localGet sourceFunction.locals[6]!.1,
      .i32Const .uint32 liveFlag,
      .i32And,
      .i32Const .uint32 liveFlag,
      .i32Eq,
      .ifElse liveSource [.unreachable]] := by
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
    split at generated
    · contradiction
    · simp only [Bind.bind, Except.bind] at generated
      split at generated
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generated
        subst sourceFunction
        unfold Fir.Wasm.Emit.ResidentRelease.alignedReleaseBody at alignedGenerated
        rw [liveGenerated] at alignedGenerated
        simpa [Fir.Wasm.Emit.ResidentRelease.equalsConst] using
          (Except.ok.inj alignedGenerated).symm
  rw [sourceShape]
  simp [alignedReleaseProgram, Fir.Wasm.Emit.ResidentRelease.u32,
    FirTalos.instructions, FirTalos.instruction, objectFound, addressFound,
    flagsFound, liveAdapted, Bind.bind, Except.bind, pure, Except.pure]

/-- Computation-level alignment composition, retaining the last-reference
adapter result as the sole fallible subcomputation. -/
theorem instructions_alignedReleaseBody_eq
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {lastSource ordinarySource liveSource alignedSource :
      List Fir.Wasm.Instruction}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (lastGenerated :
      Fir.Wasm.Emit.ResidentRelease.lastReferenceReleaseBody descriptors =
        .ok lastSource)
    (ordinaryGenerated :
      Fir.Wasm.Emit.ResidentRelease.ordinaryReleaseBody descriptors =
        .ok ordinarySource)
    (liveGenerated :
      Fir.Wasm.Emit.ResidentRelease.liveReleaseBody descriptors =
        .ok liveSource)
    (alignedGenerated :
      Fir.Wasm.Emit.ResidentRelease.alignedReleaseBody descriptors =
        .ok alignedSource) :
    FirTalos.instructions sourceModule sourceFunction labels alignedSource = (do
      let lastTarget ←
        FirTalos.instructions sourceModule sourceFunction
          (none :: none :: none :: none :: labels) lastSource
      pure (alignedReleaseProgram persistentReleaseProgram lastTarget)) := by
  have objectFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.params[0]!.1 = some objectIndex := by
    simpa [objectIndex] using
      generatedDecrementOnceFunction_parameterFound generated (0 : Fin 2)
  have addressFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[0]!.1 = some addressIndex := by
    simpa [addressIndex] using
      generatedDecrementOnceFunction_localFound generated (0 : Fin 10)
  have flagsFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[6]!.1 = some flagsIndex := by
    simpa [flagsIndex] using
      generatedDecrementOnceFunction_localFound generated (6 : Fin 10)
  have sourceShape : alignedSource = [
      .localGet sourceFunction.params[0]!.1,
      .i32Const .uint32 0,
      .i32Add,
      .localSet sourceFunction.locals[0]!.1,
      .localGet sourceFunction.locals[0]!.1,
      .i32Load .uint32
        (Fir.Wasm.Emit.ResidentRelease.u32 headerFlagsOffset),
      .localSet sourceFunction.locals[6]!.1,
      .localGet sourceFunction.locals[6]!.1,
      .i32Const .uint32 liveFlag,
      .i32And,
      .i32Const .uint32 liveFlag,
      .i32Eq,
      .ifElse liveSource [.unreachable]] := by
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
    split at generated
    · contradiction
    · simp only [Bind.bind, Except.bind] at generated
      split at generated
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generated
        subst sourceFunction
        unfold Fir.Wasm.Emit.ResidentRelease.alignedReleaseBody at alignedGenerated
        rw [liveGenerated] at alignedGenerated
        simpa [Fir.Wasm.Emit.ResidentRelease.equalsConst] using
          (Except.ok.inj alignedGenerated).symm
  rw [sourceShape]
  cases lastAdapted :
      FirTalos.instructions sourceModule sourceFunction
        (none :: none :: none :: none :: labels) lastSource <;>
    simp [alignedReleaseProgram, Fir.Wasm.Emit.ResidentRelease.u32,
      FirTalos.instructions, FirTalos.instruction, objectFound, addressFound,
      flagsFound,
      instructions_liveReleaseBody_eq generated lastGenerated
        ordinaryGenerated liveGenerated,
      lastAdapted, Bind.bind, Except.bind, pure, Except.pure]

/-- Exact target control flow of `fir_dec_once`, parameterized only by the
cold programs that the shared-reference theorem does not enter. -/
def decrementOnceProgram (persistent lastReference : Wasm.Program) :
    Wasm.Program := [
  .localGet objectIndex,
  .const 1,
  .and,
  .iff 0 0 checkedNoopProgram [
    .localGet objectIndex,
    .const 0,
    .eq,
    .iff 0 0 checkedNoopProgram [
      .localGet objectIndex,
      .const (UInt32.ofNat (target.heapAlignment - 1)),
      .and,
      .const 0,
      .eq,
      .iff 0 0 (alignedReleaseProgram persistent lastReference)
        [.unreachable]]]]

/-- The public decrement body adapts exactly once its aligned live-object arm
has been adapted.  Together with the staged lemmas above, this exposes the
whole production target around only the descriptor-dependent cold branch. -/
theorem instructions_decrementOnceBody
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {alignedSource decrementSource : List Fir.Wasm.Instruction}
    {lastTarget : Wasm.Program}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (alignedGenerated :
      Fir.Wasm.Emit.ResidentRelease.alignedReleaseBody descriptors =
        .ok alignedSource)
    (decrementGenerated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceBody descriptors =
        .ok decrementSource)
    (alignedAdapted :
      FirTalos.instructions sourceModule sourceFunction
        (none :: none :: none :: labels) alignedSource =
        .ok (alignedReleaseProgram persistentReleaseProgram lastTarget)) :
    FirTalos.instructions sourceModule sourceFunction labels decrementSource =
      .ok (decrementOnceProgram persistentReleaseProgram lastTarget) := by
  have objectFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.params[0]!.1 = some objectIndex := by
    simpa [objectIndex] using
      generatedDecrementOnceFunction_parameterFound generated (0 : Fin 2)
  have sourceShape : decrementSource = [
      .localGet sourceFunction.params[0]!.1,
      .i32Const .uint32 1,
      .i32And,
      .ifElse Fir.Wasm.Emit.ResidentRelease.checkedNoop [
        .localGet sourceFunction.params[0]!.1,
        .i32Const .tobject 0,
        .i32Eq,
        .ifElse Fir.Wasm.Emit.ResidentRelease.checkedNoop [
          .localGet sourceFunction.params[0]!.1,
          .i32Const .uint32
            (Fir.Wasm.Emit.ResidentRelease.u32 (target.heapAlignment - 1)),
          .i32And,
          .i32Const .uint32 0,
          .i32Eq,
          .ifElse alignedSource [.unreachable]]]] := by
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
    split at generated
    · contradiction
    · simp only [Bind.bind, Except.bind] at generated
      split at generated
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generated
        subst sourceFunction
        unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceBody at decrementGenerated
        rw [alignedGenerated] at decrementGenerated
        simpa [Fir.Wasm.Emit.ResidentRelease.equalsConst] using
          (Except.ok.inj decrementGenerated).symm
  rw [sourceShape]
  simp [decrementOnceProgram, Fir.Wasm.Emit.ResidentRelease.u32,
    FirTalos.instructions, FirTalos.instruction, objectFound,
    instructions_checkedNoop generated, alignedAdapted, Bind.bind,
    Except.bind, pure, Except.pure]

/-- Exact computation-level adapter boundary for the production decrement
body.  The adapter result is completely determined by the real
last-reference source fragment; all surrounding hot-path control flow is
proved to be the canonical `decrementOnceProgram`. -/
theorem instructions_decrementOnceBody_eq
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function}
    {lastSource ordinarySource liveSource alignedSource decrementSource :
      List Fir.Wasm.Instruction}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (lastGenerated :
      Fir.Wasm.Emit.ResidentRelease.lastReferenceReleaseBody descriptors =
        .ok lastSource)
    (ordinaryGenerated :
      Fir.Wasm.Emit.ResidentRelease.ordinaryReleaseBody descriptors =
        .ok ordinarySource)
    (liveGenerated :
      Fir.Wasm.Emit.ResidentRelease.liveReleaseBody descriptors =
        .ok liveSource)
    (alignedGenerated :
      Fir.Wasm.Emit.ResidentRelease.alignedReleaseBody descriptors =
        .ok alignedSource)
    (decrementGenerated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceBody descriptors =
        .ok decrementSource) :
    FirTalos.instructions sourceModule sourceFunction labels decrementSource = (do
      let lastTarget ←
        FirTalos.instructions sourceModule sourceFunction
          (none :: none :: none :: none :: none :: none :: none :: labels)
          lastSource
      pure (decrementOnceProgram persistentReleaseProgram lastTarget)) := by
  have objectFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.params[0]!.1 = some objectIndex := by
    simpa [objectIndex] using
      generatedDecrementOnceFunction_parameterFound generated (0 : Fin 2)
  have sourceShape : decrementSource = [
      .localGet sourceFunction.params[0]!.1,
      .i32Const .uint32 1,
      .i32And,
      .ifElse Fir.Wasm.Emit.ResidentRelease.checkedNoop [
        .localGet sourceFunction.params[0]!.1,
        .i32Const .tobject 0,
        .i32Eq,
        .ifElse Fir.Wasm.Emit.ResidentRelease.checkedNoop [
          .localGet sourceFunction.params[0]!.1,
          .i32Const .uint32
            (Fir.Wasm.Emit.ResidentRelease.u32 (target.heapAlignment - 1)),
          .i32And,
          .i32Const .uint32 0,
          .i32Eq,
          .ifElse alignedSource [.unreachable]]]] := by
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generated
    split at generated
    · contradiction
    · simp only [Bind.bind, Except.bind] at generated
      split at generated
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generated
        subst sourceFunction
        unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceBody at decrementGenerated
        rw [alignedGenerated] at decrementGenerated
        simpa [Fir.Wasm.Emit.ResidentRelease.equalsConst] using
          (Except.ok.inj decrementGenerated).symm
  rw [sourceShape]
  cases lastAdapted :
      FirTalos.instructions sourceModule sourceFunction
        (none :: none :: none :: none :: none :: none :: none :: labels)
        lastSource <;>
    simp [decrementOnceProgram, Fir.Wasm.Emit.ResidentRelease.u32,
      FirTalos.instructions, FirTalos.instruction, objectFound,
      instructions_checkedNoop generated,
      instructions_alignedReleaseBody_eq generated lastGenerated
        ordinaryGenerated liveGenerated alignedGenerated,
      lastAdapted, Bind.bind, Except.bind, pure, Except.pure]

/-- Successful production installation determines the last-reference branch
all the way through the concrete header-release index.  Only the generated
owned-object dispatcher remains existential; it is the adapter result of the
actual descriptor-dependent source fragment, not a caller certificate. -/
theorem DecrementOnceInstallation.body_lastReference
    {sourceModule : Fir.Wasm.Module} {module : Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors) :
    ∃ ownedTarget,
      installation.targetFunction.body =
        decrementOnceProgram persistentReleaseProgram
            (lastReferenceProgram installation.releaseHeaderIndex
              ownedTarget) ++
          FirTalos.functionTerminal sourceModule
            installation.sourceFunction := by
  obtain ⟨decrementSource, decrementGenerated, sourceBody⟩ :=
    Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction_body_of_ok
      installation.generated
  have decrementSuccess := decrementGenerated
  unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceBody at decrementSuccess
  cases alignedGenerated :
      Fir.Wasm.Emit.ResidentRelease.alignedReleaseBody descriptors with
  | error error =>
      rw [alignedGenerated] at decrementSuccess
      contradiction
  | ok alignedSource =>
    have alignedSuccess := alignedGenerated
    unfold Fir.Wasm.Emit.ResidentRelease.alignedReleaseBody at alignedSuccess
    cases liveGenerated :
        Fir.Wasm.Emit.ResidentRelease.liveReleaseBody descriptors with
    | error error =>
        rw [liveGenerated] at alignedSuccess
        contradiction
    | ok liveSource =>
      have liveSuccess := liveGenerated
      unfold Fir.Wasm.Emit.ResidentRelease.liveReleaseBody at liveSuccess
      cases ordinaryGenerated :
          Fir.Wasm.Emit.ResidentRelease.ordinaryReleaseBody descriptors with
      | error error =>
          rw [ordinaryGenerated] at liveSuccess
          contradiction
      | ok ordinarySource =>
        have ordinarySuccess := ordinaryGenerated
        unfold Fir.Wasm.Emit.ResidentRelease.ordinaryReleaseBody at ordinarySuccess
        cases lastGenerated :
            Fir.Wasm.Emit.ResidentRelease.lastReferenceReleaseBody descriptors with
        | error error =>
            rw [lastGenerated] at ordinarySuccess
            contradiction
        | ok lastSource =>
          have lastSuccess := lastGenerated
          unfold Fir.Wasm.Emit.ResidentRelease.lastReferenceReleaseBody at lastSuccess
          cases ownedGenerated :
              Fir.Wasm.Emit.ResidentRelease.ownedReleaseBody descriptors with
          | error error =>
              rw [ownedGenerated] at lastSuccess
              contradiction
          | ok ownedSource =>
            obtain ⟨targetBody, targetBodyAdapted, targetBodyEq⟩ :=
              FirTalos.Correctness.function_preserves_body
                installation.adapted
            rw [sourceBody] at targetBodyAdapted
            have adapterEq := instructions_decrementOnceBody_eq
              (sourceModule := sourceModule) (labels := [])
                installation.generated
                lastGenerated ordinaryGenerated liveGenerated alignedGenerated
                decrementGenerated
            rw [targetBodyAdapted] at adapterEq
            have lastAdapterEq := instructions_lastReferenceReleaseBody_eq
              (sourceModule := sourceModule)
                (labels := [none, none, none, none, none, none, none])
                installation.generated
                ownedGenerated lastGenerated installation.releaseHeaderFound
            rw [lastAdapterEq] at adapterEq
            cases ownedAdapted : FirTalos.instructions sourceModule
                installation.sourceFunction
                  [none, none, none, none, none, none, none] ownedSource with
            | error error =>
                rw [ownedAdapted] at adapterEq
                contradiction
            | ok ownedTarget =>
                rw [ownedAdapted] at adapterEq
                simp only [Bind.bind, Except.bind, pure, Except.pure,
                  Except.ok.injEq] at adapterEq
                exact ⟨ownedTarget, targetBodyEq.trans
                  (congrArg (fun body => body ++
                    FirTalos.functionTerminal sourceModule
                      installation.sourceFunction) adapterEq)⟩

/-- The installed production helper has exactly the verified decrement
control flow, followed only by the adapter's standard terminal suffix.  The
remaining existential is the adapter result of W7's real descriptor-dependent
last-reference fragment; it is recovered from successful whole-function
adaptation, not supplied as a certificate. -/
theorem DecrementOnceInstallation.body
    {sourceModule : Fir.Wasm.Module} {module : Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors) :
    ∃ lastTarget,
      installation.targetFunction.body =
        decrementOnceProgram persistentReleaseProgram lastTarget ++
          FirTalos.functionTerminal sourceModule
            installation.sourceFunction := by
  obtain ⟨ownedTarget, bodyEq⟩ := installation.body_lastReference
  exact ⟨lastReferenceProgram installation.releaseHeaderIndex ownedTarget,
    bodyEq⟩

/-- Lift a branch proof for every possible adapted last-reference fragment to
the actual installed production body.  Successful installation chooses that
fragment and appends only the standard terminal suffix; callers need neither
name the choice nor carry a body-shape certificate. -/
theorem DecrementOnceInstallation.wp_body_of_decrementOnceProgram
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {store : Wasm.Store host} {locals : Wasm.Locals}
    {Q : Wasm.Assertion host}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (noFallthrough : ∀ nextStore nextLocals,
      ¬ Q (.Fallthrough nextStore nextLocals))
    (coreWP : ∀ lastTarget,
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram lastTarget)
        Q store locals env) :
    Wasm.wp module installation.targetFunction.body Q store locals env := by
  obtain ⟨lastTarget, bodyEq⟩ := installation.body
  rw [bodyEq]
  exact FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough
    noFallthrough (coreWP lastTarget)

/-- Lift branch-independent return proofs directly to the installed public
call.  This composes production-body recovery, suffix irrelevance, and the
Wasm calling convention once for all early-return ownership cases. -/
theorem DecrementOnceInstallation.terminatesWith_of_decrementOnceProgram_return_wp
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {store final : Wasm.Store host}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (object check : UInt32) (tail : List Wasm.Value)
    (coreWP : ∀ lastTarget,
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram lastTarget)
        (fun continuation => continuation = .Return final [])
        store (decrementEntry object check) env) :
    Wasm.TerminatesWith env module installation.index store
      ([Wasm.Value.i32 check, Wasm.Value.i32 object] ++ tail)
      (fun final' values => final' = final ∧ values = tail) := by
  apply installation.terminatesWith_of_return_wp object check tail
  apply installation.wp_body_of_decrementOnceProgram
    (by intros; simp)
  exact coreWP

/-- A body-level trap proof for the installed helper is also an exact
fuel-independent statement about its public call.  This is the exceptional
counterpart of `terminatesWith_of_return_wp`: it retains the final store and
trap message that Talos's success-only `TerminatesWith` cannot express. -/
theorem DecrementOnceInstallation.run_eq_trap_of_body_wp
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {store final : Wasm.Store host} {message : String}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (object check : UInt32) (tail : List Wasm.Value)
    (bodyWP : Wasm.wp module installation.targetFunction.body
      (fun continuation => continuation = .Trap final message)
      store (decrementEntry object check) env) :
    ∃ bound, ∀ fuel ≥ bound,
      Wasm.run fuel module installation.index store
        ([Wasm.Value.i32 check, Wasm.Value.i32 object] ++ tail) env =
          .Trap final message := by
  unfold Wasm.wp at bodyWP
  obtain ⟨bound, bodyWP⟩ := bodyWP
  refine ⟨bound, ?_⟩
  intro fuel enoughFuel
  have trapped := bodyWP fuel enoughFuel
  rw [Wasm.run_eq installation.notImport]
  simp only [installation.installed]
  rw [installation.entry object check tail]
  cases execution : Wasm.exec fuel module store
      (decrementEntry object check) installation.targetFunction.body env <;>
    simp_all

/-- Postcondition for branch proofs that deliberately terminate the current
function.  It excludes fallthrough and structured breaks, while treating a
normal return and a trap uniformly through the caller's assertion. -/
def TerminalPost {host : Type} (Q : Wasm.Assertion host) :
    Wasm.Assertion host
  | continuation@(.Return _ _) => Q continuation
  | continuation@(.Trap _ _) => Q continuation
  | _ => False

/-- The concrete `fir_release_header` body performs exactly its seven checked
word stores and returns no values.  A single full-header bound discharges all
seven accesses and remains stable because stores do not change memory pages. -/
theorem wp_releaseHeaderProgram
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object : UInt32}
    (headerInBounds :
      object.toNat + headerBytes ≤ store.mem.pages * wasmPageBytes)
    (returned : Q (.Return (releaseHeaderStore store object) [])) :
    Wasm.wp module releaseHeaderProgram Q store
      (releaseHeaderEntry object) env := by
  have addressFound : (releaseHeaderEntry object).get 0 =
      some (.i32 object) := by rfl
  unfold releaseHeaderProgram
  apply ResidentMemoryRel.wp_store32_const_of_inBounds addressFound
    (by simp [headerBytes, headerKindOffset] at headerInBounds ⊢; omega)
  apply ResidentMemoryRel.wp_store32_const_of_inBounds addressFound
    (by simp [headerBytes, headerFlagsOffset] at headerInBounds ⊢; omega)
  apply ResidentMemoryRel.wp_store32_const_of_inBounds addressFound
    (by simp [headerBytes, headerRefCountOffset] at headerInBounds ⊢; omega)
  apply ResidentMemoryRel.wp_store32_const_of_inBounds addressFound
    (by simp [headerBytes, headerAux0Offset] at headerInBounds ⊢; omega)
  apply ResidentMemoryRel.wp_store32_const_of_inBounds addressFound
    (by simp [headerBytes, headerAux1Offset] at headerInBounds ⊢; omega)
  apply ResidentMemoryRel.wp_store32_const_of_inBounds addressFound
    (by simp [headerBytes, headerAux2Offset] at headerInBounds ⊢; omega)
  apply ResidentMemoryRel.wp_store32_const_of_inBounds addressFound
    (by simpa [headerBytes, headerAux3Offset] using headerInBounds)
  simp only [Wasm.wp_ret_cons]
  simpa [releaseHeaderStore, releaseHeaderMemory,
    ResidentMemoryRel.write32Store] using returned

/-- Execute the common last-reference prefix through the release-header call.
The callee contract names its exact successor store; object-kind-specific
proofs continue from the fully populated owned-dispatch frame. -/
theorem wp_lastReferenceProgram
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store releasedStore : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {releaseHeaderIndex : Nat} {owned : Wasm.Program}
    (kindInBounds :
      ¬(object.toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (kindRead : store.mem.read32
      (object + UInt32.ofNat headerKindOffset) = kind)
    (markerInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (markerRead : store.mem.read32
      (object + UInt32.ofNat headerAux0Offset) = marker)
    (countInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (countRead : store.mem.read32
      (object + UInt32.ofNat headerAux1Offset) = count)
    (captureInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (captureRead : store.mem.read32
      (object + UInt32.ofNat headerAux2Offset) = captureCount)
    (releaseRun : Wasm.TerminatesWith env module releaseHeaderIndex store
      [.i32 object]
      (fun final values => final = releasedStore ∧ values = []))
    (ownedBody : Wasm.wp module owned Q releasedStore
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env) :
    Wasm.wp module (lastReferenceProgram releaseHeaderIndex owned) Q store
      (countedLocals object check flags descriptor refCount) env := by
  have countedAddress (values : List Wasm.Value) :
      ({ countedLocals object check flags descriptor refCount with values } :
        Wasm.Locals).get addressIndex = some (.i32 object) := by rfl
  have kindSet (values : List Wasm.Value) :
      ({ countedLocals object check flags descriptor refCount with
          values := .i32 kind :: values } : Wasm.Locals).set?
            kindIndex (.i32 kind) =
        some { ownedEntry object check flags descriptor refCount kind 0 0 0 with
          values := .i32 kind :: values } := by rfl
  have kindAddress (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind 0 0 0 with
          values } : Wasm.Locals).get addressIndex = some (.i32 object) := by
    rfl
  have markerSet (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind 0 0 0 with
          values := .i32 marker :: values } : Wasm.Locals).set?
            markerIndex (.i32 marker) =
        some { ownedEntry object check flags descriptor refCount kind marker 0 0 with
          values := .i32 marker :: values } := by rfl
  have markerAddress (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind marker 0 0 with
          values } : Wasm.Locals).get addressIndex = some (.i32 object) := by
    rfl
  have countSet (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind marker 0 0 with
          values := .i32 count :: values } : Wasm.Locals).set?
            countIndex (.i32 count) =
        some { ownedEntry object check flags descriptor refCount kind marker count 0 with
          values := .i32 count :: values } := by rfl
  have countAddress (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind marker count 0 with
          values } : Wasm.Locals).get addressIndex = some (.i32 object) := by
    rfl
  have captureSet (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind marker count 0 with
          values := .i32 captureCount :: values } : Wasm.Locals).set?
            captureCountIndex (.i32 captureCount) =
        some { ownedEntry object check flags descriptor refCount kind marker count
          captureCount with values := .i32 captureCount :: values } := by rfl
  have captureAddress (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind marker count
          captureCount with values } : Wasm.Locals).get addressIndex =
        some (.i32 object) := by rfl
  have kindInBounds' :
      ¬(object.toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using kindInBounds
  have markerInBounds' :
      ¬(object.toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using markerInBounds
  have countInBounds' :
      ¬(object.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using countInBounds
  have captureInBounds' :
      ¬(object.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using captureInBounds
  unfold lastReferenceProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    countedAddress, Wasm.wp_load32_cons]
  rw [if_neg kindInBounds', kindRead]
  simp only [Wasm.wp_localSet_cons, kindSet,
    Wasm.wp_localGet_cons, kindAddress, Wasm.wp_load32_cons]
  rw [if_neg markerInBounds', markerRead]
  simp only [markerSet, markerAddress]
  rw [if_neg countInBounds', countRead]
  simp only [countSet, countAddress]
  rw [if_neg captureInBounds', captureRead]
  simp only [captureSet, captureAddress]
  apply Wasm.wp_call_tw releaseRun
  intro final values completed
  rcases completed with ⟨rfl, rfl⟩
  exact ownedBody

/-- Nonrecursive object kinds return immediately after header release.  The
proof is independent of all three recursively owned suffixes. -/
theorem wp_ownedReleaseProgram_leaf
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {constructorBody closureBody opaqueBody : Wasm.Program}
    (notConstructor : kind ≠ ObjectKind.constructor.code)
    (notClosure : kind ≠ ObjectKind.closure.code)
    (notOpaque : kind ≠ ObjectKind.opaque.code)
    (returned : Q (.Return store [])) :
    Wasm.wp module
      (ownedReleaseProgram constructorBody closureBody opaqueBody) Q store
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env := by
  have kindFound (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind marker count
          captureCount with values } : Wasm.Locals).get kindIndex =
        some (.i32 kind) := by rfl
  unfold ownedReleaseProgram
  simp only [Wasm.wp_localGet_cons, kindFound, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, if_neg notConstructor]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, kindFound, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    if_neg notClosure]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, kindFound, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    if_neg notOpaque]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simpa only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_ret_cons, ownedEntry] using returned

/-- A semantic child-call chain executes the corresponding direct Wasm
payload traversal and preserves the parent frame for an arbitrary suffix. -/
theorem ReleaseChildrenRunAt.wp
    {stride : Nat} {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {initial final : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {decrementIndex : Nat} {indices : List Nat} {rest : Wasm.Program}
    (runs : ReleaseChildrenRunAt stride env module decrementIndex object
      indices initial final)
    (continued : Wasm.wp module rest Q final
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env) :
    Wasm.wp module (releaseChildrenProgramAt stride decrementIndex indices ++ rest) Q
      initial
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env := by
  induction runs with
  | nil store =>
      simpa [releaseChildrenProgramAt] using continued
  | @cons index indices initial middle final child inBounds _ read call tail ih =>
      have addressFound (values : List Wasm.Value) :
          ({ ownedEntry object check flags descriptor refCount kind marker count
              captureCount with values } : Wasm.Locals).get addressIndex =
            some (.i32 object) := by rfl
      have inBounds' :
          ¬(object.toNat +
            (UInt32.ofNat (headerBytes + stride * index)).toNat + 4 >
            initial.mem.pages * 65536) := by
        simpa [wasmPageBytes] using inBounds
      simp only [releaseChildrenProgramAt, releaseChildProgramAt,
        List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, addressFound, Wasm.wp_load32_cons]
      rw [if_neg inBounds', read]
      simp only [Wasm.wp_const_cons]
      apply Wasm.wp_call_tw call
      intro next values completed
      rcases completed with ⟨rfl, rfl⟩
      exact ih continued

abbrev ReleaseChildrenRun.wp := @ReleaseChildrenRunAt.wp objectSlotBytes

/-- Loop body used by W7 to release the live prefix of a resident generic
Array.  The cursor advances in semantic-slot units while the logical index is
used only for the unsigned termination test. -/
def arrayReleaseLoopBody (decrementIndex : Nat) : Wasm.Program := [
  .localGet arrayIndex,
  .localGet countIndex,
  .ltU,
  .iff 0 0 [
    .localGet arrayCursorIndex,
    .load32 0,
    .const 1,
    .call decrementIndex,
    .localGet arrayCursorIndex,
    .const (UInt32.ofNat target.semanticSlotBytes),
    .add,
    .localSet arrayCursorIndex,
    .localGet arrayIndex,
    .const 1,
    .add,
    .localSet arrayIndex,
    .br 1] []]

/-- Exact target spelling of W7's resident generic-Array release loop. -/
def arrayReleaseProgram (decrementIndex : Nat) : Wasm.Program := [
  .localGet addressIndex,
  .const (UInt32.ofNat headerBytes),
  .add,
  .localSet arrayCursorIndex,
  .const 0,
  .localSet arrayIndex,
  .loop 0 0 (arrayReleaseLoopBody decrementIndex),
  .ret]

/-- Exact marker dispatcher for ordinary opaque objects versus resident
generic Arrays. -/
def opaqueReleaseProgram (decrementIndex : Nat) : Wasm.Program := [
  .localGet markerIndex,
  .const residentArrayMarker,
  .eq,
  .iff 0 0 (arrayReleaseProgram decrementIndex) [.ret]]

/-- W7's production Array-release loop adapts exactly to the canonical target
program used by the concrete ownership proof.  The existential source loop
label disappears into the target branch depth selected by `instructions`. -/
theorem instructions_arrayReleaseBody
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function} {decrementIndex : Nat}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (selfFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) =
        some decrementIndex) :
    FirTalos.instructions sourceModule sourceFunction labels
      Fir.Wasm.Emit.ResidentRelease.arrayReleaseBody =
        .ok (arrayReleaseProgram decrementIndex) := by
  have addressFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[0]!.1 = some addressIndex := by
    simpa [addressIndex] using
      generatedDecrementOnceFunction_localFound generated (0 : Fin 10)
  have countFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[2]!.1 = some countIndex := by
    simpa [countIndex] using
      generatedDecrementOnceFunction_localFound generated (2 : Fin 10)
  have cursorFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[8]!.1 = some arrayCursorIndex := by
    simpa [arrayCursorIndex] using
      generatedDecrementOnceFunction_localFound generated (8 : Fin 10)
  have indexFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[9]!.1 = some arrayIndex := by
    simpa [arrayIndex] using
      generatedDecrementOnceFunction_localFound generated (9 : Fin 10)
  obtain ⟨loopLabel, sourceShape⟩ :
      ∃ loopLabel,
        Fir.Wasm.Emit.ResidentRelease.arrayReleaseBody = [
          .localGet sourceFunction.locals[0]!.1,
          .i32Const .uint32
            (Fir.Wasm.Emit.ResidentRelease.u32 headerBytes),
          .i32Add,
          .localSet sourceFunction.locals[8]!.1,
          .i32Const .uint32 0,
          .localSet sourceFunction.locals[9]!.1,
          .loop loopLabel [
            .localGet sourceFunction.locals[9]!.1,
            .localGet sourceFunction.locals[2]!.1,
            .i32LtU,
            .ifElse [
              .localGet sourceFunction.locals[8]!.1,
              .i32Load .tobject 0,
              .i32Const .uint32 1,
              .call (.declaration
                Fir.Wasm.Emit.ResidentRelease.decrementOnceName),
              .localGet sourceFunction.locals[8]!.1,
              .i32Const .uint32
                (Fir.Wasm.Emit.ResidentRelease.u32
                  Fir.Wasm.Concrete.target.semanticSlotBytes),
              .i32Add,
              .localSet sourceFunction.locals[8]!.1,
              .localGet sourceFunction.locals[9]!.1,
              .i32Const .uint32 1,
              .i32Add,
              .localSet sourceFunction.locals[9]!.1,
              .br loopLabel] []],
          .ret] := by
    have generatedEq := generated
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generatedEq
    split at generatedEq
    · contradiction
    · simp only [Bind.bind, Except.bind] at generatedEq
      split at generatedEq
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generatedEq
        subst sourceFunction
        exact ⟨_, rfl⟩
  rw [sourceShape]
  simp [arrayReleaseProgram, arrayReleaseLoopBody,
    Fir.Wasm.Emit.ResidentRelease.u32, FirTalos.instructions,
    FirTalos.instruction, addressFound, countFound, cursorFound, indexFound,
    selfFound, FirTalos.findLabel?, Bind.bind, Except.bind, pure, Except.pure]

/-- The production opaque-object dispatcher adapts exactly as well: the Array
marker selects the canonical release loop, while ordinary opaque objects
return without touching payload words. -/
theorem instructions_opaqueReleaseBody
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function} {decrementIndex : Nat}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (selfFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) =
        some decrementIndex) :
    FirTalos.instructions sourceModule sourceFunction labels
      Fir.Wasm.Emit.ResidentRelease.opaqueReleaseBody =
        .ok (opaqueReleaseProgram decrementIndex) := by
  have markerFound : FirTalos.findFVar?
      (sourceFunction.params.toList ++ sourceFunction.locals.toList)
      sourceFunction.locals[7]!.1 = some markerIndex := by
    simpa [markerIndex] using
      generatedDecrementOnceFunction_localFound generated (7 : Fin 10)
  have sourceShape :
      Fir.Wasm.Emit.ResidentRelease.opaqueReleaseBody = [
        .localGet sourceFunction.locals[7]!.1,
        .i32Const .uint32 residentArrayMarker,
        .i32Eq,
        .ifElse Fir.Wasm.Emit.ResidentRelease.arrayReleaseBody [.ret]] := by
    have generatedEq := generated
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction at generatedEq
    split at generatedEq
    · contradiction
    · simp only [Bind.bind, Except.bind] at generatedEq
      split at generatedEq
      · contradiction
      · simp only [pure, Except.pure, Except.ok.injEq] at generatedEq
        subst sourceFunction
        rfl
  have arrayAdapted := instructions_arrayReleaseBody
    (sourceModule := sourceModule) (labels := none :: labels)
    generated selfFound
  have returnAdapted : FirTalos.instructions sourceModule sourceFunction
      (none :: labels) [.ret] = .ok [.ret] := by
    simp [FirTalos.instructions, FirTalos.instruction, Bind.bind,
      Except.bind, pure, Except.pure]
  rw [sourceShape]
  simpa [opaqueReleaseProgram] using
    instructions_localEqDispatch markerFound arrayAdapted returnAdapted

/-- Owned-dispatch frame with the two resident Array loop locals populated. -/
def arrayReleaseLocals
    (object check flags descriptor refCount kind marker count captureCount
      cursor index : UInt32) : Wasm.Locals := {
  params := [.i32 object, .i32 check]
  locals := [
    .i32 object,
    .i32 kind,
    .i32 count,
    .i32 captureCount,
    .i32 descriptor,
    .i32 refCount,
    .i32 flags,
    .i32 marker,
    .i32 cursor,
    .i32 index]
  values := [] }

/-- Physical cursor of logical Array slot `index`.  Keeping this address
formula shared by the loop invariant and `ReleaseChildrenRun` makes the lazy
payload read line up definitionally with the recursive ownership relation. -/
def arrayReleaseCursor (object : UInt32) (index : Nat) : UInt32 :=
  object + UInt32.ofNat
    (headerBytes + target.semanticSlotBytes * index)

@[simp] theorem arrayReleaseCursor_zero (object : UInt32) :
    arrayReleaseCursor object 0 = object + UInt32.ofNat headerBytes := by
  simp [arrayReleaseCursor]

theorem arrayReleaseCursor_succ (object : UInt32) (index : Nat) :
    arrayReleaseCursor object index +
        UInt32.ofNat target.semanticSlotBytes =
      arrayReleaseCursor object (index + 1) := by
  simp [arrayReleaseCursor, Nat.mul_succ, UInt32.ofNat_add,
    UInt32.add_assoc]

/-- The Array loop falls through exactly when its logical index has reached
the cached live count. -/
theorem wp_arrayReleaseLoopBody_exit
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount kind marker count captureCount
      cursor index : UInt32} {decrementIndex : Nat}
    (notTaken : ¬(index < count))
    (continued : Q (.Fallthrough store
      (arrayReleaseLocals object check flags descriptor refCount kind marker
        count captureCount cursor index))) :
    Wasm.wp module (arrayReleaseLoopBody decrementIndex) Q store
      (arrayReleaseLocals object check flags descriptor refCount kind marker
        count captureCount cursor index) env := by
  have indexFound (values : List Wasm.Value) :
      ({ arrayReleaseLocals object check flags descriptor refCount kind marker
          count captureCount cursor index with values } : Wasm.Locals).get
            arrayIndex = some (.i32 index) := by rfl
  have countFound (values : List Wasm.Value) :
      ({ arrayReleaseLocals object check flags descriptor refCount kind marker
          count captureCount cursor index with values } : Wasm.Locals).get
            countIndex = some (.i32 count) := by rfl
  unfold arrayReleaseLoopBody
  simp only [Wasm.wp_localGet_cons, indexFound, countFound,
    Wasm.wp_ltU_cons, if_neg notTaken]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simpa only [Wasm.wp_nil, List.take_zero, List.drop_zero,
    List.nil_append] using continued

/-- One live Array iteration performs the exact lazy load and recursive child
call, advances both cursor and index, and takes the loop back-edge. -/
theorem wp_arrayReleaseLoopBody_continue
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {initial middle : Wasm.Store host}
    {object check flags descriptor refCount kind marker count captureCount
      cursor index child : UInt32} {decrementIndex : Nat}
    (taken : index < count)
    (inBounds :
      ¬(cursor.toNat + 4 > initial.mem.pages * wasmPageBytes))
    (read : initial.mem.read32 cursor = child)
    (call : Wasm.TerminatesWith env module decrementIndex initial
      [.i32 1, .i32 child]
      (fun next values => next = middle ∧ values = []))
    (continued : Q (.Break 0 middle
      (arrayReleaseLocals object check flags descriptor refCount kind marker
        count captureCount
        (cursor + UInt32.ofNat target.semanticSlotBytes) (index + 1)))) :
    Wasm.wp module (arrayReleaseLoopBody decrementIndex) Q initial
      (arrayReleaseLocals object check flags descriptor refCount kind marker
        count captureCount cursor index) env := by
  have indexFound (values : List Wasm.Value) :
      ({ arrayReleaseLocals object check flags descriptor refCount kind marker
          count captureCount cursor index with values } : Wasm.Locals).get
            arrayIndex = some (.i32 index) := by rfl
  have countFound (values : List Wasm.Value) :
      ({ arrayReleaseLocals object check flags descriptor refCount kind marker
          count captureCount cursor index with values } : Wasm.Locals).get
            countIndex = some (.i32 count) := by rfl
  have cursorFound (values : List Wasm.Value) :
      ({ arrayReleaseLocals object check flags descriptor refCount kind marker
          count captureCount cursor index with values } : Wasm.Locals).get
            arrayCursorIndex = some (.i32 cursor) := by rfl
  have cursorSet (values : List Wasm.Value) :
      ({ arrayReleaseLocals object check flags descriptor refCount kind marker
          count captureCount cursor index with
          values := .i32 (cursor + UInt32.ofNat target.semanticSlotBytes) ::
            values } : Wasm.Locals).set? arrayCursorIndex
              (.i32 (cursor + UInt32.ofNat target.semanticSlotBytes)) =
        some { arrayReleaseLocals object check flags descriptor refCount kind
          marker count captureCount
            (cursor + UInt32.ofNat target.semanticSlotBytes) index with
          values := .i32 (cursor + UInt32.ofNat target.semanticSlotBytes) ::
            values } := by rfl
  have nextCursorIndexFound (values : List Wasm.Value) :
      ({ arrayReleaseLocals object check flags descriptor refCount kind marker
          count captureCount
            (cursor + UInt32.ofNat target.semanticSlotBytes) index with
          values } : Wasm.Locals).get arrayIndex = some (.i32 index) := by rfl
  have indexSet (values : List Wasm.Value) :
      ({ arrayReleaseLocals object check flags descriptor refCount kind marker
          count captureCount
            (cursor + UInt32.ofNat target.semanticSlotBytes) index with
          values := .i32 (index + 1) :: values } : Wasm.Locals).set?
            arrayIndex (.i32 (index + 1)) =
        some { arrayReleaseLocals object check flags descriptor refCount kind
          marker count captureCount
            (cursor + UInt32.ofNat target.semanticSlotBytes) (index + 1) with
          values := .i32 (index + 1) :: values } := by rfl
  have cursorAdd :
      UInt32.ofNat target.semanticSlotBytes + cursor =
        cursor + UInt32.ofNat target.semanticSlotBytes :=
    UInt32.add_comm _ _
  have indexAdd : (1 : UInt32) + index = index + 1 :=
    UInt32.add_comm _ _
  unfold arrayReleaseLoopBody
  simp only [Wasm.wp_localGet_cons, indexFound, countFound,
    Wasm.wp_ltU_cons, if_pos taken]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, cursorFound, Wasm.wp_load32_cons]
  rw [if_neg (by simpa [wasmPageBytes] using inBounds)]
  rw [show cursor + 0 = cursor by simp, read]
  simp only [Wasm.wp_const_cons]
  apply Wasm.wp_call_tw call
  intro next values completed
  rcases completed with ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, cursorFound, Wasm.wp_const_cons,
    Wasm.wp_add_cons, cursorAdd, Wasm.wp_localSet_cons, cursorSet,
    nextCursorIndexFound, indexAdd, indexSet, Wasm.wp_br_cons]
  simpa [arrayReleaseLocals, UInt32.add_comm] using continued

/-- Semantic loop invariant for resident Array release.  `index` records the
already released prefix and `remaining` owns exactly the still-live suffix;
the final store is fixed by the fuel-free recursive child-call relation. -/
def arrayReleaseLoopInvariant
    {host : Type} (env : Wasm.HostEnv host) (module : Wasm.Module)
    (decrementIndex : Nat) (object check flags descriptor refCount kind marker
      captureCount : UInt32) (logicalSize : Nat) (final : Wasm.Store host) :
    Wasm.AssertionF host :=
  fun current locals =>
    ∃ index remaining,
      index + remaining = logicalSize ∧
      locals = arrayReleaseLocals object check flags descriptor refCount kind
        marker (UInt32.ofNat logicalSize) captureCount
        (arrayReleaseCursor object index) (UInt32.ofNat index) ∧
      ReleaseChildrenRun env module decrementIndex object
        (List.range' index remaining) current final

/-- Natural variant read from the Array loop's logical-index local. -/
def arrayReleaseLoopMeasure (logicalSize : Nat) :
    Wasm.Store host → Wasm.Locals → Nat :=
  fun _ locals =>
    match locals.get arrayIndex with
    | some (.i32 index) => logicalSize - index.toNat
    | _ => 0

/-- The installed Array loop executes exactly a `ReleaseChildrenRun` over its
logical live prefix.  Termination follows from the decreasing
`logicalSize - index` variant; spare capacity is absent from the invariant. -/
theorem wp_arrayReleaseLoop_of_run
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {initial final : Wasm.Store host}
    {object check flags descriptor refCount kind marker captureCount : UInt32}
    {logicalSize decrementIndex : Nat} {rest : Wasm.Program}
    (logicalSizeFits : logicalSize < UInt32.size)
    (runs : ReleaseChildrenRun env module decrementIndex object
      (List.range logicalSize) initial final)
    (continued : Wasm.wp module rest Q final
      (arrayReleaseLocals object check flags descriptor refCount kind marker
        (UInt32.ofNat logicalSize) captureCount
        (arrayReleaseCursor object logicalSize) (UInt32.ofNat logicalSize)) env) :
    Wasm.wp module
      (.loop 0 0 (arrayReleaseLoopBody decrementIndex) :: rest) Q initial
      (arrayReleaseLocals object check flags descriptor refCount kind marker
        (UInt32.ofNat logicalSize) captureCount
        (arrayReleaseCursor object 0) 0) env := by
  apply Wasm.wp_loop_cons
    (Inv := arrayReleaseLoopInvariant env module decrementIndex object check
      flags descriptor refCount kind marker captureCount logicalSize final)
    (μ := arrayReleaseLoopMeasure logicalSize)
  · refine ⟨0, logicalSize, by omega, rfl, ?_⟩
    simpa [List.range_eq_range'] using runs
  · rintro current locals ⟨index, remaining, total, rfl, remainingRun⟩
    cases remaining with
    | zero =>
        have indexEq : index = logicalSize := by omega
        subst index
        have emptyRun :
            ReleaseChildrenRun env module decrementIndex object [] current
              final := by
          simpa using remainingRun
        cases emptyRun with
        | nil _ =>
            apply wp_arrayReleaseLoopBody_exit
            · exact Nat.lt_irrefl _
            · simpa [arrayReleaseLocals] using continued
    | succ remaining =>
        have indexLt : index < logicalSize := by omega
        have indexFits : index < UInt32.size :=
          indexLt.trans logicalSizeFits
        have nextFits : index + 1 < UInt32.size := by omega
        have taken :
            UInt32.ofNat index < UInt32.ofNat logicalSize := by
          rw [UInt32.lt_iff_toNat_lt,
            UInt32.toNat_ofNat_of_lt' indexFits,
            UInt32.toNat_ofNat_of_lt' logicalSizeFits]
          exact indexLt
        rw [List.range'_succ] at remainingRun
        cases remainingRun with
        | @cons _ _ _ middle _ child inBounds memoryBound read call tail =>
            have indexWordNext :
                UInt32.ofNat index + 1 = UInt32.ofNat (index + 1) := by
              change UInt32.ofNat index + UInt32.ofNat 1 = _
              rw [← UInt32.ofNat_add]
            have cursorNoWrap :
                object.toNat +
                    (UInt32.ofNat
                      (headerBytes + target.semanticSlotBytes * index)).toNat <
                  UInt32.size := by
              have inBounds' :
                  ¬(object.toNat +
                    (UInt32.ofNat
                      (headerBytes + target.semanticSlotBytes * index)).toNat + 4 >
                    current.mem.pages * wasmPageBytes) := by
                simpa [objectSlotBytes] using inBounds
              omega
            have cursorInBounds :
                ¬((arrayReleaseCursor object index).toNat + 4 >
                  current.mem.pages * wasmPageBytes) := by
              rw [arrayReleaseCursor, UInt32.toNat_add,
                Nat.mod_eq_of_lt cursorNoWrap]
              simpa [objectSlotBytes] using inBounds
            apply wp_arrayReleaseLoopBody_continue taken
              cursorInBounds
              (by simpa [arrayReleaseCursor, objectSlotBytes] using read) call
            refine ⟨?_, ?_⟩
            · refine ⟨index + 1, remaining, by omega, ?_, tail⟩
              rw [arrayReleaseCursor_succ, indexWordNext]
              simp [arrayReleaseLocals]
            · change
                logicalSize - (UInt32.ofNat index + 1).toNat <
                  logicalSize - (UInt32.ofNat index).toNat
              rw [indexWordNext,
                UInt32.toNat_ofNat_of_lt' nextFits,
                UInt32.toNat_ofNat_of_lt' indexFits]
              omega

/-- Complete resident Array body: initialize the live-prefix cursor and
logical index, execute the decreasing release loop, then return. -/
theorem wp_arrayReleaseProgram_of_run
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {initial final : Wasm.Store host}
    {object check flags descriptor refCount kind marker captureCount : UInt32}
    {logicalSize decrementIndex : Nat}
    (logicalSizeFits : logicalSize < UInt32.size)
    (runs : ReleaseChildrenRun env module decrementIndex object
      (List.range logicalSize) initial final)
    (returned : Q (.Return final [])) :
    Wasm.wp module (arrayReleaseProgram decrementIndex) Q initial
      (ownedEntry object check flags descriptor refCount kind marker
        (UInt32.ofNat logicalSize) captureCount) env := by
  have addressFound (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind marker
          (UInt32.ofNat logicalSize) captureCount with values } :
        Wasm.Locals).get addressIndex = some (.i32 object) := by rfl
  have baseAdd :
      UInt32.ofNat headerBytes + object = arrayReleaseCursor object 0 := by
    rw [arrayReleaseCursor_zero, UInt32.add_comm]
  have cursorSet (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind marker
          (UInt32.ofNat logicalSize) captureCount with
          values := .i32 (arrayReleaseCursor object 0) :: values } :
        Wasm.Locals).set? arrayCursorIndex
          (.i32 (arrayReleaseCursor object 0)) =
        some { arrayReleaseLocals object check flags descriptor refCount kind
          marker (UInt32.ofNat logicalSize) captureCount
            (arrayReleaseCursor object 0) 0 with
          values := .i32 (arrayReleaseCursor object 0) :: values } := by rfl
  have indexSet (values : List Wasm.Value) :
      ({ arrayReleaseLocals object check flags descriptor refCount kind marker
          (UInt32.ofNat logicalSize) captureCount
            (arrayReleaseCursor object 0) 0 with
          values := .i32 0 :: values } : Wasm.Locals).set? arrayIndex (.i32 0) =
        some { arrayReleaseLocals object check flags descriptor refCount kind
          marker (UInt32.ofNat logicalSize) captureCount
            (arrayReleaseCursor object 0) 0 with
          values := .i32 0 :: values } := by rfl
  unfold arrayReleaseProgram
  simp only [Wasm.wp_localGet_cons, addressFound, Wasm.wp_const_cons,
    Wasm.wp_add_cons, baseAdd, Wasm.wp_localSet_cons, cursorSet, indexSet]
  apply wp_arrayReleaseLoop_of_run logicalSizeFits runs
  simpa only [Wasm.wp_ret_cons, arrayReleaseLocals] using returned

/-- Exact opaque-object dispatcher theorem for a resident generic Array. -/
theorem wp_opaqueReleaseProgram_array
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {initial final : Wasm.Store host}
    {object check flags descriptor refCount kind captureCount : UInt32}
    {logicalSize decrementIndex : Nat}
    (logicalSizeFits : logicalSize < UInt32.size)
    (runs : ReleaseChildrenRun env module decrementIndex object
      (List.range logicalSize) initial final)
    (returned : Q (.Return final [])) :
    Wasm.wp module (opaqueReleaseProgram decrementIndex) Q initial
      (ownedEntry object check flags descriptor refCount kind
        residentArrayMarker (UInt32.ofNat logicalSize) captureCount) env := by
  have markerFound (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind
          residentArrayMarker (UInt32.ofNat logicalSize) captureCount with
          values } : Wasm.Locals).get markerIndex =
        some (.i32 residentArrayMarker) := by rfl
  unfold opaqueReleaseProgram
  simp only [Wasm.wp_localGet_cons, markerFound, Wasm.wp_const_cons,
    Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  simp only [if_true]
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  apply Wasm.wp.conseq _
    (wp_arrayReleaseProgram_of_run
      (Q := TerminalPost (fun continuation =>
        continuation = .Return final []))
      (check := check) (flags := flags) (descriptor := descriptor)
      (refCount := refCount) (kind := kind) (marker := residentArrayMarker)
      (captureCount := captureCount) logicalSizeFits runs (by rfl))
  intro continuation terminal
  cases continuation <;> simp_all [TerminalPost]

/-- Exact target spelling of W7's closure-descriptor decision chain.  The
ordinal parameter is the physical descriptor id assigned to the head of the
remaining table.  A selected descriptor checks its capture count before
releasing precisely the object-valued capture lanes; a missing descriptor or
count mismatch traps. -/
def closureDescriptorReleaseProgram (decrementIndex : Nat) :
    List (Array Fir.Wasm.AbiKind) → Nat → Wasm.Program
  | [], _ => [.unreachable]
  | descriptor :: descriptors, ordinal => [
      .localGet descriptorIndex,
      .const (UInt32.ofNat ordinal),
      .eq,
      .iff 0 0 [
        .localGet captureCountIndex,
        .const (UInt32.ofNat descriptor.size),
        .eq,
        .iff 0 0
          (releaseChildrenProgramAt captureSlotBytes decrementIndex
              (closureOwnedCaptureIndices 0 descriptor.toList) ++ [.ret])
          [.unreachable]]
        (closureDescriptorReleaseProgram decrementIndex descriptors
          (ordinal + 1))]

/-- The generated descriptor chain adapts to its exact recursive target.
Successful generation discharges the checked-word bounds at every node, and
the recursive child calls retain the installed decrement index. -/
theorem instructions_descriptorReleaseBody
    {sourceModule : Fir.Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {sourceFunction : Fir.Wasm.Function} {decrementIndex : Nat}
    (generated :
      Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction descriptors =
        .ok sourceFunction)
    (selfFound : FirTalos.callIndex? sourceModule
      (.declaration Fir.Wasm.Emit.ResidentRelease.decrementOnceName) =
        some decrementIndex)
    (table : List (Array Fir.Wasm.AbiKind)) (ordinal : Nat)
    {sourceBody : List Fir.Wasm.Instruction}
    (bodyGenerated : Fir.Wasm.Emit.ResidentRelease.descriptorReleaseBody
      (recycle := false) table ordinal = .ok sourceBody) :
    FirTalos.instructions sourceModule sourceFunction labels sourceBody =
      .ok (closureDescriptorReleaseProgram decrementIndex table ordinal) := by
  induction table generalizing ordinal sourceBody labels with
  | nil =>
      simp [Fir.Wasm.Emit.ResidentRelease.descriptorReleaseBody,
        pure, Except.pure] at bodyGenerated
      subst sourceBody
      simp [closureDescriptorReleaseProgram, FirTalos.instructions,
        FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
  | cons descriptor table ih =>
      have descriptorFound : FirTalos.findFVar?
          (sourceFunction.params.toList ++ sourceFunction.locals.toList)
          sourceFunction.locals[4]!.1 = some descriptorIndex := by
        simpa [descriptorIndex] using
          generatedDecrementOnceFunction_localFound generated (4 : Fin 10)
      have captureCountFound : FirTalos.findFVar?
          (sourceFunction.params.toList ++ sourceFunction.locals.toList)
          sourceFunction.locals[3]!.1 = some captureCountIndex := by
        simpa [captureCountIndex] using
          generatedDecrementOnceFunction_localFound generated (3 : Fin 10)
      unfold Fir.Wasm.Emit.ResidentRelease.descriptorReleaseBody at bodyGenerated
      cases ordinalGenerated : Fir.Wasm.Emit.ResidentRelease.checkedWord ordinal with
      | error error =>
          rw [ordinalGenerated] at bodyGenerated
          contradiction
      | ok ordinalWord =>
        cases countGenerated :
            Fir.Wasm.Emit.ResidentRelease.checkedWord descriptor.size with
        | error error =>
            rw [ordinalGenerated, countGenerated] at bodyGenerated
            contradiction
        | ok countWord =>
          cases restGenerated :
              Fir.Wasm.Emit.ResidentRelease.descriptorReleaseBody
                (recycle := false) table (ordinal + 1) with
          | error error =>
              rw [ordinalGenerated, countGenerated, restGenerated]
                at bodyGenerated
              contradiction
          | ok restSource =>
            rw [ordinalGenerated, countGenerated, restGenerated]
              at bodyGenerated
            simp only [Bind.bind, Except.bind, pure, Except.pure,
              Except.ok.injEq] at bodyGenerated
            have ordinalWordEq : ordinalWord =
                Fir.Wasm.Emit.ResidentRelease.u32 ordinal := by
              unfold Fir.Wasm.Emit.ResidentRelease.checkedWord
                at ordinalGenerated
              split at ordinalGenerated <;>
                simp_all [pure, Except.pure]
            subst ordinalWord
            have countWordEq : countWord =
                Fir.Wasm.Emit.ResidentRelease.u32 descriptor.size := by
              unfold Fir.Wasm.Emit.ResidentRelease.checkedWord
                at countGenerated
              split at countGenerated <;>
                simp_all [pure, Except.pure]
            subst countWord
            have sourceShape : sourceBody = [
                .localGet sourceFunction.locals[4]!.1,
                .i32Const .uint32
                  (Fir.Wasm.Emit.ResidentRelease.u32 ordinal),
                .i32Eq,
                .ifElse [
                  .localGet sourceFunction.locals[3]!.1,
                  .i32Const .uint32
                    (Fir.Wasm.Emit.ResidentRelease.u32 descriptor.size),
                  .i32Eq,
                  .ifElse
                    (Fir.Wasm.Emit.ResidentRelease.descriptorOwnedFields
                      descriptor ++ [.ret])
                    [.unreachable]] restSource] := by
              have generatedEq := generated
              unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction
                at generatedEq
              split at generatedEq
              · contradiction
              · simp only [Bind.bind, Except.bind] at generatedEq
                split at generatedEq
                · contradiction
                · simp only [pure, Except.pure, Except.ok.injEq]
                    at generatedEq
                  subst sourceFunction
                  simpa [Fir.Wasm.Emit.ResidentRelease.equalsConst,
                    Fir.Wasm.Emit.ResidentRelease.finishReleaseBody] using
                    bodyGenerated.symm
            have fieldsAdapted := instructions_descriptorOwnedFields
              (sourceModule := sourceModule)
                (labels := none :: none :: labels)
                generated selfFound descriptor
            have returnAdapted : FirTalos.instructions sourceModule
                sourceFunction (none :: none :: labels) [.ret] = .ok [.ret] := by
              simp [FirTalos.instructions, FirTalos.instruction, Bind.bind,
                Except.bind, pure, Except.pure]
            have fieldsReturned :=
              FirTalos.Correctness.instructions_append_of_success
                fieldsAdapted returnAdapted
            have trapAdapted : FirTalos.instructions sourceModule
                sourceFunction (none :: none :: labels) [.unreachable] =
                  .ok [.unreachable] := by
              simp [FirTalos.instructions, FirTalos.instruction, Bind.bind,
                Except.bind, pure, Except.pure]
            have countDispatch := instructions_localEqDispatch
              (labels := none :: labels)
              (code := Fir.Wasm.Emit.ResidentRelease.u32 descriptor.size)
              captureCountFound fieldsReturned trapAdapted
            have restAdapted := ih (labels := none :: labels)
              (ordinal + 1) restGenerated
            have descriptorDispatch := instructions_localEqDispatch
              (labels := labels)
              (code := Fir.Wasm.Emit.ResidentRelease.u32 ordinal)
              descriptorFound countDispatch restAdapted
            rw [sourceShape]
            simpa [Fir.Wasm.Emit.ResidentRelease.equalsConst,
              Fir.Wasm.Emit.ResidentRelease.u32,
              closureDescriptorReleaseProgram] using descriptorDispatch

/-- Exact installed production provenance through constructor, closure, and
opaque/Array release arms. -/
theorem DecrementOnceInstallation.body_exact
    {sourceModule : Fir.Wasm.Module} {module : Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors) :
    installation.targetFunction.body =
      decrementOnceProgram persistentReleaseProgram
          (lastReferenceProgram installation.releaseHeaderIndex
            (ownedReleaseProgram
              (constructorReleaseProgram installation.index)
              (closureDescriptorReleaseProgram installation.index
                descriptors.toList 0)
              (opaqueReleaseProgram installation.index))) ++
        FirTalos.functionTerminal sourceModule
          installation.sourceFunction := by
  obtain ⟨decrementSource, decrementGenerated, sourceBody⟩ :=
    Fir.Wasm.Emit.ResidentRelease.decrementOnceFunction_body_of_ok
      installation.generated
  have decrementSuccess := decrementGenerated
  unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceBody at decrementSuccess
  cases alignedGenerated :
      Fir.Wasm.Emit.ResidentRelease.alignedReleaseBody descriptors with
  | error error =>
      rw [alignedGenerated] at decrementSuccess
      contradiction
  | ok alignedSource =>
    have alignedSuccess := alignedGenerated
    unfold Fir.Wasm.Emit.ResidentRelease.alignedReleaseBody at alignedSuccess
    cases liveGenerated :
        Fir.Wasm.Emit.ResidentRelease.liveReleaseBody descriptors with
    | error error =>
        rw [liveGenerated] at alignedSuccess
        contradiction
    | ok liveSource =>
      have liveSuccess := liveGenerated
      unfold Fir.Wasm.Emit.ResidentRelease.liveReleaseBody at liveSuccess
      cases ordinaryGenerated :
          Fir.Wasm.Emit.ResidentRelease.ordinaryReleaseBody descriptors with
      | error error =>
          rw [ordinaryGenerated] at liveSuccess
          contradiction
      | ok ordinarySource =>
        have ordinarySuccess := ordinaryGenerated
        unfold Fir.Wasm.Emit.ResidentRelease.ordinaryReleaseBody
          at ordinarySuccess
        cases lastGenerated :
            Fir.Wasm.Emit.ResidentRelease.lastReferenceReleaseBody descriptors with
        | error error =>
            rw [lastGenerated] at ordinarySuccess
            contradiction
        | ok lastSource =>
          have lastSuccess := lastGenerated
          unfold Fir.Wasm.Emit.ResidentRelease.lastReferenceReleaseBody
            at lastSuccess
          cases ownedGenerated :
              Fir.Wasm.Emit.ResidentRelease.ownedReleaseBody descriptors with
          | error error =>
              rw [ownedGenerated] at lastSuccess
              contradiction
          | ok ownedSource =>
            have ownedSuccess := ownedGenerated
            unfold Fir.Wasm.Emit.ResidentRelease.ownedReleaseBody at ownedSuccess
            cases closureGenerated :
                Fir.Wasm.Emit.ResidentRelease.descriptorReleaseBody
                  (recycle := false) descriptors.toList 0 with
            | error error =>
                rw [closureGenerated] at ownedSuccess
                contradiction
            | ok closureSource =>
              obtain ⟨targetBody, targetBodyAdapted, targetBodyEq⟩ :=
                FirTalos.Correctness.function_preserves_body
                  installation.adapted
              rw [sourceBody] at targetBodyAdapted
              have adapterEq := instructions_decrementOnceBody_eq
                (sourceModule := sourceModule) (labels := [])
                  installation.generated
                  lastGenerated ordinaryGenerated liveGenerated alignedGenerated
                  decrementGenerated
              rw [targetBodyAdapted] at adapterEq
              have lastAdapterEq := instructions_lastReferenceReleaseBody_eq
                (sourceModule := sourceModule)
                  (labels := [none, none, none, none, none, none, none])
                  installation.generated
                  ownedGenerated lastGenerated installation.releaseHeaderFound
              rw [lastAdapterEq] at adapterEq
              have ownedAdapterEq := instructions_ownedReleaseBody_eq
                (sourceModule := sourceModule)
                  (labels := [none, none, none, none, none, none, none])
                  installation.generated
                  closureGenerated ownedGenerated
              have constructorAdapted := instructions_constructorReleaseBody
                (sourceModule := sourceModule)
                  (labels := [none, none, none, none, none, none, none, none])
                  installation.generated
                  installation.selfFound
              have closureAdapted := instructions_descriptorReleaseBody
                (sourceModule := sourceModule)
                  (labels := [none, none, none, none, none, none, none, none,
                    none])
                  installation.generated
                  installation.selfFound descriptors.toList 0 closureGenerated
              have opaqueAdapted := instructions_opaqueReleaseBody
                (sourceModule := sourceModule)
                  (labels :=
                    [none, none, none, none, none, none, none, none, none,
                      none])
                  installation.generated installation.selfFound
              rw [ownedAdapterEq, constructorAdapted, closureAdapted,
                opaqueAdapted] at adapterEq
              simp only [Bind.bind, Except.bind, pure, Except.pure,
                Except.ok.injEq] at adapterEq
              exact targetBodyEq.trans
                (congrArg (fun body => body ++
                  FirTalos.functionTerminal sourceModule
                    installation.sourceFunction) adapterEq)

/-- Backwards-compatible existential view of `body_exact`. -/
theorem DecrementOnceInstallation.body_constructorClosure
    {sourceModule : Fir.Wasm.Module} {module : Wasm.Module}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors) :
    ∃ opaqueTarget,
      installation.targetFunction.body =
        decrementOnceProgram persistentReleaseProgram
            (lastReferenceProgram installation.releaseHeaderIndex
              (ownedReleaseProgram
                (constructorReleaseProgram installation.index)
                (closureDescriptorReleaseProgram installation.index
                  descriptors.toList 0)
                opaqueTarget)) ++
          FirTalos.functionTerminal sourceModule
            installation.sourceFunction :=
  ⟨opaqueReleaseProgram installation.index, installation.body_exact⟩

/-- Lift a proof about the exact canonical decrement program to the installed
production body, discharging the adapter-added terminal suffix once. -/
theorem DecrementOnceInstallation.wp_body_exact
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {store : Wasm.Store host} {locals : Wasm.Locals}
    {Q : Wasm.Assertion host}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (noFallthrough : ∀ nextStore nextLocals,
      ¬ Q (.Fallthrough nextStore nextLocals))
    (coreWP : Wasm.wp module
      (decrementOnceProgram persistentReleaseProgram
        (lastReferenceProgram installation.releaseHeaderIndex
          (ownedReleaseProgram
            (constructorReleaseProgram installation.index)
            (closureDescriptorReleaseProgram installation.index
              descriptors.toList 0)
            (opaqueReleaseProgram installation.index))))
      Q store locals env) :
    Wasm.wp module installation.targetFunction.body Q store locals env := by
  rw [installation.body_exact]
  exact FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough
    noFallthrough coreWP

/-- Lift exact constructor/closure branch proofs to the actual installed body.
The remaining opaque branch is quantified because neither constructor nor
closure execution selects it. -/
theorem DecrementOnceInstallation.wp_body_of_constructorClosure
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {store : Wasm.Store host} {locals : Wasm.Locals}
    {Q : Wasm.Assertion host}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (noFallthrough : ∀ nextStore nextLocals,
      ¬ Q (.Fallthrough nextStore nextLocals))
    (coreWP : ∀ opaqueTarget,
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram
          (lastReferenceProgram installation.releaseHeaderIndex
            (ownedReleaseProgram
              (constructorReleaseProgram installation.index)
              (closureDescriptorReleaseProgram installation.index
                descriptors.toList 0)
              opaqueTarget)))
        Q store locals env) :
    Wasm.wp module installation.targetFunction.body Q store locals env := by
  obtain ⟨opaqueTarget, bodyEq⟩ := installation.body_constructorClosure
  rw [bodyEq]
  exact FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough
    noFallthrough (coreWP opaqueTarget)

/-- Turn a relational return proof for the installed decrement body into the
public, fuel-free call predicate.  The generated helper has no result lanes,
so the caller tail is preserved while the final store remains related to an
existential concrete result. -/
theorem DecrementOnceInstallation.terminatesWith_of_success_wp
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {state : MemoryState} {witness : RefinementWitness}
    {nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {address : Word32} {check : Bool} {fuel : Nat}
    {store : Wasm.Store host}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (checkWord : UInt32) (tail : List Wasm.Value)
    (bodyWP : Wasm.wp module installation.targetFunction.body
      (fun continuation =>
        ∃ result finalStore,
          DecrementOnceSuccess fuel state witness nextRuntime address check
              result finalStore ∧
            continuation = .Return finalStore [])
      store (decrementEntry (UInt32.ofNat address.value) checkWord) env) :
    Wasm.TerminatesWith env module installation.index store
      ([.i32 checkWord, .i32 (UInt32.ofNat address.value)] ++ tail)
      (fun final values =>
        (∃ result,
          DecrementOnceSuccess fuel state witness nextRuntime address check
            result final) ∧
        values = tail) := by
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    installation.notImport installation.installed
  rw [installation.entry (UInt32.ofNat address.value) checkWord tail]
  apply Wasm.wp.conseq _ bodyWP
  intro continuation completed
  obtain ⟨result, finalStore, success, rfl⟩ := completed
  obtain ⟨params, _locals, results⟩ := installation.signature
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
    params, results]
  exact ⟨result, success⟩

/-- Choose one successful result of a fuel-free call and repackage fuel
monotonicity as an exact fixed-result specification.  This is the bridge from
simulation-style relational posts to the sequential store threading used by
recursive ownership folds. -/
theorem terminatesWith_exists_exact
    {host : Type} {env : Wasm.HostEnv host} {module : Wasm.Module}
    {index : Nat} {initial : Wasm.Store host} {args : List Wasm.Value}
    {P : Wasm.Store host → List Wasm.Value → Prop}
    (called : Wasm.TerminatesWith env module index initial args P) :
    ∃ final values,
      P final values ∧
        Wasm.TerminatesWith env module index initial args
          (fun final' values' => final' = final ∧ values' = values) := by
  obtain ⟨bound, runs⟩ := called
  obtain ⟨values, final, run, post⟩ := runs bound (Nat.le_refl bound)
  exact ⟨final, values, post,
    Wasm.TerminatesWith.of_run bound values final run ⟨rfl, rfl⟩⟩

/-- Select the concrete result and final resident store from a relational
installed decrement call.  No determinism certificate is added: the fixed
specification follows from the successful run already contained in
`TerminatesWith` and Talos's proved fuel monotonicity. -/
theorem DecrementOnceInstallation.exists_success_of_terminatesWith
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {state : MemoryState} {witness : RefinementWitness}
    {nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {address : Word32} {check : Bool} {fuel : Nat}
    {store : Wasm.Store host}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (checkWord : UInt32) (tail : List Wasm.Value)
    (called : Wasm.TerminatesWith env module installation.index store
      ([.i32 checkWord, .i32 (UInt32.ofNat address.value)] ++ tail)
      (fun final values =>
        (∃ result,
          DecrementOnceSuccess fuel state witness nextRuntime address check
            result final) ∧
        values = tail)) :
    ∃ result final,
      DecrementOnceSuccess fuel state witness nextRuntime address check result
          final ∧
        Wasm.TerminatesWith env module installation.index store
          ([.i32 checkWord, .i32 (UInt32.ofNat address.value)] ++ tail)
          (fun final' values => final' = final ∧ values = tail) := by
  obtain ⟨final, values, post, exact⟩ := terminatesWith_exists_exact called
  obtain ⟨⟨result, success⟩, valuesEq⟩ := post
  subst values
  exact ⟨result, final, success, exact⟩

/-- Selecting an in-range static closure descriptor executes exactly its
filtered child-release chain.  This factors the common descriptor admission
proof away from the heap simulation: the caller supplies only the immutable
table lookup, the two physical header words, and the recursive child calls. -/
theorem wp_closureDescriptorReleaseProgram_of_getElem?
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {initial final : Wasm.Store host}
    {object check flags descriptorWord refCount kind marker count
      captureCount : UInt32}
    {decrementIndex ordinal position : Nat}
    {descriptors : List (Array Fir.Wasm.AbiKind)}
    {captureKinds : Array Fir.Wasm.AbiKind}
    (found : descriptors[position]? = some captureKinds)
    (descriptorFits : ordinal + descriptors.length < UInt32.size)
    (descriptorEq :
      descriptorWord = UInt32.ofNat (ordinal + position))
    (captureCountEq :
      captureCount = UInt32.ofNat captureKinds.size)
    (runs : ReleaseChildrenRunAt captureSlotBytes env module decrementIndex object
      (closureOwnedCaptureIndices 0 captureKinds.toList) initial final)
    (returned : Q (.Return final [])) :
    Wasm.wp module
      (closureDescriptorReleaseProgram decrementIndex descriptors ordinal)
      (TerminalPost Q) initial
      (ownedEntry object check flags descriptorWord refCount kind marker count
        captureCount) env := by
  induction descriptors generalizing ordinal position initial with
  | nil => simp at found
  | cons head descriptors ih =>
      cases position with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst head
          have descriptorFound (values : List Wasm.Value) :
              ({ ownedEntry object check flags descriptorWord refCount kind marker
                  count captureCount with values } : Wasm.Locals).get
                    descriptorIndex = some (.i32 descriptorWord) := by
            rfl
          have captureCountFound (values : List Wasm.Value) :
              ({ ownedEntry object check flags descriptorWord refCount kind marker
                  count captureCount with values } : Wasm.Locals).get
                    captureCountIndex = some (.i32 captureCount) := by
            rfl
          have descriptorSelected :
              descriptorWord = UInt32.ofNat ordinal := by
            simpa using descriptorEq
          unfold closureDescriptorReleaseProgram
          simp only [Wasm.wp_localGet_cons, descriptorFound,
            Wasm.wp_const_cons, Wasm.wp_eq_cons,
            if_pos descriptorSelected]
          apply Wasm.wp_iff_cons rfl
          rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
          simp only [Wasm.wp_localGet_cons, captureCountFound,
            Wasm.wp_const_cons, Wasm.wp_eq_cons,
            if_pos captureCountEq]
          apply Wasm.wp_iff_cons rfl
          rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
          apply runs.wp
          simp only [Wasm.wp_ret_cons]
          exact returned
      | succ position =>
          have tailFound : descriptors[position]? = some captureKinds := by
            simpa using found
          have positionLt : position < descriptors.length := by
            by_contra outOfBounds
            have missing : descriptors[position]? = none := by
              simp_all
            rw [missing] at tailFound
            contradiction
          have ordinalFits : ordinal < UInt32.size := by
            simp at descriptorFits
            omega
          have selectedFits :
              ordinal + (position + 1) < UInt32.size := by
            simp at descriptorFits
            omega
          have headNotSelected :
              descriptorWord ≠ UInt32.ofNat ordinal := by
            rw [descriptorEq]
            intro equal
            have equalNat := congrArg UInt32.toNat equal
            rw [UInt32.toNat_ofNat_of_lt' selectedFits,
              UInt32.toNat_ofNat_of_lt' ordinalFits] at equalNat
            omega
          have descriptorFound (values : List Wasm.Value) :
              ({ ownedEntry object check flags descriptorWord refCount kind marker
                  count captureCount with values } : Wasm.Locals).get
                    descriptorIndex = some (.i32 descriptorWord) := by
            rfl
          unfold closureDescriptorReleaseProgram
          simp only [Wasm.wp_localGet_cons, descriptorFound,
            Wasm.wp_const_cons, Wasm.wp_eq_cons, if_neg headNotSelected]
          apply Wasm.wp_iff_cons rfl
          rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
          have tailWP := ih (ordinal := ordinal + 1) tailFound
            (by simp at descriptorFits ⊢; omega)
            (by
              rw [show ordinal + 1 + position =
                ordinal + (position + 1) by omega]
              exact descriptorEq)
            runs
          apply Wasm.wp.conseq _ tailWP
          intro continuation completed
          cases continuation <;> simp_all [TerminalPost]

/-- Execute the finite guarded child frontier from its store-indexed call
chain, preserving the parent frame and composing with an arbitrary suffix. -/
theorem GuardedReleaseChildrenRun.wp
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {initial final : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {decrementIndex : Nat} {indices : List Nat} {rest : Wasm.Program}
    (runs : GuardedReleaseChildrenRun env module decrementIndex object count
      indices initial final)
    (continued : Wasm.wp module rest Q final
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env) :
    Wasm.wp module
      (guardedReleaseChildrenProgram decrementIndex countIndex indices ++ rest)
      Q initial
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env := by
  induction runs with
  | nil store =>
      simpa [guardedReleaseChildrenProgram] using continued
  | @skip index indices initial final notTaken tail ih =>
      have countFound (values : List Wasm.Value) :
          ({ ownedEntry object check flags descriptor refCount kind marker count
              captureCount with values } : Wasm.Locals).get countIndex =
            some (.i32 count) := by rfl
      simp only [guardedReleaseChildrenProgram, guardedReleaseChildProgram,
        List.cons_append, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, countFound, Wasm.wp_ltU_cons, if_neg notTaken]
      apply Wasm.wp_iff_cons rfl
      rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
      simpa only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append] using
        ih continued
  | @take index indices initial middle final child taken inBounds read call tail ih =>
      have countFound (values : List Wasm.Value) :
          ({ ownedEntry object check flags descriptor refCount kind marker count
              captureCount with values } : Wasm.Locals).get countIndex =
            some (.i32 count) := by rfl
      have addressFound (values : List Wasm.Value) :
          ({ ownedEntry object check flags descriptor refCount kind marker count
              captureCount with values } : Wasm.Locals).get addressIndex =
            some (.i32 object) := by rfl
      have inBounds' :
          ¬(object.toNat +
            (UInt32.ofNat
              (headerBytes + objectSlotBytes * index)).toNat + 4 >
            initial.mem.pages * 65536) := by
        simpa [wasmPageBytes, objectSlotBytes] using inBounds
      simp only [guardedReleaseChildrenProgram, guardedReleaseChildProgram,
        List.cons_append, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, countFound, Wasm.wp_ltU_cons, if_pos taken]
      apply Wasm.wp_iff_cons rfl
      rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        releaseChildProgram, releaseChildProgramAt, Wasm.wp_localGet_cons,
        addressFound, Wasm.wp_load32_cons]
      have read' :
          initial.mem.read32
            (object + UInt32.ofNat (headerBytes + objectSlotBytes * index)) =
          child := by
        simpa [objectSlotBytes] using read
      rw [if_neg inBounds', read']
      simp only [Wasm.wp_const_cons]
      apply Wasm.wp_call_tw call
      intro next values completed
      rcases completed with ⟨rfl, rfl⟩
      simpa only [Wasm.wp_nil] using ih continued

/-- A bounded constructor frontier takes the nontrapping arm, executes its
guarded child chain, and returns the chain's exact final store. -/
theorem wp_constructorReleaseProgram
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {initial final : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {decrementIndex : Nat}
    (withinLimit :
      ¬(UInt32.ofNat
        Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit < count))
    (runs : GuardedReleaseChildrenRun env module decrementIndex object count
      (List.range Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit)
      initial final)
    (returned : Q (.Return final [])) :
    Wasm.wp module (constructorReleaseProgram decrementIndex) Q initial
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env := by
  have countFound (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind marker count
          captureCount with values } : Wasm.Locals).get countIndex =
        some (.i32 count) := by rfl
  unfold constructorReleaseProgram
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, countFound,
    Wasm.wp_ltU_cons, if_neg withinLimit]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  apply runs.wp
  simpa only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_ret_cons, ownedEntry] using returned

/-- Execute the fixed constructor body from recursive-call evidence for only
the semantically live fields.  The theorem derives both the outer limit check
and the skipped physical suffix from the exact field count. -/
theorem wp_constructorReleaseProgram_of_children
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {initial final : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {decrementIndex fieldCount : Nat}
    (runs : ReleaseChildrenRun env module decrementIndex object
      (List.range fieldCount) initial final)
    (fieldCountFits : fieldCount < UInt32.size)
    (withinLimit :
      fieldCount ≤ Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit)
    (countEq : count = UInt32.ofNat fieldCount)
    (returned : Q (.Return final [])) :
    Wasm.wp module (constructorReleaseProgram decrementIndex) Q initial
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env := by
  apply wp_constructorReleaseProgram
  · intro tooMany
    rw [countEq, UInt32.lt_iff_toNat_lt,
      UInt32.toNat_ofNat_of_lt' (by decide),
      UInt32.toNat_ofNat_of_lt' fieldCountFits] at tooMany
    omega
  · exact runs.completeConstructorFrontier fieldCountFits withinLimit countEq
  · exact returned

/-- A constructor header selects exactly the supplied constructor body; the
closure and opaque branches remain unreachable. -/
theorem wp_ownedReleaseProgram_constructor
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {constructorBody closureBody opaqueBody : Wasm.Program}
    (constructorKind : kind = ObjectKind.constructor.code)
    (constructorWP : Wasm.wp module constructorBody (TerminalPost Q) store
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env) :
    Wasm.wp module
      (ownedReleaseProgram constructorBody closureBody opaqueBody) Q store
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env := by
  have kindFound (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind marker count
          captureCount with values } : Wasm.Locals).get kindIndex =
        some (.i32 kind) := by rfl
  unfold ownedReleaseProgram
  simp only [Wasm.wp_localGet_cons, kindFound, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, if_pos constructorKind]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  apply Wasm.wp.conseq _ constructorWP
  intro continuation terminal
  cases continuation <;> simp_all [TerminalPost]

/-- A closure header skips the constructor arm and selects exactly the
supplied descriptor-dispatch body. -/
theorem wp_ownedReleaseProgram_closure
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {constructorBody closureBody opaqueBody : Wasm.Program}
    (notConstructor : kind ≠ ObjectKind.constructor.code)
    (closureKind : kind = ObjectKind.closure.code)
    (closureWP : Wasm.wp module closureBody (TerminalPost Q) store
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env) :
    Wasm.wp module
      (ownedReleaseProgram constructorBody closureBody opaqueBody) Q store
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env := by
  have kindFound (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind marker count
          captureCount with values } : Wasm.Locals).get kindIndex =
        some (.i32 kind) := by rfl
  unfold ownedReleaseProgram
  simp only [Wasm.wp_localGet_cons, kindFound, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, if_neg notConstructor]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, kindFound, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    if_pos closureKind]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  apply Wasm.wp.conseq _ closureWP
  intro continuation terminal
  cases continuation <;> simp_all [TerminalPost]

/-- A resident generic Array header skips constructor and closure dispatch and
selects exactly the supplied opaque-marker body. -/
theorem wp_ownedReleaseProgram_opaque
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {constructorBody closureBody opaqueBody : Wasm.Program}
    (notConstructor : kind ≠ ObjectKind.constructor.code)
    (notClosure : kind ≠ ObjectKind.closure.code)
    (opaqueKind : kind = ObjectKind.opaque.code)
    (opaqueWP : Wasm.wp module opaqueBody (TerminalPost Q) store
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env) :
    Wasm.wp module
      (ownedReleaseProgram constructorBody closureBody opaqueBody) Q store
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env := by
  have kindFound (values : List Wasm.Value) :
      ({ ownedEntry object check flags descriptor refCount kind marker count
          captureCount with values } : Wasm.Locals).get kindIndex =
        some (.i32 kind) := by rfl
  unfold ownedReleaseProgram
  simp only [Wasm.wp_localGet_cons, kindFound, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, if_neg notConstructor]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, kindFound, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    if_neg notClosure]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, kindFound, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    if_pos opaqueKind]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  apply Wasm.wp.conseq _ opaqueWP
  intro continuation terminal
  cases continuation <;> simp_all [TerminalPost]

/-- Constructor dispatch composed with the fixed-frontier child-release
implementation. -/
theorem wp_ownedReleaseProgram_constructorRelease
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {initial final : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {decrementIndex : Nat} {closureBody opaqueBody : Wasm.Program}
    (constructorKind : kind = ObjectKind.constructor.code)
    (withinLimit :
      ¬(UInt32.ofNat
        Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit < count))
    (runs : GuardedReleaseChildrenRun env module decrementIndex object count
      (List.range Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit)
      initial final)
    (returned : Q (.Return final [])) :
    Wasm.wp module
      (ownedReleaseProgram (constructorReleaseProgram decrementIndex)
        closureBody opaqueBody) Q initial
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env := by
  apply wp_ownedReleaseProgram_constructor constructorKind
  apply wp_constructorReleaseProgram withinLimit runs
  simpa [TerminalPost] using returned

/-- Constructor dispatch from evidence for exactly the semantic fields.  This
is the target-level recursive interface consumed by the heap refinement: it
does not expose W7's padded 32-slot traversal. -/
theorem wp_ownedReleaseProgram_constructorRelease_of_children
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {initial final : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {decrementIndex fieldCount : Nat}
    {closureBody opaqueBody : Wasm.Program}
    (constructorKind : kind = ObjectKind.constructor.code)
    (runs : ReleaseChildrenRun env module decrementIndex object
      (List.range fieldCount) initial final)
    (fieldCountFits : fieldCount < UInt32.size)
    (withinLimit :
      fieldCount ≤ Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit)
    (countEq : count = UInt32.ofNat fieldCount)
    (returned : Q (.Return final [])) :
    Wasm.wp module
      (ownedReleaseProgram (constructorReleaseProgram decrementIndex)
        closureBody opaqueBody) Q initial
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env := by
  apply wp_ownedReleaseProgram_constructor constructorKind
  apply wp_constructorReleaseProgram_of_children runs fieldCountFits withinLimit
    countEq
  simpa [TerminalPost] using returned

/-- The complete last-reference body for a nonrecursive representation loads
its dispatch metadata, releases the header, and then returns without invoking
any recursive suffix. -/
theorem wp_lastReferenceProgram_leaf
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store releasedStore : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {releaseHeaderIndex : Nat}
    {constructorBody closureBody opaqueBody : Wasm.Program}
    (kindInBounds :
      ¬(object.toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (kindRead : store.mem.read32
      (object + UInt32.ofNat headerKindOffset) = kind)
    (markerInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (markerRead : store.mem.read32
      (object + UInt32.ofNat headerAux0Offset) = marker)
    (countInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (countRead : store.mem.read32
      (object + UInt32.ofNat headerAux1Offset) = count)
    (captureInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (captureRead : store.mem.read32
      (object + UInt32.ofNat headerAux2Offset) = captureCount)
    (releaseRun : Wasm.TerminatesWith env module releaseHeaderIndex store
      [.i32 object]
      (fun final values => final = releasedStore ∧ values = []))
    (notConstructor : kind ≠ ObjectKind.constructor.code)
    (notClosure : kind ≠ ObjectKind.closure.code)
    (notOpaque : kind ≠ ObjectKind.opaque.code)
    (returned : Q (.Return releasedStore [])) :
    Wasm.wp module
      (lastReferenceProgram releaseHeaderIndex
        (ownedReleaseProgram constructorBody closureBody opaqueBody))
      Q store (countedLocals object check flags descriptor refCount) env := by
  apply wp_lastReferenceProgram kindInBounds kindRead markerInBounds markerRead
    countInBounds countRead captureInBounds captureRead releaseRun
  exact wp_ownedReleaseProgram_leaf notConstructor notClosure notOpaque returned

/-- Common resident-release prefix for an ordinary live object.  It validates
the complete header, selects the nonpersistent arm, loads the reference count,
and exposes the exact counted frame to the branch-specific proof. -/
theorem wp_liveReleaseProgram_ordinary
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount : UInt32}
    {persistent lastReference : Wasm.Program}
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (ordinary : flags &&& persistentFlag ≠ persistentFlag)
    (refCountInBounds :
      ¬(object.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (refCountRead : store.mem.read32
      (object + UInt32.ofNat headerRefCountOffset) = refCount)
    (countBody : Wasm.wp module [
      .localGet refCountIndex,
      .const 0,
      .eq,
      .iff 0 0 [.unreachable] [
        .const 1,
        .localGet refCountIndex,
        .ltU,
        .iff 0 0 decrementAboveOneProgram lastReference]] (TerminalPost Q) store
          (countedLocals object check flags descriptor refCount) env) :
    Wasm.wp module (liveReleaseProgram persistent lastReference) Q store
      (liveEntry object check flags) env := by
  have entryAddress (values : List Wasm.Value) :
      ({ liveEntry object check flags with values } : Wasm.Locals).get
          addressIndex = some (.i32 object) := by rfl
  have descriptorSet (values : List Wasm.Value) :
      ({ liveEntry object check flags with
          values := .i32 descriptor :: values } : Wasm.Locals).set?
            descriptorIndex (.i32 descriptor) =
        some { probedLocals object check flags descriptor with
          values := .i32 descriptor :: values } := by rfl
  have entryValues : (liveEntry object check flags).values = [] := by rfl
  have probedAddress (values : List Wasm.Value) :
      ({ probedLocals object check flags descriptor with values } :
        Wasm.Locals).get addressIndex = some (.i32 object) := by rfl
  have probedFlags (values : List Wasm.Value) :
      ({ probedLocals object check flags descriptor with values } :
        Wasm.Locals).get flagsIndex = some (.i32 flags) := by rfl
  have refCountSet (values : List Wasm.Value) :
      ({ probedLocals object check flags descriptor with
          values := .i32 refCount :: values } : Wasm.Locals).set?
            refCountIndex (.i32 refCount) =
        some { countedLocals object check flags descriptor refCount with
          values := .i32 refCount :: values } := by rfl
  have probedValues :
      (probedLocals object check flags descriptor).values = [] := by rfl
  have aux3InBounds' :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using aux3InBounds
  have refCountInBounds' :
      ¬(object.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using refCountInBounds
  have ordinary' : persistentFlag &&& flags ≠ persistentFlag := by
    simpa [UInt32.and_comm] using ordinary
  unfold liveReleaseProgram probeCompleteHeaderProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    entryAddress, Wasm.wp_load32_cons]
  rw [if_neg aux3InBounds', aux3Read]
  simp only [Wasm.wp_localSet_cons, descriptorSet, entryValues]
  change Wasm.wp module [
    .localGet flagsIndex,
    .const persistentFlag,
    .and,
    .const persistentFlag,
    .eq,
    .iff 0 0 persistent (ordinaryReleaseProgram lastReference)] Q store
      (probedLocals object check flags descriptor) env
  simp only [Wasm.wp_localGet_cons, probedFlags, Wasm.wp_const_cons,
    Wasm.wp_and_cons, Wasm.wp_eq_cons]
  rw [if_neg ordinary']
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    ordinaryReleaseProgram, Wasm.wp_localGet_cons, probedAddress,
    Wasm.wp_load32_cons]
  rw [if_neg refCountInBounds', refCountRead]
  simp only [Wasm.wp_localSet_cons, refCountSet, probedValues]
  apply Wasm.wp.conseq _ countBody
  intro continuation terminal
  cases continuation <;> simp_all [TerminalPost]

/-- The early ordinary shared-reference arm probes the terminal header word,
loads only flags and the reference count, writes exactly `refCount - 1`, and
returns.  Neither cold branch is interpreted. -/
theorem wp_liveReleaseProgram_aboveOne
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount : UInt32}
    {persistent lastReference : Wasm.Program}
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (ordinary : flags &&& persistentFlag ≠ persistentFlag)
    (refCountInBounds :
      ¬(object.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (refCountRead : store.mem.read32
      (object + UInt32.ofNat headerRefCountOffset) = refCount)
    (nonzero : refCount ≠ 0)
    (oneLt : (1 : UInt32) < refCount)
    (notFrozen : ¬(stickyRefCountThresholdU32 < refCount))
    (returned : Q (.Return
      (ResidentMemoryRel.write32Store store
        (object + UInt32.ofNat headerRefCountOffset) (refCount - 1)) [])) :
    Wasm.wp module (liveReleaseProgram persistent lastReference) Q store
      (liveEntry object check flags) env := by
  have countedAddress (values : List Wasm.Value) :
      ({ countedLocals object check flags descriptor refCount with values } :
        Wasm.Locals).get addressIndex = some (.i32 object) := by rfl
  have countedRefCount (values : List Wasm.Value) :
      ({ countedLocals object check flags descriptor refCount with values } :
        Wasm.Locals).get refCountIndex = some (.i32 refCount) := by rfl
  have refCountInBounds' :
      ¬(object.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using refCountInBounds
  apply wp_liveReleaseProgram_ordinary aux3InBounds aux3Read ordinary
    refCountInBounds refCountRead
  simp only [Wasm.wp_localGet_cons, countedRefCount, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, if_neg nonzero]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, countedRefCount,
    Wasm.wp_ltU_cons, if_pos oneLt]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  unfold decrementAboveOneProgram
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, countedRefCount,
    Wasm.wp_ltU_cons, if_neg notFrozen]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, countedAddress, countedRefCount, Wasm.wp_const_cons,
    Wasm.wp_sub_cons, Wasm.wp_store32_cons, refCountInBounds',
    Wasm.wp_ret_cons, TerminalPost]
  exact returned

/-- A sticky-frozen live header (`refCount > 2^31 - 1`) follows the resident
helper's early return branch without modifying memory or entering the
last-reference body. -/
theorem wp_liveReleaseProgram_frozen
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount : UInt32}
    {persistent lastReference : Wasm.Program}
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (ordinary : flags &&& persistentFlag ≠ persistentFlag)
    (refCountInBounds :
      ¬(object.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (refCountRead : store.mem.read32
      (object + UInt32.ofNat headerRefCountOffset) = refCount)
    (frozen : stickyRefCountThresholdU32 < refCount)
    (returned : Q (.Return store [])) :
    Wasm.wp module (liveReleaseProgram persistent lastReference) Q store
      (liveEntry object check flags) env := by
  have countedRefCount (values : List Wasm.Value) :
      ({ countedLocals object check flags descriptor refCount with values } :
        Wasm.Locals).get refCountIndex = some (.i32 refCount) := by rfl
  have frozenNat : stickyRefCountThreshold < refCount.toNat := by
    simpa [UInt32.lt_iff_toNat_lt, stickyRefCountThresholdU32_toNat] using frozen
  have nonzero : refCount ≠ 0 := by
    intro zero
    rw [zero, stickyRefCountThreshold_eq] at frozenNat
    exact absurd frozenNat (by decide)
  have oneLt : (1 : UInt32) < refCount := by
    rw [UInt32.lt_iff_toNat_lt]
    rw [stickyRefCountThreshold_eq] at frozenNat
    change 1 < refCount.toNat
    omega
  apply wp_liveReleaseProgram_ordinary aux3InBounds aux3Read ordinary
    refCountInBounds refCountRead
  simp only [Wasm.wp_localGet_cons, countedRefCount, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, if_neg nonzero]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, countedRefCount,
    Wasm.wp_ltU_cons, if_pos oneLt]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  unfold decrementAboveOneProgram
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, countedRefCount,
    Wasm.wp_ltU_cons, if_pos frozen]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_ret_cons, TerminalPost]
  exact returned

/-- An ordinary live header whose physical reference count is zero follows
the resident helper's explicit underflow trap, without entering either the
shared-decrement or last-reference body. -/
theorem wp_liveReleaseProgram_underflow
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount : UInt32}
    {persistent lastReference : Wasm.Program}
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (ordinary : flags &&& persistentFlag ≠ persistentFlag)
    (refCountInBounds :
      ¬(object.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (refCountRead : store.mem.read32
      (object + UInt32.ofNat headerRefCountOffset) = refCount)
    (zero : refCount = 0)
    (trapped : Q (.Trap store "unreachable")) :
    Wasm.wp module (liveReleaseProgram persistent lastReference) Q store
      (liveEntry object check flags) env := by
  have countedRefCount (values : List Wasm.Value) :
      ({ countedLocals object check flags descriptor refCount with values } :
        Wasm.Locals).get refCountIndex = some (.i32 refCount) := by rfl
  apply wp_liveReleaseProgram_ordinary aux3InBounds aux3Read ordinary
    refCountInBounds refCountRead
  simp only [Wasm.wp_localGet_cons, countedRefCount, Wasm.wp_const_cons,
    Wasm.wp_eq_cons]
  rw [if_pos zero]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  simpa only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_unreachable_cons, TerminalPost] using trapped

/-- An ordinary live header with reference count one selects exactly the
caller-supplied last-reference body.  The common probe and count load are
discharged here; recursive ownership reasoning starts from the counted frame. -/
theorem wp_liveReleaseProgram_lastReference
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount : UInt32}
    {persistent lastReference : Wasm.Program}
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (ordinary : flags &&& persistentFlag ≠ persistentFlag)
    (refCountInBounds :
      ¬(object.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (refCountRead : store.mem.read32
      (object + UInt32.ofNat headerRefCountOffset) = refCount)
    (one : refCount = 1)
    (lastBody : Wasm.wp module lastReference (TerminalPost Q) store
      (countedLocals object check flags descriptor refCount) env) :
    Wasm.wp module (liveReleaseProgram persistent lastReference) Q store
      (liveEntry object check flags) env := by
  have countedRefCount (values : List Wasm.Value) :
      ({ countedLocals object check flags descriptor refCount with values } :
        Wasm.Locals).get refCountIndex = some (.i32 refCount) := by rfl
  have nonzero : refCount ≠ 0 := by
    rw [one]
    decide
  have notAboveOne : ¬(1 : UInt32) < refCount := by
    rw [one]
    decide
  apply wp_liveReleaseProgram_ordinary aux3InBounds aux3Read ordinary
    refCountInBounds refCountRead
  simp only [Wasm.wp_localGet_cons, countedRefCount, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, if_neg nonzero]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, countedRefCount,
    Wasm.wp_ltU_cons, if_neg notAboveOne]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  apply Wasm.wp.conseq _ lastBody
  intro continuation terminal
  cases continuation <;> simp_all [TerminalPost]

/-- An ordinary persistent allocation returns without changing memory.  The
only nontrivial subcase in W7's branch is the promoted-Nat encoding, excluded
here by its two exact physical discriminator lanes. -/
theorem wp_persistentReleaseProgram_notPromoted
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor kind marker : UInt32}
    (kindInBounds :
      ¬(object.toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (kindRead : store.mem.read32
      (object + UInt32.ofNat headerKindOffset) = kind)
    (markerInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (markerRead : store.mem.read32
      (object + UInt32.ofNat headerAux0Offset) = marker)
    (notPromoted :
      kind ≠ ObjectKind.natural.code ∨ marker ≠ promotedTagMarker)
    (returned : Q (.Return store [])) :
    Wasm.wp module persistentReleaseProgram Q store
      (probedLocals object check flags descriptor) env := by
  have probedAddress (values : List Wasm.Value) :
      ({ probedLocals object check flags descriptor with values } :
        Wasm.Locals).get addressIndex = some (.i32 object) := by rfl
  have kindSet (values : List Wasm.Value) :
      ({ probedLocals object check flags descriptor with
          values := .i32 kind :: values } : Wasm.Locals).set?
            kindIndex (.i32 kind) =
        some { persistentKindLocals object check flags descriptor kind with
          values := .i32 kind :: values } := by rfl
  have probedValues :
      (probedLocals object check flags descriptor).values = [] := by rfl
  have kindAddress (values : List Wasm.Value) :
      ({ persistentKindLocals object check flags descriptor kind with values } :
        Wasm.Locals).get addressIndex = some (.i32 object) := by rfl
  have markerSet (values : List Wasm.Value) :
      ({ persistentKindLocals object check flags descriptor kind with
          values := .i32 marker :: values } : Wasm.Locals).set?
            markerIndex (.i32 marker) =
        some { persistentMarkerLocals object check flags descriptor kind marker with
          values := .i32 marker :: values } := by rfl
  have kindValues :
      (persistentKindLocals object check flags descriptor kind).values = [] := by
    rfl
  have markerAddress (values : List Wasm.Value) :
      ({ persistentMarkerLocals object check flags descriptor kind marker with values } :
        Wasm.Locals).get addressIndex = some (.i32 object) := by rfl
  have markerKind (values : List Wasm.Value) :
      ({ persistentMarkerLocals object check flags descriptor kind marker with values } :
        Wasm.Locals).get kindIndex = some (.i32 kind) := by rfl
  have markerValues :
      (persistentMarkerLocals object check flags descriptor kind marker).values = [] := by
    rfl
  have kindInBounds' :
      ¬(object.toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using kindInBounds
  have markerInBounds' :
      ¬(object.toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using markerInBounds
  unfold persistentReleaseProgram
  simp only [Wasm.wp_localGet_cons, probedAddress, Wasm.wp_load32_cons]
  rw [if_neg kindInBounds', kindRead]
  simp only [Wasm.wp_localSet_cons, kindSet, probedValues,
    Wasm.wp_localGet_cons, kindAddress, Wasm.wp_load32_cons]
  rw [if_neg markerInBounds', markerRead]
  simp only [markerSet, markerKind, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  by_cases kindNatural : kind = ObjectKind.natural.code
  · rw [if_pos kindNatural]
    apply Wasm.wp_iff_cons rfl
    rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, markerAddress, Wasm.wp_load32_cons]
    rw [if_neg markerInBounds', markerRead]
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
    have markerNot : marker ≠ promotedTagMarker := by
      rcases notPromoted with kindNot | markerNot
      · exact False.elim (kindNot kindNatural)
      · exact markerNot
    rw [if_neg markerNot]
    apply Wasm.wp_iff_cons rfl
    rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
    simpa only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_ret_cons, markerValues] using returned
  · rw [if_neg kindNatural]
    apply Wasm.wp_iff_cons rfl
    rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
    simpa only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_ret_cons, markerValues] using returned

/-- The distinguished persistent Natural header executes the checked no-op
gate.  With the checked public calling convention it returns exactly as an
immediate tagged word does, without changing resident memory. -/
theorem wp_persistentReleaseProgram_promoted
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor kind marker : UInt32}
    (kindInBounds :
      ¬(object.toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (kindRead : store.mem.read32
      (object + UInt32.ofNat headerKindOffset) = kind)
    (markerInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (markerRead : store.mem.read32
      (object + UInt32.ofNat headerAux0Offset) = marker)
    (kindNatural : kind = ObjectKind.natural.code)
    (markerPromoted : marker = promotedTagMarker)
    (checked : check ≠ 0)
    (returned : Q (.Return store [])) :
    Wasm.wp module persistentReleaseProgram Q store
      (probedLocals object check flags descriptor) env := by
  have probedAddress (values : List Wasm.Value) :
      ({ probedLocals object check flags descriptor with values } :
        Wasm.Locals).get addressIndex = some (.i32 object) := by rfl
  have kindSet (values : List Wasm.Value) :
      ({ probedLocals object check flags descriptor with
          values := .i32 kind :: values } : Wasm.Locals).set?
            kindIndex (.i32 kind) =
        some { persistentKindLocals object check flags descriptor kind with
          values := .i32 kind :: values } := by rfl
  have probedValues :
      (probedLocals object check flags descriptor).values = [] := by rfl
  have kindAddress (values : List Wasm.Value) :
      ({ persistentKindLocals object check flags descriptor kind with values } :
        Wasm.Locals).get addressIndex = some (.i32 object) := by rfl
  have markerSet (values : List Wasm.Value) :
      ({ persistentKindLocals object check flags descriptor kind with
          values := .i32 marker :: values } : Wasm.Locals).set?
            markerIndex (.i32 marker) =
        some { persistentMarkerLocals object check flags descriptor kind marker with
          values := .i32 marker :: values } := by rfl
  have markerAddress (values : List Wasm.Value) :
      ({ persistentMarkerLocals object check flags descriptor kind marker with
          values } : Wasm.Locals).get addressIndex = some (.i32 object) := by rfl
  have markerKind (values : List Wasm.Value) :
      ({ persistentMarkerLocals object check flags descriptor kind marker with
          values } : Wasm.Locals).get kindIndex = some (.i32 kind) := by rfl
  have markerCheck (values : List Wasm.Value) :
      ({ persistentMarkerLocals object check flags descriptor kind marker with
          values } : Wasm.Locals).get checkIndex = some (.i32 check) := by rfl
  have markerValues :
      (persistentMarkerLocals object check flags descriptor kind marker).values =
        [] := by rfl
  have kindInBounds' :
      ¬(object.toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using kindInBounds
  have markerInBounds' :
      ¬(object.toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using markerInBounds
  unfold persistentReleaseProgram
  simp only [Wasm.wp_localGet_cons, probedAddress, Wasm.wp_load32_cons]
  rw [if_neg kindInBounds', kindRead]
  simp only [Wasm.wp_localSet_cons, kindSet, probedValues,
    Wasm.wp_localGet_cons, kindAddress, Wasm.wp_load32_cons]
  rw [if_neg markerInBounds', markerRead]
  simp only [markerSet, markerKind, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  rw [if_pos kindNatural]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, markerAddress, Wasm.wp_load32_cons]
  rw [if_neg markerInBounds', markerRead]
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  rw [if_pos markerPromoted]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  unfold checkedNoopProgram
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, markerCheck]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos checked]
  simpa only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_ret_cons, markerValues] using returned

/-- The common live dispatcher selects its persistent arm.  The proof of the
selected arm is supplied independently, so ordinary persistent allocations
and promoted tagged Naturals share one full-header admission proof. -/
theorem wp_liveReleaseProgram_persistent_of_wp
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor : UInt32}
    {lastReference : Wasm.Program}
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (persistent : flags &&& persistentFlag = persistentFlag)
    (persistentBody : Wasm.wp module persistentReleaseProgram
      (TerminalPost Q) store
      (probedLocals object check flags descriptor) env) :
    Wasm.wp module
      (liveReleaseProgram persistentReleaseProgram lastReference) Q store
      (liveEntry object check flags) env := by
  have entryAddress (values : List Wasm.Value) :
      ({ liveEntry object check flags with values } : Wasm.Locals).get
          addressIndex = some (.i32 object) := by rfl
  have descriptorSet (values : List Wasm.Value) :
      ({ liveEntry object check flags with
          values := .i32 descriptor :: values } : Wasm.Locals).set?
            descriptorIndex (.i32 descriptor) =
        some { probedLocals object check flags descriptor with
          values := .i32 descriptor :: values } := by rfl
  have entryValues : (liveEntry object check flags).values = [] := by rfl
  have probedFlags (values : List Wasm.Value) :
      ({ probedLocals object check flags descriptor with values } :
        Wasm.Locals).get flagsIndex = some (.i32 flags) := by rfl
  have aux3InBounds' :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using aux3InBounds
  have persistent' : persistentFlag &&& flags = persistentFlag := by
    simpa [UInt32.and_comm] using persistent
  unfold liveReleaseProgram probeCompleteHeaderProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
    entryAddress, Wasm.wp_load32_cons]
  rw [if_neg aux3InBounds', aux3Read]
  simp only [Wasm.wp_localSet_cons, descriptorSet, entryValues]
  change Wasm.wp module [
    .localGet flagsIndex,
    .const persistentFlag,
    .and,
    .const persistentFlag,
    .eq,
    .iff 0 0 persistentReleaseProgram
      (ordinaryReleaseProgram lastReference)] Q store
        (probedLocals object check flags descriptor) env
  simp only [Wasm.wp_localGet_cons, probedFlags, Wasm.wp_const_cons,
    Wasm.wp_and_cons, Wasm.wp_eq_cons]
  rw [persistent']
  simp only [if_true]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  apply Wasm.wp.conseq _ persistentBody
  intro continuation terminal
  cases continuation <;> simp_all [TerminalPost]

/-- The live-object dispatcher selects W7's persistent branch, after retaining
the same terminal-header probe used by the ordinary path. -/
theorem wp_liveReleaseProgram_persistent
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor kind marker : UInt32}
    {lastReference : Wasm.Program}
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (persistent : flags &&& persistentFlag = persistentFlag)
    (kindInBounds :
      ¬(object.toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (kindRead : store.mem.read32
      (object + UInt32.ofNat headerKindOffset) = kind)
    (markerInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (markerRead : store.mem.read32
      (object + UInt32.ofNat headerAux0Offset) = marker)
    (notPromoted :
      kind ≠ ObjectKind.natural.code ∨ marker ≠ promotedTagMarker)
    (returned : Q (.Return store [])) :
    Wasm.wp module
      (liveReleaseProgram persistentReleaseProgram lastReference) Q store
      (liveEntry object check flags) env := by
  apply wp_liveReleaseProgram_persistent_of_wp aux3InBounds aux3Read persistent
  apply wp_persistentReleaseProgram_notPromoted kindInBounds kindRead
    markerInBounds markerRead notPromoted
  exact returned

/-- Persistent live dispatch for the concrete promoted-tag header. -/
theorem wp_liveReleaseProgram_promoted
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor kind marker : UInt32}
    {lastReference : Wasm.Program}
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (persistent : flags &&& persistentFlag = persistentFlag)
    (kindInBounds :
      ¬(object.toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (kindRead : store.mem.read32
      (object + UInt32.ofNat headerKindOffset) = kind)
    (markerInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (markerRead : store.mem.read32
      (object + UInt32.ofNat headerAux0Offset) = marker)
    (kindNatural : kind = ObjectKind.natural.code)
    (markerPromoted : marker = promotedTagMarker)
    (checked : check ≠ 0)
    (returned : Q (.Return store [])) :
    Wasm.wp module
      (liveReleaseProgram persistentReleaseProgram lastReference) Q store
      (liveEntry object check flags) env := by
  apply wp_liveReleaseProgram_persistent_of_wp aux3InBounds aux3Read persistent
  exact wp_persistentReleaseProgram_promoted kindInBounds kindRead
    markerInBounds markerRead kindNatural markerPromoted checked returned

/-- Reusable entry theorem for every well-formed live heap object.  It
discharges the tagged/null/alignment gates and the raw-flags liveness check,
then hands the exact live-object frame and caller postcondition to a
branch-specific proof. -/
theorem wp_decrementOnceProgram_live
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags : UInt32}
    {persistent lastReference : Wasm.Program}
    (taggedClear : (1 : UInt32) &&& object = 0)
    (objectNonzero : object ≠ 0)
    (alignmentClear :
      UInt32.ofNat (target.heapAlignment - 1) &&& object = 0)
    (flagsInBounds :
      ¬(object.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (flagsRead : store.mem.read32
      (object + UInt32.ofNat headerFlagsOffset) = flags)
    (liveSet : liveFlag &&& flags = liveFlag)
    (liveBody : Wasm.wp module
      (liveReleaseProgram persistent lastReference) (TerminalPost Q) store
      (liveEntry object check flags) env) :
    Wasm.wp module (decrementOnceProgram persistent lastReference) Q store
      (decrementEntry object check) env := by
  have entryObject (values : List Wasm.Value) :
      ({ decrementEntry object check with values } : Wasm.Locals).get
        objectIndex = some (.i32 object) := by rfl
  have addressSet (values : List Wasm.Value) :
      ({ decrementEntry object check with
          values := .i32 object :: values } : Wasm.Locals).set?
            addressIndex (.i32 object) =
        some { liveEntry object check 0 with
          values := .i32 object :: values } := by rfl
  have entryValues : (decrementEntry object check).values = [] := by rfl
  have zeroFlagsAddressBare :
      ({ params := (liveEntry object check 0).params
         locals := (liveEntry object check 0).locals } : Wasm.Locals).get
        addressIndex = some (.i32 object) := by rfl
  have flagsSet (values : List Wasm.Value) :
      ({ liveEntry object check 0 with
          values := .i32 flags :: values } : Wasm.Locals).set?
            flagsIndex (.i32 flags) =
        some { liveEntry object check flags with
          values := .i32 flags :: values } := by rfl
  have liveFlagsBare :
      ({ params := (liveEntry object check flags).params
         locals := (liveEntry object check flags).locals } : Wasm.Locals).get
        flagsIndex = some (.i32 flags) := by rfl
  have flagsInBounds' :
      ¬(object.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using flagsInBounds
  unfold decrementOnceProgram
  simp only [Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons,
    Wasm.wp_and_cons]
  rw [taggedClear]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  rw [if_neg objectNonzero]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [alignmentClear]
  simp only [Wasm.wp_eq_cons, if_true]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  unfold alignedReleaseProgram
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons, Wasm.wp_add_cons,
    UInt32.zero_add, Wasm.wp_localSet_cons, addressSet, entryValues,
    zeroFlagsAddressBare, Wasm.wp_load32_cons]
  rw [if_neg flagsInBounds', flagsRead]
  simp only [flagsSet]
  simp only [liveFlagsBare, Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [liveSet]
  simp only [Wasm.wp_eq_cons, if_true]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  apply Wasm.wp.conseq _ liveBody
  intro continuation terminal
  cases continuation <;> simp_all [TerminalPost]

/-- Terminal-return specialization of the common live-entry theorem.  Most
semantic refinements expose an exact final store first and then discharge the
caller's postcondition at that result. -/
theorem wp_decrementOnceProgram_live_return
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {resultStore : Wasm.Store host} {results : List Wasm.Value}
    {object check flags : UInt32}
    {persistent lastReference : Wasm.Program}
    (taggedClear : (1 : UInt32) &&& object = 0)
    (objectNonzero : object ≠ 0)
    (alignmentClear :
      UInt32.ofNat (target.heapAlignment - 1) &&& object = 0)
    (flagsInBounds :
      ¬(object.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (flagsRead : store.mem.read32
      (object + UInt32.ofNat headerFlagsOffset) = flags)
    (liveSet : liveFlag &&& flags = liveFlag)
    (liveBody : Wasm.wp module
      (liveReleaseProgram persistent lastReference)
      (fun continuation => continuation = .Return resultStore results) store
      (liveEntry object check flags) env)
    (returned : Q (.Return resultStore results)) :
    Wasm.wp module (decrementOnceProgram persistent lastReference) Q store
      (decrementEntry object check) env := by
  apply wp_decrementOnceProgram_live taggedClear objectNonzero alignmentClear
    flagsInBounds flagsRead liveSet
  apply Wasm.wp.conseq _ liveBody
  intro continuation terminal
  subst continuation
  simpa [TerminalPost] using returned

/-- Complete function-entry execution for a represented persistent allocation.
It is an exact no-op on the resident memory and returns normally. -/
theorem wp_decrementOnceProgram_persistent
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor kind marker : UInt32}
    {lastReference : Wasm.Program}
    (taggedClear : (1 : UInt32) &&& object = 0)
    (objectNonzero : object ≠ 0)
    (alignmentClear :
      UInt32.ofNat (target.heapAlignment - 1) &&& object = 0)
    (flagsInBounds :
      ¬(object.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (flagsRead : store.mem.read32
      (object + UInt32.ofNat headerFlagsOffset) = flags)
    (liveSet : liveFlag &&& flags = liveFlag)
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (persistent : flags &&& persistentFlag = persistentFlag)
    (kindInBounds :
      ¬(object.toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (kindRead : store.mem.read32
      (object + UInt32.ofNat headerKindOffset) = kind)
    (markerInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (markerRead : store.mem.read32
      (object + UInt32.ofNat headerAux0Offset) = marker)
    (notPromoted :
      kind ≠ ObjectKind.natural.code ∨ marker ≠ promotedTagMarker)
    (returned : Q (.Return store [])) :
    Wasm.wp module
      (decrementOnceProgram persistentReleaseProgram lastReference) Q store
      (decrementEntry object check) env := by
  apply wp_decrementOnceProgram_live_return taggedClear objectNonzero
    alignmentClear flagsInBounds flagsRead liveSet _ returned
  apply wp_liveReleaseProgram_persistent aux3InBounds aux3Read persistent
    kindInBounds kindRead markerInBounds markerRead notPromoted
  rfl

/-- Complete checked public entry for the heap representation of a promoted
tagged Natural.  The common live-header admission reaches the distinguished
persistent arm, whose checked gate returns without a write. -/
theorem wp_decrementOnceProgram_promoted
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor kind marker : UInt32}
    {lastReference : Wasm.Program}
    (taggedClear : (1 : UInt32) &&& object = 0)
    (objectNonzero : object ≠ 0)
    (alignmentClear :
      UInt32.ofNat (target.heapAlignment - 1) &&& object = 0)
    (flagsInBounds :
      ¬(object.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (flagsRead : store.mem.read32
      (object + UInt32.ofNat headerFlagsOffset) = flags)
    (liveSet : liveFlag &&& flags = liveFlag)
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (persistent : flags &&& persistentFlag = persistentFlag)
    (kindInBounds :
      ¬(object.toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (kindRead : store.mem.read32
      (object + UInt32.ofNat headerKindOffset) = kind)
    (markerInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (markerRead : store.mem.read32
      (object + UInt32.ofNat headerAux0Offset) = marker)
    (kindNatural : kind = ObjectKind.natural.code)
    (markerPromoted : marker = promotedTagMarker)
    (checked : check ≠ 0)
    (returned : Q (.Return store [])) :
    Wasm.wp module
      (decrementOnceProgram persistentReleaseProgram lastReference) Q store
      (decrementEntry object check) env := by
  apply wp_decrementOnceProgram_live_return taggedClear objectNonzero
    alignmentClear flagsInBounds flagsRead liveSet _ returned
  apply wp_liveReleaseProgram_promoted aux3InBounds aux3Read persistent
    kindInBounds kindRead markerInBounds markerRead kindNatural markerPromoted
    checked
  rfl

/-- A tagged immediate reaches the public helper's checked no-op gate before
any address arithmetic or memory access. -/
theorem wp_decrementOnceProgram_tagged
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check : UInt32} {persistent lastReference : Wasm.Program}
    (tagged : (1 : UInt32) &&& object ≠ 0)
    (terminal :
      if check ≠ 0 then Q (.Return store [])
      else Q (.Trap store "unreachable")) :
    Wasm.wp module (decrementOnceProgram persistent lastReference) Q store
      (decrementEntry object check) env := by
  have entryObject (values : List Wasm.Value) :
      ({ decrementEntry object check with values } : Wasm.Locals).get
        objectIndex = some (.i32 object) := by rfl
  have entryCheck (values : List Wasm.Value) :
      ({ decrementEntry object check with values } : Wasm.Locals).get
        checkIndex = some (.i32 check) := by rfl
  have entryValues : (decrementEntry object check).values = [] := by rfl
  unfold decrementOnceProgram
  simp only [Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons,
    Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos tagged]
  unfold checkedNoopProgram
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, entryCheck]
  by_cases checked : check ≠ 0
  · apply Wasm.wp_iff_cons rfl
    rw [if_pos checked]
    simpa only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_ret_cons, entryValues, if_pos checked] using terminal
  · apply Wasm.wp_iff_cons rfl
    rw [if_neg checked]
    simpa only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_unreachable_cons, if_neg checked] using terminal

/-- The erased physical zero sentinel uses the same checked no-op gate, after
the tagged test has rejected it.  It likewise performs no memory access. -/
theorem wp_decrementOnceProgram_sentinel
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {check : UInt32} {persistent lastReference : Wasm.Program}
    (terminal :
      if check ≠ 0 then Q (.Return store [])
      else Q (.Trap store "unreachable")) :
    Wasm.wp module (decrementOnceProgram persistent lastReference) Q store
      (decrementEntry 0 check) env := by
  have entryObject (values : List Wasm.Value) :
      ({ decrementEntry 0 check with values } : Wasm.Locals).get
        objectIndex = some (.i32 0) := by rfl
  have entryCheck (values : List Wasm.Value) :
      ({ decrementEntry 0 check with values } : Wasm.Locals).get
        checkIndex = some (.i32 check) := by rfl
  have entryValues : (decrementEntry 0 check).values = [] := by rfl
  unfold decrementOnceProgram
  simp only [Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons,
    Wasm.wp_and_cons]
  rw [show (1 : UInt32) &&& 0 = 0 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    if_true]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  unfold checkedNoopProgram
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, entryCheck]
  by_cases checked : check ≠ 0
  · apply Wasm.wp_iff_cons rfl
    rw [if_pos checked]
    simpa only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_ret_cons, entryValues, if_pos checked] using terminal
  · apply Wasm.wp_iff_cons rfl
    rw [if_neg checked]
    simpa only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_unreachable_cons, if_neg checked] using terminal

/-- Installed checked decrement of the physical erased sentinel is an exact
no-op.  This is the non-heap child case used by ownership folds. -/
theorem DecrementOnceInstallation.terminatesWith_checkedSentinel
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {store : Wasm.Store host}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (tail : List Wasm.Value) :
    Wasm.TerminatesWith env module installation.index store
      ([.i32 1, .i32 0] ++ tail)
      (fun final values => final = store ∧ values = tail) := by
  apply installation.terminatesWith_of_decrementOnceProgram_return_wp 0 1 tail
  intro lastTarget
  apply wp_decrementOnceProgram_sentinel
  simp

/-- Installed checked decrement of a low-bit tagged word is likewise an
exact no-op, before any resident memory access. -/
theorem DecrementOnceInstallation.terminatesWith_checkedTagged
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {store : Wasm.Store host} {object : UInt32}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (tagged : (1 : UInt32) &&& object ≠ 0)
    (tail : List Wasm.Value) :
    Wasm.TerminatesWith env module installation.index store
      ([.i32 1, .i32 object] ++ tail)
      (fun final values => final = store ∧ values = tail) := by
  apply installation.terminatesWith_of_decrementOnceProgram_return_wp
    object 1 tail
  intro lastTarget
  apply wp_decrementOnceProgram_tagged tagged
  simp

/-- A nonzero untagged but misaligned word traps at admission, before W7 loads
the flags lane. -/
theorem wp_decrementOnceProgram_misaligned
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check : UInt32} {persistent lastReference : Wasm.Program}
    (taggedClear : (1 : UInt32) &&& object = 0)
    (objectNonzero : object ≠ 0)
    (misaligned :
      UInt32.ofNat (target.heapAlignment - 1) &&& object ≠ 0)
    (trapped : Q (.Trap store "unreachable")) :
    Wasm.wp module (decrementOnceProgram persistent lastReference) Q store
      (decrementEntry object check) env := by
  have entryObject (values : List Wasm.Value) :
      ({ decrementEntry object check with values } : Wasm.Locals).get
        objectIndex = some (.i32 object) := by rfl
  unfold decrementOnceProgram
  simp only [Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons,
    Wasm.wp_and_cons]
  rw [taggedClear]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  rw [if_neg objectNonzero]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons, Wasm.wp_and_cons]
  simp only [Wasm.wp_eq_cons]
  rw [if_neg misaligned]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simpa only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_unreachable_cons] using trapped

/-- A well-addressed but nonlive header traps at the liveness gate after the
single flags load.  No terminal-header probe or ownership branch is entered. -/
theorem wp_decrementOnceProgram_notLive
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags : UInt32}
    {persistent lastReference : Wasm.Program}
    (taggedClear : (1 : UInt32) &&& object = 0)
    (objectNonzero : object ≠ 0)
    (alignmentClear :
      UInt32.ofNat (target.heapAlignment - 1) &&& object = 0)
    (flagsInBounds :
      ¬(object.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (flagsRead : store.mem.read32
      (object + UInt32.ofNat headerFlagsOffset) = flags)
    (notLive : liveFlag &&& flags ≠ liveFlag)
    (trapped : Q (.Trap store "unreachable")) :
    Wasm.wp module (decrementOnceProgram persistent lastReference) Q store
      (decrementEntry object check) env := by
  have entryObject (values : List Wasm.Value) :
      ({ decrementEntry object check with values } : Wasm.Locals).get
        objectIndex = some (.i32 object) := by rfl
  have addressSet (values : List Wasm.Value) :
      ({ decrementEntry object check with
          values := .i32 object :: values } : Wasm.Locals).set?
            addressIndex (.i32 object) =
        some { liveEntry object check 0 with
          values := .i32 object :: values } := by rfl
  have entryValues : (decrementEntry object check).values = [] := by rfl
  have zeroFlagsAddressBare :
      ({ params := (liveEntry object check 0).params
         locals := (liveEntry object check 0).locals } : Wasm.Locals).get
        addressIndex = some (.i32 object) := by rfl
  have flagsSet (values : List Wasm.Value) :
      ({ liveEntry object check 0 with
          values := .i32 flags :: values } : Wasm.Locals).set?
            flagsIndex (.i32 flags) =
        some { liveEntry object check flags with
          values := .i32 flags :: values } := by rfl
  have liveFlagsBare :
      ({ params := (liveEntry object check flags).params
         locals := (liveEntry object check flags).locals } : Wasm.Locals).get
        flagsIndex = some (.i32 flags) := by rfl
  have flagsInBounds' :
      ¬(object.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
        store.mem.pages * 65536) := by
    simpa [wasmPageBytes] using flagsInBounds
  unfold decrementOnceProgram
  simp only [Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons,
    Wasm.wp_and_cons]
  rw [taggedClear]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  rw [if_neg objectNonzero]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [alignmentClear]
  simp only [Wasm.wp_eq_cons, if_true]
  apply Wasm.wp_iff_cons rfl
  rw [if_pos (by decide : (1 : UInt32) ≠ 0)]
  unfold alignedReleaseProgram
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, entryObject, Wasm.wp_const_cons, Wasm.wp_add_cons,
    UInt32.zero_add, Wasm.wp_localSet_cons, addressSet, entryValues,
    zeroFlagsAddressBare, Wasm.wp_load32_cons]
  rw [if_neg flagsInBounds', flagsRead]
  simp only [flagsSet, liveFlagsBare, Wasm.wp_const_cons, Wasm.wp_and_cons,
    Wasm.wp_eq_cons]
  rw [if_neg notLive]
  apply Wasm.wp_iff_cons rfl
  rw [if_neg (by decide : ¬(0 : UInt32) ≠ 0)]
  simpa only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_unreachable_cons] using trapped

/-- The complete public `fir_dec_once` hot path reaches the same exact
single-store result.  This includes the tagged/null/alignment gates, raw flags
load, and liveness test that precede the live-arm theorem above. -/
theorem wp_decrementOnceProgram_aboveOne
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount : UInt32}
    {persistent lastReference : Wasm.Program}
    (taggedClear : (1 : UInt32) &&& object = 0)
    (objectNonzero : object ≠ 0)
    (alignmentClear :
      UInt32.ofNat (target.heapAlignment - 1) &&& object = 0)
    (flagsInBounds :
      ¬(object.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (flagsRead : store.mem.read32
      (object + UInt32.ofNat headerFlagsOffset) = flags)
    (liveSet : liveFlag &&& flags = liveFlag)
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (ordinary : flags &&& persistentFlag ≠ persistentFlag)
    (refCountInBounds :
      ¬(object.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (refCountRead : store.mem.read32
      (object + UInt32.ofNat headerRefCountOffset) = refCount)
    (nonzero : refCount ≠ 0)
    (oneLt : (1 : UInt32) < refCount)
    (notFrozen : ¬(stickyRefCountThresholdU32 < refCount))
    (returned : Q (.Return
      (ResidentMemoryRel.write32Store store
        (object + UInt32.ofNat headerRefCountOffset) (refCount - 1)) [])) :
    Wasm.wp module (decrementOnceProgram persistent lastReference) Q store
      (decrementEntry object check) env := by
  apply wp_decrementOnceProgram_live_return taggedClear objectNonzero
    alignmentClear flagsInBounds flagsRead liveSet _ returned
  apply wp_liveReleaseProgram_aboveOne aux3InBounds aux3Read ordinary
    refCountInBounds refCountRead nonzero oneLt notFrozen
  rfl

/-- Complete entry-to-return execution for a sticky-frozen live object
(`refCount > 2^31 - 1`): the resident release helper leaves linear memory
unchanged and returns normally without releasing the object. -/
theorem wp_decrementOnceProgram_frozen
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount : UInt32}
    {persistent lastReference : Wasm.Program}
    (taggedClear : (1 : UInt32) &&& object = 0)
    (objectNonzero : object ≠ 0)
    (alignmentClear :
      UInt32.ofNat (target.heapAlignment - 1) &&& object = 0)
    (flagsInBounds :
      ¬(object.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (flagsRead : store.mem.read32
      (object + UInt32.ofNat headerFlagsOffset) = flags)
    (liveSet : liveFlag &&& flags = liveFlag)
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (ordinary : flags &&& persistentFlag ≠ persistentFlag)
    (refCountInBounds :
      ¬(object.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (refCountRead : store.mem.read32
      (object + UInt32.ofNat headerRefCountOffset) = refCount)
    (frozen : stickyRefCountThresholdU32 < refCount)
    (returned : Q (.Return store [])) :
    Wasm.wp module (decrementOnceProgram persistent lastReference) Q store
      (decrementEntry object check) env := by
  apply wp_decrementOnceProgram_live_return taggedClear objectNonzero
    alignmentClear flagsInBounds flagsRead liveSet _ returned
  apply wp_liveReleaseProgram_frozen aux3InBounds aux3Read ordinary
    refCountInBounds refCountRead frozen
  rfl

/-- Complete entry-to-trap execution for an ordinary live object whose
physical reference count is already zero.  The helper detects the malformed
ownership state before entering the last-reference body. -/
theorem wp_decrementOnceProgram_underflow
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount : UInt32}
    {persistent lastReference : Wasm.Program}
    (taggedClear : (1 : UInt32) &&& object = 0)
    (objectNonzero : object ≠ 0)
    (alignmentClear :
      UInt32.ofNat (target.heapAlignment - 1) &&& object = 0)
    (flagsInBounds :
      ¬(object.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (flagsRead : store.mem.read32
      (object + UInt32.ofNat headerFlagsOffset) = flags)
    (liveSet : liveFlag &&& flags = liveFlag)
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (ordinary : flags &&& persistentFlag ≠ persistentFlag)
    (refCountInBounds :
      ¬(object.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (refCountRead : store.mem.read32
      (object + UInt32.ofNat headerRefCountOffset) = refCount)
    (zero : refCount = 0)
    (trapped : Q (.Trap store "unreachable")) :
    Wasm.wp module (decrementOnceProgram persistent lastReference) Q store
      (decrementEntry object check) env := by
  apply wp_decrementOnceProgram_live taggedClear objectNonzero alignmentClear
    flagsInBounds flagsRead liveSet
  apply wp_liveReleaseProgram_underflow aux3InBounds aux3Read ordinary
    refCountInBounds refCountRead zero
  simpa [TerminalPost] using trapped

/-- Complete entry theorem for the ordinary last-reference branch.  All
public admission and common-header checks are factored away; the remaining
obligation is the exact last-reference program from the counted frame. -/
theorem wp_decrementOnceProgram_lastReference
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host}
    {object check flags descriptor refCount : UInt32}
    {persistent lastReference : Wasm.Program}
    (taggedClear : (1 : UInt32) &&& object = 0)
    (objectNonzero : object ≠ 0)
    (alignmentClear :
      UInt32.ofNat (target.heapAlignment - 1) &&& object = 0)
    (flagsInBounds :
      ¬(object.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (flagsRead : store.mem.read32
      (object + UInt32.ofNat headerFlagsOffset) = flags)
    (liveSet : liveFlag &&& flags = liveFlag)
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (ordinary : flags &&& persistentFlag ≠ persistentFlag)
    (refCountInBounds :
      ¬(object.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (refCountRead : store.mem.read32
      (object + UInt32.ofNat headerRefCountOffset) = refCount)
    (one : refCount = 1)
    (lastBody : Wasm.wp module lastReference (TerminalPost Q) store
      (countedLocals object check flags descriptor refCount) env) :
    Wasm.wp module (decrementOnceProgram persistent lastReference) Q store
      (decrementEntry object check) env := by
  apply wp_decrementOnceProgram_live taggedClear objectNonzero alignmentClear
    flagsInBounds flagsRead liveSet
  apply wp_liveReleaseProgram_lastReference aux3InBounds aux3Read ordinary
    refCountInBounds refCountRead one
  apply Wasm.wp.conseq _ lastBody
  intro continuation terminal
  cases continuation <;> simp_all [TerminalPost]

/-- Branch-independent composition of public decrement admission, the
count-one prefix, metadata loads, and the header-release call.  Recursive
representation proofs start only at the fully populated owned frame. -/
theorem wp_decrementOnceProgram_owned
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store releasedStore : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {releaseHeaderIndex : Nat} {owned : Wasm.Program}
    (taggedClear : (1 : UInt32) &&& object = 0)
    (objectNonzero : object ≠ 0)
    (alignmentClear :
      UInt32.ofNat (target.heapAlignment - 1) &&& object = 0)
    (flagsInBounds :
      ¬(object.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (flagsRead : store.mem.read32
      (object + UInt32.ofNat headerFlagsOffset) = flags)
    (liveSet : liveFlag &&& flags = liveFlag)
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (ordinary : flags &&& persistentFlag ≠ persistentFlag)
    (refCountInBounds :
      ¬(object.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (refCountRead : store.mem.read32
      (object + UInt32.ofNat headerRefCountOffset) = refCount)
    (one : refCount = 1)
    (kindInBounds :
      ¬(object.toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (kindRead : store.mem.read32
      (object + UInt32.ofNat headerKindOffset) = kind)
    (markerInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (markerRead : store.mem.read32
      (object + UInt32.ofNat headerAux0Offset) = marker)
    (countInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (countRead : store.mem.read32
      (object + UInt32.ofNat headerAux1Offset) = count)
    (captureInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (captureRead : store.mem.read32
      (object + UInt32.ofNat headerAux2Offset) = captureCount)
    (releaseRun : Wasm.TerminatesWith env module releaseHeaderIndex store
      [.i32 object]
      (fun final values => final = releasedStore ∧ values = []))
    (ownedBody : Wasm.wp module owned (TerminalPost Q) releasedStore
      (ownedEntry object check flags descriptor refCount kind marker count
        captureCount) env) :
    Wasm.wp module
      (decrementOnceProgram persistentReleaseProgram
        (lastReferenceProgram releaseHeaderIndex owned))
      Q store (decrementEntry object check) env := by
  apply wp_decrementOnceProgram_lastReference taggedClear objectNonzero
    alignmentClear flagsInBounds flagsRead liveSet aux3InBounds aux3Read ordinary
    refCountInBounds refCountRead one
  exact wp_lastReferenceProgram kindInBounds kindRead markerInBounds markerRead
    countInBounds countRead captureInBounds captureRead releaseRun ownedBody

/-- Full `fir_dec_once` control flow for a nonrecursive count-one allocation.
The only call is the already-proved header release; none of the three
recursive object-kind bodies is entered. -/
theorem wp_decrementOnceProgram_leaf
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store releasedStore : Wasm.Store host}
    {object check flags descriptor refCount kind marker count
      captureCount : UInt32}
    {releaseHeaderIndex : Nat}
    {constructorBody closureBody opaqueBody : Wasm.Program}
    (taggedClear : (1 : UInt32) &&& object = 0)
    (objectNonzero : object ≠ 0)
    (alignmentClear :
      UInt32.ofNat (target.heapAlignment - 1) &&& object = 0)
    (flagsInBounds :
      ¬(object.toNat + (UInt32.ofNat headerFlagsOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (flagsRead : store.mem.read32
      (object + UInt32.ofNat headerFlagsOffset) = flags)
    (liveSet : liveFlag &&& flags = liveFlag)
    (aux3InBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (aux3Read : store.mem.read32
      (object + UInt32.ofNat headerAux3Offset) = descriptor)
    (ordinary : flags &&& persistentFlag ≠ persistentFlag)
    (refCountInBounds :
      ¬(object.toNat + (UInt32.ofNat headerRefCountOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (refCountRead : store.mem.read32
      (object + UInt32.ofNat headerRefCountOffset) = refCount)
    (one : refCount = 1)
    (kindInBounds :
      ¬(object.toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (kindRead : store.mem.read32
      (object + UInt32.ofNat headerKindOffset) = kind)
    (markerInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (markerRead : store.mem.read32
      (object + UInt32.ofNat headerAux0Offset) = marker)
    (countInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (countRead : store.mem.read32
      (object + UInt32.ofNat headerAux1Offset) = count)
    (captureInBounds :
      ¬(object.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 >
        store.mem.pages * wasmPageBytes))
    (captureRead : store.mem.read32
      (object + UInt32.ofNat headerAux2Offset) = captureCount)
    (releaseRun : Wasm.TerminatesWith env module releaseHeaderIndex store
      [.i32 object]
      (fun final values => final = releasedStore ∧ values = []))
    (notConstructor : kind ≠ ObjectKind.constructor.code)
    (notClosure : kind ≠ ObjectKind.closure.code)
    (notOpaque : kind ≠ ObjectKind.opaque.code)
    (returned : Q (.Return releasedStore [])) :
    Wasm.wp module
      (decrementOnceProgram persistentReleaseProgram
        (lastReferenceProgram releaseHeaderIndex
          (ownedReleaseProgram constructorBody closureBody opaqueBody)))
      Q store (decrementEntry object check) env := by
  apply wp_decrementOnceProgram_owned taggedClear objectNonzero
    alignmentClear flagsInBounds flagsRead liveSet aux3InBounds aux3Read ordinary
    refCountInBounds refCountRead one kindInBounds kindRead markerInBounds
    markerRead countInBounds countRead captureInBounds captureRead releaseRun
  apply wp_ownedReleaseProgram_leaf notConstructor notClosure notOpaque
  simpa [TerminalPost] using returned

/-- Adjacent checked W6 word stores refine the corresponding Talos stores.
Unlike the allocator specialization, this statement carries no global or
frontier premise and is therefore suitable for nonallocating helpers. -/
theorem writeUInt32sMemoryRel
    {heap : MemoryState} {memory : Wasm.Mem}
    (related : ResidentMemoryRel heap memory)
    {address : Nat} {values : List UInt32} {result : LinearMemory}
    (inBounds : address + 4 * values.length ≤ heap.memory.size)
    (written : heap.memory.writeUInt32s address values = .ok result) :
    ResidentMemoryRel { heap with memory := result }
      (ResidentMemoryRel.writeUInt32sMemory memory
        (UInt32.ofNat address) values) := by
  induction values generalizing heap memory address result with
  | nil =>
      simp [LinearMemory.writeUInt32s] at written
      subst result
      simpa [ResidentMemoryRel.writeUInt32sMemory] using related
  | cons value rest ih =>
      simp only [List.length_cons] at inBounds
      have headInBounds : address + 3 < heap.memory.size := by omega
      obtain ⟨middle, headWrite, middleSize, _, _, _, _, _⟩ :=
        LinearMemory.writeUInt32_spec heap.memory address value headInBounds
      unfold LinearMemory.writeUInt32s at written
      rw [headWrite] at written
      have middleRelated := related.writeUInt32 headInBounds headWrite
      have tailInBounds : address + 4 + 4 * rest.length ≤ middle.size := by
        omega
      have tailRelated := ih middleRelated tailInBounds written
      simpa [ResidentMemoryRel.writeUInt32sMemory, UInt32.ofNat_add] using
        tailRelated

/-- Transport one exact common-header lane to Talos memory.  The complete
header bound supplies both the concrete checked read and the Wasm load bound;
the exact-words premise preserves raw flags rather than re-encoding them. -/
theorem residentHeaderWord
    {heap : MemoryState} {memory : Wasm.Mem} {address : Word32}
    {header : Header} {index : Nat} {word : UInt32}
    (related : ResidentMemoryRel heap memory)
    (exact : Header.ExactWords heap.memory address header)
    (headerInBounds : address.value + headerBytes ≤ heap.memory.size)
    (wordAt : header.words[index]? = some word) :
    ¬((UInt32.ofNat address.value).toNat +
        (UInt32.ofNat (4 * index)).toNat + 4 >
      memory.pages * wasmPageBytes) ∧
    memory.read32
        (UInt32.ofNat address.value + UInt32.ofNat (4 * index)) = word := by
  have indexLt := (List.getElem?_eq_some_iff.mp wordAt).1
  have indexBound : 4 * index + 4 ≤ headerBytes := by
    simp [Header.words] at indexLt
    simp [headerBytes]
    omega
  have concreteInBounds :
      address.value + 4 * index + 3 < heap.memory.size := by
    omega
  have transported := related.readUInt32_eq_read32 concreteInBounds
  have concreteRead := exact.wordAt index word wordAt
  have addressToNat : (UInt32.ofNat address.value).toNat = address.value :=
    UInt32.toNat_ofNat_of_lt' (by
      simpa [wordModulus] using address.isLt)
  have offsetLt : 4 * index < UInt32.size := by
    simp [headerBytes, UInt32.size] at indexBound ⊢
    omega
  have offsetToNat : (UInt32.ofNat (4 * index)).toNat = 4 * index :=
    UInt32.toNat_ofNat_of_lt' offsetLt
  have sizeEq : heap.memory.size = memory.pages * wasmPageBytes :=
    related.size_eq
  constructor
  · rw [addressToNat, offsetToNat, ← sizeEq]
    omega
  · rw [← UInt32.ofNat_add]
    rw [concreteRead] at transported
    simpa using transported.symm

/-- A represented live heap header supplies every common resident-release
entry fact.  No ownership branch choice is made here. -/
theorem LiveHeaderResidentFacts.ofRelations
    {state : MemoryState} {memory : Wasm.Mem} {address : Word32}
    {header : Header}
    (related : ResidentMemoryRel state memory)
    (exact : Header.ExactWords state.memory address header)
    (headerInBounds : address.value + headerBytes ≤ state.memory.size)
    (heap : address.classify = .heap)
    (live : header.live = true) :
    LiveHeaderResidentFacts memory address header := by
  have kind := residentHeaderWord related exact headerInBounds
    (index := 0) (word := header.kind.code) (by simp [Header.words])
  have flags := residentHeaderWord related exact headerInBounds
    (index := 1) (word := header.flags) (by simp [Header.words])
  have refCount := residentHeaderWord related exact headerInBounds
    (index := 2) (word := header.refCount) (by simp [Header.words])
  have aux0 := residentHeaderWord related exact headerInBounds
    (index := 4) (word := header.aux0) (by simp [Header.words])
  have aux1 := residentHeaderWord related exact headerInBounds
    (index := 5) (word := header.aux1) (by simp [Header.words])
  have aux2 := residentHeaderWord related exact headerInBounds
    (index := 6) (word := header.aux2) (by simp [Header.words])
  have aux3 := residentHeaderWord related exact headerInBounds
    (index := 7) (word := header.aux3) (by simp [Header.words])
  have addressFits : address.value < UInt32.size := by
    simpa [UInt32.size, wordModulus] using address.isLt
  have addressNonzero : address.value ≠ 0 := by
    intro zero
    simp [Word32.classify, zero] at heap
  have objectNonzero : UInt32.ofNat address.value ≠ 0 := by
    intro zero
    have zeroNat := congrArg UInt32.toNat zero
    rw [UInt32.toNat_ofNat_of_lt' addressFits] at zeroNat
    simp at zeroNat
    exact addressNonzero zeroNat
  have addressAligned : address.value % target.heapAlignment = 0 := by
    unfold Word32.classify at heap
    split at heap <;> try contradiction
    split at heap <;> try contradiction
    split at heap <;> try contradiction
    assumption
  have objectLowBit : UInt32.ofNat address.value &&& 1 = 0 := by
    have aligned8 : address.value % 8 = 0 := by
      simpa [target] using addressAligned
    have even : address.value % 2 = 0 := by omega
    apply UInt32.toNat_inj.mp
    simpa [Nat.and_one_is_mod] using even
  have taggedClear : (1 : UInt32) &&& UInt32.ofNat address.value = 0 := by
    simpa [UInt32.and_comm] using objectLowBit
  have objectAligned : UInt32.ofNat address.value &&& 7 = 0 :=
    ResidentAllocator.alignedWord_of_mod8 addressFits (by
      simpa [target] using addressAligned)
  have alignmentClear :
      UInt32.ofNat (target.heapAlignment - 1) &&&
          UInt32.ofNat address.value = 0 := by
    simpa [target, UInt32.and_comm] using objectAligned
  have liveSet : liveFlag &&& header.flags = liveFlag := by
    have trueCase : (2 : UInt32) &&& 3 = 2 := by decide
    cases persistent : header.persistent
    · simp [Header.flags, live, liveFlag, persistent]
    · simpa [Header.flags, live, liveFlag, persistent] using trueCase
  exact {
    taggedClear
    objectNonzero
    alignmentClear
    flagsInBounds := flags.1
    flagsRead := flags.2
    liveSet
    kindInBounds := kind.1
    kindRead := kind.2
    refCountInBounds := refCount.1
    refCountRead := refCount.2
    aux0InBounds := aux0.1
    aux0Read := aux0.2
    aux1InBounds := aux1.1
    aux1Read := aux1.2
    aux2InBounds := aux2.1
    aux2Read := aux2.2
    aux3InBounds := aux3.1
    aux3Read := aux3.2 }

/-- Installed checked release of a promoted tagged Natural is an exact no-op
once its raw common header is admitted.  Unlike semantic heap locations,
promoted tags live only in the witness promotion map, so this theorem states
their canonical-header requirement explicitly. -/
theorem LiveHeapRel.terminatesWith_installedDecrementPromoted
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime : Fir.LeanIR.Impure.RuntimeState}
    {payload : UInt64} {address : Word32}
    (installation : DecrementOnceInstallation sourceModule module
      witness.closureDescriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (promotedFound : witness.promotedTags.Contains payload address)
    (canonical : CanonicalLiveHeaderRel state address)
    (tail : List Wasm.Value) :
    Wasm.TerminatesWith env module installation.index store
      ([.i32 1, .i32 (UInt32.ofNat address.value)] ++ tail)
      (fun final values => final = store ∧ values = tail) := by
  have promoted := related.promoted payload address promotedFound
  obtain ⟨header, headerRead, headerKind, headerPersistent, _refCount,
      marker, _extent, _payloadFits⟩ := promoted.header
  obtain ⟨heap, _rawRead, headerLive, headerMinimum, _headerAligned,
      headerExtent⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts state address header
      headerRead
  have headerInBounds : address.value + headerBytes ≤ state.memory.size := by
    omega
  have entry := LiveHeaderResidentFacts.ofRelations memoryRelated
    (canonical header headerRead) headerInBounds heap headerLive
  have physicalPersistent :
      header.flags &&& persistentFlag = persistentFlag := by
    simpa [Header.flags, headerPersistent, headerLive, persistentFlag] using
      (show (3 : UInt32) &&& 1 = 1 by decide)
  have physicalKind : header.kind.code = ObjectKind.natural.code := by
    rw [headerKind]
  apply installation.terminatesWith_of_decrementOnceProgram_return_wp
    (UInt32.ofNat address.value) 1 tail
  intro lastTarget
  apply wp_decrementOnceProgram_promoted entry.taggedClear entry.objectNonzero
    entry.alignmentClear entry.flagsInBounds entry.flagsRead entry.liveSet
    entry.aux3InBounds entry.aux3Read physicalPersistent entry.kindInBounds
    entry.kindRead entry.aux0InBounds entry.aux0Read physicalKind marker
    (by decide)
  rfl

/-- Uniform installed no-op theorem for both representations of a semantic
tagged Natural.  Immediate words use the low-bit gate; promoted words use the
canonical resident header supplied for the promotion map. -/
theorem LiveHeapRel.terminatesWith_installedDecrementTagged
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime : Fir.LeanIR.Impure.RuntimeState}
    {payload : UInt64} {word : Word32}
    (installation : DecrementOnceInstallation sourceModule module
      witness.closureDescriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (tagged : TaggedReferenceRel witness word payload)
    (canonicalPromoted : ∀ {payload address},
      witness.promotedTags.Contains payload address →
        CanonicalLiveHeaderRel state address)
    (tail : List Wasm.Value) :
    Wasm.TerminatesWith env module installation.index store
      ([.i32 1, .i32 (UInt32.ofNat word.value)] ++ tail)
      (fun final values => final = store ∧ values = tail) := by
  cases tagged with
  | immediate payload fits =>
      apply installation.terminatesWith_checkedTagged _ tail
      rw [UInt32.and_comm (1 : UInt32), ne_eq, ← UInt32.toNat_inj]
      simp [Word32.encodeImmediate]
  | promoted found =>
      exact
        FirTalos.Concrete.ResidentRelease.LiveHeapRel.terminatesWith_installedDecrementPromoted
          installation related memoryRelated found (canonicalPromoted found)
          tail

/-- A semantically nonrecursive cell has one of the four resident leaf header
kinds.  This packages the representation inversion needed by all leaf release
proofs, independently of target control flow. -/
theorem LiveCellRel.nonrecursiveHeaderKind
    {state : MemoryState} {witness : RefinementWitness}
    {address : Word32} {cell : Fir.LeanIR.Impure.HeapCell}
    (related : LiveCellRel state witness address cell)
    (leafCell : NonrecursiveCell cell)
    {header : Header}
    (headerRead : state.readLiveHeader address = .ok header) :
    header.kind = .boxed ∨ header.kind = .natural ∨
      header.kind = .string ∨ header.kind = .integer := by
  cases related with
  | constructor descriptor objectEq objectRelated relatedRead headerKind
        refCount persistent live =>
      rcases leafCell with ((boxedCell | naturalCell) | stringCell) | integerCell
      · obtain ⟨kind, scalar, boxedEq⟩ := boxedCell
        rw [objectEq] at boxedEq
        contradiction
      · obtain ⟨value, naturalEq⟩ := naturalCell
        rw [objectEq] at naturalEq
        contradiction
      · obtain ⟨value, stringEq⟩ := stringCell
        rw [objectEq] at stringEq
        contradiction
      · obtain ⟨value, integerEq⟩ := integerCell
        rw [objectEq] at integerEq
        contradiction
  | @boxed kind scalar actualHeader _ descriptor objectEq objectRelated refCount
        persistent live =>
      have headerEq : header = actualHeader :=
        Except.ok.inj (headerRead.symm.trans objectRelated.headerRead)
      subst header
      exact .inl objectRelated.headerKind
  | @natural value actualHeader _ descriptor objectEq objectRelated refCount
        persistent live =>
      have headerEq : header = actualHeader :=
        Except.ok.inj (headerRead.symm.trans objectRelated.headerRead)
      subst header
      exact .inr (.inl objectRelated.headerKind)
  | @integer value actualHeader _ descriptor objectEq objectRelated refCount
        persistent live =>
      have headerEq : header = actualHeader :=
        Except.ok.inj (headerRead.symm.trans objectRelated.headerRead)
      subst header
      exact .inr (.inr (.inr objectRelated.headerKind))
  | @string value actualHeader _ descriptor objectEq objectRelated refCount
        persistent live =>
      have headerEq : header = actualHeader :=
        Except.ok.inj (headerRead.symm.trans objectRelated.headerRead)
      subst header
      exact .inr (.inr (.inl objectRelated.headerKind))
  | @array elements capacity actualHeader _ descriptor objectEq objectRelated
        refCount persistent live =>
      rcases leafCell with ((boxedCell | naturalCell) | stringCell) | integerCell
      · obtain ⟨kind, scalar, boxedEq⟩ := boxedCell
        rw [objectEq] at boxedEq
        contradiction
      · obtain ⟨value, naturalEq⟩ := naturalCell
        rw [objectEq] at naturalEq
        contradiction
      · obtain ⟨value, stringEq⟩ := stringCell
        rw [objectEq] at stringEq
        contradiction
      · obtain ⟨value, integerEq⟩ := integerCell
        rw [objectEq] at integerEq
        contradiction
  | closure closureRelated =>
      obtain ⟨function, arity, captures, closureEq⟩ := closureRelated.objectEq
      rcases leafCell with ((boxedCell | naturalCell) | stringCell) | integerCell
      · obtain ⟨kind, scalar, boxedEq⟩ := boxedCell
        rw [closureEq] at boxedEq
        contradiction
      · obtain ⟨value, naturalEq⟩ := naturalCell
        rw [closureEq] at naturalEq
        contradiction
      · obtain ⟨value, stringEq⟩ := stringCell
        rw [closureEq] at stringEq
        contradiction
      · obtain ⟨value, integerEq⟩ := integerCell
        rw [closureEq] at integerEq
        contradiction

/-- Target-level discriminator facts obtained from the semantic leaf-kind
inversion. -/
theorem LiveCellRel.nonrecursiveHeaderCode
    {state : MemoryState} {witness : RefinementWitness}
    {address : Word32} {cell : Fir.LeanIR.Impure.HeapCell}
    (related : LiveCellRel state witness address cell)
    (leafCell : NonrecursiveCell cell)
    {header : Header}
    (headerRead : state.readLiveHeader address = .ok header) :
    header.kind.code ≠ ObjectKind.constructor.code ∧
      header.kind.code ≠ ObjectKind.closure.code ∧
      header.kind.code ≠ ObjectKind.opaque.code := by
  rcases FirTalos.Concrete.ResidentRelease.LiveCellRel.nonrecursiveHeaderKind
      related leafCell headerRead with
    kind | kind | kind | kind <;> simp [kind, ObjectKind.code]

/-- A logical common-header rewrite that changes only the reference-count
field has the same resident-memory effect as W7's single hot-path store. -/
theorem ResidentMemoryRel.writeHeaderRefCount
    {heap : MemoryState} {memory : Wasm.Mem}
    (related : ResidentMemoryRel heap memory)
    {address : Word32} {header : Header} {nextCount : UInt32}
    {result : LinearMemory}
    (exact : Header.ExactWords heap.memory address header)
    (headerInBounds : address.value + headerBytes ≤ heap.memory.size)
    (written : ({ header with refCount := nextCount } : Header).write
      heap.memory address = .ok result) :
    ResidentMemoryRel { heap with memory := result }
      (memory.write32
        (UInt32.ofNat address.value + UInt32.ofNat headerRefCountOffset)
        nextCount) := by
  have full := writeUInt32sMemoryRel related
    (values := ({ header with refCount := nextCount } : Header).words)
    (by simpa [Header.words, headerBytes] using headerInBounds)
    written
  have kind := residentHeaderWord related exact headerInBounds
    (index := 0) (word := header.kind.code) (by simp [Header.words])
  have flags := residentHeaderWord related exact headerInBounds
    (index := 1) (word := header.flags) (by simp [Header.words])
  have allocation := residentHeaderWord related exact headerInBounds
    (index := 3) (word := header.allocationBytes) (by simp [Header.words])
  have aux0 := residentHeaderWord related exact headerInBounds
    (index := 4) (word := header.aux0) (by simp [Header.words])
  have aux1 := residentHeaderWord related exact headerInBounds
    (index := 5) (word := header.aux1) (by simp [Header.words])
  have aux2 := residentHeaderWord related exact headerInBounds
    (index := 6) (word := header.aux2) (by simp [Header.words])
  have aux3 := residentHeaderWord related exact headerInBounds
    (index := 7) (word := header.aux3) (by simp [Header.words])
  have memoryEq :
      ResidentMemoryRel.writeUInt32sMemory memory
          (UInt32.ofNat address.value)
          ({ header with refCount := nextCount } : Header).words =
        memory.write32
          (UInt32.ofNat address.value + UInt32.ofNat headerRefCountOffset)
          nextCount := by
    have kindRead :
        memory.read32 (UInt32.ofNat address.value) = header.kind.code := by
      simpa using kind.2
    have flagsRead :
        memory.read32 (UInt32.ofNat address.value + 4) = header.flags := by
      simpa using flags.2
    simp only [Header.words, ResidentMemoryRel.writeUInt32sMemory,
      headerRefCountOffset]
    rw [← kindRead, ResidentMemoryRel.write32_read32_self]
    rw [show ({ header with refCount := nextCount } : Header).flags =
      header.flags by rfl]
    rw [← flagsRead, ResidentMemoryRel.write32_read32_self]
    have headerFits : address.value + headerBytes ≤ UInt32.size :=
      Nat.le_trans headerInBounds related.size_le
    have addressOffsetToNat (offset : Nat)
        (fits : address.value + offset < UInt32.size) :
        (UInt32.ofNat address.value + UInt32.ofNat offset).toNat =
          address.value + offset := by
      rw [← UInt32.ofNat_add, UInt32.toNat_ofNat_of_lt' fits]
    have readAfterRef (offset : Nat) (word : UInt32)
        (offsetMin : 12 ≤ offset) (offsetBound : offset + 4 ≤ headerBytes)
        (read : memory.read32
          (UInt32.ofNat address.value + UInt32.ofNat offset) = word) :
        (memory.write32
          (UInt32.ofNat address.value + UInt32.ofNat 8) nextCount).read32
            (UInt32.ofNat address.value + UInt32.ofNat offset) = word := by
      rw [ResidentMemoryRel.read32_write32_disjoint]
      · exact read
      · left
        rw [addressOffsetToNat 8 (by omega),
          addressOffsetToNat offset (by omega)]
        omega
    have allocationRead : memory.read32
        (UInt32.ofNat address.value + UInt32.ofNat 12) =
          header.allocationBytes := by
      simpa using allocation.2
    have aux0Read : memory.read32
        (UInt32.ofNat address.value + UInt32.ofNat 16) = header.aux0 := by
      simpa using aux0.2
    have aux1Read : memory.read32
        (UInt32.ofNat address.value + UInt32.ofNat 20) = header.aux1 := by
      simpa using aux1.2
    have aux2Read : memory.read32
        (UInt32.ofNat address.value + UInt32.ofNat 24) = header.aux2 := by
      simpa using aux2.2
    have aux3Read : memory.read32
        (UInt32.ofNat address.value + UInt32.ofNat 28) = header.aux3 := by
      simpa using aux3.2
    have step8 : (4 : UInt32) + 4 = UInt32.ofNat 8 := by decide
    have step12 : UInt32.ofNat 8 + 4 = UInt32.ofNat 12 := by decide
    have step16 : UInt32.ofNat 12 + 4 = UInt32.ofNat 16 := by decide
    have step20 : UInt32.ofNat 16 + 4 = UInt32.ofNat 20 := by decide
    have step24 : UInt32.ofNat 20 + 4 = UInt32.ofNat 24 := by decide
    have step28 : UInt32.ofNat 24 + 4 = UInt32.ofNat 28 := by decide
    rw [show UInt32.ofNat address.value + 4 + 4 =
      UInt32.ofNat address.value + UInt32.ofNat 8 by
        rw [UInt32.add_assoc, step8]]
    rw [show UInt32.ofNat address.value + UInt32.ofNat 8 + 4 =
      UInt32.ofNat address.value + UInt32.ofNat 12 by
        rw [UInt32.add_assoc, step12]]
    rw [← readAfterRef 12 header.allocationBytes (by decide) (by decide)
      allocationRead, ResidentMemoryRel.write32_read32_self]
    rw [show UInt32.ofNat address.value + UInt32.ofNat 12 + 4 =
      UInt32.ofNat address.value + UInt32.ofNat 16 by
        rw [UInt32.add_assoc, step16]]
    rw [← readAfterRef 16 header.aux0 (by decide) (by decide) aux0Read,
      ResidentMemoryRel.write32_read32_self]
    rw [show UInt32.ofNat address.value + UInt32.ofNat 16 + 4 =
      UInt32.ofNat address.value + UInt32.ofNat 20 by
        rw [UInt32.add_assoc, step20]]
    rw [← readAfterRef 20 header.aux1 (by decide) (by decide) aux1Read,
      ResidentMemoryRel.write32_read32_self]
    rw [show UInt32.ofNat address.value + UInt32.ofNat 20 + 4 =
      UInt32.ofNat address.value + UInt32.ofNat 24 by
        rw [UInt32.add_assoc, step24]]
    rw [← readAfterRef 24 header.aux2 (by decide) (by decide) aux2Read,
      ResidentMemoryRel.write32_read32_self]
    rw [show UInt32.ofNat address.value + UInt32.ofNat 24 + 4 =
      UInt32.ofNat address.value + UInt32.ofNat 28 by
        rw [UInt32.add_assoc, step28]]
    rw [← readAfterRef 28 header.aux3 (by decide) (by decide) aux3Read,
      ResidentMemoryRel.write32_read32_self]
  simpa [memoryEq] using full

/-- Skipping the retained allocation-size lane is extensionally equivalent to
rewriting the complete canonical released header.  Exactness of the old
header supplies the skipped word; the preceding three stores are disjoint
from that lane. -/
theorem releaseHeaderMemory_eq_writeUInt32sMemory
    {heap : MemoryState} {memory : Wasm.Mem} {address : Word32}
    {header : Header}
    (related : ResidentMemoryRel heap memory)
    (exact : Header.ExactWords heap.memory address header)
    (headerInBounds : address.value + headerBytes ≤ heap.memory.size) :
    releaseHeaderMemory memory (UInt32.ofNat address.value) =
      ResidentMemoryRel.writeUInt32sMemory memory
        (UInt32.ofNat address.value) header.forRelease.words := by
  let object := UInt32.ofNat address.value
  have allocation := residentHeaderWord related exact headerInBounds
    (index := 3) (word := header.allocationBytes) (by simp [Header.words])
  have allocationRead : memory.read32
      (object + UInt32.ofNat headerAllocationBytesOffset) =
        header.allocationBytes := by
    change memory.read32 (UInt32.ofNat address.value + 12) =
      header.allocationBytes
    simpa using allocation.2
  have headerFits : address.value + headerBytes ≤ UInt32.size :=
    Nat.le_trans headerInBounds related.size_le
  have addressOffsetToNat (offset : Nat)
      (fits : address.value + offset < UInt32.size) :
      (object + UInt32.ofNat offset).toNat = address.value + offset := by
    dsimp [object]
    rw [← UInt32.ofNat_add, UInt32.toNat_ofNat_of_lt' fits]
  have addressOffsetFits (offset : Nat) (bound : offset < headerBytes) :
      address.value + offset < UInt32.size := by
    omega
  let beforeAllocation :=
    ((memory.write32
        (object + UInt32.ofNat headerKindOffset) ObjectKind.freed.code).write32
        (object + UInt32.ofNat headerFlagsOffset) 0).write32
        (object + UInt32.ofNat headerRefCountOffset) 0
  have beforeAllocationRead : beforeAllocation.read32
      (object + UInt32.ofNat headerAllocationBytesOffset) =
        header.allocationBytes := by
    dsimp [beforeAllocation]
    rw [ResidentMemoryRel.read32_write32_disjoint]
    · rw [ResidentMemoryRel.read32_write32_disjoint]
      · rw [ResidentMemoryRel.read32_write32_disjoint]
        · exact allocationRead
        · left
          rw [addressOffsetToNat headerKindOffset
              (addressOffsetFits headerKindOffset (by decide)),
            addressOffsetToNat headerAllocationBytesOffset
              (addressOffsetFits headerAllocationBytesOffset (by decide))]
          simp [headerKindOffset, headerAllocationBytesOffset]
      · left
        rw [addressOffsetToNat headerFlagsOffset
            (addressOffsetFits headerFlagsOffset (by decide)),
          addressOffsetToNat headerAllocationBytesOffset
            (addressOffsetFits headerAllocationBytesOffset (by decide))]
        simp [headerFlagsOffset, headerAllocationBytesOffset]
    · left
      rw [addressOffsetToNat headerRefCountOffset
          (addressOffsetFits headerRefCountOffset (by decide)),
        addressOffsetToNat headerAllocationBytesOffset
          (addressOffsetFits headerAllocationBytesOffset (by decide))]
      simp [headerRefCountOffset, headerAllocationBytesOffset]
  have step8 : (4 : UInt32) + 4 = UInt32.ofNat 8 := by decide
  have step12 : UInt32.ofNat 8 + 4 = UInt32.ofNat 12 := by decide
  have step16 : UInt32.ofNat 12 + 4 = UInt32.ofNat 16 := by decide
  have step20 : UInt32.ofNat 16 + 4 = UInt32.ofNat 20 := by decide
  have step24 : UInt32.ofNat 20 + 4 = UInt32.ofNat 24 := by decide
  have step28 : UInt32.ofNat 24 + 4 = UInt32.ofNat 28 := by decide
  have beforeAllocationEq :
      ((memory.write32 (UInt32.ofNat address.value) ObjectKind.freed.code).write32
          (UInt32.ofNat address.value + 4) 0).write32
          (UInt32.ofNat address.value + UInt32.ofNat 8) 0 =
        beforeAllocation := by
    simp [beforeAllocation, object, headerKindOffset, headerFlagsOffset,
      headerRefCountOffset]
  let afterAllocation (current : Wasm.Mem) :=
    (((current.write32
      (object + UInt32.ofNat headerAux0Offset) 0).write32
      (object + UInt32.ofNat headerAux1Offset) 0).write32
      (object + UInt32.ofNat headerAux2Offset) 0).write32
      (object + UInt32.ofNat headerAux3Offset) 0
  have releaseShape :
      releaseHeaderMemory memory object = afterAllocation beforeAllocation := by
    rfl
  have fullShape :
      ResidentMemoryRel.writeUInt32sMemory memory object
          header.forRelease.words =
        afterAllocation (beforeAllocation.write32
          (object + UInt32.ofNat headerAllocationBytesOffset)
          header.allocationBytes) := by
    simp only [Header.words, Header.forRelease, Header.flags,
      Bool.false_eq_true, ↓reduceIte,
      ResidentMemoryRel.writeUInt32sMemory]
    rw [show object + 4 + 4 = object + UInt32.ofNat 8 by
      rw [UInt32.add_assoc, step8]]
    rw [show object + UInt32.ofNat 8 + 4 = object + UInt32.ofNat 12 by
      rw [UInt32.add_assoc, step12]]
    rw [show object + UInt32.ofNat 12 + 4 = object + UInt32.ofNat 16 by
      rw [UInt32.add_assoc, step16]]
    rw [show object + UInt32.ofNat 16 + 4 = object + UInt32.ofNat 20 by
      rw [UInt32.add_assoc, step20]]
    rw [show object + UInt32.ofNat 20 + 4 = object + UInt32.ofNat 24 by
      rw [UInt32.add_assoc, step24]]
    rw [show object + UInt32.ofNat 24 + 4 = object + UInt32.ofNat 28 by
      rw [UInt32.add_assoc, step28]]
    rw [show UInt32.ofNat 0 = 0 by decide]
    rw [beforeAllocationEq]
    rfl
  rw [releaseShape, fullShape, ← beforeAllocationRead,
    ResidentMemoryRel.write32_read32_self]

/-- W6's canonical released-header write and W7's seven resident stores
produce related memories. -/
theorem ResidentMemoryRel.releaseHeader
    {heap : MemoryState} {memory : Wasm.Mem}
    (related : ResidentMemoryRel heap memory)
    {address : Word32} {header : Header} {result : LinearMemory}
    (exact : Header.ExactWords heap.memory address header)
    (headerInBounds : address.value + headerBytes ≤ heap.memory.size)
    (written : header.forRelease.write heap.memory address = .ok result) :
    ResidentMemoryRel { heap with memory := result }
      (releaseHeaderMemory memory (UInt32.ofNat address.value)) := by
  have full := writeUInt32sMemoryRel related
    (values := header.forRelease.words)
    (by simpa [Header.words, headerBytes] using headerInBounds)
    written
  rw [releaseHeaderMemory_eq_writeUInt32sMemory related exact headerInBounds]
  exact full

/-- The resident header helper implements W6's canonical release transition.
The resulting concrete allocation is a proved dead cell, its memory remains
related to the exact seven-store target state, and the target body returns
normally with no values. -/
theorem LiveCellRel.releaseHeaderProgram_refines
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {address : Word32} {cell : Fir.LeanIR.Impure.HeapCell}
    (cellRelated : LiveCellRel state witness address cell)
    (valid : state.FrontierInvariant)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (exactHeader : CanonicalLiveHeaderRel state address) :
    ∃ header result,
      state.readLiveHeader address = .ok header ∧
      writeLiveHeader state address header.forRelease = .ok result ∧
      result.FrontierInvariant ∧
      DeadCellRel result address ∧
      ResidentMemoryRel result
        (releaseHeaderStore store (UInt32.ofNat address.value)).mem ∧
      Wasm.wp module releaseHeaderProgram
        (fun continuation => continuation =
          .Return (releaseHeaderStore store (UInt32.ofNat address.value)) [])
        store (releaseHeaderEntry (UInt32.ofNat address.value)) env := by
  obtain ⟨header, headerRead, _, _, _, _⟩ := cellRelated.ownershipHeader
  have exact := exactHeader header headerRead
  have headerInBounds : address.value + headerBytes ≤ state.memory.size :=
    Nat.le_trans cellRelated.headerOwned valid.cursorInBounds
  obtain ⟨result, memory, operation, resultEq, headerWrite, finalValid,
      dead⟩ :=
    Fir.Wasm.Concrete.releaseHeader valid headerRead cellRelated.headerOwned
  have finalMemory : ResidentMemoryRel result
      (releaseHeaderStore store (UInt32.ofNat address.value)).mem := by
    rw [resultEq]
    simpa [releaseHeaderStore] using
      ResidentMemoryRel.releaseHeader memoryRelated exact headerInBounds
        headerWrite
  have addressToNat : (UInt32.ofNat address.value).toNat = address.value :=
    UInt32.toNat_ofNat_of_lt' (by
      simpa [UInt32.size, wordModulus] using address.isLt)
  have targetHeaderInBounds :
      (UInt32.ofNat address.value).toNat + headerBytes ≤
        store.mem.pages * wasmPageBytes := by
    rw [addressToNat, ← memoryRelated.size_eq]
    exact headerInBounds
  have physicalExecution :
      Wasm.wp module releaseHeaderProgram
        (fun continuation => continuation =
          .Return (releaseHeaderStore store (UInt32.ofNat address.value)) [])
        store (releaseHeaderEntry (UInt32.ofNat address.value)) env := by
    apply wp_releaseHeaderProgram targetHeaderInBounds
    rfl
  exact ⟨header, result, headerRead, operation, finalValid, dead,
    finalMemory, physicalExecution⟩

/-- The actual adapted `fir_release_header` function implements the same W6
transition as the verified Talos body.  This call-level theorem is the
production callee supplied to recursive `fir_dec_once` proofs. -/
theorem LiveCellRel.terminatesWith_releaseHeaderFunction
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {targetFunction : Wasm.Function} {functionIndex : Nat}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {address : Word32} {cell : Fir.LeanIR.Impure.HeapCell}
    (adapted : FirTalos.function sourceModule
      Fir.Wasm.Emit.ResidentRelease.releaseHeaderFunction =
        .ok targetFunction)
    (notImport : module.imports[functionIndex]? = none)
    (found : module.funcs[functionIndex - module.imports.length]? =
      some targetFunction)
    (cellRelated : LiveCellRel state witness address cell)
    (valid : state.FrontierInvariant)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (exactHeader : CanonicalLiveHeaderRel state address) :
    ∃ header result,
      state.readLiveHeader address = .ok header ∧
      writeLiveHeader state address header.forRelease = .ok result ∧
      result.FrontierInvariant ∧
      DeadCellRel result address ∧
      ResidentMemoryRel result
        (releaseHeaderStore store (UInt32.ofNat address.value)).mem ∧
      Wasm.TerminatesWith env module functionIndex store
        [.i32 (UInt32.ofNat address.value)]
        (fun final values =>
          final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
            values = []) := by
  obtain ⟨header, result, headerRead, operation, finalValid, dead,
      finalMemory, coreWP⟩ :=
    LiveCellRel.releaseHeaderProgram_refines cellRelated valid memoryRelated
      exactHeader
  refine ⟨header, result, headerRead, operation, finalValid, dead,
    finalMemory, ?_⟩
  have targetShape := adaptedReleaseHeaderFunction_eq adapted
  rw [targetShape] at found
  let suffix := FirTalos.functionTerminal sourceModule
    Fir.Wasm.Emit.ResidentRelease.releaseHeaderFunction
  let targetFunction' := releaseHeaderTargetFunction suffix
  refine FirTalos.Correctness.terminatesWith_of_wp_body_at
    (function := targetFunction')
    (Post := fun final values =>
      final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
        values = [])
    notImport (by simpa [targetFunction', suffix] using found) ?_
  have coreWP' : Wasm.wp module releaseHeaderProgram
      (fun continuation => continuation =
        .Return (releaseHeaderStore store
          (UInt32.ofNat address.value)) [])
      store
      (targetFunction'.toLocals
        (([.i32 (UInt32.ofNat address.value)] : List Wasm.Value).take
          targetFunction'.numParams).reverse) env := by
    simpa [targetFunction', releaseHeaderTargetFunction,
      releaseHeaderEntry, Wasm.Function.toLocals,
      Wasm.Function.numParams] using coreWP
  have physicalWP : Wasm.wp module targetFunction'.body
      (fun continuation => continuation =
        .Return (releaseHeaderStore store
          (UInt32.ofNat address.value)) [])
      store
      (targetFunction'.toLocals
        (([.i32 (UInt32.ofNat address.value)] : List Wasm.Value).take
          targetFunction'.numParams).reverse) env := by
    change Wasm.wp module (releaseHeaderProgram ++ suffix) _ _ _ _
    exact FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough
      (by intros; simp) coreWP'
  apply Wasm.wp.conseq _ physicalWP
  intro completion completed
  subst completion
  simp [FirTalos.Correctness.FunctionBodyPost, targetFunction',
    releaseHeaderTargetFunction, Wasm.Function.numParams]

/-- The exact header-release refinement specialized to the callee recorded in
one coherent decrement-helper installation. -/
theorem LiveCellRel.terminatesWith_installedReleaseHeader
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {address : Word32} {cell : Fir.LeanIR.Impure.HeapCell}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (cellRelated : LiveCellRel state witness address cell)
    (valid : state.FrontierInvariant)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (exactHeader : CanonicalLiveHeaderRel state address) :
    ∃ header result,
      state.readLiveHeader address = .ok header ∧
      writeLiveHeader state address header.forRelease = .ok result ∧
      result.FrontierInvariant ∧
      DeadCellRel result address ∧
      ResidentMemoryRel result
        (releaseHeaderStore store (UInt32.ofNat address.value)).mem ∧
      Wasm.TerminatesWith env module installation.releaseHeaderIndex store
        [.i32 (UInt32.ofNat address.value)]
        (fun final values =>
          final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
            values = []) :=
  LiveCellRel.terminatesWith_releaseHeaderFunction
    installation.releaseHeaderAdapted installation.releaseHeaderNotImport
    installation.releaseHeaderInstalled cellRelated valid memoryRelated
    exactHeader

/-- The resident helper's early ordinary decrement is a semantic ownership
step, not merely a successful store.  Starting from the shared W6 heap
simulation, its exact physical update remains related to the result of both
the concrete host operation and FIR's `decValueOnce` semantics.  The two cold
branches remain opaque because neither is selected when the represented cell
is ordinary and has more than one reference. -/
theorem LiveHeapRel.decrementOnceProgram_aboveOne_refines
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {descriptors : ClosureDescriptorTable}
    {persistentProgram lastReference : Wasm.Program}
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false)
    (oneLt : 1 < cell.rc) (check : Bool) (checkWord : UInt32) :
    let object := UInt32.ofNat address.value
    let nextCount := UInt32.ofNat (cell.rc - 1)
    let finalStore := ResidentMemoryRel.write32Store store
      (object + UInt32.ofNat headerRefCountOffset) nextCount
    ∃ header result nextRuntime,
      state.readLiveHeader address = .ok header ∧
      decrementReferenceOnce state address check descriptors = .ok result ∧
      Fir.LeanIR.Impure.decValueOnce runtime (.object (.heap location)) check =
        .ok nextRuntime ∧
      LiveHeapRel result witness nextRuntime ∧
      CanonicalMappedHeadersRel result witness ∧
      ResidentMemoryRel result finalStore.mem ∧
      Wasm.wp module
        (decrementOnceProgram persistentProgram lastReference)
        (fun continuation => continuation = .Return finalStore []) store
        (decrementEntry object checkWord) env := by
  dsimp only
  obtain ⟨mappedCell, mappedFound, cellRelation⟩ :=
    related.concreteToSemantic location address mapped
  rw [found] at mappedFound
  have cellEq := Option.some.inj mappedFound
  subst mappedCell
  have targetRelated := cellRelation.live_of_eq_true live
  obtain ⟨header, headerRead, _, notPromoted, persistent,
      refCount⟩ := targetRelated.ownershipHeader
  have exact := canonicalHeaders mapped header headerRead
  have headerOrdinary : header.persistent = false := persistent.trans ordinary
  have headerInBounds : address.value + headerBytes ≤ state.memory.size :=
    Nat.le_trans targetRelated.headerOwned related.frontier.cursorInBounds
  let nextCount := UInt32.ofNat (cell.rc - 1)
  obtain ⟨result, updatedHeader, memory, writeOperation, updatedEq, resultEq,
      headerWrite, _, _⟩ :=
    writeReferenceCount_header related.frontier headerRead
      targetRelated.headerOwned nextCount
  obtain ⟨heap, rawHeader, headerLive, _, _, _⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts state address header
      headerRead
  have refCountNe : header.refCount ≠ 0 := by
    intro zero
    rw [zero] at refCount
    simp at refCount
    omega
  have notFrozen : cell.rc ≤ stickyRefCountThreshold :=
    related.finiteRefCounts location cell found live
  have headerNotFrozen : header.isFrozen = false := by
    rw [Header.isFrozen_eq_false_iff, refCount]
    exact notFrozen
  have physicalNotFrozen : ¬(stickyRefCountThresholdU32 < header.refCount) := by
    rw [UInt32.lt_iff_toNat_lt, stickyRefCountThresholdU32_toNat, refCount]
    omega
  have concreteOperation :
      decrementReferenceOnce state address check descriptors = .ok result := by
    simp only [decrementReferenceOnce, decrementReferenceOnceFuel]
    rw [heap]
    simp only
    rw [headerRead]
    simp only [Bind.bind, Except.bind, liftMemory]
    rw [if_neg (by simp [notPromoted])]
    rw [if_neg (by simp [headerOrdinary, headerNotFrozen])]
    rw [if_neg (by simpa using refCountNe)]
    rw [refCount, if_pos oneLt]
    simpa [updatedEq] using writeOperation
  obtain ⟨semanticResult, nextRuntime, semanticConcrete, semanticOperation,
      finalRelated, _⟩ :=
    related.decrementReferenceOnce_refines_above_one_with_capacity
      (descriptors := descriptors) mapped found live ordinary oneLt check
  have resultEqSemantic : result = semanticResult :=
    Except.ok.inj (concreteOperation.symm.trans semanticConcrete)
  subst semanticResult
  have nextCountFits : cell.rc - 1 < UInt32.size := by
    have countFits := UInt32.toNat_lt_size header.refCount
    rw [refCount] at countFits
    omega
  have physicalOneLt : (1 : UInt32) < header.refCount := by
    rw [UInt32.lt_iff_toNat_lt, refCount]
    exact oneLt
  have nextCountEq : nextCount = header.refCount - 1 := by
    have physicalOneLe : (1 : UInt32) ≤ header.refCount := by
      rw [UInt32.le_iff_toNat_le, refCount]
      simpa using (Nat.le_of_lt oneLt)
    apply UInt32.toNat.inj
    rw [UInt32.toNat_ofNat_of_lt' nextCountFits,
      UInt32.toNat_sub_of_le header.refCount 1 physicalOneLe,
      refCount]
    rfl
  have finalMemory : ResidentMemoryRel result
      (ResidentMemoryRel.write32Store store
        (UInt32.ofNat address.value + UInt32.ofNat headerRefCountOffset)
        nextCount).mem := by
    rw [resultEq]
    have headerWrite' :
        ({ header with refCount := nextCount } : Header).write
            state.memory address = .ok memory := by
      simpa [updatedEq] using headerWrite
    simpa using
      FirTalos.Concrete.ResidentRelease.ResidentMemoryRel.writeHeaderRefCount
        memoryRelated exact headerInBounds headerWrite'
  obtain ⟨descriptor, descriptorFound⟩ := targetRelated.descriptor
  have canonicalAfter : CanonicalMappedHeadersRel result witness :=
    canonicalHeaders.ofHeaderWrite related descriptorFound rawHeader resultEq
      headerInBounds headerWrite
  have entry := LiveHeaderResidentFacts.ofRelations memoryRelated exact
    headerInBounds heap headerLive
  have physicalOrdinary : header.flags &&& persistentFlag ≠ persistentFlag := by
    cases liveValue : header.live
    · simp [Header.flags, headerOrdinary, liveValue, persistentFlag]
    · simp [Header.flags, headerOrdinary, liveValue, persistentFlag]
  have physicalExecution :
      Wasm.wp module (decrementOnceProgram persistentProgram lastReference)
        (fun continuation =>
          continuation = .Return
            (ResidentMemoryRel.write32Store store
              (UInt32.ofNat address.value +
                UInt32.ofNat headerRefCountOffset) nextCount) []) store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
    apply wp_decrementOnceProgram_aboveOne entry.taggedClear
      entry.objectNonzero entry.alignmentClear entry.flagsInBounds
      entry.flagsRead entry.liveSet entry.aux3InBounds entry.aux3Read
      physicalOrdinary entry.refCountInBounds entry.refCountRead refCountNe
      physicalOneLt physicalNotFrozen
    simp [nextCountEq]
  exact ⟨header, result, nextRuntime, headerRead, concreteOperation,
    semanticOperation, finalRelated, canonicalAfter, finalMemory,
    physicalExecution⟩

/-- Complete fuel-indexed three-semantics refinement for a count-one
constructor.  The parent header is released first, then the shared ownership
fold theorem executes exactly the semantic object fields and W7's lazy child
calls in order. -/
theorem LiveHeapRel.decrementOnceProgram_constructor_refines
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {fieldKinds : Array Fir.Wasm.AbiKind}
    {semantic : Fir.LeanIR.Impure.ConstructorObject} {header : Header}
    {fuel decrementIndex releaseHeaderIndex : Nat}
    {closureBody opaqueBody : Wasm.Program}
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false) (one : cell.rc = 1)
    (descriptor : witness.descriptors.lookup? address =
      some (.constructor info fieldKinds))
    (objectEq : cell.object = .ctor semantic)
    (objectRelated :
      ConstructorObjectRel state witness address info fieldKinds semantic)
    (headerRead : state.readLiveHeader address = .ok header)
    (headerKind : header.kind = .constructor)
    (refCount : header.refCount.toNat = cell.rc)
    (persistent : header.persistent = cell.persistent)
    (withinLimit : info.size ≤
      Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit)
    (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (step : ResidentOwnershipStep env module decrementIndex fuel witness)
    (releaseRun : Wasm.TerminatesWith env module releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = [])) :
    ∃ result finalStore,
      decrementReferenceOnceFuel (fuel + 1) state address check
          witness.closureDescriptors = .ok result ∧
      LiveHeapRel result witness nextRuntime ∧
      ResidentMemoryRel result finalStore.mem ∧
      CanonicalMappedHeadersRel result witness ∧
      MappedPayloadFrameTransport state result witness ∧
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram
          (lastReferenceProgram releaseHeaderIndex
            (ownedReleaseProgram (constructorReleaseProgram decrementIndex)
              closureBody opaqueBody)))
        (fun continuation => continuation = .Return finalStore []) store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
  obtain ⟨words, ownedRead, ownershipRelated, payloadRelated⟩ :=
    ConstructorObjectRel.readOwnedPayloadWords objectRelated related.frontier
      headerRead
  obtain ⟨released, memory, releasedOperation, releasedEq, headerWrite,
      finalValid, deadRelated⟩ :=
    releaseHeader related.frontier headerRead objectRelated.headerOwned
  obtain ⟨addressHeap, rawRead, headerLive, _, _, _⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts state address header
      headerRead
  have headerInBounds : address.value + headerBytes ≤ state.memory.size :=
    Nat.le_trans objectRelated.headerOwned related.frontier.cursorInBounds
  let replacement : Fir.LeanIR.Impure.HeapCell :=
    { cell with rc := 0, live := false }
  have targetAfter : CellRel released witness address replacement :=
    .dead (by simp [replacement]) (by simp [replacement])
      ⟨.constructor info fieldKinds, descriptor⟩ deadRelated
  obtain ⟨parentRuntime, parentSemantic, parentRelated⟩ :=
    related.setCell_of_headerWrite mapped found descriptor rawRead releasedEq
      headerInBounds headerWrite rfl finalValid targetAfter
      (by intro h; simp [replacement] at h)
  have parentPayloadFrame :=
    related.mappedPayloadFrame_of_headerWrite descriptor rawRead releasedEq
      headerInBounds headerWrite rfl
  have exact := canonicalHeaders mapped header headerRead
  have releasedMemory : ResidentMemoryRel released
      (releaseHeaderStore store (UInt32.ofNat address.value)).mem := by
    rw [releasedEq]
    simpa [releaseHeaderStore] using
      ResidentMemoryRel.releaseHeader memoryRelated exact headerInBounds
        headerWrite
  have releasedCanonical : CanonicalMappedHeadersRel released witness :=
    canonicalHeaders.ofHeaderWrite related descriptor rawRead releasedEq
      headerInBounds headerWrite
  let releaseChild : Fir.LeanIR.Impure.RuntimeState →
      Fir.LeanIR.Impure.Value →
      Except Fir.LeanIR.Impure.RuntimeFault
        Fir.LeanIR.Impure.RuntimeState := fun next value =>
    match value with
    | .object (.heap child) =>
        Fir.LeanIR.Impure.decLocationFuel fuel next child
    | _ => .ok next
  have nonzero : cell.rc ≠ 0 := by omega
  have notAboveOne : ¬1 < cell.rc := by omega
  have semanticFoldArray :
      Array.foldlM releaseChild parentRuntime semantic.objectFields =
        .ok nextRuntime := by
    simp only [Fir.LeanIR.Impure.decLocationFuel,
      Fir.LeanIR.Impure.getLiveCell, found, live, ↓reduceIte,
      Bind.bind, Except.bind] at semanticOperation
    rw [if_neg (by simp [ordinary])] at semanticOperation
    rw [if_neg nonzero, if_neg notAboveOne] at semanticOperation
    rw [parentSemantic] at semanticOperation
    rw [objectEq] at semanticOperation
    change Array.foldlM releaseChild parentRuntime semantic.objectFields =
      .ok nextRuntime at semanticOperation
    exact semanticOperation
  have semanticFoldList :
      semantic.objectFields.toList.foldlM (init := parentRuntime)
        releaseChild = .ok nextRuntime := by
    simpa only [Array.foldlM_toList] using semanticFoldArray
  obtain ⟨result, finalStore, concreteFold, finalRelated, finalMemory,
      finalCanonical, finalFrame, childRuns⟩ :=
    OwnershipValuesRel.releaseChildrenRun_refines ownershipRelated
      payloadRelated mapped rawRead objectRelated.headerOwned parentRelated
      releasedMemory releasedCanonical parentPayloadFrame step
      semanticFoldList
  have headerOrdinary : header.persistent = false :=
    persistent.trans ordinary
  have notPromoted : header.isPromotedTag = false := by
    have different :
        (ObjectKind.constructor == ObjectKind.natural) = false := by decide
    simp [Header.isPromotedTag, headerKind, headerOrdinary, different]
  have headerNonzero : header.refCount ≠ 0 := by
    intro zero
    rw [zero] at refCount
    simp at refCount
    omega
  have ownedReadWithDescriptors :
      readOwnedReferences state address header witness.closureDescriptors =
        .ok words := by
    simpa [readOwnedReferences, headerKind] using ownedRead
  have headerNotFrozen : header.isFrozen = false := by
    rw [Header.isFrozen_eq_false_iff, refCount]
    exact related.finiteRefCounts location cell found live
  have concreteOperation :
      decrementReferenceOnceFuel (fuel + 1) state address check
        witness.closureDescriptors = .ok result := by
    simp only [decrementReferenceOnceFuel]
    rw [addressHeap, headerRead]
    simp only [Bind.bind, Except.bind, liftMemory]
    rw [if_neg (by simp [notPromoted])]
    rw [if_neg (by simp [headerOrdinary, headerNotFrozen])]
    rw [if_neg (by simpa using headerNonzero)]
    rw [refCount, if_neg notAboveOne]
    rw [ownedReadWithDescriptors, releasedOperation]
    exact concreteFold
  obtain ⟨relationHeader, relationRead, _, _, _, objectCount, _, _⟩ :=
    objectRelated.header
  rw [headerRead] at relationRead
  have relationHeaderEq := Except.ok.inj relationRead
  subst relationHeader
  have fieldCountFits : info.size < UInt32.size := by
    rw [← objectCount]
    exact UInt32.toNat_lt_size header.aux1
  have countEq : header.aux1 = UInt32.ofNat info.size := by
    apply UInt32.toNat.inj
    rw [UInt32.toNat_ofNat_of_lt' fieldCountFits, objectCount]
  have physicalOne : header.refCount = 1 := by
    apply UInt32.toNat.inj
    simpa [one] using refCount
  have physicalOrdinary :
      header.flags &&& persistentFlag ≠ persistentFlag := by
    cases liveValue : header.live
    · simp [Header.flags, headerOrdinary, liveValue, persistentFlag]
    · simp [Header.flags, headerOrdinary, liveValue, persistentFlag]
  have entry := LiveHeaderResidentFacts.ofRelations memoryRelated exact
    headerInBounds addressHeap headerLive
  have ownedExecution :
      Wasm.wp module
        (ownedReleaseProgram (constructorReleaseProgram decrementIndex)
          closureBody opaqueBody)
        (TerminalPost (fun continuation =>
          continuation = .Return finalStore []))
        (releaseHeaderStore store (UInt32.ofNat address.value))
        (ownedEntry (UInt32.ofNat address.value) checkWord header.flags
          header.aux3 header.refCount header.kind.code header.aux0
          header.aux1 header.aux2) env := by
    apply wp_ownedReleaseProgram_constructorRelease_of_children
      (by simp [headerKind]) childRuns fieldCountFits withinLimit countEq
    rfl
  have physicalExecution :
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram
          (lastReferenceProgram releaseHeaderIndex
            (ownedReleaseProgram (constructorReleaseProgram decrementIndex)
              closureBody opaqueBody)))
        (fun continuation => continuation = .Return finalStore []) store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
    apply wp_decrementOnceProgram_owned entry.taggedClear entry.objectNonzero
      entry.alignmentClear entry.flagsInBounds entry.flagsRead entry.liveSet
      entry.aux3InBounds entry.aux3Read physicalOrdinary
      entry.refCountInBounds entry.refCountRead physicalOne
      entry.kindInBounds entry.kindRead entry.aux0InBounds entry.aux0Read
      entry.aux1InBounds entry.aux1Read entry.aux2InBounds entry.aux2Read
      releaseRun ownedExecution
  exact ⟨result, finalStore, concreteOperation, finalRelated, finalMemory,
    finalCanonical, finalFrame, physicalExecution⟩

/-- Complete fuel-indexed three-semantics refinement for a count-one closure.
The static descriptor filters scalar captures before the shared ownership
fold; the remaining physical indices are released in source order. -/
theorem LiveHeapRel.decrementOnceProgram_closure_refines
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {function : Lean.Name} {arity : Nat}
    {captureKinds : Array Fir.Wasm.AbiKind}
    {captures : Array Fir.LeanIR.Impure.Value} {header : Header}
    {fuel decrementIndex releaseHeaderIndex : Nat}
    {constructorBody closureBody opaqueBody : Wasm.Program}
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false) (one : cell.rc = 1)
    (objectEq : cell.object = .closure function arity captures)
    (objectRelated : ClosureObjectRel state witness witness.closureDispatch
      witness.closureDescriptors address function arity captureKinds captures)
    (headerRead : state.readLiveHeader address = .ok header)
    (headerKind : header.kind = .closure)
    (descriptorLookup : witness.closureDescriptors.lookup? header.aux3 =
      some captureKinds)
    (fixedCount : header.aux2.toNat = captures.size)
    (extent : closureCaptureAddress address.value captures.size ≤
      state.heapCursor)
    (refCount : header.refCount.toNat = cell.rc)
    (persistent : header.persistent = cell.persistent)
    (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (step : ResidentOwnershipStep env module decrementIndex fuel witness)
    (releaseRun : Wasm.TerminatesWith env module releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = []))
    (closureBodyCorrect : ∀ {releasedStore finalStore : Wasm.Store host},
      ReleaseChildrenRunAt captureSlotBytes env module decrementIndex
          (UInt32.ofNat address.value)
          (closureOwnedCaptureIndices 0 captureKinds.toList)
          releasedStore finalStore →
      Wasm.wp module closureBody
        (TerminalPost (fun continuation =>
          continuation = .Return finalStore [])) releasedStore
        (ownedEntry (UInt32.ofNat address.value) checkWord header.flags
          header.aux3 header.refCount header.kind.code header.aux0
          header.aux1 header.aux2) env) :
    ∃ result finalStore,
      decrementReferenceOnceFuel (fuel + 1) state address check
          witness.closureDescriptors = .ok result ∧
      LiveHeapRel result witness nextRuntime ∧
      ResidentMemoryRel result finalStore.mem ∧
      CanonicalMappedHeadersRel result witness ∧
      MappedPayloadFrameTransport state result witness ∧
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram
          (lastReferenceProgram releaseHeaderIndex
            (ownedReleaseProgram constructorBody closureBody opaqueBody)))
        (fun continuation => continuation = .Return finalStore []) store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
  obtain ⟨words, ownedRead, ownershipRelated, payloadRelated⟩ :=
    ClosureObjectRel.readOwnedPayloadWords objectRelated headerRead headerKind
      fixedCount extent related.frontier
  let localClosure : ClosureCellRel state witness address cell :=
    .closure objectEq objectRelated headerRead headerKind descriptorLookup
      fixedCount extent refCount persistent live
  obtain ⟨released, memory, releasedOperation, releasedEq, headerWrite,
      finalValid, deadRelated⟩ :=
    releaseHeader related.frontier headerRead localClosure.headerOwned
  obtain ⟨addressHeap, rawRead, headerLive, _, _, _⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts state address header
      headerRead
  have headerInBounds : address.value + headerBytes ≤ state.memory.size :=
    Nat.le_trans localClosure.headerOwned related.frontier.cursorInBounds
  let replacement : Fir.LeanIR.Impure.HeapCell :=
    { cell with rc := 0, live := false }
  have targetAfter : CellRel released witness address replacement :=
    .dead (by simp [replacement]) (by simp [replacement])
      ⟨.closure function arity captureKinds, objectRelated.descriptor⟩
      deadRelated
  obtain ⟨parentRuntime, parentSemantic, parentRelated⟩ :=
    related.setCell_of_headerWrite mapped found objectRelated.descriptor rawRead
      releasedEq headerInBounds headerWrite rfl finalValid targetAfter
      (by intro h; simp [replacement] at h)
  have parentPayloadFrame :=
    related.mappedPayloadFrame_of_headerWrite objectRelated.descriptor rawRead
      releasedEq headerInBounds headerWrite rfl
  have exact := canonicalHeaders mapped header headerRead
  have releasedMemory : ResidentMemoryRel released
      (releaseHeaderStore store (UInt32.ofNat address.value)).mem := by
    rw [releasedEq]
    simpa [releaseHeaderStore] using
      ResidentMemoryRel.releaseHeader memoryRelated exact headerInBounds
        headerWrite
  have releasedCanonical : CanonicalMappedHeadersRel released witness :=
    canonicalHeaders.ofHeaderWrite related objectRelated.descriptor rawRead
      releasedEq headerInBounds headerWrite
  let releaseChild : Fir.LeanIR.Impure.RuntimeState →
      Fir.LeanIR.Impure.Value →
      Except Fir.LeanIR.Impure.RuntimeFault
        Fir.LeanIR.Impure.RuntimeState := fun next value =>
    match value with
    | .object (.heap child) =>
        Fir.LeanIR.Impure.decLocationFuel fuel next child
    | _ => .ok next
  have nonzero : cell.rc ≠ 0 := by omega
  have notAboveOne : ¬1 < cell.rc := by omega
  have semanticFoldArray :
      Array.foldlM releaseChild parentRuntime captures = .ok nextRuntime := by
    simp only [Fir.LeanIR.Impure.decLocationFuel,
      Fir.LeanIR.Impure.getLiveCell, found, live, ↓reduceIte,
      Bind.bind, Except.bind] at semanticOperation
    rw [if_neg (by simp [ordinary])] at semanticOperation
    rw [if_neg nonzero, if_neg notAboveOne] at semanticOperation
    rw [parentSemantic] at semanticOperation
    rw [objectEq] at semanticOperation
    change Array.foldlM releaseChild parentRuntime captures =
      .ok nextRuntime at semanticOperation
    exact semanticOperation
  have semanticFoldList :
      captures.toList.foldlM (init := parentRuntime) releaseChild =
        .ok nextRuntime := by
    simpa only [Array.foldlM_toList] using semanticFoldArray
  have semanticOwnedFoldList :
      (closureOwnedValues captureKinds.toList captures.toList).foldlM
          (init := parentRuntime) releaseChild = .ok nextRuntime := by
    have foldEq :=
      objectRelated.foldlM_closureOwnedValues fuel parentRuntime
    unfold releaseChild
    exact foldEq.symm.trans semanticFoldList
  obtain ⟨result, finalStore, concreteFold, finalRelated, finalMemory,
      finalCanonical, finalFrame, childRuns⟩ :=
    OwnershipValuesRel.releaseChildrenRun_refines ownershipRelated
      payloadRelated mapped rawRead localClosure.headerOwned parentRelated
      releasedMemory releasedCanonical parentPayloadFrame step
      semanticOwnedFoldList
  have headerOrdinary : header.persistent = false :=
    persistent.trans ordinary
  have notPromoted : header.isPromotedTag = false := by
    have different :
        (ObjectKind.closure == ObjectKind.natural) = false := by decide
    simp [Header.isPromotedTag, headerKind, headerOrdinary, different]
  have headerNonzero : header.refCount ≠ 0 := by
    intro zero
    rw [zero] at refCount
    simp at refCount
    omega
  have ownedReadWithDescriptors :
      readOwnedReferences state address header witness.closureDescriptors =
        .ok words := by
    simpa [readOwnedReferences, headerKind, descriptorLookup,
      objectRelated.captureKindsSize, fixedCount] using ownedRead
  have headerNotFrozen : header.isFrozen = false := by
    rw [Header.isFrozen_eq_false_iff, refCount]
    exact related.finiteRefCounts location cell found live
  have concreteOperation :
      decrementReferenceOnceFuel (fuel + 1) state address check
        witness.closureDescriptors = .ok result := by
    simp only [decrementReferenceOnceFuel]
    rw [addressHeap, headerRead]
    simp only [Bind.bind, Except.bind, liftMemory]
    rw [if_neg (by simp [notPromoted])]
    rw [if_neg (by simp [headerOrdinary, headerNotFrozen])]
    rw [if_neg (by simpa using headerNonzero)]
    rw [refCount, if_neg notAboveOne]
    rw [ownedReadWithDescriptors, releasedOperation]
    exact concreteFold
  have physicalOne : header.refCount = 1 := by
    apply UInt32.toNat.inj
    simpa [one] using refCount
  have physicalOrdinary :
      header.flags &&& persistentFlag ≠ persistentFlag := by
    cases liveValue : header.live
    · simp [Header.flags, headerOrdinary, liveValue, persistentFlag]
    · simp [Header.flags, headerOrdinary, liveValue, persistentFlag]
  have entry := LiveHeaderResidentFacts.ofRelations memoryRelated exact
    headerInBounds addressHeap headerLive
  have ownedExecution :
      Wasm.wp module
        (ownedReleaseProgram constructorBody closureBody opaqueBody)
        (TerminalPost (fun continuation =>
          continuation = .Return finalStore []))
        (releaseHeaderStore store (UInt32.ofNat address.value))
        (ownedEntry (UInt32.ofNat address.value) checkWord header.flags
          header.aux3 header.refCount header.kind.code header.aux0
          header.aux1 header.aux2) env := by
    apply wp_ownedReleaseProgram_closure
      (by simp [headerKind]; decide) (by simp [headerKind])
    apply Wasm.wp.conseq _ (closureBodyCorrect childRuns)
    intro continuation terminal
    cases continuation <;> simp_all [TerminalPost]
  have physicalExecution :
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram
          (lastReferenceProgram releaseHeaderIndex
            (ownedReleaseProgram constructorBody closureBody opaqueBody)))
        (fun continuation => continuation = .Return finalStore []) store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
    apply wp_decrementOnceProgram_owned entry.taggedClear entry.objectNonzero
      entry.alignmentClear entry.flagsInBounds entry.flagsRead entry.liveSet
      entry.aux3InBounds entry.aux3Read physicalOrdinary
      entry.refCountInBounds entry.refCountRead physicalOne
      entry.kindInBounds entry.kindRead entry.aux0InBounds entry.aux0Read
      entry.aux1InBounds entry.aux1Read entry.aux2InBounds entry.aux2Read
      releaseRun ownedExecution
  exact ⟨result, finalStore, concreteOperation, finalRelated, finalMemory,
    finalCanonical, finalFrame, physicalExecution⟩

/-- The count-one closure theorem specialized to the generated descriptor
table.  Unlike the factoring theorem above, this statement has no opaque
closure-body premise: a successful concrete descriptor lookup and the W7
table-size admission gate determine the exact resident decision chain. -/
theorem LiveHeapRel.decrementOnceProgram_closureDescriptor_refines
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {function : Lean.Name} {arity : Nat}
    {captureKinds : Array Fir.Wasm.AbiKind}
    {captures : Array Fir.LeanIR.Impure.Value} {header : Header}
    {fuel decrementIndex releaseHeaderIndex : Nat}
    {constructorBody opaqueBody : Wasm.Program}
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false) (one : cell.rc = 1)
    (objectEq : cell.object = .closure function arity captures)
    (objectRelated : ClosureObjectRel state witness witness.closureDispatch
      witness.closureDescriptors address function arity captureKinds captures)
    (headerRead : state.readLiveHeader address = .ok header)
    (headerKind : header.kind = .closure)
    (descriptorLookup : witness.closureDescriptors.lookup? header.aux3 =
      some captureKinds)
    (descriptorTableFits :
      witness.closureDescriptors.size < UInt32.size)
    (fixedCount : header.aux2.toNat = captures.size)
    (extent : closureCaptureAddress address.value captures.size ≤
      state.heapCursor)
    (refCount : header.refCount.toNat = cell.rc)
    (persistent : header.persistent = cell.persistent)
    (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (step : ResidentOwnershipStep env module decrementIndex fuel witness)
    (releaseRun : Wasm.TerminatesWith env module releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = [])) :
    ∃ result finalStore,
      decrementReferenceOnceFuel (fuel + 1) state address check
          witness.closureDescriptors = .ok result ∧
      LiveHeapRel result witness nextRuntime ∧
      ResidentMemoryRel result finalStore.mem ∧
      CanonicalMappedHeadersRel result witness ∧
      MappedPayloadFrameTransport state result witness ∧
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram
          (lastReferenceProgram releaseHeaderIndex
            (ownedReleaseProgram constructorBody
              (closureDescriptorReleaseProgram decrementIndex
                witness.closureDescriptors.toList 0)
              opaqueBody)))
        (fun continuation => continuation = .Return finalStore []) store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
  apply FirTalos.Concrete.ResidentRelease.LiveHeapRel.decrementOnceProgram_closure_refines
    related memoryRelated
    canonicalHeaders mapped found live ordinary one objectEq objectRelated
    headerRead headerKind descriptorLookup fixedCount extent refCount persistent
    check checkWord semanticOperation step releaseRun
  intro releasedStore finalStore childRuns
  have foundList :
      witness.closureDescriptors.toList[header.aux3.toNat]? =
        some captureKinds := by
    simpa [ClosureDescriptorTable.lookup?] using descriptorLookup
  have captureKindsFits : captureKinds.size < UInt32.size := by
    rw [objectRelated.captureKindsSize, ← fixedCount]
    exact UInt32.toNat_lt_size header.aux2
  apply wp_closureDescriptorReleaseProgram_of_getElem? foundList
  · simpa using descriptorTableFits
  · apply UInt32.toNat.inj
    simp
  · apply UInt32.toNat.inj
    rw [fixedCount, UInt32.toNat_ofNat_of_lt' captureKindsFits,
      objectRelated.captureKindsSize]
  · exact childRuns
  · rfl

/-- Lift count-one constructor refinement through the exact production
installation.  The postcondition is deliberately relational: it records the
concrete result and every invariant needed by the next recursive decrement,
without choosing a final store outside the Wasm execution. -/
theorem LiveHeapRel.wp_installedDecrementConstructor
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {fieldKinds : Array Fir.Wasm.AbiKind}
    {semantic : Fir.LeanIR.Impure.ConstructorObject} {header : Header}
    {fuel : Nat}
    (installation : DecrementOnceInstallation sourceModule module
      witness.closureDescriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false) (one : cell.rc = 1)
    (descriptor : witness.descriptors.lookup? address =
      some (.constructor info fieldKinds))
    (objectEq : cell.object = .ctor semantic)
    (objectRelated :
      ConstructorObjectRel state witness address info fieldKinds semantic)
    (headerRead : state.readLiveHeader address = .ok header)
    (headerKind : header.kind = .constructor)
    (refCount : header.refCount.toNat = cell.rc)
    (persistent : header.persistent = cell.persistent)
    (withinLimit : info.size ≤
      Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit)
    (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (step : ResidentOwnershipStep env module installation.index fuel witness)
    (releaseRun : Wasm.TerminatesWith env module
      installation.releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = [])) :
    Wasm.wp module installation.targetFunction.body
      (fun continuation =>
        ∃ result finalStore,
          DecrementOnceSuccess (fuel + 1) state witness nextRuntime address
              check result finalStore ∧
            continuation = .Return finalStore [])
      store (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
  apply installation.wp_body_of_constructorClosure
  · intros
    simp
  · intro opaqueTarget
    obtain ⟨result, finalStore, concreteOperation, finalRelated, finalMemory,
        finalCanonical, finalFrame, execution⟩ :=
      LiveHeapRel.decrementOnceProgram_constructor_refines
        (decrementIndex := installation.index)
        (releaseHeaderIndex := installation.releaseHeaderIndex)
        (closureBody := closureDescriptorReleaseProgram installation.index
          witness.closureDescriptors.toList 0)
        (opaqueBody := opaqueTarget) related memoryRelated canonicalHeaders
          mapped found live ordinary one descriptor objectEq objectRelated
          headerRead headerKind refCount persistent withinLimit check checkWord
          semanticOperation step releaseRun
    apply Wasm.wp.conseq _ execution
    intro continuation returned
    subst continuation
    exact ⟨result, finalStore,
      ⟨concreteOperation, finalRelated, finalMemory, finalCanonical,
        finalFrame⟩, rfl⟩

/-- Lift count-one closure refinement through the same installed production
body.  The descriptor table used by generation is definitionally the table in
the refinement witness, so no body certificate or table-coherence premise is
needed. -/
theorem LiveHeapRel.wp_installedDecrementClosure
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {function : Lean.Name} {arity : Nat}
    {captureKinds : Array Fir.Wasm.AbiKind}
    {captures : Array Fir.LeanIR.Impure.Value} {header : Header}
    {fuel : Nat}
    (installation : DecrementOnceInstallation sourceModule module
      witness.closureDescriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false) (one : cell.rc = 1)
    (objectEq : cell.object = .closure function arity captures)
    (objectRelated : ClosureObjectRel state witness witness.closureDispatch
      witness.closureDescriptors address function arity captureKinds captures)
    (headerRead : state.readLiveHeader address = .ok header)
    (headerKind : header.kind = .closure)
    (descriptorLookup : witness.closureDescriptors.lookup? header.aux3 =
      some captureKinds)
    (descriptorTableFits :
      witness.closureDescriptors.size < UInt32.size)
    (fixedCount : header.aux2.toNat = captures.size)
    (extent : closureCaptureAddress address.value captures.size ≤
      state.heapCursor)
    (refCount : header.refCount.toNat = cell.rc)
    (persistent : header.persistent = cell.persistent)
    (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (step : ResidentOwnershipStep env module installation.index fuel witness)
    (releaseRun : Wasm.TerminatesWith env module
      installation.releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = [])) :
    Wasm.wp module installation.targetFunction.body
      (fun continuation =>
        ∃ result finalStore,
          DecrementOnceSuccess (fuel + 1) state witness nextRuntime address
              check result finalStore ∧
            continuation = .Return finalStore [])
      store (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
  apply installation.wp_body_of_constructorClosure
  · intros
    simp
  · intro opaqueTarget
    obtain ⟨result, finalStore, concreteOperation, finalRelated, finalMemory,
        finalCanonical, finalFrame, execution⟩ :=
      LiveHeapRel.decrementOnceProgram_closureDescriptor_refines
        (decrementIndex := installation.index)
        (releaseHeaderIndex := installation.releaseHeaderIndex)
        (constructorBody := constructorReleaseProgram installation.index)
        (opaqueBody := opaqueTarget) related memoryRelated canonicalHeaders
          mapped found live ordinary one objectEq objectRelated headerRead
          headerKind descriptorLookup descriptorTableFits fixedCount extent
          refCount persistent check checkWord semanticOperation step releaseRun
    apply Wasm.wp.conseq _ execution
    intro continuation returned
    subst continuation
    exact ⟨result, finalStore,
      ⟨concreteOperation, finalRelated, finalMemory, finalCanonical,
        finalFrame⟩, rfl⟩

/-- Complete fuel-indexed three-semantics refinement for a count-one resident
generic Array.  Only the logical live prefix participates in recursive
ownership; retained spare capacity is preserved solely by the mapped-payload
frame. -/
theorem LiveHeapRel.decrementOnceProgram_array_refines
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {elements : Array Fir.LeanIR.Impure.Value} {capacity : Nat}
    {header : Header}
    {fuel decrementIndex releaseHeaderIndex : Nat}
    {constructorBody closureBody opaqueBody : Wasm.Program}
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false) (one : cell.rc = 1)
    (descriptor : witness.descriptors.lookup? address = some (.array capacity))
    (objectEq : cell.object = .array elements capacity)
    (objectRelated :
      ResidentArrayObjectRel state witness address elements capacity header)
    (refCount : header.refCount.toNat = cell.rc)
    (persistent : header.persistent = cell.persistent)
    (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (step : ResidentOwnershipStep env module decrementIndex fuel witness)
    (releaseRun : Wasm.TerminatesWith env module releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = []))
    (opaqueBodyCorrect : ∀ {releasedStore finalStore : Wasm.Store host},
      ReleaseChildrenRun env module decrementIndex
          (UInt32.ofNat address.value) (List.range elements.size)
          releasedStore finalStore →
      Wasm.wp module opaqueBody
        (TerminalPost (fun continuation =>
          continuation = .Return finalStore [])) releasedStore
        (ownedEntry (UInt32.ofNat address.value) checkWord header.flags
          header.aux3 header.refCount header.kind.code header.aux0
          header.aux1 header.aux2) env) :
    ∃ result finalStore,
      decrementReferenceOnceFuel (fuel + 1) state address check
          witness.closureDescriptors = .ok result ∧
      LiveHeapRel result witness nextRuntime ∧
      ResidentMemoryRel result finalStore.mem ∧
      CanonicalMappedHeadersRel result witness ∧
      MappedPayloadFrameTransport state result witness ∧
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram
          (lastReferenceProgram releaseHeaderIndex
            (ownedReleaseProgram constructorBody closureBody opaqueBody)))
        (fun continuation => continuation = .Return finalStore []) store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
  obtain ⟨words, ownedRead, ownershipRelated, payloadRelated⟩ :=
    ResidentArrayObjectRel.readOwnedPayloadWords objectRelated related.frontier
  let localArray : LiveCellRel state witness address cell :=
    .array descriptor objectEq objectRelated refCount persistent live
  obtain ⟨released, memory, releasedOperation, releasedEq, headerWrite,
      finalValid, deadRelated⟩ :=
    releaseHeader related.frontier objectRelated.headerRead
      objectRelated.headerOwned
  obtain ⟨addressHeap, rawRead, headerLive, _, _, _⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts state address header
      objectRelated.headerRead
  have headerInBounds : address.value + headerBytes ≤ state.memory.size :=
    Nat.le_trans objectRelated.headerOwned related.frontier.cursorInBounds
  let replacement : Fir.LeanIR.Impure.HeapCell :=
    { cell with rc := 0, live := false }
  have targetAfter : CellRel released witness address replacement :=
    .dead (by simp [replacement]) (by simp [replacement])
      ⟨.array capacity, descriptor⟩ deadRelated
  obtain ⟨parentRuntime, parentSemantic, parentRelated⟩ :=
    related.setCell_of_headerWrite mapped found descriptor rawRead releasedEq
      headerInBounds headerWrite rfl finalValid targetAfter
      (by intro h; simp [replacement] at h)
  have parentPayloadFrame :=
    related.mappedPayloadFrame_of_headerWrite descriptor rawRead releasedEq
      headerInBounds headerWrite rfl
  have exact := canonicalHeaders mapped header objectRelated.headerRead
  have releasedMemory : ResidentMemoryRel released
      (releaseHeaderStore store (UInt32.ofNat address.value)).mem := by
    rw [releasedEq]
    simpa [releaseHeaderStore] using
      ResidentMemoryRel.releaseHeader memoryRelated exact headerInBounds
        headerWrite
  have releasedCanonical : CanonicalMappedHeadersRel released witness :=
    canonicalHeaders.ofHeaderWrite related descriptor rawRead releasedEq
      headerInBounds headerWrite
  let releaseChild : Fir.LeanIR.Impure.RuntimeState →
      Fir.LeanIR.Impure.Value →
      Except Fir.LeanIR.Impure.RuntimeFault
        Fir.LeanIR.Impure.RuntimeState := fun next value =>
    match value with
    | .object (.heap child) =>
        Fir.LeanIR.Impure.decLocationFuel fuel next child
    | _ => .ok next
  have nonzero : cell.rc ≠ 0 := by omega
  have notAboveOne : ¬1 < cell.rc := by omega
  have semanticFoldArray :
      Array.foldlM releaseChild parentRuntime elements = .ok nextRuntime := by
    simp only [Fir.LeanIR.Impure.decLocationFuel,
      Fir.LeanIR.Impure.getLiveCell, found, live, ↓reduceIte,
      Bind.bind, Except.bind] at semanticOperation
    rw [if_neg (by simp [ordinary])] at semanticOperation
    rw [if_neg nonzero, if_neg notAboveOne] at semanticOperation
    rw [parentSemantic] at semanticOperation
    rw [objectEq] at semanticOperation
    change Array.foldlM releaseChild parentRuntime elements =
      .ok nextRuntime at semanticOperation
    exact semanticOperation
  have semanticFoldList :
      elements.toList.foldlM (init := parentRuntime) releaseChild =
        .ok nextRuntime := by
    simpa only [Array.foldlM_toList] using semanticFoldArray
  obtain ⟨result, finalStore, concreteFold, finalRelated, finalMemory,
      finalCanonical, finalFrame, childRuns⟩ :=
    OwnershipValuesRel.releaseChildrenRun_refines ownershipRelated
      payloadRelated mapped rawRead objectRelated.headerOwned parentRelated
      releasedMemory releasedCanonical parentPayloadFrame step
      semanticFoldList
  have headerOrdinary : header.persistent = false :=
    persistent.trans ordinary
  have notPromoted : header.isPromotedTag = false := by
    have different :
        (ObjectKind.opaque == ObjectKind.natural) = false := by decide
    simp [Header.isPromotedTag, objectRelated.headerKind, headerOrdinary,
      different]
  have headerNonzero : header.refCount ≠ 0 := by
    intro zero
    rw [zero] at refCount
    simp at refCount
    omega
  have ownedReadWithDescriptors :
      readOwnedReferences state address header witness.closureDescriptors =
        .ok words := by
    simpa [readOwnedReferences, objectRelated.headerKind] using ownedRead
  have headerNotFrozen : header.isFrozen = false := by
    rw [Header.isFrozen_eq_false_iff, refCount]
    exact related.finiteRefCounts location cell found live
  have concreteOperation :
      decrementReferenceOnceFuel (fuel + 1) state address check
        witness.closureDescriptors = .ok result := by
    simp only [decrementReferenceOnceFuel]
    rw [addressHeap, objectRelated.headerRead]
    simp only [Bind.bind, Except.bind, liftMemory]
    rw [if_neg (by simp [notPromoted])]
    rw [if_neg (by simp [headerOrdinary, headerNotFrozen])]
    rw [if_neg (by simpa using headerNonzero)]
    rw [refCount, if_neg notAboveOne]
    rw [ownedReadWithDescriptors, releasedOperation]
    exact concreteFold
  have physicalOne : header.refCount = 1 := by
    apply UInt32.toNat.inj
    simpa [one] using refCount
  have physicalOrdinary :
      header.flags &&& persistentFlag ≠ persistentFlag := by
    cases liveValue : header.live
    · simp [Header.flags, headerOrdinary, liveValue, persistentFlag]
    · simp [Header.flags, headerOrdinary, liveValue, persistentFlag]
  have entry := LiveHeaderResidentFacts.ofRelations memoryRelated exact
    headerInBounds addressHeap headerLive
  have ownedExecution :
      Wasm.wp module
        (ownedReleaseProgram constructorBody closureBody opaqueBody)
        (TerminalPost (fun continuation =>
          continuation = .Return finalStore []))
        (releaseHeaderStore store (UInt32.ofNat address.value))
        (ownedEntry (UInt32.ofNat address.value) checkWord header.flags
          header.aux3 header.refCount header.kind.code header.aux0
          header.aux1 header.aux2) env := by
    apply wp_ownedReleaseProgram_opaque
      (by simp [objectRelated.headerKind]; decide)
      (by simp [objectRelated.headerKind]; decide)
      (by simp [objectRelated.headerKind])
    apply Wasm.wp.conseq _ (opaqueBodyCorrect childRuns)
    intro continuation terminal
    cases continuation <;> simp_all [TerminalPost]
  have physicalExecution :
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram
          (lastReferenceProgram releaseHeaderIndex
            (ownedReleaseProgram constructorBody closureBody opaqueBody)))
        (fun continuation => continuation = .Return finalStore []) store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
    apply wp_decrementOnceProgram_owned entry.taggedClear entry.objectNonzero
      entry.alignmentClear entry.flagsInBounds entry.flagsRead entry.liveSet
      entry.aux3InBounds entry.aux3Read physicalOrdinary
      entry.refCountInBounds entry.refCountRead physicalOne
      entry.kindInBounds entry.kindRead entry.aux0InBounds entry.aux0Read
      entry.aux1InBounds entry.aux1Read entry.aux2InBounds entry.aux2Read
      releaseRun ownedExecution
  exact ⟨result, finalStore, concreteOperation, finalRelated, finalMemory,
    finalCanonical, finalFrame, physicalExecution⟩

/-- Exact resident-Array specialization.  The generic opaque-body premise is
discharged by the verified decreasing Array loop, leaving no caller-supplied
execution certificate for this object family. -/
theorem LiveHeapRel.decrementOnceProgram_array_exact_refines
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {elements : Array Fir.LeanIR.Impure.Value} {capacity : Nat}
    {header : Header}
    {fuel decrementIndex releaseHeaderIndex : Nat}
    {constructorBody closureBody : Wasm.Program}
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false) (one : cell.rc = 1)
    (descriptor : witness.descriptors.lookup? address = some (.array capacity))
    (objectEq : cell.object = .array elements capacity)
    (objectRelated :
      ResidentArrayObjectRel state witness address elements capacity header)
    (refCount : header.refCount.toNat = cell.rc)
    (persistent : header.persistent = cell.persistent)
    (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (step : ResidentOwnershipStep env module decrementIndex fuel witness)
    (releaseRun : Wasm.TerminatesWith env module releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = [])) :
    ∃ result finalStore,
      decrementReferenceOnceFuel (fuel + 1) state address check
          witness.closureDescriptors = .ok result ∧
      LiveHeapRel result witness nextRuntime ∧
      ResidentMemoryRel result finalStore.mem ∧
      CanonicalMappedHeadersRel result witness ∧
      MappedPayloadFrameTransport state result witness ∧
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram
          (lastReferenceProgram releaseHeaderIndex
            (ownedReleaseProgram constructorBody closureBody
              (opaqueReleaseProgram decrementIndex))))
        (fun continuation => continuation = .Return finalStore []) store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
  apply FirTalos.Concrete.ResidentRelease.LiveHeapRel.decrementOnceProgram_array_refines
    related memoryRelated
    canonicalHeaders mapped found live ordinary one descriptor objectEq
    objectRelated refCount persistent check checkWord semanticOperation step
    releaseRun
  intro releasedStore finalStore childRuns
  have logicalSizeFits : elements.size < UInt32.size := by
    rw [← objectRelated.logicalSize]
    exact UInt32.toNat_lt_size header.aux1
  have countEq : header.aux1 = UInt32.ofNat elements.size := by
    apply UInt32.toNat.inj
    rw [objectRelated.logicalSize,
      UInt32.toNat_ofNat_of_lt' logicalSizeFits]
  rw [objectRelated.marker, countEq]
  exact wp_opaqueReleaseProgram_array logicalSizeFits childRuns (by rfl)

/-- Lift the exact resident-Array refinement through the production decrement
installation.  Its postcondition is the common recursive success relation, so
the theorem composes directly with `ResidentOwnershipStep`. -/
theorem LiveHeapRel.wp_installedDecrementArray
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {elements : Array Fir.LeanIR.Impure.Value} {capacity : Nat}
    {header : Header} {fuel : Nat}
    (installation : DecrementOnceInstallation sourceModule module
      witness.closureDescriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false) (one : cell.rc = 1)
    (descriptor : witness.descriptors.lookup? address = some (.array capacity))
    (objectEq : cell.object = .array elements capacity)
    (objectRelated :
      ResidentArrayObjectRel state witness address elements capacity header)
    (refCount : header.refCount.toNat = cell.rc)
    (persistent : header.persistent = cell.persistent)
    (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (step : ResidentOwnershipStep env module installation.index fuel witness)
    (releaseRun : Wasm.TerminatesWith env module
      installation.releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = [])) :
    Wasm.wp module installation.targetFunction.body
      (fun continuation =>
        ∃ result finalStore,
          DecrementOnceSuccess (fuel + 1) state witness nextRuntime address
              check result finalStore ∧
            continuation = .Return finalStore [])
      store (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
  apply installation.wp_body_exact
  · intros
    simp
  · obtain ⟨result, finalStore, concreteOperation, finalRelated,
        finalMemory, finalCanonical, finalFrame, execution⟩ :=
      LiveHeapRel.decrementOnceProgram_array_exact_refines
        (decrementIndex := installation.index)
        (releaseHeaderIndex := installation.releaseHeaderIndex)
        (constructorBody := constructorReleaseProgram installation.index)
        (closureBody := closureDescriptorReleaseProgram installation.index
          witness.closureDescriptors.toList 0)
        related memoryRelated canonicalHeaders mapped found live ordinary one
          descriptor objectEq objectRelated refCount persistent check checkWord
          semanticOperation step releaseRun
    apply Wasm.wp.conseq _ execution
    intro continuation returned
    subst continuation
    exact ⟨result, finalStore,
      ⟨concreteOperation, finalRelated, finalMemory, finalCanonical,
        finalFrame⟩, rfl⟩

/-- Complete three-semantics refinement for a nonrecursive count-one object.
The W6 concrete runtime and FIR semantics both replace the live cell by its
dead form; resident Wasm performs the exact released-header call and returns
without entering constructor, closure, or opaque recursion. -/
theorem LiveHeapRel.decrementOnceProgram_leaf_refines
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {descriptors : ClosureDescriptorTable}
    {releaseHeaderIndex : Nat}
    {constructorBody closureBody opaqueBody : Wasm.Program}
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (leafCell : NonrecursiveCell cell)
    (ordinary : cell.persistent = false)
    (one : cell.rc = 1) (check : Bool) (checkWord : UInt32)
    (releaseRun : Wasm.TerminatesWith env module releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = [])) :
    let object := UInt32.ofNat address.value
    let finalStore := releaseHeaderStore store object
    ∃ header result nextRuntime,
      state.readLiveHeader address = .ok header ∧
      decrementReferenceOnce state address check descriptors = .ok result ∧
      Fir.LeanIR.Impure.decValueOnce runtime (.object (.heap location)) check =
        .ok nextRuntime ∧
      LiveHeapRel result witness nextRuntime ∧
      CanonicalMappedHeadersRel result witness ∧
      DeadCellRel result address ∧
      ResidentMemoryRel result finalStore.mem ∧
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram
          (lastReferenceProgram releaseHeaderIndex
            (ownedReleaseProgram constructorBody closureBody opaqueBody)))
        (fun continuation => continuation = .Return finalStore []) store
        (decrementEntry object checkWord) env := by
  dsimp only
  obtain ⟨mappedCell, mappedFound, cellRelation⟩ :=
    related.concreteToSemantic location address mapped
  rw [found] at mappedFound
  have cellEq := Option.some.inj mappedFound
  subst mappedCell
  have targetRelated := cellRelation.live_of_eq_true live
  obtain ⟨released, header, releasedMemory, concreteRelease, headerRead,
      releasedEq, headerWrite, releasedValid, dead⟩ :=
    targetRelated.decrementReferenceOnce_leaf_one
      (descriptors := descriptors) leafCell related.frontier ordinary one check
  obtain ⟨result, nextRuntime, concreteOperation, semanticOperation,
      finalRelated⟩ :=
    related.decrementReferenceOnce_refines_leaf_one
      (descriptors := descriptors) mapped found live leafCell ordinary one check
  have releasedEqResult : released = result :=
    Except.ok.inj (concreteRelease.symm.trans concreteOperation)
  subst result
  have exact := canonicalHeaders mapped header headerRead
  have headerInBounds : address.value + headerBytes ≤ state.memory.size :=
    Nat.le_trans targetRelated.headerOwned related.frontier.cursorInBounds
  have finalMemory : ResidentMemoryRel released
      (releaseHeaderStore store (UInt32.ofNat address.value)).mem := by
    rw [releasedEq]
    simpa [releaseHeaderStore] using
      ResidentMemoryRel.releaseHeader memoryRelated exact headerInBounds
        headerWrite
  obtain ⟨descriptor, descriptorFound⟩ := targetRelated.descriptor
  obtain ⟨heap, rawHeader, headerLive, _, _, _⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts state address header
      headerRead
  have canonicalAfter : CanonicalMappedHeadersRel released witness :=
    canonicalHeaders.ofHeaderWrite related descriptorFound rawHeader releasedEq
      headerInBounds headerWrite
  have entry := LiveHeaderResidentFacts.ofRelations memoryRelated exact
    headerInBounds heap headerLive
  obtain ⟨ownershipHeader, ownershipRead, _, _, headerPersistentRel,
      headerRefCountRel⟩ :=
    targetRelated.ownershipHeader
  have ownershipHeaderEq : ownershipHeader = header :=
    Except.ok.inj (ownershipRead.symm.trans headerRead)
  subst ownershipHeader
  have headerOrdinary : header.persistent = false :=
    headerPersistentRel.trans ordinary
  have physicalOrdinary :
      header.flags &&& persistentFlag ≠ persistentFlag := by
    cases liveValue : header.live
    · simp [Header.flags, headerOrdinary, liveValue, persistentFlag]
    · simp [Header.flags, headerOrdinary, liveValue, persistentFlag]
  have physicalOne : header.refCount = 1 := by
    apply UInt32.toNat.inj
    simpa [one] using headerRefCountRel
  obtain ⟨notConstructor, notClosure, notOpaque⟩ :=
    FirTalos.Concrete.ResidentRelease.LiveCellRel.nonrecursiveHeaderCode
      targetRelated leafCell headerRead
  have physicalExecution :
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram
          (lastReferenceProgram releaseHeaderIndex
            (ownedReleaseProgram constructorBody closureBody opaqueBody)))
        (fun continuation => continuation =
          .Return (releaseHeaderStore store
            (UInt32.ofNat address.value)) []) store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
    apply wp_decrementOnceProgram_leaf entry.taggedClear entry.objectNonzero
      entry.alignmentClear entry.flagsInBounds entry.flagsRead entry.liveSet
      entry.aux3InBounds entry.aux3Read physicalOrdinary
      entry.refCountInBounds entry.refCountRead physicalOne
      entry.kindInBounds entry.kindRead entry.aux0InBounds entry.aux0Read
      entry.aux1InBounds entry.aux1Read entry.aux2InBounds entry.aux2Read
      releaseRun notConstructor notClosure notOpaque
    rfl
  exact ⟨header, released, nextRuntime, headerRead, concreteOperation,
    semanticOperation, finalRelated, canonicalAfter, dead, finalMemory,
    physicalExecution⟩

/-- Fuel-indexed leaf refinement in the common resident-success relation.
The concrete/semantic fuel theorem supplies the payload frame and exact next
runtime; the branch-independent resident theorem supplies the canonical
released header and physical return. -/
theorem LiveHeapRel.decrementOnceProgram_leafFuel_refines
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {fuel releaseHeaderIndex : Nat}
    {constructorBody closureBody opaqueBody : Wasm.Program}
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (leafCell : NonrecursiveCell cell)
    (ordinary : cell.persistent = false)
    (one : cell.rc = 1) (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (releaseRun : Wasm.TerminatesWith env module releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = [])) :
    ∃ result finalStore,
      DecrementOnceSuccess (fuel + 1) state witness nextRuntime address check
          result finalStore ∧
        Wasm.wp module
          (decrementOnceProgram persistentReleaseProgram
            (lastReferenceProgram releaseHeaderIndex
              (ownedReleaseProgram constructorBody closureBody opaqueBody)))
          (fun continuation => continuation = .Return finalStore []) store
          (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
  obtain ⟨mappedCell, mappedFound, cellRelation⟩ :=
    related.concreteToSemantic location address mapped
  rw [found] at mappedFound
  have cellEq := Option.some.inj mappedFound
  subst mappedCell
  have targetRelated := cellRelation.live_of_eq_true live
  have concreteEq :=
    targetRelated.decrementReferenceOnceFuel_leaf_one_eq_public
      (descriptors := witness.closureDescriptors) leafCell ordinary one fuel
        check
  obtain ⟨result, branchRuntime, concreteFuel, semanticFuel, finalRelated,
      _capacity, payloadFrame⟩ :=
    related.decrementReferenceOnceFuel_refines_leaf_one_with_payload_frame
      (descriptors := witness.closureDescriptors) mapped found live leafCell
        ordinary one fuel check
  have runtimeEq : branchRuntime = nextRuntime :=
    Except.ok.inj (semanticFuel.symm.trans semanticOperation)
  subst branchRuntime
  have concretePublic :
      decrementReferenceOnce state address check witness.closureDescriptors =
        .ok result := by
    rw [← concreteEq]
    exact concreteFuel
  obtain ⟨header, publicResult, _publicRuntime, _headerRead, publicConcrete,
      _publicSemantic, _publicRelated, canonicalAfter, _dead, finalMemory,
      physicalExecution⟩ :=
    FirTalos.Concrete.ResidentRelease.LiveHeapRel.decrementOnceProgram_leaf_refines
      (descriptors := witness.closureDescriptors)
      (releaseHeaderIndex := releaseHeaderIndex)
      (constructorBody := constructorBody) (closureBody := closureBody)
      (opaqueBody := opaqueBody) related memoryRelated canonicalHeaders mapped
        found live leafCell ordinary one check checkWord releaseRun
  have publicEq : publicResult = result :=
    Except.ok.inj (publicConcrete.symm.trans concretePublic)
  subst publicResult
  exact ⟨result,
    releaseHeaderStore store (UInt32.ofNat address.value),
    ⟨concreteFuel, finalRelated, finalMemory, canonicalAfter, payloadFrame⟩,
    physicalExecution⟩

/-- Public installed-call refinement for every nonrecursive count-one cell.
The generated constructor, closure, and opaque targets are irrelevant because
the verified kind tests return immediately after releasing the leaf header. -/
theorem LiveHeapRel.terminatesWith_installedDecrementLeaf
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell} {fuel : Nat}
    (installation : DecrementOnceInstallation sourceModule module
      witness.closureDescriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (leafCell : NonrecursiveCell cell)
    (ordinary : cell.persistent = false)
    (one : cell.rc = 1) (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (releaseRun : Wasm.TerminatesWith env module
      installation.releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = []))
    (tail : List Wasm.Value) :
    Wasm.TerminatesWith env module installation.index store
      ([.i32 checkWord, .i32 (UInt32.ofNat address.value)] ++ tail)
      (fun final values =>
        (∃ result,
          DecrementOnceSuccess (fuel + 1) state witness nextRuntime address
            check result final) ∧
        values = tail) := by
  apply installation.terminatesWith_of_success_wp checkWord tail
  apply installation.wp_body_of_constructorClosure
  · intros
    simp
  · intro opaqueTarget
    obtain ⟨result, finalStore, success, execution⟩ :=
      FirTalos.Concrete.ResidentRelease.LiveHeapRel.decrementOnceProgram_leafFuel_refines
        (releaseHeaderIndex := installation.releaseHeaderIndex) related
          memoryRelated canonicalHeaders mapped found live leafCell ordinary one
          check checkWord semanticOperation releaseRun
        (constructorBody := constructorReleaseProgram installation.index)
        (closureBody := closureDescriptorReleaseProgram installation.index
          witness.closureDescriptors.toList 0)
        (opaqueBody := opaqueTarget)
    apply Wasm.wp.conseq _ execution
    intro continuation returned
    subst continuation
    exact ⟨result, finalStore, success, rfl⟩

/-- A represented live ordinary zero-count cell reaches the same ownership
fault in the concrete host and FIR semantics, while resident Wasm traps before
any write or recursive release. -/
theorem LiveHeapRel.decrementOnceProgram_underflow_refines
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {descriptors : ClosureDescriptorTable}
    {persistentProgram lastReference : Wasm.Program}
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false)
    (zero : cell.rc = 0) (check : Bool) (checkWord : UInt32) :
    ∃ header,
      state.readLiveHeader address = .ok header ∧
      decrementReferenceOnce state address check descriptors =
        .error (.sourceAddress (.referenceCountUnderflow address)) ∧
      Fir.LeanIR.Impure.decValueOnce runtime (.object (.heap location)) check =
        .error (.referenceCountUnderflow location) ∧
      Wasm.wp module
        (decrementOnceProgram persistentProgram lastReference)
        (fun continuation => continuation = .Trap store "unreachable") store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
  obtain ⟨mappedCell, mappedFound, cellRelation⟩ :=
    related.concreteToSemantic location address mapped
  rw [found] at mappedFound
  have cellEq := Option.some.inj mappedFound
  subst mappedCell
  have targetRelated := cellRelation.live_of_eq_true live
  obtain ⟨header, headerRead, _, _, headerPersistentRel,
      headerRefCountRel⟩ := targetRelated.ownershipHeader
  have exact := canonicalHeaders mapped header headerRead
  have headerInBounds : address.value + headerBytes ≤ state.memory.size :=
    Nat.le_trans targetRelated.headerOwned related.frontier.cursorInBounds
  obtain ⟨heap, _, headerLive, _, _, _⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts state address header
      headerRead
  have entry := LiveHeaderResidentFacts.ofRelations memoryRelated exact
    headerInBounds heap headerLive
  have headerOrdinary : header.persistent = false :=
    headerPersistentRel.trans ordinary
  have physicalOrdinary :
      header.flags &&& persistentFlag ≠ persistentFlag := by
    cases liveValue : header.live
    · simp [Header.flags, headerOrdinary, liveValue, persistentFlag]
    · simp [Header.flags, headerOrdinary, liveValue, persistentFlag]
  have physicalZero : header.refCount = 0 := by
    apply UInt32.toNat.inj
    simpa [zero] using headerRefCountRel
  have concreteOperation :=
    targetRelated.decrementReferenceOnce_underflow_eq ordinary zero check
      descriptors
  have semanticFuel :=
    targetRelated.decLocationFuel_underflow_eq ordinary zero runtime location
      found runtime.heap.length
  have semanticOperation :
      Fir.LeanIR.Impure.decValueOnce runtime (.object (.heap location)) check =
        .error (.referenceCountUnderflow location) := by
    simpa [Fir.LeanIR.Impure.decValueOnce,
      Fir.LeanIR.Impure.decLocation] using semanticFuel
  have physicalExecution :
      Wasm.wp module (decrementOnceProgram persistentProgram lastReference)
        (fun continuation => continuation = .Trap store "unreachable") store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
    apply wp_decrementOnceProgram_underflow entry.taggedClear
      entry.objectNonzero entry.alignmentClear entry.flagsInBounds
      entry.flagsRead entry.liveSet entry.aux3InBounds entry.aux3Read
      physicalOrdinary entry.refCountInBounds entry.refCountRead physicalZero
    rfl
  exact ⟨header, headerRead, concreteOperation, semanticOperation,
    physicalExecution⟩

/-- A represented persistent allocation is an exact no-op in all three
semantics: the concrete host, FIR ownership semantics, and resident Wasm.
The result preserves the heap simulation and the canonical-header invariant
without a memory write. -/
theorem LiveHeapRel.decrementOnceProgram_persistent_refines
    {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {descriptors : ClosureDescriptorTable}
    {lastReference : Wasm.Program}
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (persistent : cell.persistent = true)
    (check : Bool) (checkWord : UInt32) :
    decrementReferenceOnce state address check descriptors = .ok state ∧
      Fir.LeanIR.Impure.decValueOnce runtime (.object (.heap location)) check =
        .ok runtime ∧
      LiveHeapRel state witness runtime ∧
      CanonicalMappedHeadersRel state witness ∧
      ResidentMemoryRel state store.mem ∧
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram lastReference)
        (fun continuation => continuation = .Return store []) store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
  obtain ⟨mappedCell, mappedFound, cellRelation⟩ :=
    related.concreteToSemantic location address mapped
  rw [found] at mappedFound
  have cellEq := Option.some.inj mappedFound
  subst mappedCell
  have targetRelated := cellRelation.live_of_eq_true live
  obtain ⟨header, headerRead, _, notPromoted, headerPersistentRel, _⟩ :=
    targetRelated.ownershipHeader
  have headerPersistent : header.persistent = true :=
    headerPersistentRel.trans persistent
  have exact := canonicalHeaders mapped header headerRead
  have headerInBounds : address.value + headerBytes ≤ state.memory.size :=
    Nat.le_trans targetRelated.headerOwned related.frontier.cursorInBounds
  obtain ⟨heap, _, headerLive, _, _, _⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts state address header
      headerRead
  have entry := LiveHeaderResidentFacts.ofRelations memoryRelated exact
    headerInBounds heap headerLive
  have physicalPersistent :
      header.flags &&& persistentFlag = persistentFlag := by
    have trueCase : (3 : UInt32) &&& 1 = 1 := by decide
    cases liveValue : header.live
    · simp [Header.flags, headerPersistent, liveValue, persistentFlag]
    · simpa [Header.flags, headerPersistent, liveValue, persistentFlag] using
        trueCase
  have physicalNotPromoted :
      header.kind.code ≠ ObjectKind.natural.code ∨
        header.aux0 ≠ promotedTagMarker := by
    by_cases kindNatural : header.kind = .natural
    · right
      intro marker
      have promoted : header.isPromotedTag = true := by
        have naturalEq : (ObjectKind.natural == ObjectKind.natural) = true := by
          decide
        simpa [Header.isPromotedTag, kindNatural, headerPersistent, marker]
          using naturalEq
      rw [promoted] at notPromoted
      contradiction
    · left
      intro kindCode
      apply kindNatural
      cases kindValue : header.kind <;>
        simp_all [ObjectKind.code]
  have concreteOperation :
      decrementReferenceOnce state address check descriptors = .ok state := by
    unfold decrementReferenceOnce
    exact targetRelated.decrementReferenceOnceFuel_persistent_eq persistent _
      check descriptors
  have semanticOperation :
      Fir.LeanIR.Impure.decValueOnce runtime (.object (.heap location)) check =
        .ok runtime := by
    have semanticFuel := targetRelated.decLocationFuel_persistent_eq persistent
      runtime location found runtime.heap.length
    simpa [Fir.LeanIR.Impure.decValueOnce,
      Fir.LeanIR.Impure.decLocation] using semanticFuel
  have physicalExecution :
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram lastReference)
        (fun continuation => continuation = .Return store []) store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
    apply wp_decrementOnceProgram_persistent entry.taggedClear
      entry.objectNonzero entry.alignmentClear entry.flagsInBounds
      entry.flagsRead entry.liveSet entry.aux3InBounds entry.aux3Read
      physicalPersistent entry.kindInBounds entry.kindRead entry.aux0InBounds
      entry.aux0Read physicalNotPromoted
    rfl
  exact ⟨concreteOperation, semanticOperation, related, canonicalHeaders,
    memoryRelated, physicalExecution⟩

/-- Underflow is an exact exceptional refinement of the installed production
call.  Both source semantics reject the zero reference count, while every
sufficiently fueled Wasm execution traps before changing the store. -/
theorem LiveHeapRel.run_installedDecrementUnderflow
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false)
    (zero : cell.rc = 0) (check : Bool) (checkWord : UInt32)
    (tail : List Wasm.Value) :
    ∃ header,
      state.readLiveHeader address = .ok header ∧
      decrementReferenceOnce state address check descriptors =
        .error (.sourceAddress (.referenceCountUnderflow address)) ∧
      Fir.LeanIR.Impure.decValueOnce runtime (.object (.heap location)) check =
        .error (.referenceCountUnderflow location) ∧
      ∃ bound, ∀ fuel ≥ bound,
        Wasm.run fuel module installation.index store
          ([.i32 checkWord, .i32 (UInt32.ofNat address.value)] ++ tail) env =
            .Trap store "unreachable" := by
  obtain ⟨header, headerRead, concreteOperation, semanticOperation, _⟩ :=
    LiveHeapRel.decrementOnceProgram_underflow_refines
      (module := module) (env := env) (descriptors := descriptors)
      (persistentProgram := persistentReleaseProgram) (lastReference := [])
      related memoryRelated canonicalHeaders mapped found live ordinary zero
        check checkWord
  have coreWP : ∀ lastTarget,
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram lastTarget)
        (fun continuation => continuation = .Trap store "unreachable") store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
    intro lastTarget
    obtain ⟨_, _, _, _, execution⟩ :=
      LiveHeapRel.decrementOnceProgram_underflow_refines
        (module := module) (env := env) (descriptors := descriptors)
        (persistentProgram := persistentReleaseProgram)
        (lastReference := lastTarget) related memoryRelated canonicalHeaders
          mapped found live ordinary zero check checkWord
    exact execution
  have bodyWP := installation.wp_body_of_decrementOnceProgram
    (Q := fun continuation => continuation = .Trap store "unreachable")
    (by intros; simp) coreWP
  have trapped := installation.run_eq_trap_of_body_wp
    (UInt32.ofNat address.value) checkWord tail bodyWP
  exact ⟨header, headerRead, concreteOperation, semanticOperation, trapped⟩

/-- The installed production helper preserves every layer of the simulation
when it sees a persistent allocation.  The public call returns normally with
no values and preserves the caller's operand tail without touching memory. -/
theorem LiveHeapRel.terminatesWith_installedDecrementPersistent
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (persistent : cell.persistent = true)
    (check : Bool) (checkWord : UInt32) (tail : List Wasm.Value) :
    decrementReferenceOnce state address check descriptors = .ok state ∧
      Fir.LeanIR.Impure.decValueOnce runtime (.object (.heap location)) check =
        .ok runtime ∧
      LiveHeapRel state witness runtime ∧
      CanonicalMappedHeadersRel state witness ∧
      ResidentMemoryRel state store.mem ∧
      Wasm.TerminatesWith env module installation.index store
        ([.i32 checkWord, .i32 (UInt32.ofNat address.value)] ++ tail)
        (fun final values => final = store ∧ values = tail) := by
  obtain ⟨concreteOperation, semanticOperation, finalRelated,
      canonicalAfter, finalMemory, _⟩ :=
    LiveHeapRel.decrementOnceProgram_persistent_refines
      (module := module) (env := env) (descriptors := descriptors)
      (lastReference := []) related memoryRelated canonicalHeaders mapped found
        live persistent check checkWord
  have coreWP : ∀ lastTarget,
      Wasm.wp module
        (decrementOnceProgram persistentReleaseProgram lastTarget)
        (fun continuation => continuation = .Return store []) store
        (decrementEntry (UInt32.ofNat address.value) checkWord) env := by
    intro lastTarget
    exact (LiveHeapRel.decrementOnceProgram_persistent_refines
      (module := module) (env := env) (descriptors := descriptors)
      (lastReference := lastTarget) related memoryRelated canonicalHeaders
        mapped found live persistent check checkWord).2.2.2.2.2
  have called :=
    installation.terminatesWith_of_decrementOnceProgram_return_wp
      (UInt32.ofNat address.value) checkWord tail coreWP
  exact ⟨concreteOperation, semanticOperation, finalRelated,
    canonicalAfter, finalMemory, called⟩

/-- Fuel-indexed persistent no-op in the common resident-success relation.
This is the induction-friendly form of the public persistent theorem: every
heap and memory invariant is preserved by reflexivity. -/
theorem LiveHeapRel.terminatesWith_installedDecrementPersistentFuel
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell} {fuel : Nat}
    (installation : DecrementOnceInstallation sourceModule module
      witness.closureDescriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (persistent : cell.persistent = true)
    (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (tail : List Wasm.Value) :
    Wasm.TerminatesWith env module installation.index store
      ([.i32 checkWord, .i32 (UInt32.ofNat address.value)] ++ tail)
      (fun final values =>
        (∃ result,
          DecrementOnceSuccess (fuel + 1) state witness nextRuntime address
            check result final) ∧
        values = tail) := by
  obtain ⟨mappedCell, mappedFound, cellRelation⟩ :=
    related.concreteToSemantic location address mapped
  rw [found] at mappedFound
  have cellEq := Option.some.inj mappedFound
  subst mappedCell
  have targetRelated := cellRelation.live_of_eq_true live
  have semanticEq := targetRelated.decLocationFuel_persistent_eq persistent
    runtime location found fuel
  have runtimeEq : runtime = nextRuntime :=
    Except.ok.inj (semanticEq.symm.trans semanticOperation)
  subst nextRuntime
  have concreteFuel :=
    targetRelated.decrementReferenceOnceFuel_persistent_eq persistent fuel check
      witness.closureDescriptors
  have success : DecrementOnceSuccess (fuel + 1) state witness runtime address
      check state store :=
    ⟨concreteFuel, related, memoryRelated, canonicalHeaders,
      MappedPayloadFrameTransport.refl state witness⟩
  apply installation.terminatesWith_of_success_wp checkWord tail
  apply installation.wp_body_of_decrementOnceProgram
  · intros
    simp
  · intro lastTarget
    have execution :=
      (FirTalos.Concrete.ResidentRelease.LiveHeapRel.decrementOnceProgram_persistent_refines
        (module := module) (env := env)
        (descriptors := witness.closureDescriptors)
        (lastReference := lastTarget) related memoryRelated canonicalHeaders
          mapped found live persistent check checkWord).2.2.2.2.2
    apply Wasm.wp.conseq _ execution
    intro continuation returned
    subst continuation
    exact ⟨state, store, success, rfl⟩

/-- First installed production-call refinement theorem.  For an ordinary
represented object with more than one owner, the public generated helper call
performs the same single decrement in concrete memory and FIR ownership
semantics, preserves the heap relation, returns no values, and leaves the
caller's operand tail unchanged. -/
theorem LiveHeapRel.terminatesWith_installedDecrementAboveOne
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {descriptors : Array (Array Fir.Wasm.AbiKind)}
    (installation :
      DecrementOnceInstallation sourceModule module descriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false)
    (oneLt : 1 < cell.rc) (check : Bool) (checkWord : UInt32)
    (tail : List Wasm.Value) :
    let object := UInt32.ofNat address.value
    let nextCount := UInt32.ofNat (cell.rc - 1)
    let finalStore := ResidentMemoryRel.write32Store store
      (object + UInt32.ofNat headerRefCountOffset) nextCount
    ∃ header result nextRuntime,
      state.readLiveHeader address = .ok header ∧
      decrementReferenceOnce state address check descriptors = .ok result ∧
      Fir.LeanIR.Impure.decValueOnce runtime (.object (.heap location)) check =
        .ok nextRuntime ∧
      LiveHeapRel result witness nextRuntime ∧
      CanonicalMappedHeadersRel result witness ∧
      ResidentMemoryRel result finalStore.mem ∧
      Wasm.TerminatesWith env module installation.index store
        ([.i32 checkWord, .i32 object] ++ tail)
        (fun final values => final = finalStore ∧ values = tail) := by
  dsimp only
  obtain ⟨header, result, nextRuntime, headerRead, concreteOperation,
      semanticOperation, finalRelated, canonicalAfter, finalMemory, _⟩ :=
    FirTalos.Concrete.ResidentRelease.LiveHeapRel.decrementOnceProgram_aboveOne_refines
      (module := module) (env := env) related (descriptors := descriptors)
      (persistentProgram := persistentReleaseProgram)
      (lastReference := []) memoryRelated canonicalHeaders mapped found
        live ordinary oneLt check checkWord
  let object := UInt32.ofNat address.value
  let nextCount := UInt32.ofNat (cell.rc - 1)
  let finalStore := ResidentMemoryRel.write32Store store
    (object + UInt32.ofNat headerRefCountOffset) nextCount
  have coreWP : ∀ lastTarget, Wasm.wp module
      (decrementOnceProgram persistentReleaseProgram lastTarget)
      (fun continuation => continuation = .Return finalStore []) store
      (decrementEntry object checkWord) env := by
    intro lastTarget
    obtain ⟨_, _, _, _, _, _, _, _, _, execution⟩ :=
      FirTalos.Concrete.ResidentRelease.LiveHeapRel.decrementOnceProgram_aboveOne_refines
        (module := module) (env := env) related (descriptors := descriptors)
        (persistentProgram := persistentReleaseProgram)
        (lastReference := lastTarget) memoryRelated canonicalHeaders mapped
          found live ordinary oneLt check checkWord
    exact execution
  have called :=
    installation.terminatesWith_of_decrementOnceProgram_return_wp
      object checkWord tail coreWP
  exact ⟨header, result, nextRuntime, headerRead, concreteOperation,
    semanticOperation, finalRelated, canonicalAfter, finalMemory, called⟩

/-- Fuel-indexed installed-call refinement for an ordinary shared object.
The physical update is the same single reference-count store at every
positive fuel budget; the common postcondition additionally retains the
payload frame required by a surrounding ownership fold. -/
theorem LiveHeapRel.terminatesWith_installedDecrementAboveOneFuel
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell} {fuel : Nat}
    (installation : DecrementOnceInstallation sourceModule module
      witness.closureDescriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false) (oneLt : 1 < cell.rc)
    (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (tail : List Wasm.Value) :
    Wasm.TerminatesWith env module installation.index store
      ([.i32 checkWord, .i32 (UInt32.ofNat address.value)] ++ tail)
      (fun final values =>
        (∃ result,
          DecrementOnceSuccess (fuel + 1) state witness nextRuntime address
            check result final) ∧
        values = tail) := by
  obtain ⟨mappedCell, mappedFound, cellRelation⟩ :=
    related.concreteToSemantic location address mapped
  rw [found] at mappedFound
  have cellEq := Option.some.inj mappedFound
  subst mappedCell
  have targetRelated := cellRelation.live_of_eq_true live
  obtain ⟨header, headerRead, _, notPromoted, persistent, refCount⟩ :=
    targetRelated.ownershipHeader
  have headerOrdinary : header.persistent = false :=
    persistent.trans ordinary
  have concreteEq :=
    Fir.Wasm.Concrete.decrementReferenceOnceFuel_above_one_eq_public
      headerRead notPromoted headerOrdinary cell.rc refCount oneLt
        (related.finiteRefCounts location cell found live) fuel check
        witness.closureDescriptors
  obtain ⟨result, branchRuntime, concreteFuel, semanticFuel, finalRelated,
      _capacity, payloadFrame⟩ :=
    related.decrementReferenceOnceFuel_refines_above_one_with_payload_frame
      (descriptors := witness.closureDescriptors) mapped found live ordinary
        oneLt fuel check
  have runtimeEq : branchRuntime = nextRuntime :=
    Except.ok.inj (semanticFuel.symm.trans semanticOperation)
  subst branchRuntime
  have concretePublic :
      decrementReferenceOnce state address check witness.closureDescriptors =
        .ok result := by
    rw [← concreteEq]
    exact concreteFuel
  let object := UInt32.ofNat address.value
  let nextCount := UInt32.ofNat (cell.rc - 1)
  let finalStore := ResidentMemoryRel.write32Store store
    (object + UInt32.ofNat headerRefCountOffset) nextCount
  obtain ⟨_publicHeader, publicResult, _publicRuntime, _publicHeaderRead,
      publicConcrete, _publicSemantic, _publicRelated, canonicalAfter,
      finalMemory, _physicalExecution⟩ :=
    FirTalos.Concrete.ResidentRelease.LiveHeapRel.decrementOnceProgram_aboveOne_refines
      (module := module) (env := env)
      (descriptors := witness.closureDescriptors)
      (persistentProgram := persistentReleaseProgram) (lastReference := [])
      related memoryRelated canonicalHeaders mapped found live ordinary oneLt
        check checkWord
  have publicEq : publicResult = result :=
    Except.ok.inj (publicConcrete.symm.trans concretePublic)
  subst publicResult
  have success : DecrementOnceSuccess (fuel + 1) state witness nextRuntime
      address check result finalStore :=
    ⟨concreteFuel, finalRelated, finalMemory, canonicalAfter, payloadFrame⟩
  apply installation.terminatesWith_of_success_wp checkWord tail
  apply installation.wp_body_of_decrementOnceProgram
  · intros
    simp
  · intro lastTarget
    obtain ⟨_header, _result, _runtime, _headerRead, _concrete,
        _semantic, _related, _canonical, _memory, execution⟩ :=
      FirTalos.Concrete.ResidentRelease.LiveHeapRel.decrementOnceProgram_aboveOne_refines
        (module := module) (env := env)
        (descriptors := witness.closureDescriptors)
        (persistentProgram := persistentReleaseProgram)
        (lastReference := lastTarget) related memoryRelated canonicalHeaders
          mapped found live ordinary oneLt check checkWord
    apply Wasm.wp.conseq _ execution
    intro continuation returned
    subst continuation
    exact ⟨result, finalStore, success, rfl⟩

/-- Public installed-call refinement for a count-one constructor.  Every
returned resident store is related to the concrete and semantic decrement
outcome, and the caller operand tail is unchanged. -/
theorem LiveHeapRel.terminatesWith_installedDecrementConstructor
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {info : Lean.Compiler.LCNF.CtorInfo}
    {fieldKinds : Array Fir.Wasm.AbiKind}
    {semantic : Fir.LeanIR.Impure.ConstructorObject} {header : Header}
    {fuel : Nat}
    (installation : DecrementOnceInstallation sourceModule module
      witness.closureDescriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false) (one : cell.rc = 1)
    (descriptor : witness.descriptors.lookup? address =
      some (.constructor info fieldKinds))
    (objectEq : cell.object = .ctor semantic)
    (objectRelated :
      ConstructorObjectRel state witness address info fieldKinds semantic)
    (headerRead : state.readLiveHeader address = .ok header)
    (headerKind : header.kind = .constructor)
    (refCount : header.refCount.toNat = cell.rc)
    (persistent : header.persistent = cell.persistent)
    (withinLimit : info.size ≤
      Fir.Wasm.Emit.ResidentRelease.constructorFieldLimit)
    (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (step : ResidentOwnershipStep env module installation.index fuel witness)
    (releaseRun : Wasm.TerminatesWith env module
      installation.releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = []))
    (tail : List Wasm.Value) :
    Wasm.TerminatesWith env module installation.index store
      ([.i32 checkWord, .i32 (UInt32.ofNat address.value)] ++ tail)
      (fun final values =>
        (∃ result,
          DecrementOnceSuccess (fuel + 1) state witness nextRuntime address
            check result final) ∧
        values = tail) := by
  apply installation.terminatesWith_of_success_wp checkWord tail
  exact LiveHeapRel.wp_installedDecrementConstructor installation related
    memoryRelated canonicalHeaders mapped found live ordinary one descriptor
    objectEq objectRelated headerRead headerKind refCount persistent
    withinLimit check checkWord semanticOperation step releaseRun

/-- Public installed-call refinement for a count-one closure.  Static
descriptor admission and recursive capture release are hidden behind the same
relational postcondition used by constructors. -/
theorem LiveHeapRel.terminatesWith_installedDecrementClosure
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {function : Lean.Name} {arity : Nat}
    {captureKinds : Array Fir.Wasm.AbiKind}
    {captures : Array Fir.LeanIR.Impure.Value} {header : Header}
    {fuel : Nat}
    (installation : DecrementOnceInstallation sourceModule module
      witness.closureDescriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false) (one : cell.rc = 1)
    (objectEq : cell.object = .closure function arity captures)
    (objectRelated : ClosureObjectRel state witness witness.closureDispatch
      witness.closureDescriptors address function arity captureKinds captures)
    (headerRead : state.readLiveHeader address = .ok header)
    (headerKind : header.kind = .closure)
    (descriptorLookup : witness.closureDescriptors.lookup? header.aux3 =
      some captureKinds)
    (descriptorTableFits :
      witness.closureDescriptors.size < UInt32.size)
    (fixedCount : header.aux2.toNat = captures.size)
    (extent : closureCaptureAddress address.value captures.size ≤
      state.heapCursor)
    (refCount : header.refCount.toNat = cell.rc)
    (persistent : header.persistent = cell.persistent)
    (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (step : ResidentOwnershipStep env module installation.index fuel witness)
    (releaseRun : Wasm.TerminatesWith env module
      installation.releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = []))
    (tail : List Wasm.Value) :
    Wasm.TerminatesWith env module installation.index store
      ([.i32 checkWord, .i32 (UInt32.ofNat address.value)] ++ tail)
      (fun final values =>
        (∃ result,
          DecrementOnceSuccess (fuel + 1) state witness nextRuntime address
            check result final) ∧
        values = tail) := by
  apply installation.terminatesWith_of_success_wp checkWord tail
  exact LiveHeapRel.wp_installedDecrementClosure installation related
    memoryRelated canonicalHeaders mapped found live ordinary one objectEq
    objectRelated headerRead headerKind descriptorLookup descriptorTableFits
    fixedCount extent refCount persistent check checkWord semanticOperation
    step releaseRun

/-- Public installed-call refinement for a count-one resident generic Array.
The live prefix is released recursively; retained capacity remains framed, and
the caller operand tail is unchanged. -/
theorem LiveHeapRel.terminatesWith_installedDecrementArray
    {host : Type} {sourceModule : Fir.Wasm.Module}
    {module : Wasm.Module} {env : Wasm.HostEnv host}
    {store : Wasm.Store host}
    {state : MemoryState} {witness : RefinementWitness}
    {runtime nextRuntime : Fir.LeanIR.Impure.RuntimeState}
    {location : Fir.LeanIR.Impure.Location} {address : Word32}
    {cell : Fir.LeanIR.Impure.HeapCell}
    {elements : Array Fir.LeanIR.Impure.Value} {capacity : Nat}
    {header : Header} {fuel : Nat}
    (installation : DecrementOnceInstallation sourceModule module
      witness.closureDescriptors)
    (related : LiveHeapRel state witness runtime)
    (memoryRelated : ResidentMemoryRel state store.mem)
    (canonicalHeaders : CanonicalMappedHeadersRel state witness)
    (mapped : witness.locations.lookup? location = some address)
    (found : Fir.LeanIR.Impure.findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (ordinary : cell.persistent = false) (one : cell.rc = 1)
    (descriptor : witness.descriptors.lookup? address = some (.array capacity))
    (objectEq : cell.object = .array elements capacity)
    (objectRelated :
      ResidentArrayObjectRel state witness address elements capacity header)
    (refCount : header.refCount.toNat = cell.rc)
    (persistent : header.persistent = cell.persistent)
    (check : Bool) (checkWord : UInt32)
    (semanticOperation :
      Fir.LeanIR.Impure.decLocationFuel (fuel + 1) runtime location =
        .ok nextRuntime)
    (step : ResidentOwnershipStep env module installation.index fuel witness)
    (releaseRun : Wasm.TerminatesWith env module
      installation.releaseHeaderIndex store
      [.i32 (UInt32.ofNat address.value)]
      (fun final values =>
        final = releaseHeaderStore store (UInt32.ofNat address.value) ∧
          values = []))
    (tail : List Wasm.Value) :
    Wasm.TerminatesWith env module installation.index store
      ([.i32 checkWord, .i32 (UInt32.ofNat address.value)] ++ tail)
      (fun final values =>
        (∃ result,
          DecrementOnceSuccess (fuel + 1) state witness nextRuntime address
            check result final) ∧
        values = tail) := by
  apply installation.terminatesWith_of_success_wp checkWord tail
  exact LiveHeapRel.wp_installedDecrementArray installation related
    memoryRelated canonicalHeaders mapped found live ordinary one descriptor
    objectEq objectRelated refCount persistent check checkWord
    semanticOperation step releaseRun

end ResidentRelease

end FirTalos.Concrete
