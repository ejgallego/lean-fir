module

public import Fir.Wasm.Emit.ResidentRelease
public import Fir.Wasm.Concrete.OwnershipFrameCorrectness
public import Fir.Wasm.Concrete.PayloadMutationFrameCorrectness
public import FirTalos.ConcreteResidentAllocator
public import FirTalos.ConcreteResidentMemory
public import FirTalos.Correctness.Adapter
public import FirTalos.Correctness.Function
public import Interpreter.Wasm.Wp.Loop
public import Interpreter.Wasm.Wp.Tactic
import all Fir.Wasm.Emit.ResidentRelease

@[expose] public section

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
      fin_cases index <;> simp [FirTalos.findFVar?,
        Fir.Wasm.Emit.ResidentRelease.objectParam, Fir.Wasm.Emit.ResidentRelease.checkParam,
        Fir.Wasm.Emit.ResidentRelease.addressLocal, Fir.Wasm.Emit.ResidentRelease.kindLocal,
        Fir.Wasm.Emit.ResidentRelease.countLocal,
        Fir.Wasm.Emit.ResidentRelease.captureCountLocal,
        Fir.Wasm.Emit.ResidentRelease.descriptorLocal,
        Fir.Wasm.Emit.ResidentRelease.refCountLocal, Fir.Wasm.Emit.ResidentRelease.flagsLocal,
        Fir.Wasm.Emit.ResidentRelease.markerLocal,
        Fir.Wasm.Emit.ResidentRelease.arrayCursorLocal,
        Fir.Wasm.Emit.ResidentRelease.arrayIndexLocal]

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
      fin_cases index <;> simp [FirTalos.findFVar?,
        Fir.Wasm.Emit.ResidentRelease.objectParam, Fir.Wasm.Emit.ResidentRelease.checkParam,
        Fir.Wasm.Emit.ResidentRelease.addressLocal, Fir.Wasm.Emit.ResidentRelease.kindLocal,
        Fir.Wasm.Emit.ResidentRelease.countLocal,
        Fir.Wasm.Emit.ResidentRelease.captureCountLocal,
        Fir.Wasm.Emit.ResidentRelease.descriptorLocal,
        Fir.Wasm.Emit.ResidentRelease.refCountLocal, Fir.Wasm.Emit.ResidentRelease.flagsLocal,
        Fir.Wasm.Emit.ResidentRelease.markerLocal,
        Fir.Wasm.Emit.ResidentRelease.arrayCursorLocal,
        Fir.Wasm.Emit.ResidentRelease.arrayIndexLocal]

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

/-- One recursively owned payload release.  The child word is loaded from the
parent payload and passed to `fir_dec_once` with physical check word one. -/
def releaseChildProgramAt (stride decrementIndex index : Nat) : Wasm.Program := [
  .localGet addressIndex,
  .load32 (UInt32.ofNat (headerBytes + stride * index)),
  .const 1,
  .call decrementIndex]

/-- Direct sequential traversal used by closure descriptors. -/
def releaseChildrenProgramAt (stride decrementIndex : Nat) : List Nat → Wasm.Program
  | [] => []
  | index :: rest =>
      releaseChildProgramAt stride decrementIndex index ++
        releaseChildrenProgramAt stride decrementIndex rest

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

end ResidentRelease

end FirTalos.Concrete
