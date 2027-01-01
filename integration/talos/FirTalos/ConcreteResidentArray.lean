module

public import Fir.Wasm.Emit.ResidentArray
public import Fir.Wasm.Concrete.ArrayAdmissionCorrectness
public import Fir.Wasm.Concrete.ArrayMutationCorrectness
public import FirTalos.ConcreteResidentBigNumeric
public import FirTalos.ConcreteResidentPrimitives
public import FirTalos.ConcreteResidentRelease

@[expose] public section

namespace FirTalos.Concrete

open Fir.Wasm
open Fir.LeanIR.Impure
open Fir.Wasm.Concrete

/-!
# Resident trusted-Array refinement

This module connects W7's production trusted Array helpers to W6's concrete
heap relation.  The first boundary below isolates the optimization shared by
`Array.uset`, `Array.set`, and `Array.set!`: a valid live ordinary Array whose
semantic reference count is one has the exact physical header word `1`, so the
trusted helper takes its in-place replacement arm and returns before the
deferred capacity load.
-/

namespace ResidentArray

/-- Proof-side spelling of W7's constant-time live-element address
calculation.  The symbolic identifiers are supplied by the closed production
function so this definition is shared by all three trusted aliases. -/
def elementAddressSourceProgram (array index cursor : Lean.FVarId) :
    List Fir.Wasm.Instruction :=
  [.localGet index, .localSet cursor] ++
    ResidentPrimitives.scale4Source cursor cursor ++ [
    .localGet array,
    .i32Const .uint32 (UInt32.ofNat headerBytes),
    .i32Add,
    .localGet cursor,
    .i32Add,
    .localSet cursor]

/-- Source spelling of the Array logical-size header load. -/
def loadArraySizeSourceProgram (array size : Lean.FVarId) :
    List Fir.Wasm.Instruction := [
  .localGet array,
  .i32Load .uint32 (UInt32.ofNat headerAux1Offset),
  .localSet size]

/-- Talos spelling of W7's constant-time live-element address calculation.
The scale primitive is shared with resident Nat/BigNumeric rather than proved
again instruction by instruction. -/
def elementAddressProgram (arrayIndex indexIndex cursorIndex : Nat) :
    Wasm.Program :=
  [.localGet indexIndex, .localSet cursorIndex] ++
    ResidentPrimitives.scale4Program cursorIndex cursorIndex ++ [
    .localGet arrayIndex,
    .const (UInt32.ofNat headerBytes),
    .add,
    .localGet cursorIndex,
    .add,
    .localSet cursorIndex]

/-- Talos spelling of the Array logical-size header load. -/
def loadArraySizeProgram (arrayIndex sizeIndex : Nat) : Wasm.Program := [
  .localGet arrayIndex,
  .load32 (UInt32.ofNat headerAux1Offset),
  .localSet sizeIndex]

/-- Exact modular address produced by `elementAddressProgram`. -/
def elementAddressWord (array index : UInt32) : UInt32 :=
  array + UInt32.ofNat headerBytes + ResidentPrimitives.scale4Word index

/-- On W6 mathematical addresses, the modular result is the exact resident
Array low-word slot address. -/
theorem elementAddressWord_ofNat (address index : Nat) :
    elementAddressWord (UInt32.ofNat address) (UInt32.ofNat index) =
      UInt32.ofNat
        (address + headerBytes + target.semanticSlotBytes * index) := by
  unfold elementAddressWord
  rw [ResidentPrimitives.scale4Word_eq_mul4]
  simp [target]

/-- A resident Array payload replacement preserves canonical raw headers for
every mapped allocation.  The target uses the exact-word payload-write lemma;
all other allocations are framed by descriptor disjointness. -/
theorem ResidentRelease.CanonicalMappedHeadersRel.writeResidentArrayElementRaw
    {state result : MemoryState} {witness : RefinementWitness}
    {runtime : RuntimeState} {location : Location} {address word : Word32}
    {elements : Array Value} {capacity : Nat} {header : Header}
    (canonical : ResidentRelease.CanonicalMappedHeadersRel state witness)
    (heapRelated : LiveHeapRel state witness runtime)
    (mapped : witness.locations.lookup? location = some address)
    (descriptorFound : witness.descriptors.lookup? address =
      some (.array capacity))
    (objectRelated :
      ResidentArrayObjectRel state witness address elements capacity header)
    (index : Nat) (indexValid : index < elements.size)
    (value : Value)
    (valueRelated : ValueRel witness .tobject (.word32 word) value)
    (operation :
      writeResidentArrayElementRaw state address index word = .ok result) :
    ResidentRelease.CanonicalMappedHeadersRel result witness := by
  obtain ⟨generated, generatedOperation, frame, _finalValid,
      _finalObject⟩ :=
    objectRelated.writeElementRaw_targetFrame heapRelated.frontier index value
      word indexValid valueRelated
  have generatedEq : generated = result := by
    exact Except.ok.inj (generatedOperation.symm.trans operation)
  subst generated
  have exactBefore : Header.ExactWords state.memory address header :=
    canonical mapped header objectRelated.headerRead
  have exactAfter : Header.ExactWords result.memory address header :=
    objectRelated.writeElementRaw_exactWords heapRelated.frontier exactBefore
      index word indexValid operation
  have rawRead : Header.read state.memory address = .ok header :=
    (MemoryState.PrefixExtension.readLiveHeader_facts state address header
      objectRelated.headerRead).2.1
  intro nextLocation nextAddress nextMapped
  exact (ResidentRelease.CanonicalMappedHeadersRel.ofTargetMutation
    (before := state) (after := result) (witness := witness)
    (targetAddress := address) (targetDescriptor := .array capacity)
    (targetHeader := header) (canonical := canonical)
    (related := heapRelated) (targetFound := descriptorFound)
    (targetRead := rawRead) (targetLive := objectRelated.headerRead)
    (frame := frame) (targetExactAfter := exactAfter)) nextMapped

/-- Semantic and concrete admission shared by both trusted Array mutation
arms.  It contains no compiler certificate: every field is runtime state
already needed by the whole-heap refinement and ownership proofs. -/
structure TrustedArrayAdmission
    (state : MemoryState) (witness : RefinementWitness)
    (runtime : RuntimeState) (location : Location) (address : Word32)
    (cell : HeapCell) (elements : Array Value) (capacity : Nat) : Prop where
  heapRelated : LiveHeapRel state witness runtime
  canonicalHeaders :
    ResidentRelease.CanonicalMappedHeadersRel state witness
  mapped : witness.locations.lookup? location = some address
  found : findCell? runtime.heap location = some cell
  live : cell.live = true
  objectEq : cell.object = .array elements capacity
  descriptor : witness.descriptors.lookup? address = some (.array capacity)

/-- Semantic specialization selecting the trusted in-place mutation arm. -/
structure TrustedExclusiveAdmission
    (state : MemoryState) (witness : RefinementWitness)
    (runtime : RuntimeState) (location : Location) (address : Word32)
    (cell : HeapCell) (elements : Array Value) (capacity : Nat) : Prop extends
    TrustedArrayAdmission state witness runtime location address cell elements
      capacity where
  ordinary : cell.persistent = false
  exclusive : cell.rc = 1

/-- Semantic specialization selecting the unchanged shared/persistent
copy-on-write arm.  Persistent Arrays have count zero; ordinary shared Arrays
have a count greater than one, and this one condition covers both cases. -/
structure TrustedNonexclusiveAdmission
    (state : MemoryState) (witness : RefinementWitness)
    (runtime : RuntimeState) (location : Location) (address : Word32)
    (cell : HeapCell) (elements : Array Value) (capacity : Nat) : Prop extends
    TrustedArrayAdmission state witness runtime location address cell elements
      capacity where
  nonexclusive : cell.rc ≠ 1

end ResidentArray

end FirTalos.Concrete
