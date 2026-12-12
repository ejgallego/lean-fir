import FirBlueprint.Targets.SignedEval

/-! Read validation Int operands through the production tag
and heap-integer decoders. Ordinary natural cells are not Ints. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.Signed

variable {rt : RuntimeState} {req : ExternalRequest} {res : ExternalResponse}
  {val : Value} {z : Int} {n : Nat} {payload : UInt64}


variable {heap : MemoryState} {w : RefinementWitness} {lane : LaneValue} {kind : AbiKind}

def readPayload (payload : UInt64) : Except ConcreteError Int :=
  if payload.toNat ≤ 4294967295 then .ok (signed payload.toNat)
  else .error (.source .expectedObject)

def read (heap : MemoryState) : LaneValue → Except ConcreteError Int
  | .word32 word => do
    if word.classify = .immediate then return ← readPayload (← readTag heap word)
    let header ← liftMemory (heap.readLiveHeader word)
    if header.isPromotedTag then return ← readPayload (← readTag heap word)
    readInteger heap word
  | _ => .error (.source .expectedObject)

theorem readTagged {word : Word32} (rel : LiveHeapRel heap w rt)
    (tag : TaggedReferenceRel w word payload) (valid : payload.toNat ≤ 4294967295) :
    read heap (.word32 word) = .ok (signed payload.toNat) := by
  have decoded := rel.readTaggedReferenceTag_refines tag
  cases tag with
  | immediate payload fits =>
    simp [read, Word32.classify_encodeImmediate, decoded, readPayload, valid, Bind.bind, Except.bind]
  | promoted found =>
    obtain ⟨header, headerRead, kind, persistent, _, marker, _, _⟩ :=
      (rel.promoted payload word found).header
    have address := (MemoryState.PrefixExtension.readLiveHeader_facts heap word header headerRead).1
    have self : (ObjectKind.natural == ObjectKind.natural) = true := by decide
    simp [read, address, decoded, headerRead, Header.isPromotedTag, kind, persistent,
      marker, self, liftMemory, Bind.bind, Except.bind, readPayload, valid]

theorem readHeap {word : Word32} {loc : Location} {cell : HeapCell}
    (rel : LiveHeapRel heap w rt) (mapped : HeapReferenceRel w word loc)
    (live : getLiveCell rt loc = .ok cell) (obj : cell.object = .integer z) :
    read heap (.word32 word) = .ok z := by
  cases mapped with
  | mapped found =>
    obtain ⟨actual, present, cellRel⟩ := rel.concreteToSemantic loc _ found
    have ok : actual = cell ∧ cell.live = true := by
      cases h : actual.live <;> simp [getLiveCell, present, h] at live
      exact ⟨live, live ▸ h⟩
    obtain ⟨rfl, alive⟩ := ok
    cases cellRel.live_of_eq_true alive with
    | integer _ eq admitted _ _ _ =>
      rw [obj] at eq
      cases eq
      have address := (MemoryState.PrefixExtension.readLiveHeader_facts
        heap word _ admitted.headerRead).1
      have diff : (ObjectKind.integer == ObjectKind.natural) = false := by decide
      simp [read, address, admitted.headerRead, admitted.headerKind, admitted.decoded,
        Header.isPromotedTag, diff, liftMemory, Bind.bind, Except.bind]
    | closure proof =>
      cases proof with
      | closure eq _ _ _ _ _ _ _ _ _ => rw [obj] at eq; contradiction
    | _ => grind

theorem read_refines (rel : LiveHeapRel heap w rt) (repr : ValueRel w kind lane val)
    (arg : Argument rt val z) : read heap lane = .ok z := by
  cases arg with
  | tag _ valid =>
    cases repr with
    | tagged tag => exact readTagged rel tag valid
    | tobject object => cases object with | tagged tag => exact readTagged rel tag valid
  | heap _ _ _ live obj =>
    cases repr with
    | object mapped => exact readHeap rel mapped live obj
    | tobject object => cases object with | heap mapped => exact readHeap rel mapped live obj

end FirBlueprint.Targets.Signed
