import FirTalos.HostedSteps

namespace FirTalos.OverflowLiteralProbe

open Fir.LeanIR Fir.LeanIR.Spec
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps
open Fir.Compiler.Contract

/-- Source strings have no semantic header-length guard. -/
theorem source_string_literal_succeeds (h : Spec.Heap .bits32) (value : String) :
    Spec.literal h (.str value) = .ok (Spec.alloc h (.string value)) := by
  rfl

theorem string_utf8_bytes_length (value : String) :
    (stringUtf8Bytes value).length = value.utf8ByteSize := by
  rfl

theorem source_string_charge_exceeds_floor (value : String)
    (tooLong : UInt32.size ≤ (stringUtf8Bytes value).length) :
    floorBytes < objectBytes (.string value) := by
  have sizeEq : wordModulus = UInt32.size := by decide
  have sourceLength : UInt32.size ≤ value.utf8ByteSize := by
    rw [← string_utf8_bytes_length]
    exact tooLong
  have requestAtLeastWord : wordModulus ≤ objectBytes (.string value) := by
    rw [show objectBytes (.string value) =
      headerBytes + 2 * value.utf8ByteSize + 24 by rfl]
    have headerPositive : 0 < headerBytes := by decide
    omega
  exact lt_of_lt_of_le (by decide : floorBytes < wordModulus) requestAtLeastWord

/-- Once the UTF-8 count is unrepresentable in the resident UInt32 header,
the exact aligned allocation exceeds the entire wasm32 address space. -/
theorem string_request_exceeds_address_space (value : String)
    (tooLong : UInt32.size ≤ (stringUtf8Bytes value).length) :
    wordModulus < Payload.bytes (.string value) := by
  have sizeEq : wordModulus = UInt32.size := by decide
  have headerPositive : 0 < headerBytes := by decide
  have rawLt : (stringUtf8Bytes value).length <
      headerBytes + (stringUtf8Bytes value).length := by omega
  calc
    wordModulus = UInt32.size := sizeEq
    _ ≤ (stringUtf8Bytes value).length := tooLong
    _ < headerBytes + (stringUtf8Bytes value).length := rawLt
    _ ≤ align8 (headerBytes + (stringUtf8Bytes value).length) := align8_ge _
    _ = Payload.bytes (.string value) := by rfl

theorem string_request_never_fits (value : String)
    (tooLong : UInt32.size ≤ (stringUtf8Bytes value).length) (cursor : Nat) :
    wordModulus - cursor < Payload.bytes (.string value) := by
  have request := string_request_exceeds_address_space value tooLong
  omega

/-- The production allocator fails at `uint32Field` before it asks the
allocator for the oversized aligned request. -/
theorem string_payload_is_header_overflow (value : String) (state : MemoryState)
    (tooLong : UInt32.size ≤ (stringUtf8Bytes value).length) :
    Payload.Overflow (.string value) state := by
  refine ⟨"string UTF-8 byte count", (stringUtf8Bytes value).length, tooLong, ?_⟩
  have countNotLt : ¬ (stringUtf8Bytes value).length < UInt32.size :=
    Nat.not_lt.mpr tooLong
  simp [Payload.run, allocateString, uint32Field, countNotLt, Bind.bind, Except.bind]

theorem string_payload_has_no_cut (value : String) (state : MemoryState)
    (tooLong : UInt32.size ≤ (stringUtf8Bytes value).length)
    (trace : Array Observed) (world step : Nat) :
    ¬ ∃ ev, Payload.Cut (.string value) state trace world step trace world ev := by
  intro impossible
  rcases impossible with ⟨ev, _, _, _, _, _, _, _, run⟩
  rcases string_payload_is_header_overflow value state tooLong with
    ⟨_, _, _, headerFailure⟩
  rw [headerFailure] at run
  cases run

/-- The actual resolved host step traps with the header-value failure, not
with the address-space failure consumed by `classifyHeapTrap`. -/
theorem string_literal_step_header_trap (value : String) (store : Wasm.Store Host)
    (tooLong : UInt32.size ≤ (stringUtf8Bytes value).length) :
    stringLiteralStep value store [] =
      trap (clearFailure store)
        (.runtime (.target (.memory
          (.headerValueOverflow "string UTF-8 byte count" (stringUtf8Bytes value).length)))) := by
  have countNotLt : ¬ (stringUtf8Bytes value).length < UInt32.size :=
    Nat.not_lt.mpr tooLong
  have allocation : allocateString (clearFailure store).host.runtime.heap value =
      .error (.target (.headerValueOverflow "string UTF-8 byte count"
        (stringUtf8Bytes value).length)) := by
    simp [allocateString, uint32Field, countNotLt, Bind.bind, Except.bind]
  simp [stringLiteralStep, allocation, ConcreteError.toTrap]

/-- Any Nat whose canonical limb count overflows the same header has a
source-successful literal. -/
theorem source_natural_literal_succeeds (h : Spec.Heap .bits32) (value : Nat) :
    ∃ h' v, Spec.literal h (.nat value) = .ok (h', v) := by
  by_cases immediate : value ≤ maxImmediatePayload
  · refine ⟨h, .object (.tagged value immediate), ?_⟩
    simp [Spec.literal, immediate, Spec.tag]
  · let allocation := Spec.alloc h (.natural value)
    exact ⟨allocation.1, allocation.2,
      by simp [Spec.literal, immediate, allocation, pure, Except.pure]⟩

private theorem natural_count_overflow_is_not_tagged (value : Nat)
    (tooManyLimbs : UInt32.size ≤ (naturalLimbs value).length) :
    ¬ value ≤ Fir.LeanIR.Impure.maxTaggedPayload := by
  intro immediate
  have belowWord64 : value < UInt64.size := by
    exact Nat.lt_of_le_of_lt immediate (by decide)
  have oneLimb : (naturalLimbs value).length = 1 := by
    simp [naturalLimbs, belowWord64]
  have sizeLeOne : UInt32.size ≤ 1 := by
    omega
  have sizeGtOne : 1 < UInt32.size := by decide
  omega

theorem natural_request_exceeds_address_space (value : Nat)
    (tooManyLimbs : UInt32.size ≤ (naturalLimbs value).length) :
    wordModulus < Payload.bytes (.natural value) := by
  have sizeEq : wordModulus = UInt32.size := by decide
  have notImmediate := natural_count_overflow_is_not_tagged value tooManyLimbs
  have rawLt : (naturalLimbs value).length <
      headerBytes + naturalLimbBytes * (naturalLimbs value).length := by
    simp [headerBytes, naturalLimbBytes]
    omega
  calc
    wordModulus = UInt32.size := sizeEq
    _ ≤ (naturalLimbs value).length := tooManyLimbs
    _ < headerBytes + naturalLimbBytes * (naturalLimbs value).length := rawLt
    _ ≤ align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) := align8_ge _
    _ = Payload.bytes (.natural value) := by
      simp [Payload.bytes, naturalAllocationBytes, notImmediate]

theorem natural_request_never_fits (value : Nat)
    (tooManyLimbs : UInt32.size ≤ (naturalLimbs value).length) (cursor : Nat) :
    wordModulus - cursor < Payload.bytes (.natural value) := by
  have request := natural_request_exceeds_address_space value tooManyLimbs
  omega

theorem natural_payload_is_header_overflow (value : Nat) (state : MemoryState)
    (tooManyLimbs : UInt32.size ≤ (naturalLimbs value).length) :
    Payload.Overflow (.natural value) state := by
  refine ⟨"natural limb count", (naturalLimbs value).length, tooManyLimbs, ?_⟩
  have notImmediate := natural_count_overflow_is_not_tagged value tooManyLimbs
  have countNotLt : ¬ (naturalLimbs value).length < UInt32.size :=
    Nat.not_lt.mpr tooManyLimbs
  simp [Payload.run, allocateNatural, notImmediate, uint32Field, countNotLt,
    Bind.bind, Except.bind]

theorem natural_payload_has_no_cut (value : Nat) (state : MemoryState)
    (tooManyLimbs : UInt32.size ≤ (naturalLimbs value).length)
    (trace : Array Observed) (world step : Nat) :
    ¬ ∃ ev, Payload.Cut (.natural value) state trace world step trace world ev := by
  intro impossible
  rcases impossible with ⟨ev, _, _, _, _, _, _, _, run⟩
  rcases natural_payload_is_header_overflow value state tooManyLimbs with
    ⟨_, _, _, headerFailure⟩
  rw [headerFailure] at run
  cases run

theorem natural_literal_step_header_trap (value : Nat) (store : Wasm.Store Host)
    (tooManyLimbs : UInt32.size ≤ (naturalLimbs value).length) :
    naturalLiteralStep value store [] =
      trap (clearFailure store)
        (.runtime (.target (.memory
          (.headerValueOverflow "natural limb count" (naturalLimbs value).length)))) := by
  have notImmediate := natural_count_overflow_is_not_tagged value tooManyLimbs
  have countNotLt : ¬ (naturalLimbs value).length < UInt32.size :=
    Nat.not_lt.mpr tooManyLimbs
  have allocation : allocateNatural (clearFailure store).host.runtime.heap value =
      .error (.target (.headerValueOverflow "natural limb count"
        (naturalLimbs value).length)) := by
    simp [allocateNatural, notImmediate, uint32Field, countNotLt,
      Bind.bind, Except.bind]
  simp [naturalLiteralStep, allocation, ConcreteError.toTrap]

#print axioms source_string_literal_succeeds
#print axioms string_utf8_bytes_length
#print axioms source_string_charge_exceeds_floor
#print axioms string_request_exceeds_address_space
#print axioms string_payload_is_header_overflow
#print axioms string_payload_has_no_cut
#print axioms string_literal_step_header_trap
#print axioms source_natural_literal_succeeds
#print axioms natural_request_exceeds_address_space
#print axioms natural_payload_is_header_overflow
#print axioms natural_payload_has_no_cut
#print axioms natural_literal_step_header_trap

end FirTalos.OverflowLiteralProbe
