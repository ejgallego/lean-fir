import FirBlueprint.Targets.NatAddPreservation

/-! Exact address-space cost of the allocator used by the Nat.add provider. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.NatAddRun

variable {heap next : MemoryState} {word : Word32} {n : Nat}

private theorem cursorAt {kind size persistent a b c d}
    (frontier : heap.FrontierInvariant)
    (ok : heap.allocateObject kind size persistent a b c d = .ok (next, word)) :
    next.heapCursor = heap.heapCursor + align8 (headerBytes + size) := by
  obtain ⟨mid, step, _, eq, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ ok
  rw [eq, (MemoryState.allocate_spec _ _ _ _ step).cursor,
    align8_eq_of_mod_eq_zero _ frontier.cursorAligned, align8_eq_of_mod_eq_zero _ (align8_mod _)]

theorem cursor (frontier : heap.FrontierInvariant)
    (made : allocateNatural heap n = .ok (next, word)) :
    next.heapCursor = heap.heapCursor + naturalAllocationBytes n := by
  unfold naturalAllocationBytes
  split
  · rename_i tagged
    have round : (UInt64.ofNat n).toNat = n :=
      UInt64.toNat_ofNat_of_lt' (lt_of_le_of_lt tagged (by decide : maxTaggedPayload < UInt64.size))
    rw [allocateNatural, ite_eq_left tagged, encodeTagged] at made
    split at made
    · rename_i immediate
      cases made
      rw [ite_eq_left (round ▸ immediate), Nat.add_zero]
    · rename_i large
      rw [round] at large
      obtain ⟨_, allocated, _, eq⟩ := allocatePromotedTag_decompose _ _ _ _ made
      rw [eq, ite_eq_right large]
      exact cursorAt frontier allocated
  · rename_i large
    obtain ⟨_, _, _, allocated, _, eq⟩ := allocateNatural_heap_decompose _ _ _ _ (Nat.lt_of_not_ge large) made
    rw [eq]
    exact cursorAt frontier allocated

private theorem full (frontier : heap.FrontierInvariant)
    (size : Nat) (overflow : wordModulus < heap.heapCursor + align8 (headerBytes + size))
    (kind : ObjectKind) (persistent : Bool) (a b c d : UInt32) :
    heap.allocateObject kind size persistent a b c d =
      .error (.addressSpaceExhausted (heap.heapCursor + align8 (headerBytes + size))) := by
  have fail : heap.allocate (align8 (headerBytes + size)) =
      .error (.addressSpaceExhausted (heap.heapCursor + align8 (headerBytes + size))) := by
    have enough : ¬align8 (headerBytes + size) < headerBytes := by unfold align8; omega
    rw [MemoryState.allocate, ite_eq_right enough]
    dsimp only
    rw [align8_eq_of_mod_eq_zero _ frontier.cursorAligned,
      align8_eq_of_mod_eq_zero _ (align8_mod _), ite_eq_left overflow]
    rfl
  simp [MemoryState.allocateObject, fail, Bind.bind, Except.bind]

def failedRequest (heap : MemoryState) (n : Nat) : MemoryError :=
  if n ≤ maxTaggedPayload ∨ (naturalLimbs n).length < UInt32.size then
    .addressSpaceExhausted (heap.heapCursor + naturalAllocationBytes n)
  else
    .headerValueOverflow "natural limb count" (naturalLimbs n).length

theorem exhausted (frontier : heap.FrontierInvariant)
    (ok : heap.AddressSpaceBudget 0)
    (short : ¬ heap.AddressSpaceBudget (naturalAllocationBytes n)) :
    allocateNatural heap n = .error (.target (failedRequest heap n)) := by
  have overflow : wordModulus < heap.heapCursor + naturalAllocationBytes n :=
    Nat.lt_of_not_ge (fun h => short ⟨ok.1, h⟩)
  rw [allocateNatural, failedRequest]
  by_cases tagged : n ≤ maxTaggedPayload
  · have large : ¬ n ≤ maxImmediatePayload := by
      intro small
      rw [naturalAllocationBytes, ite_eq_left tagged, ite_eq_left small] at short
      contradiction
    have round : (UInt64.ofNat n).toNat = n :=
      UInt64.toNat_ofNat_of_lt' (lt_of_le_of_lt tagged (by decide : maxTaggedPayload < UInt64.size))
    rw [ite_eq_left tagged, ite_eq_left (Or.inl tagged), encodeTagged, dite_eq_right (by rwa [round])]
    rw [naturalAllocationBytes, ite_eq_left tagged, ite_eq_right large] at overflow ⊢
    have err := full frontier 8 overflow .natural true promotedTagMarker 1 0 0
    simp [allocatePromotedTag, err, liftMemory, ConcreteError.ofMemory, Bind.bind, Except.bind]
    rfl
  · rw [ite_eq_right tagged]
    rw [naturalAllocationBytes, ite_eq_right tagged] at overflow ⊢
    have err := full frontier (target.semanticSlotBytes * (naturalLimbs n).length) overflow .natural false bigNaturalMarker
    by_cases count : (naturalLimbs n).length < UInt32.size
    · rw [ite_eq_left (Or.inr count)]
      simp [uint32Field, count, err, liftMemory, ConcreteError.ofMemory, Bind.bind, Except.bind]
    · rw [ite_eq_right (not_or.mpr ⟨tagged, count⟩)]
      simp [uint32Field, count, Bind.bind, Except.bind]


theorem operandWidth {w rt lane v}
    (heapRelated : LiveHeapRel heap w rt)
    (valueRelated : ValueRel w .tobject lane v)
    (operand : NatArgument rt v n) :
    (naturalLimbs n).length ≤ 536870907 := by
  cases operand with
  | tagged payload =>
    by_cases zero : payload.toNat = 0
    · rw [zero, naturalLimbs]; decide
    · have range : payload.toNat < UInt64.size := payload.toBitVec.isLt
      have size := naturalLimbs_length_eq_of_pow_bounds (value := payload.toNat) (width := 1)
        (by decide) (by simp; omega) (by simpa using range)
      omega
  | heap location cell n live obj =>
    cases valueRelated with
    | tobject repr =>
      cases repr with
      | heap mapped =>
        have found : findCell? rt.heap location = some cell ∧ cell.live = true := by
          cases read : findCell? rt.heap location with
          | none => simp [getLiveCell, read] at live
          | some c =>
            cases h : c.live <;> simp [getLiveCell, read, h] at live
            subst c
            exact ⟨rfl, h⟩
        obtain ⟨header, admitted⟩ :=
          heapRelated.naturalValidatorAdmission mapped found.1 found.2 obj
        have extent : header.allocationBytes.toNat = 32 + 8 * (naturalLimbs n).length :=
          admitted.allocationBytes
        have width : header.allocationBytes.toNat < 4294967296 :=
          header.allocationBytes.toBitVec.isLt
        omega

theorem sumWidth (a b : Nat) :
    (naturalLimbs (a + b)).length ≤
      max (naturalLimbs a).length (naturalLimbs b).length + 1 := by
  by_cases zero : a + b = 0
  · rw [zero, naturalLimbs]
    simp
  let m := max (naturalLimbs a).length (naturalLimbs b).length
  have ha := naturalLimbsValue_lt_pow_length (naturalLimbs a)
  have hb := naturalLimbsValue_lt_pow_length (naturalLimbs b)
  rw [naturalLimbs_value] at ha hb
  have la : a < UInt64.size ^ m := ha.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  have lb : b < UInt64.size ^ m := hb.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  have upper : a + b < UInt64.size ^ (m + 1) := by
    rw [Nat.pow_succ]
    exact Nat.lt_of_lt_of_le (show a + b < UInt64.size ^ m * 2 by omega)
      (Nat.mul_le_mul_left _ (by decide))
  have lower := (naturalLimbs_pow_bounds (a + b) (by omega)).1
  change _ ≤ m + 1
  by_contra larger
  have exponent : m + 1 ≤ (naturalLimbs (a + b)).length - 1 := by omega
  exact Nat.not_lt_of_ge ((Nat.pow_le_pow_right (by decide) exponent).trans lower) upper


theorem overflow {w rt u v l r a b}
    (heapRelated : LiveHeapRel heap w rt)
    (left : ValueRel w .tobject l u) (right : ValueRel w .tobject r v)
    (ua : NatArgument rt u a) (vb : NatArgument rt v b)
    (valid : heap.AddressSpaceBudget 0)
    (short : ¬heap.AddressSpaceBudget (naturalAllocationBytes (a + b))) :
    allocateNatural heap (a + b) =
      .error (.target (.addressSpaceExhausted (heap.heapCursor + naturalAllocationBytes (a + b)))) := by
  have ha := operandWidth heapRelated left ua
  have hb := operandWidth heapRelated right vb
  have add := sumWidth a b
  have count : (naturalLimbs (a + b)).length < UInt32.size := by
    change _ < 4294967296
    omega
  rw [exhausted heapRelated.frontier valid short, failedRequest, ite_eq_left (Or.inr count)]

end FirBlueprint.Targets.NatAddRun
