import FirBlueprint.Targets.BoxFrame

/-! Exact allocation boundary for concrete scalar boxing. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.AddressSpace.Writer

open UnifiedFragment.UnboxFrame.Entry (bytes bytes_eq)

variable {heap next : MemoryState} {x : BoxedScalar} {word : Word32}

private theorem cursor40 {kind persistent a b c d}
    (frontier : heap.FrontierInvariant)
    (ok : heap.allocateObject kind 8 persistent a b c d = .ok (next, word)) :
    next.heapCursor = heap.heapCursor + 40 := by
  obtain ⟨mid, step, _, eq, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ ok
  rw [eq, (MemoryState.allocate_spec _ _ _ _ step).cursor, align8_eq_of_mod_eq_zero _ frontier.cursorAligned]
  rfl

theorem cursor (frontier : heap.FrontierInvariant)
    (made : boxScalar heap x = .ok (next, word)) :
    next.heapCursor = heap.heapCursor + bytes x := by
  rw [bytes_eq]
  have small : maxImmediatePayload ≤ maxTaggedPayload := by decide
  simp only [boxScalar, Bool.and_eq_true, decide_eq_true_eq] at made
  split at made
  · rename_i tag
    unfold encodeTagged at made
    split at made
    · rename_i immediate
      cases made
      rw [ite_eq_left ⟨tag.1, immediate⟩, Nat.add_zero]
    · rename_i large
      obtain ⟨_, allocated, _, eq⟩ := allocatePromotedTag_decompose _ _ _ _ made
      rw [eq, ite_eq_right (fun h => large h.2)]
      exact cursor40 frontier allocated
  · rename_i heapOnly
    obtain ⟨_, allocated, _, eq⟩ := allocateBoxedScalar_decompose _ _ _ _ made
    rw [eq, ite_eq_right (fun h => heapOnly ⟨h.1, h.2.trans small⟩)]
    exact cursor40 frontier allocated

private theorem exhausted40 (frontier : heap.FrontierInvariant)
    (overflow : wordModulus < heap.heapCursor + 40) (kind : ObjectKind)
    (persistent : Bool) (a b c d : UInt32) :
    heap.allocateObject kind 8 persistent a b c d =
      .error (.addressSpaceExhausted (heap.heapCursor + 40)) := by
  have fail : heap.allocate (align8 (headerBytes + 8)) =
      .error (.addressSpaceExhausted (heap.heapCursor + 40)) := by
    change heap.allocate 40 = _
    rw [MemoryState.allocate, ite_eq_right (show ¬ 40 < headerBytes by decide)]
    dsimp only
    rw [align8_eq_of_mod_eq_zero _ frontier.cursorAligned, show align8 40 = 40 by rfl, ite_eq_left overflow]
    rfl
  simp [MemoryState.allocateObject, fail, Bind.bind, Except.bind]

theorem exhausted (frontier : heap.FrontierInvariant)
    (ok : heap.AddressSpaceBudget 0)
    (short : ¬ heap.AddressSpaceBudget (bytes x)) :
    boxScalar heap x = .error (.target (.addressSpaceExhausted (heap.heapCursor + 40))) := by
  have need : bytes x = 40 := by
    rw [bytes_eq] at short ⊢
    split at short
    · contradiction
    · rename_i h; rw [ite_eq_right h]
  have overflow : wordModulus < heap.heapCursor + 40 := by
    rw [need] at short
    exact Nat.lt_of_not_ge (fun h => short ⟨ok.1, h⟩)
  have err := exhausted40 frontier overflow
  simp only [boxScalar, Bool.and_eq_true, decide_eq_true_eq]
  split
  · rename_i tag
    have large : ¬ x.payload.toNat ≤ maxImmediatePayload := by
      intro small
      rw [bytes_eq, ite_eq_left ⟨tag.1, small⟩] at need
      contradiction
    rw [encodeTagged, dite_eq_right large]
    simp [allocatePromotedTag, err, liftMemory, ConcreteError.ofMemory, Bind.bind, Except.bind]
  · simp [allocateBoxedScalar, show target.semanticSlotBytes = 8 by rfl, err, liftMemory,
      ConcreteError.ofMemory, Bind.bind, Except.bind]

end FirBlueprint.Targets.AddressSpace.Writer
