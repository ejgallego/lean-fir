import FirBlueprint.Targets.ObjectPhysicalErasure
import FirBlueprint.Targets.ObjectBoundaryValues
import FirBlueprint.Targets.ObjectReturnKind
import FirBlueprint.Targets.UnifiedFragmentPreservationCore

/-! Post-consumption `ExecutionState` frame transport and shape-parametric
`RefinedReturnPost` / `readTag` derivation after `closureMatches` consumes the
singleton closure at `ObjectBoundary.Shape`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem allObjectFields_consumed (a b : UInt64) :
    FirBlueprint.Targets.CoreFragment.AllObjectFields (pair a b).consumed := by
  intro id cell ctor member objectEq
  simp only [pair, Invocation.consumed, List.mem_singleton, Prod.mk.injEq] at member
  rcases member with ⟨_, rfl⟩
  simp [semanticClosureCell] at objectEq

private theorem readTag_encodeImmediate (heap : MemoryState) (b : UInt64)
    (hb : b.toNat ≤ maxImmediatePayload) :
    readTag heap (Word32.encodeImmediate b.toNat hb) = .ok b := by
  unfold readTag
  rw [Word32.classify_encodeImmediate]
  simp only [Word32.decode_encodeImmediate]
  change Except.ok (UInt64.ofNat b.toNat) = Except.ok b
  rw [UInt64.ofNat_toNat]

/-- Transport `ExecutionState` across a closure-consuming match step that
preserves the store frame and heap cursor while refining `(pair a b).consumed`
under the same witness `w`. -/
theorem consumed_executionState
    {provider : ConcreteExternalImpl} {a b : UInt64}
    {st next : Wasm.Store Host} {w : RefinementWitness}
    (state : ExecutionState provider ((pair a b).liveHeap 1) st w 0)
    (frame : ClosureMatchStoreFrame st next)
    (cursor : next.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor)
    (related : ConcreteRuntimeRel next.host.runtime w (pair a b).consumed) :
    ExecutionState provider (pair a b).consumed next w 0 := by
  rcases frame with ⟨_, _, externalsEq, dispatchEq, descriptorsEq, failureClear⟩
  exact {
    related := related
    objects := allObjectFields_consumed a b
    installed := externalsEq.trans state.installed
    clear := failureClear
    tables := ⟨state.tables.dispatch.trans dispatchEq.symm,
      descriptorsEq.trans state.tables.descriptors⟩
    budget := ⟨cursor.symm ▸ state.budget.cursorPositive,
      cursor.symm ▸ state.budget.endWithinAddressSpace⟩ }

variable (s : Shape)

/-- From the post-consumption `ExecutionState` for `(pair a b).consumed`, any
`Shape` (arbitrary `s.taggedBinder`), encodable immediate `b`, and caller stack
`tail` satisfy `RefinedReturnPost` at `kind s.taggedBinder` with the explicit
immediate word, and `readTag` decodes that word back to `b`. -/
theorem consumed_returnPost_of_executionState
    {provider : ConcreteExternalImpl} {a b : UInt64}
    {next : Wasm.Store Host} {w : RefinementWitness}
    (hb : b.toNat ≤ maxImmediatePayload) (tail : List Wasm.Value)
    (consumed : ExecutionState provider (pair a b).consumed next w 0) :
    RefinedReturnPost (pair a b).consumed (pair a b).answer (kind s.taggedBinder)
      tail next (.i32 (UInt32.ofNat (b.toNat * 2 + 1)) :: tail) ∧
    readTag next.host.runtime.heap (Word32.encodeImmediate b.toNat hb) = .ok b := by
  refine ⟨?_, readTag_encodeImmediate next.host.runtime.heap b hb⟩
  exact ⟨w, .i32 (UInt32.ofNat (b.toNat * 2 + 1)), consumed.related, consumed.clear,
    physicalValueRel_tagged_immediate w s.taggedBinder b hb, rfl⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
