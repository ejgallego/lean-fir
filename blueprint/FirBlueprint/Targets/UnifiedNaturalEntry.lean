import FirBlueprint.Targets.UnifiedNaturalAllocation

/-! Construct a concrete entry frame for two source-tagged natural inputs.

The target may promote either input to a heap object to represent its full
32-bit payload. The source values remain tagged, and the final address budget
is the caller's remaining charge after both input allocations. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.CoreFragment
open FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment

def taggedNatural (n : Nat) : Value := .object (.tagged (UInt64.ofNat n))

/-- Allocate two represented source naturals in a fresh module store.
The returned words are in source order. The concrete call stack reverses
them for the compiler's positive-arity entry convention. -/
theorem prepareNaturalPair (sym : Fir.Wasm.Module) (target : Wasm.Module)
    (a b cost : Nat)
    (space : heapBase +
      (naturalAllocationBytes a + naturalAllocationBytes b + cost) ≤ wordModulus)
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    let start := initialStore sym target unifiedProvider
    ∃ middle heap left right witness,
      allocateNatural start.host.runtime.heap a = .ok (middle, left) ∧
      allocateNatural middle b = .ok (heap, right) ∧
      heap.heapCursor = heapBase + naturalAllocationBytes a + naturalAllocationBytes b ∧
      ValueRel witness .tobject (.word32 left) (taggedNatural a) ∧
      ValueRel witness .tobject (.word32 right) (taggedNatural b) ∧
      ExecutionState unifiedProvider {} (replaceHeap start heap) witness cost := by
  obtain ⟨mid, heap, l, r, w, first, second, cur, left, right, state, _, _⟩ :=
    marshalPair sym target a b cost space
  have ta := Nat.le_trans ha (show 4294967295 ≤ maxTaggedPayload by decide)
  have tb := Nat.le_trans hb (show 4294967295 ≤ maxTaggedPayload by decide)
  refine ⟨mid, heap, l, r, w, first, second, cur, ?_, ?_, ?_⟩
  · simpa [pairLeft, literal, ta, taggedNatural] using left
  · simpa [pairRight, literal, ta, tb, taggedNatural] using right
  · simpa [pairRuntime, literal, ta, tb] using state

end FirBlueprint.Targets.UnifiedFragment
