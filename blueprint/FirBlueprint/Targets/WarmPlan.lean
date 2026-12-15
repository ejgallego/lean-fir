import FirBlueprint.Targets.WarmCost
open Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- Exactly one promoted-tag allocation when the word cannot carry the
payload itself. -/
def tagBytes (payload : UInt64) : Nat :=
  if payload.toNat ≤ maxImmediatePayload then 0 else align8 (headerBytes + 8)

/-- An embedding may share the encoding of two equal arguments. The
alternative embeds them independently, even when their values agree. -/
def prepareTags (initial : MemoryState) (share : Bool) (a b : UInt64) :
    Except ConcreteError (MemoryState × Word32 × Word32) := do
  let (middle, x) ← encodeTagged initial a
  if share && a == b then
    return (middle, x, x)
  let (heap, y) ← encodeTagged middle b
  return (heap, x, y)

/-- Cost of preparing both parameters, before the receiver allocates. -/
def inputBytes (share : Bool) (a b : UInt64) : Nat :=
  tagBytes a + if share && a == b then 0 else tagBytes b

/-- Preparation and closure allocation together consume at most three
forty-byte blocks. Sharing equal large tags saves one of those blocks. -/
theorem input_cost (share : Bool) (a b : UInt64) :
    inputBytes share a b + 40 ≤ 120 ∧
    (inputBytes share a b + 40 = 120 ↔
      maxImmediatePayload < a.toNat ∧ maxImmediatePayload < b.toNat ∧
        (share = false ∨ a ≠ b)) ∧
    (inputBytes share a b + 40 = 40 ↔
      a.toNat ≤ maxImmediatePayload ∧ b.toNat ≤ maxImmediatePayload) := by
  have cost : align8 (headerBytes + 8) = 40 := by decide
  simp only [inputBytes, tagBytes, cost, Bool.and_eq_true, beq_iff_eq]
  by_cases eq : a = b
  · subst b
    cases share <;> by_cases small : a.toNat ≤ maxImmediatePayload <;> simp [small]; omega
  · by_cases sa : a.toNat ≤ maxImmediatePayload <;>
      by_cases sb : b.toNat ≤ maxImmediatePayload <;>
        simp [sa, sb, eq]; omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
