import FirBlueprint.Targets.CapturedAffineInvoke
import FirBlueprint.Targets.CapturedNaturalHost

/-! The captured affine body allocates its first sum before the literal
one. One is immediate, so the existing arithmetic allocation plan still
identifies the first unpaid request and the cursor at failure. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment FirBlueprint.Targets.NatFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine

open NaturalHost
open private immediateRelated from FirBlueprint.Targets.CoreFragmentPreservation
open private RuntimeExtension.natural TemporaryNat.argument TemporaryNat.afterExtension
  additionTemporary additionExtension from FirBlueprint.Targets.CapturedRealAlgorithms

abbrev hostAdd (st : Wasm.Store Host) (x y : Word32) :=
  (externalFn natAddExternalOperation .tobject).invoke st
    [physicalOfLane (.word32 x), physicalOfLane (.word32 y)]

abbrev oneWord := Word32.encodeImmediate 1 (by decide)

inductive Prefix (st : Wasm.Store Host) (l r : Word32) (last : Wasm.Store Host)
    (msg : String) : Prop where
  | first (fault : hostAdd st l r = .Trap last msg)
  | second {mid p}
      (first : hostAdd st l r = .Return [physicalOfLane (.word32 p)] mid)
      (lit : (naturalLiteralFn 1).invoke mid [] = .Return [physicalOfLane (.word32 oneWord)] mid)
      (fault : hostAdd mid l oneWord = .Trap last msg)
  | third {mid p next q}
      (first : hostAdd st l r = .Return [physicalOfLane (.word32 p)] mid)
      (lit : (naturalLiteralFn 1).invoke mid [] = .Return [physicalOfLane (.word32 oneWord)] mid)
      (second : hostAdd mid l oneWord = .Return [physicalOfLane (.word32 q)] next)
      (fault : hostAdd next p q = .Trap last msg)

/-- Number of completed imports before a failed addition. -/
def paidBeforeFailure (cursor a b : Nat) : Nat :=
  let first := cursor + naturalAllocationBytes (a + b)
  if wordModulus < first then 0
  else if wordModulus < first + naturalAllocationBytes (a + 1) then 1 else 2

def FailedAt (cursor a b : Nat) (last : Wasm.Store Host) (events : Nat := 0) : Prop :=
  last.host.runtime.trace.size = events + paidBeforeFailure cursor a b ∧
  ∃ n, firstUnpaid cursor (Multi.plan.demands a b) = some (last.host.runtime.heap.heapCursor, n) ∧
    last.host.runtime.heap.heapCursor ≤ wordModulus ∧
    let requested := last.host.runtime.heap.heapCursor + naturalAllocationBytes n
    wordModulus < requested ∧
    last.host.failure? = some (.runtime (.target (.memory (.addressSpaceExhausted requested))))

private theorem scan {cursor : Nat} (valid : cursor ≤ wordModulus) (a b : Nat) :
    firstUnpaid cursor (Multi.plan.demands a b) =
      firstUnpaid cursor [a + b, a + 1, (a + b) + (a + 1)] := by
  rw [Multi.demands, firstUnpaid]
  simp only [show naturalAllocationBytes 1 = 0 by rfl, Nat.add_zero, ite_eq_left valid]

theorem prefix_of_short {rt w st a b x y l r}
    (state : Ready rt w st) (argA : NatArgument rt x a) (argB : NatArgument rt y b)
    (left : ValueRel w .tobject (.word32 l) x) (right : ValueRel w .tobject (.word32 r) y)
    (short : wordModulus < st.host.runtime.heap.heapCursor + affineBytes a b) :
    ∃ last msg, Prefix st l r last msg ∧
      FailedAt st.host.runtime.heap.heapCursor a b last st.host.runtime.trace.size := by
  have valid : st.host.runtime.heap.heapCursor ≤ wordModulus := state.budget.endWithinAddressSpace
  rcases adds state argA argB left right with
    ⟨w₁, mid, p, first, ext, ready, pr, cost, event⟩ | ⟨last, msg, fault, same, trace, exceeded, failure⟩
  case inr =>
    refine ⟨last, msg, .first fault, ?_, a + b, ?_, same ▸ valid, ?_⟩
    · simp only [trace, paidBeforeFailure, ite_eq_left exceeded, Nat.add_zero]
    · rw [scan valid, firstUnpaid, same]
      exact ite_eq_right (Nat.not_le.mpr exceeded)
    · rw [same]
      exact ⟨exceeded, failure⟩
  have fits : mid.host.runtime.heap.heapCursor ≤ wordModulus := ready.budget.endWithinAddressSpace
  have lit := immediate ready 1 (by decide)
  have again := RuntimeExtension.natural (additionExtension rt x y (a + b))
    state.related.heap.locationsBeforeNext argA
  have one : NatArgument (NatFragment.additionRuntime rt x y (a + b)) (.object (.tagged 1)) 1 :=
    .tagged 1
  rcases adds ready again one (left.witnessExtension ext) (immediateRelated w₁ (n := 1) (by decide)) with
    ⟨w₂, next, q, second, ext₂, after, qr, cost₂, event₂⟩ | ⟨last, msg, fault, same, trace, exceeded, failure⟩
  case inr =>
    refine ⟨last, msg, .second first lit fault, ?_, a + 1, ?_, same ▸ fits, ?_⟩
    · simp only [trace, event, paidBeforeFailure, ← cost, ite_eq_right (Nat.not_lt.mpr fits), ite_eq_left exceeded]
    · rw [scan valid, firstUnpaid, same]
      simp only [← cost, ite_eq_left fits, firstUnpaid, ite_eq_right (Nat.not_le.mpr exceeded)]
    · rw [same]
      exact ⟨exceeded, failure⟩
  have paid : next.host.runtime.heap.heapCursor ≤ wordModulus := after.budget.endWithinAddressSpace
  have earlier := TemporaryNat.afterExtension (additionTemporary rt x y (a + b))
    ready.related.heap.locationsBeforeNext
    (additionExtension _ x (.object (.tagged 1)) (a + 1))
  have later := additionTemporary (NatFragment.additionRuntime rt x y (a + b)) x
    (.object (.tagged 1)) (a + 1)
  rcases adds after (TemporaryNat.argument earlier) (TemporaryNat.argument later)
    (pr.witnessExtension ext₂) qr with
    ⟨_, _, _, _, _, final, _, cost₃, _⟩ | ⟨last, msg, fault, same, trace, exceeded, failure⟩
  · have := final.budget.endWithinAddressSpace
    rw [affineBytes, show naturalAllocationBytes 1 = 0 by rfl] at short
    omega
  · refine ⟨last, msg, .third first lit second fault, ?_, (a + b) + (a + 1), ?_, same ▸ paid, ?_⟩
    · simp only [trace, event₂, event, paidBeforeFailure, ← cost, ← cost₂,
        ite_eq_right (Nat.not_lt.mpr fits), ite_eq_right (Nat.not_lt.mpr paid), Nat.add_assoc]
    · rw [scan valid, firstUnpaid, same]
      simp only [← cost, ite_eq_left fits, firstUnpaid, ← cost₂, ite_eq_left paid, ite_eq_right (Nat.not_le.mpr exceeded)]
    · rw [same]
      exact ⟨exceeded, failure⟩


end FirBlueprint.Targets.CapturedRealAlgorithms.Affine
