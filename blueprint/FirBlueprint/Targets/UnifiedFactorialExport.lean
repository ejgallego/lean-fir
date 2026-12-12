import FirBlueprint.Targets.UnifiedFactorialBounds
import FirBlueprint.Targets.UnifiedFragmentShowcasePreservation

/-! Address arithmetic for the generated factorial export. This bounds
the actual allocation premise of the Wasm simulation. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open private compilerRows initialState start from FirBlueprint.Targets.UnifiedFragmentShowcasePreservation
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.UnifiedFragment.Examples

theorem factorialCost_mono {n m : Nat} (le : n ≤ m) :
    factorialAllocationBytes n ≤ factorialAllocationBytes m := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [factorialAllocationBytes]; omega

/-- 12! is the last result that is an immediate in the Wasm32 ABI. -/
theorem factorialFree_iff (n : Nat) : factorialAllocationBytes n = 0 ↔ n ≤ 12 := by
  constructor
  · intro free
    by_contra tooBig
    have le := factorialCost_mono (show 13 ≤ n by omega)
    rw [free] at le
    exact (by decide +kernel : ¬factorialAllocationBytes 13 ≤ 0) le
  · intro le
    exact Nat.eq_zero_of_le_zero ((factorialCost_mono le).trans (by decide +kernel))

/-- The first failing charge exceeds the entire address space, so
moving the initial cursor cannot admit this input or any larger one. -/
theorem factorialBudget_necessary {n : Nat} {heap : MemoryState}
    (fits : heap.AddressSpaceBudget (factorialAllocationBytes n)) : n ≤ 70201 := by
  by_contra large
  have lower := factorialCost_mono (show 70202 ≤ n by omega)
  rw [FactorialBounds.costs.2] at lower
  have bound := fits.endWithinAddressSpace
  unfold wordModulus at bound
  omega

/-- The bound is attained with the normal initial cursor. -/
theorem factorialBudget_iff (n : Nat) {heap : MemoryState} (initial : heap.heapCursor = heapBase) :
    heap.AddressSpaceBudget (factorialAllocationBytes n) ↔ n ≤ 70201 := by
  refine ⟨factorialBudget_necessary, fun le => ⟨by rw [initial]; decide, ?_⟩⟩
  have upper := factorialCost_mono le
  rw [FactorialBounds.costs.1] at upper
  rw [initial]
  unfold heapBase wordModulus
  omega

/-- Changing the reserve or the fuel past the completion threshold
cannot make a larger factorial call both safe and representable. -/
theorem factorialSafe_limit {runtime initial w reserve n input fuel}
    (state : ExecutionState unifiedProvider runtime initial w reserve)
    (arg : NatArgument runtime input n)
    (enough : 18 * n + 11 ≤ fuel)
    (safe : SafeInvocation fuel reserve showcaseProgram factorialName #[input] runtime) :
    n ≤ 70201 := by
  obtain ⟨_, _, meter⟩ := factorialExact n state.related.heap.locationsBeforeNext arg
  exact factorialBudget_necessary (state.budget.weaken ((meter.reserve_iff enough).mp safe))

set_option maxRecDepth 8192 in
/-- A single validated export, started with the actual initial store,
covers the whole feasible range. The only invocation premise is the
input bound. -/
theorem factorialRange :
    ∃ symbolic target hosts, Compiles showcaseProgram symbolic target hosts ∧
      ∀ n : Nat, n ≤ 70201 →
        let input := Value.object (.tagged (UInt64.ofNat n))
        let result := factorialResult n {} input
        NatArgument result.1 result.2 n.factorial ∧
        Captures.MeasuredReturn showcaseProgram factorialName #[input] {} result.1 result.2
          (18 * n + 11) (factorialAllocationBytes n) ∧
        ConcreteExportTerminatesWith hosts.env target.wasmModule factorialName.toString
          (initialStore symbolic target.wasmModule unifiedProvider) [.i32 (UInt32.ofNat (n * 2 + 1))]
          (RefinedReturnPost result.1 result.2 .tobject []) := by
  obtain ⟨symbolic, target, hosts, compiled, agree⟩ := factorialMeteredExport
  obtain ⟨rfl, rfl, rfl⟩ := compilerRows compiled.1 compiled.2.2.1 compiled.2.2.2
  refine ⟨_, _, _, compiled, ?_⟩
  intro n fits
  have small : n ≤ maxImmediatePayload := by unfold maxImmediatePayload; omega
  have nat : (UInt64.ofNat n).toNat = n :=
    UInt64.toNat_ofNat_of_lt' (by change n < 18446744073709551616; omega)
  have input : NatArgument {} (.object (.tagged (UInt64.ofNat n))) n := by
    simpa only [nat] using (NatArgument.tagged (before := {}) (UInt64.ofNat n))
  have state := initialState ((factorialBudget_iff n (heap := start.host.runtime.heap) rfl).mpr fits)
  have repr : ValueRel (initialWitness #[] #[]) .tobject (.word32 (Word32.encodeImmediate n small))
      (.object (.tagged (UInt64.ofNat n))) := by
    let word := Word32.encodeImmediate (UInt64.ofNat n).toNat (by rw [nat]; exact small)
    have eq : word = Word32.encodeImmediate n small := by simp [word, nat]
    rw [← eq]
    exact .tobject (.tagged (.immediate (UInt64.ofNat n) (by rw [nat]; exact small)))
  exact agree state input repr

end FirBlueprint.Targets.UnifiedFragment.Examples
