import FirBlueprint.Targets.PairNumericCheck
import FirTalos.ConcreteRuntimeAlignment

/-! Physical signature and index-identity consequences for scheduled count
operations in `ScheduleIndices q`, derived for an arbitrary `_root_.Wasm.Module`
from generic runtime `callIndex?` signature lookup without validation premises. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private def countOp (step : Bool × Nat) : Fir.Wasm.RuntimeOp :=
  if step.1 then .inc step.2 true else .dec step.2 true none

private theorem countOp_injective : Function.Injective countOp := by
  rintro ⟨f1, n1⟩ ⟨f2, n2⟩ h
  cases f1 <;> cases f2 <;> simp [countOp] at h
  · subst h
    rfl
  · subst h
    rfl

private theorem countOp_abi_sig (step : Bool × Nat) :
    (countOp step).signature.params.toList.map FirTalos.abiKind = [.i32] ∧
      (countOp step).signature.results.toList.map FirTalos.abiKind = [] := by
  rcases step with ⟨b, n⟩
  cases b <;> exact ⟨rfl, rfl⟩

/-- Given generic physical signature lookup for every runtime call index of
`q.symbolicModule` in an arbitrary `_root_.Wasm.Module`, every scheduled count
index in `i.counts` has signature `[.i32] → []`, `i.counts` has the exact length
of `q.steps`, and two scheduled positions share the same numeric count index if
and only if they carry the same step. -/
theorem physical_step_sigs
    (q : Invocation) (i : ScheduleIndices q) {m : _root_.Wasm.Module}
    (hLookup :
      ∀ (op : Fir.Wasm.RuntimeOp) (idx : Nat),
        FirTalos.callIndex? q.symbolicModule (.runtime op) = some idx →
        m.funcSig? idx = some
          { params := op.signature.params.toList.map FirTalos.abiKind
            results := op.signature.results.toList.map FirTalos.abiKind }) :
    (∀ j ∈ i.counts, m.funcSig? j = some { params := [.i32], results := [] }) ∧
      i.counts.length = q.steps.length ∧
      (∀ (a b : Nat) (ha : a < q.steps.length) (hb : b < q.steps.length),
        i.counts[a]'(i.paired.length_eq ▸ ha) = i.counts[b]'(i.paired.length_eq ▸ hb) ↔
          q.steps[a] = q.steps[b]) := by
  have hLen : q.steps.length = i.counts.length := i.paired.length_eq
  have hPairAt :
      ∀ (k : Nat) (hk : k < q.steps.length),
        FirTalos.callIndex? q.symbolicModule (.runtime (countOp q.steps[k])) =
          some (i.counts[k]'(hLen ▸ hk)) := by
    intro k hk
    exact i.paired.get hk (hLen ▸ hk)
  refine ⟨?_, hLen.symm, ?_⟩
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
    have hkSteps : k < q.steps.length := hLen.symm ▸ hk
    have hSig := hLookup (countOp q.steps[k]) (i.counts[k]'hk) (hPairAt k hkSteps)
    obtain ⟨hParams, hResults⟩ := countOp_abi_sig q.steps[k]
    rw [hParams, hResults] at hSig
    exact hSig
  · intro a b ha hb
    have hCallA := hPairAt a ha
    have hCallB := hPairAt b hb
    obtain ⟨impA, hAtA, hKeyA⟩ := FirTalos.Concrete.runtimeImport_at_of_callIndex hCallA
    obtain ⟨impB, hAtB, hKeyB⟩ := FirTalos.Concrete.runtimeImport_at_of_callIndex hCallB
    constructor
    · intro same
      rw [same, hAtB] at hAtA
      have keys : countOp q.steps[a] = countOp q.steps[b] := by
        rw [← Option.some.inj hAtA, hKeyB] at hKeyA
        exact (Fir.Wasm.ImportKey.runtime.inj hKeyA).symm
      exact countOp_injective keys
    · intro same
      rw [same, hCallB] at hCallA
      exact (Option.some.inj hCallA).symm

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
