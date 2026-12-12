import FirBlueprint.Targets.UnifiedNaturalEntry
import FirBlueprint.Targets.CapturedAffineRun

/-! Compile once, then compare the raw source interpreter with a fresh
Wasm invocation for every pair of unsigned 32-bit natural payloads. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open private validationExternals from Fir.Validation.LCNF
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets

/-- On a statically guarded capture the meter's least terminal fuel
is also the raw interpreter's threshold for *any* observation. -/
theorem UnifiedFragment.Captures.MeasuredReturn.raw_iff
    {program entry args runtime final value limit bytes fuel obs}
    (measured : Captures.MeasuredReturn program entry args runtime final value limit bytes)
    (source : UnifiedProgram program entry) (checked : Static.check program = true) :
    runProgram fuel validationExternals program entry args runtime = .done obs ↔
      limit ≤ fuel ∧ obs = ReturnedObservation final value := by
  have terminal := SourceMeter.run_eq (measured.mpr ⟨le_rfl, rfl, rfl⟩)
  constructor
  · intro done
    have same := RunResult.done.inj ((SourceFuel.done_mono done (Nat.le_max_left fuel limit)).symm.trans
      (SourceFuel.done_mono terminal (Nat.le_max_right fuel limit)))
    subst obs
    obtain ⟨_, result⟩ := (Static.measured_iff checked source (value := value) rfl).mpr done
    exact ⟨(measured.mp result).1, rfl⟩
  · rintro ⟨le, rfl⟩
    exact SourceFuel.done_mono terminal le

namespace CapturedRealAlgorithms.Affine

private theorem targetThreshold {sym : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {a b middle heap left right final value}
    (first : allocateNatural (initialStore sym target.wasmModule unifiedProvider).host.runtime.heap a =
      .ok (middle, left))
    (second : allocateNatural middle b = .ok (heap, right))
    (answer : NatArgument final value (sourceAffineNat a b))
    (runs : ConcreteExportTerminatesWith hosts.env target.wasmModule (``sourceAffineNat).toString
      (replaceHeap (initialStore sym target.wasmModule unifiedProvider) heap)
      [physicalOfLane (.word32 right), physicalOfLane (.word32 left)]
      (RefinedReturnPost final value .tobject [])) :
    ∃ limit, ∀ gas n, run? sym target hosts gas a b = some n ↔
      limit ≤ gas ∧ n = sourceAffineNat a b := by
  obtain ⟨idx, found, gas, successes⟩ := runs
  obtain ⟨values, last, ran, post⟩ := successes gas le_rfl
  have hit : run? sym target hosts gas a b = some (sourceAffineNat a b) := by
    simp only [run?, first, Except.toOption, Option.bind_some, Bind.bind, second, found, ran]
    exact decodedResult answer post
  obtain ⟨limit, _, result⟩ := threshold hit
  exact ⟨limit, result⟩

/-- An arbitrary pair of natural numbers may require heap objects on
both sides of the comparison. The single bound pays for both inputs
and all intermediate results. -/
theorem arbitrary :
    ∃ sym target hosts, Compiles capturedAffineNat sym target hosts ∧
      ∀ a b : Nat, heapBase + totalBytes a b ≤ wordModulus →
        let args := #[pairLeft a, pairRight a b]
        ∃ final value limit,
          NatArgument final value (sourceAffineNat a b) ∧
          (∀ fuel obs, runProgram fuel validationExternals capturedAffineNat ``sourceAffineNat
            args (pairRuntime a b) = .done obs ↔ 15 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
          (∀ fuel ≥ 15, ∀ reserve,
            SafeInvocation fuel reserve capturedAffineNat ``sourceAffineNat args (pairRuntime a b) ↔
              affineBytes a b ≤ reserve) ∧
          (∀ gas n, run? sym target hosts gas a b = some n ↔
            limit ≤ gas ∧ n = sourceAffineNat a b) := by
  obtain ⟨sym, target, hosts, compiled, preserve⟩ := Captures.affineExport
  refine ⟨sym, target, hosts, compiled, ?_⟩
  intro a b room
  obtain ⟨middle, heap, left, right, w, first, second, _, l, r, state, firstArg, secondArg⟩ :=
    marshalPair sym target.wasmModule a b (affineBytes a b) room
  obtain ⟨final, value, natural, measured, exportRuns⟩ :=
    preserve state firstArg secondArg l r
  obtain ⟨limit, exactRun⟩ :=
    targetThreshold (target := target) (hosts := hosts) first second natural exportRuns
  exact ⟨final, value, limit, natural,
    fun _ _ => measured.raw_iff capturedAffineNat_unifiedProgram Static.captures.1,
    fun _ enough _ => measured.reserve_iff enough, exactRun⟩

/-- Compilation precedes the choice of inputs. No heap, encoding, safety or
successful execution hypothesis is required. The source and target have
separate sharp fuel thresholds and compute the same mathematical natural. -/
theorem executable :
    ∃ sym target hosts, Compiles capturedAffineNat sym target hosts ∧
      ∀ a b : Nat, a ≤ 4294967295 → b ≤ 4294967295 →
        let args := #[taggedNatural a, taggedNatural b]
        ∃ final value limit,
          NatArgument final value (sourceAffineNat a b) ∧
          (∀ fuel obs, runProgram fuel validationExternals capturedAffineNat ``sourceAffineNat
            args {} = .done obs ↔ 15 ≤ fuel ∧ obs = ReturnedObservation final value) ∧
          (∀ fuel ≥ 15, ∀ reserve,
            SafeInvocation fuel reserve capturedAffineNat ``sourceAffineNat args {} ↔
              affineBytes a b ≤ reserve) ∧
          (∀ gas n, run? sym target hosts gas a b = some n ↔
            limit ≤ gas ∧ n = sourceAffineNat a b) := by
  obtain ⟨sym, target, hosts, compiled, correct⟩ := arbitrary
  refine ⟨sym, target, hosts, compiled, ?_⟩
  intro a b ha hb
  have ta := Nat.le_trans ha (show 4294967295 ≤ maxTaggedPayload by decide)
  have tb := Nat.le_trans hb (show 4294967295 ≤ maxTaggedPayload by decide)
  simpa only [pairRuntime, pairLeft, pairRight, literal, ta, tb, ↓reduceIte, taggedNatural] using
    correct a b (fits ha hb)

end CapturedRealAlgorithms.Affine
end FirBlueprint.Targets
