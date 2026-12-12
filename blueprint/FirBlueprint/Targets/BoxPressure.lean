import FirBlueprint.Targets.BoxBatch

/-! Promotion is observable through space alone. A sequence of UInt32
boxes leaves the source runtime unchanged but can exhaust wasm32. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.AddressSpace.Writer

open UnifiedFragment.UnboxFrame.Entry (bytes boxed bytes_eq)

def promoted (x : UInt32) : Bool := decide (2147483647 < x.toNat)

theorem uint32Cost (x : UInt32) :
    bytes (.uint32 x) = if promoted x then 40 else 0 := by
  rw [bytes_eq]
  change (if true = true ∧ x.toUInt64.toNat ≤ 2147483647 then 0 else 40) = _
  simp [promoted]
  split <;> split <;> omega

theorem uint32Box (rt : RuntimeState) (x : UInt32) :
    boxed rt (.uint32 x) = (rt, .object (.tagged x.toUInt64)) := by
  have bound : x.toNat < 4294967296 := x.toBitVec.isLt
  rw [boxed, ite_eq_left]
  · rfl
  · exact ⟨rfl, by change x.toUInt64.toNat ≤ maxTaggedPayload
                   simp [maxTaggedPayload]; omega⟩

theorem uint32Batch (xs : List UInt32) (rt : RuntimeState) :
    stateAfter rt (xs.map .uint32) = rt ∧
    costOf (xs.map .uint32) = (xs.filter promoted).length * 40 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have step : costOf ((x :: xs).map .uint32) = bytes (.uint32 x) + costOf (xs.map .uint32) := by
      simp [costOf]
    constructor
    · simpa only [stateAfter, List.map_cons, List.foldl_cons, uint32Box] using ih.1
    · rw [step, ih.2, uint32Cost, List.filter_cons]
      split <;> simp; omega

theorem pressure :
    ∃ sym target hosts,
      lowerSupported (program .uint32) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∀ (xs : List UInt32) (tail : List Wasm.Value),
        let initial := initialStore sym target.wasmModule
        ((∃ last, Batch target hosts tail initial (xs.map .uint32) last) ↔
          (xs.filter promoted).length ≤ 107374156) ∧
        ∀ last, Batch target hosts tail initial (xs.map .uint32) last →
          (xs.filter promoted).length = 107374156 →
          last.host.runtime.heap.heapCursor = 4294967264 ∧
          (∃ next, ConcreteRuntimeRel last.host.runtime next {}) ∧
          ∀ x : UInt32,
            (∀ impl, runProgram 4 impl (program .uint32) name #[.scalar (.uint32 x)] {} =
              .done (ReturnedObservation {} (.object (.tagged x.toUInt64)))) ∧
            (x.toNat ≤ 2147483647 ↔
              ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString
                last (.i32 x :: tail) (fun final results =>
                  RefinedReturnPost {} (.object (.tagged x.toUInt64)) .tobject tail final results ∧
                  final.host.runtime.heap.heapCursor = 4294967264)) ∧
            (2147483647 < x.toNat ↔
              ConcreteExportTrapsWith hosts.env target.wasmModule name.toString
                last (.i32 x :: tail) (exhaustedPost 4294967264)) := by
  obtain ⟨sym, target, hosts, lower, valid, adapt, resolve, runs⟩ := compiledBatch .uint32
  refine ⟨_, _, _, lower, valid, adapt, resolve, ?_⟩
  intro xs tail
  obtain ⟨unchanged, cost⟩ := uint32Batch xs {}
  obtain ⟨iff, post⟩ := runs (xs.map .uint32) (by simp [BoxedScalar.kind]) tail
  rw [unchanged, cost] at post
  rw [cost] at iff
  refine ⟨iff.trans (by change 1024 + _ ≤ 4294967296 ↔ _; omega), ?_⟩
  intro last done full
  obtain ⟨cursor, clear, related, more⟩ := post last done
  rw [full] at cursor
  change last.host.runtime.heap.heapCursor = 4294967264 at cursor
  refine ⟨cursor, related, ?_⟩
  intro x
  have exactRun := more (.uint32 x) rfl
  have lane : physicalOfLane (BoxedScalar.uint32 x).lane = .i32 x := by
    simp [physicalOfLane, BoxedScalar.lane, Word32.ofUInt32]
  rw [uint32Box, lane] at exactRun
  have criterion : last.host.runtime.heap.AddressSpaceBudget (bytes (.uint32 x)) ↔
      x.toNat ≤ 2147483647 := by
    rw [uint32Cost]
    constructor
    · intro fit
      have within := fit.2
      rw [cursor, show wordModulus = 4294967296 by rfl] at within
      split at within
      · omega
      · rename_i far; simpa [promoted] using far
    · intro small
      rw [ite_eq_right (by simp [promoted, Nat.not_lt_of_le small])]
      exact ⟨by omega, by rw [cursor]; decide⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro impl
    have ran := named {} (.uint32 x) impl
    rw [uint32Box] at ran
    exact ran
  · intro small
    have out := exactRun.1.mp (criterion.mpr small)
    rw [uint32Cost, ite_eq_right (by simp [promoted, Nat.not_lt_of_le small]), cursor] at out
    exact out
  · intro ok
    by_contra big
    exact ok.not_trapsWith (exactRun.2.mp (fun h => big (criterion.mp h)))
  · have eq := exactRun.2
    rw [criterion, Nat.not_le, cursor] at eq
    exact eq

end FirBlueprint.Targets.AddressSpace.Writer
