import FirBlueprint.Targets.BoxRoundTrip

/-! Repeated invocations of one generated writer. Each call uses the store
left by the previous successful run. No allocation or fuel certificate
is supplied as part of the inputs. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.AddressSpace.Writer

open UnifiedFragment.UnboxFrame.Entry (bytes boxed bytes_eq)

def costOf (xs : List BoxedScalar) : Nat := (xs.map bytes).sum
def stateAfter (rt : RuntimeState) (xs : List BoxedScalar) :=
  xs.foldl (fun r x => (boxed r x).1) rt

/-- Each return is consumed by the caller before invoking the writer
again. Only the raw Talos executions are required. -/
inductive Batch (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts)
    (tail : List Wasm.Value) : Wasm.Store Host → List BoxedScalar → Wasm.Store Host → Prop where
  | nil {st} : Batch target hosts tail st [] st
  | cons {st mid last x xs index fuel results} :
      target.wasmModule.findExport name.toString = some index →
      Wasm.run fuel target.wasmModule index st (physicalOfLane (BoxedScalar.lane x) :: tail)
        hosts.env = .Success results mid →
      Batch target hosts tail mid xs last →
      Batch target hosts tail st (x :: xs) last

variable {kind ctx sym fn target hosts}
  (row : ConcreteGeneratedInternalDeclaration (program kind) (declaration kind)
    ctx (body kind) sym fn target)
  (spec : ConcreteSupportedExport (program kind) ctx (body kind) sym fn target hosts name.toString)
  (same : spec.targetFunction = row.targetFunction)
  {rt : RuntimeState} {st mid last : Wasm.Store Host} {w : RefinementWitness} {tail : List Wasm.Value}

include row spec same

theorem singleReturn {x : BoxedScalar} {index fuel results}
    (sk : x.kind = kind) (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (ok : st.host.failure? = none) (valid : st.host.runtime.heap.AddressSpaceBudget 0)
    (exported : target.wasmModule.findExport name.toString = some index)
    (returned : Wasm.run fuel target.wasmModule index st (physicalOfLane x.lane :: tail)
        hosts.env = .Success results mid) :
    st.host.runtime.heap.AddressSpaceBudget (bytes x) ∧
    RefinedReturnPost (boxed rt x).1 (boxed rt x).2 (result x.kind) tail mid results ∧
    mid.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + bytes x := by
  obtain ⟨good, bad⟩ := writerOutcome row spec same x sk rel ok valid tail
  have stable := fun more (le : fuel ≤ more) =>
    (Wasm.run_fuel_mono le (fun exhausted => by rw [returned] at exhausted; contradiction)).trans returned
  by_cases paid : st.host.runtime.heap.AddressSpaceBudget (bytes x)
  · obtain ⟨i, found, threshold, successes⟩ := good.mp paid
    cases Option.some.inj (exported.symm.trans found)
    obtain ⟨_, _, ran, post⟩ := successes (max fuel threshold) (Nat.le_max_right _ _)
    cases (stable _ (Nat.le_max_left fuel threshold)).symm.trans ran
    exact ⟨paid, post⟩
  · obtain ⟨i, found, threshold, traps⟩ := bad.mp paid
    cases Option.some.inj (exported.symm.trans found)
    obtain ⟨_, _, ran, _⟩ := traps (max fuel threshold) (Nat.le_max_right _ _)
    cases (stable _ (Nat.le_max_left fuel threshold)).symm.trans ran

theorem batchResult {xs : List BoxedScalar}
    (calls : Batch target hosts tail st xs last)
    (typed : ∀ x ∈ xs, x.kind = kind)
    (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (ok : st.host.failure? = none) (valid : st.host.runtime.heap.AddressSpaceBudget 0) :
    st.host.runtime.heap.AddressSpaceBudget (costOf xs) ∧
    last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + costOf xs ∧
    last.host.failure? = none ∧
    ∃ next, ConcreteRuntimeRel last.host.runtime next (stateAfter rt xs) := by
  induction calls generalizing rt w with
  | nil => exact ⟨valid, rfl, ok, w, rel⟩
  | @cons start mid last x xs index fuel results found returned rest ih =>
    obtain ⟨paid, ⟨next, _, middle, clear, _, _⟩, cursor⟩ :=
      singleReturn row spec same (x := x) (typed x (by simp)) rel ok valid found returned
    have allowed := paid.2
    have pos := valid.1
    have midOk : mid.host.runtime.heap.AddressSpaceBudget 0 := ⟨by omega, by omega⟩
    obtain ⟨more, eq, done⟩ :=
      ih (fun y mem => typed y (List.mem_cons_of_mem _ mem)) middle clear midOk
    have fits := more.2
    have cost : costOf (x :: xs) = bytes x + costOf xs := by simp [costOf]
    exact ⟨⟨pos, by omega⟩, by omega, done⟩

theorem batchExists {xs : List BoxedScalar}
    (typed : ∀ x ∈ xs, x.kind = kind)
    (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (ok : st.host.failure? = none) (paid : st.host.runtime.heap.AddressSpaceBudget (costOf xs))
    (tail : List Wasm.Value) : ∃ last, Batch target hosts tail st xs last := by
  induction xs generalizing rt st w with
  | nil => exact ⟨_, .nil⟩
  | cons x xs ih =>
    have cost : costOf (x :: xs) = bytes x + costOf xs := by simp [costOf]
    have first := paid.weaken (show bytes x ≤ costOf (x :: xs) by omega)
    have outcome := writerOutcome row spec same x (typed x (by simp)) rel ok (paid.weaken (Nat.zero_le _)) tail
    obtain ⟨_, found, threshold, successes⟩ := outcome.1.mp first
    obtain ⟨_, mid, ran, ⟨next, _, middle, clear, _, _⟩, cursor⟩ := successes threshold (Nat.le_refl _)
    have pos := paid.1
    have fits := paid.2
    have further : mid.host.runtime.heap.AddressSpaceBudget (costOf xs) := ⟨by omega, by omega⟩
    obtain ⟨_, calls⟩ := ih (fun y mem => typed y (List.mem_cons_of_mem _ mem)) middle clear further
    exact ⟨_, .cons found ran calls⟩

omit row spec same

/-- A single compilation works for every finite batch at this scalar
kind. The final store can be reused by an arbitrary next call. -/
theorem compiledBatch (kind : BoxedScalarKind) :
    ∃ sym target hosts,
      lowerSupported (program kind) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∀ (xs : List BoxedScalar), (∀ x ∈ xs, x.kind = kind) →
      ∀ tail,
        let initial := initialStore sym target.wasmModule
        ((∃ last, Batch target hosts tail initial xs last) ↔ heapBase + costOf xs ≤ wordModulus) ∧
        ∀ last, Batch target hosts tail initial xs last →
          last.host.runtime.heap.heapCursor = heapBase + costOf xs ∧ last.host.failure? = none ∧
          (∃ next, ConcreteRuntimeRel last.host.runtime next (stateAfter {} xs)) ∧
          ∀ x : BoxedScalar, x.kind = kind →
            OutcomeAt hosts target name.toString last [physicalOfLane x.lane] tail
              (boxed (stateAfter {} xs) x).1 (boxed (stateAfter {} xs) x).2 (result kind) (bytes x) := by
  obtain ⟨supported, sym, target, hosts, lower, valid, adapt, resolve⟩ := compiler kind
  obtain ⟨_, _, row, spec, same, _⟩ := rowExists supported lower adapt resolve
  refine ⟨_, _, _, lower, valid, adapt, resolve, ?_⟩
  intro xs typed tail
  let initial := initialStore sym target.wasmModule
  have rel : ConcreteRuntimeRel initial.host.runtime
      (initialWitness (closureDispatch sym) (closureDescriptors sym)) {} :=
    ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym)
  have zero : initial.host.runtime.heap.AddressSpaceBudget 0 :=
    ⟨show 0 < heapBase by decide, show heapBase + 0 ≤ wordModulus by decide⟩
  have info := fun {last} (runs : Batch target hosts tail initial xs last) =>
    batchResult row spec same runs typed rel rfl zero
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨_, calls⟩
    exact (info calls).1.2
  · intro fits
    exact batchExists row spec same typed rel rfl ⟨zero.1, fits⟩ tail
  · intro last calls
    obtain ⟨paid, cursor, ok, w, after⟩ := info calls
    refine ⟨cursor, ok, ⟨w, after⟩, ?_⟩
    intro x sk
    rw [← sk]
    have pos := zero.1
    have fits := paid.2
    exact writerOutcome row spec same x sk after ok ⟨by omega, by omega⟩ tail

end FirBlueprint.Targets.AddressSpace.Writer
