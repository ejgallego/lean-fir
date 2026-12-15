import FirBlueprint.Targets.WarmPost
import FirBlueprint.Targets.PapRunAllocate
import FirBlueprint.Targets.PapRunInc
import FirBlueprint.Targets.PapRunDec
import FirBlueprint.Targets.PapRunCounts
import FirBlueprint.Targets.PapRunCountSlots
import FirBlueprint.Targets.PapRunMatch
import FirBlueprint.Targets.PapRunField
import FirBlueprint.Targets.PapRunConsumed
import FirBlueprint.Targets.PapRunFixedSlots
import FirBlueprint.Targets.PapRunRawCapture
import FirBlueprint.Targets.PapRunRawInc
import FirBlueprint.Targets.PapRunRawDec
import FirBlueprint.Targets.PapRunSnapshot
import FirBlueprint.Targets.PapRunFrame
import FirBlueprint.Targets.PapPhysicalRun
import FirBlueprint.Targets.PairHeader

/-! Exact physical identity through the filtered projection and its count schedule. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation ObjectBoundary.Shape

/-- The stores and successful host calls that determine the selected branch.
Only the sequence of reference-count calls mentions a particular module. -/
def ProjectionTrace (m : Wasm.Module) (env : Wasm.HostEnv Host) (ids : List Nat)
    (start final : Wasm.Store Host) (a : Wasm.Value) : Prop :=
  ∃ (addr : Wasm.Value) (live counted : Wasm.Store Host),
    partialApplyStep `project 2 1 #[.tobject] .tobject start [a] = .Return [addr] live ∧
    (∀ f, CountRuns m env addr f ids live counted) ∧
    counted.host.closureDispatch = start.host.closureDispatch ∧
    closureMatchesStep `project 2 0 counted [addr] = .Return [.i32 0] counted ∧
    closureMatchesStep `project 2 1 counted [addr] = .Return [.i32 1] final ∧
    closureProjStep `project 2 1 0 .tobject final [addr] = .Return [a] final

/-- Follow the captured word itself, even when the two arguments denote the
same tag at different heap addresses. The snapshot survives a last-owner match. -/
theorem filtered_run_ready (q : Invocation) (i : ScheduleIndices q)
    {hosts : ResolvedHosts} {provider : ConcreteExternalImpl}
    {st : Wasm.Store Host} {w : RefinementWitness} {a b : Wasm.Value}
    (resolved : resolveHosts (pairModule q) = .ok hosts)
    (state : ExecutionState provider {} st w 40)
    (dispatch : st.host.closureDispatch = #[`project])
    (descriptors : st.host.closureDescriptors = #[#[.tobject]])
    (left : PhysicalValueRel w .tobject a q.left)
    (right : PhysicalValueRel w .tobject b q.right) :
    ∃ (addr : Word32) (final : Wasm.Store Host) (w' : RefinementWitness),
      addr.value = st.host.runtime.heap.heapCursor ∧
      final.host.runtime.heap.heapCursor = addr.value + 40 ∧
      ExecutionState provider q.consumed final w' 0 ∧ w.Extends w' ∧
      w'.locations.lookup? 0 = some addr ∧
      (∃ app, final.host.closureApplication? = some app ∧
        ∃ lane, app.captures[0]? = some lane ∧ physicalOfLane lane = a) ∧
      PhysicalValueRel w' .tobject (if q.first then a else b) q.answer ∧
      (∀ tail, RefinedReturnPost q.consumed q.answer .tobject tail final
        ((if q.first then a else b) :: tail)) ∧
      ProjectionTrace (filteredPhysical q (filteredBody q i)) hosts.env i.counts st final a ∧
      ∀ tail fuel, Wasm.run fuel (filteredPhysical q (filteredBody q i))
        ((pairModule q).imports.size + 1) st (b :: a :: tail) hosts.env =
        if fuel < 4 then .OutOfFuel else .Success ((if q.first then a else b) :: tail) final := by
  obtain ⟨word, rfl, _⟩ :=
    physicalValueRel_tagged_readTag (flag := false) state.related.heap left
  obtain ⟨addr, live, capture, base, size, liveState, _, ext, mapped, _, liveD, desc⟩ :=
    papRun_warm_capture provider q st w _ state dispatch descriptors left
  obtain ⟨counted, after, same, bytes, counts⟩ := pap_run_counts q i
    (m := filteredPhysical q (filteredBody q i)) (env := hosts.env) (addr := addr)
    liveState (by
      intro st n amt idx pos fits call stepState
      obtain ⟨next, step, exec, cursor⟩ :=
        papRun_incrementStep_liveHeap (amt := amt) mapped stepState pos fits
      exact ⟨next, filteredPhysical_run_inc_slot_tail q _ [] resolved call step,
        exec, cursor, papRunRawInc_readClosureCapture step 0 .tobject⟩) (by
      intro st n amt idx lt fits call stepState
      obtain ⟨next, step, exec, cursor⟩ := papRunDec_step q mapped stepState lt fits
      obtain ⟨addr', hdr, _, found, read, _, count, persist, _⟩ :=
        q.liveHeap_header n stepState.related.heap
      cases Option.some.inj (found.symm.trans mapped)
      exact ⟨next, filteredPhysical_run_dec_slot_tail q _ [] resolved call step,
        exec, cursor, nonterminal_decrementStep_preserves_readClosureCapture
          step read (count.symm ▸ lt) persist⟩)
  obtain ⟨_, _, _, _, countedD, tables, _⟩ := countRuns_filteredPhysical_preserves_frame
    q _ resolved (retained_counts q i) (counts 0)
  have miss := pap_closureMatches_zero_miss q after mapped
  obtain ⟨final, app, ks, hit, saved, clear, appRel, related, frame, cursor⟩ :=
    pap_closureMatches_one_hit q after mapped
  obtain ⟨lane, x, laneAt, eq, field, hx⟩ :=
    closureProj_field_of_application q appRel saved clear
  have raw := closureProjStep_singleTObject_of_match hit (tables.trans desc)
    (bytes.trans (papRun_partialApply_single_tobject_readClosureCapture capture))
  have exactWord : x = .i32 (UInt32.ofNat word.value) := by
    rw [Word32.ofUInt32_ofNat_value, field] at raw
    simpa using raw
  rw [exactWord] at eq field hx
  have second := PhysicalValueRel.witnessExtension ext right
  refine ⟨addr, final, _, base, ?_, pap_consumed_executionState q after frame cursor related,
    ext, mapped, ⟨app, saved, lane, laneAt, eq.symm⟩, pap_answer_physicalValueRel q hx second,
    fun tail => pap_consumed_returnPost q tail related clear hx second,
    ⟨_, live, counted, capture, counts, countedD.trans (liveD.trans dispatch.symm),
      miss, hit, field⟩, ?_⟩
  · rw [cursor, same, size, base]
  exact filtered_run q i (filteredPhysical_run_projPartial_tail q i _ [] resolved capture)
    counts (filteredPhysical_run_projMatch0_tail q i _ [] resolved miss)
    (filteredPhysical_run_projMatch1_tail q i _ [] resolved hit)
    (filteredPhysical_run_projField_tail q i _ [] resolved field)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
