module

public import FirTalos.Binary.HostedClosureStart
public import FirTalos.Binary.OperationCode
public import FirTalos.Binary.CacheFloor
import all Fir.Wasm.Emit.ResidentAllocator
import all FirTalos.Binary.HostedClosureStart

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays
open FirTalos.Linker (PlanResult persistentPlan)

open private free_takeClosureApplicationName isHelper_takeClosureApplicationName
  from FirTalos.Binary.HostedClosureStart
open FirTalos.Linking (postCacheSteps)
open FirTalos.Linking (midPreCacheSteps)
open Fir.Wasm.Emit.ResidentRuntime (takeClosureApplicationName)
open Fir.Wasm.Emit.ResidentLinker (applyStep applyPersistentPlan helperTailCalls RewritePlan)

/-- A take helper that reaches the first persistent plan survives the cache
step, the later persistent plan, tail-call helper generation, and final
placement with the global remapping recorded by `Ends`. -/
theorem transfer_take
    {pre : List ResidentLinker.Step}
    {s m1 probe m2 m3 out : Fir.Wasm.Module}
    {plan1 : RewritePlan} {d : ResidentPanicReport.Descriptor} {ρ : Nat → Nat}
    (hPlan1 : applyPersistentPlan
      (pre ++ [ResidentLinker.Step.allocator, .closureProjections,
        .closureMatches] ++ midPreCacheSteps).toArray s = .ok m1)
    (rPlan1 : PlanResult
      (pre ++ [ResidentLinker.Step.allocator, .closureProjections,
        .closureMatches] ++ midPreCacheSteps).toArray
      s m1 probe plan1)
    (hCacheStep : applyStep false .cacheSets m1 = .ok m2)
    (hPlan3 : applyPersistentPlan postCacheSteps.toArray m2 = .ok m3)
    (ends : Ends (helperTailCalls s.functions.size m3) out d ρ)
    {tf₀ : Function}
    (hTf0Name : tf₀.name = takeClosureApplicationName)
    (hSettled0 : Settled tf₀)
    (hReal : tf₀.body ≠ [])
    (hInPlan : Has probe.functions [tf₀])
    (hCalls : Calls (fun n => n = ResidentRuntime.releasedBlockRecyclerName ∨
      ∃ h : Function, h.name = n ∧ Settled h ∧ h.body ≠ [] ∧
        isHelper h.name = true ∧ Has probe.functions [h]) tf₀.body)
    (hSurvive : ∃ g ∈ out.functions, g.name = takeClosureApplicationName) :
    ∃ g ∈ out.functions, Moved ρ tf₀ g := by
  have transfer (f : Function) (hSet : Settled f) (real : f.body ≠ [])
      (helper : isHelper f.name = true) (here : Has probe.functions [f]) :
      ∃ g ∈ m2.functions, Same f g := by
    have inPlan := plan_new rPlan1 here (by
      intro h hh
      rw [List.mem_singleton.mp hh]
      exact ⟨real, helper⟩)
    obtain ⟨g, mem, same⟩ := inPlan f (List.mem_singleton_self _)
    obtain ⟨k, mem, more⟩ := FirTalos.Binary.HelperStays.step .cacheSets m1 m2
      hCacheStep g mem (same.settled hSet)
    exact ⟨k, mem, same.trans more⟩
  obtain ⟨tfM2, hTfM2Mem, hSameM2⟩ := transfer tf₀ hSettled0 hReal
    (by rw [hTf0Name]; exact isHelper_takeClosureApplicationName) hInPlan
  obtain ⟨gRec, hRecM1, _⟩ := FirTalos.Binary.HelperStays.plan_allocator
    (pre := pre) (mid := .closureProjections :: .closureMatches :: midPreCacheSteps)
    (by simp [List.append_assoc]) hPlan1
  have callsM2 : Calls (fun n => ∃ g ∈ m2.functions, g.name = n) tfM2.body := by
    rw [hSameM2.body]
    refine Calls.imp ?_ _ hCalls
    rintro n (rfl | ⟨h, rfl, settled, real, helper, here⟩)
    · have has := hRecM1.stay (recycle_group gRec)
        (FirTalos.Binary.HelperStays.step .cacheSets m1 m2 hCacheStep)
      obtain ⟨g, mem, same⟩ := has _ (List.mem_cons_self ..)
      exact ⟨g, mem, same.name⟩
    · obtain ⟨g, mem, same⟩ := transfer h settled real helper here
      exact ⟨g, mem, same.name⟩
  have kept : ∃ g ∈ m3.functions, Same tf₀ g := by
    rcases persistentPlan postCacheSteps.toArray m2 m3 hPlan3 with
      ⟨_, rfl⟩ | ⟨_, _, plan⟩
    · exact ⟨tfM2, hTfM2Mem, hSameM2⟩
    · obtain ⟨g, mem, same⟩ := plan_one plan hTfM2Mem
        (hSameM2.settled hSettled0) callsM2
      exact ⟨g, mem, hSameM2.trans same⟩
  obtain ⟨tfM3, hTfM3Mem, hSameM3⟩ := kept
  obtain ⟨tfX, hTfXMem, hSameX⟩ :=
    FirTalos.Binary.HelperStays.tails_stay s.functions.size m3 tfM3 hTfM3Mem
      (hSameM3.settled hSettled0)
  have hSameX' := hSameM3.trans hSameX
  have hTfXName : tfX.name = takeClosureApplicationName := hSameX'.name.trans hTf0Name
  have hFree : Linker.Free tfX.name := hTfXName ▸ free_takeClosureApplicationName
  obtain ⟨g, mem, same⟩ := hSurvive
  have eq := FirTalos.Binary.HelperStays.ends_moved ends hTfXMem hFree mem
    (same.trans hTfXName.symm)
  subst g
  exact ⟨_, mem, hSameX'.name, hSameX'.params, hSameX'.results,
    hSameX'.locals, congrArg (Linker.regl ρ) hSameX'.body⟩

end FirTalos.Linking
