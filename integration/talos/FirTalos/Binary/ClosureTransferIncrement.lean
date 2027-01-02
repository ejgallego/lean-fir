module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.OperationCode
public import FirTalos.Binary.CacheFloor
public import FirTalos.Binary.ReadWriteOpsPlaced

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays
open FirTalos.Linker (PlanResult persistentPlan)

open Fir.Wasm.Emit.ResidentLinker (applyStep applyPersistentPlan helperTailCalls RewritePlan)

/-- The increment helper emitted for closure capture retention survives the
closure transfer pipeline, up to placement of unrelated globals. -/
theorem transfer_take_increment
    {pre : List ResidentLinker.Step}
    {midPreCacheSteps postCacheSteps : List ResidentLinker.Step}
    {s m1 probe m2 m3 out : Fir.Wasm.Module}
    {plan1 : RewritePlan} {d : ResidentPanicReport.Descriptor} {ρ : Nat → Nat}
    (_hPlan1 : applyPersistentPlan
      (pre ++ [ResidentLinker.Step.allocator, .closureProjections,
        .closureMatches] ++ midPreCacheSteps).toArray s = .ok m1)
    (rPlan1 : PlanResult
      (pre ++ [ResidentLinker.Step.allocator, .closureProjections,
        .closureMatches] ++ midPreCacheSteps).toArray
      s m1 probe plan1)
    (hCacheStep : applyStep false .cacheSets m1 = .ok m2)
    (hPlan3 : applyPersistentPlan postCacheSteps.toArray m2 = .ok m3)
    (ends : Ends (helperTailCalls s.functions.size m3) out d ρ)
    {f : Fir.Wasm.Function} {k : Nat}
    (inc : Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction k 1 true = .ok f)
    (inPlan : Has probe.functions [f])
    (survive : ∃ g ∈ out.functions, g.name = f.name) :
    ∃ g ∈ out.functions, Same f g := by
  have root : Rooted #[f] f := increment_rooted inc (by simp)
  have installed : Has m1.functions [f] := plan_new rPlan1 inPlan (by
    intro x mem
    rcases List.mem_singleton.mp mem with rfl
    exact ⟨root.real, root.helper⟩)
  obtain ⟨f1, f1mem, same1⟩ := installed f (List.mem_singleton_self _)
  obtain ⟨f2, f2mem, cacheSame⟩ :=
    FirTalos.Binary.HelperStays.step .cacheSets m1 m2 hCacheStep f1 f1mem
      (same1.settled root.settled)
  have same2 : Same f f2 := same1.trans cacheSame
  have silent := increment_silent inc
  have calls2 : Calls (fun n => ∃ g ∈ m2.functions, g.name = n) f2.body := by
    rw [same2.body]
    exact silent.imp (fun _ no => no.elim) _
  have kept : ∃ g ∈ m3.functions, Same f g := by
    rcases persistentPlan postCacheSteps.toArray m2 m3 hPlan3 with
      ⟨_, rfl⟩ | ⟨_, _, plan⟩
    · exact ⟨f2, f2mem, same2⟩
    · obtain ⟨f3, f3mem, same3⟩ := plan_one plan f2mem
        (same2.settled root.settled) calls2
      exact ⟨f3, f3mem, same2.trans same3⟩
  obtain ⟨f3, f3mem, same3⟩ := kept
  obtain ⟨fX, fXmem, sameX⟩ :=
    FirTalos.Binary.HelperStays.tails_stay s.functions.size m3 f3 f3mem
      (same3.settled root.settled)
  have sameX' : Same f fX := same3.trans sameX
  obtain ⟨g, gmem, sameName⟩ := survive
  have free : FirTalos.Linker.Free fX.name := sameX'.name ▸ increment_free inc
  have moved := FirTalos.Binary.HelperStays.ends_moved ends fXmem free gmem
    (sameName.trans sameX'.name.symm)
  have still : Still f.body := increment_still_body inc
  have stillX : Still fX.body := by
    intro rename
    rw [sameX'.body]
    exact still rename
  refine ⟨g, gmem, ?_⟩
  subst g
  exact sameX'.trans ⟨rfl, rfl, rfl, rfl, stillX ρ⟩

end FirTalos.Linking
