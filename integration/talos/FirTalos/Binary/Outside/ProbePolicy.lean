module

public import FirTalos.Binary.Outside.ProbeComposite
import all FirTalos.Binary.LinkerStringRead

/-!
# Every declaration block survives a closed application batch

The early runtime steps preserve the direct declaration slots outright.
The external families may also rename a destination or leave inline
code at the slot. Neither cache installation nor tail-call elimination
runs on a planning function.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.ProbeFlow

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.HelperExports (Post)

open FirTalos.Binary.LinkerStringRead
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps isTailCallStep)
open private getTag_slots_id isShared_slots_id getObjTagNat_slots_id readProj_slots_id
  allocator_slots_id closureProj_slots_id closureMatch_slots_id constructors_slots_id
  literals_slots_id partialApps_slots_id setters_slots_id inc_slots_id
  releases_slots_id tagSetters_slots_id from FirTalos.Binary.LinkerStringRead

def Allowed (s : ResidentLinker.Step) : Prop :=
  s ≠ .cacheSets → isTailCallStep s = false →
  ∀ m : FwModule, Post (fun out => Moves m.functions out.functions) (applyStep false s m)

private theorem via_slots {s : ResidentLinker.Step}
    (slots : ∀ (m : FwModule) n,
      Post (fun out => Slots n n m.functions out.functions) (applyStep false s m)) :
    Allowed s := by
  intro _ light m out run
  exact Moves.of_slots (step_track light (fun _ h => False.elim h) m out run)
    (fun n => ⟨n, slots m n out run⟩)

private theorem no_tag_declaration {n : Name} :
    ∀ x ∈ ResidentRuntime.callSiteRewrites.toList, x.target ≠ .declaration n := by
  intro x mem
  simp [ResidentRuntime.callSiteRewrites] at mem
  subst x
  intro eq
  cases eq

set_option maxHeartbeats 850000 in
theorem closed (m : FwModule) (exports : Array Name) :
    ∀ s ∈ (ResidentLinker.closedApplicationAvailablePolicy m exports).steps.toList, Allowed s := by
  intro s mem
  change s ∈ (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps).toList at mem
  rcases Array.mem_append.mp (Array.mem_toList_iff.mp mem) with common | family
  · have present := (Array.mem_filter.mp common).1
    simp [ResidentLinker.commonSteps] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (getTag_slots_id no_tag_declaration m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (isShared_slots_id m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (getObjTagNat_slots_id m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (readProj_slots_id m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (allocator_slots_id m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (closureProj_slots_id m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (closureMatch_slots_id m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (constructors_slots_id m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (literals_slots_id _ m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (partialApps_slots_id m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (setters_slots_id m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (inc_slots_id m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (releases_slots_id m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (tagSetters_slots_id m)
    · exact fun h => (h rfl).elim
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.scalar m)
  · have present := family
    simp [ResidentLinker.closedApplicationFamilySteps] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.numeric m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.big m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.arith m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.fixed m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.float m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.array m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.bytes m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.mod m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.shift m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.platform m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.size m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.strings m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.hash m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.name m)
    · apply via_slots
      intro m n
      unfold applyStep
      exact HelperExports.transform_post (literals_slots_id _ m)
    · intro _ _ m
      unfold applyStep
      exact HelperExports.transform_post (ProbeFlow.fallbacks m)
    · intro _ h
      cases h

theorem batch {xs ss : List ResidentLinker.Step} (steps : Batch xs ss)
    (all : ∀ s ∈ xs, Allowed s) (m out : FwModule) (ok : applySteps false xs m = .ok out) :
    Moves m.functions out.functions := by
  induction xs generalizing m with
  | nil => rw [applySteps] at ok; cases ok; exact .refl _
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨mid, step, rest⟩ := Linker.bind_ok ok
    obtain ⟨nc, nt⟩ := steps.light s (by simp)
    exact (all s (by simp) nc nt m mid step).trans
      (ih ⟨fun s mem => steps.light s (List.mem_cons_of_mem _ mem), steps.closed⟩
        (fun s mem => all s (List.mem_cons_of_mem _ mem)) mid rest)

end FirTalos.Linking.Joint.ProbeFlow
