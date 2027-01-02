module

public import FirTalos.Binary.Outside.ProbePolicy

/-!
# Fall-through for a batch of the closed-application linker

Look up each declaration on the actual probe. A call outside the
probe stays a call by construction of the rewrite plan.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.ProbeFlow

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Linker (planCode PlanResult probeModule planTargets)
open Fir.Wasm.Emit.ResidentLinker (RewritePlan rewriteProbeName rewriteProbeLabel)

theorem plan {steps : Array ResidentLinker.Step} {m out p : FwModule} {plan : RewritePlan}
    (r : PlanResult steps m out p plan) (batchMoves : Moves (probeModule m).functions p.functions) :
    Preserves (planCode plan) := by
  apply Preserves.of_declarations
  intro n
  rcases r.code (.declaration n) with same | ⟨i, l, target, block⟩
  · exact .inl ⟨n, same⟩
  let probe : FwFunction := { name := rewriteProbeName, params := #[], results := #[], locals := #[]
                              body := (planTargets m).toList.zipIdx.map fun (t, i) =>
                                Instruction.block (rewriteProbeLabel i) [.call t] }
  have at_ : (probeModule m).functions[m.functions.size]? = some probe := by
    simp only [probeModule]
    rw [Array.getElem?_push, ite_eq_left (by simp)]
  have cells : Cells probe := ⟨by show rewriteProbeName ≠ _; decide_names, fun i mem => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem; exact ⟨_, _, rfl⟩⟩
  obtain ⟨g, there, move⟩ := batchMoves _ _ at_
  have here : probe.body[i]? = some (.block (rewriteProbeLabel i) [.call (.declaration n)]) := by
    show (List.map _ _)[i]? = _
    rw [List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList, target]; simp
  obtain ⟨q, put, ok⟩ := (move cells).2 i _ _ here (.inl ⟨n, rfl⟩)
  obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp there
  rw [getElem!_pos p.functions _ lt, eq, put] at block
  cases block
  exact ok

end FirTalos.Linking.Joint.ProbeFlow
