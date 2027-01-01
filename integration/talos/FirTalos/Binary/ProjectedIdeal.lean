module

public import FirTalos.Binary.IdealLaws

/-!
# Projecting private calls in closed resident runs

The host logs successful imports, including silent ones. A resident observer
reads only reports. Project the trace at every step, leaving the control path
and the exhaustion witness intact. The closed observer uses the initial world.
Equality with the public hosted outcome therefore requires that it has the
same world. We keep that condition explicit at the comparison boundary.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.GenericTargetMachine

noncomputable section

variable {H : Type} {p : Ideal H ConcreteExternalEvent RawTargetResult}
  {observe : ConcreteExternalEvent → Option Observed} {world : Nat}
  {m : Wasm.Module} {env : HostEnv H} {s : StructuredWasmState H} {c : HostedOutcome}

/-- The world used by the closed resident observer. -/
def atWorld (w : Nat) : RawTargetBehavior → RawTargetBehavior
  | .terminates t _ r => .terminates t w r
  | .definedFail t _ e => .definedFail t w e
  | .silentDiverges t _ => .silentDiverges t w
  | .reacts f => .reacts f
  | .goesWrong t => .goesWrong t
  | .exhausted t _ e => .exhausted t w e

def projectOutcome (observe : ConcreteExternalEvent → Option Observed) (world : Nat)
    (c : HostedOutcome) : RawTargetBehavior :=
  atWorld world (filterMapEvents observe world c)

theorem projectOutcome_safe :
    (projectOutcome observe world c).isSafe ↔ c.isSafe := by
  cases c <;> try rfl
  simp only [projectOutcome, filterMapEvents]
  split <;> exact Iff.rfl

def Ideal.project (p : Ideal H ConcreteExternalEvent RawTargetResult)
    (observe : ConcreteExternalEvent → Option Observed) (world : Nat) :
    Ideal H Observed RawTargetResult where
  atomic := p.atomic
  trace a := (p.trace a).filterMap observe
  world _ := world
  terminal a vs := projectOutcome observe world (p.terminal a vs)
  classify k a := projectOutcome observe world (p.classify k a)

/-- Projection does not introduce a stop or change a successor. -/
theorem Ideal.project_step (i : Nat) :
    (p.project observe world).step m env i s =
      (p.step m env i s).map (projectOutcome observe world) id := by
  unfold Ideal.step targetStepWithTerminal
  dsimp only [Ideal.project]
  repeat' first | rfl | split
  all_goals simp_all only [↓reduceIte]
  all_goals split <;> first | rfl | contradiction

theorem Ideal.project_atTime (i : Nat) :
    atTime ((p.project observe world).step m env) s i =
      (atTime (p.step m env) s i).map (projectOutcome observe world) id := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [atTime_succ, atTime_succ, ih]
    cases atTime (p.step m env) s i with
    | inl => rfl
    | inr => exact Ideal.project_step _

theorem Ideal.Laws.project (laws : p.Laws m env) :
    (p.project observe world).Laws m env where
  emitted := laws.emitted
  grows i a b step := by
    rw [Ideal.project_step] at step
    have raw : p.step m env i a = .inr b := by
      cases eq : p.step m env i a <;> rw [eq] at step <;> cases step
      rfl
    obtain ⟨le, same, _⟩ := laws.grows i a b raw
    have pre := filterMap_tracePrefix observe le same
    dsimp only [Ideal.project]
    refine ⟨pre.1, fun j hj => ?_, fun eq => ⟨?_, rfl⟩⟩
    · rw [Array.getElem?_eq_getElem (hj.trans_le pre.1), Array.getElem?_eq_getElem hj]
      exact congrArg some (pre.2 j hj (hj.trans_le pre.1))
    · exact (Array.ext eq fun j hj hk => (pre.2 j hj hk).symm).symm
  ends {i a out} step safe := by
    rw [Ideal.project_step] at step
    cases eq : p.step m env i a <;> rw [eq] at step <;> cases step
    rcases laws.ends eq (projectOutcome_safe.mp safe) with ⟨r, rfl⟩ | ⟨e, rfl⟩
    · exact .inl ⟨r, rfl⟩
    · exact .inr ⟨e, rfl⟩

/-- Hidden calls can continue forever after the last visible report. In
that case the projected path settles at the shortest complete prefix. -/
theorem Ideal.Laws.project_runs (laws : p.Laws m env) (run : p.Runs m env s c) :
    (p.project observe world).Runs m env s (projectOutcome observe world c) := by
  cases run with
  | @finite i _ hit =>
    apply TraceRuns.finite (n := i)
    rw [Ideal.project_atTime, hit]
    rfl
  | @infinite states _ path outcome =>
    have path' : Path ((p.project observe world).step m env) s states := by
      refine ⟨path.start, fun j => ?_⟩
      rw [Ideal.project_step, path.follows]
      rfl
    refine .infinite path' ?_
    cases c <;> try contradiction
    · obtain ⟨k, rest⟩ := outcome
      exact ⟨k, fun j hj => ⟨congrArg (Array.filterMap observe) (rest j hj).1, rfl⟩⟩
    · rename_i f
      have emits : PathEmits (fun x => p.trace x.store) states f := outcome
      unfold projectOutcome
      by_cases inf : InfinitelyObserved observe f
      · rw [filterMapEvents_reacts world inf]
        exact pathEmits_observed emits inf
      · obtain ⟨cut, tail, _, h⟩ := filterMapEvents_silent world inf
        rw [h]
        obtain ⟨k, passed⟩ := emits.2 cut
        refine ⟨k, fun j hj => ⟨?_, rfl⟩⟩
        have size := (path.extendsTrace _ _ laws.grows hj).1
        exact (filterMap_eq_observedPrefix (observe := observe) (emits.1 j)).trans
          (tail.stable (passed.le.trans size))

end
end FirTalos.Linking
