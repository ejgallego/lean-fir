import Fir.LeanIR.Interpreter

/-!
Source safety for the existing impure LCNF machine. A diagnostic is still
observable by interpreter clients. Here a program promises never to produce
one. The promise concerns all permitted replies, including those a particular
executable provider does not choose.
-/
namespace Fir.LeanIR.Impure

/-- The provider must answer wherever the protocol admits a reply. The
protocol need not specify unrelated calls. Unlike `Implements`, this excludes
a provider that always rejects a nonempty protocol. -/
def ExternalImpl.Serves (impl : ExternalImpl) (spec : ExternalSpec) : Prop :=
  ∀ req rt, (∃ reply, spec req rt reply) →
    ∃ reply, impl.call req rt = .ok reply ∧ spec req rt reply

namespace Safety

variable {spec : ExternalSpec} {post : Value → Prop} {s : MachineState}

/-- A final state has yielded a value to the top level. All other states
must have at least one successor, including states waiting for a provider. -/
inductive Progress (spec : ExternalSpec) (post : Value → Prop) (s : MachineState) : Prop where
  /-- Only a top-level yield counts as a completed return. -/
  | returned {v} (control : s.control = .yielded v) (stack : s.frames = []) (ok : post v)
  /-- At a request the transition witnesses at least one permitted reply. -/
  | step {t} (transition : Step spec s t)

/-- Safety does not assume termination. It quantifies over all finite paths
of the existing relational semantics, including the empty path. -/
def Safe (spec : ExternalSpec) (post : Value → Prop) (s : MachineState) : Prop :=
  ∀ n t, Steps spec n s t → Progress spec post t

/-- The continuation must hold for *all* successors. An empty protocol
cannot discharge progress at an external call. -/
structure Advances (spec : ExternalSpec) (post : Value → Prop)
    (next : MachineState → Prop) (s : MachineState) : Prop where
  /-- Rule out a stuck state even if preservation would hold vacuously. -/
  progress : Progress spec post s
  /-- A provider can choose any permitted successor. -/
  preserve : ∀ t, Step spec s t → next t

variable {next : MachineState → Prop}

theorem Advances.internal {t} (eq : coreStep s = .next t) (ok : next t) :
    Advances spec post next s := by
  refine ⟨.step (.internal eq), ?_⟩
  intro u step
  cases step <;> simp_all

theorem Advances.returned {v} (control : s.control = .yielded v)
    (stack : s.frames = []) (ok : post v) : Advances spec post next s := by
  refine ⟨.returned control stack ok, ?_⟩
  intro u step
  cases step <;> simp_all [coreStep]

theorem Advances.external {q w} (eq : coreStep s = .external q w)
    (available : ∃ r, spec q w.runtime r)
    (resume : ∀ r, spec q w.runtime r → next (resumeExternal q w r)) :
    Advances spec post next s := by
  obtain ⟨r, ok⟩ := available
  refine ⟨.step (.external eq ok), ?_⟩
  intro u step
  cases step with
  | internal h => simp [eq] at h
  | external h reply =>
    rw [eq] at h
    cases h
    exact resume _ reply

theorem invariant {I : MachineState → Prop}
    (preserve : ∀ t, I t → Advances spec post I t) (init : I s) :
    Safe spec post s := by
  intro n t path
  induction path with
  | refl => exact (preserve _ init).progress
  | step first _ ih => exact ih ((preserve _ init).preserve _ first)

/-- Connect one relational obligation to the provider's actual choice. -/
private theorem Progress.execute {impl : ExternalImpl}
    (h : Progress spec post s) (host : impl.Serves spec) :
    match executeStep impl s with
    | .done obs => ∃ v, obs = observe s (.returned v) ∧ post v
    | .next t => Step spec s t := by
  cases h with
  | returned control stack ok =>
    simp only [executeStep, coreStep, control, stack]
    exact ⟨_, rfl, ok⟩
  | step transition =>
    cases transition with
    | internal eq =>
      simp only [executeStep, eq]
      exact .internal eq
    | external eq reply =>
      obtain ⟨_, hit, ok⟩ := host _ _ ⟨_, reply⟩
      simp only [executeStep, eq, hit]
      exact .external eq ok

/-- A finite prefix cannot end in a diagnostic. Exhaustion leaves a safe
residual machine, which can itself be resumed with any serving provider. -/
theorem Safe.run {impl : ExternalImpl} (safe : Safe spec post s)
    (host : impl.Serves spec) (fuel : Nat) :
    match Impure.run fuel impl s with
    | .done obs => ∃ v, obs.outcome = .returned v ∧ post v
    | .outOfFuel t => Steps spec fuel s t ∧ Safe spec post t := by
  induction fuel generalizing s with
  | zero => exact ⟨.refl _, safe⟩
  | succ fuel ih =>
    have h := (safe 0 s (.refl s)).execute host
    rw [Impure.run]
    cases eq : executeStep impl s <;> rw [eq] at h
    case done =>
      obtain ⟨v, rfl, ok⟩ := h
      exact ⟨v, rfl, ok⟩
    case next t =>
      have step := h
      have tail := ih (s := t) fun n u path => safe (n + 1) u (.step step path)
      simp only
      cases runEq : Impure.run fuel impl t <;> rw [runEq] at tail
      · exact tail
      · exact ⟨.step step tail.1, tail.2⟩

/-- A diagnostic on a safe input identifies a reachable protocol violation.
The provider may have declined the request or returned an out-of-contract
answer before the diagnostic. Its fault tag alone cannot tell us which. -/
theorem Safe.fault {impl : ExternalImpl} {fuel : Nat} {obs : Observation} {f : RuntimeFault}
    (safe : Safe spec post s) (done : Impure.run fuel impl s = .done obs)
    (fault : obs.outcome = .fault f) :
    ∃ n < fuel, ∃ t q w, ExecSteps impl n s t ∧ Steps spec n s t ∧
      coreStep t = .external q w ∧ (∃ r, spec q w.runtime r) ∧
      ¬ ∃ r, impl.call q w.runtime = .ok r ∧ spec q w.runtime r := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [Impure.run] at done
    by_cases moves : ∃ t, Step spec s t ∧ executeStep impl s = .next t
    · obtain ⟨t, step, hit⟩ := moves
      rw [hit] at done
      have tail : Safe spec post t := fun _ _ h => safe _ _ (.step step h)
      obtain ⟨n, lt, u, q, w, exec, path, rest⟩ := ih tail done
      exact ⟨n + 1, Nat.succ_lt_succ lt, u, q, w, .step hit exec, .step step path, rest⟩
    cases safe 0 s (.refl s) with
    | returned ctrl stack _ =>
      simp only [executeStep, coreStep, ctrl, stack, RunResult.done.injEq] at done
      subst obs
      contradiction
    | step transition =>
      cases transition with
      | internal eq =>
        exact False.elim (moves ⟨_, .internal eq, by simp [executeStep, eq]⟩)
      | external eq ok =>
        refine ⟨0, Nat.succ_pos _, s, _, _, .refl s, .refl s, eq, ⟨_, ok⟩, ?_⟩
        rintro ⟨_, hit, reply⟩
        exact moves ⟨_, .external eq reply, by simp [executeStep, eq, hit]⟩

/-- A decreasing natural rank bounds the number of transitions. Reading the
terminal observation takes one additional unit of interpreter fuel. -/
theorem bounded {I : Nat → MachineState → Prop} {n : Nat}
    (decrease : ∀ k t, I k t →
      Advances spec post (fun u => ∃ j < k, I j u) t)
    (init : I n s) {impl : ExternalImpl} (host : impl.Serves spec)
    {fuel : Nat} (room : n < fuel) :
    ∃ t v, Impure.run fuel impl s = .done (observe t (.returned v)) ∧ post v := by
  induction fuel generalizing s n with
  | zero => omega
  | succ fuel ih =>
    have step := decrease n s init
    have h := step.progress.execute host
    rw [Impure.run]
    cases eq : executeStep impl s <;> rw [eq] at h
    case done =>
      obtain ⟨v, rfl, ok⟩ := h
      exact ⟨s, v, rfl, ok⟩
    case next =>
      obtain ⟨j, lt, ok⟩ := step.preserve _ h
      exact ih ok (by omega)

end Safety
end Fir.LeanIR.Impure
