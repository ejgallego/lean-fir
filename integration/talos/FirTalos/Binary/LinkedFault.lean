module

public import FirTalos.Binary.LinkedRuns

/-!
A finite prefix ending at an explicit Wasm trap can be transported without
assuming that the whole hosted run is safe. The linker keeps the unreachable
instruction. An allocation in the prefix may instead exhaust memory.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Compiler FirTalos.Correctness FirTalos.Binary.Endless
open FirTalos.GenericTargetMachine FirTalos.ExecSteps

variable {H E R E₀ R₀ : Type}
  {T : Table} {m n : Module} {env : HostEnv H} {Rel : Store H → Store Unit → Prop}
  {full : Store Unit → Prop} {ends : Store H → Prop} {o : Observer E R} {p : Ideal H E₀ R₀}
  {Ev : E → E₀ → Prop} {Res : R → R₀ → Prop}

/-- When the ideal machine reaches an explicit trap, the observer reads
the related store. If the linked run stops earlier its trace is a prefix of the
already visible events and it supplies an exhaustion witness. -/
theorem Linked.unreachable (L : Linked T m n env Rel (shows o) full ends)
    (laws : p.Laws m env) (agree : Agrees o p m env Rel full ends Ev Res) (emitted : Emitted n)
    {a : StructuredWasmState H} {b : StructuredWasmState Unit} (rel : Related T m Rel a b) (fit : Fits b)
    {k : Nat} {s : StructuredWasmState H} {locals : Locals} {rest : Program}
    (enough : ∀ i < k, ∀ u, atTime (p.step m env) a i = .inr u → Supplied m u)
    (reached : atTime (p.step m env) a k = .inr s)
    (fault : s.control = .running locals (.unreachable :: rest))
    {d : Behavior E R ExhaustionWitness} (linked : o.Runs n b d) :
    (∃ b' j, Rel s.store b' ∧ d = o.trapped j b') ∨
    ∃ tr w e, d = .exhausted tr w e ∧ TracePrefixRel Ev tr (p.trace s.store) := by
  rcases L.follow laws emitted rel fit enough reached with
    ⟨⟨⟨st, ctl, frames⟩, j⟩, here⟩ | ⟨i, lt, u, x, at_, here, ex⟩
  · obtain ⟨⟨stores, f, controls, _⟩, _, time⟩ := here
    dsimp only at stores controls time
    rw [fault] at controls
    cases controls with
    | running _ code =>
      cases code with
      | plain same _ =>
        cases same
        refine .inl ⟨st, j, stores, Observer.runs_unique linked (.finite (n := j + 1) ?_)⟩
        rw [atTime_succ, time]
        dsimp only
        rw [step_ordinary (by rfl), execOne.eq_def]
  · obtain ⟨e, endAt⟩ := L.exhaustion emitted agree linked here ex
    exact .inr ⟨_, _, e, endAt,
      (laws.later at_ (agree.report here.related.store).1 (Nat.le_of_lt lt) reached).1⟩

end FirTalos.Linking
