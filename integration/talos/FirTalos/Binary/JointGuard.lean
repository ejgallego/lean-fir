import FirTalos.Binary.JointIdle

/-!
# Two guards of the host

The operations of the linked module are proved for the host with the guard `strict`. The hosted run of a program with
closures needs the guard `strictIn (TablesFit program)`, which refuses more calls (`HostedClosureIdle`). A run that the
second guard never refuses is state for state a run with the first guard. So no operation is proved twice.

`Refuses` compares two hosts, `resolved_refuses` proves it for two guards, and `atTime_guard`, `runs_guard` and
`IdleRun.guard` take the run over.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Wasm Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open Fir.Wasm.Concrete Headroom
open private atomic_env from FirTalos.Binary.JointIdle

/-- The host `env'` answers as `env` or refuses the call. -/
def Refuses (m : Wasm.Module) (env' env : HostEnv Host) : Prop :=
  ∀ (l : Nat) (imp : ImportDecl), m.imports[l]? = some imp → ∃ f' f : HostFn Host, env'.funcs[l]? = some f' ∧ env.funcs[l]? = some f ∧ ∀ a args,
    f'.invoke a args = f.invoke a args ∨ ∃ msg, f'.invoke a args = .Trap (refused a) msg

/-- Every call that `tight` accepts, `wide` accepts too. -/
def Tighter (tight wide : CallGuard) : Prop :=
  ∀ op a args, tight.test op a args = true → wide.test op a args = true

theorem strictIn_tighter (fits : SpecHeap.ClosureTables → Prop) : Tighter (.strictIn fits) .strict := fun _ _ _ ok =>
  @decide_eq_true _ (Classical.propDecidable _) (@of_decide_eq_true _ (Classical.propDecidable _) ok).justified

private theorem kind_unique {x y : Option Fir.Wasm.AbiKind}
    (eq : (match x with | none => #[] | some k => #[k]) = (match y with | none => #[] | some k => #[k])) : x = y := by
  cases x <;> cases y <;> simp_all

/-- The hosts of one module with two guards. -/
theorem resolved_refuses {hosted : HostedArtifact} {tight wide : CallGuard} {hosts' hosts : FirTalos.Concrete.ResolvedHosts}
    (tighter : Tighter tight wide) (resolved' : resolveHostsIn (.lists tight) hosted.symbolic = .ok hosts')
    (resolved : resolveHostsIn (.lists wide) hosted.symbolic = .ok hosts) :
    Refuses hosted.adapted.wasmModule hosts'.env hosts.env := by
  intro l imp imported
  have lt : l < hosted.symbolic.imports.size :=
    adapt_preserves_import_count hosted.adaptedFromSource ▸ (List.getElem?_eq_some_iff.mp imported).1
  have found := Array.getElem?_eq_getElem lt
  cases key : hosted.symbolic.imports[l].key with
  | runtime op =>
    obtain ⟨host', at', fn', _⟩ := resolveHostsIn_runtime_at resolved' found key
    obtain ⟨host, at_, fn, _⟩ := resolveHostsIn_runtime_at resolved found key
    refine ⟨host'.function, host.function, by simp [FirTalos.Concrete.ResolvedHosts.env, at'], by simp [FirTalos.Concrete.ResolvedHosts.env, at_], ?_⟩
    simp only [hostFnIn?, Option.map_eq_some_iff] at fn' fn
    obtain ⟨f, base, eq'⟩ := fn'
    obtain ⟨_, base', eq⟩ := fn
    cases base.symm.trans base'
    intro a args
    rw [← eq', ← eq]
    simp only [CallGuard.wrap]
    by_cases ok : tight.test op a args = true
    · exact .inl (by rw [if_pos ok, if_pos (tighter _ _ _ ok)])
    · exact .inr ⟨_, if_neg ok⟩
  | external name =>
    obtain ⟨types', kind', host', typed', shape', _, at', fn'⟩ := resolveHostsIn_external_at resolved' found key
    obtain ⟨types, kind, host, typed, shape, _, at_, fn⟩ := resolveHostsIn_external_at resolved found key
    cases typed'.symm.trans typed
    cases kind_unique (shape'.symm.trans shape)
    exact ⟨host'.function, host.function, by simp [FirTalos.Concrete.ResolvedHosts.env, at'], by simp [FirTalos.Concrete.ResolvedHosts.env, at_],
      fun _ _ => .inl (by rw [fn', fn])⟩

variable {m : Wasm.Module} {env' env : HostEnv Host} {ordinary : Nat → Prop} {cache : CacheProjection}
  {fallback : Nat → Store Host → HostedOutcome} {s : StructuredWasmState Host} {i k : Nat}

private theorem refused_fallback (a : Store Host) :
    classifyHeapTrap (viewEvents id) fallback k (refused a) = fallback k (refused a) := by
  simp [classifyHeapTrap, refused, ConcreteError.toTrap]

/-- A step that does not end in the fallback is not a refusal. -/
theorem step_guard (refuses : Refuses m env' env)
    (unused : ∀ a, returnMachine cache fallback m env' k s ≠ .inl (fallback k a)) :
    returnMachine cache fallback m env k s = returnMachine cache fallback m env' k s := by
  obtain ⟨store, control, frames⟩ := s
  cases control with
  | running ls p =>
    cases p with
    | nil => cases frames with
      | nil => rfl
      | cons frame => cases frame <;> rfl
    | cons inst rest =>
      by_cases call : ∃ l, inst = .call l
      · obtain ⟨l, rfl⟩ := call
        cases imported : m.imports[l]? with
        | none => simp only [returnMachine, targetStepWithTerminal, imported]
        | some imp =>
          obtain ⟨f', f, at', at_, same⟩ := refuses l imp imported
          rcases same store (ls.values.take imp.params.length).reverse with same | ⟨msg, trapped⟩
          · simp only [returnMachine, targetStepWithTerminal, imported, execOne_call_eq, Wasm.run, at', at_, same]
          · refine absurd ?_ (unused (refused store))
            simp only [returnMachine, targetStepWithTerminal, imported, execOne_call_eq, Wasm.run, at', trapped,
              refused_fallback]
      · by_cases atomic : hostedAtomic inst = true
        · have same := atomic_env (m := m) (env' := env) (env := env') (a := store) (ls := ls) atomic
          cases inst <;> first | (cases atomic; done) | simp only [returnMachine, targetStepWithTerminal, atomic, same]
        · cases inst <;> first
            | exact absurd ⟨_, rfl⟩ call
            | exact absurd rfl atomic
            | rfl
            | (rename_i a b; cases a <;> cases b <;> rfl)
  | breaking level => cases level <;> rcases frames with _ | ⟨_ | _ | _, _⟩ <;> rfl
  | _ => rcases frames with _ | ⟨_ | _ | _, _⟩ <;> rfl

/-- The run from `s` never ends in the fallback. -/
def Unrefused (m : Wasm.Module) (env : HostEnv Host) (cache : CacheProjection)
    (fallback : Nat → Store Host → HostedOutcome) (s : StructuredWasmState Host) : Prop :=
  ∀ i k a, atTime (returnMachine cache fallback m env) s i ≠ .inl (fallback k a)

theorem atTime_guard (refuses : Refuses m env' env) (unused : Unrefused m env' cache fallback s) (i : Nat) :
    atTime (returnMachine cache fallback m env) s i = atTime (returnMachine cache fallback m env') s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [atTime_succ, atTime_succ, ih]
    cases at_ : atTime (returnMachine cache fallback m env') s i with
    | inl => rfl
    | inr x =>
      refine step_guard refuses fun a eq => unused (i+1) i a ?_
      rw [atTime_succ, at_]
      exact eq

theorem IdleRun.guard (refuses : Refuses m env' env) (unused : Unrefused m env' cache fallback s)
    (idle : IdleRun m env' ordinary cache fallback s) : IdleRun m env ordinary cache fallback s :=
  fun i x at_ => idle i x ((atTime_guard refuses unused i).symm.trans at_)

/-- A run with an outcome that the fallback does not give. -/
theorem Unrefused.of_run {c : HostedOutcome} (run : TraceRuns (returnMachine cache fallback m env) hostedTrace hostedWorld s c)
    (unused : ∀ k a, c ≠ fallback k a) : Unrefused m env cache fallback s := by
  intro i k a at_
  cases run with
  | @finite n _ stop =>
    rcases Nat.le_total i n with le | le
    · exact unused k a (Sum.inl.inj (stop.symm.trans (stopped at_ le)))
    · exact unused k a (Sum.inl.inj ((stopped stop le).symm.trans at_))
  | infinite path => cases (path.atTime_eq i).symm.trans at_

theorem runs_guard {c : HostedOutcome} (refuses : Refuses m env' env) (unused : Unrefused m env' cache fallback s)
    (run : TraceRuns (returnMachine cache fallback m env') hostedTrace hostedWorld s c) :
    TraceRuns (returnMachine cache fallback m env) hostedTrace hostedWorld s c := by
  cases run with
  | finite stop => exact .finite ((atTime_guard refuses unused _).trans stop)
  | infinite path outcome =>
    exact .infinite ⟨path.start, fun i => (step_guard refuses fun a eq => by
      rw [path.follows i] at eq; cases eq).trans (path.follows i)⟩ outcome

/-- A run within the bound of the heap is not refused. -/
theorem Unrefused.of_bounded {tgt : TargetOracle}
    (bound : ∀ i, Bounded (atTime (returnMachine cache (hostedServices.trap tgt) m env) s i)) :
    Unrefused m env cache (hostedServices.trap tgt) s := by
  intro i k a at_
  have fit := bound i
  rw [at_] at fit
  simp only [hostedServices] at fit
  split at fit <;> exact fit

end FirTalos.Linking.Joint
