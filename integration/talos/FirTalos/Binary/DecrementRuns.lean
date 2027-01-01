module

public import FirTalos.Binary.DecrementHost

/-!
# Leaving out decrements: hosted runs

`rawAt_pass`: a module after the pass has the hosted runs of the module before it.
The premise is about the run before the pass. At a decrement of a local that has
kind `tagged`, the word in the local has no counter (`TaggedKinds`).
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.SilentRuns FirTalos.HostedSteps
open FirTalos.TailCallRefinement Fir.Compiler Fir.Compiler.Contract

section Sites

variable {R : Type}

/-- A local of kind `tagged` holds a word without a counter where it is released. -/
def TaggedKinds (g : Function → Function) (m : Module) (mod : Wasm.Module)
    (step : SilentRuns.Step Host ConcreteExternalEvent R) (start : StructuredWasmState Host) (f₀ : Function) : Prop :=
  ∀ {t s f fs ls i k p}, atTime step start t = .inr s → Active (source g m) mod step start f₀ t (f :: fs) →
    s.control = .running ls (.localGet i :: .call k :: p) → kindAt f i = some .tagged →
    (∃ a o, callIndex? m (checked a o) = some k) →
    ∃ w, ls.get i = some (.i32 w) ∧ Uncounted s.store.host.runtime.heap (Word32.ofUInt32 w)

variable {g : Function → Function} {m : Module} {spell : Lean.Name → String} {pre post : AdaptedModule}
  {hosts hosts' : FirTalos.Concrete.ResolvedHosts}
  {trace : Wasm.Store Host → Array ConcreteExternalEvent}
  {terminal : Wasm.Store Host → List Wasm.Value → Behavior ConcreteExternalEvent R ExhaustionWitness}
  {classify : Nat → Wasm.Store Host → Behavior ConcreteExternalEvent R ExhaustionWitness}
  {start : StructuredWasmState Host} {f₀ : Function}

theorem tagged_drops (adapted : FirTalos.adapt m spell = .ok pre)
    (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts) (empty : start.store.host.failure? = none)
    (kinds : TaggedKinds g m pre.wasmModule
      (targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule hosts.env) start f₀) :
    DropsHold (rules m (pass g m)) (source g m) pre.wasmModule hosts.env
      (targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule hosts.env) start f₀ := by
  intro t s f fs ls i k p now active at_ ⟨kind, a, o, index⟩
  obtain ⟨w, local_, free⟩ := kinds now active at_ kind ⟨a, o, index⟩
  obtain ⟨_, h, _, found, fn, _⟩ := runtime_host adapted resolved index
  cases fn
  exact ⟨w, _, local_, found, free.call (marker_empty adapted resolved empty t now).1 a o⟩

end Sites

variable {services : HostServices} {oracle : TargetOracle} {before after : HostedArtifact}
  {g : Function → Function} {hosts hosts' : FirTalos.Concrete.ResolvedHosts}
  {symbol : HostedExport} {init : TargetInit} {store : Wasm.Store Host} {read : CacheProjection}

/-- Hosted runs do not change, except for the number of steps before a trap. -/
theorem rawAt_pass_resolved (refined : ∀ f, Refined f (g f)) (passed : after.symbolic = pass g before.symbolic)
    (resolved : FirTalos.Concrete.resolveHosts before.symbolic = .ok hosts)
    (resolved' : FirTalos.Concrete.resolveHosts after.symbolic = .ok hosts')
    (empty : store.host.failure? = none)
    (tagged : ∀ {f w}, before.symbolic.functions[symbol.sourceIndex]? = some f →
      before.adapted.wasmModule.funcs[symbol.sourceIndex]? = some w →
      TaggedKinds g before.symbolic before.adapted.wasmModule
        (returnMachine read (services.trap oracle) before.adapted.wasmModule hosts.env) (entryFrame store w init) (g f))
    {new old : RawTargetBehavior} (run : rawAt services oracle after symbol init store read new)
    (run' : rawAt services oracle before symbol init store read old) :
    new = old ∨ ∃ n k st,
      new = filterMapEvents (services.observe oracle) init.world
        (classifyHeapTrap (viewEvents id) (services.trap oracle) n st) ∧
      old = filterMapEvents (services.observe oracle) init.world
        (classifyHeapTrap (viewEvents id) (services.trap oracle) k st) := by
  obtain ⟨newSymbolic, newAdapted, adapted'⟩ := after
  dsimp only at passed resolved'
  subst passed
  have adapted := before.adaptedFromSource
  have L := adapted_linked refined adapted adapted' resolved resolved'
  have run₀ := run'
  unfold rawAt rawAtIn at run run'
  simp only [resolved, resolved'] at run run'
  cases found : before.symbolic.functions[symbol.sourceIndex]? with
  | none =>
    obtain ⟨a, b⟩ := L.missing (j := symbol.sourceIndex) (by rw [source, found]; rfl)
    rw [a] at run'
    rw [b] at run
    exact .inl (run.trans run'.symm)
  | some f =>
    obtain ⟨w, w', a, b, F⟩ := L.body (j := symbol.sourceIndex) (by rw [source, found]; rfl)
    rw [b] at run
    obtain ⟨out, run, rfl⟩ := run
    have locals : entryLocals w' init = entryLocals w init := by
      simp only [entryLocals, Wasm.Function.toLocals, F.locals]
    rw [entryFrame, locals] at run
    obtain ⟨out', run₁, same⟩ := (sim_runs L (fun st => st.host.runtime.world) F.body
      (tagged_drops adapted resolved empty (tagged found a))).1 out run
    have : old = filterMapEvents (services.observe oracle) init.world out' := by
      refine rawAt_unique run₀ ?_
      unfold rawAt rawAtIn
      simp only [resolved, a]
      exact ⟨out', run₁, rfl⟩
    subst this
    obtain rfl | ⟨n, k, st, rfl, rfl⟩ := same
    · exact .inl rfl
    · exact .inr ⟨n, k, st, rfl, rfl⟩

end FirTalos.DecrementPass
