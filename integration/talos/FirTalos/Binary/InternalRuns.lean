module

public import FirTalos.Binary.HostedEntryRuns
public import FirTalos.HostedExternalServiceBridge
import all FirTalos.HostedTrace

/-!
# Observations of programs with only internal calls

Calls enter a Wasm frame and never use the import environment. Even on
the fault paths the machine cannot update the external world, record
an event or create a resource failure.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.Binary.BinaryModel
open FirTalos.Binary.CompiledDecode
open Fir.Wasm.Emit.BinaryNames (prepare)
open private execOne_hostedAtomic_preserves_host from FirTalos.HostedTrace

def InternalOutcome {E R X : Type} (initial : Nat) : Behavior E R X → Prop
  | .terminates t w _ | .silentDiverges t w => t = #[] ∧ w = initial
  | .goesWrong t => t = #[]
  | _ => False

private def InternalStore (w : Nat) (a : Store Host) : Prop :=
  a.host.runtime.trace = #[] ∧ a.host.runtime.world = w ∧ a.host.failure? = none

variable {w : Nat} {m : Wasm.Module} {env : HostEnv Host} {tgt : TargetOracle}
  {s : StructuredWasmState Host} {a : Store Host} {cache : CacheProjection}
  {i : Nat} {x : Sum HostedOutcome (StructuredWasmState Host)} {c : HostedOutcome}

private theorem internal_terminal (clean : InternalStore w a) (vs : List Value) :
    InternalOutcome w (readReturn cache a vs) := by
  unfold readReturn
  repeat' split
  all_goals first | exact clean.1 | exact ⟨clean.1, clean.2.1⟩

private theorem internal_trap (clean : InternalStore w a) :
    InternalOutcome w (classifyHeapTrap (viewEvents id) (hostedServices.trap tgt) i a) := by
  simp [classifyHeapTrap, hostedServices, clean.2.2, InternalOutcome, clean.1]

private def InternalAt (w : Nat) : Sum HostedOutcome (StructuredWasmState Host) → Prop
  | .inl b => InternalOutcome w b
  | .inr t => InternalStore w t.store

private theorem internal_step (bare : m.imports = []) (clean : InternalStore w s.store)
    (step : returnMachine cache (hostedServices.trap tgt) m env i s = x) :
    InternalAt w x := by
  unfold returnMachine targetStepWithTerminal at step
  dsimp only at step
  simp only [bare, List.getElem?_nil, List.length_nil, Nat.sub_zero] at step
  repeat' split at step
  all_goals first
    | (cases step; exact clean)
    | (cases step; exact clean.1)
    | (cases step; exact internal_terminal clean _)
    | (cases step
       rename_i exec
       have eq := execOne_hostedAtomic_trap_eq (by assumption) exec
       rw [eq]
       exact internal_trap clean)
    | (cases step
       rename_i exec
       have eq := execOne_hostedAtomic_preserves_host (by assumption) exec
       unfold InternalAt InternalStore
       dsimp only
       rw [eq]
       exact clean)

private theorem internal_atTime (bare : m.imports = []) (clean : InternalStore w s.store)
    (at_ : atTime (returnMachine cache (hostedServices.trap tgt) m env) s i = x) :
    InternalAt w x := by
  induction i generalizing x with
  | zero => cases at_; exact clean
  | succ i ih =>
    rw [atTime_succ] at at_
    cases eq : atTime (returnMachine cache (hostedServices.trap tgt) m env) s i with
    | inl b => rw [eq] at at_; cases at_; exact ih eq
    | inr t =>
      rw [eq] at at_
      exact internal_step bare (ih eq) at_

private theorem internal_trace (bare : m.imports = []) (clean : InternalStore w s.store)
    (run : TraceRuns (returnMachine cache (hostedServices.trap tgt) m env)
      hostedTrace hostedWorld s c) : InternalOutcome w c := by
  cases run with
  | finite hit => exact internal_atTime bare clean hit
  | @infinite states _ path outcome =>
    have kept (j : Nat) : InternalStore w (states j).store := by
      induction j with
      | zero => rw [path.start]; exact clean
      | succ j ih => exact internal_step bare ih (path.follows j)
    cases c <;> try contradiction
    · obtain ⟨k, rest⟩ := outcome
      obtain ⟨tr, world⟩ := rest k le_rfl
      exact ⟨tr.symm.trans (kept k).1, world.symm.trans (kept k).2.1⟩
    · obtain ⟨k, enough⟩ := outcome.2 0
      simp [hostedTrace, (kept k).1] at enough

/-- This holds independently of the particular export, resolver and
allocator mode. An invalid lookup can only fail with an empty prefix. -/
theorem internal_instance {init : TargetInit} {reuse : Hosting} {h : HostedArtifact}
    {sym : HostedExport} {raw : RawTargetBehavior}
    (empty : h.symbolic.initializers = #[])
    (bare : h.symbolic.imports = #[])
    (run : instanceRunsIn reuse hostedServices tgt h sym init raw) :
    InternalOutcome init.world raw := by
  have noImports : h.adapted.wasmModule.imports = [] := by
    have len := adapt_preserves_import_count h.adaptedFromSource
    simpa [bare] using len
  unfold instanceRunsIn at run
  dsimp only at run
  rw [initializeInstance_empty empty] at run
  split at run
  · subst raw; rfl
  unfold rawAtIn at run
  split at run
  · obtain ⟨out, trace, rfl⟩ := run
    have effects : InternalOutcome init.world out :=
      internal_trace noImports ⟨rfl, rfl, rfl⟩ trace
    cases out <;> simp_all only [InternalOutcome, filterMapEvents, Array.filterMap_empty, true_and]
  · subst raw; rfl

/-- A source fault before any observable event constrains only resource
cuts. Obtain a real cut from the actual decoded execution. -/
theorem binary_refines_initial_fault {art : BinaryArtifact} {exp : Nat} {init : TargetInit}
    {raw : RawTargetBehavior} {rel : TargetResult → SourceResult → Prop}
    (run : binaryRuns tgt art exp init raw) :
    Behavior.Refines Eq rel (binaryValidCut tgt art exp init)
      (keepHost init raw) (.goesWrong #[] : SourceBehavior) := by
  cases raw
  all_goals simp [keepHost, Behavior.Refines, Behavior.MatchesWrongPrefix,
    TracePrefixRel, StreamPrefixRel]
  unfold binaryValidCut
  unfold binaryRuns at run
  split at run
  · contradiction
  · exact moduleValidCut_iff_exhausted.mpr run

end FirTalos.Linking
