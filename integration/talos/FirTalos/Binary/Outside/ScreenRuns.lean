import FirTalos.Binary.Outside.Screen
import FirTalos.Binary.JointGuard

/-!
# Removing the auxiliary trace check

A live successor of a host call contains the returned store. On a
run with no panic events every such return passes the check. This
gives equality at every time, including on infinite runs.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Wasm Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open Fir.Wasm.Concrete Headroom
variable {m : Wasm.Module} {env' env : HostEnv Host} {ordinary : Nat → Prop} {cache : CacheProjection}
  {fallback : Nat → Store Host → HostedOutcome} {s : StructuredWasmState Host} {i k : Nat}

/-- Every live state has a trace without panic events. -/
def CleanRun (m : Wasm.Module) (env : HostEnv Host) (cache : CacheProjection)
    (fallback : Nat → Store Host → HostedOutcome) (s : StructuredWasmState Host) : Prop :=
  ∀ i x, atTime (returnMachine cache fallback m env) s i = .inr x → NoReports (hostedTrace x)

theorem step_screen {allow : TraceCheck}
    (ok : ∀ t, returnMachine cache fallback m env k s = .inr t → allow (hostedTrace t)) :
    returnMachine cache fallback m (screen env allow) k s = returnMachine cache fallback m env k s := by
  apply step_of_import_call
  intro ls l rest imp call imported fuel
  cases fuel with
  | zero => simp [execOne.eq_def]
  | succ fuel =>
    rw [execOne_call_eq, execOne_call_eq]
    cases at_ : env.funcs[l]? with
    | none =>
      have missing : (screen env allow).funcs[l]? = none := by simp [screen, List.getElem?_map, at_]
      simp only [Wasm.run, imported, missing, at_]
    | some f =>
      simp only [Wasm.run, imported, screen_row at_ allow, at_, screenFn]
      cases inv : f.invoke s.store (ls.values.take imp.params.length).reverse with
      | Trap | Throw => rfl
      | Return vs a =>
        have clean : allow a.host.runtime.trace := by
          obtain ⟨store, control, frames⟩ := s
          cases call
          simp only [returnMachine, targetStepWithTerminal, imported, execOne_call_eq, Wasm.run, at_, inv] at ok
          exact ok _ rfl
        simp only [clean, ↓reduceIte]

theorem atTime_screen (clean : CleanRun m env cache fallback s) (i : Nat) :
    atTime (returnMachine cache fallback m (screen env)) s i = atTime (returnMachine cache fallback m env) s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [atTime_succ, atTime_succ, ih]
    cases at_ : atTime (returnMachine cache fallback m env) s i with
    | inl => rfl
    | inr x =>
      refine step_screen (allow := NoReports) fun y next => clean (i+1) y ?_
      rw [atTime_succ, at_]
      exact next

theorem runs_screen {c : HostedOutcome} (clean : CleanRun m env cache fallback s)
    (run : TraceRuns (returnMachine cache fallback m env) hostedTrace hostedWorld s c) :
    TraceRuns (returnMachine cache fallback m (screen env)) hostedTrace hostedWorld s c := by
  cases run with
  | finite stop => exact .finite ((atTime_screen clean _).trans stop)
  | infinite path outcome =>
    refine .infinite ⟨path.start, fun i => (step_screen (allow := NoReports) ?_).trans (path.follows i)⟩ outcome
    intro t next
    cases (path.follows i).symm.trans next
    exact clean (i+1) _ (path.atTime_eq _)

theorem IdleRun.screened (idle : IdleRun m env ordinary cache fallback s) (clean : CleanRun m env cache fallback s) :
    IdleRun m (screen env) ordinary cache fallback s :=
  fun i x at_ => idle i x ((atTime_screen clean i).symm.trans at_)

theorem CleanRun.any_fallback {fallback' : Nat → Store Host → HostedOutcome} (clean : CleanRun m env cache fallback s) :
    CleanRun m env cache fallback' s := fun i x at_ => clean i x (atTime_fallback at_)

theorem CleanRun.guard (refuses : Refuses m env' env) (unused : Unrefused m env' cache fallback s)
    (clean : CleanRun m env' cache fallback s) : CleanRun m env cache fallback s :=
  fun i x at_ => clean i x ((atTime_guard refuses unused i).symm.trans at_)

open private underCall underCall_store time_under from FirTalos.Binary.HostedEntryRuns
open private under_end from FirTalos.Binary.JointIdle

/-- The extra caller frame never alters the store. If the body halts, the
only additional live state is the caller's halt with that same store. -/
theorem CleanRun.outer {a : Store Host} {f : Wasm.Function} {init : TargetInit}
    (localFn : m.imports[k]? = none) (row : m.funcs[k - m.imports.length]? = some f)
    (args : init.args.size = f.numParams) (clean : CleanRun m env cache fallback (entryFrame a f init)) :
    CleanRun m env cache fallback (hostedCall k a init) := by
  intro i x at_
  cases i with
  | zero => cases at_; exact clean 0 (entryFrame a f init) rfl
  | succ i =>
    suffices ∀ i x, atTime (returnMachine cache fallback m env) (hostedCall k a init) (i+1) = .inr x →
        NoReports (hostedTrace x) ∧
        (∀ c, atTime (returnMachine cache fallback m env) (entryFrame a f init) i = .inl c →
          ∃ st vs, x = ⟨st, .halted vs, []⟩) from (this i x at_).1
    clear at_ x i
    intro i
    induction i with
    | zero =>
      intro x at_
      have entered := time_under (cache := cache) (fallback := fallback) (env := env)
        (a := a) (i := 0) localFn row args rfl
      cases entered.symm.trans at_
      exact ⟨clean 0 (entryFrame a f init) rfl, by intros; contradiction⟩
    | succ i ih =>
      intro x at_
      cases now : atTime (returnMachine cache fallback m env) (entryFrame a f init) (i+1) with
      | inr s =>
        cases (time_under localFn row args now).symm.trans at_
        refine ⟨?_, by intros; contradiction⟩
        simp only [hostedTrace, underCall_store]
        exact clean _ _ now
      | inl c =>
        rw [atTime_succ] at at_ now
        cases before : atTime (returnMachine cache fallback m env) (hostedCall k a init) (i+1) with
        | inl => rw [before] at at_; cases at_
        | inr y =>
          rw [before] at at_
          obtain ⟨good, halt⟩ := ih y before
          cases here : atTime (returnMachine cache fallback m env) (entryFrame a f init) i with
          | inl c' =>
            obtain ⟨_, _, rfl⟩ := halt c' here
            cases at_
          | inr s =>
            rw [here] at now
            cases (time_under localFn row args here).symm.trans before
            dsimp only at at_ now
            rcases under_end (arity := f.results.length) (init := init) now with ⟨_, stop⟩ | ⟨st, ls, eq⟩
            · rw [stop] at at_; cases at_
            · rw [eq] at at_ good
              cases at_
              exact ⟨good, fun _ _ => ⟨_, _, rfl⟩⟩

end FirTalos.Linking.Joint
