import FirTalos.Binary.Outside.QuietRun
import FirTalos.Binary.Outside.DeclinedRow

/-!
# Screening the trace returned by a successful host call

The auxiliary environment only tests successful returns. A flagged
trace becomes a refusal. The default check rejects every panic event. Every successful return and every exhaustion
in the auxiliary environment is also one in the original environment.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Wasm Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open Fir.Wasm.Concrete Headroom

abbrev TraceCheck := Array ConcreteExternalEvent → Prop

open Classical in
noncomputable def screenFn (f : HostFn Host) (allow : TraceCheck := NoReports) : HostFn Host :=
  { f with invoke := fun a args =>
      match f.invoke a args with
      | .Return vs out => if allow out.host.runtime.trace then .Return vs out
          else .Trap (refused a) "unmatched panic event"
      | other => other }

noncomputable def screen (env : HostEnv Host) (allow : TraceCheck := NoReports) : HostEnv Host :=
  { env with funcs := env.funcs.map (screenFn · allow) }

variable {env base : HostEnv Host} {f : HostFn Host} {l : Nat}
  {a a' : Store Host} {args vs : List Value} {msg : String}
  {ends : Store Host → Prop}

theorem screen_row (found : env.funcs[l]? = some f) (allow : TraceCheck := NoReports) :
    (screen env allow).funcs[l]? = some (screenFn f allow) := by
  simp [screen, List.getElem?_map, found]

theorem screen_return {allow : TraceCheck} (ok : (screenFn f allow).invoke a args = .Return vs a') :
    f.invoke a args = .Return vs a' ∧ allow a'.host.runtime.trace := by
  simp only [screenFn] at ok
  cases hit : f.invoke a args with
  | Return values out =>
    simp only [hit] at ok
    split at ok
    · next yes => cases ok; exact ⟨rfl, yes⟩
    · cases ok
  | Trap | Throw => rw [hit] at ok; cases ok

theorem screen_trap {allow : TraceCheck} (refusal : ∀ a, ¬ ends (refused a))
    (ok : (screenFn f allow).invoke a args = .Trap a' msg) (stop : ends a') :
    f.invoke a args = .Trap a' msg := by
  simp only [screenFn] at ok
  cases hit : f.invoke a args with
  | Return values out =>
    simp only [hit] at ok
    split at ok
    · cases ok
    · cases ok; exact (refusal _ stop).elim
  | Trap | Throw => rw [hit] at ok; exact ok

variable {V : Type} {m n : Wasm.Module} {g : Nat}
  {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {cut : Store Unit → Prop}
  {z : Shape} {q : Wasm.Program} {imp : Wasm.ImportDecl}

theorem Mode.screened (mode : Mode n base env g R cut ends) (refusal : ∀ a, ¬ ends (refused a))
    (allow : TraceCheck := NoReports) :
    Mode n base (screen env allow) g R cut ends where
  row found := by
    obtain ⟨hf, at_, returns, traps⟩ := mode.row found
    exact ⟨_, screen_row at_ allow, fun rel ok => returns rel (screen_return ok).1,
      fun rel ok stop => traps rel (screen_trap refusal ok stop) stop⟩
  cutOom := mode.cutOom

theorem screen_operation (refusal : ∀ a, ¬ ends (refused a))
    (imported : m.imports[l]? = some imp) (there : env.funcs[l]? = some f)
    (op : Operation m n env R view cut ends z l q) (allow : TraceCheck := NoReports) :
    Operation m n (screen env allow) R view cut ends z l q := by
  have found := screen_row there allow
  refine ⟨?_, ?_⟩
  · intro a a' b s s' t fuel rel more run
    obtain ⟨vs, inv, _⟩ := execOne_host imported found run
    refine op.returns (fuel := fuel) rel more ?_
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [execOne_call_eq] at run ⊢
      simpa only [Wasm.run, imported, found, there, inv, (screen_return inv).1] using run
  · intro a a' b s t fuel msg rel more run stop
    have inv := execOne_host_trap imported found run
    refine op.traps (fuel := fuel) (msg := msg) rel more ?_ stop
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [execOne_call_eq] at run ⊢
      simp only [Wasm.run, imported, there, screen_trap refusal inv stop]

end FirTalos.Linking.Joint
