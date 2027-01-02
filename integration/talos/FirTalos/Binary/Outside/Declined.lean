module

public import FirTalos.Binary.JointHelpers
import all FirTalos.Binary.LinkerStringRead

/-!
# Unselected external declarations

For an ordinary external the closed host refuses calls outside its scope.
A refusal can neither return a value nor exhaust memory. The two premises
of the instruction simulation are therefore impossible, independently of
the particular replacement code at the surviving call site.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Joint.Retained

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Resident.Reuse Headroom
open private decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead

def Declined (tgt : TargetOracle) (n : Name) : Prop :=
  ∀ args s w, ∃ why, tgt n args s w = .refuse why

theorem declined_typed {scope : Name → Prop} {host : TargetOracle} {n : Name}
    (m : Spec.Module) (tables : ClosureTables) (shut : Declines scope host) (other : ¬scope n) :
    Declined (typedTarget m tables host) n := by
  intro args s w
  unfold typedTarget
  split
  · exact ⟨_, shut n args s w other⟩
  · exact ⟨_, rfl⟩

private theorem declined_invoke {tgt : TargetOracle} {op : ExternalOperation} {a : Store Host}
    {hf : HostFn Host} (row : hf = externalVoidFn op ∨ ∃ k, hf = externalFn op k)
    (pin : a.host.externals = hostedServices.externals tgt)
    (ordinary : op.isPanicCore = false) (no : Declined tgt op.name) (args : List Value) :
    (∀ vs a', hf.invoke a args ≠ .Return vs a') ∧
    ∀ a' msg, hf.invoke a args = .Trap a' msg → ¬ HostedExhausted a' := by
  rcases row with rfl | ⟨k, rfl⟩
  all_goals
    simp only [externalFn, externalVoidFn, externalStep, externalVoidStep]
    cases dec : decodePhysicalLanes 0 op.signature.params.toList args with
    | error e =>
      refine ⟨fun _ _ h => by simp [trap] at h, fun a' msg h ended => ?_⟩
      have bad := decodePhysicalLanes_error_not_runtime dec
      simp only [trap] at h
      cases h
      rcases ended with ⟨_, h⟩ | ⟨_, h⟩ <;> (simp at h; exact absurd h (bad _))
    | ok lanes =>
      simp only [ConcreteExternalImpl.invoke, pin]
      obtain ⟨reason, failed⟩ := no (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world
      simp only [hostedServices, concreteExternalRequest, ordinary, ExternalOracleReply, failed,
        Bool.false_eq_true, ↓reduceIte, bind, Except.bind, trap]
      refine ⟨(fun _ _ h => by cases h), fun a' msg h ended => ?_⟩
      cases h
      rcases ended with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [ConcreteError.toTrap] at h

variable {V : Type} {tgt : TargetOracle} {m n : Wasm.Module}
  {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {cut : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {q : Wasm.Program}
  {l : Nat} {imp : Wasm.ImportDecl} {env : HostEnv Host}

theorem declined_operation {hf : HostFn Host} {op : ExternalOperation}
    (pinned : ∀ {a b}, R a b → a.host.externals = hostedServices.externals tgt)
    (exhausted : ∀ a, ends a → HostedExhausted a)
    (imported : m.imports[l]? = some imp) (at_ : env.funcs[l]? = some hf)
    (row : hf = externalVoidFn op ∨ ∃ k, hf = externalFn op k)
    (ordinary : op.isPanicCore = false) (no : Declined tgt op.name) :
    Operation m n env R view cut ends z l q := by
  refine ⟨?_, ?_⟩
  · intro a a' b s s' t fuel rel _ run
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, imported, at_] at run
      cases inv : hf.invoke a (s.values.take imp.params.length).reverse with
      | Trap | Throw => rw [inv] at run; cases run
      | Return vs st => exact ((declined_invoke row (pinned rel) ordinary no _).1 vs st inv).elim
  · intro a a' b s t fuel msg rel _ run ended
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, imported, at_] at run
      cases inv : hf.invoke a (s.values.take imp.params.length).reverse with
      | Return | Throw => rw [inv] at run; cases run
      | Trap st why =>
        rw [inv] at run
        cases run
        exact ((declined_invoke row (pinned rel) ordinary no _).2 _ _ inv (exhausted _ ended)).elim

end FirTalos.Linking.Joint.Retained
