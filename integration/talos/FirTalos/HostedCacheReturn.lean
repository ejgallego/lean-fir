module

public import FirTalos.HostedScalarNullary

/-!
# Scalar provenance of a previously filled cache

A genuine cache entry can have been produced in a different heap. Its
witness guarantees a terminating call, but carries no ownership certificate
for that call. Follow the actual source transitions to recover the declared
scalar type without assuming that certificate.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
  {oracle : Spec.ExternalOracle .bits32} {ty : ScalarType}
  {body : Spec.Code} {count : Nat} {rt : Spec.Runtime .bits32}

/-- The two return positions are separated by the source cache write. -/
private inductive Evaluating (entry : Name) (ty : ScalarType) : Spec.State .bits32 → Prop where
  | code {sc : Spec.Scope .bits32} {body count rt} :
      ScalarBody body count → sc.result = some (.scalar ty) →
      Evaluating entry ty ⟨.code sc body,[.cache entry],rt⟩
  | pending {s : Spec.ScalarValue .bits32} {rt} :
      s.type = ty → Evaluating entry ty ⟨.ret (.scalar s),[.cache entry],rt⟩
  | done {s : Spec.ScalarValue .bits32} {rt} :
      s.type = ty → Evaluating entry ty ⟨.ret (.scalar s),[],rt⟩

theorem checkedScalar_type {v w : Spec.Value .bits32}
    (checked : Spec.checkedValue v (.scalar ty) = .ok w) :
    ∃ s : Spec.ScalarValue .bits32, w = .scalar s ∧ s.type = ty := by
  have kept : ((ImpureType.scalar ty == .erased) || (ImpureType.scalar ty == .void)) = false := rfl
  simp only [Spec.checkedValue, kept, Bool.false_eq_true, ↓reduceIte] at checked
  obtain ⟨_,ok,returned⟩ := Spec.bind_ok checked
  cases returned
  have typed := Spec.ensure_ok ok
  cases v with
  | scalar s =>
    refine ⟨s, rfl, ?_⟩
    cases s <;> cases ty <;> first | rfl | contradiction
  | erased => contradiction
  | object obj => cases obj <;> contradiction

private theorem Evaluating.advance {st next : Spec.State .bits32}
    (state : Evaluating entry ty st)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next) :
    Evaluating entry ty next := by
  have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step
    assumption
  cases state with
  | done =>
    simp only [Spec.advance] at run
    obtain ⟨_,_,run⟩ := Spec.bind_ok run
    obtain ⟨_,_,bad⟩ := Spec.bind_ok run
    cases bad
  | pending type =>
    simp only [Spec.advance] at run
    obtain ⟨_,_,done⟩ := Spec.bind_ok run
    cases done
    exact .done type
  | code chain result =>
    simp only [Spec.advance] at run
    obtain ⟨_,code,done⟩ := Spec.bind_ok run
    cases done
    cases chain with
    | done x =>
      simp only [Spec.runCode] at code
      obtain ⟨_,_,code⟩ := Spec.bind_ok code
      rw [result] at code
      obtain ⟨_,check,done⟩ := Spec.bind_ok code
      obtain ⟨s,rfl,type⟩ := checkedScalar_type check
      cases done
      exact .pending type
    | bind value _ tail =>
      simp only [Spec.runCode, Spec.evalLet, value] at code
      obtain ⟨_,_,code⟩ := Spec.bind_ok code
      obtain ⟨⟨_,_⟩,_,code⟩ := Spec.bind_ok code
      unfold Spec.continueLet at code
      obtain ⟨_,_,done⟩ := Spec.bind_ok code
      cases done
      exact .code tail result

end FirTalos.HostedSteps
