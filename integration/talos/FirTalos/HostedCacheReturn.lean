import FirTalos.HostedScalarNullary

/-!
# Scalar provenance of a previously filled cache

A genuine cache entry can have been produced in a different heap. Its
witness guarantees a terminating call, but carries no ownership certificate
for that call. Follow the actual source transitions to recover the declared
scalar type without assuming that certificate.
-/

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

/-- On a cold caller state the entry runs under the source cache frame. -/
theorem cachedEntry_start (oracle : Spec.ExternalOracle .bits32)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true)
    (code : decl.value = .code body)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar ty))
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (eager : (mod.metaOf entry).eager = false)
    (miss : rt.globals.lookup entry = none) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry #[] rt) 2 =
        .inr ⟨.code {result := some (.scalar ty)} body,[.cache entry],rt⟩ := by
  have first : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry #[] rt) 1 = .inr ⟨.call entry #[],[],rt⟩ := by
    simp [Spec.atTime, Spec.step, Spec.advance, Spec.start, Spec.initNext,
      (accepted_start accepted).2, Bind.bind, Except.bind, pure, Except.pure]
  have entered : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry #[] rt) 2 =
        .inr ⟨.code {result := some (.scalar ty)} body,[.cache entry],rt⟩ := by
    have params : decl.params = #[] := by simpa using nullary
    have notIo : (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false := by decide
    rw [Spec.atTime, first]
    simp [Spec.step, Spec.advance, Spec.invoke, found, params, scalar, lazy, eager, code,
      notIo, miss, Spec.bindParams, Spec.need, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]
  exact entered

/-- An actual terminating cache miss has the declared scalar type, even
when the caller only supplies the historical run inside `Genuine.run`. -/
theorem ScalarBody.cachedReturnType
    {base : List Spec.Location} {tr : Array Observed} {w : Nat} {r : SourceResult}
    (chain : ScalarBody body count)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true)
    (code : decl.value = .code body)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar ty))
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (eager : (mod.metaOf entry).eager = false)
    (miss : rt.globals.lookup entry = none)
    (run : SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry
      ⟨#[],base,rt⟩ (.terminates tr w r)) :
    ∃ s : Spec.ScalarValue .bits32, r.returned = .scalar s ∧ s.type = ty := by
  obtain ⟨_,raw,_,eq⟩ := run
  cases raw with
  | reacts stream =>
    simp only [Spec.publicBehavior] at eq
    split at eq <;> cases eq
  | exhausted _ _ e => exact Empty.elim e
  | terminates =>
    obtain ⟨n,v,mode,final,atEnd,_,eq⟩ := eq
    cases eq
    have first : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry #[] rt) 1 = .inr ⟨.call entry #[],[],rt⟩ := by
      simp [Spec.atTime, Spec.step, Spec.advance, Spec.start, Spec.initNext,
        (accepted_start accepted).2, Bind.bind, Except.bind, pure, Except.pure]
    have entered := cachedEntry_start oracle accepted found nullary code scalar lazy eager miss
    have inv : ∀ k st, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry #[] rt) (2+k) = .inr st → Evaluating entry ty st := by
      intro k
      induction k with
      | zero =>
        intro st reached
        rw [Nat.add_zero, entered] at reached
        cases reached
        exact .code chain rfl
      | succ k ih =>
        intro st reached
        rw [Nat.add_succ, Spec.atTime] at reached
        split at reached
        · contradiction
        · rename_i mid atMid
          exact (ih mid atMid).advance reached
    change Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry #[] rt) n = _ at atEnd
    match n with
    | 0 => cases atEnd
    | 1 => rw [first] at atEnd; cases atEnd
    | k+2 =>
      rw [Nat.add_comm k 2] at atEnd
      cases inv k _ atEnd with
      | done type => exact ⟨_,rfl,type⟩
  | _ => cases eq

end FirTalos.HostedSteps
