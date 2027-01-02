module

public import FirTalos.Binary.JointLink

/-!
# Control flow of external call replacements

Track a call block in the linker's planning function. A resident step
either renames its declaration or emits a nonempty piece of inline code
whose only calls go to helpers. Later steps preserve such inline code.
Composition with the next batch needs only control flow at declarations.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.ProbeFlow

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Linker (Falls flows subst substOne andThen targets targetsOne
  subst_single subst_keep subst_subst flows_subst)

def stable : CallTarget → Bool
  | .declaration n => isHelper n
  | .runtime _ => false

def valid (p : List Ins) : Bool :=
  flows true p == (true, []) && !p.isEmpty && (targets p).all stable

variable {p : List Ins} {c d : Linker.Code} {n : Name}

private theorem stable_calls (p : List Ins) (good : (targets p).all stable = true) :
    Calls (fun n => isHelper n = true) p := by
  induction e : sizeOf p using Nat.strongRecOn generalizing p with
  | _ k ih =>
    subst k
    cases p with
    | nil => rw [Calls]; trivial
    | cons i p =>
      rw [targets, List.all_append, Bool.and_eq_true] at good
      rw [Calls]
      refine ⟨?_, ih (sizeOf p) (by simp +arith) p good.2 rfl⟩
      have head := good.1
      cases i with
      | call t =>
        cases t with
        | runtime _ => simp [targetsOne, stable] at head
        | declaration _ => simpa [CallsOne, targetsOne, stable] using head
      | block l b | loop l b =>
        rw [CallsOne]
        exact ih (sizeOf b) (by simp +arith) b (by simpa only [targetsOne] using head) rfl
      | ifElse a b =>
        rw [targetsOne, List.all_append, Bool.and_eq_true] at head
        rw [CallsOne]
        exact ⟨ih (sizeOf a) (by simp +arith) a head.1 rfl,
          ih (sizeOf b) (by simp +arith) b head.2 rfl⟩
      | _ => simp [CallsOne]

theorem frozen (good : valid p = true) : Calls (fun n => isHelper n = true) p := by
  exact stable_calls p (Bool.and_eq_true_iff.mp good).2

def Ready (p : List Ins) : Prop :=
  (∃ n, p = [.call (.declaration n)]) ∨ valid p = true

abbrev Through (p : List Ins) : Prop := Falls p ∧ p ≠ []

def Preserves (c : Linker.Code) : Prop :=
  ∀ d : Linker.Code, (∀ n, Through (d (.declaration n))) → ∀ n, Through (andThen c d (.declaration n))

theorem Preserves.keep : Preserves Linker.keep := by
  intro d good n
  rw [andThen, Linker.keep, subst_single, substOne]
  exact good n

theorem Preserves.trans (one : Preserves c) (two : Preserves d) : Preserves (andThen c d) := by
  intro e good n
  change Through (subst e (subst d (c (.declaration n))))
  rw [subst_subst]
  exact one _ (two _ good) n

theorem Preserves.through (pass : Preserves c) (n : Name) : Through (c (.declaration n)) := by
  have h := pass Linker.keep (fun _ => ⟨by simp [Falls, Linker.keep, flows, Linker.flowsOne], by simp [Linker.keep]⟩) n
  rwa [andThen, subst_keep] at h

theorem Preserves.of_declarations (ready : ∀ n, Ready (c (.declaration n))) : Preserves c := by
  intro d good n
  unfold andThen
  rcases ready n with ⟨m, same⟩ | ok
  · rw [same, subst_single, substOne]
    exact good m
  have fine (t) (mem : t ∈ targets (c (.declaration n))) : Through (d t) := by
    have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 t mem
    cases t with
    | runtime _ => cases this
    | declaration m => exact good m
  simp only [valid, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  constructor
  · unfold Falls
    rw [flows_subst _ _ (fun t mem => (fine t mem).1)]
    exact ok.1.1
  · have ne := ok.1.2
    generalize c (.declaration n) = p at *
    cases p with
    | nil => cases ne
    | cons i p =>
      rw [subst]
      intro empty
      have h := (List.append_eq_nil_iff.mp empty).1
      cases i with
      | call t =>
        rw [substOne] at h
        exact (fine t (by simp [targets, targetsOne])).2 h
      | _ => simp [substOne] at h

end FirTalos.Linking.Joint.ProbeFlow
