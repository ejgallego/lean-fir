module

public import FirTalos.Binary.ExternalOracleBridge

/-!
# Scalar arguments have no heap footprint

Private scalar primitive requests carry only scalar values. Their target
arguments can be related through the primitive lane encoding without relating
any heap locations.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalWords

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.Primitives
open Fir.Wasm.Concrete
open Fir.Wasm.Concrete.SpecHeap

/-- A request whose arguments are all scalar has no roots, no reachable heap
locations, and a direct concrete lane representation. -/
theorem scalar_arguments {q : Spec.Request .bits32}
    (scalars : ∀ v ∈ q.args, ∃ x, v = .scalar x) (am : AddrMap) :
    (∀ (h : Spec.Heap .bits32) l, ¬Spec.Reachable h q.args l) ∧
    (∀ r, Spec.requestRoots r q = r) ∧
    (∃ args, TraceRel (SpecValueRel am) args q.args) ∧
    ∀ h k, TraceRel (Same h k) q.args q.args := by
  have scalarAt : ∀ i (hi : i < q.args.size), ∃ x, q.args[i]'hi = .scalar x := by
    intro i hi
    exact scalars q.args[i] (Array.getElem_mem hi)
  have noLoc : ∀ v ∈ q.args.toList, v.loc? = none := by
    intro v mem
    obtain ⟨x, rfl⟩ := scalars v (Array.mem_toList_iff.mp mem)
    cases x <;> rfl
  have noLocPair : ∀ pair ∈ q.params.toList.zip q.args.toList,
      pair.2.loc? = none := by
    intro pair mem
    have atPair := List.of_mem_zip mem
    exact noLoc pair.2 atPair.2
  constructor
  · intro heap l reachable
    induction reachable with
    | @root v l at_ points =>
        obtain ⟨i, hi, eq⟩ := Array.getElem_of_mem at_
        obtain ⟨x, scalar⟩ := scalarAt i hi
        have valueEq : v = .scalar x := eq.symm.trans scalar
        rw [valueEq] at points
        simp [Spec.pointsTo, Spec.Value.loc?] at points
    | field _ _ _ _ _ ih => exact ih
  constructor
  · intro r
    unfold Spec.requestRoots
    rw [← Array.foldl_toList, Array.toList_zip]
    have fold_id : ∀ xs : List (Spec.Param × Spec.Value .bits32),
        (∀ pair ∈ xs, pair.2.loc? = none) →
        ∀ r, xs.foldl (fun (acc : Spec.Roots) (pair : Spec.Param × Spec.Value .bits32) =>
          Spec.Roots.add acc pair.2 pair.1.borrow) r = r := by
      intro xs
      induction xs with
      | nil => simp
      | cons pair xs ih =>
          intro all roots
          simp only [List.foldl_cons]
          have first : roots.add pair.2 pair.1.borrow = roots := by
            simp [Spec.Roots.add, all pair (by simp)]
          rw [first]
          exact ih (fun p mem => all p (by simp [mem])) roots
    exact fold_id _ noLocPair r
  constructor
  · let args := q.args.map fun v =>
      match v with
      | .scalar x => lane x
      | _ => ConcreteValue.word32 Word32.zero
    refine ⟨args, ?_⟩
    constructor
    · simp [args]
    · intro i h₁ h₂
      obtain ⟨x, eq⟩ := scalarAt i h₂
      simp only [args, Array.getElem_map]
      rw [eq]
      exact lane_rel x
  · intro h k
    constructor
    · rfl
    · intro i h₁ h₂
      obtain ⟨x, eq⟩ := scalarAt i h₂
      rw [eq]
      exact Same.scalar x

end FirTalos.Binary.ExternalWords
