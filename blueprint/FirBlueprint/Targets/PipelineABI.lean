import FirBlueprint.Targets.ApplyPrefixABI

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem abiKind_refines_tobject_of_isObjectLike
    {k : AbiKind} (hObj : k.isObjectLike = true) :
    k.refines .tobject = true := by
  cases k <;> simp_all [AbiKind.isObjectLike, AbiKind.refines]

private theorem mem_toList_of_mem_extract
    {α : Type} {xs : Array α} {start stop : Nat} {x : α}
    (hMem : x ∈ xs.extract start stop) :
    x ∈ xs.toList := by
  have hMemList : x ∈ (xs.extract start stop).toList := Array.mem_toList_iff.mpr hMem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMemList
  have hi' : i < (xs.extract start stop).size := by
    rwa [Array.length_toList] at hi
  have hBound : start + i < xs.size := by
    have hSize := hi'
    rw [Array.size_extract] at hSize
    omega
  have hElem : (xs.extract start stop).toList[i]'hi = xs[start + i]'hBound := by
    rw [Array.getElem_toList]
    exact Array.getElem_extract hi'
  rw [hElem]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem hBound)

/-- Any array of object-like argument kinds directionally refines the matching
suffix of an arbitrary-arity homogeneous `.tobject` parameter row. -/
theorem homogeneous_suffix_refines
    {ks newKinds : Array AbiKind} {prefixSize : Nat}
    (allTobject : ∀ k ∈ ks.toList, k = .tobject)
    (newObjectLike : ∀ k ∈ newKinds.toList, k.isObjectLike = true)
    (saturated : prefixSize + newKinds.size = ks.size) :
    kindsRefine newKinds (ks.extract prefixSize ks.size) = true := by
  have hSize : newKinds.size = (ks.extract prefixSize ks.size).size := by
    rw [Array.size_extract]
    omega
  simp only [kindsRefine, Bool.and_eq_true, beq_iff_eq]
  refine ⟨hSize, ?_⟩
  rw [Array.all_eq_true]
  intro i hi
  have hPairMem := Array.of_mem_zip (Array.getElem_mem hi)
  have hFstObj :
      ((newKinds.zip (ks.extract prefixSize ks.size))[i]'hi).fst.isObjectLike = true :=
    newObjectLike _ (Array.mem_toList_iff.mpr hPairMem.1)
  have hSndEq :
      ((newKinds.zip (ks.extract prefixSize ks.size))[i]'hi).snd = .tobject :=
    allTobject _ (mem_toList_of_mem_extract hPairMem.2)
  rw [hSndEq]
  exact abiKind_refines_tobject_of_isObjectLike hFstObj


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
