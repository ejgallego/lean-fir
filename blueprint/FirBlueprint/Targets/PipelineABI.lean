import FirBlueprint.Targets.ApplyPrefixABI

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem abiKind_refines_tobject_of_isObjectLike
    {k : AbiKind} (hObj : k.isObjectLike = true) :
    k.refines .tobject = true := by
  cases k <;> simp_all [AbiKind.isObjectLike, AbiKind.refines]

/-- Object-like arguments refine a matching interval of general
object parameters. The other positions may have unrelated kinds. -/
theorem homogeneous_slice_refines
    {ks newKinds : Array AbiKind} {prefixSize : Nat}
    (allTobject : ∀ k ∈ ks.extract prefixSize (prefixSize + newKinds.size), k = .tobject)
    (newObjectLike : ∀ k ∈ newKinds.toList, k.isObjectLike = true)
    (fits : prefixSize + newKinds.size ≤ ks.size) :
    kindsRefine newKinds (ks.extract prefixSize (prefixSize + newKinds.size)) = true := by
  simp only [kindsRefine, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rw [Array.size_extract]
    omega
  · rw [Array.all_eq_true_iff_forall_mem]
    intro _ hi
    have pair := Array.of_mem_zip hi
    rw [allTobject _ pair.2]
    exact abiKind_refines_tobject_of_isObjectLike
      (newObjectLike _ (Array.mem_toList_iff.mpr pair.1))

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
