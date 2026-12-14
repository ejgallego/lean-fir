import FirBlueprint.Targets.CallMatcherAdmission
import FirBlueprint.Targets.CallRefinement

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.LeanIR.Impure
open FirTalos.Concrete

/--
Within a single ABI lane, symmetric object-family compatibility coincides with
directional ABI refinement whenever any object-like expected lane is `tobject`.
-/
private theorem refines_of_leanCompatible_tobject
    {actual expected : AbiKind}
    (compatible : actual.leanCompatible expected = true)
    (expectedObjectLike : expected.isObjectLike = true → expected = .tobject) :
    actual.refines expected = true := by
  simp only [AbiKind.leanCompatible, Bool.or_eq_true, Bool.and_eq_true] at compatible
  rcases compatible with refined | ⟨actualObj, expectedObj⟩
  · exact refined
  · have expectedEq : expected = .tobject := expectedObjectLike expectedObj
    subst expectedEq
    cases actual <;> simp [AbiKind.isObjectLike] at actualObj <;> simp [AbiKind.refines]

/--
Convert row-wise compiler compatibility (`kindsLeanCompatible`) into directional
ABI refinement (`kindsRefine`) under the expected-lane condition that every
object-like expected slot is `.tobject`.
-/
theorem kindsRefine_of_leanCompatible_tobject
    {actual expected : Array AbiKind}
    (compatible : kindsLeanCompatible actual expected = true)
    (expectedObjectLike :
      ∀ k ∈ expected.toList, k.isObjectLike = true → k = .tobject) :
    kindsRefine actual expected = true := by
  simp only [kindsLeanCompatible, Bool.and_eq_true] at compatible
  simp only [kindsRefine, Bool.and_eq_true]
  refine ⟨compatible.1, ?_⟩
  rw [Array.all_eq_true] at compatible ⊢
  intro index indexLt
  have hPair := compatible.2 index indexLt
  have hSndMem : ((actual.zip expected)[index]'indexLt).snd ∈ expected.toList :=
    Array.mem_toList_iff.mpr (Array.of_mem_zip (Array.getElem_mem indexLt)).2
  exact refines_of_leanCompatible_tobject hPair (expectedObjectLike _ hSndMem)

/-- Exact saturation aligns compiler acceptance with the stronger
proof-side ABI requirements when every expected object-like slot
accepts the entire object family. -/
theorem saturated_candidate_iff_refinement
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    (site : SaturatedClosureCallSite context decl env)
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {fixed : Nat}
    (strict : fixed < ks.size)
    (sat : fixed + site.argumentKinds.size = ks.size)
    (suffix : ∀ k ∈ (ks.extract fixed ks.size).toList, k.isObjectLike = true → k = .tobject)
    (result : site.resultKind.isObjectLike = true → site.resultKind = .tobject) :
    (compileClosureCandidateAt decl.fvarId site.closureId site.resultKind
      site.argumentCode site.argumentKinds target ks fixed).isSome = true ↔
      CallRefinement site target ks fixed := by
  rw [saturated_matcher_iff _ _ _ _ _ _ _ _ strict sat]
  constructor
  · rintro ⟨args, k, found, ok⟩
    exact ⟨kindsRefine_of_leanCompatible_tobject args suffix,
      k, found, refines_of_leanCompatible_tobject ok result⟩
  · rintro ⟨args, k, found, ok⟩
    exact ⟨kindsLeanCompatible_of_kindsRefine args,
      k, found, AbiKind.leanCompatible_of_refines ok⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
