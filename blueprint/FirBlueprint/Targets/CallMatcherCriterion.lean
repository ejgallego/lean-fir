import FirBlueprint.Targets.CallReconstruction
import FirBlueprint.Targets.CallMatcherMissing
import FirBlueprint.Targets.CallArgumentGap
import FirBlueprint.Targets.CallMatchRefinement
import FirBlueprint.Targets.CallResolutionUnique
import FirBlueprint.Targets.CallSiteUnique

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
  {env : Env} {rt : RuntimeState}

/-- Compatible object representations can disagree directionally when
the consumer demands one precise member of the object family. -/
def ObjectGap (actual expected : AbiKind) : Prop :=
  actual.isObjectLike = true ∧ expected.isObjectLike = true ∧
    expected ≠ .tobject ∧ actual ≠ expected

/-- A witness identifies either an ordinary argument index or the
result slot. Captured fields are outside this suffix test. -/
def CallGap (site : SaturatedClosureCallSite context decl env)
    (target : LCNF.Decl .impure) (expected : Array AbiKind) : Prop :=
  (∃ (i : Nat) (hi : i < site.argumentKinds.size) (hj : i < expected.size),
    ObjectGap site.argumentKinds[i] expected[i]) ∨
  (∃ result, effectiveDeclarationResultKind? target = some result ∧ ObjectGap result site.resultKind)

/-- Search the chosen declaration's entire list, including its
underapplication branches, for the exact matcher. -/
def HasCallMatcher (site : SaturatedClosureCallSite context decl env)
    (target : LCNF.Decl .impure) (arity fixed : Nat) : Prop :=
  ∃ body, ([.localGet site.closureId, .call (.runtime (.closureMatches target.name arity fixed))],
    body) ∈ compileClosureCandidatesForTarget context.program decl.fvarId site.closureId
      site.resultKind site.argumentCode site.argumentKinds target

theorem callRefinement_iff_matcher_without_gap
    (site : SaturatedClosureCallSite context decl env)
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {fixed : Nat}
    (params : declarationParameterKinds? context.program target = some ks)
    (strict : fixed < ks.size)
    (sat : fixed + site.argumentKinds.size = ks.size) :
    CallRefinement site target ks fixed ↔
      HasCallMatcher site target ks.size fixed ∧
      ¬ CallGap site target (ks.extract fixed ks.size) := by
  unfold HasCallMatcher
  rw [saturated_matcher_mem_iff _ _ _ _ _ params strict sat,
    saturated_matcher_iff _ _ _ _ _ _ _ _ strict sat]
  constructor
  · rintro ⟨args, result, found, fits⟩
    have comp := kindsLeanCompatible_of_kindsRefine args
    refine ⟨⟨comp, result, found, AbiKind.leanCompatible_of_refines fits⟩, ?_⟩
    rintro (arg | ⟨other, otherEq, gap⟩)
    · have bad := (kindsRefine_eq_false_iff_of_kindsLeanCompatible comp).mpr arg
      simp [args] at bad
    · have eq := Option.some.inj (otherEq.symm.trans found)
      subst other
      have bad := ((abiKind_leanCompatible_and_not_refines_iff _ _).mpr gap).2
      simp [fits] at bad
  · rintro ⟨⟨comp, result, found, ok⟩, good⟩
    refine ⟨?_, result, found, ?_⟩
    · apply Bool.eq_true_of_not_eq_false
      exact fun bad =>
        good (.inl ((kindsRefine_eq_false_iff_of_kindsLeanCompatible comp).mp bad))
    · apply Bool.eq_true_of_not_eq_false
      exact fun bad => good (.inr ⟨result, found,
        (abiKind_leanCompatible_and_not_refines_iff _ _).mp ⟨ok, bad⟩⟩)

/-- For the unique site determined by the two source steps and compiler,
the unique resolution exists exactly when the selected declaration emits
the matcher and no object slot has the wrong direction of refinement. -/
theorem reconstructed_matcher_criterion
    {code : List Fir.Wasm.Instruction} {s t : MachineState} {body : LCNF.Code .impure}
    (call : ReconstructedCall context decl code s t body) :
    ∃ site : SaturatedClosureCallSite context decl s.env, ∃ target ks fixed,
      (∀ other : SaturatedClosureCallSite context decl s.env, other = site) ∧
      target ∈ (context.closureCandidates?.getD context.program.decls).toList ∧
      target.value = .code body ∧
      declarationParameterKinds? context.program target = some ks ∧
      fixed + site.argumentKinds.size = ks.size ∧
      ((∃ r : SaturatedClosureCallResolution context s.runtime site, ∀ other, other = r) ↔
        HasCallMatcher site target ks.size fixed ∧
        ¬ CallGap site target (ks.extract fixed ks.size)) := by
  obtain ⟨site, _, _, arity, captures, target, ks, _, _, _, _, selected, internal, params,
    arityEq, strict, sat, _, iff⟩ := call
  subst arity
  refine ⟨site, target, ks, captures.size, fun other => closure_site_unique other site,
    selected, internal, params, sat, ?_⟩
  rw [← callRefinement_iff_matcher_without_gap site params strict sat, ← iff]
  exact ⟨fun ⟨r, _⟩ => ⟨r⟩, fun ⟨r⟩ => ⟨r, fun other => closure_resolution_unique other r⟩⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
