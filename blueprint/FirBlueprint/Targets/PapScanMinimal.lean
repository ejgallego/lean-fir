import FirBlueprint.Targets.PapScanExact

open Lean Lean.Compiler
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem mem_collectDecl_iff
    (names : Array Name) (d : LCNF.Decl .impure) (fn : Name) :
    fn ∈ collectDecl names d ↔
      fn ∈ names ∨ ∃ code, d.value = .code code ∧ PapSite fn code := by
  unfold collectDecl
  cases h : d.value with
  | code code =>
    simp [mem_collectCode_iff]
  | extern _ =>
    simp

private theorem mem_foldl_collectDecl_iff
    (ds : List (LCNF.Decl .impure)) (init : Array Name) (fn : Name) :
    fn ∈ ds.foldl collectDecl init ↔
      fn ∈ init ∨ ∃ d ∈ ds, ∃ code, d.value = .code code ∧ PapSite fn code := by
  induction ds generalizing init with
  | nil =>
    simp
  | cons d ds ih =>
    simp only [List.foldl_cons, ih, mem_collectDecl_iff, List.mem_cons]
    constructor
    · rintro ((hinit | hhere) | ⟨d', hd', hrest⟩)
      · exact Or.inl hinit
      · exact Or.inr ⟨d, Or.inl rfl, hhere⟩
      · exact Or.inr ⟨d', Or.inr hd', hrest⟩
    · rintro (hinit | ⟨d', rfl | hd', hsite⟩)
      · exact Or.inl (Or.inl hinit)
      · exact Or.inl (Or.inr hsite)
      · exact Or.inr ⟨d', hd', hsite⟩

/-- Membership in `targets p` characterizes the syntactic partial-application
targets across all code declarations of `p`. -/
theorem mem_targets_iff
    (p : ImpureProgram) (fn : Name) :
    fn ∈ targets p ↔ ∃ d ∈ p.decls, ∃ code, d.value = .code code ∧ PapSite fn code := by
  unfold targets
  rw [← Array.foldl_toList, mem_foldl_collectDecl_iff]
  simp

/-- A concrete filter `some names` satisfies `PapCoverage p` if and only if
every target collected by `targets p` belongs to `names`. -/
theorem papCoverage_some_iff
    (p : ImpureProgram) (names : Array Name) :
    PapCoverage p (some names) ↔ ∀ fn ∈ targets p, fn ∈ names := by
  constructor
  · intro hcov fn hmem
    obtain ⟨d, hd, code, hcode, hsite⟩ := (mem_targets_iff p fn).mp hmem
    exact Array.contains_iff_mem.mp (hcov d hd code hcode fn hsite)
  · intro hsub d hd code hcode fn hsite
    exact Array.contains_iff_mem.mpr
      (hsub fn ((mem_targets_iff p fn).mpr ⟨d, hd, code, hcode, hsite⟩))

/-- `targets p` itself satisfies `PapCoverage p`. -/
theorem papCoverage_targets
    (p : ImpureProgram) :
    PapCoverage p (some (targets p)) :=
  (papCoverage_some_iff p (targets p)).mpr fun _ h => h

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
