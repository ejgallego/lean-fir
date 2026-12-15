import FirBlueprint.Targets.PapScanAdmission
import Fir.Wasm.Lower

/-! Filter-extensionality for filtered Wasm lowering and exact lowering invariance
for any adequate closure-target filter on the `PairProgram` family. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem filter_decls_eq_of_contains
    (p : ImpureProgram) (names₁ names₂ : Array Name)
    (h : ∀ d ∈ p.decls, names₁.contains d.name = names₂.contains d.name) :
    (p.decls.filter fun target => names₁.contains target.name) =
      (p.decls.filter fun target => names₂.contains target.name) := by
  apply Array.ext'
  rw [Array.toList_filter, Array.toList_filter]
  exact List.filter_congr fun d hd => h d (Array.mem_toList_iff.mp hd)

private theorem lowerWithClosureTargetFilter_eq_of_filter_eq
    (p : ImpureProgram) (names₁ names₂ : Array Name)
    (h : (p.decls.filter fun target => names₁.contains target.name) =
      (p.decls.filter fun target => names₂.contains target.name)) :
    lowerWithClosureTargetFilter p (some names₁) =
      lowerWithClosureTargetFilter p (some names₂) := by
  unfold lowerWithClosureTargetFilter
  simp only [Option.map_some, h]

private theorem lowerSupportedWithClosureTargets_eq_of_filter_eq
    (p : ImpureProgram) (names₁ names₂ : Array Name)
    (h : (p.decls.filter fun target => names₁.contains target.name) =
      (p.decls.filter fun target => names₂.contains target.name)) :
    lowerSupportedWithClosureTargets p names₁ =
      lowerSupportedWithClosureTargets p names₂ := by
  unfold lowerSupportedWithClosureTargets lowerWithClosureTargets
  simp only [lowerWithClosureTargetFilter_eq_of_filter_eq p names₁ names₂ h]

private theorem contains_eq_of_mem_iff
    (names₁ names₂ : Array Name) (name : Name)
    (h : name ∈ names₁ ↔ name ∈ names₂) :
    names₁.contains name = names₂.contains name :=
  Bool.eq_iff_iff.mpr (by rw [Array.contains_iff_mem, Array.contains_iff_mem]; exact h)

/-- `lowerWithClosureTargetFilter` depends on a concrete filter array only
through its Boolean membership on the program's declaration names. -/
private theorem lowerWithClosureTargetFilter_eq_of_contains
    (p : ImpureProgram) (names₁ names₂ : Array Name)
    (h : ∀ d ∈ p.decls, names₁.contains d.name = names₂.contains d.name) :
    lowerWithClosureTargetFilter p (some names₁) =
      lowerWithClosureTargetFilter p (some names₂) :=
  lowerWithClosureTargetFilter_eq_of_filter_eq p names₁ names₂
    (filter_decls_eq_of_contains p names₁ names₂ h)

/-- `lowerWithClosureTargetFilter` depends on a concrete filter array only
through membership of the program's declaration names. -/
theorem lowerWithClosureTargetFilter_eq_of_mem_iff
    (p : ImpureProgram) (names₁ names₂ : Array Name)
    (h : ∀ d ∈ p.decls, d.name ∈ names₁ ↔ d.name ∈ names₂) :
    lowerWithClosureTargetFilter p (some names₁) =
      lowerWithClosureTargetFilter p (some names₂) :=
  lowerWithClosureTargetFilter_eq_of_contains p names₁ names₂
    fun d hd => contains_eq_of_mem_iff names₁ names₂ d.name (h d hd)

/-- `lowerSupportedWithClosureTargets` produces identical results for any two
filter arrays agreeing on `contains` across all declarations of `p`. -/
private theorem lowerSupportedWithClosureTargets_eq_of_contains
    (p : ImpureProgram) (names₁ names₂ : Array Name)
    (h : ∀ d ∈ p.decls, names₁.contains d.name = names₂.contains d.name) :
    lowerSupportedWithClosureTargets p names₁ =
      lowerSupportedWithClosureTargets p names₂ :=
  lowerSupportedWithClosureTargets_eq_of_filter_eq p names₁ names₂
    (filter_decls_eq_of_contains p names₁ names₂ h)

/-- `lowerSupportedWithClosureTargets` produces identical results for any two
filter arrays agreeing on membership across all declarations of `p`. -/
theorem lowerSupportedWithClosureTargets_eq_of_mem_iff
    (p : ImpureProgram) (names₁ names₂ : Array Name)
    (h : ∀ d ∈ p.decls, d.name ∈ names₁ ↔ d.name ∈ names₂) :
    lowerSupportedWithClosureTargets p names₁ =
      lowerSupportedWithClosureTargets p names₂ :=
  lowerSupportedWithClosureTargets_eq_of_contains p names₁ names₂
    fun d hd => contains_eq_of_mem_iff names₁ names₂ d.name (h d hd)

/-- For any pair-program invocation `q`, any adequate filter `names` covering
every syntactic PAP target and excluding `` `main `` lowers `q.source` to the
exact same module `pairModule q`. -/
theorem pairModule_lowered_of_papCoverage
    (q : PairProgram.Invocation) (names : Array Name)
    (hCov : PapCoverage q.source (some names))
    (hNoMain : `main ∉ names) :
    lowerSupportedWithClosureTargets q.source names = .ok (pairModule q) := by
  have hProj : `project ∈ names := (q.coverage_iff names).mp hCov
  rw [lowerSupportedWithClosureTargets_eq_of_mem_iff q.source names (targets q.source) ?_,
    pairModule_lowered q]
  intro d hd
  rw [targets_pairInvocation]
  simp only [source, program, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · change `project ∈ names ↔ `project ∈ #[`project]
    simp [hProj]
  · change `main ∈ names ↔ `main ∈ #[`project]
    have hNe : (`main : Name) ≠ `project := by decide
    simp [hNoMain, hNe]

/-- Any filter `names` satisfying the minimal-context admission characterization
of `minimal_context_iff` (excluding `` `main `` and admitting every reached
post-allocation focus) lowers `q.source` to `pairModule q`. -/
theorem pairModule_lowered_of_minimal_context
    (q : PairProgram.Invocation) (names : Array Name)
    (impl : ExternalImpl) (sym : Fir.Wasm.Module) (facts : ReuseCapacityFacts)
    (hNoMain : `main ∉ names)
    (hAdmit : ∀ k s code, ExecSteps impl (k + 2) q.start s → s.control = .code code →
      ConcreteStructuredSourceAdmissionSafeAt (q.selectedContext names) sym impl .tobject
        facts s.runtime s.env s code ∧
      ConcreteStructuredFiniteRuntimeSafeAt (q.selectedContext names) s.runtime s.env code) :
    lowerSupportedWithClosureTargets q.source names = .ok (pairModule q) := by
  have hCand : (q.selectedContext names).closureCandidates? = some (candidates q.source) :=
    (minimal_context_iff q names impl sym facts).mpr ⟨hNoMain, hAdmit⟩
  have hFilter :
      (q.source.decls.filter fun target => names.contains target.name) =
        (q.source.decls.filter fun target => (targets q.source).contains target.name) :=
    Option.some.inj hCand
  rw [lowerSupportedWithClosureTargets_eq_of_filter_eq q.source names (targets q.source) hFilter,
    pairModule_lowered q]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
