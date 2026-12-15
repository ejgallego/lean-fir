import FirBlueprint.Targets.ObjectBoundary
import FirBlueprint.Targets.OriginCoverage
import FirBlueprint.Targets.ClosureSelection

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

variable (s : Shape)

private theorem findDecl_project :
    s.source.findDecl? `project = some s.target := rfl

private theorem findDecl_main :
    s.source.findDecl? `main = some s.caller := rfl

private theorem no_pap_after_capture {fn : Name} :
    ¬ PapSite fn (.let s.call (.return r)) := by
  intro occurrence
  cases occurrence with
  | here h => cases h
  | letTail tail => cases tail

/-- A name filter covers all syntactic partial-application sites in `s.source`
exactly when it contains `` `project ``. -/
theorem papCoverage_iff (names : Array Name) :
    PapCoverage s.source (some names) ↔ names.contains `project = true := by
  constructor
  · intro covers
    have callerMem : s.caller ∈ s.source.decls := by
      simp [source]
    have atHead : PapSite `project s.code := .here (args := #[.fvar u]) rfl
    exact covers s.caller callerMem s.code rfl `project atHead
  · intro hasProject d mem body eq fn occurrence
    simp [source] at mem
    rcases mem with rfl | rfl
    · change LCNF.DeclValue.code (.return y) = .code body at eq
      cases eq
      cases occurrence
    · change LCNF.DeclValue.code s.code = .code body at eq
      cases eq
      unfold code at occurrence
      cases occurrence with
      | here h =>
        have nameEq : `project = fn := (LCNF.LetValue.pap.inj h).1
        subst nameEq
        exact hasProject
      | letTail tail =>
        exact False.elim (s.no_pap_after_capture tail)

/-- The singleton filter ``some #[`project]`` covers all partial-application
sites in `s.source`. -/
theorem papCoverage_project :
    PapCoverage s.source (some #[`project]) :=
  (s.papCoverage_iff #[`project]).mpr (by simp)

/-- Filtering `s.source.decls` by ``#[`project]`` (the filter used by
`lowerWithClosureTargetFilter`) yields the singleton candidate array `#[s.target]`. -/
theorem filteredCandidates_project :
    (s.source.decls.filter fun d => (#[`project] : Array Name).contains d.name) =
      #[s.target] := by
  simp [source, target, caller, decl]

/-- `s.target` belongs to the declaration array filtered by ``#[`project]``. -/
theorem target_mem_filteredCandidates_project :
    s.target ∈ (s.source.decls.filter fun d => (#[`project] : Array Name).contains d.name) := by
  rw [s.filteredCandidates_project]
  simp

/-- Any optional filter covering `s.source` retains `s.target` in the effective
`closureCandidates?` list of a matching compiler context. -/
theorem target_mem_closureCandidates_of_coverage
    {context : Fir.Wasm.Context} {names? : Option (Array Name)}
    (prog : context.program = s.source)
    (selection : context.closureCandidates? =
      names?.map fun ns => context.program.decls.filter fun d => ns.contains d.name)
    (covered : PapCoverage s.source names?) :
    s.target ∈ (context.closureCandidates?.getD context.program.decls).toList := by
  have found : context.program.findDecl? `project = some s.target := by
    rw [prog]
    exact s.findDecl_project
  have allowed : names?.elim True (fun ns => ns.contains `project = true) := by
    cases names? with
    | none => trivial
    | some names => exact (s.papCoverage_iff names).mp covered
  exact (closureSelection_of_lookup selection found allowed).1

/-- Under the singleton filter ``some #[`project]``, `s.target` belongs to the
effective `closureCandidates?` list of any matching compiler context. -/
theorem target_mem_closureCandidates_project
    {context : Fir.Wasm.Context}
    (prog : context.program = s.source)
    (selection : context.closureCandidates? =
      (some #[`project]).map fun ns =>
        context.program.decls.filter fun d => ns.contains d.name) :
    s.target ∈ (context.closureCandidates?.getD context.program.decls).toList :=
  s.target_mem_closureCandidates_of_coverage prog selection s.papCoverage_project

/-- The entry arguments `(pair a b).args` satisfy the sufficient initial input
arity condition for `main` in `s.source`. -/
theorem initialArgs_sufficient (a b : UInt64) :
    ∀ d, s.source.findDecl? `main = some d → d.params.size ≤ (pair a b).args.size := by
  intro d found
  rw [s.findDecl_main] at found
  cases Option.some.inj found
  simp [caller, decl, pair, Invocation.args]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
