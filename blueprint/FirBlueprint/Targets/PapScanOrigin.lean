import FirBlueprint.Targets.PapTargets
import FirBlueprint.Targets.OriginCoverage
import FirBlueprint.Targets.ClosureControlOrigin

/-! Converse to `programOrigin_of_coverage`.
Syntactic `CodeOrigin` already forces every `PapSite` name into `names`.
At program level, `ProgramOrigin` inspects declarations reachable via
`p.findDecl?`, so recovering `PapCoverage` over all `decl ∈ p.decls`
requires that every declaration in `p.decls` is returned by `p.findDecl?`
(for example via `p.NamesUnique`, which `WasmSupported` does not itself
enforce). -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Every syntactic PAP site in code satisfying `CodeOrigin` has its target
name present in `names`. -/
theorem codeOrigin_papSite_contains
    {p : ImpureProgram} {names : Array Name} {code : LCNF.Code .impure} {fn : Name}
    (origin : CodeOrigin p names code) (site : PapSite fn code) :
    names.contains fn = true := by
  induction site with
  | here atSite =>
      rw [CodeOrigin] at origin
      have hLet := origin.1
      rw [atSite, LetOrigin] at hLet
      exact hLet
  | letTail _ ih =>
      rw [CodeOrigin] at origin
      exact ih origin.2
  | joinBody _ ih =>
      rw [CodeOrigin] at origin
      exact ih origin.1
  | joinTail _ ih =>
      rw [CodeOrigin] at origin
      exact ih origin.2
  | @branch cs alt mem _ ih =>
      rw [CodeOrigin] at origin
      have hAlt := origin alt mem
      cases alt with
      | alt _ _ _ impossible => nomatch impossible
      | ctorAlt _ body =>
          rw [AltOrigin] at hAlt
          exact ih hAlt
      | default body =>
          rw [AltOrigin] at hAlt
          exact ih hAlt
  | oset _ ih
  | uset _ ih
  | sset _ ih
  | setTag _ ih
  | inc _ ih
  | dec _ ih
  | del _ ih =>
      rw [CodeOrigin] at origin
      exact ih origin

/-- Membership form of `codeOrigin_papSite_contains`. -/
theorem codeOrigin_papSite_mem
    {p : ImpureProgram} {names : Array Name} {code : LCNF.Code .impure} {fn : Name}
    (origin : CodeOrigin p names code) (site : PapSite fn code) :
    fn ∈ names :=
  Array.contains_iff_mem.mp (codeOrigin_papSite_contains origin site)

private theorem list_find?_of_pairwise_ne
    {decls : List (LCNF.Decl .impure)}
    (unique : decls.Pairwise fun left right => left.name ≠ right.name)
    {decl : LCNF.Decl .impure} (mem : decl ∈ decls) :
    decls.find? (·.name == decl.name) = some decl := by
  induction decls with
  | nil => cases mem
  | cons head tail ih =>
      obtain ⟨headNe, tailUnique⟩ := List.pairwise_cons.mp unique
      rcases List.mem_cons.mp mem with rfl | memTail
      · simp [List.find?]
      · have hNe : (head.name == decl.name) = false :=
          beq_false_of_ne (headNe decl memTail)
        simp only [List.find?, hNe]
        exact ih tailUnique memTail

/-- Pairwise-unique declaration names guarantee that `findDecl?` resolves every
member of `p.decls` back to itself. -/
theorem findDecl?_of_namesUnique
    {p : ImpureProgram} (unique : p.NamesUnique)
    {decl : LCNF.Decl .impure} (mem : decl ∈ p.decls) :
    p.findDecl? decl.name = some decl := by
  unfold Fir.LeanIR.Program.findDecl?
  rw [← Array.find?_toList]
  exact list_find?_of_pairwise_ne unique (Array.mem_def.mp mem)

/-- Program-level converse under the exact declaration-lookup hypothesis:
if every declaration in `p.decls` is returned by `p.findDecl?`, then
`ProgramOrigin p names` implies `PapCoverage p (some names)`. -/
theorem papCoverage_of_programOrigin_findDecl
    {p : ImpureProgram} {names : Array Name}
    (findAll : ∀ decl ∈ p.decls, p.findDecl? decl.name = some decl)
    (origin : ProgramOrigin p names) :
    PapCoverage p (some names) := by
  intro decl mem code body fn site
  exact codeOrigin_papSite_contains (origin decl.name decl code (findAll decl mem) body) site

/-- Program-level converse under `p.NamesUnique`. -/
theorem papCoverage_of_programOrigin
    {p : ImpureProgram} {names : Array Name}
    (unique : p.NamesUnique)
    (origin : ProgramOrigin p names) :
    PapCoverage p (some names) :=
  papCoverage_of_programOrigin_findDecl (fun _ mem => findDecl?_of_namesUnique unique mem) origin

/-- Exact biconditional between `ProgramOrigin` and `PapCoverage` for a
Wasm-supported program whose declarations are all resolved by `findDecl?`. -/
theorem programOrigin_iff_papCoverage_findDecl
    {p : ImpureProgram} {names : Array Name}
    (accepted : WasmSupported p)
    (findAll : ∀ decl ∈ p.decls, p.findDecl? decl.name = some decl) :
    ProgramOrigin p names ↔ PapCoverage p (some names) :=
  ⟨papCoverage_of_programOrigin_findDecl findAll,
    fun covered => programOrigin_of_coverage accepted covered⟩

/-- Exact biconditional between `ProgramOrigin` and `PapCoverage` for a
Wasm-supported program with unique declaration names. -/
theorem programOrigin_iff_papCoverage
    {p : ImpureProgram} {names : Array Name}
    (accepted : WasmSupported p)
    (unique : p.NamesUnique) :
    ProgramOrigin p names ↔ PapCoverage p (some names) :=
  programOrigin_iff_papCoverage_findDecl accepted
    (fun _ mem => findDecl?_of_namesUnique unique mem)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
