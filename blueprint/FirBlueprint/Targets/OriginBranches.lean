import FirBlueprint.Targets.ClosureControlOrigin

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem findCtorAlt_origin {p : ImpureProgram} {names : Array Name}
    {tag : Nat} {alts : List (LCNF.Alt .impure)} {body : LCNF.Code .impure}
    (covered : ∀ alt ∈ alts, AltOrigin p names alt)
    (found : findCtorAlt tag alts = some body) :
    CodeOrigin p names body := by
  induction alts with
  | nil => simp [findCtorAlt] at found
  | cons alt rest ih =>
    cases alt with
    | ctorAlt info code =>
      simp only [findCtorAlt] at found
      split at found
      · cases found
        have h := covered (.ctorAlt info body) (List.Mem.head rest)
        simpa [AltOrigin] using h
      · exact ih (fun a ha => covered a (List.Mem.tail _ ha)) found
    | default code =>
      simp only [findCtorAlt] at found
      exact ih (fun a ha => covered a (List.Mem.tail _ ha)) found
    | alt _ _ _ h => exact nomatch h

private theorem findDefaultAlt_origin {p : ImpureProgram} {names : Array Name}
    {alts : List (LCNF.Alt .impure)} {body : LCNF.Code .impure}
    (covered : ∀ alt ∈ alts, AltOrigin p names alt)
    (found : findDefaultAlt alts = some body) :
    CodeOrigin p names body := by
  induction alts with
  | nil => simp [findDefaultAlt] at found
  | cons alt rest ih =>
    cases alt with
    | ctorAlt info code =>
      simp only [findDefaultAlt] at found
      exact ih (fun a ha => covered a (List.Mem.tail _ ha)) found
    | default code =>
      simp only [findDefaultAlt] at found
      cases found
      have h := covered (.default body) (List.Mem.head rest)
      simpa [AltOrigin] using h
    | alt _ _ _ h => exact nomatch h

theorem chooseAlt_origin {p : ImpureProgram} {names : Array Name}
    {tag : Nat} {alts : List (LCNF.Alt .impure)} {body : LCNF.Code .impure}
    (covered : ∀ alt ∈ alts, AltOrigin p names alt)
    (found : chooseAlt tag alts = some body) :
    CodeOrigin p names body := by
  unfold chooseAlt at found
  cases h : findCtorAlt tag alts with
  | some code =>
    simp [h] at found
    subst found
    exact findCtorAlt_origin covered h
  | none =>
    simp [h] at found
    exact findDefaultAlt_origin covered found

theorem findJoin_origin {p : ImpureProgram} {names : Array Name}
    {joins : JoinEnv} {id : FVarId} {decl : LCNF.FunDecl .impure}
    (valid : JoinOrigins p names joins)
    (found : findJoinPoint? joins id = some decl) :
    CodeOrigin p names decl.value := by
  induction joins with
  | nil => simp [findJoinPoint?] at found
  | cons entry rest ih =>
    rcases entry with ⟨candidate, candidateDecl⟩
    simp only [findJoinPoint?] at found
    split at found
    · cases found
      exact valid (candidate, decl) (List.Mem.head rest)
    · exact ih (fun j hj => valid j (List.Mem.tail _ hj)) found

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
