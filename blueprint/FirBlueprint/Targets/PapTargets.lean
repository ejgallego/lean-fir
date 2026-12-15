import FirBlueprint.Targets.OriginCoverage

/-! A total, proof-facing selector for the existing filtered lowering API.
It follows first occurrence order, including join bodies and all alternatives.
The emitter has its own partial collector. No equality with an opaque Lean
definition is assumed here. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

mutual

/-- Add the partial application targets of a code tree to the current row. -/
def collectCode (names : Array Name) : LCNF.Code .impure → Array Name
  | .let decl k =>
    let next := match decl.value with
      | .pap name _ => addUniqueName names name
      | _ => names
    collectCode next k
  | .fun _ _ h => nomatch h
  | .jp decl k => collectCode (collectCode names decl.value) k
  | .cases cs => cs.alts.attach.foldl (fun acc alt => collectAlt acc alt.val) names
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ _ k | .dec _ _ _ _ _ k | .del _ k => collectCode names k
  | .jmp .. | .return .. | .unreach .. => names
termination_by code => sizeOf code
decreasing_by
  all_goals simp_all <;> try omega
  · cases decl
    simp [LCNF.FunDecl.value]
    omega
  · have smaller := Array.sizeOf_lt_of_mem alt.property
    cases cs
    simp [LCNF.Cases.alts] at smaller ⊢
    omega

/-- Scan either kind of final-LCNF alternative. -/
def collectAlt (names : Array Name) : LCNF.Alt .impure → Array Name
  | .ctorAlt _ code | .default code => collectCode names code
  | .alt _ _ _ h => nomatch h
termination_by alt => sizeOf alt
decreasing_by all_goals simp_wf <;> omega

end

/-- Scan a declaration. External declarations have no code to traverse. -/
def collectDecl (names : Array Name) (decl : LCNF.Decl .impure) : Array Name :=
  match decl.value with
  | .code code => collectCode names code
  | .extern _ => names

/-- Names used by partial applications, in order of first occurrence. -/
def targets (p : ImpureProgram) : Array Name :=
  p.decls.foldl collectDecl #[]

/-- Use the compiler's declaration order when constructing the dispatch row. -/
def candidates (p : ImpureProgram) : Array (LCNF.Decl .impure) :=
  p.decls.filter fun d => (targets p).contains d.name

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
