import Fir.Compiler.LinkCoverage.CoreOps

/-!
# Where literals and capture descriptors come from

A plain partial application contributes one descriptor chosen by its argument
kinds. A generated closure row can only contribute a prefix of a declaration
signature. In particular, compiling a dispatch chain many times does not
multiply the number of descriptors.
-/

namespace Fir.Compiler.LinkCoverageGeneral.CoreCoverage
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

theorem smallerAlt {cs : LCNF.Cases .impure} {a : LCNF.Alt .impure} (ha : a ∈ cs.alts.toList) :
    sizeOf a.getCode < sizeOf (LCNF.Code.cases cs) := by
  have lt : sizeOf a < sizeOf (LCNF.Code.cases cs) := by
    cases cs with
    | mk tn rt d alts =>
      cases alts with
      | mk l =>
        change a ∈ l at ha
        have h1 := List.sizeOf_lt_of_mem ha
        simp +arith at h1 ⊢
        omega
  cases a with
  | default body => change sizeOf body < _; simp +arith at lt ⊢; omega
  | ctorAlt info body => change sizeOf body < _; simp +arith at lt ⊢; omega
  | alt _ _ _ imp => nomatch imp

/-- Visit each source let once, including join bodies and all alternatives. -/
def lets : LCNF.Code .impure → List (LCNF.LetDecl .impure)
  | .let decl cont => decl :: lets cont
  | .fun _ _ imp => nomatch imp
  | .jp decl cont => lets decl.value ++ lets cont
  | .cases cs => cs.alts.toList.attach.flatMap fun a => lets a.val.getCode
  | .oset _ _ _ cont | .uset _ _ _ cont | .sset _ _ _ _ _ cont
  | .setTag _ _ cont | .inc _ _ _ _ cont | .dec _ _ _ _ _ cont
  | .del _ cont => lets cont
  | .jmp _ _ | .return _ | .unreach _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | exact smallerAlt (Subtype.property _)
    | simp +arith
  all_goals cases ‹LCNF.FunDecl .impure›; simp +arith [LCNF.FunDecl.value]

def declLets (d : LCNF.Decl .impure) : List (LCNF.LetDecl .impure) :=
  match d.value with
  | .code c => lets c
  | .extern _ => []

/-- The kinds in scope for the entire body, independent of the current joins. -/
def globals? (p : ImpureProgram) (d : LCNF.Decl .impure) : Option LocalKinds := do
  let .code c := d.value | none
  let params ← addSupportedDeclarationParams? p d
  let collected ← (collectLocals [] c).toOption
  let refined ← (refineNamedCallLocalKinds p collected c).toOption
  return params.reverse ++ refined.reverse

def Site (p : ImpureProgram) (globals : LocalKinds) (l : LCNF.LetDecl .impure) : Prop :=
  ∃ d ∈ p.decls, globals? p d = some globals ∧ l ∈ declLets d

def Sites (p : ImpureProgram) (globals : LocalKinds) (c : LCNF.Code .impure) : Prop :=
  ∀ l ∈ lets c, Site p globals l

def HasLiteral (p : ImpureProgram) (v : LCNF.LitValue) : Prop :=
  ∃ d ∈ p.decls, ∃ l ∈ declLets d, l.value = .lit v

/-- At most one descriptor can come from this source binding. -/
def direct? (p : ImpureProgram) (d : LCNF.Decl .impure) (l : LCNF.LetDecl .impure) :
    Option (Array AbiKind) := do
  let .pap name args := l.value | none
  let target ← p.findDecl? name
  let globals ← globals? p d
  let ctx := Fir.Wasm.Context.mk p globals [] #[] none
  return (← (compilePartialArguments ctx target args).toOption).2

def Direct (p : ImpureProgram) (fields : Array AbiKind) : Prop :=
  ∃ d ∈ p.decls, ∃ l ∈ declLets d, direct? p d l = some fields

def Prefix (p : ImpureProgram) (fields : Array AbiKind) : Prop :=
  ∃ d ∈ p.decls, ∃ kinds, declarationParameterKinds? p d = some kinds ∧
    ∃ fixed < d.params.size, kinds.extract 0 fixed = fields

def Traced (p : ImpureProgram) : RuntimeOp → Prop
  | op@(.literal v _) => HasLiteral p v ∧ Checked p op
  | op@(.partialApply _ _ _ fields _) => (Prefix p fields ∨ Direct p fields) ∧ Checked p op
  | op => Checked p op

theorem Traced.checked {p : ImpureProgram} {op : RuntimeOp} (h : Traced p op) : Checked p op := by
  cases op with
  | literal | partialApply => exact h.2
  | _ => exact h

theorem Site.literal {p : ImpureProgram} {g : LocalKinds} {l : LCNF.LetDecl .impure}
    (site : Site p g l) {v : LCNF.LitValue} (eq : l.value = .lit v) : HasLiteral p v := by
  obtain ⟨d,mem,_,hl⟩ := site
  exact ⟨d,mem,l,hl,eq⟩

theorem Site.partial {ctx : Fir.Wasm.Context} {l : LCNF.LetDecl .impure}
    (site : Site ctx.program ctx.localKinds l)
    {name args target body kinds} (eq : l.value = .pap name args)
    (found : ctx.program.findDecl? name = some target)
    (compiled : compilePartialArguments ctx target args = .ok (body,kinds)) :
    Direct ctx.program kinds := by
  obtain ⟨d,mem,g,hl⟩ := site
  refine ⟨d,mem,l,hl,?_⟩
  have e : compilePartialArguments (.mk ctx.program ctx.localKinds [] #[] none) target args =
      .ok (body,kinds) := compiled
  simp only [direct?, eq, found, g, Bind.bind, Option.bind, e, Except.toOption, pure]

variable {p : ImpureProgram} {g : LocalKinds} {c : LCNF.Code .impure}

theorem Sites.let_ {l} (s : Sites p g (.let l c)) : Site p g l ∧ Sites p g c := by
  simpa only [Sites, lets, List.forall_mem_cons] using s

theorem Sites.join {decl} (s : Sites p g (.jp decl c)) :
    Sites p g decl.value ∧ Sites p g c := by
  simpa only [Sites, lets, List.forall_mem_append] using s

theorem Sites.branch {cs} (s : Sites p g (.cases cs)) (a : LCNF.Alt .impure)
    (ha : a ∈ cs.alts.toList) : Sites p g a.getCode := by
  intro l mem
  apply s
  rw [lets]
  exact List.mem_flatMap.mpr ⟨⟨a,ha⟩,List.mem_attach _ _,mem⟩

end Fir.Compiler.LinkCoverageGeneral.CoreCoverage
