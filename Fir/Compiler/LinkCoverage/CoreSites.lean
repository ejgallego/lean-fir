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

export Fir.Compiler.BinarySource (smallerAlt lets declLets HasLiteral)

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

/-- Lowering chooses a representation handled by the relevant installer
even when the operand later fails its size check. -/
def Selected : RuntimeOp → Prop
  | op@(.literal (.nat _) _) => ResidentLiteral.isNaturalLiteral op = true
  | op@(.closureProj ..) => ResidentRuntime.supportsClosureProjection op = true
  | _ => True

def Traced (p : ImpureProgram) : RuntimeOp → Prop
  | op@(.literal v _) => HasLiteral p v ∧ Selected op ∧ Checked p op
  | op@(.closureProj ..) => Selected op ∧ Checked p op
  | op@(.partialApply _ _ _ fields _) => (Prefix p fields ∨ Direct p fields) ∧ Checked p op
  | op => Checked p op

theorem Traced.checked {p : ImpureProgram} {op : RuntimeOp} (h : Traced p op) : Checked p op := by
  cases op with
  | literal => exact h.2.2
  | closureProj | partialApply => exact h.2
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
