import Fir.Compiler.LinkCoverage.Batch1

/-!
# Source typing facts used by resident linking
-/

namespace Fir.Compiler.LinkCoverageGeneral.CoreCoverage
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

/-- Keep the source checks that produced the body, even for an uncalled declaration. -/
structure ContextOf (p : ImpureProgram) (g : Spec.Check.Context) : Prop where
  arch : g.arch = .bits32
  limits : g.limits = .leanC
  program : g.program = p

def Typed (p : ImpureProgram) (c : LCNF.Code .impure) : Prop :=
  ∃ g, ContextOf p g ∧ Spec.Check.code g c = .ok ()

def TypedLet (p : ImpureProgram) (d : LCNF.LetDecl .impure) : Prop :=
  ∃ g t, ContextOf p g ∧ ImpureType.ofExpr? d.type = some t ∧
    Spec.Check.letDecl g t d.value = .ok ()

private theorem success {α β : Type} {x : Except String α}
    {k : α → Except String β} {b : β} (ok : (x >>= k) = .ok b) :
    ∃ a, x = .ok a ∧ k a = .ok b := by
  cases h : x with
  | error e => rw [h] at ok; cases ok
  | ok a => exact ⟨a, rfl, by rw [h] at ok; exact ok⟩

private theorem required {b : Bool} {msg : String} {k : Unit → Spec.Check.Result}
    (ok : (Spec.Check.requireThat b msg >>= k) = .ok ()) :
    b = true ∧ k () = .ok () := by
  obtain ⟨_,h,t⟩ := success ok
  unfold Spec.Check.requireThat at h
  split at h
  · exact ⟨by assumption, t⟩
  · contradiction

private theorem classified {ty : Expr} {t : ImpureType} (ok : Spec.Check.classify ty = .ok t) :
    ImpureType.ofExpr? ty = some t := by
  unfold Spec.Check.classify at ok
  split at ok
  · cases ok; assumption
  · cases ok

variable {p : ImpureProgram} {d : LCNF.LetDecl .impure} {c : LCNF.Code .impure}

private theorem ContextOf.add {g h : Spec.Check.Context} {ps : Array (LCNF.Param .impure)}
    (ctx : ContextOf p g) (added : g.addParams ps = .ok h) : ContextOf p h := by
  unfold Spec.Check.Context.addParams at added
  obtain ⟨vs, _, eq⟩ := success added
  cases eq
  exact ⟨ctx.arch, ctx.limits, ctx.program⟩

theorem typed_of_accepted {m : Spec.Module} {entry : Name} (acc : Accepted m entry)
    {decl : LCNF.Decl .impure} (mem : decl ∈ m.program.decls)
    (value : decl.value = .code c) : Typed m.program c := by
  obtain ⟨_,g,_,added,body⟩ :=
    (Spec.checkModule_sound acc.start.1).typed.declarations decl mem
  rw [value] at body
  exact ⟨g, ContextOf.add ⟨rfl,rfl,rfl⟩ added, body⟩

private theorem typed {g : Spec.Check.Context} (check : Spec.Check.code g c = .ok ())
    (a : g.arch = .bits32) (l : g.limits = .leanC) (h : g.program = p) : Typed p c :=
  ⟨g, ⟨a,l,h⟩, check⟩

theorem Typed.let_ (typed : Typed p (.let d c)) : TypedLet p d ∧ Typed p c := by
  obtain ⟨g,ctx,h⟩ := typed
  rw [Spec.Check.code] at h
  obtain ⟨t,ty,b⟩ := success h
  obtain ⟨_,decl,rest⟩ := success b
  exact ⟨⟨g,t,ctx,classified ty,decl⟩, CoreCoverage.typed rest ctx.arch ctx.limits ctx.program⟩

theorem Typed.jp {j : LCNF.FunDecl .impure} (typed : Typed p (.jp j c)) :
    Typed p j.value ∧ Typed p c := by
  obtain ⟨g,ctx,h⟩ := typed
  rw [Spec.Check.code] at h
  obtain ⟨_,_,a⟩ := success h
  obtain ⟨_,_,b⟩ := success a
  obtain ⟨body,added,run⟩ := success b
  have bctx := ctx.add added
  dsimp only at run
  cases first : Spec.Check.code body j.value with
  | ok _ =>
    rw [first] at run
    exact ⟨⟨body,bctx,first⟩, ⟨{g with joins := (j.fvarId,j.params,false)::g.joins},
      ⟨ctx.arch,ctx.limits,ctx.program⟩,run⟩⟩
  | error e =>
    rw [first] at run
    dsimp only at run
    split at run
    · split at run
      · split at run
        · rename_i h
          exact ⟨CoreCoverage.typed h bctx.arch bctx.limits bctx.program,
            ⟨{g with joins := (j.fvarId,j.params,true)::g.joins},⟨ctx.arch,ctx.limits,ctx.program⟩,run⟩⟩
        · cases run
      · cases run
    · cases run

theorem Typed.cases_ {cs : LCNF.Cases .impure} (typed : Typed p (.cases cs)) :
    ∀ a ∈ cs.alts.toList, Typed p a.getCode := by
  obtain ⟨g,ctx,h⟩ := typed
  rw [Spec.Check.code] at h
  obtain ⟨_,_,h⟩ := success h
  obtain ⟨_,_,h⟩ := success h
  obtain ⟨_,_,h⟩ := success h
  suffices ∀ (as : List (LCNF.Alt .impure)) (fallback : Option Nat),
      Spec.Check.alternatives g cs.discr fallback as = .ok () →
      ∀ a ∈ as, Typed p a.getCode from this _ none h
  intro as
  induction as with
  | nil => simp
  | cons a rest ih =>
    intro fb good b mem
    cases a with
    | alt _ _ _ imp => nomatch imp
    | ctorAlt info k =>
      rw [Spec.Check.alternatives] at good
      obtain ⟨_,hk,next⟩ := success good
      rcases List.mem_cons.mp mem with rfl | m
      · exact CoreCoverage.typed hk ctx.arch ctx.limits ctx.program
      · exact ih _ next _ m
    | default k =>
      rw [Spec.Check.alternatives.eq_def] at good
      dsimp only at good
      obtain ⟨_,hk,next⟩ := success good
      rcases List.mem_cons.mp mem with rfl | m
      · cases fb <;> exact CoreCoverage.typed hk ctx.arch ctx.limits ctx.program
      · exact ih _ next _ m

theorem Typed.oset {x : FVarId} {i : Nat} {y : LCNF.Arg .impure} (h : Typed p (.oset x i y c)) : Typed p c := by
  obtain ⟨g,ctx,h⟩ := h
  rw [Spec.Check.code] at h
  repeat obtain ⟨_,_,h⟩ := success h
  exact ⟨g,ctx,h⟩

theorem Typed.uset {x y : FVarId} {i : Nat} (h : Typed p (.uset x i y c)) : Typed p c := by
  obtain ⟨g,ctx,h⟩ := h
  rw [Spec.Check.code] at h
  repeat obtain ⟨_,_,h⟩ := success h
  exact ⟨g,ctx,h⟩

theorem Typed.sset {x y : FVarId} {i j : Nat} {ty : Expr} (h : Typed p (.sset x i j y ty c)) : Typed p c := by
  obtain ⟨g,ctx,h⟩ := h
  rw [Spec.Check.code] at h
  repeat obtain ⟨_,_,h⟩ := success h
  exact ⟨g,ctx,h⟩

theorem Typed.setTag {x : FVarId} {i : Nat} (h : Typed p (.setTag x i c)) : Typed p c := by
  obtain ⟨g,ctx,h⟩ := h
  rw [Spec.Check.code] at h
  repeat obtain ⟨_,_,h⟩ := success h
  exact ⟨g,ctx,h⟩

theorem Typed.del {x : FVarId} (h : Typed p (.del x c)) : Typed p c := by
  obtain ⟨g,ctx,h⟩ := h
  rw [Spec.Check.code] at h
  repeat obtain ⟨_,_,h⟩ := success h
  exact ⟨g,ctx,h⟩

theorem Typed.inc {x : FVarId} {n : Nat} {b r : Bool} (h : Typed p (.inc x n b r c)) : Typed p c := by
  obtain ⟨g,ctx,h⟩ := h
  rw [Spec.Check.code] at h
  repeat obtain ⟨_,_,h⟩ := success h
  exact ⟨g,ctx,h⟩

theorem Typed.dec {x : FVarId} {n : Nat} {b r : Bool} {m : Option Nat}
    (h : Typed p (.dec x n b r m c)) : n = 1 ∧ Typed p c := by
  obtain ⟨g,ctx,h⟩ := h
  rw [Spec.Check.code] at h
  obtain ⟨_,_,h⟩ := success h
  obtain ⟨_,_,h⟩ := success h
  obtain ⟨count,rest⟩ := required h
  simp only [Bool.and_eq_true, beq_iff_eq] at count
  refine ⟨count.1.1,g,ctx,?_⟩
  cases m with
  | none => exact rest
  | some _ => exact (required rest).2

theorem TypedLet.noReset {n : Nat} {x : FVarId} (h : TypedLet p d) : d.value ≠ .reset n x := by
  obtain ⟨_,_,_,_,h⟩ := h
  intro eq
  rw [eq] at h
  unfold Spec.Check.letDecl at h
  replace h := Spec.Check.after_require h
  cases h

theorem TypedLet.noReuse {x : FVarId} {i : LCNF.CtorInfo} {b : Bool} {args : Array (LCNF.Arg .impure)}
    (h : TypedLet p d) : d.value ≠ .reuse x i b args := by
  obtain ⟨_,_,_,_,h⟩ := h
  intro eq
  rw [eq] at h
  unfold Spec.Check.letDecl at h
  replace h := Spec.Check.after_require h
  cases h

theorem TypedLet.layout {i : LCNF.CtorInfo} {args : Array (LCNF.Arg .impure)}
    (h : TypedLet p d) (eq : d.value = .ctor i args) : Spec.layoutFits .bits32 .leanC i = true := by
  obtain ⟨_,_,ctx,_,h⟩ := h
  rw [eq] at h
  unfold Spec.Check.letDecl at h
  replace h := Spec.Check.after_require h
  simp only [ctx.arch, ctx.limits] at h
  have both := (required h).1
  simp only [Bool.and_eq_true] at both
  exact both.1

theorem TypedLet.partial {name : Name} {args : Array (LCNF.Arg .impure)}
    (h : TypedLet p d) (eq : d.value = .pap name args) :
    ∃ target, p.findDecl? name = some target ∧ target.params.size < 65536 ∧ args.size < target.params.size := by
  obtain ⟨_,_,ctx,_,h⟩ := h
  rw [eq] at h
  unfold Spec.Check.letDecl at h
  replace h := Spec.Check.after_require h
  simp only [ctx.program] at h
  cases found : p.findDecl? name with
  | none => rw [found] at h; cases h
  | some target =>
    rw [found] at h
    obtain ⟨ok,_⟩ := required h
    simp only [Spec.boxedABI, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨target, rfl, ok.1.1.1.2, ok.2⟩

theorem TypedLet.box {e : Expr} {x : FVarId} (h : TypedLet p d) (eq : d.value = .box e x) :
    ∃ s, ImpureType.ofExpr? e = some (.scalar s) := by
  obtain ⟨_,_,_,_,h⟩ := h
  rw [eq] at h
  unfold Spec.Check.letDecl at h
  replace h := Spec.Check.after_require h
  obtain ⟨t,ty,rest⟩ := success h
  cases t <;> first | cases rest | exact ⟨_, classified ty⟩

theorem TypedLet.natural {n : Nat} (h : TypedLet p d) (eq : d.value = .lit (.nat n))
    (kind : abiValueKind? d.type = some .tagged) : n ≤ Concrete.maxImmediatePayload := by
  obtain ⟨_,t,ctx,ty,h⟩ := h
  have abi := abiKind?_eq_impureType_ofExpr? _ _ ty
  unfold abiValueKind? at kind
  rw [abi] at kind
  have et : t = .tagged := by
    cases t with
    | scalar s => cases s <;> cases kind
    | tagged => rfl
    | _ => cases kind
  subst t
  rw [eq] at h
  by_cases small : n ≤ Concrete.maxImmediatePayload
  · exact small
  unfold Spec.Check.letDecl at h
  replace h := Spec.Check.after_require h
  have large : ¬ n ≤ WordSize.bits32.maxTaggedPayload := small
  simp only [ctx.arch, large, ↓reduceIte] at h
  cases h

end Fir.Compiler.LinkCoverageGeneral.CoreCoverage
