import Fir.Compiler.LinkCoverage.CoreClosure

/-!
# Source and Wasm checks for the runtime operations of let expressions
-/

namespace Fir.Compiler.LinkCoverageGeneral.CoreCoverage
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

theorem get {ctx : Fir.Wasm.Context} {x : FVarId} {i : Instruction} {k : AbiKind}
    {P : RuntimeOp → Prop} (h : getLocal ctx x = .ok (i,k)) :
    InstrOps P i ∧ findLocalKind? ctx.localKinds x = some k := by
  unfold getLocal at h
  split at h
  · cases h; exact ⟨trivial,by assumption⟩
  · cases h

private theorem abi {e : Expr} {k : AbiKind} (h : abiValueKind? e = some k) :
    checkedAbiKind e = .ok k := by
  unfold abiValueKind? at h
  cases a : abiKind? e with
  | error _ => simp [a] at h
  | ok r =>
    cases r with
    | none => simp [a] at h
    | some k' =>
      simp [a] at h
      subst k
      simp [checkedAbiKind, abiKind, a, Bind.bind, Except.bind, pure, Except.pure]

private theorem someBind {α β : Type} {x : Option α} {k : α → Option β} {b : β}
    (h : x >>= k = some b) : ∃ a, x = some a ∧ k a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a,rfl,h⟩

private theorem chosen {α : Type} {b : Bool} {a r : α}
    (h : (if b then some a else none) = some r) : b = true := by
  split at h
  · assumption
  · contradiction

private theorem boxKind {e : Expr} {declared scalar upstream : AbiKind}
    (ty : ∃ s, ImpureType.ofExpr? e = some (.scalar s))
    (checked : checkedAbiKind e = .ok scalar)
    (up : upstreamBoxResultKind? e = some upstream)
    (out : declared = .tobject ∨ declared = upstream) :
    CoreLinkableRuntimeOp (.box scalar (boxResultKind e declared)) := by
  obtain ⟨s,exp⟩ := ty
  unfold ImpureType.ofExpr? at exp
  split at exp <;> cases exp <;> cases up <;> cases checked <;>
    rcases out with rfl | rfl <;> rfl

theorem directPartial {name : Name} {arity fixed : Nat} {fields : Array AbiKind} {k : AbiKind}
    (bound : arity < 65536) (ok : (RuntimeOp.partialApply name arity fixed fields k).abiWellFormed = true) :
    CoreLinkableRuntimeOp (.partialApply name arity fixed fields k) := by
  simp only [RuntimeOp.abiWellFormed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  refine partialApplication (by change _ < 4294967296; omega) ?_ ok.2
  change ((32 + 8 * fields.size + 7) / 8) * 8 < 4294967296
  omega

variable {p : ImpureProgram} {d : LCNF.LetDecl .impure}

private theorem literal {v : LCNF.LitValue} {k : AbiKind}
    (src : HasLiteral p v) (typed : TypedLet p d) (eq : d.value = .lit v)
    (kind : abiValueKind? d.type = some k) (inv : k.acceptsLiteralInvariant v = true) :
    InstrsOps (Traced p) (compileLiteral k v) := by
  cases v with
  | str s => exact ⟨⟨src,trivial,trivial,fun ok size => string s k size ok⟩,trivial⟩
  | nat n =>
    suffices repr : k = .tobject ∨ (k = .tagged ∧ n ≤ Concrete.maxImmediatePayload) from
      ⟨⟨src,naturalSelected n k repr,trivial,fun _ size => natural n k size repr⟩,trivial⟩
    simp only [AbiKind.acceptsLiteralInvariant, Bool.or_eq_true, beq_iff_eq] at inv
    rcases inv with rfl | rfl
    · exact .inr ⟨rfl, typed.natural eq kind⟩
    · exact .inl rfl
  | _ => exact ⟨trivial,trivial⟩

private theorem unbox {k : AbiKind} : Checked p (.unbox k) := by
  refine ⟨trivial,fun ok _ => ?_⟩
  cases k <;> first | rfl | cases ok

private theorem fap {ctx : Fir.Wasm.Context} {name : Name} {as : Array (LCNF.Arg .impure)}
    {xs : List Instruction} (eq : d.value = .fap name as)
    (compiled : compileLetValue ctx d = .ok xs) : InstrsOps (Traced ctx.program) xs := by
  unfold compileLetValue at compiled
  obtain ⟨_,_,h⟩ := bindSuccess compiled
  simp only [eq] at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h
          simp [InstrsOps, InstrOps, Traced, Checked, Origin, CoreLinkableRuntimeOp]
        · cases h
      · cases h
    · obtain ⟨⟨ys,ks⟩,hy,h⟩ := bindSuccess h
      cases h
      exact opsAppend.mpr ⟨declArgs _ _ _ hy, trivial,trivial⟩
  · cases h

/-- The declarations emitted for calls and every operation emitted for a let
value are covered as soon as the ABI and the outstanding size checks hold. -/
theorem letValue {ctx : Fir.Wasm.Context} {locals : LocalKinds} {k : AbiKind} {xs : List Instruction}
    (targets : ∀ t ∈ ctx.closureTargets, t ∈ ctx.program.decls)
    (site : Site ctx.program ctx.localKinds d) (typed : TypedLet ctx.program d)
    (sup : supportedLetDeclKind? ctx.program locals d = some k)
    (compiled : compileLetValue ctx d = .ok xs) : InstrsOps (Traced ctx.program) xs := by
  unfold supportedLetDeclKind? at sup
  obtain ⟨declared,ty,sup⟩ := someBind sup
  have checked := abi ty
  have run := compiled
  unfold compileLetValue at run
  obtain ⟨rk,r,run⟩ := bindSuccess run
  cases eq : d.value with
  | lit v =>
    simp only [eq] at sup run
    have inv := chosen sup
    have e : rk = declared := by
      simp only [letValueKind, eq, checked, Except.ok.injEq] at r
      exact r.symm
    subst rk
    split at run
    · cases run; exact literal (site.literal eq) typed eq ty inv
    · cases run
  | erased => simp only [eq] at run; cases run; exact ⟨trivial,trivial⟩
  | proj _ _ _ imp => nomatch imp
  | const _ _ _ imp => nomatch imp
  | fvar id as =>
    simp only [eq] at run
    obtain ⟨⟨i,t⟩,hi,run⟩ := bindSuccess run
    obtain ⟨⟨ys,ks⟩,hy,run⟩ := bindSuccess run
    dsimp only at run
    split at run
    · cases run; exact ⟨(get hi).1,trivial⟩
    · cases run; exact dispatch ctx targets _ _ _ _ (args ctx as hy)
  | ctor info as =>
    simp only [eq] at run
    split at run
    · obtain ⟨⟨ys,ks⟩,hy,run⟩ := bindSuccess run
      cases run
      exact opsAppend.mpr ⟨args ctx as hy, ⟨trivial,fun ok _ => constructor info ks rk (typed.layout eq) ok⟩,
        trivial⟩
    · cases run
  | oproj idx id =>
    simp only [eq] at sup run
    obtain ⟨_,_,sup⟩ := someBind sup
    have fit := chosen sup
    simp only [Bool.and_eq_true] at fit
    obtain ⟨⟨i,_⟩,hi,run⟩ := bindSuccess run
    cases run
    exact ⟨(get hi).1,⟨trivial,fun ok _ => objectProjection fit.1.1 ok⟩,trivial⟩
  | uproj idx id =>
    simp only [eq] at sup run
    obtain ⟨_,_,sup⟩ := someBind sup
    have fit := chosen sup
    simp only [Bool.and_eq_true] at fit
    obtain ⟨⟨i,_⟩,hi,run⟩ := bindSuccess run
    dsimp only at run
    split at run
    · cases run
      have b : ConstructorField.slotOffset idx < UInt32.size := of_decide_eq_true fit.1.1
      exact ⟨(get hi).1,⟨trivial,fun _ _ => b⟩,trivial⟩
    · cases run
  | sproj width off id =>
    simp only [eq] at sup run
    obtain ⟨_,_,sup⟩ := someBind sup
    have fit := chosen sup
    simp only [Bool.and_eq_true] at fit
    obtain ⟨⟨i,_⟩,hi,run⟩ := bindSuccess run
    cases run
    exact ⟨(get hi).1,⟨trivial,fun ok _ => scalarProjection fit.1.1 ok⟩,trivial⟩
  | fap name as => exact fap eq compiled
  | pap name as =>
    obtain ⟨target,found,bound,_⟩ := typed.partial eq
    simp only [eq,found] at run
    split at run
    · cases run
    obtain ⟨⟨ys,ks⟩,hy,run⟩ := bindSuccess run
    cases run
    exact opsAppend.mpr ⟨partialArgs ctx target as hy,
      ⟨.inr (site.partial (ctx := ctx) eq found hy), target_of_find found,
        fun ok _ => directPartial bound ok⟩,trivial⟩
  | reset _ _ => exact (typed.noReset eq).elim
  | reuse _ _ _ _ => exact (typed.noReuse eq).elim
  | box e id =>
    simp only [eq] at sup run
    obtain ⟨_,_,sup⟩ := someBind sup
    obtain ⟨_,_,sup⟩ := someBind sup
    obtain ⟨up,upstream,sup⟩ := someBind sup
    have cond := chosen sup
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at cond
    obtain ⟨⟨i,t⟩,hi,run⟩ := bindSuccess run
    obtain ⟨ann,ha,run⟩ := bindSuccess run
    dsimp only at run
    split at run
    · cases run
    · rename_i sameKind
      have ha' : ann = t := by simpa using sameKind
      subst ann
      have out : boxResultKind e declared = rk := by
        simp only [letValueKind, eq, checked, Bind.bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at r
        exact r
      subst rk
      cases run
      exact ⟨(get hi).1,⟨trivial,fun _ _ => boxKind (typed.box eq) ha upstream cond.2⟩,trivial⟩
  | unbox id =>
    simp only [eq] at run
    obtain ⟨⟨i,t⟩,hi,run⟩ := bindSuccess run
    cases run
    exact ⟨(get hi).1,unbox,trivial⟩
  | isShared id =>
    simp only [eq] at run
    obtain ⟨⟨i,t⟩,hi,run⟩ := bindSuccess run
    dsimp only at run
    split at run
    · cases run
      exact ⟨(get hi).1,⟨trivial,fun _ _ => trivial⟩,trivial⟩
    · cases run

end Fir.Compiler.LinkCoverageGeneral.CoreCoverage
