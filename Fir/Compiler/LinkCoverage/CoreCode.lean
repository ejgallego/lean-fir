import Fir.Compiler.LinkCoverage.CoreLet
import Fir.Compiler.LinkCoverage.CoreLocals

/-!
# Runtime operations in whole lowered bodies
-/

namespace Fir.Compiler.LinkCoverageGeneral.CoreCoverage
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

private theorem jump {P : RuntimeOp → Prop} (ctx : Fir.Wasm.Context) (v : FVarId) (as : Array (LCNF.Arg .impure))
    {xs} (h : compileJump ctx v as = .ok xs) : InstrsOps P xs := by
  unfold compileJump at h
  cases hj : findJoinPoint? ctx.joins v with
  | none => rw [hj] at h; cases h
  | some decl =>
    simp only [hj] at h
    split at h
    · cases h
    obtain ⟨args, hargs, ret⟩ := bindSuccess h
    cases ret
    have assignments : InstrsOps P (decl.params.toList.reverse.map fun p => Instruction.localSet p.fvarId) :=
      opsMap fun _ _ => trivial
    refine opsAppend.mpr ⟨opsAppend.mpr ⟨?_,assignments⟩, trivial, trivial⟩
    refine foldPreserves (InstrsOps P) _ _ [] _ True.intro ?_ hargs
    intro acc pair out base step
    obtain ⟨expected, _, step⟩ := bindSuccess step
    split at step
    · simp only [Bind.bind, Except.bind, pure, Except.pure] at step
      split at step
      · cases step; exact opsAppend.mpr ⟨base,trivial,trivial⟩
      · cases step
    · obtain ⟨⟨ys,k⟩, hy, step⟩ := bindSuccess step
      simp only [Bind.bind, Except.bind, pure, Except.pure] at step
      split at step <;> split at step
      · cases step; exact opsAppend.mpr ⟨base,trivial,trivial⟩
      · cases step
      · cases step; exact opsAppend.mpr ⟨base,arg _ _ hy⟩
      · cases step
    · obtain ⟨⟨ys,k⟩, hy, step⟩ := bindSuccess step
      dsimp only at step
      split at step
      · cases step; exact opsAppend.mpr ⟨base,arg _ _ hy⟩
      · cases step

private theorem compiled {α β : Type} {x : CompileM α} {next : α → CompileM β} {b : β}
    (h : (x >>= next) = some (.ok b)) : ∃ a, x = some (.ok a) ∧ next a = some (.ok b) := by
  cases x with
  | none => cases h
  | some r =>
    cases r with
    | error _ => cases h
    | ok a => exact ⟨a, rfl, h⟩

private theorem lifted {α β : Type} {x : Except Fir.Wasm.CompileError α}
    {next : α → CompileM β} {b : β}
    (h : (liftCompileResult x >>= next) = some (.ok b)) :
    ∃ a, x = .ok a ∧ next a = some (.ok b) := by
  obtain ⟨a, eq, ok⟩ := compiled h
  exact ⟨a, Option.some.inj eq, ok⟩

private theorem pureEq {a b : List Instruction} (h : (pure a : CompileM _) = some (.ok b)) :
    a = b := Except.ok.inj (Option.some.inj h)

private theorem casesCalls {p : ImpureProgram} (compile : LCNF.Code .impure → CompileM (List Instruction))
    (alts : List (LCNF.Alt .impure)) (mode : CaseDiscriminatorMode) (v : FVarId)
    (ih : ∀ a ∈ alts, ∀ b, compile a.getCode = some (.ok b) → InstrsOps (Traced p) b)
    {fb xs} (fallback : compileCaseFallbackWithM compile alts = some (.ok fb))
    (chain : compileCaseChainWithM compile mode v alts fb = some (.ok xs)) : InstrsOps (Traced p) xs := by
  have base : InstrsOps (Traced p) fb := by
    unfold compileCaseFallbackWithM at fallback
    cases he : alts.find? isDefaultAlt with
    | none =>
      rw [he] at fallback
      rw [← pureEq fallback]
      exact ⟨trivial,trivial⟩
    | some a =>
      have mem := List.mem_of_find?_eq_some he
      rw [he] at fallback
      cases a with
      | default body => exact ih _ mem fb fallback
      | alt _ _ _ imp => nomatch imp
      | ctorAlt _ _ => rw [← pureEq fallback]; exact ⟨trivial,trivial⟩
  clear fallback
  induction alts generalizing xs with
  | nil => rw [compileCaseChainWithM] at chain; rw [← pureEq chain]; exact base
  | cons a rest more =>
    have tail {xs} (h : compileCaseChainWithM compile mode v rest fb = some (.ok xs)) :=
      more (fun b hb => ih b (List.mem_cons_of_mem _ hb)) h
    cases a with
    | default _ => rw [compileCaseChainWithM] at chain; exact tail chain
    | alt _ _ _ imp => nomatch imp
    | ctorAlt info body =>
      rw [compileCaseChainWithM] at chain
      split at chain
      · obtain ⟨t, ht, chain⟩ := compiled chain
        obtain ⟨e, he, chain⟩ := compiled chain
        rw [← pureEq chain]
        have yes := ih _ List.mem_cons_self _ ht
        have no := tail he
        cases mode with
        | objectTag =>
          exact ⟨trivial,⟨trivial,fun _ _ => trivial⟩,trivial,trivial,⟨yes,no⟩,trivial⟩
        | scalarUInt8 =>
          exact ⟨trivial,trivial,trivial,⟨yes,no⟩,trivial⟩
      · cases chain


private theorem supportedBranch {cs : LCNF.Cases .impure} {p : ImpureProgram}
    {joins : JoinPoints} {locals : LocalKinds} {expected : Option AbiKind}
    {facts : SupportedCaseFacts} {sharing : SupportedSharingFacts}
    (h : supportedCodeWithJoins p joins locals expected facts sharing (.cases cs) = true)
    {a : LCNF.Alt .impure} (mem : a ∈ cs.alts.toList) :
    ∃ fs, supportedCodeWithJoins p joins locals expected fs sharing a.getCode = true := by
  simp only [supportedCodeWithJoins, Bool.and_eq_true] at h
  have ok := h.2
  split at ok
  · split at ok
    · have sub := supportedAltWithJoins_of_mem ok mem
      cases a with
      | alt _ _ _ imp => nomatch imp
      | default body => exact ⟨_,sub⟩
      | ctorAlt info body =>
        simp only [supportedAltWithJoins, Bool.and_eq_true] at sub
        exact ⟨_,sub.2⟩
    · contradiction
  · contradiction

theorem code (c : LCNF.Code .impure) (ctx : Fir.Wasm.Context)
    {locals : LocalKinds} {expected : Option AbiKind} {facts : SupportedCaseFacts}
    {sharing : SupportedSharingFacts} {xs : List Instruction}
    (targets : ∀ t ∈ ctx.closureTargets, t ∈ ctx.program.decls)
    (sites : Sites ctx.program ctx.localKinds c)
    (typed : Typed ctx.program c) (bound : Locals ctx.program ctx.localKinds c)
    (agree : LocalKindsAgree ctx.localKinds locals)
    (sup : supportedCodeWithJoins ctx.program ctx.joins locals expected facts sharing c = true)
    (ok : compileCodeCore ctx c = some (.ok xs)) : InstrsOps (Traced ctx.program) xs := by
  induction sz : sizeOf c using Nat.strongRecOn generalizing c ctx xs locals expected facts sharing with
  | _ n ih =>
    subst sz
    rw [compileCodeCore.eq_def] at ok
    cases c with
    | «let» decl cont =>
      rw [supportedCodeWithJoins] at sup
      split at sup
      · rename_i k valueKind
        obtain ⟨value,hv,ok⟩ := lifted ok
        obtain ⟨rest,hr,ok⟩ := compiled ok
        obtain ⟨head,tail⟩ := typed.let_
        obtain ⟨more,next⟩ := bound.let_ agree valueKind
        rw [← pureEq ok]
        exact opsAppend.mpr ⟨opsAppend.mpr ⟨letValue targets sites.let_.1 head valueKind hv,trivial,trivial⟩,
          ih _ (by simp +arith) cont ctx targets sites.let_.2 tail more next sup hr rfl⟩
      · contradiction
    | «fun» _ _ imp => nomatch imp
    | jp decl cont =>
      rw [supportedCodeWithJoins] at sup
      split at sup
      · rename_i env fold
        simp only [Bool.and_eq_true] at sup
        obtain ⟨entry,he,ok⟩ := compiled ok
        obtain ⟨body,hb,ok⟩ := compiled ok
        obtain ⟨tb,tc⟩ := typed.jp
        obtain ⟨bb,bc,next⟩ := bound.join agree fold
        let child := {ctx with joins := (decl.fvarId,decl)::ctx.joins}
        rw [← pureEq ok]
        exact ⟨ih _ (by simp +arith) cont child targets sites.join.2 tc bc agree sup.2 he rfl,
          ih _ (by cases decl; simp +arith [LCNF.FunDecl.value]) decl.value child
            targets sites.join.1 tb bb next sup.1.2 hb rfl⟩
      · contradiction
    | jmp v as => exact jump ctx v as (Option.some.inj ok)
    | cases cs =>
      obtain ⟨fb,hf,hc⟩ := compiled ok
      refine casesCalls (compileCodeCore ctx) cs.alts.toList _ _ ?_ hf hc
      intro a ha body h
      obtain ⟨_,hs⟩ := supportedBranch sup ha
      exact ih _ (smallerAlt ha) a.getCode ctx targets (sites.branch _ ha)
        (typed.cases_ _ ha) (bound.cases_ _ ha) agree hs h rfl
    | «return» v =>
      obtain ⟨⟨i,k⟩,hi,ok⟩ := lifted ok
      rw [← pureEq ok]
      exact ⟨(get hi).1,trivial,trivial⟩
    | unreach _ => rw [← pureEq ok]; exact ⟨trivial,trivial⟩

    | oset v idx field cont =>
      simp only [supportedCodeWithJoins] at sup
      split at sup
      · simp only [Bool.and_eq_true] at sup
        simp only [Sites, lets] at sites
        simp only [Locals, collectLocalKindInsertions, collectEffectiveLocalKindUpdates] at bound
        obtain ⟨⟨i,k⟩,hi,ok⟩ := lifted ok
        obtain ⟨⟨ys,t⟩,hy,ok⟩ := lifted ok
        obtain ⟨rest,hr,ok⟩ := compiled ok
        rw [← pureEq ok, List.append_assoc, List.cons_append, List.singleton_append]
        exact ⟨(get hi).1,opsAppend.mpr ⟨arg ctx field hy,
          ⟨trivial,fun valid _ => objectSet sup.1.1 valid⟩,
          ih _ (by simp +arith) cont ctx targets sites typed.oset bound agree sup.2 hr rfl⟩⟩
      · contradiction
    | uset _ _ _ cont =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at sup
      simp only [Sites, lets] at sites
      simp only [Locals, collectLocalKindInsertions, collectEffectiveLocalKindUpdates] at bound
      obtain ⟨⟨i,k⟩,hi,ok⟩ := lifted ok
      obtain ⟨⟨j,l⟩,hj,ok⟩ := lifted ok
      obtain ⟨rest,hr,ok⟩ := compiled ok
      rw [← pureEq ok]
      exact ⟨(get hi).1,(get hj).1,⟨trivial,fun _ _ => usizeSet sup.1.1.1⟩,
        ih _ (by simp +arith) cont ctx targets sites typed.uset bound agree sup.2 hr rfl⟩
    | sset _ _ _ field _ cont =>
      simp only [supportedCodeWithJoins] at sup
      split at sup
      · rename_i fk ann _ fieldTy _
        simp only [Bool.and_eq_true] at sup
        simp only [Sites, lets] at sites
        simp only [Locals, collectLocalKindInsertions, collectEffectiveLocalKindUpdates] at bound
        obtain ⟨⟨i,k⟩,hi,ok⟩ := lifted ok
        obtain ⟨⟨j,l⟩,hj,ok⟩ := lifted ok
        obtain ⟨rest,hr,ok⟩ := compiled ok
        have lookup := (get (P := Traced ctx.program) hj).2
        rw [agree field fk fieldTy] at lookup
        cases lookup
        rw [← pureEq ok]
        exact ⟨(get hi).1, (get hj).1, ⟨trivial,fun _ _ => scalarSet sup.1.1.1 sup.1.2⟩,
          ih _ (by simp +arith) cont ctx targets sites typed.sset bound agree sup.2 hr rfl⟩
      · contradiction
    | setTag _ _ cont =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true, decide_eq_true_eq] at sup
      simp only [Sites, lets] at sites
      simp only [Locals, collectLocalKindInsertions, collectEffectiveLocalKindUpdates] at bound
      obtain ⟨⟨i,k⟩,hi,ok⟩ := lifted ok
      obtain ⟨rest,hr,ok⟩ := compiled ok
      rw [← pureEq ok]
      exact ⟨(get hi).1,⟨trivial,fun _ _ => sup.1.1⟩,
        ih _ (by simp +arith) cont ctx targets sites typed.setTag bound agree sup.2 hr rfl⟩
    | del _ cont =>
      simp only [supportedCodeWithJoins, Bool.and_eq_true] at sup
      simp only [Sites, lets] at sites
      simp only [Locals, collectLocalKindInsertions, collectEffectiveLocalKindUpdates] at bound
      obtain ⟨⟨i,k⟩,hi,ok⟩ := lifted ok
      obtain ⟨rest,hr,ok⟩ := compiled ok
      rw [← pureEq ok]
      exact ⟨(get hi).1,⟨trivial,fun _ _ => trivial⟩,
        ih _ (by simp +arith) cont ctx targets sites typed.del bound agree sup.2 hr rfl⟩
    | inc _ n _ persistent cont =>
      simp only [supportedCodeWithJoins] at sup
      simp only [Sites, lets] at sites
      simp only [Locals, collectLocalKindInsertions, collectEffectiveLocalKindUpdates] at bound
      obtain ⟨rest,hr,ok⟩ := compiled ok
      have tail := ih _ (by simp +arith) cont ctx targets sites typed.inc bound agree
        (show supportedCodeWithJoins ctx.program ctx.joins locals expected facts sharing cont = true from by
          split at sup
          · exact sup
          · simp only [Bool.and_eq_true] at sup
            exact sup.2) hr rfl
      split at ok
      · rw [← pureEq ok]; exact tail
      · obtain ⟨⟨i,k⟩,hi,ok⟩ := lifted ok
        rw [← pureEq ok]
        exact ⟨(get hi).1,⟨trivial,fun _ _ => trivial⟩,tail⟩
    | dec _ n _ persistent _ cont =>
      simp only [supportedCodeWithJoins] at sup
      simp only [Sites, lets] at sites
      simp only [Locals, collectLocalKindInsertions, collectEffectiveLocalKindUpdates] at bound
      obtain ⟨rest,hr,ok⟩ := compiled ok
      have tail := ih _ (by simp +arith) cont ctx targets sites typed.dec.2 bound agree
        (show supportedCodeWithJoins ctx.program ctx.joins locals expected facts sharing cont = true from by
          split at sup
          · exact sup
          · simp only [Bool.and_eq_true] at sup
            exact sup.2) hr rfl
      split at ok
      · rw [← pureEq ok]; exact tail
      · obtain ⟨⟨i,k⟩,hi,ok⟩ := lifted ok
        rw [← pureEq ok]
        have amount : n < UInt32.size := by rw [typed.dec.1]; decide
        exact ⟨(get hi).1,⟨trivial,fun _ _ => amount⟩,tail⟩

end Fir.Compiler.LinkCoverageGeneral.CoreCoverage
