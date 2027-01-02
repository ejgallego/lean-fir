module

public import Batteries.Tactic.OpenPrivate
public import Fir.Compiler.CacheArity
public import Fir.Compiler.GeneralCoverage
public import FirTalos.HostedClosureShapes
import all FirTalos.HostedClosureShapes
import all Fir.Compiler.GeneralCoverage
import all Fir.Wasm.LoweredCalls
import all Fir.Compiler.CacheArity

/-!
# Runtime operations of checked code

The typing check excludes raw reset and reuse, and only permits one-step
decrements. Follow those checks through lowering, including branches, join
points and the generated apply functions. The collector runs before the
tail-call pass and records operations from all bodies, even unused ones.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.CheckedRuntime

open Lean (FVarId)
open Lean.Compiler Fir.Wasm Fir.LeanIR Fir.Compiler.GeneralCoverage
open private parameters_not_token from FirTalos.HostedClosureShapes
open private instrsOps_append collectRuntimeOps_spec from Fir.Compiler.GeneralCoverage
open private ok_bind fold_keeps core_bind lifted alt_sizeOf fun_sizeOf from Fir.Wasm.LoweredCalls
open private codeLet_parts codeJp_parts codeCases_alts alternativesCtor_parts alternativesDefault_parts
  codeOset_tail codeUset_tail codeSset_tail codeSetTag_tail codeDel_tail codeInc_tail codeDec_tail
  from Fir.Compiler.CacheArity

/-- Restrictions on the runtime vocabulary, independent of symbol names. -/
def Allowed : RuntimeOp → Prop
  | .reset .. | .reuse .. | .closureApply .. => False
  | .dec n .. => n = 1
  | .closureProj _ _ _ _ k => ClosureShapes.ProjectedKind k
  | _ => True

private def Only := InstrsOps Allowed

namespace Only
variable {a b : List Instruction} {i : Instruction}

private theorem nil : Only [] := True.intro
private theorem append (ha : Only a) (hb : Only b) : Only (a ++ b) :=
  instrsOps_append.mpr ⟨ha, hb⟩
private theorem cons (hi : Only [i]) (hb : Only b) : Only (i :: b) := hi.append hb
private theorem single (h : InstrOps Allowed i) : Only [i] := ⟨h, True.intro⟩
private theorem block {l : FVarId} (h : Only a) : Only [.block l a] := .single h
private theorem ifElse (ha : Only a) (hb : Only b) : Only [.ifElse a b] := .single ⟨ha, hb⟩
private theorem plain (h : ∀ i ∈ a, InstrOps Allowed i) : Only a := by
  induction a with
  | nil => exact .nil
  | cons i a ih => exact .cons (.single (h i (by simp))) (ih fun j hj => h j (by simp [hj]))

private theorem mem (args : Only a) (h : i ∈ a) : InstrOps Allowed i := by
  induction a with
  | nil => cases h
  | cons j l ih =>
    obtain ⟨first, rest⟩ : InstrOps Allowed j ∧ Only l := args
    rcases List.mem_cons.mp h with rfl | h
    · exact first
    · exact ih rest h

end Only

/-! ### Arguments and jumps -/

private theorem getLocal_ok {ctx : Context} {x : FVarId} {r : Instruction × AbiKind}
    (ok : getLocal ctx x = .ok r) : InstrOps Allowed r.1 := by
  unfold getLocal at ok; split at ok <;> cases ok; exact True.intro

private theorem compileArg_ok {ctx : Context} {a : LCNF.Arg .impure} {r : List Instruction × AbiKind}
    (ok : compileArg ctx a = .ok r) : Only r.1 := by
  unfold compileArg at ok
  split at ok
  · cases ok; exact .single True.intro
  · split at ok <;> cases ok; exact .single True.intro
  · contradiction

private theorem compileArgs_ok {ctx : Context} {as : Array (LCNF.Arg .impure)}
    {r : List Instruction × Array AbiKind} (ok : compileArgs ctx as = .ok r) : Only r.1 := by
  unfold compileArgs at ok
  rw [← Array.foldlM_toList] at ok
  refine fold_keeps (Q := fun r => Only r.1) ?_ .nil ok
  intro s a s' h step
  obtain ⟨r, one, step⟩ := ok_bind step
  cases step
  exact h.append (compileArg_ok one)

private theorem compileDeclarationArgument_ok {ctx : Context} {q : LCNF.Param .impure}
    {a : LCNF.Arg .impure} {r : List Instruction × AbiKind}
    (ok : compileDeclarationArgument ctx q a = .ok r) : Only r.1 := by
  unfold compileDeclarationArgument at ok
  obtain ⟨q, first, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  split at ok <;> cases ok
  · exact .single True.intro
  · exact compileArg_ok first

private theorem compileDeclarationArguments_ok {ctx : Context} {d : LCNF.Decl .impure}
    {as : Array (LCNF.Arg .impure)} {r : List Instruction × Array AbiKind}
    (ok : compileDeclarationArguments ctx d as = .ok r) : Only r.1 := by
  unfold compileDeclarationArguments at ok
  split at ok
  · cases ok
  dsimp only at ok
  rw [← Array.foldlM_toList] at ok
  refine fold_keeps (Q := fun r => Only r.1) ?_ .nil ok
  intro s a s' h step
  obtain ⟨_, _, step⟩ := ok_bind step
  obtain ⟨r, one, step⟩ := ok_bind step
  split at step
  · cases step; exact h.append (compileDeclarationArgument_ok one)
  · cases step

private theorem compilePartialArguments_ok {ctx : Context} {d : LCNF.Decl .impure}
    {as : Array (LCNF.Arg .impure)} {r : List Instruction × Array AbiKind}
    (ok : compilePartialArguments ctx d as = .ok r) : Only r.1 := by
  unfold compilePartialArguments at ok
  split at ok
  · cases ok
  dsimp only at ok
  obtain ⟨ks, _, ok⟩ := ok_bind ok
  rw [← Array.foldlM_toList] at ok
  refine fold_keeps (Q := fun r => Only r.1) ?_ .nil ok
  intro s a s' h step
  obtain ⟨r, one, step⟩ := ok_bind step
  cases step
  refine h.append ?_
  unfold compilePartialArgument at one
  obtain ⟨q, first, one⟩ := ok_bind one
  dsimp only at one
  split at one
  · cases one
  · cases one; exact compileDeclarationArgument_ok first

private theorem compileJump_ok {ctx : Context} {x : FVarId} {as : Array (LCNF.Arg .impure)}
    {c : List Instruction} (ok : compileJump ctx x as = .ok c) : Only c := by
  unfold compileJump at ok
  split at ok
  case h_2 => cases ok
  dsimp only at ok
  split at ok
  · cases ok
  obtain ⟨args, fold, ok⟩ := ok_bind ok
  cases ok
  refine .append (.append ?_ (.plain ?_)) (.single True.intro)
  · rw [← Array.foldlM_toList] at fold
    refine fold_keeps (Q := fun r => Only r) ?_ .nil fold
    intro s a s' h step
    obtain ⟨k, _, step⟩ := ok_bind step
    split at step
    · obtain ⟨q, one, step⟩ := ok_bind step
      cases one
      split at step
      · cases step; exact h.append (.single True.intro)
      · cases step
    · obtain ⟨q, one, step⟩ := ok_bind step
      split at step
      · obtain ⟨q', pure', step⟩ := ok_bind step
        cases pure'
        split at step
        · cases step; exact h.append (.single True.intro)
        · cases step
      · obtain ⟨q', pure', step⟩ := ok_bind step
        cases pure'
        split at step
        · cases step; exact h.append (compileArg_ok one)
        · cases step
    · obtain ⟨q, one, step⟩ := ok_bind step
      split at step
      · cases step; exact h.append (compileArg_ok one)
      · cases step
  · intro i hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; exact True.intro

/-! ### Application of a closure -/

private theorem compileFixedClosureFields_ok {y : FVarId} {d : LCNF.Decl .impure}
    {arity fixed : Nat} {ps : Array AbiKind} (real : ∀ k ∈ ps, k ≠ .reuseToken) :
    Only (compileFixedClosureFields y d arity fixed ps) := by
  unfold compileFixedClosureFields
  generalize List.range fixed = l
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    rw [List.flatMap_cons]
    refine .append ?_ ih
    unfold compileFixedClosureField
    split
    · exact .single True.intro
    · next kind ne found =>
      have notToken := real kind (Array.mem_of_getElem? found)
      refine .cons (.single True.intro) (.single ?_)
      cases kind <;> first | contradiction | exact And.intro nofun nofun
    · exact .nil

private theorem candidate_ok {x y : FVarId} {k : AbiKind} {ac : List Instruction} {ks : Array AbiKind}
    {d : LCNF.Decl .impure} {ps : Array AbiKind} {fixed : Nat}
    {r : List Instruction × List Instruction} (real : ∀ k ∈ ps, k ≠ .reuseToken) (args : Only ac)
    (ok : compileClosureCandidateAt x y k ac ks d ps fixed = some r) :
    Only r.1 ∧ Only r.2 := by
  have matcher : Only [.localGet y, .call (.runtime (.closureMatches d.name ps.size fixed))] :=
    .cons (.single True.intro) (.single True.intro)
  have fields := (compileFixedClosureFields_ok (y := y) (d := d) (arity := ps.size)
    (fixed := fixed) (ps := ps) real).append args
  unfold compileClosureCandidateAt at ok
  split at ok
  · cases ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  · split at ok
    · cases ok
    · cases ok
      exact ⟨matcher, fields.append (.cons (.single True.intro) (.single True.intro))⟩
  · obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · cases ok
    · cases ok
      exact ⟨matcher, fields.append (.cons (.single True.intro) (.single True.intro))⟩

private theorem chainFrom_ok {final : List Instruction} {l : List (List Instruction × List Instruction)}
    (last : Only final) (h : ∀ r ∈ l, Only r.1 ∧ Only r.2) :
    Only (compileClosureCandidateChainFrom final l) := by
  unfold compileClosureCandidateChainFrom
  induction l with
  | nil => exact last
  | cons r l ih =>
    exact (h r (by simp)).1.append (.ifElse (h r (by simp)).2 (ih fun q hq => h q (by simp [hq])))

private theorem fallback_ok {ctx : Context} {x y : FVarId} {k : AbiKind}
    {ac : List Instruction} {ks : Array AbiKind} (args : Only ac) :
    Only (compileClosureFallback ctx x y k ac ks) := by
  unfold compileClosureFallback
  split
  · refine .append (.append (.single True.intro) (.plain ?_)) (.cons (.single True.intro) (.single True.intro))
    intro i mem
    obtain ⟨⟨j, kind⟩, h, rfl⟩ := List.mem_map.mp mem
    dsimp only
    split
    · exact True.intro
    · exact args.mem (List.of_mem_zip h).1
  · exact .single True.intro

private theorem compileClosureDispatch_ok {ctx : Context}
    {x y : FVarId} {k : AbiKind} {ac : List Instruction} {ks : Array AbiKind}
    (args : Only ac) : Only (compileClosureDispatch ctx x y k ac ks) := by
  unfold compileClosureDispatch
  dsimp only
  refine .append (chainFrom_ok (fallback_ok args) ?_) (.single True.intro)
  intro r h
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp h
  unfold compileClosureCandidatesForTarget at h
  split at h
  · cases h
  next ps kinds =>
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
  exact candidate_ok (parameters_not_token kinds) args h

private theorem apply_ok (program : ImpureProgram) (targets : Array (LCNF.Decl .impure)) (n : Nat) :
    Only (applyFunction program targets n).body := by
  refine .append ?_ (.cons (.single True.intro) (.single True.intro))
  rw [compileClosureCandidateChain_eq]
  refine chainFrom_ok (.single True.intro) ?_
  intro c hc
  obtain ⟨target, _, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · simp at hc
  next ps kinds =>
  obtain ⟨fixed, _, atRow⟩ := List.mem_filterMap.mp hc
  unfold applyCandidateAt at atRow
  dsimp only at atRow
  obtain ⟨args, passed, atRow⟩ := Option.bind_eq_some_iff.mp atRow
  have arguments : Only args.1 := by
    refine .plain fun i hi => ?_
    rcases applyArguments_mem passed i hi with rfl | ⟨_, rfl⟩ <;> exact True.intro
  have excess (taken : Nat) : Only (applyExcess n taken) := by
    refine .append (.append (.single True.intro) (.plain ?_)) (.cons (.single True.intro) (.single True.intro))
    intro i hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    exact True.intro
  split at atRow
  · obtain ⟨row, one, atRow⟩ := Option.bind_eq_some_iff.mp atRow
    obtain ⟨matcher, body⟩ := candidate_ok (parameters_not_token kinds) arguments one
    have extended := body.append (show Only [.i32Const .tobject 0, .localSet applyResultId] from
      .cons (.single True.intro) (.single True.intro))
    split at atRow
    · cases atRow; exact ⟨matcher, extended.append (excess _)⟩
    · cases atRow; exact ⟨matcher, extended⟩
  · obtain ⟨row, one, atRow⟩ := Option.bind_eq_some_iff.mp atRow
    obtain ⟨matcher, body⟩ := candidate_ok (parameters_not_token kinds) arguments one
    split at atRow
    · cases atRow; exact ⟨matcher, body.append (excess _)⟩
    · cases atRow; exact ⟨matcher, body⟩

/-! ### Values and code -/

private theorem compileLetValue_ok {ctx : Context} {d : LCNF.LetDecl .impure}
    {g : Spec.Check.Context} {t : ImpureType} (checked : Spec.Check.letDecl g t d.value = .ok ())
    {c : List Instruction} (ok : compileLetValue ctx d = .ok c) : Only c := by
  unfold compileLetValue at ok
  obtain ⟨k, _, ok⟩ := ok_bind ok
  have one : ∀ {x : FVarId} {op : RuntimeOp} {r : Instruction × AbiKind}, getLocal ctx x = .ok r → Allowed op →
      Only [r.1, .call (.runtime op)] :=
    fun h allowed => .cons (.single (getLocal_ok h)) (.single allowed)
  split at ok
  · dsimp only at ok
    split at ok
    · cases ok
      next lit _ _ => cases lit <;> exact .single True.intro
    · cases ok
  · cases ok; exact .single True.intro
  · contradiction
  · contradiction
  · next f args value =>
    obtain ⟨r, get, ok⟩ := ok_bind ok
    obtain ⟨as, compiled, ok⟩ := ok_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact .single (getLocal_ok get)
    · next some_ =>
      cases ok
      exact compileClosureDispatch_ok (compileArgs_ok compiled)
  · dsimp only at ok
    split at ok
    · obtain ⟨as, args, ok⟩ := ok_bind ok
      cases ok; exact (compileArgs_ok args).append (.single True.intro)
    · cases ok
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get True.intro
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact one get True.intro
    · cases ok
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get True.intro
  · split at ok
    case h_2 => cases ok
    next target found =>
    dsimp only at ok
    split at ok
    · split at ok
      case h_2 => cases ok
      split at ok
      case h_2 => cases ok
      cases ok
      simp [Only, InstrsOps, InstrOps, Allowed]
    · obtain ⟨as, args, ok⟩ := ok_bind ok
      cases ok; exact (compileDeclarationArguments_ok args).append (.single True.intro)
  · split at ok
    case h_2 => cases ok
    dsimp only at ok
    split at ok
    · cases ok
    · obtain ⟨as, args, ok⟩ := ok_bind ok
      cases ok
      exact (compilePartialArguments_ok args).append (.single True.intro)
  · next _ _ value =>
    rw [value] at checked
    unfold Spec.Check.letDecl at checked
    cases Spec.Check.after_require checked
  · next _ _ _ _ value =>
    rw [value] at checked
    unfold Spec.Check.letDecl at checked
    cases Spec.Check.after_require checked
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    split at ok
    · cases ok
    · cases ok; exact one get True.intro
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get True.intro
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact one get True.intro
    · cases ok

private theorem caseTagTest_ok (mode : CaseDiscriminatorMode) (x : FVarId) (i : LCNF.CtorInfo) :
    Only (caseTagTest mode x i) := by
  unfold caseTagTest
  split <;> simp [Only, InstrsOps, InstrOps, Allowed]

private theorem chainWith_ok {f : LCNF.Code .impure → CompileM (List Instruction)}
    {mode : CaseDiscriminatorMode} {x : FVarId} {l : List (LCNF.Alt .impure)}
    {fb out : List Instruction}
    (one : ∀ i c o, .ctorAlt i c ∈ l → f c = some (.ok o) → Only o)
    (last : Only fb) (ok : compileCaseChainWithM f mode x l fb = some (.ok out)) :
    Only out := by
  induction l generalizing out with
  | nil => rw [compileCaseChainWithM.eq_def] at ok; cases ok; exact last
  | cons a l ih =>
    have ih := fun {o} => ih (out := o) fun i c o h => one i c o (List.mem_cons_of_mem _ h)
    cases a with
    | alt _ _ _ h => contradiction
    | default c => rw [compileCaseChainWithM.eq_def] at ok; exact ih ok
    | ctorAlt i c =>
      rw [compileCaseChainWithM.eq_def] at ok
      dsimp only at ok
      split at ok
      · obtain ⟨a, ha, ok⟩ := core_bind ok
        obtain ⟨b, hb, ok⟩ := core_bind ok
        cases ok
        refine (caseTagTest_ok _ _ _).append (.cons ?_ (.ifElse (one i c a (by simp) ha) (ih hb)))
        unfold caseTagEq; split <;> exact .single True.intro
      · cases ok

private theorem checked_alt {g : Spec.Check.Context} {x : FVarId} {fallback : Option Nat}
    {as : List (LCNF.Alt .impure)} (checked : Spec.Check.alternatives g x fallback as = .ok ())
    {a : LCNF.Alt .impure} (mem : a ∈ as) : ∃ g', Spec.Check.code g' a.getCode = .ok () := by
  induction as generalizing fallback with
  | nil => cases mem
  | cons b as ih =>
    cases b with
    | alt _ _ _ h => contradiction
    | ctorAlt info body =>
      obtain ⟨first, rest⟩ := alternativesCtor_parts checked
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, by rw [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt]; exact first⟩
      · exact ih rest mem
    | default body =>
      obtain ⟨first, rest⟩ := alternativesDefault_parts checked
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, by rw [Fir.LeanIR.CoreBodies.alt_getCode_default]; exact first⟩
      · exact ih rest mem

private theorem dec_one {g : Spec.Check.Context} {x : FVarId} {n : Nat}
    {b q : Bool} {o : Option Nat} {k : LCNF.Code .impure}
    (checked : Spec.Check.code g (.dec x n b q o k) = .ok ()) : n = 1 := by
  apply Classical.byContradiction
  intro ne
  rw [Spec.Check.code.eq_def] at checked
  simp only [beq_eq_false_iff_ne.mpr ne, Bool.false_and, Spec.Check.requireThat,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at checked
  repeat' split at checked
  all_goals contradiction

private theorem compileCodeCore_ok (code : LCNF.Code .impure) {ctx : Context}
    {g : Spec.Check.Context} (check : Spec.Check.code g code = .ok ())
    {c : List Instruction} (ok : compileCodeCore ctx code = some (.ok c)) : Only c := by
  rw [compileCodeCore.eq_def] at ok
  have get : ∀ {x : FVarId} {r : Instruction × AbiKind},
      liftCompileResult (getLocal ctx x) = some (.ok r) → Only [r.1] :=
    fun h => .single (getLocal_ok (lifted h))
  cases code with
  | «let» d k =>
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    obtain ⟨_, _, value, tail⟩ := codeLet_parts check
    exact .append (.append (compileLetValue_ok value (lifted hv)) (.single True.intro))
      (compileCodeCore_ok k tail hr)
  | «fun» _ _ h => contradiction
  | jp d k =>
    obtain ⟨e, he, ok⟩ := core_bind ok
    obtain ⟨b, hb, ok⟩ := core_bind ok
    cases ok
    have := fun_sizeOf d k
    obtain ⟨_, _, _, checked, _, tail⟩ := codeJp_parts check
    have body : ∃ g', Spec.Check.code g' d.value = .ok () := by
      rcases checked with ok | ⟨_, _, ok⟩ <;> exact ⟨_, ok⟩
    obtain ⟨_, valid⟩ := body
    exact .cons (.block (compileCodeCore_ok k tail he)) (compileCodeCore_ok d.value valid hb)
  | jmp x as => exact compileJump_ok (lifted ok)
  | cases cs =>
    obtain ⟨fb, hf, ok⟩ := core_bind ok
    refine chainWith_ok (fun i c o mem h => ?_) ?_ ok
    · have : sizeOf c < sizeOf (LCNF.Code.cases cs) := Nat.lt_trans (by simp_wf) (alt_sizeOf mem)
      obtain ⟨_, valid⟩ := checked_alt (codeCases_alts check) mem
      rw [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt] at valid
      exact compileCodeCore_ok c valid h
    · unfold compileCaseFallbackWithM at hf
      split at hf
      · next d found =>
        have mem := List.mem_of_find?_eq_some found
        have : sizeOf d < sizeOf (LCNF.Code.cases cs) := Nat.lt_trans (by simp_wf) (alt_sizeOf mem)
        obtain ⟨_, valid⟩ := checked_alt (codeCases_alts check) mem
        rw [Fir.LeanIR.CoreBodies.alt_getCode_default] at valid
        exact compileCodeCore_ok d valid hf
      · contradiction
      · cases hf; exact .single True.intro
      · cases hf; exact .single True.intro
  | «return» x =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok; exact .cons (get hr) (.single True.intro)
  | unreach => cases ok; exact .single True.intro
  | oset x i a k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.append (.cons (get hr) (compileArg_ok (lifted hv))) (.single True.intro))
      (compileCodeCore_ok k (codeOset_tail check) hc)
  | uset x i a k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.cons (get hv) (.single True.intro)))
      (compileCodeCore_ok k (codeUset_tail check) hc)
  | sset x i j a t k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.cons (get hv) (.single True.intro)))
      (compileCodeCore_ok k (codeSset_tail check) hc)
  | setTag x t k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.single True.intro))
      (compileCodeCore_ok k (codeSetTag_tail check) hc)
  | del x k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.single True.intro))
      (compileCodeCore_ok k (codeDel_tail check) hc)
  | inc x n b q k =>
    obtain ⟨c', hc, ok⟩ := core_bind ok
    have rest := compileCodeCore_ok k (codeInc_tail check) hc
    dsimp only at ok
    split at ok
    · cases ok; exact rest
    · obtain ⟨r, hr, ok⟩ := core_bind ok
      cases ok
      exact .append (.cons (get hr) (.single True.intro)) rest
  | dec x n b q o k =>
    obtain ⟨c', hc, ok⟩ := core_bind ok
    have rest := compileCodeCore_ok k (codeDec_tail check) hc
    dsimp only at ok
    split at ok
    · cases ok; exact rest
    · obtain ⟨r, hr, ok⟩ := core_bind ok
      cases ok
      exact .append (.cons (get hr) (.single (dec_one check))) rest
termination_by sizeOf code
decreasing_by
  all_goals subst code
  all_goals first | assumption | decreasing_tactic

private theorem lowerDecl_ok {program : ImpureProgram} {cached : Array Lean.Name}
    {candidates? : Option (Array (LCNF.Decl .impure))}
    {decl : LCNF.Decl .impure} {f : Function}
    (typed : Spec.TypedDecl .bits32 .leanC program decl)
    (ok : lowerDeclWithClosureCandidates program cached candidates? decl = .ok (some f)) :
    Only f.body := by
  obtain ⟨_, g, _, _, checked⟩ := typed
  unfold lowerDeclWithClosureCandidates at ok
  split at ok
  · cases ok
  · next code value =>
    have valid : Spec.Check.code g code = .ok () := by simpa [value] using checked
    obtain ⟨ps, _, ok⟩ := ok_bind ok
    obtain ⟨ls, _, ok⟩ := ok_bind ok
    obtain ⟨ls', _, ok⟩ := ok_bind ok
    dsimp only at ok
    obtain ⟨body, compiled, ok⟩ := ok_bind ok
    have calls := compileCodeCore_ok code (ctx := {
      program, localKinds := ps.reverse ++ ls'.reverse, cachedDeclarations := cached,
      closureCandidates? := candidates? }) valid (finishCompileResult_eq_ok_iff.mp compiled)
    split at ok
    · cases ok; exact calls
    · split at ok <;> cases ok; exact calls

/-- All the recorded operations come from checked bodies or generated apply functions. -/
theorem allowed_of_lower {p : ImpureProgram} {m : Fir.Wasm.Module}
    (typed : Spec.TypedImpureProgram .bits32 p) (ok : lower p = .ok m) :
    ∀ op ∈ m.runtimeOperations, Allowed op := by
  obtain ⟨declared, _, rows, _, _, _, rfl⟩ := lowerWithClosureTargetFilter_ok_iff.mp ok
  intro op hOp
  rcases mem_addDeclaredCacheOps_iff.mp hOp with hCol | ⟨_, _, _, _, _, _, _, rfl⟩
  · exact (collectRuntimeOps_spec (P := Allowed) (declared ++ applyFunctions p p.decls declared) (by
      intro f mem
      rcases Array.mem_append.mp mem with mem | mem
      · obtain ⟨d, inside, compiled⟩ := Fir.Compiler.Coverage.filterMapM_source_of_mem rows mem
        exact lowerDecl_ok (typed.declarations d inside) compiled
      · obtain ⟨n, rfl⟩ := mem_applyFunctions mem
        exact apply_ok ..)).1 op hCol
  · trivial

end FirTalos.Linking.CheckedRuntime
