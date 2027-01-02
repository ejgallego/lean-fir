module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedGeneralSimulationHelpers
import all Fir.Wasm.ABI
import all FirTalos.HostedEntry
import all FirTalos.HostedDirectCallContract

/-!
# No local of a checked function holds a reuse token

The checker of the source refuses `reset` and `reuse`. All other lets, and all
parameters, get a kind from their type, and no type has the kind `reuseToken`.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Lean Lean.Compiler Fir.LeanIR
open Fir.Wasm FirTalos.Correctness
open private canonicalAbiKind? from Fir.Wasm.ABI
open private bind_success from FirTalos.HostedEntry
open private check_let_tail_dc' from FirTalos.HostedDirectCallContract

/-- No row has the kind `reuseToken`. -/
def TokenFree (rows : List (FVarId × AbiKind)) : Prop := ∀ r ∈ rows, r.2 ≠ .reuseToken

theorem TokenFree.append {a b : List (FVarId × AbiKind)} (left : TokenFree a) (right : TokenFree b) :
    TokenFree (a ++ b) := fun r mem => (List.mem_append.mp mem).elim (left r) (right r)

theorem TokenFree.cons {x : FVarId} {k : AbiKind} {a : List (FVarId × AbiKind)} (head : k ≠ .reuseToken)
    (tail : TokenFree a) : TokenFree ((x, k) :: a) := fun r mem => by
  rcases List.mem_cons.mp mem with rfl | mem
  · exact head
  · exact tail r mem

private theorem ite_ne {α : Type} {c : Prop} [Decidable c] {a b t : α} (left : a ≠ t) (right : b ≠ t) :
    (if c then a else b) ≠ t := by split <;> assumption

theorem abiKind?_not_token {type : Expr} {k : AbiKind} (ok : abiKind? type = .ok (some k)) : k ≠ .reuseToken := by
  rintro rfl
  revert ok
  change abiKind? type ≠ _
  unfold abiKind?
  split
  · next k? here =>
    unfold canonicalAbiKind? at here
    split at here <;> cases here <;> exact fun e => nomatch e
  · repeat refine ite_ne (fun e => nomatch e) ?_
    exact fun e => nomatch e

theorem checkedAbiKind_not_token {type : Expr} {k : AbiKind} (ok : checkedAbiKind type = .ok k) :
    k ≠ .reuseToken := by
  unfold checkedAbiKind at ok
  split at ok
  · next k' here =>
    cases ok
    unfold Fir.Wasm.abiKind at here
    obtain ⟨o, classified, here⟩ := bind_success here
    cases o with
    | none => simp [throw, throwThe, MonadExceptOf.throw] at here
    | some k' => cases here; exact abiKind?_not_token classified
  · cases ok

theorem letValueKind_not_token {d : LCNF.LetDecl .impure} {k : AbiKind} (noReset : ∀ x n, d.value ≠ .reset x n)
    (ok : letValueKind d = .ok k) : k ≠ .reuseToken := by
  unfold letValueKind at ok
  split at ok
  · cases ok; simp
  · next value => exact (noReset _ _ value).elim
  · obtain ⟨k', declared, ok⟩ := bind_success ok
    cases ok
    have free := checkedAbiKind_not_token declared
    unfold boxResultKind
    repeat' split
    all_goals first | exact free | simp
  · exact checkedAbiKind_not_token ok

theorem effective_not_token {program : ImpureProgram} {d : LCNF.LetDecl .impure} {k : AbiKind}
    (noReset : ∀ x n, d.value ≠ .reset x n) (ok : effectiveLetValueKind program d = .ok k) : k ≠ .reuseToken := by
  unfold effectiveLetValueKind at ok
  obtain ⟨declared, raw, ok⟩ := bind_success ok
  have free := letValueKind_not_token noReset raw
  split at ok
  · split at ok
    · split at ok
      · next actual _ =>
        by_cases fits : actual.leanCompatible declared = true
        · simp only [fits, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
          subst k
          rintro rfl
          cases declared <;> first | exact free rfl | cases fits
        · simp [fits, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
      · simp [throw, throwThe, MonadExceptOf.throw] at ok
    · simp [throw, throwThe, MonadExceptOf.throw] at ok
  · cases ok; exact free

/-! ## The checker -/

theorem check_no_reset {g : Spec.Check.Context} {t : ImpureType} {v : LCNF.LetValue .impure}
    (ok : Spec.Check.letDecl g t v = .ok ()) : ∀ x n, v ≠ .reset x n := by
  rintro x n rfl
  unfold Spec.Check.letDecl at ok
  replace ok := Spec.Check.after_require ok
  simp [throw, throwThe, MonadExceptOf.throw] at ok

/-- The code after an instruction that binds nothing. -/
theorem check_rest {g : Spec.Check.Context} :
    (∀ x i y k, Spec.Check.code g (.oset x i y k) = .ok () → Spec.Check.code g k = .ok ()) ∧
    (∀ x i y k, Spec.Check.code g (.uset x i y k) = .ok () → Spec.Check.code g k = .ok ()) ∧
    (∀ x i off y e k, Spec.Check.code g (.sset x i off y e k) = .ok () → Spec.Check.code g k = .ok ()) ∧
    (∀ x tag k, Spec.Check.code g (.setTag x tag k) = .ok () → Spec.Check.code g k = .ok ()) ∧
    (∀ x n c p k, Spec.Check.code g (.inc x n c p k) = .ok () → Spec.Check.code g k = .ok ()) ∧
    (∀ x n c p o k, Spec.Check.code g (.dec x n c p o k) = .ok () → Spec.Check.code g k = .ok ()) ∧
    (∀ x k, Spec.Check.code g (.del x k) = .ok () → Spec.Check.code g k = .ok ()) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    rename_i h
    unfold Spec.Check.code at h
  · obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h; exact h
  · obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h; exact h
  · obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h
    obtain ⟨_, _, h⟩ := bind_success h; exact h
  · obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h; exact h
  · obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h; exact h
  · obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h
    split at h
    · obtain ⟨_, _, h⟩ := bind_success h; exact h
    · exact h
  · obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h; exact h

theorem check_cases {g : Spec.Check.Context} {cs : LCNF.Cases .impure}
    (ok : Spec.Check.code g (.cases cs) = .ok ()) :
    ∃ x fallback, Spec.Check.alternatives g x fallback cs.alts.toList = .ok () := by
  unfold Spec.Check.code at ok
  obtain ⟨_, _, ok⟩ := bind_success ok
  obtain ⟨_, _, ok⟩ := bind_success ok
  obtain ⟨_, _, ok⟩ := bind_success ok
  exact ⟨_, _, ok⟩

theorem check_alternatives {g : Spec.Check.Context} {x : FVarId} {fallback : Option Nat} {a : LCNF.Alt .impure}
    {rest : List (LCNF.Alt .impure)} (ok : Spec.Check.alternatives g x fallback (a :: rest) = .ok ()) :
    (∃ g', Spec.Check.code g' a.getCode = .ok ()) ∧ ∃ f, Spec.Check.alternatives g x f rest = .ok () := by
  cases a with
  | alt _ _ _ h => nomatch h
  | ctorAlt i b =>
    unfold Spec.Check.alternatives at ok
    obtain ⟨_, first, ok⟩ := bind_success ok
    exact ⟨⟨_, by rw [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt]; exact first⟩, _, ok⟩
  | default b =>
    unfold Spec.Check.alternatives at ok
    obtain ⟨_, first, ok⟩ := bind_success ok
    exact ⟨⟨_, by rw [Fir.LeanIR.CoreBodies.alt_getCode_default]; exact first⟩, _, ok⟩

/-! ## The rows of a function -/

theorem joinParams_token {decl : LCNF.FunDecl .impure} : ∀ (ps : List (LCNF.Param .impure))
    (rows : List (FVarId × AbiKind)), collectJoinParamKindInsertions decl ps = .ok rows → TokenFree rows := by
  intro ps
  induction ps with
  | nil => intro rows ok; cases ok; intro r mem; cases mem
  | cons p ps ih =>
    intro rows ok
    unfold collectJoinParamKindInsertions at ok
    obtain ⟨k, kind, ok⟩ := bind_success ok
    obtain ⟨rest, later, ok⟩ := bind_success ok
    cases ok
    refine .cons ?_ (ih rest later)
    unfold checkedJoinParamKind at kind
    obtain ⟨k', declared, kind⟩ := bind_success kind
    cases kind
    split
    · simp
    · exact checkedAbiKind_not_token declared

theorem collected_token {g : Spec.Check.Context} {code : Spec.Code} {rows : List (FVarId × AbiKind)}
    (check : Spec.Check.code g code = .ok ()) (ok : collectLocalKindInsertions code = .ok rows) : TokenFree rows := by
  revert g rows
  apply collectLocalKindInsertions.induct
    (motive1 := fun code => ∀ {g : Spec.Check.Context} {rows : List (FVarId × AbiKind)},
      Spec.Check.code g code = .ok () → collectLocalKindInsertions code = .ok rows → TokenFree rows)
    (motive2 := fun alts => ∀ {g : Spec.Check.Context} {x : FVarId} {f : Option Nat} {rows : List (FVarId × AbiKind)},
      Spec.Check.alternatives g x f alts = .ok () → collectLocalKindInsertionsAlts alts = .ok rows → TokenFree rows)
  case case1 =>
    intro d k ih g rows check ok
    obtain ⟨_, _, _, value, rest⟩ := check_let_tail_dc' check
    rw [collectLocalKindInsertions] at ok
    obtain ⟨kind, first, ok⟩ := bind_success ok
    obtain ⟨more, later, ok⟩ := bind_success ok
    cases ok
    exact .cons (letValueKind_not_token (check_no_reset value) first) (ih rest later)
  case case2 =>
    intro d k ihBody ih g rows check ok
    obtain ⟨⟨_, body⟩, ⟨_, rest⟩⟩ := check_jp_inv check
    rw [collectLocalKindInsertions] at ok
    obtain ⟨ps, first, ok⟩ := bind_success ok
    obtain ⟨inner, second, ok⟩ := bind_success ok
    obtain ⟨more, later, ok⟩ := bind_success ok
    cases ok
    exact ((joinParams_token _ _ first).append (ihBody body second)).append (ih rest later)
  case case3 =>
    intro cs ih g rows check ok
    obtain ⟨_, _, alts⟩ := check_cases check
    rw [collectLocalKindInsertions] at ok
    exact ih alts ok
  case case4 => intro _ _ _ _ ih _ _ check ok; rw [collectLocalKindInsertions] at ok; exact ih (check_rest.1 _ _ _ _ check) ok
  case case5 => intro _ _ _ _ ih _ _ check ok; rw [collectLocalKindInsertions] at ok; exact ih (check_rest.2.1 _ _ _ _ check) ok
  case case6 =>
    intro _ _ _ _ _ _ ih _ _ check ok; rw [collectLocalKindInsertions] at ok; exact ih (check_rest.2.2.1 _ _ _ _ _ _ check) ok
  case case7 => intro _ _ _ ih _ _ check ok; rw [collectLocalKindInsertions] at ok; exact ih (check_rest.2.2.2.1 _ _ _ check) ok
  case case8 =>
    intro _ _ _ _ _ ih _ _ check ok; rw [collectLocalKindInsertions] at ok; exact ih (check_rest.2.2.2.2.1 _ _ _ _ _ check) ok
  case case9 =>
    intro _ _ _ _ _ _ ih _ _ check ok; rw [collectLocalKindInsertions] at ok
    exact ih (check_rest.2.2.2.2.2.1 _ _ _ _ _ _ check) ok
  case case10 => intro _ _ ih _ _ check ok; rw [collectLocalKindInsertions] at ok; exact ih (check_rest.2.2.2.2.2.2 _ _ check) ok
  case case11 => intro _ _ _ _ _ ok; rw [collectLocalKindInsertions] at ok; cases ok; intro r mem; cases mem
  case case12 => intro _ _ _ _ ok; rw [collectLocalKindInsertions] at ok; cases ok; intro r mem; cases mem
  case case13 => intro _ _ _ _ ok; rw [collectLocalKindInsertions] at ok; cases ok; intro r mem; cases mem
  case case14 => intro _ _ _ _ _ ok; rw [collectLocalKindInsertionsAlts] at ok; cases ok; intro r mem; cases mem
  case case15 =>
    intro a alts ihHead ih g x f rows check ok
    obtain ⟨⟨_, head⟩, ⟨_, tail⟩⟩ := check_alternatives check
    rw [collectLocalKindInsertionsAlts] at ok
    obtain ⟨here, first, ok⟩ := bind_success ok
    obtain ⟨more, later, ok⟩ := bind_success ok
    cases ok
    exact (ihHead head first).append (ih tail later)

theorem updates_token {program : ImpureProgram} {g : Spec.Check.Context} {code : Spec.Code} {rows : List (FVarId × AbiKind)}
    (check : Spec.Check.code g code = .ok ()) (ok : collectEffectiveLocalKindUpdates program code = .ok rows) : TokenFree rows := by
  revert g rows
  apply collectEffectiveLocalKindUpdates.induct
    (motive1 := fun code => ∀ {g : Spec.Check.Context} {rows : List (FVarId × AbiKind)},
      Spec.Check.code g code = .ok () → collectEffectiveLocalKindUpdates program code = .ok rows → TokenFree rows)
    (motive2 := fun alts => ∀ {g : Spec.Check.Context} {x : FVarId} {f : Option Nat} {rows : List (FVarId × AbiKind)},
      Spec.Check.alternatives g x f alts = .ok () → collectEffectiveLocalKindUpdatesAlts program alts = .ok rows → TokenFree rows)
  case case1 =>
    intro d k ih g rows check ok
    obtain ⟨_, _, _, value, rest⟩ := check_let_tail_dc' check
    rw [collectEffectiveLocalKindUpdates] at ok
    obtain ⟨kind, first, ok⟩ := bind_success ok
    obtain ⟨more, later, ok⟩ := bind_success ok
    cases ok
    exact .cons (effective_not_token (check_no_reset value) first) (ih rest later)
  case case2 =>
    intro d k ihBody ih g rows check ok
    obtain ⟨⟨_, body⟩, ⟨_, rest⟩⟩ := check_jp_inv check
    rw [collectEffectiveLocalKindUpdates] at ok
    obtain ⟨inner, second, ok⟩ := bind_success ok
    obtain ⟨more, later, ok⟩ := bind_success ok
    cases ok
    exact (ihBody body second).append (ih rest later)
  case case3 =>
    intro cs ih g rows check ok
    obtain ⟨_, _, alts⟩ := check_cases check
    rw [collectEffectiveLocalKindUpdates] at ok
    exact ih alts ok
  case case4 => intro _ _ _ _ ih _ _ check ok; rw [collectEffectiveLocalKindUpdates] at ok; exact ih (check_rest.1 _ _ _ _ check) ok
  case case5 => intro _ _ _ _ ih _ _ check ok; rw [collectEffectiveLocalKindUpdates] at ok; exact ih (check_rest.2.1 _ _ _ _ check) ok
  case case6 =>
    intro _ _ _ _ _ _ ih _ _ check ok; rw [collectEffectiveLocalKindUpdates] at ok; exact ih (check_rest.2.2.1 _ _ _ _ _ _ check) ok
  case case7 => intro _ _ _ ih _ _ check ok; rw [collectEffectiveLocalKindUpdates] at ok; exact ih (check_rest.2.2.2.1 _ _ _ check) ok
  case case8 =>
    intro _ _ _ _ _ ih _ _ check ok; rw [collectEffectiveLocalKindUpdates] at ok; exact ih (check_rest.2.2.2.2.1 _ _ _ _ _ check) ok
  case case9 =>
    intro _ _ _ _ _ _ ih _ _ check ok; rw [collectEffectiveLocalKindUpdates] at ok
    exact ih (check_rest.2.2.2.2.2.1 _ _ _ _ _ _ check) ok
  case case10 => intro _ _ ih _ _ check ok; rw [collectEffectiveLocalKindUpdates] at ok; exact ih (check_rest.2.2.2.2.2.2 _ _ check) ok
  case case11 => intro _ _ _ _ _ ok; rw [collectEffectiveLocalKindUpdates] at ok; cases ok; intro r mem; cases mem
  case case12 => intro _ _ _ _ ok; rw [collectEffectiveLocalKindUpdates] at ok; cases ok; intro r mem; cases mem
  case case13 => intro _ _ _ _ ok; rw [collectEffectiveLocalKindUpdates] at ok; cases ok; intro r mem; cases mem
  case case14 => intro _ _ _ _ _ ok; rw [collectEffectiveLocalKindUpdatesAlts] at ok; cases ok; intro r mem; cases mem
  case case15 =>
    intro a alts ihHead ih g x f rows check ok
    obtain ⟨⟨_, head⟩, ⟨_, tail⟩⟩ := check_alternatives check
    rw [collectEffectiveLocalKindUpdatesAlts] at ok
    obtain ⟨here, first, ok⟩ := bind_success ok
    obtain ⟨more, later, ok⟩ := bind_success ok
    cases ok
    exact (ihHead head first).append (ih tail later)

theorem insert_token {rows : List (FVarId × AbiKind)} {x : FVarId} {k : AbiKind} (free : TokenFree rows)
    (new : k ≠ .reuseToken) : TokenFree (insertLocal rows x k) :=
  .cons new fun r mem => free r (List.mem_filter.mp mem).1

private theorem fold_token {α ε : Type} {f : LocalKinds → α → Except ε LocalKinds}
    (one : ∀ rows p rows', TokenFree rows → f rows p = .ok rows' → TokenFree rows') :
    ∀ (ps : List α) (start rows : LocalKinds), TokenFree start → ps.foldlM f start = .ok rows → TokenFree rows := by
  intro ps
  induction ps with
  | nil => intro start rows free ok; cases ok; exact free
  | cons p ps ih =>
    intro start rows free ok
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, step, ok⟩ := bind_success ok
    exact ih mid rows (one _ _ _ free step) ok

/-- **A checked function has no local with a reuse token.** -/
theorem lowered_token {program : ImpureProgram} {caches : Array Name} {candidates : Option (Array Spec.Decl)}
    {decl : Spec.Decl} {body : Spec.Code} {fn : Fir.Wasm.Function} {g : Spec.Check.Context}
    (isCode : decl.value = .code body) (check : Spec.Check.code g body = .ok ())
    (lowered : lowerDeclWithClosureCandidates program caches candidates decl = .ok (some fn)) :
    TokenFree (fn.params.toList ++ fn.locals.toList) := by
  obtain ⟨params, collected, refined, _, _, params_, collected_, refined_, _, _, _, paramsEq, _, localsEq, _⟩ :=
    Fir.Compiler.Coverage.lowerDecl_code_success_fields isCode lowered
  have freeParams : TokenFree params := by
    unfold addDeclarationParams at params_
    rw [← Array.foldlM_toList] at params_
    refine fold_token (fun rows p rows' free step => ?_) _ _ _ (fun r mem => by cases mem) params_
    obtain ⟨k, kind, step⟩ := bind_success step
    cases step
    refine insert_token free ?_
    unfold checkedDeclarationParamKind at kind
    obtain ⟨k?, classified, kind⟩ := bind_success kind
    split at kind
    · cases kind; simp
    · next k' =>
      cases kind
      split
      · simp
      · unfold checkedAbiKind? at classified
        split at classified
        · next here => cases classified; exact abiKind?_not_token here
        · cases classified
  have freeLocals : TokenFree refined := by
    unfold collectLocals at collected_
    obtain ⟨rows, raw, collected_⟩ := bind_success collected_
    cases collected_
    unfold refineNamedCallLocalKinds at refined_
    obtain ⟨updates, effective, refined_⟩ := bind_success refined_
    cases refined_
    have inserted : ∀ (rows : List (FVarId × AbiKind)) (start : LocalKinds), TokenFree rows → TokenFree start →
        TokenFree (applyLocalKindInsertions start rows) := by
      intro rows
      induction rows with
      | nil => intro start _ free; exact free
      | cons r rows ih =>
        intro start free old
        exact ih _ (fun q mem => free q (by simp [mem])) (insert_token old (free r (by simp)))
    have replaced : ∀ (updates : List (FVarId × AbiKind)) (start : LocalKinds), TokenFree updates → TokenFree start →
        TokenFree (applyEffectiveLocalKindUpdates start updates) := by
      intro updates
      induction updates with
      | nil => intro start _ free; exact free
      | cons r updates ih =>
        intro start free old
        refine ih _ (fun q mem => free q (by simp [mem])) fun q mem => ?_
        unfold replaceLocalKind at mem
        obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
        split
        · exact free r (by simp)
        · exact old p inside
    exact replaced _ _ (updates_token check effective) (inserted _ _ (collected_token check raw)
      fun r mem => by cases mem)
  rw [paramsEq, localsEq]
  exact .append (fun r mem => freeParams r (by simpa using mem)) (fun r mem => freeLocals r (by simpa using mem))

theorem find_mem : ∀ {rows : LocalKinds} {x : FVarId} {k : AbiKind}, findLocalKind? rows x = some k →
    ∃ y, (y, k) ∈ rows := by
  intro rows
  induction rows with
  | nil => intro x k found; cases found
  | cons r rows ih =>
    intro x k found
    obtain ⟨y, k'⟩ := r
    unfold findLocalKind? at found
    split at found
    · cases found; exact ⟨y, by simp⟩
    · obtain ⟨z, mem⟩ := ih found; exact ⟨z, by simp [mem]⟩

end FirTalos.HostedSteps
