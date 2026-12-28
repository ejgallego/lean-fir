import Fir.Wasm.LowerInversion

/-!
# The calls in lowered code

A call in lowered code names a declaration of the program, or the apply function
that a closure application asks for. So a program without closure applications
gets no apply functions.
-/

set_option autoImplicit false

namespace Fir.Wasm

open Lean (FVarId)
open Lean.Compiler

/-- The code applies a local value to at least one argument. -/
inductive Applies : LCNF.Code .impure → Prop where
  | site {d : LCNF.LetDecl .impure} {k : LCNF.Code .impure} {f : FVarId}
      {args : Array (LCNF.Arg .impure)} (value : d.value = .fvar f args)
      (some : args.isEmpty = false) : Applies (.let d k)
  | «let» {d k} (h : Applies k) : Applies (.let d k)
  | body {d : LCNF.FunDecl .impure} {k} (h : Applies d.value) : Applies (.jp d k)
  | jp {d k} (h : Applies k) : Applies (.jp d k)
  | arm {cs : LCNF.Cases .impure} {alt : LCNF.Alt .impure} (mem : alt ∈ cs.alts.toList)
      (h : Applies alt.getCode) : Applies (.cases cs)
  | oset {x i a k} (h : Applies k) : Applies (.oset x i a k)
  | uset {x i a k} (h : Applies k) : Applies (.uset x i a k)
  | sset {x i j a t k} (h : Applies k) : Applies (.sset x i j a t k)
  | setTag {x t k} (h : Applies k) : Applies (.setTag x t k)
  | del {x k} (h : Applies k) : Applies (.del x k)
  | inc {x n b q k} (h : Applies k) : Applies (.inc x n b q k)
  | dec {x n b q o k} (h : Applies k) : Applies (.dec x n b q o k)

mutual
def Instruction.declarationCalls : Instruction → List Lean.Name
  | .call (.declaration name) => [name]
  | .block _ body | .loop _ body => declarationCallsCode body
  | .ifElse thenBody elseBody => declarationCallsCode thenBody ++ declarationCallsCode elseBody
  | _ => []

/-- The names that the code calls directly. -/
def Instruction.declarationCallsCode : List Instruction → List Lean.Name
  | [] => []
  | i :: rest => i.declarationCalls ++ declarationCallsCode rest
end

open Instruction (declarationCallsCode)

theorem declarationCallsCode_append (a b : List Instruction) :
    declarationCallsCode (a ++ b) = declarationCallsCode a ++ declarationCallsCode b := by
  induction a with
  | nil => rfl
  | cons i a ih => simp [declarationCallsCode, ih]

/-- Every call names a declaration with the property. -/
def CallsOnly (P : Lean.Name → Prop) (code : List Instruction) : Prop :=
  ∀ n ∈ declarationCallsCode code, P n

namespace CallsOnly

variable {P : Lean.Name → Prop} {a b : List Instruction} {i : Instruction}

theorem nil : CallsOnly P [] := fun _ h => nomatch h

theorem append (ha : CallsOnly P a) (hb : CallsOnly P b) : CallsOnly P (a ++ b) := by
  intro n h
  rw [declarationCallsCode_append] at h
  exact (List.mem_append.mp h).elim (ha n) (hb n)

theorem cons (hi : CallsOnly P [i]) (hb : CallsOnly P b) : CallsOnly P (i :: b) := hi.append hb

theorem flat (h : i.declarationCalls = []) : CallsOnly P [i] := by
  intro n mem; simp [declarationCallsCode, h] at mem

theorem declaration {n : Lean.Name} (h : P n) : CallsOnly P [.call (.declaration n)] := by
  intro m mem
  simp only [declarationCallsCode, Instruction.declarationCalls, List.append_nil,
    List.mem_singleton] at mem
  exact mem ▸ h

theorem block {l : FVarId} (h : CallsOnly P a) : CallsOnly P [.block l a] := by
  intro n mem
  exact h n (by simpa [declarationCallsCode, Instruction.declarationCalls] using mem)

theorem ifElse (ha : CallsOnly P a) (hb : CallsOnly P b) : CallsOnly P [.ifElse a b] := by
  intro n mem
  have : n ∈ declarationCallsCode a ++ declarationCallsCode b := by
    simpa [declarationCallsCode, Instruction.declarationCalls] using mem
  exact (List.mem_append.mp this).elim (ha n) (hb n)

theorem plain (h : ∀ i ∈ a, i.declarationCalls = []) : CallsOnly P a := by
  induction a with
  | nil => exact .nil
  | cons i a ih => exact .cons (.flat (h i (by simp))) (ih fun j hj => h j (by simp [hj]))

end CallsOnly

variable {P : Lean.Name → Prop}

private theorem ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem fold_keeps {α β ε : Type} {f : β → α → Except ε β} {Q : β → Prop}
    (step : ∀ s a s', Q s → f s a = .ok s' → Q s')
    {l : List α} {s s' : β} (h : Q s) (ok : l.foldlM f s = .ok s') : Q s' := by
  induction l generalizing s with
  | nil => cases ok; exact h
  | cons a l ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨t, one, ok⟩ := ok_bind ok
    exact ih (step _ _ _ h one) ok

private theorem getLocal_calls {ctx : Context} {x : FVarId} {r : Instruction × AbiKind}
    (ok : getLocal ctx x = .ok r) : r.1.declarationCalls = [] := by
  unfold getLocal at ok; split at ok <;> cases ok; rfl

theorem compileArg_calls {ctx : Context} {a : LCNF.Arg .impure} {r : List Instruction × AbiKind}
    (ok : compileArg ctx a = .ok r) : CallsOnly P r.1 := by
  unfold compileArg at ok
  split at ok
  · cases ok; exact .flat rfl
  · split at ok <;> cases ok; exact .flat rfl
  · contradiction

theorem compileArgs_calls {ctx : Context} {as : Array (LCNF.Arg .impure)}
    {r : List Instruction × Array AbiKind} (ok : compileArgs ctx as = .ok r) : CallsOnly P r.1 := by
  unfold compileArgs at ok
  rw [← Array.foldlM_toList] at ok
  refine fold_keeps (Q := fun r => CallsOnly P r.1) ?_ .nil ok
  intro s a s' h step
  obtain ⟨r, one, step⟩ := ok_bind step
  cases step
  exact h.append (compileArg_calls one)

theorem compileDeclarationArgument_calls {ctx : Context} {q : LCNF.Param .impure}
    {a : LCNF.Arg .impure} {r : List Instruction × AbiKind}
    (ok : compileDeclarationArgument ctx q a = .ok r) : CallsOnly P r.1 := by
  unfold compileDeclarationArgument at ok
  obtain ⟨q, first, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  split at ok <;> cases ok
  · exact .flat rfl
  · exact compileArg_calls first

theorem compileDeclarationArguments_calls {ctx : Context} {d : LCNF.Decl .impure}
    {as : Array (LCNF.Arg .impure)} {r : List Instruction × Array AbiKind}
    (ok : compileDeclarationArguments ctx d as = .ok r) : CallsOnly P r.1 := by
  unfold compileDeclarationArguments at ok
  split at ok
  · cases ok
  dsimp only at ok
  rw [← Array.foldlM_toList] at ok
  refine fold_keeps (Q := fun r => CallsOnly P r.1) ?_ .nil ok
  intro s a s' h step
  obtain ⟨_, _, step⟩ := ok_bind step
  obtain ⟨r, one, step⟩ := ok_bind step
  split at step
  · cases step; exact h.append (compileDeclarationArgument_calls one)
  · cases step

theorem compilePartialArguments_calls {ctx : Context} {d : LCNF.Decl .impure}
    {as : Array (LCNF.Arg .impure)} {r : List Instruction × Array AbiKind}
    (ok : compilePartialArguments ctx d as = .ok r) : CallsOnly P r.1 := by
  unfold compilePartialArguments at ok
  split at ok
  · cases ok
  dsimp only at ok
  obtain ⟨ks, _, ok⟩ := ok_bind ok
  rw [← Array.foldlM_toList] at ok
  refine fold_keeps (Q := fun r => CallsOnly P r.1) ?_ .nil ok
  intro s a s' h step
  obtain ⟨r, one, step⟩ := ok_bind step
  cases step
  refine h.append ?_
  unfold compilePartialArgument at one
  obtain ⟨q, first, one⟩ := ok_bind one
  dsimp only at one
  split at one
  · cases one
  · cases one; exact compileDeclarationArgument_calls first

theorem compileJump_calls {ctx : Context} {x : FVarId} {as : Array (LCNF.Arg .impure)}
    {c : List Instruction} (ok : compileJump ctx x as = .ok c) : CallsOnly P c := by
  unfold compileJump at ok
  split at ok
  case h_2 => cases ok
  dsimp only at ok
  split at ok
  · cases ok
  obtain ⟨args, fold, ok⟩ := ok_bind ok
  cases ok
  refine .append (.append ?_ (.plain ?_)) (.flat rfl)
  · rw [← Array.foldlM_toList] at fold
    refine fold_keeps (Q := fun r => CallsOnly P r) ?_ .nil fold
    intro s a s' h step
    obtain ⟨k, _, step⟩ := ok_bind step
    split at step
    · obtain ⟨q, one, step⟩ := ok_bind step
      cases one
      split at step
      · cases step; exact h.append (.flat rfl)
      · cases step
    · obtain ⟨q, one, step⟩ := ok_bind step
      split at step
      · obtain ⟨q', pure', step⟩ := ok_bind step
        cases pure'
        split at step
        · cases step; exact h.append (.flat rfl)
        · cases step
      · obtain ⟨q', pure', step⟩ := ok_bind step
        cases pure'
        split at step
        · cases step; exact h.append (compileArg_calls one)
        · cases step
    · obtain ⟨q, one, step⟩ := ok_bind step
      split at step
      · cases step; exact h.append (compileArg_calls one)
      · cases step
  · intro i hi
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; rfl

/-! ### Application of a closure -/

theorem compileFixedClosureFields_calls {y : FVarId} {d : LCNF.Decl .impure}
    {arity fixed : Nat} {ps : Array AbiKind} :
    CallsOnly P (compileFixedClosureFields y d arity fixed ps) := by
  unfold compileFixedClosureFields
  generalize List.range fixed = l
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    rw [List.flatMap_cons]
    refine .append ?_ ih
    unfold compileFixedClosureField
    split
    · exact .flat rfl
    · exact .cons (.flat rfl) (.flat rfl)
    · exact .nil

theorem candidate_calls {x y : FVarId} {k : AbiKind} {ac : List Instruction} {ks : Array AbiKind}
    {d : LCNF.Decl .impure} {ps : Array AbiKind} {fixed : Nat}
    {r : List Instruction × List Instruction} (known : P d.name) (args : CallsOnly P ac)
    (ok : compileClosureCandidateAt x y k ac ks d ps fixed = some r) :
    CallsOnly P r.1 ∧ CallsOnly P r.2 := by
  have matcher : CallsOnly P [.localGet y, .call (.runtime (.closureMatches d.name ps.size fixed))] :=
    .cons (.flat rfl) (.flat rfl)
  have fields := (compileFixedClosureFields_calls (P := P) (y := y) (d := d) (arity := ps.size)
    (fixed := fixed) (ps := ps)).append args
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
      exact ⟨matcher, fields.append (.cons (.flat rfl) (.flat rfl))⟩
  · obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · cases ok
    · cases ok
      exact ⟨matcher, fields.append (.cons (.declaration known) (.flat rfl))⟩

theorem chainFrom_calls {final : List Instruction} {l : List (List Instruction × List Instruction)}
    (last : CallsOnly P final) (h : ∀ r ∈ l, CallsOnly P r.1 ∧ CallsOnly P r.2) :
    CallsOnly P (compileClosureCandidateChainFrom final l) := by
  unfold compileClosureCandidateChainFrom
  induction l with
  | nil => exact last
  | cons r l ih =>
    exact (h r (by simp)).1.append (.ifElse (h r (by simp)).2 (ih fun q hq => h q (by simp [hq])))

/-- The candidates for closure targets are declarations of the program. -/
def Context.TargetsKnown (ctx : Context) : Prop :=
  ∀ cs, ctx.closureCandidates? = some cs → ∀ d ∈ cs, d ∈ ctx.program.decls

theorem Context.TargetsKnown.mem {ctx : Context} (known : ctx.TargetsKnown)
    {d : LCNF.Decl .impure} (h : d ∈ ctx.closureTargets) : d ∈ ctx.program.decls := by
  unfold Context.closureTargets at h
  split at h
  · exact h
  · next cs eq => exact known cs eq d h

theorem compileClosureFallback_calls {ctx : Context} {x y : FVarId} {k : AbiKind}
    {ac : List Instruction} {ks : Array AbiKind} (args : CallsOnly P ac)
    (applied : ∀ n, P (applyName (n + 1))) :
    CallsOnly P (compileClosureFallback ctx x y k ac ks) := by
  unfold compileClosureFallback
  split
  · next needs =>
    have some_ : ks.size ≠ 0 := by
      intro zero
      have : ks.isEmpty = true := by simp [Array.isEmpty, zero]
      simp [needsApply, this] at needs
    refine .append (.append (.flat rfl) ?_) (.cons (.declaration ?_) (.flat rfl))
    · clear needs
      intro n mem
      generalize ks.toList = kinds at mem
      induction ac generalizing kinds with
      | nil => simp [declarationCallsCode] at mem
      | cons i ac ih =>
        cases kinds with
        | nil => simp [declarationCallsCode] at mem
        | cons kind kinds =>
          rw [List.zip_cons_cons, List.map_cons, declarationCallsCode] at mem
          rcases List.mem_append.mp mem with mem | mem
          · refine args n ?_
            rw [declarationCallsCode]
            refine List.mem_append_left _ ?_
            by_cases erased : (kind == AbiKind.erased) = true
            · simp [erased, Instruction.declarationCalls] at mem
            · simpa [erased] using mem
          · exact ih (fun m h => args m (by
              rw [declarationCallsCode]; exact List.mem_append_right _ h)) kinds mem
    · obtain ⟨n, eq⟩ := Nat.exists_eq_succ_of_ne_zero some_
      rw [eq]; exact applied n
  · exact .flat rfl

theorem compileClosureDispatch_calls {ctx : Context} (T : ctx.TargetsKnown)
    (decls : ∀ d ∈ ctx.program.decls, P d.name) (applied : ∀ n, P (applyName (n + 1)))
    {x y : FVarId} {k : AbiKind} {ac : List Instruction} {ks : Array AbiKind}
    (args : CallsOnly P ac) : CallsOnly P (compileClosureDispatch ctx x y k ac ks) := by
  unfold compileClosureDispatch
  dsimp only
  refine .append (chainFrom_calls (compileClosureFallback_calls args applied) ?_) (.flat rfl)
  intro r h
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp h
  unfold compileClosureCandidatesForTarget at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
  exact candidate_calls (decls d (T.mem (by simpa using hd))) args h

/-! ### Values and code -/

theorem compileLetValue_calls {ctx : Context} (T : ctx.TargetsKnown)
    (decls : ∀ d ∈ ctx.program.decls, P d.name) {d : LCNF.LetDecl .impure}
    (applied : ∀ f args, d.value = .fvar f args → args.isEmpty = false → ∀ n, P (applyName (n + 1)))
    {c : List Instruction} (ok : compileLetValue ctx d = .ok c) : CallsOnly P c := by
  unfold compileLetValue at ok
  obtain ⟨k, _, ok⟩ := ok_bind ok
  have one : ∀ {x : FVarId} {op : RuntimeOp} {r : Instruction × AbiKind}, getLocal ctx x = .ok r →
      CallsOnly P [r.1, .call (.runtime op)] :=
    fun h => .cons (.flat (getLocal_calls h)) (.flat rfl)
  have named : ∀ {n target}, ctx.program.findDecl? n = some target → P n := by
    intro n target found
    have same : target.name = n := by simpa using Array.find?_some found
    exact same ▸ decls target (Array.mem_of_find?_eq_some found)
  split at ok
  · dsimp only at ok
    split at ok
    · cases ok
      next lit _ _ => cases lit <;> exact .flat rfl
    · cases ok
  · cases ok; exact .flat rfl
  · contradiction
  · contradiction
  · next f args value =>
    obtain ⟨r, get, ok⟩ := ok_bind ok
    obtain ⟨as, compiled, ok⟩ := ok_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact .flat (getLocal_calls get)
    · next some_ =>
      cases ok
      exact compileClosureDispatch_calls T decls (applied f args value (by simpa using some_))
        (compileArgs_calls compiled)
  · dsimp only at ok
    split at ok
    · obtain ⟨as, args, ok⟩ := ok_bind ok
      cases ok; exact (compileArgs_calls args).append (.flat rfl)
    · cases ok
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact one get
    · cases ok
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get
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
      exact .cons (.flat rfl) (.cons (.ifElse .nil (.cons (.declaration (named found))
        (.plain (by simp [Instruction.declarationCalls])))) (.flat rfl))
    · obtain ⟨as, args, ok⟩ := ok_bind ok
      cases ok; exact (compileDeclarationArguments_calls args).append (.declaration (named found))
  · split at ok
    case h_2 => cases ok
    dsimp only at ok
    split at ok
    · cases ok
    · obtain ⟨as, args, ok⟩ := ok_bind ok
      cases ok
      exact (compilePartialArguments_calls args).append (.flat rfl)
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    obtain ⟨as, args, ok⟩ := ok_bind ok
    cases ok; exact .cons (.flat (getLocal_calls get)) ((compileArgs_calls args).append (.flat rfl))
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    split at ok
    · cases ok
    · cases ok; exact one get
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    cases ok; exact one get
  · obtain ⟨r, get, ok⟩ := ok_bind ok
    dsimp only at ok
    split at ok
    · cases ok; exact one get
    · cases ok

private theorem core_bind {α β : Type} {x : CompileM α} {f : α → CompileM β} {b : β}
    (h : (x >>= f) = some (.ok b)) : ∃ a, x = some (.ok a) ∧ f a = some (.ok b) := by
  cases x with
  | none => cases h
  | some r => cases r with
    | error => cases h
    | ok a => exact ⟨a, rfl, h⟩

private theorem lifted {α : Type} {r : Except CompileError α} {a : α}
    (h : liftCompileResult r = some (.ok a)) : r = .ok a := Option.some.inj h

private theorem alt_sizeOf {cs : LCNF.Cases .impure} {a : LCNF.Alt .impure}
    (h : a ∈ cs.alts.toList) : sizeOf a < sizeOf (LCNF.Code.cases cs) := by
  have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp h)
  rcases cs with ⟨n, t, x, as⟩
  simp only [LCNF.Cases.alts] at this
  simp_wf; omega

private theorem fun_sizeOf (d : LCNF.FunDecl .impure) (k : LCNF.Code .impure) :
    sizeOf d.value < sizeOf (LCNF.Code.jp d k) := by
  cases d; simp only [LCNF.FunDecl.value]; simp_wf; omega

private theorem caseTagTest_calls (mode : CaseDiscriminatorMode) (x : FVarId) (i : LCNF.CtorInfo) :
    CallsOnly P (caseTagTest mode x i) := by
  unfold caseTagTest
  split <;> exact .plain (by simp [Instruction.declarationCalls])

private theorem chainWith_calls {f : LCNF.Code .impure → CompileM (List Instruction)}
    {mode : CaseDiscriminatorMode} {x : FVarId} {l : List (LCNF.Alt .impure)}
    {fb out : List Instruction}
    (one : ∀ i c o, .ctorAlt i c ∈ l → f c = some (.ok o) → CallsOnly P o)
    (last : CallsOnly P fb) (ok : compileCaseChainWithM f mode x l fb = some (.ok out)) :
    CallsOnly P out := by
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
        refine (caseTagTest_calls _ _ _).append (.cons ?_ (.ifElse (one i c a (by simp) ha) (ih hb)))
        unfold caseTagEq; split <;> exact .flat rfl
      · cases ok

/-- A call in compiled code names a declaration, or an apply function if the
code applies a closure. -/
theorem compileCodeCore_calls (code : LCNF.Code .impure) {ctx : Context} (T : ctx.TargetsKnown)
    (decls : ∀ d ∈ ctx.program.decls, P d.name)
    (applied : Applies code → ∀ n, P (applyName (n + 1)))
    {c : List Instruction} (ok : compileCodeCore ctx code = some (.ok c)) : CallsOnly P c := by
  rw [compileCodeCore.eq_def] at ok
  have get : ∀ {x : FVarId} {r : Instruction × AbiKind},
      liftCompileResult (getLocal ctx x) = some (.ok r) → CallsOnly P [r.1] :=
    fun h => .flat (getLocal_calls (lifted h))
  cases code with
  | «let» d k =>
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    exact ((compileLetValue_calls T decls (fun _ _ value some_ => applied (.site value some_))
      (lifted hv)).append (.flat rfl)).append
        (compileCodeCore_calls k T decls (fun h => applied (.let h)) hr)
  | «fun» _ _ h => contradiction
  | jp d k =>
    obtain ⟨e, he, ok⟩ := core_bind ok
    obtain ⟨b, hb, ok⟩ := core_bind ok
    cases ok
    have := fun_sizeOf d k
    exact .cons (.block (compileCodeCore_calls k
        (ctx := { ctx with joins := (d.fvarId, d) :: ctx.joins }) T decls (fun h => applied (.jp h)) he))
      (compileCodeCore_calls d.value (ctx := { ctx with joins := (d.fvarId, d) :: ctx.joins }) T decls
        (fun h => applied (.body h)) hb)
  | jmp x as => exact compileJump_calls (lifted ok)
  | cases cs =>
    obtain ⟨fb, hf, ok⟩ := core_bind ok
    refine chainWith_calls (fun i c o mem h => ?_) ?_ ok
    · have : sizeOf c < sizeOf (LCNF.Code.cases cs) := Nat.lt_trans (by simp_wf; omega) (alt_sizeOf mem)
      exact compileCodeCore_calls c T decls (fun h => applied (.arm mem h)) h
    · unfold compileCaseFallbackWithM at hf
      split at hf
      · next d found =>
        have mem := List.mem_of_find?_eq_some found
        have : sizeOf d < sizeOf (LCNF.Code.cases cs) := Nat.lt_trans (by simp_wf) (alt_sizeOf mem)
        exact compileCodeCore_calls d T decls (fun h => applied (.arm mem h)) hf
      · contradiction
      · cases hf; exact .flat rfl
      · cases hf; exact .flat rfl
  | «return» x =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok; exact .cons (get hr) (.flat rfl)
  | unreach => cases ok; exact .flat rfl
  | oset x i a k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.append (.cons (get hr) (compileArg_calls (lifted hv))) (.flat rfl))
      (compileCodeCore_calls k T decls (fun h => applied (.oset h)) hc)
  | uset x i a k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.cons (get hv) (.flat rfl)))
      (compileCodeCore_calls k T decls (fun h => applied (.uset h)) hc)
  | sset x i j a t k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨v, hv, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.cons (get hv) (.flat rfl)))
      (compileCodeCore_calls k T decls (fun h => applied (.sset h)) hc)
  | setTag x t k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.flat rfl))
      (compileCodeCore_calls k T decls (fun h => applied (.setTag h)) hc)
  | del x k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨c', hc, ok⟩ := core_bind ok
    cases ok
    exact .append (.cons (get hr) (.flat rfl))
      (compileCodeCore_calls k T decls (fun h => applied (.del h)) hc)
  | inc x n b q k =>
    obtain ⟨c', hc, ok⟩ := core_bind ok
    have rest := compileCodeCore_calls k T decls (fun h => applied (.inc h)) hc
    dsimp only at ok
    split at ok
    · cases ok; exact rest
    · obtain ⟨r, hr, ok⟩ := core_bind ok
      cases ok
      exact .append (.cons (get hr) (.flat rfl)) rest
  | dec x n b q o k =>
    obtain ⟨c', hc, ok⟩ := core_bind ok
    have rest := compileCodeCore_calls k T decls (fun h => applied (.dec h)) hc
    dsimp only at ok
    split at ok
    · cases ok; exact rest
    · obtain ⟨r, hr, ok⟩ := core_bind ok
      cases ok
      exact .append (.cons (get hr) (.flat rfl)) rest
termination_by sizeOf code
decreasing_by
  all_goals subst code
  all_goals first | assumption | decreasing_tactic

/-- The calls in a lowered declaration. -/
theorem lowerDecl_calls {program : Fir.LeanIR.ImpureProgram} {cached : Array Lean.Name}
    {candidates? : Option (Array (LCNF.Decl .impure))}
    (known : ∀ cs, candidates? = some cs → ∀ d ∈ cs, d ∈ program.decls)
    {decl : LCNF.Decl .impure} {f : Function} (decls : ∀ d ∈ program.decls, P d.name)
    (applied : ∀ code, decl.value = .code code → Applies code → ∀ n, P (applyName (n + 1)))
    (ok : lowerDeclWithClosureCandidates program cached candidates? decl = .ok (some f)) :
    CallsOnly P f.body := by
  unfold lowerDeclWithClosureCandidates at ok
  split at ok
  · cases ok
  · next code value =>
    obtain ⟨ps, _, ok⟩ := ok_bind ok
    obtain ⟨ls, _, ok⟩ := ok_bind ok
    obtain ⟨ls', _, ok⟩ := ok_bind ok
    dsimp only at ok
    obtain ⟨body, compiled, ok⟩ := ok_bind ok
    have calls := compileCodeCore_calls (P := P) code (ctx := {
      program, localKinds := ps.reverse ++ ls'.reverse, cachedDeclarations := cached,
      closureCandidates? := candidates? }) known decls (applied code value)
      (finishCompileResult_eq_ok_iff.mp compiled)
    split at ok
    · cases ok; exact calls
    · split at ok <;> cases ok; exact calls

mutual
private theorem applyCount_called (i : Instruction) (h : i.applyCount ≠ 0) :
    applyName i.applyCount ∈ i.declarationCalls := by
  cases i <;> first
    | (simp [Instruction.applyCount] at h; done)
    | skip
  case call target =>
    cases target with
    | runtime => simp [Instruction.applyCount] at h
    | declaration name =>
      simp only [Instruction.applyCount] at h ⊢
      unfold applyArity? at h ⊢
      split at h
      · simp [Instruction.declarationCalls, applyName]
      · simp at h
  case block body | loop body =>
    simp only [Instruction.applyCount, Instruction.declarationCalls] at h ⊢
    exact applyCountCode_called body h
  case ifElse a b =>
    simp only [Instruction.applyCount, Instruction.declarationCalls, List.mem_append] at h ⊢
    rcases Nat.le_total (Instruction.applyCountCode a) (Instruction.applyCountCode b) with le | le
    · rw [Nat.max_eq_right le] at h ⊢
      exact .inr (applyCountCode_called b h)
    · rw [Nat.max_eq_left le] at h ⊢
      exact .inl (applyCountCode_called a h)
termination_by sizeOf i

private theorem applyCountCode_called (code : List Instruction)
    (h : Instruction.applyCountCode code ≠ 0) :
    applyName (Instruction.applyCountCode code) ∈ declarationCallsCode code := by
  match code with
  | [] => simp [Instruction.applyCountCode] at h
  | i :: rest =>
    simp only [Instruction.applyCountCode, declarationCallsCode, List.mem_append] at h ⊢
    rcases Nat.le_total i.applyCount (Instruction.applyCountCode rest) with le | le
    · rw [Nat.max_eq_right le] at h ⊢
      exact .inr (applyCountCode_called rest h)
    · rw [Nat.max_eq_left le] at h ⊢
      exact .inl (applyCount_called i h)
termination_by sizeOf code
end

mutual
private theorem le_applyCount (i : Instruction) {k : Nat} (h : applyName k ∈ i.declarationCalls) :
    k ≤ i.applyCount := by
  cases i <;> first
    | (simp [Instruction.declarationCalls] at h; done)
    | skip
  case call target =>
    cases target with
    | runtime => simp [Instruction.declarationCalls] at h
    | declaration name =>
      simp only [Instruction.declarationCalls, List.mem_singleton] at h
      subst h
      exact Nat.le_refl k
  case block body | loop body =>
    simp only [Instruction.applyCount, Instruction.declarationCalls] at h ⊢
    exact le_applyCountCode body h
  case ifElse a b =>
    simp only [Instruction.applyCount, Instruction.declarationCalls, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Nat.le_trans (le_applyCountCode a h) (Nat.le_max_left ..)
    · exact Nat.le_trans (le_applyCountCode b h) (Nat.le_max_right ..)
termination_by sizeOf i

theorem le_applyCountCode (code : List Instruction) {k : Nat}
    (h : applyName k ∈ declarationCallsCode code) : k ≤ Instruction.applyCountCode code := by
  match code with
  | [] => simp [declarationCallsCode] at h
  | i :: rest =>
    simp only [Instruction.applyCountCode, declarationCallsCode, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Nat.le_trans (le_applyCount i h) (Nat.le_max_left ..)
    · exact Nat.le_trans (le_applyCountCode rest h) (Nat.le_max_right ..)
termination_by sizeOf code
end

private theorem le_foldMax {functions : List Function} {n : Nat} :
    n ≤ functions.foldl (fun n f => max n (Instruction.applyCountCode f.body)) n ∧
    ∀ f ∈ functions, Instruction.applyCountCode f.body ≤
      functions.foldl (fun n f => max n (Instruction.applyCountCode f.body)) n := by
  induction functions generalizing n with
  | nil => simp
  | cons f rest ih =>
    rw [List.foldl_cons]
    obtain ⟨start, all⟩ := ih (n := max n (Instruction.applyCountCode f.body))
    refine ⟨by omega, ?_⟩
    intro g mem
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · exact all g mem

/-- An apply function that a declared function calls is generated. -/
theorem applyFunction_of_called {program : Fir.LeanIR.ImpureProgram}
    {targets : Array (LCNF.Decl .impure)} {declared : Array Function} {f : Function}
    (member : f ∈ declared) {k : Nat} (positive : 0 < k)
    (called : applyName k ∈ declarationCallsCode f.body) :
    applyFunction program targets k ∈ applyFunctions program targets declared := by
  have bound := Nat.le_trans (le_applyCountCode f.body called)
    ((le_foldMax (n := 0)).2 f (Array.mem_toList_iff.mpr member))
  rw [Array.foldl_toList] at bound
  refine Array.mem_map.mpr ⟨k - 1, Array.mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel positive]

private theorem foldMax_mem {functions : List Function} {n : Nat}
    (h : functions.foldl (fun n f => max n (Instruction.applyCountCode f.body)) n ≠ n) :
    ∃ f ∈ functions, Instruction.applyCountCode f.body =
      functions.foldl (fun n f => max n (Instruction.applyCountCode f.body)) n := by
  induction functions generalizing n with
  | nil => exact absurd rfl h
  | cons f rest ih =>
    rw [List.foldl_cons] at h ⊢
    by_cases same : rest.foldl (fun n f => max n (Instruction.applyCountCode f.body))
        (max n (Instruction.applyCountCode f.body)) = max n (Instruction.applyCountCode f.body)
    · rw [same] at h ⊢
      exact ⟨f, by simp, by omega⟩
    · obtain ⟨g, mem, eq⟩ := ih same
      exact ⟨g, by simp [mem], eq⟩

/-- No declaration of the program applies a closure. -/
def ApplicationFree (program : Fir.LeanIR.ImpureProgram) : Prop :=
  ∀ d ∈ program.decls, ∀ code, d.value = .code code → ¬ Applies code

/-- A program without closure applications gets no apply functions. -/
theorem applyFunctions_empty_of_lower {program : Fir.LeanIR.ImpureProgram} {module : Module}
    (free : ApplicationFree program)
    (lowered : lower program = .ok module) :
    program.decls.filterMapM (lowerDeclWithClosureCandidates program
      (cachedDeclarationNames program) none) = .ok module.functions := by
  obtain ⟨declared, externals, rows, _, fresh, _, rfl⟩ :=
    lowerWithClosureTargetFilter_ok_iff.mp lowered
  replace fresh := applyFunctions_fresh (targets := program.decls) (functions := declared) fresh
  change program.decls.filterMapM (lowerDeclWithClosureCandidates program
      (cachedDeclarationNames program) none) =
    .ok (declared ++ applyFunctions program program.decls declared)
  suffices applyFunctions program program.decls declared = #[] by
    rw [this, Array.append_empty]; exact rows
  let count := declared.foldl (init := 0) fun n f => max n (Instruction.applyCountCode f.body)
  have shape : applyFunctions program program.decls declared =
    (Array.range count).map fun i => applyFunction program program.decls (i + 1) := rfl
  by_cases zero : count = 0
  · rw [shape, zero]; simp
  · exfalso
    have fold : declared.toList.foldl (fun n f => max n (Instruction.applyCountCode f.body)) 0 = count := by
      rw [Array.foldl_toList]
    obtain ⟨f, mem, eq⟩ := foldMax_mem (functions := declared.toList) (n := 0) (by rw [fold]; exact zero)
    rw [fold] at eq
    have called := applyCountCode_called f.body (by rw [eq]; exact zero)
    rw [eq] at called
    have rowsList := congrArg (Functor.map Array.toList) rows
    rw [Array.toList_filterMapM] at rowsList
    have source : ∃ d ∈ program.decls, lowerDeclWithClosureCandidates program
        (cachedDeclarationNames program) none d = .ok (some f) := by
      have go : ∀ (l : List (LCNF.Decl .impure)) (out : List Function),
          l.filterMapM (lowerDeclWithClosureCandidates program (cachedDeclarationNames program) none) =
            .ok out → f ∈ out → ∃ d ∈ l, lowerDeclWithClosureCandidates program
              (cachedDeclarationNames program) none d = .ok (some f) := by
        intro l
        induction l with
        | nil => intro out ok h; cases ok; cases h
        | cons d l ih =>
          intro out ok h
          rw [List.filterMapM_cons] at ok
          obtain ⟨r, one, ok⟩ := ok_bind ok
          cases r with
          | none =>
            obtain ⟨d', m, e⟩ := ih out ok h
            exact ⟨d', by simp [m], e⟩
          | some g =>
            obtain ⟨tail, two, ok⟩ := ok_bind ok
            cases ok
            rcases List.mem_cons.mp h with rfl | h
            · exact ⟨d, by simp, one⟩
            · obtain ⟨d', m, e⟩ := ih tail two h
              exact ⟨d', by simp [m], e⟩
      obtain ⟨d, m, e⟩ := go _ _ rowsList mem
      exact ⟨d, Array.mem_toList_iff.mp m, e⟩
    obtain ⟨d, dmem, row⟩ := source
    obtain ⟨d', dmem', same⟩ := lowerDecl_calls (P := fun n => ∃ d ∈ program.decls, d.name = n)
      (candidates? := none) (fun _ h => by cases h) (fun d h => ⟨d, h, rfl⟩)
      (fun code value h => absurd h (free d dmem code value)) row _ called
    have generated : applyFunction program program.decls count ∈
        applyFunctions program program.decls declared := by
      rw [shape]
      refine Array.mem_map.mpr ⟨count - 1, by simp; omega, ?_⟩
      rw [Nat.sub_add_cancel (by omega)]
    have none_ := Array.find?_eq_none.mp (fresh _ generated) d' dmem'
    simp [applyFunction, same] at none_

/-- A test for `Applies` that the kernel can evaluate. `fuel` bounds the depth of the code. -/
def appliesNothing : Nat → LCNF.Code .impure → Bool
  | 0, _ => false
  | n + 1, .let d k =>
    (match d.value with | .fvar _ args => args.isEmpty | _ => true) && appliesNothing n k
  | n + 1, .jp d k => appliesNothing n d.value && appliesNothing n k
  | n + 1, .cases cs => cs.alts.toList.all fun alt => appliesNothing n alt.getCode
  | n + 1, .oset _ _ _ k | n + 1, .uset _ _ _ k | n + 1, .sset _ _ _ _ _ k
  | n + 1, .setTag _ _ k | n + 1, .del _ k | n + 1, .inc _ _ _ _ k
  | n + 1, .dec _ _ _ _ _ k => appliesNothing n k
  | _ + 1, .fun _ _ h => nomatch h
  | _ + 1, .jmp .. | _ + 1, .return _ | _ + 1, .unreach _ => true

theorem not_applies_of_appliesNothing {n : Nat} {code : LCNF.Code .impure}
    (h : appliesNothing n code = true) : ¬ Applies code := by
  intro applies
  induction applies generalizing n with
  | site value some =>
    cases n with
    | zero => cases h
    | succ n => simp [appliesNothing, value, some] at h
  | arm mem _ ih =>
    cases n with
    | zero => cases h
    | succ n =>
      simp only [appliesNothing, List.all_eq_true] at h
      exact ih (h _ mem)
  | «let» _ ih | jp _ ih =>
    cases n with
    | zero => cases h
    | succ n =>
      simp only [appliesNothing, Bool.and_eq_true] at h
      exact ih h.2
  | body _ ih =>
    cases n with
    | zero => cases h
    | succ n =>
      simp only [appliesNothing, Bool.and_eq_true] at h
      exact ih h.1
  | oset _ ih | uset _ ih | sset _ ih | setTag _ ih | del _ ih | inc _ ih | dec _ ih =>
    cases n with
    | zero => cases h
    | succ n => exact ih (by simpa only [appliesNothing] using h)

def applicationFree (fuel : Nat) (program : Fir.LeanIR.ImpureProgram) : Bool :=
  program.decls.toList.all fun d => match d.value with
    | .code code => appliesNothing fuel code
    | .extern _ => true

theorem ApplicationFree.of_check {program : Fir.LeanIR.ImpureProgram} (fuel : Nat)
    (h : applicationFree fuel program = true) : ApplicationFree program := by
  intro d mem code value
  have one := List.all_eq_true.mp h d (Array.mem_toList_iff.mpr mem)
  simp only [value] at one
  exact not_applies_of_appliesNothing one

/-! ### The calls of an apply function -/

/-- The arguments that an apply function passes are its parameters and the word
0 for an erased one. -/
theorem applyArguments_mem {expected : Array AbiKind}
    {r : List Instruction × Array AbiKind} (ok : applyArguments expected = some r) :
    ∀ i ∈ r.1, i = .i32Const .erased 0 ∨ ∃ n, i = .localGet (applyArgId n) := by
  unfold applyArguments at ok
  obtain ⟨args, mapped, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  intro i found
  obtain ⟨a, mem, rfl⟩ := List.mem_map.mp found
  clear found ok
  generalize expected.toList.zipIdx = l at mapped
  induction l generalizing args with
  | nil => simp only [List.mapM_nil] at mapped; cases mapped; cases mem
  | cons x l ih =>
    rw [List.mapM_cons] at mapped
    obtain ⟨b, one, mapped⟩ := Option.bind_eq_some_iff.mp mapped
    obtain ⟨tail, rest, mapped⟩ := Option.bind_eq_some_iff.mp mapped
    cases mapped
    rcases List.mem_cons.mp mem with rfl | mem
    · dsimp only [applyArgument] at one
      by_cases erased : (x.1 == AbiKind.erased) = true
      · rw [if_pos erased] at one; cases one; exact .inl rfl
      · rw [if_neg erased] at one
        by_cases object : x.1.isObjectLike = true
        · rw [if_pos object] at one; cases one; exact .inr ⟨_, rfl⟩
        · rw [if_neg object] at one; cases one
    · exact ih tail mem rest

private theorem applyArguments_calls {expected : Array AbiKind}
    {r : List Instruction × Array AbiKind} (ok : applyArguments expected = some r) :
    CallsOnly P r.1 :=
  .plain fun i mem => by
    rcases applyArguments_mem ok i mem with rfl | ⟨_, rfl⟩ <;> rfl

/-- A row of an apply function calls its target, and an apply function for
fewer arguments. -/
theorem applyCandidateAt_calls {n fixed : Nat} {target : LCNF.Decl .impure} {ps : Array AbiKind}
    {r : List Instruction × List Instruction} (known : P target.name)
    (fewer : ∀ k, 0 < k → k < n → P (applyName k))
    (ok : applyCandidateAt n target ps fixed = some r) : CallsOnly P r.1 ∧ CallsOnly P r.2 := by
  unfold applyCandidateAt at ok
  dsimp only at ok
  obtain ⟨args, passed, ok⟩ := Option.bind_eq_some_iff.mp ok
  have code := applyArguments_calls (P := P) passed
  have excess : ∀ {d c k a ks row}, compileClosureCandidateAt d c k a ks target ps fixed = some row →
      min n (ps.size - fixed) < n → CallsOnly P (applyExcess n (min n (ps.size - fixed))) := by
    intro d c k a ks row one more
    have small : ¬ (fixed ≥ ps.size) := by
      intro large
      unfold compileClosureCandidateAt at one
      simp [large] at one
    exact .append (.append (.flat rfl) (.plain (by
      intro i mem; obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem; rfl)))
      (.cons (.declaration (fewer _ (by omega) (by omega))) (.flat rfl))
  split at ok
  · obtain ⟨row, one, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨matcher, body⟩ := candidate_calls known code one
    have body := body.append (.cons (.flat rfl) (.flat rfl) :
      CallsOnly P [.i32Const .tobject 0, .localSet applyResultId])
    split at ok
    · next more => cases ok; exact ⟨matcher, body.append (excess one more)⟩
    · cases ok; exact ⟨matcher, body⟩
  · obtain ⟨row, one, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨matcher, body⟩ := candidate_calls known code one
    split at ok
    · next more => cases ok; exact ⟨matcher, body.append (excess one more)⟩
    · cases ok; exact ⟨matcher, body⟩

theorem applyFunction_calls {program : Fir.LeanIR.ImpureProgram}
    {targets : Array (LCNF.Decl .impure)} {n : Nat} (known : ∀ d ∈ targets, P d.name)
    (fewer : ∀ k, 0 < k → k < n → P (applyName k)) :
    CallsOnly P (applyFunction program targets n).body := by
  refine .append ?_ (.cons (.flat rfl) (.flat rfl))
  rw [compileClosureCandidateChain_eq]
  refine chainFrom_calls (.flat rfl) ?_
  intro r mem
  obtain ⟨d, hd, mem⟩ := List.mem_flatMap.mp mem
  split at mem
  · cases mem
  · obtain ⟨_, _, row⟩ := List.mem_filterMap.mp mem
    exact applyCandidateAt_calls (known d (by simpa using hd)) fewer row

end Fir.Wasm
