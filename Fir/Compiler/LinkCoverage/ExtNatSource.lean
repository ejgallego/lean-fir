import Fir.Compiler.LinkCoverage.ExtNatRefinement

/-!
# Scalar case tests through lowering and linking

The validator checks i32Eq more strictly than ordinary calls. Prove that
lowering emits this operation only as part of a scalar UInt8 test. The
argument concerns every successfully lowered declaration, including join
points, partial applications and closure dispatch.
-/

namespace Fir.Compiler.LinkCoverageGeneral

open Lean Lean.Compiler
open Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage
open Internal

namespace NumericRefinement

/-- The non-control parts of lowering introduce no strict comparisons. -/
def noEq : Instruction → Bool
  | .i32Eq => false
  | .block _ b | .loop _ b => b.all noEq
  | .ifElse t e => t.all noEq && e.all noEq
  | _ => true
termination_by i => sizeOf i
decreasing_by
  all_goals
    have h := List.sizeOf_lt_of_mem ‹_›
    simp only [Instruction.block.sizeOf_spec, Instruction.loop.sizeOf_spec, Instruction.ifElse.sizeOf_spec] at *
    omega

theorem guarded_of_noEq {xs : List Instruction} (h : xs.all noEq = true) : Guarded xs := by
  induction sz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ n ih =>
    subst sz
    cases xs with
    | nil => exact .nil
    | cons i xs =>
      rw [List.all_cons, Bool.and_eq_true] at h
      have tail := ih (sizeOf xs) (by simp +arith) h.2 rfl
      have ok := h.1
      cases i with
      | i32Eq => simp [noEq] at ok
      | block _ b =>
        rw [noEq] at ok
        exact .block (ih _ (by simp +arith) ok rfl) tail
      | loop _ b =>
        rw [noEq] at ok
        exact .loop (ih _ (by simp +arith) ok rfl) tail
      | ifElse t e =>
        rw [noEq, Bool.and_eq_true] at ok
        exact .branch (ih _ (by simp +arith) ok.1 rfl) (ih _ (by simp +arith) ok.2 rfl) tail
      | _ => exact .cons trivial tail

private theorem foldPreserves {α β ε : Type} (p : β → Prop) (xs : Array α)
    (step : β → α → Except ε β) (start stop : β)
    (init : p start)
    (next : ∀ a x b, p a → step a x = .ok b → p b)
    (ok : xs.foldlM step start = .ok stop) : p stop := by
  rw [← Array.foldlM_toList] at ok
  generalize xs.toList = items at ok
  induction items generalizing start with
  | nil => cases ok; exact init
  | cons x rest ih =>
    rw [List.foldlM_cons] at ok
    cases hx : step start x with
    | error _ => simp [hx, Bind.bind, Except.bind] at ok
    | ok b => rw [hx] at ok; exact ih b (next start x b init hx) ok


private theorem success {α β ε : Type} {x : Except ε α} {next : α → Except ε β} {b : β}
    (h : x >>= next = .ok b) : ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem arg (ctx : Fir.Wasm.Context) (a : LCNF.Arg .impure)
    {p : List Instruction × AbiKind} (h : compileArg ctx a = .ok p) : p.1.all noEq = true := by
  cases a with
  | type _ h => nomatch h
  | erased => cases h; simp [noEq]
  | fvar v =>
    simp only [compileArg] at h
    split at h
    · cases h; simp [noEq]
    · cases h

private theorem declArg (ctx : Fir.Wasm.Context) (prm : LCNF.Param .impure) (a : LCNF.Arg .impure)
    {p : List Instruction × AbiKind} (h : compileDeclarationArgument ctx prm a = .ok p) :
    p.1.all noEq = true := by
  unfold compileDeclarationArgument at h
  obtain ⟨⟨xs,k⟩, hx, h⟩ := success h
  obtain ⟨r, _, h⟩ := success h
  cases r <;> cases h
  · simp [noEq]
  · exact arg ctx a hx

private theorem partialArg (ctx : Fir.Wasm.Context) (prm : LCNF.Param .impure) (k : AbiKind)
    (a : LCNF.Arg .impure) {p : List Instruction × AbiKind}
    (h : compilePartialArgument ctx prm k a = .ok p) : p.1.all noEq = true := by
  unfold compilePartialArgument at h
  obtain ⟨⟨xs,t⟩, hx, h⟩ := success h
  dsimp only at h
  split at h
  · cases h
  · cases h; exact declArg ctx prm a hx

private def emitted (p : List Instruction × Array AbiKind) : Prop := p.1.all noEq = true

private theorem args (ctx : Fir.Wasm.Context) (as : Array (LCNF.Arg .impure))
    {p : List Instruction × Array AbiKind} (h : compileArgs ctx as = .ok p) : p.1.all noEq = true := by
  unfold compileArgs at h
  refine foldPreserves emitted _ _ _ _ (by rfl) ?_ h
  rintro ⟨xs,ks⟩ a out ok step
  obtain ⟨⟨ys,k⟩, hy, step⟩ := success step
  cases step
  exact List.all_append.trans (Bool.and_eq_true_iff.mpr ⟨ok, arg ctx a hy⟩)

private theorem declArgs (ctx : Fir.Wasm.Context) (d : LCNF.Decl .impure)
    (as : Array (LCNF.Arg .impure)) {p : List Instruction × Array AbiKind}
    (h : compileDeclarationArguments ctx d as = .ok p) : p.1.all noEq = true := by
  unfold compileDeclarationArguments at h
  split at h
  · cases h
  refine foldPreserves emitted _ _ _ _ (by rfl) ?_ h
  rintro ⟨xs,ks⟩ a out ok step
  obtain ⟨k, _, step⟩ := success step
  obtain ⟨⟨ys,t⟩, hy, step⟩ := success step
  dsimp only at step
  split at step
  · cases step
    exact List.all_append.trans (Bool.and_eq_true_iff.mpr ⟨ok, declArg ctx _ _ hy⟩)
  · cases step

private theorem partialArgs (ctx : Fir.Wasm.Context) (d : LCNF.Decl .impure)
    (as : Array (LCNF.Arg .impure)) {p : List Instruction × Array AbiKind}
    (h : compilePartialArguments ctx d as = .ok p) : p.1.all noEq = true := by
  unfold compilePartialArguments at h
  split at h
  · cases h
  obtain ⟨ks, _, h⟩ := success h
  refine foldPreserves emitted _ _ _ _ (by rfl) ?_ h
  rintro ⟨xs,ks⟩ a out ok step
  obtain ⟨⟨ys,t⟩, hy, step⟩ := success step
  cases step
  exact List.all_append.trans (Bool.and_eq_true_iff.mpr ⟨ok, partialArg ctx _ _ _ hy⟩)

/- Closure dispatch and apply helpers use the ordinary ABI operations. -/
private theorem noEq_append (xs ys : List Instruction) :
    xs.all noEq = true → ys.all noEq = true →
    (xs ++ ys).all noEq = true := by
  intro hx hy; simp [List.all_append, hx, hy]

private theorem noEq_compileClosureCandidateChainFrom (final : List Instruction)
    (cands : List (List Instruction × List Instruction))
    (hF : final.all noEq = true)
    (hC : ∀ p ∈ cands, p.1.all noEq = true ∧ p.2.all noEq = true) :
    (Fir.Wasm.compileClosureCandidateChainFrom final cands).all noEq = true := by
  induction cands with
  | nil => exact hF
  | cons p rest ih =>
      unfold Fir.Wasm.compileClosureCandidateChainFrom
      rw [List.foldr_cons]
      have hP := hC p List.mem_cons_self
      have hR := ih (fun q hq => hC q (List.mem_cons_of_mem _ hq))
      unfold Fir.Wasm.compileClosureCandidateChainFrom at hR
      exact noEq_append _ _ hP.1 (by simp [noEq, hP.2, hR])

private theorem noEq_compileFixedClosureFields (closureId : FVarId)
    (target : LCNF.Decl .impure) (arity fixed : Nat) (paramKinds : Array AbiKind) :
    (Fir.Wasm.compileFixedClosureFields closureId target arity fixed paramKinds).all noEq = true := by
  unfold Fir.Wasm.compileFixedClosureFields
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_flatMap] at hi
  obtain ⟨k, _, hk⟩ := hi
  unfold Fir.Wasm.compileFixedClosureField at hk
  cases hK : paramKinds[k]? with
  | none => rw [hK] at hk; cases hk
  | some kd =>
      rw [hK] at hk
      cases kd <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
        first | (subst hk; simp [noEq]) | (rcases hk with rfl | rfl <;> simp [noEq])

private theorem noEq_compileClosureCandidateAt
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argCode : List Instruction) (argKinds : Array AbiKind)
    (target : LCNF.Decl .impure) (paramKinds : Array AbiKind) (fixed : Nat)
    (hArg : argCode.all noEq = true)
    (p : List Instruction × List Instruction)
    (h : Fir.Wasm.compileClosureCandidateAt declId closureId resultKind argCode argKinds
      target paramKinds fixed = some p) :
    p.1.all noEq = true ∧ p.2.all noEq = true := by
  unfold Fir.Wasm.compileClosureCandidateAt at h
  dsimp only at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · split at h; · cases h
    injection h with hEq; subst hEq
    refine ⟨by simp [noEq], noEq_append _ _ (noEq_append _ _
      (noEq_compileFixedClosureFields _ _ _ _ _) hArg) (by simp [noEq])⟩
  · cases hRes : Fir.Wasm.effectiveDeclarationResultKind? target with
    | none => rw [hRes] at h; cases h
    | some rk =>
        rw [hRes] at h; simp only [Bind.bind, Option.bind] at h
        split at h; · cases h
        injection h with hEq; subst hEq
        refine ⟨by simp [noEq], noEq_append _ _ (noEq_append _ _
          (noEq_compileFixedClosureFields _ _ _ _ _) hArg) (by simp [noEq])⟩

private theorem noEq_compileClosureDispatch
    (ctx : Fir.Wasm.Context) (declId closureId : FVarId) (resultKind : AbiKind)
    (argCode : List Instruction) (argKinds : Array AbiKind)
    (hArg : argCode.all noEq = true) :
    (Fir.Wasm.compileClosureDispatch ctx declId closureId resultKind argCode argKinds).all noEq = true := by
  unfold Fir.Wasm.compileClosureDispatch
  apply noEq_append _ _ _ (by simp [noEq])
  apply noEq_compileClosureCandidateChainFrom
  · unfold Fir.Wasm.compileClosureFallback
    split
    · apply noEq_append _ _ (noEq_append _ _ (by simp [noEq]) ?_) (by simp [noEq])
      rw [List.all_eq_true]; intro i hi
      rw [List.mem_map] at hi; obtain ⟨⟨inst, k⟩, hMem, rfl⟩ := hi
      dsimp only; split
      · simp [noEq]
      · exact List.all_eq_true.mp hArg inst (List.of_mem_zip hMem).1
    · simp [noEq]
  · intro p hp
    rw [List.mem_flatMap] at hp; obtain ⟨target, _, hT⟩ := hp
    unfold Fir.Wasm.compileClosureCandidatesForTarget at hT
    cases hPK : Fir.Wasm.declarationParameterKinds? ctx.program target with
    | none => rw [hPK] at hT; cases hT
    | some pks =>
        rw [hPK] at hT; dsimp only at hT
        split at hT; · cases hT
        rw [List.mem_filterMap] at hT; obtain ⟨fixed, _, hAt⟩ := hT
        exact noEq_compileClosureCandidateAt _ _ _ _ _ _ _ _ hArg p hAt

private theorem noEq_applyFunction (program : Fir.LeanIR.ImpureProgram)
    (targets : Array (LCNF.Decl .impure)) (n : Nat) :
    (Fir.Wasm.applyFunction program targets n).body.all noEq = true := by
  unfold Fir.Wasm.applyFunction
  dsimp only
  apply noEq_append _ _ _ (by simp [noEq])
  rw [Fir.Wasm.compileClosureCandidateChain_eq]
  apply noEq_compileClosureCandidateChainFrom _ _ (by simp [noEq])
  intro p hp
  unfold Fir.Wasm.applyCandidates at hp
  rw [List.mem_flatMap] at hp; obtain ⟨target, _, hT⟩ := hp
  cases hPK : Fir.Wasm.declarationParameterKinds? program target with
  | none => rw [hPK] at hT; cases hT
  | some pks =>
      rw [hPK] at hT; dsimp only at hT
      rw [List.mem_filterMap] at hT; obtain ⟨fixed, _, hAt⟩ := hT
      unfold Fir.Wasm.applyCandidateAt at hAt
      dsimp only at hAt
      cases hArgs : Fir.Wasm.applyArguments (pks.extract fixed (fixed + min n (pks.size - fixed))) with
      | none => rw [hArgs] at hAt; cases hAt
      | some ak =>
          rw [hArgs] at hAt; simp only [Bind.bind, Option.bind] at hAt
          have hArgNG : ak.1.all noEq = true := by
            unfold Fir.Wasm.applyArguments at hArgs
            cases hM : ((pks.extract fixed (fixed + min n (pks.size - fixed))).toList.zipIdx.mapM
                fun (kind, i) => Fir.Wasm.applyArgument kind i) with
            | none => rw [hM] at hArgs; cases hArgs
            | some pairs =>
                rw [hM] at hArgs; simp only [Bind.bind, Option.bind, pure, Option.some.injEq] at hArgs
                rw [← hArgs]; dsimp only
                rw [List.all_eq_true]; intro inst hi
                rw [List.mem_map] at hi; obtain ⟨q, hq, rfl⟩ := hi
                have hMemP : ∀ (xs : List (AbiKind × Nat)) (ys : List (Instruction × AbiKind)),
                    xs.mapM (fun (kind, i) => Fir.Wasm.applyArgument kind i) = some ys →
                    ∀ r ∈ ys, noEq r.1 = true := by
                  intro xs; induction xs with
                  | nil => intro ys hY; simp [pure] at hY; subst hY; intro _ h; cases h
                  | cons hd tl ih =>
                      intro ys hY; simp only [List.mapM_cons, Bind.bind, Option.bind, pure] at hY
                      cases h1 : Fir.Wasm.applyArgument hd.1 hd.2 with
                      | none => rw [h1] at hY; cases hY
                      | some v1 =>
                          rw [h1] at hY
                          cases h2 : tl.mapM (fun (kind, i) => Fir.Wasm.applyArgument kind i) with
                          | none => rw [h2] at hY; cases hY
                          | some v2 =>
                              rw [h2] at hY; injection hY with hEq; subst hEq
                              intro r hr; rcases List.mem_cons.mp hr with rfl | hr'
                              · unfold Fir.Wasm.applyArgument at h1
                                split at h1; · injection h1 with hE; rw [← hE]; simp [noEq]
                                split at h1; · injection h1 with hE; rw [← hE]; simp [noEq]
                                cases h1
                              · exact ih v2 h2 r hr'
                exact hMemP _ pairs hM q hq
          have hExcessNG : ∀ k, (Fir.Wasm.applyExcess n k).all noEq = true := by
            intro k; unfold Fir.Wasm.applyExcess
            apply noEq_append _ _ (noEq_append _ _ (by simp [noEq]) ?_) (by simp [noEq])
            rw [List.all_eq_true]; intro i hi; rw [List.mem_map] at hi; obtain ⟨_, _, rfl⟩ := hi; simp [noEq]
          split at hAt
          · cases hC : Fir.Wasm.compileClosureCandidateAt Fir.Wasm.applyErasedId Fir.Wasm.applyClosureId .erased
                ak.1 ak.2 target pks fixed with
            | none => rw [hC] at hAt; cases hAt
            | some q =>
                rw [hC] at hAt; dsimp only at hAt
                have hQ := noEq_compileClosureCandidateAt _ _ _ _ _ _ _ _ hArgNG q hC
                split at hAt <;> (injection hAt with hEq; rw [← hEq])
                · exact ⟨hQ.1, noEq_append _ _ (noEq_append _ _ hQ.2 (by simp [noEq])) (hExcessNG _)⟩
                · exact ⟨hQ.1, noEq_append _ _ hQ.2 (by simp [noEq])⟩
          · cases hC : Fir.Wasm.compileClosureCandidateAt Fir.Wasm.applyResultId Fir.Wasm.applyClosureId .tobject
                ak.1 ak.2 target pks fixed with
            | none => rw [hC] at hAt; cases hAt
            | some q =>
                rw [hC] at hAt; dsimp only at hAt
                have hQ := noEq_compileClosureCandidateAt _ _ _ _ _ _ _ _ hArgNG q hC
                split at hAt <;> (injection hAt with hEq; rw [← hEq])
                · exact ⟨hQ.1, noEq_append _ _ hQ.2 (hExcessNG _)⟩
                · exact hQ

private theorem noEq_letValue (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure)
    (instrs : List Instruction) (h : Fir.Wasm.compileLetValue ctx decl = .ok instrs) :
    instrs.all noEq = true := by
  have get : ∀ id inst k, Fir.Wasm.getLocal ctx id = .ok (inst, k) → noEq inst = true := by
    intro id inst k hG; unfold Fir.Wasm.getLocal at hG
    cases hF : findLocalKind? ctx.localKinds id <;> rw [hF] at hG
    · cases hG
    · injection hG with hP; obtain ⟨rfl, _⟩ := Prod.mk.inj hP; simp [noEq]
  unfold Fir.Wasm.compileLetValue at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hLV : Fir.Wasm.letValueKind decl with
  | error _ => rw [hLV] at h; cases h
  | ok rk =>
      rw [hLV] at h; dsimp only at h
      cases hVal : decl.value with
      | lit l =>
          rw [hVal] at h; dsimp only at h; split at h
          · injection h with hEq; rw [← hEq]
            cases l <;> simp [Fir.Wasm.compileLiteral, noEq]
          · cases h
      | erased =>
          rw [hVal] at h; dsimp only at h; injection h with hEq; rw [← hEq]
          simp [noEq]
      | proj _ _ _ imp => nomatch imp
      | const _ _ _ imp => nomatch imp
      | fvar id args =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; dsimp only at h
              cases hA : Fir.Wasm.compileArgs ctx args with
              | error _ => rw [hA] at h; cases h
              | ok q =>
                  rw [hA] at h; dsimp only at h; split at h
                  · injection h with hEq; rw [← hEq]
                    simp [get _ _ _ hG]
                  · injection h with hEq; rw [← hEq]
                    exact
                      (noEq_compileClosureDispatch _ _ _ _ _ _ (NumericRefinement.args _ _ hA))
      | ctor info args =>
          rw [hVal] at h; dsimp only at h; split at h
          · cases hA : Fir.Wasm.compileArgs ctx args with
            | error _ => rw [hA] at h; cases h
            | ok q =>
                rw [hA] at h; injection h with hEq; rw [← hEq]
                exact
                  (noEq_append _ _ (NumericRefinement.args _ _ hA) (by simp [noEq]))
          · cases h
      | oproj idx id =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; injection h with hEq; rw [← hEq]
              simp [get _ _ _ hG, noEq]
      | uproj idx id =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; dsimp only at h; split at h
              · injection h with hEq; rw [← hEq]
                simp [get _ _ _ hG, noEq]
              · cases h
      | sproj w off id =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; injection h with hEq; rw [← hEq]
              simp [get _ _ _ hG, noEq]
      | fap name args =>
          rw [hVal] at h; dsimp only at h
          cases hT : ctx.program.findDecl? name with
          | none => rw [hT] at h; cases h
          | some target =>
              rw [hT] at h; dsimp only at h
              split at h
              · cases hRK : Fir.Wasm.effectiveDeclarationResultKind? target with
                | none => rw [hRK] at h; cases h
                | some trk =>
                    rw [hRK] at h; dsimp only at h
                    cases hCI : ctx.cachedDeclarations.findIdx? (· == name) with
                    | none => rw [hCI] at h; cases h
                    | some slot =>
                        rw [hCI] at h; dsimp only at h; injection h with hEq; rw [← hEq]
                        simp [noEq]
              · cases hDA : Fir.Wasm.compileDeclarationArguments ctx target args with
                | error _ => rw [hDA] at h; cases h
                | ok q =>
                    rw [hDA] at h; injection h with hEq; rw [← hEq]
                    exact
                      (noEq_append _ _ (declArgs ctx target args hDA)
                        (by simp [noEq]))
      | pap name args =>
          rw [hVal] at h; dsimp only at h
          cases hT : ctx.program.findDecl? name with
          | none => rw [hT] at h; cases h
          | some target =>
              rw [hT] at h; dsimp only at h; split at h; · cases h
              cases hPA : Fir.Wasm.compilePartialArguments ctx target args with
              | error _ => rw [hPA] at h; cases h
              | ok q =>
                  rw [hPA] at h; injection h with hEq; rw [← hEq]
                  exact
                    (noEq_append _ _ (partialArgs ctx target args hPA)
                      (by simp [noEq]))
      | reset cnt id =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; injection h with hEq; rw [← hEq]
              simp [get _ _ _ hG, noEq]
      | reuse id info uh args =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; dsimp only at h
              cases hA : Fir.Wasm.compileArgs ctx args with
              | error _ => rw [hA] at h; cases h
              | ok q =>
                  rw [hA] at h; injection h with hEq; rw [← hEq]
                  have hA' := noEq_append _ _ (NumericRefinement.args _ _ hA)
                    (by simp [noEq] : ([Instruction.call (.runtime (.reuse info uh q.snd rk))]).all noEq = true)
                  simp [List.all_cons, get _ _ _ hG, hA']
      | box ty id =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; dsimp only at h
              cases hCK : Fir.Wasm.checkedAbiKind ty with
              | error _ => rw [hCK] at h; cases h
              | ok ak =>
                  rw [hCK] at h; dsimp only at h; split at h; · cases h
                  injection h with hEq; rw [← hEq]
                  simp [get _ _ _ hG, noEq]
      | unbox id =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; injection h with hEq; rw [← hEq]
              simp [get _ _ _ hG, noEq]
      | isShared id =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; dsimp only at h; split at h
              · injection h with hEq; rw [← hEq]
                simp [get _ _ _ hG, noEq]
              · cases h


private theorem noEq_jump (ctx : Fir.Wasm.Context) (v : FVarId) (as : Array (LCNF.Arg .impure))
    {xs} (h : compileJump ctx v as = .ok xs) : xs.all noEq = true := by
  unfold compileJump at h
  cases hj : findJoinPoint? ctx.joins v with
  | none => rw [hj] at h; cases h
  | some decl =>
    simp only [hj] at h
    split at h
    · cases h
    obtain ⟨args, hargs, ret⟩ := success h
    cases ret
    have assignments : (decl.params.toList.reverse.map fun p => Instruction.localSet p.fvarId).all noEq =
        true := by simp [List.all_map, Function.comp_def, noEq]
    suffices ok : args.all noEq = true by simp only [List.all_append, ok, assignments]; simp [noEq]
    refine foldPreserves (fun xs => xs.all noEq = true) _ _ _ _ rfl ?_ hargs
    intro acc pair out base step
    obtain ⟨expected, _, step⟩ := success step
    split at step
    · simp only [Bind.bind, Except.bind, pure, Except.pure] at step
      split at step
      · cases step; simp [base, noEq]
      · cases step
    · obtain ⟨⟨ys,k⟩, hy, step⟩ := success step
      simp only [Bind.bind, Except.bind, pure, Except.pure] at step
      split at step <;> split at step
      · cases step; simp [base, noEq]
      · cases step
      · cases step; exact noEq_append _ _ base (arg _ _ hy)
      · cases step
    · obtain ⟨⟨ys,k⟩, hy, step⟩ := success step
      dsimp only at step
      split at step
      · cases step; exact noEq_append _ _ base (arg _ _ hy)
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

private theorem localGet {ctx : Fir.Wasm.Context} {v i k}
    (h : getLocal ctx v = .ok (i,k)) : ordinary i := by
  unfold getLocal at h
  split at h
  · cases h; trivial
  · cases h

private theorem guarded_cases (compile : LCNF.Code .impure → CompileM (List Instruction))
    (alts : List (LCNF.Alt .impure)) (mode : CaseDiscriminatorMode) (v : FVarId)
    (ih : ∀ a ∈ alts, ∀ b, compile a.getCode = some (.ok b) → Guarded b)
    {fb xs} (fallback : compileCaseFallbackWithM compile alts = some (.ok fb))
    (chain : compileCaseChainWithM compile mode v alts fb = some (.ok xs)) : Guarded xs := by
  have base : Guarded fb := by
    unfold compileCaseFallbackWithM at fallback
    cases he : alts.find? isDefaultAlt with
    | none =>
      rw [he] at fallback
      rw [← pureEq fallback]
      exact .cons trivial .nil
    | some a =>
      have mem := List.mem_of_find?_eq_some he
      rw [he] at fallback
      cases a with
      | default body => exact ih _ mem fb fallback
      | alt _ _ _ imp => nomatch imp
      | ctorAlt _ _ => rw [← pureEq fallback]; exact .cons trivial .nil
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
          exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.branch yes no .nil))))
        | scalarUInt8 =>
          exact .cons trivial (.comparison rfl rfl (.branch yes no .nil))
      · cases chain


theorem guarded_code (code : LCNF.Code .impure) (ctx : Fir.Wasm.Context) {xs}
    (ok : compileCodeCore ctx code = some (.ok xs)) : Guarded xs := by
  induction sz : sizeOf code using Nat.strongRecOn generalizing code ctx xs with
  | _ n ih =>
    subst sz
    rw [compileCodeCore.eq_def] at ok
    cases code with
    | «let» decl cont =>
      obtain ⟨value, hv, ok⟩ := lifted ok
      obtain ⟨rest, hr, ok⟩ := compiled ok
      rw [← pureEq ok, List.append_assoc, List.singleton_append]
      exact (guarded_of_noEq (noEq_letValue ctx decl value hv)).append
        (.cons trivial (ih _ (by simp +arith) cont ctx hr rfl))
    | «fun» _ _ imp => nomatch imp
    | jp decl cont =>
      obtain ⟨entry, he, ok⟩ := compiled ok
      obtain ⟨body, hb, ok⟩ := compiled ok
      rw [← pureEq ok]
      exact .block (ih _ (by simp +arith) cont _ he rfl)
        (ih _ (by cases decl; simp +arith [LCNF.FunDecl.value]) decl.value _ hb rfl)
    | jmp v as => exact guarded_of_noEq (noEq_jump ctx v as (Option.some.inj ok))
    | cases cs =>
      obtain ⟨fb, hf, hc⟩ := compiled ok
      refine guarded_cases (compileCodeCore ctx) cs.alts.toList _ _ ?_ hf hc
      intro a ha body h
      refine ih (sizeOf a.getCode) ?_ a.getCode ctx h rfl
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
      | default body => simp [CoreBodies.alt_getCode_default] at lt ⊢; omega
      | ctorAlt info body => simp [CoreBodies.alt_getCode_ctorAlt] at lt ⊢; omega
      | alt _ _ _ imp => nomatch imp
    | «return» v =>
      obtain ⟨⟨i,k⟩, hi, ok⟩ := lifted ok
      rw [← pureEq ok]
      exact .cons (localGet hi) (.cons trivial .nil)
    | unreach _ => rw [← pureEq ok]; exact .cons trivial .nil
    | oset v idx field cont =>
      obtain ⟨⟨i,k⟩, hi, ok⟩ := lifted ok
      obtain ⟨⟨ys,t⟩, hy, ok⟩ := lifted ok
      obtain ⟨rest, hr, ok⟩ := compiled ok
      rw [← pureEq ok]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact .cons (localGet hi) ((guarded_of_noEq (arg ctx field hy)).append
        (.cons trivial (ih _ (by simp +arith) cont ctx hr rfl)))
    | uset _ _ _ cont | sset _ _ _ _ _ cont =>
      obtain ⟨⟨i,k⟩, hi, ok⟩ := lifted ok
      obtain ⟨⟨j,l⟩, hj, ok⟩ := lifted ok
      obtain ⟨rest, hr, ok⟩ := compiled ok
      rw [← pureEq ok]
      exact .cons (localGet hi) (.cons (localGet hj)
        (.cons trivial (ih _ (by simp +arith) cont ctx hr rfl)))
    | setTag _ _ cont | del _ cont =>
      obtain ⟨⟨i,k⟩, hi, ok⟩ := lifted ok
      obtain ⟨rest, hr, ok⟩ := compiled ok
      rw [← pureEq ok]
      exact .cons (localGet hi) (.cons trivial (ih _ (by simp +arith) cont ctx hr rfl))
    | inc _ _ _ _ cont | dec _ _ _ _ _ cont =>
      obtain ⟨rest, hr, ok⟩ := compiled ok
      have done := ih _ (by simp +arith) cont ctx hr rfl
      split at ok
      · rw [← pureEq ok]; exact done
      · obtain ⟨⟨i,k⟩, hi, ok⟩ := lifted ok
        rw [← pureEq ok]
        exact .cons (localGet hi) (.cons trivial done)


open Lean Elab Command in
local elab "lower_private " mod:ident decl:ident " as " aliasName:ident : command => do
  let nm := mkPrivateNameCore mod.getId decl.getId
  unless (← getEnv).contains nm do throwError "missing declaration {nm}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ aliasName.getId) nm

lower_private Fir.Compiler.LinkCoverage.General
  Fir.Compiler.LinkCoverageGeneral.array_filterMapM_mem as filterMap_mem
lower_private Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.instructions as renameInstructions
lower_private Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.rewrite as renameModule

theorem guarded_lower {program : ImpureProgram} {raw : Fir.Wasm.Module}
    (h : Fir.Wasm.lower program = .ok raw) :
    ∀ f ∈ raw.functions, Guarded f.body := by
  obtain ⟨_, _, hdecl, _, _, _, eq⟩ := Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp h
  intro fn hf
  rw [eq] at hf
  simp only [loweredModule, Array.mem_append] at hf
  rcases hf with hd | ha
  · obtain ⟨decl, _, row⟩ := filterMap_mem hdecl fn hd
    unfold lowerDeclWithClosureCandidates at row
    cases hv : decl.value with
    | extern _ => rw [hv] at row; cases row
    | code code =>
      simp only [hv] at row
      obtain ⟨params, _, row⟩ := success row
      obtain ⟨locals, _, row⟩ := success row
      obtain ⟨locals', _, row⟩ := success row
      obtain ⟨body, hb, row⟩ := success row
      have guarded := guarded_code code _ (finishCompileResult_eq_ok_iff.mp hb)
      cases hk : effectiveDeclarationResultKind? decl with
      | some k => rw [hk] at row; cases row; exact guarded
      | none =>
        rw [hk] at row
        cases hr : resultKinds decl.type <;> rw [hr] at row <;> cases row
        exact guarded
  · obtain ⟨n, rfl⟩ := mem_applyFunctions ha
    exact guarded_of_noEq (noEq_applyFunction _ _ _)

private theorem restart (fn : Function) (lab : FVarId) : Guarded (tcRestartInstrs fn lab) := by
  apply guarded_of_noEq
  unfold tcRestartInstrs tcParamAssigns tcLocalInits
  rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, by simp [noEq]⟩
  · simp [List.all_map, Function.comp_def, noEq]
  · apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨⟨v,k⟩, _, hm⟩ := List.mem_flatMap.mp hi
    dsimp only at hm
    split at hm
    · cases k <;> simp [tcZeroValue] at hm <;>
        first | (subst i; simp [noEq]) | (rcases hm with rfl | rfl <;> simp [noEq]) |
          (rcases hm with rfl | rfl | rfl <;> simp [noEq])
    · cases hm

private theorem restart_preserves {code : List Instruction} (fn : Function) (lab : FVarId)
    (guarded : Guarded code) : Guarded (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) code).1 := by
  induction guarded with
  | nil => rw [tcRewriteInstrs_eq_match]; exact .nil
  | cons ok _ ih =>
    rw [tcRewriteInstrs_eq_match]
    split <;> (rename_i heq; cases heq)
    · split
      · exact restart fn lab
      · exact .cons trivial (.cons trivial .nil)
    · split
      · exact restart fn lab
      · exact .cons trivial (.cons trivial (.cons trivial (.cons trivial .nil)))
    · dsimp only
      rw [tcRewriteInstr_eq_match]
      split
      · cases ok
      · cases ok
      · cases ok
      · exact .cons ok ih
  | comparison a b _ ih =>
    rw [tcRewriteInstrs_eq_match]
    dsimp only
    rw [tcRewriteInstr_eq_match, tcRewriteInstrs_eq_match]
    dsimp only
    rw [tcRewriteInstr_eq_match]
    exact .comparison a b ih
  | block _ _ body rest =>
    rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
    exact .block body rest
  | loop _ _ body rest =>
    rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
    exact .loop body rest
  | branch _ _ _ yes no rest =>
    rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
    exact .branch yes no rest

theorem guarded_tail (fn : Function) (h : Guarded fn.body) :
    Guarded (TailCall.rewriteFunction fn).1.body := by
  unfold TailCall.rewriteFunction
  dsimp only
  split
  · exact h
  · dsimp only
    have body := restart_preserves fn (tcFreshLoopLabel fn) h
    refine .loop ?_ .nil
    split
    · exact body.append (.cons trivial .nil)
    · exact body


set_option maxHeartbeats 1400000 in
private theorem guarded_rename (rename : Name → Name) {xs} (h : Guarded xs) :
    Guarded (renameInstructions rename xs) := by
  induction h with
  | nil => rw [renameInstructions]; exact .nil
  | @cons i xs ok _ rest =>
    unfold renameInstructions
    split <;> (rename_i heq; cases heq)
    all_goals first | exact .cons trivial rest | cases ok | exact .cons ok rest
  | comparison a b _ rest =>
    rw [renameInstructions, renameInstructions] <;> first | exact .comparison a b rest | simp
  | block _ _ body rest => rw [renameInstructions]; exact .block body rest
  | loop _ _ body rest => rw [renameInstructions]; exact .loop body rest
  | branch _ _ _ yes no rest => rw [renameInstructions]; exact .branch yes no rest

theorem guarded_prepare (m : Fir.Wasm.Module) (h : ∀ f ∈ m.functions, Guarded f.body) :
    ∀ f ∈ (BinaryNames.prepare m).functions, Guarded f.body := by
  unfold BinaryNames.prepare
  dsimp only
  split
  · exact h
  · intro f hf
    simp only [renameModule, Array.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact guarded_rename _ (h g hg)

/-- The first batch only expands calls, leaving existing tests and
structured instructions in place. -/
structure Expansion (step : Instruction → List Instruction) : Prop where
  other : ∀ i, ordinary i → Guarded (step i)
  konst : ∀ k v, step (.i32Const k v) = [.i32Const k v]
  test : step .i32Eq = [.i32Eq]
  block : ∀ l b, step (.block l b) = [.block l (b.flatMap step)]
  loop : ∀ l b, step (.loop l b) = [.loop l (b.flatMap step)]
  branch : ∀ a b, step (.ifElse a b) = [.ifElse (a.flatMap step) (b.flatMap step)]

theorem Guarded.expand {step : Instruction → List Instruction} (ok : Expansion step)
    {xs} (h : Guarded xs) : Guarded (xs.flatMap step) := by
  induction h with
  | nil => exact .nil
  | cons p _ rest => rw [List.flatMap_cons]; exact (ok.other _ p).append rest
  | comparison a b _ rest =>
    simp only [List.flatMap_cons, ok.konst, ok.test, List.singleton_append]
    exact .comparison a b rest
  | block _ _ body rest => rw [List.flatMap_cons, ok.block]; exact .block body rest
  | loop _ _ body rest => rw [List.flatMap_cons, ok.loop]; exact .loop body rest
  | branch _ _ _ yes no rest => rw [List.flatMap_cons, ok.branch]; exact .branch yes no rest

def Probe (xs : List Instruction) : Prop :=
  ∀ i ∈ xs, ∃ l body, i = .block l body ∧ Guarded body

theorem Probe.expand {xs} (h : Probe xs) {step : Instruction → List Instruction}
    (ok : Expansion step) : Probe (xs.flatMap step) := by
  intro i hi
  obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp hi
  obtain ⟨l, b, rfl, safe⟩ := h j hj
  rw [ok.block, List.mem_singleton] at hm
  exact ⟨l, _, hm, safe.expand ok⟩

private theorem singletonMap (f : Instruction → Instruction) (xs : List Instruction) :
    (xs.flatMap fun i => [f i]) = xs.map f := by
  induction xs <;> simp_all

private theorem mapExpansion {f : Instruction → Instruction} {lookup}
    (spec : IsRuntimeCallMap lookup f) : Expansion (fun i => [f i]) := by
  constructor
  · intro i p
    have e := spec i
    refine .cons ?_ .nil
    split at e
    · split at e <;> rw [e] <;> trivial
    · cases p
    · cases p
    · cases p
    · rw [e]; exact p
  · intro k v; exact congrArg (fun i => [i]) (show f (.i32Const k v) = .i32Const k v from spec (.i32Const k v))
  · exact congrArg (fun i => [i]) (show f .i32Eq = .i32Eq from spec .i32Eq)
  · intro l b; simp only [singletonMap]; exact congrArg (fun i => [i]) (spec (.block l b))
  · intro l b; simp only [singletonMap]; exact congrArg (fun i => [i]) (spec (.loop l b))
  · intro a b; simp only [singletonMap]; exact congrArg (fun i => [i]) (spec (.ifElse a b))

theorem Guarded.map {xs} (h : Guarded xs) {f : Instruction → Instruction} {lookup}
    (spec : IsRuntimeCallMap lookup f) : Guarded (xs.map f) := by
  simpa only [singletonMap] using h.expand (mapExpansion spec)

theorem Probe.map {xs} (h : Probe xs) {f : Instruction → Instruction} {lookup}
    (spec : IsRuntimeCallMap lookup f) : Probe (xs.map f) := by
  simpa only [singletonMap] using h.expand (mapExpansion spec)


/-- The tag fast path compares a loaded scalar word with the constructor
header code. The comparison stays exact after local refinement. -/
theorem tag : Guarded rrGetTagCallSiteRewrite.body :=
  .cons trivial (.cons trivial (.cons trivial (.cons trivial
    (.branch
      (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial .nil)))))
      (.cons trivial (.cons trivial (.comparison rfl rfl
        (.branch
          (.cons trivial (.cons trivial (.cons trivial (.cons trivial .nil))))
          (.cons trivial (.cons trivial (.cons trivial .nil))) .nil))))
      (.cons trivial .nil)))))

private theorem tagExpansion : Expansion (rcsRewriteInstr #[rrGetTagCallSiteRewrite]) := by
  constructor
  · intro i p
    unfold rcsRewriteInstr
    split
    · rename_i t
      rw [← Array.find?_toList]
      change Guarded (match ([rrGetTagCallSiteRewrite]).find? (·.target == t) with
        | some r => r.body | none => [.call t])
      by_cases h : (rrGetTagCallSiteRewrite.target == t) = true <;> simp only [List.find?_cons, h, List.find?_nil]
      · exact tag
      · exact .cons trivial .nil
    · cases p
    · cases p
    · cases p
    · exact .cons p .nil
  · intros; rw [rcsRewriteInstr] <;> simp
  · rw [rcsRewriteInstr] <;> simp
  · intros; rw [rcsRewriteInstr, rcsRewriteInstrs]
  · intros; rw [rcsRewriteInstr, rcsRewriteInstrs]
  · intros; rw [rcsRewriteInstr, rcsRewriteInstrs, rcsRewriteInstrs]

theorem Probe.tagged {xs} (h : Probe xs) :
    Probe (rcsRewriteInstrs #[rrGetTagCallSiteRewrite] xs) := by
  rw [rcsRewriteInstrs]; exact h.expand tagExpansion

private theorem closureExpansion (names : Std.HashMap RuntimeOp rcaRewriteBinding) :
    Expansion (rcloRewriteInstr names) := by
  constructor
  · intro i p
    unfold rcloRewriteInstr
    split
    · split
      · exact .cons trivial (.cons trivial (.cons trivial .nil))
      · exact .cons trivial .nil
    · cases p
    · cases p
    · cases p
    · exact .cons p .nil
  · intros; rw [rcloRewriteInstr] <;> simp
  · rw [rcloRewriteInstr] <;> simp
  · intros; rw [rcloRewriteInstr, rcaRewriteInstrs]
  · intros; rw [rcloRewriteInstr, rcaRewriteInstrs]
  · intros; rw [rcloRewriteInstr, rcaRewriteInstrs, rcaRewriteInstrs]

theorem Probe.closure {xs} (h : Probe xs) (names : Std.HashMap RuntimeOp rcaRewriteBinding) :
    Probe (rcaRewriteInstrs names xs) := by
  rw [rcaRewriteInstrs]; exact h.expand (closureExpansion names)

private theorem planExpansion (plan : rlRewritePlan)
    (ok : ∀ t xs, (rlPlanCallRewrites plan).get? t = some xs → Guarded xs) :
    Expansion (rlRewriteInstructionBatch plan) := by
  constructor
  · intro i p
    unfold rlRewriteInstructionBatch
    split
    · rename_i t
      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?]
      cases he : (rlPlanCallRewrites plan).get? t with
      | none => exact .cons trivial .nil
      | some body => exact ok _ _ he
    · cases p
    · cases p
    · cases p
    · exact .cons p .nil
  · intros; rw [rlRewriteInstructionBatch] <;> simp
  · rw [rlRewriteInstructionBatch] <;> simp
  · intros; rw [rlRewriteInstructionBatch, rlRewriteInstructionsBatch]
  · intros; rw [rlRewriteInstructionBatch, rlRewriteInstructionsBatch]
  · intros; rw [rlRewriteInstructionBatch, rlRewriteInstructionsBatch, rlRewriteInstructionsBatch]

theorem Guarded.planned {xs} (h : Guarded xs) (plan : rlRewritePlan)
    (ok : ∀ t body, (rlPlanCallRewrites plan).get? t = some body → Guarded body) :
    Guarded (rlRewriteInstructionsBatch plan xs) := by
  rw [rlRewriteInstructionsBatch]
  exact h.expand (planExpansion plan ok)


/-- The linker records only changed blocks in its map. A replacement
therefore inherits the comparison property from a probe block. -/
theorem Probe.record {targets : Array CallTarget} {code : List Instruction}
    (h : Probe code) (steps : Array ResidentLinker.Step)
    {result : Std.HashMap CallTarget (List Instruction)}
    (compiled : ForIn.forIn (m := Except Source.CompileError)
      ((targets.zip code.toArray).zipIdx) (∅ : Std.HashMap CallTarget (List Instruction))
      (fun entry acc => do
        let .block label body := entry.1.2 |
          throw (.manifest s!"resident plan {repr steps} removed a rewrite probe boundary")
        unless label == rlRewriteProbeLabel entry.2 do
          throw (.manifest s!"resident plan {repr steps} changed a rewrite probe label")
        let unchanged := match body with | [.call callee] => callee == entry.1.1 | _ => false
        if unchanged then pure (.yield acc)
        else pure (.yield (acc.insert entry.1.1 body))) = .ok result) :
    ∀ t body, result.get? t = some body → Guarded body := by
  rw [← Array.forIn_toList] at compiled
  let entries := (targets.zip code.toArray).zipIdx.toList
  have inside : ∀ p ∈ entries, p.1.2 ∈ code := by
    intro p hp
    simp only [entries, Array.toList_zipIdx] at hp
    have hm := mem_fst_of_mem_zipIdx hp
    rw [Array.toList_zip] at hm
    simpa using (List.of_mem_zip hm).2
  generalize he : (targets.zip code.toArray).zipIdx.toList = xs at compiled
  change entries = xs at he
  rw [he] at inside
  generalize ha : (∅ : Std.HashMap CallTarget (List Instruction)) = init at compiled
  have kept : ∀ t body, init.get? t = some body → Guarded body := by rw [← ha]; simp
  clear he ha
  induction xs generalizing init with
  | nil =>
    cases compiled
    exact kept
  | cons p rest ih =>
    obtain ⟨⟨tgt, ins⟩, idx⟩ := p
    have hm : ins ∈ code := inside _ List.mem_cons_self
    obtain ⟨label, body, eq, safe⟩ := h _ hm
    subst ins
    have tail := fun p hp => inside p (List.mem_cons_of_mem _ hp)
    rw [List.forIn_cons] at compiled
    dsimp only at compiled
    split at compiled
    · by_cases e : (match (generalizing := false) body with | [.call callee] => callee == tgt | _ => false) = true
      · rw [ite_eq_left e] at compiled
        exact ih tail _ compiled kept
      · rw [ite_eq_right e] at compiled
        refine ih tail (init.insert tgt body) compiled ?_
        intro t b hb
        rw [Std.HashMap.get?_insert] at hb
        split at hb
        · cases hb; exact safe
        · exact kept t b hb
    · cases compiled

theorem Probe.initial (targets : List CallTarget) : Probe (targets.zipIdx.map
    fun p => .block (rlRewriteProbeLabel p.2) [.call p.1]) := by
  intro i hi
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
  exact ⟨_, _, rfl, .cons trivial .nil⟩

end NumericRefinement

end Fir.Compiler.LinkCoverageGeneral
