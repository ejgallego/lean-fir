import Lean.Elab.Command
import Fir.Compiler.LinkCoverage.Batch2

namespace Fir.Compiler.LinkCoverageGeneral

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage
open Fir.Compiler.LinkCoverage
open Internal

/-! ### Part 5.5: Lowering/Routing Bridge, Public Stage 4 Flagship Theorems, and Positive Witness -/

section Part55

open Lean Elab Command in
local elab "open_priv_d " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let hidden := mkPrivateNameCore mod.getId decl.getId
  let full := if env.contains hidden then hidden else decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

open_priv_d Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.operation as bnOp
open_priv_d Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.instructions as bnInstrs
open_priv_d Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.rewrite as bnRew
open_priv_d Fir.Compiler.EncodeCoverage Fir.Compiler.EncodeCoverage.exports_in_functions_of_validateModuleShape as ecExportsInFunctions
open_priv_d Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.simple_fir_name_ne_binaryName as lcSimpleFirNeBin
open_priv_d Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.binaryName_ne_probe as lcBinNeProbe
open_priv_d Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.allResidentSteps as lcAllResidentSteps
open_priv_d Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.callSiteRewritesForStep_all_locals_prefixed as lcCallSiteLocalsPrefixed
open_priv_d Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.resetName_toString_ne_memory as lcResetNeMem
open_priv_d Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.getTagCallSiteRewrite as rrGetTagCallSiteRewrite

/-- Non-tail direct call to `target` immediately followed by a `.call (.runtime _)`
(such as the `.call (.declaration init), .call (.runtime (.cacheSet init _))` emitted
on every lazy-cache miss). Such calls are never rewritten by `TailCall.rewriteInstructions`. -/
private def HasNonTailCall (target : Name) : List Instruction → Prop
  | [] => False
  | a :: rest =>
      (match a, rest with
       | .call (.declaration c), .call (.runtime _) :: _ => c = target
       | .block _ b, _ => HasNonTailCall target b
       | .loop _ b, _ => HasNonTailCall target b
       | .ifElse t e, _ => HasNonTailCall target t ∨ HasNonTailCall target e
       | _, _ => False) ∨
      HasNonTailCall target rest
termination_by xs => sizeOf xs
decreasing_by all_goals simp_wf <;> omega

private theorem hasNonTailCall_nil (target : Name) : HasNonTailCall target [] = False := by
  rw [HasNonTailCall]

private theorem hasNonTailCall_cons (target : Name) (a : Instruction) (rest : List Instruction) :
    HasNonTailCall target (a :: rest) =
    ((match a, rest with
      | .call (.declaration c), .call (.runtime _) :: _ => c = target
      | .block _ b, _ => HasNonTailCall target b
      | .loop _ b, _ => HasNonTailCall target b
      | .ifElse t e, _ => HasNonTailCall target t ∨ HasNonTailCall target e
      | _, _ => False) ∨
     HasNonTailCall target rest) := by
  rw [HasNonTailCall.eq_def]

private theorem hasNonTailCall_append (target : Name) (xs ys : List Instruction) :
    (HasNonTailCall target xs ∨ HasNonTailCall target ys) →
    HasNonTailCall target (xs ++ ys) := by
  induction xs with
  | nil =>
      intro h; rcases h with h | h
      · rw [hasNonTailCall_nil] at h; exact False.elim h
      · exact h
  | cons a rest ih =>
      intro h
      simp only [List.cons_append, hasNonTailCall_cons] at h ⊢
      rcases h with (hHead | hTail) | hY
      · left
        cases a with
        | call tgt =>
            cases tgt with
            | declaration c =>
                cases rest with
                | nil => cases hHead
                | cons b rest' =>
                    cases b with
                    | call bt =>
                        cases bt with
                        | runtime _ => simpa using hHead
                        | declaration _ => cases hHead
                    | _ => cases hHead
            | runtime _ => cases hHead
        | block _ _ | loop _ _ | ifElse _ _ => exact hHead
        | _ => cases hHead
      · exact Or.inr (ih (Or.inl hTail))
      · exact Or.inr (ih (Or.inr hY))

private theorem foldl_instructionCalls_mono (xs : List Instruction) :
    ∀ (acc : List Name) (c : Name), c ∈ acc → c ∈ xs.foldl instructionCalls acc := by
  induction xs with
  | nil => intro _ _ h; exact h
  | cons a tl ih =>
      intro acc c hc
      rw [List.foldl_cons]
      exact ih _ c (instructionCalls_mono acc a c hc)

private theorem mem_instructionCalls_of_hasNonTailCall (target : Name) :
    ∀ (xs : List Instruction) (acc : List Name),
      HasNonTailCall target xs → target ∈ xs.foldl instructionCalls acc := by
  intro xs
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro acc h
      cases xs with
      | nil => exact False.elim (by rwa [hasNonTailCall_nil] at h)
      | cons a rest =>
          rw [hasNonTailCall_cons] at h; rw [List.foldl_cons]
          cases a with
          | call tgt =>
              cases tgt with
              | declaration c =>
                  unfold instructionCalls
                  rcases h with hHead | hTail
                  · cases rest with
                    | nil => cases hHead
                    | cons b rest' =>
                        cases b with
                        | call bt =>
                            cases bt with
                            | runtime _ =>
                                have hEq : c = target := hHead
                                subst hEq
                                exact foldl_instructionCalls_mono _ _ _ List.mem_cons_self
                            | declaration _ => cases hHead
                        | _ => cases hHead
                  · exact ih (sizeOf rest) (by simp +arith) rest rfl (c :: acc) hTail
              | runtime _ =>
                  unfold instructionCalls
                  exact ih (sizeOf rest) (by simp +arith) rest rfl acc (h.resolve_left (by simp))
          | block _ b =>
              unfold instructionCalls
              rcases h with hB | hTail
              · exact foldl_instructionCalls_mono rest _ _ (ih (sizeOf b) (by simp +arith) b rfl acc hB)
              · exact ih (sizeOf rest) (by simp +arith) rest rfl _ hTail
          | loop _ b =>
              unfold instructionCalls
              rcases h with hB | hTail
              · exact foldl_instructionCalls_mono rest _ _ (ih (sizeOf b) (by simp +arith) b rfl acc hB)
              · exact ih (sizeOf rest) (by simp +arith) rest rfl _ hTail
          | ifElse t e =>
              unfold instructionCalls
              rcases h with (hT | hE) | hTail
              · exact foldl_instructionCalls_mono rest _ _ (foldl_instructionCalls_mono e _ _
                  (ih (sizeOf t) (by simp +arith) t rfl acc hT))
              · exact foldl_instructionCalls_mono rest _ _ (ih (sizeOf e) (by simp +arith) e rfl _ hE)
              · exact ih (sizeOf rest) (by simp +arith) rest rfl _ hTail
          | _ =>
              unfold instructionCalls
              exact ih (sizeOf rest) (by simp +arith) rest rfl acc (h.resolve_left (by simp))

private theorem tcRewriteInstrs_preserves_hasNonTailCall
    (fn : Function) (loopLabel : FVarId) (restart : List Instruction) (target : Name) :
    ∀ (xs : List Instruction),
      HasNonTailCall target xs →
      HasNonTailCall target (tcRewriteInstrs fn loopLabel restart xs).1 := by
  have hHeadNonTail : ∀ c op rest',
      (tcRewriteInstrs fn loopLabel restart (.call (.declaration c) :: .call (.runtime op) :: rest')).1 =
      .call (.declaration c) :: .call (.runtime op) :: (tcRewriteInstrs fn loopLabel restart rest').1 := by
    intro c op rest'
    rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]; dsimp only
    rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
  intro xs
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro h
      cases xs with
      | nil => exact False.elim (by rwa [hasNonTailCall_nil] at h)
      | cons a rest =>
          rw [hasNonTailCall_cons] at h
          cases a with
          | block l b =>
              have hE : (tcRewriteInstrs fn loopLabel restart (.block l b :: rest)).1 =
                  .block l (tcRewriteInstrs fn loopLabel restart b).1 ::
                  (tcRewriteInstrs fn loopLabel restart rest).1 := by
                rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
              rw [hE, hasNonTailCall_cons]
              rcases h with hB | hR
              · exact Or.inl (ih (sizeOf b) (by simp +arith) b rfl hB)
              · exact Or.inr (ih (sizeOf rest) (by simp +arith) rest rfl hR)
          | loop l b =>
              have hE : (tcRewriteInstrs fn loopLabel restart (.loop l b :: rest)).1 =
                  .loop l (tcRewriteInstrs fn loopLabel restart b).1 ::
                  (tcRewriteInstrs fn loopLabel restart rest).1 := by
                rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
              rw [hE, hasNonTailCall_cons]
              rcases h with hB | hR
              · exact Or.inl (ih (sizeOf b) (by simp +arith) b rfl hB)
              · exact Or.inr (ih (sizeOf rest) (by simp +arith) rest rfl hR)
          | ifElse t e =>
              have hE : (tcRewriteInstrs fn loopLabel restart (.ifElse t e :: rest)).1 =
                  .ifElse (tcRewriteInstrs fn loopLabel restart t).1 (tcRewriteInstrs fn loopLabel restart e).1 ::
                  (tcRewriteInstrs fn loopLabel restart rest).1 := by
                rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
              rw [hE, hasNonTailCall_cons]
              rcases h with (hT | hE') | hR
              · exact Or.inl (Or.inl (ih (sizeOf t) (by simp +arith) t rfl hT))
              · exact Or.inl (Or.inr (ih (sizeOf e) (by simp +arith) e rfl hE'))
              · exact Or.inr (ih (sizeOf rest) (by simp +arith) rest rfl hR)
          | call tgt =>
              cases tgt with
              | runtime op =>
                  have hR : HasNonTailCall target rest := h.resolve_left (by simp)
                  have hE : (tcRewriteInstrs fn loopLabel restart (.call (.runtime op) :: rest)).1 =
                      .call (.runtime op) :: (tcRewriteInstrs fn loopLabel restart rest).1 := by
                    rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                  rw [hE, hasNonTailCall_cons]
                  exact Or.inr (ih (sizeOf rest) (by simp +arith) rest rfl hR)
              | declaration c =>
                  cases rest with
                  | nil =>
                      rcases h with h0 | h0
                      · cases h0
                      · rw [hasNonTailCall_nil] at h0; exact False.elim h0
                  | cons b rest' =>
                      cases b with
                      | call bt =>
                          cases bt with
                          | runtime op =>
                              rw [hHeadNonTail c op rest', hasNonTailCall_cons]
                              rcases h with hEq | hR
                              · exact Or.inl hEq
                              · have hR' : HasNonTailCall target rest' := by
                                  rw [hasNonTailCall_cons] at hR; exact hR.resolve_left (by simp)
                                rw [hasNonTailCall_cons]
                                exact Or.inr (Or.inr (ih (sizeOf rest') (by simp +arith) rest' rfl hR'))
                          | declaration d =>
                              have hR : HasNonTailCall target (.call (.declaration d) :: rest') := h.resolve_left (by simp)
                              have hE : (tcRewriteInstrs fn loopLabel restart (.call (.declaration c) :: .call (.declaration d) :: rest')).1 =
                                  .call (.declaration c) :: (tcRewriteInstrs fn loopLabel restart (.call (.declaration d) :: rest')).1 := by
                                rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                              rw [hE, hasNonTailCall_cons]
                              exact Or.inr (ih _ (by simp +arith) _ rfl hR)
                      | ret =>
                          cases rest' with
                          | nil =>
                              rcases h with h0 | hR
                              · cases h0
                              · simp [hasNonTailCall_nil, hasNonTailCall_cons] at hR
                          | cons x xs' =>
                              have hR : HasNonTailCall target (.ret :: x :: xs') := h.resolve_left (by simp)
                              have hE : (tcRewriteInstrs fn loopLabel restart (.call (.declaration c) :: .ret :: x :: xs')).1 =
                                  .call (.declaration c) :: (tcRewriteInstrs fn loopLabel restart (.ret :: x :: xs')).1 := by
                                rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                              rw [hE, hasNonTailCall_cons]
                              exact Or.inr (ih _ (by simp +arith) _ rfl hR)
                      | localSet r =>
                          cases rest' with
                          | nil =>
                              rcases h with h0 | hR
                              · cases h0
                              · simp [hasNonTailCall_nil, hasNonTailCall_cons] at hR
                          | cons x xs' =>
                              cases x with
                              | localGet r' =>
                                  cases xs' with
                                  | nil =>
                                      rcases h with h0 | hR
                                      · cases h0
                                      · simp [hasNonTailCall_nil, hasNonTailCall_cons] at hR
                                  | cons y ys' =>
                                      cases y with
                                      | ret =>
                                          cases ys' with
                                          | nil =>
                                              rcases h with h0 | hR
                                              · cases h0
                                              · simp [hasNonTailCall_nil, hasNonTailCall_cons] at hR
                                          | cons z zs' =>
                                              have hR : HasNonTailCall target (.localSet r :: .localGet r' :: .ret :: z :: zs') :=
                                                h.resolve_left (by simp)
                                              have hE : (tcRewriteInstrs fn loopLabel restart (.call (.declaration c) :: .localSet r :: .localGet r' :: .ret :: z :: zs')).1 =
                                                  .call (.declaration c) :: (tcRewriteInstrs fn loopLabel restart (.localSet r :: .localGet r' :: .ret :: z :: zs')).1 := by
                                                rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                                              rw [hE, hasNonTailCall_cons]
                                              exact Or.inr (ih _ (by simp +arith) _ rfl hR)
                                      | _ =>
                                          have hR := h.resolve_left (by simp)
                                          rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]; dsimp only
                                          rw [hasNonTailCall_cons]
                                          exact Or.inr (ih _ (by simp +arith) _ rfl hR)
                              | _ =>
                                  have hR := h.resolve_left (by simp)
                                  rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]; dsimp only
                                  rw [hasNonTailCall_cons]
                                  exact Or.inr (ih _ (by simp +arith) _ rfl hR)
                      | _ =>
                          have hR := h.resolve_left (by simp)
                          rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]; dsimp only
                          rw [hasNonTailCall_cons]
                          exact Or.inr (ih _ (by simp +arith) _ rfl hR)
          | _ =>
              have hR : HasNonTailCall target rest := h.resolve_left (by simp)
              rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]; dsimp only
              rw [hasNonTailCall_cons]
              exact Or.inr (ih (sizeOf rest) (by simp +arith) rest rfl hR)

private theorem bnInstrs_preserves_hasNonTailCall (rename : Name → Name) (target : Name) :
    ∀ (xs : List Instruction),
      HasNonTailCall target xs →
      HasNonTailCall (rename target) (bnInstrs rename xs) := by
  intro xs
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro h
      cases xs with
      | nil => exact False.elim (by rwa [hasNonTailCall_nil] at h)
      | cons a rest =>
          rw [hasNonTailCall_cons] at h
          cases a with
          | call tgt =>
              cases tgt with
              | declaration c =>
                  simp only [bnInstrs, hasNonTailCall_cons]
                  rcases h with hHead | hTail
                  · left
                    cases rest with
                    | nil => cases hHead
                    | cons b rest' =>
                        cases b with
                        | call bt =>
                            cases bt with
                            | runtime op =>
                                have hEq : c = target := hHead
                                simp [bnInstrs, hEq]
                            | declaration _ => cases hHead
                        | _ => cases hHead
                  · exact Or.inr (ih (sizeOf rest) (by simp +arith) rest rfl hTail)
              | runtime op =>
                  simp only [bnInstrs, hasNonTailCall_cons]
                  exact Or.inr (ih (sizeOf rest) (by simp +arith) rest rfl (h.resolve_left (by simp)))
          | block l b =>
              simp only [bnInstrs, hasNonTailCall_cons]
              rcases h with hB | hTail
              · exact Or.inl (ih (sizeOf b) (by simp +arith) b rfl hB)
              · exact Or.inr (ih (sizeOf rest) (by simp +arith) rest rfl hTail)
          | loop l b =>
              simp only [bnInstrs, hasNonTailCall_cons]
              rcases h with hB | hTail
              · exact Or.inl (ih (sizeOf b) (by simp +arith) b rfl hB)
              · exact Or.inr (ih (sizeOf rest) (by simp +arith) rest rfl hTail)
          | ifElse t e =>
              simp only [bnInstrs, hasNonTailCall_cons]
              rcases h with (hT | hE) | hTail
              · exact Or.inl (Or.inl (ih (sizeOf t) (by simp +arith) t rfl hT))
              · exact Or.inl (Or.inr (ih (sizeOf e) (by simp +arith) e rfl hE))
              · exact Or.inr (ih (sizeOf rest) (by simp +arith) rest rfl hTail)
          | localGet _ | localGetObject _ | localSet _ =>
              simp only [bnInstrs, hasNonTailCall_cons]
              exact Or.inr (ih (sizeOf rest) (by simp +arith) rest rfl (h.resolve_left (by simp)))
          | _ =>
              simp only [bnInstrs, hasNonTailCall_cons]
              exact Or.inr (ih (sizeOf rest) (by simp +arith) rest rfl (h.resolve_left (by simp)))

/-- Strict cache-global backing invariant preserved through `lower`,
`lowerWithTailCalls`, `BinaryNames.prepare`, and `installFunctions`:
every global access in `xs` references a valid cache slot `< 2 * inits.size`
whose initializer `inits[idx / 2]? = some initName` has a non-tail call
inside `fullBody`. -/
private def StrictCacheGlobalsBacked (inits : Array Name) (fullBody : List Instruction) :
    List Instruction → Prop
  | [] => True
  | i :: rest =>
      (match i with
       | .globalGet idx _ | .globalSet idx _ =>
           ∃ initName, inits[idx / 2]? = some initName ∧ HasNonTailCall initName fullBody
       | .block _ b | .loop _ b => StrictCacheGlobalsBacked inits fullBody b
       | .ifElse t e =>
           StrictCacheGlobalsBacked inits fullBody t ∧
           StrictCacheGlobalsBacked inits fullBody e
       | _ => True) ∧
      StrictCacheGlobalsBacked inits fullBody rest
termination_by xs => sizeOf xs
decreasing_by all_goals simp_wf <;> omega

private theorem strictCache_nil (inits : Array Name) (fullBody : List Instruction) :
    StrictCacheGlobalsBacked inits fullBody [] = True := by
  rw [StrictCacheGlobalsBacked]

private theorem strictCache_cons (inits : Array Name) (fullBody : List Instruction)
    (i : Instruction) (rest : List Instruction) :
    StrictCacheGlobalsBacked inits fullBody (i :: rest) =
    ((match i with
      | .globalGet idx _ | .globalSet idx _ =>
          ∃ initName, inits[idx / 2]? = some initName ∧ HasNonTailCall initName fullBody
      | .block _ b | .loop _ b => StrictCacheGlobalsBacked inits fullBody b
      | .ifElse t e =>
          StrictCacheGlobalsBacked inits fullBody t ∧
          StrictCacheGlobalsBacked inits fullBody e
      | _ => True) ∧
     StrictCacheGlobalsBacked inits fullBody rest) := by
  rw [StrictCacheGlobalsBacked.eq_def]

private theorem strictCache_mono (inits : Array Name) {b1 b2 : List Instruction}
    (hMono : ∀ nm, HasNonTailCall nm b1 → HasNonTailCall nm b2) :
    ∀ xs, StrictCacheGlobalsBacked inits b1 xs → StrictCacheGlobalsBacked inits b2 xs := by
  intro xs
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro h
      cases xs with
      | nil => rw [strictCache_nil]; trivial
      | cons i rest =>
          rw [strictCache_cons] at h ⊢
          obtain ⟨hI, hR⟩ := h
          refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest rfl hR⟩
          cases i with
          | globalGet idx k | globalSet idx k =>
              obtain ⟨nm, hAt, hCall⟩ := hI; exact ⟨nm, hAt, hMono nm hCall⟩
          | block _ b | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl hI
          | ifElse t e => exact ⟨ih (sizeOf t) (by simp +arith) t rfl hI.1, ih (sizeOf e) (by simp +arith) e rfl hI.2⟩
          | _ => trivial

private theorem strictCache_append (inits : Array Name) (fullBody : List Instruction)
    (xs ys : List Instruction) :
    StrictCacheGlobalsBacked inits fullBody xs →
    StrictCacheGlobalsBacked inits fullBody ys →
    StrictCacheGlobalsBacked inits fullBody (xs ++ ys) := by
  induction xs with
  | nil => intro _ hy; exact hy
  | cons a rest ih =>
      intro h hy
      rw [strictCache_cons] at h
      rw [List.cons_append, strictCache_cons]
      exact ⟨h.1, ih h.2 hy⟩

private theorem strictCache_of_noGlobalAccess (inits : Array Name) (fullBody : List Instruction) :
    ∀ xs, xs.all noGlobalAccessBool = true → StrictCacheGlobalsBacked inits fullBody xs := by
  intro xs
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro h
      cases xs with
      | nil => rw [strictCache_nil]; trivial
      | cons i rest =>
          rw [strictCache_cons]
          simp only [List.all_cons, Bool.and_eq_true] at h
          refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest rfl h.2⟩
          cases i with
          | globalGet _ _ | globalSet _ _ => simp [noGlobalAccessBool] at h
          | block _ b | loop _ b =>
              exact ih (sizeOf b) (by simp +arith) b rfl (by simpa [noGlobalAccessBool] using h.1)
          | ifElse t e =>
              simp only [noGlobalAccessBool, Bool.and_eq_true] at h
              exact ⟨ih (sizeOf t) (by simp +arith) t rfl h.1.1,
                     ih (sizeOf e) (by simp +arith) e rfl h.1.2⟩
          | _ => trivial

private theorem noGlobalAccess_append (xs ys : List Instruction) :
    xs.all noGlobalAccessBool = true → ys.all noGlobalAccessBool = true →
    (xs ++ ys).all noGlobalAccessBool = true := by
  intro hx hy; simp [List.all_append, hx, hy]

private theorem noGlobalAccess_compileArg (ctx : Fir.Wasm.Context) (arg : LCNF.Arg .impure)
    (instrs : List Instruction) (k : AbiKind)
    (h : Fir.Wasm.compileArg ctx arg = .ok (instrs, k)) :
    instrs.all noGlobalAccessBool = true := by
  unfold Fir.Wasm.compileArg at h
  cases arg with
  | erased => simp at h; rcases h with ⟨rfl, _⟩; simp [noGlobalAccessBool]
  | type _ hImp => nomatch hImp
  | fvar id =>
      dsimp only at h
      cases hF : findLocalKind? ctx.localKinds id <;> rw [hF] at h
      · cases h
      · injection h with hP; obtain ⟨rfl, _⟩ := Prod.mk.inj hP; simp [noGlobalAccessBool]

private theorem noGlobalAccess_compileArgs (ctx : Fir.Wasm.Context) (args : Array (LCNF.Arg .impure))
    (instrs : List Instruction) (ks : Array AbiKind)
    (h : Fir.Wasm.compileArgs ctx args = .ok (instrs, ks)) :
    instrs.all noGlobalAccessBool = true := by
  unfold Fir.Wasm.compileArgs at h
  rw [← Array.foldlM_toList] at h
  have go : ∀ (xs : List (LCNF.Arg .impure)) (acc : List Instruction) (aks : Array AbiKind),
      acc.all noGlobalAccessBool = true →
      xs.foldlM (init := (acc, aks)) (fun (instructions, kinds) argument => do
        let (compiled, kind) ← Fir.Wasm.compileArg ctx argument
        return (instructions ++ compiled, kinds.push kind)) = .ok (instrs, ks) →
      instrs.all noGlobalAccessBool = true := by
    intro xs; induction xs with
    | nil =>
        intro acc aks hAcc hF; simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hF
        rw [← hF.1]; exact hAcc
    | cons a rest ih =>
        intro acc aks hAcc hF
        simp only [List.foldlM_cons, Bind.bind, Except.bind, pure, Except.pure] at hF
        cases hA : Fir.Wasm.compileArg ctx a with
        | error _ => rw [hA] at hF; cases hF
        | ok p =>
            rw [hA] at hF
            exact ih _ _ (noGlobalAccess_append _ _ hAcc (noGlobalAccess_compileArg ctx a p.1 p.2 hA)) hF
  exact go args.toList [] #[] rfl h

private theorem noGlobalAccess_compileClosureCandidateChainFrom (final : List Instruction)
    (cands : List (List Instruction × List Instruction))
    (hF : final.all noGlobalAccessBool = true)
    (hC : ∀ p ∈ cands, p.1.all noGlobalAccessBool = true ∧ p.2.all noGlobalAccessBool = true) :
    (Fir.Wasm.compileClosureCandidateChainFrom final cands).all noGlobalAccessBool = true := by
  induction cands with
  | nil => exact hF
  | cons p rest ih =>
      unfold Fir.Wasm.compileClosureCandidateChainFrom
      rw [List.foldr_cons]
      have hP := hC p List.mem_cons_self
      have hR := ih (fun q hq => hC q (List.mem_cons_of_mem _ hq))
      unfold Fir.Wasm.compileClosureCandidateChainFrom at hR
      exact noGlobalAccess_append _ _ hP.1 (by simp [noGlobalAccessBool, hP.2, hR])

private theorem noGlobalAccess_compileFixedClosureFields (closureId : FVarId)
    (target : LCNF.Decl .impure) (arity fixed : Nat) (paramKinds : Array AbiKind) :
    (Fir.Wasm.compileFixedClosureFields closureId target arity fixed paramKinds).all noGlobalAccessBool = true := by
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
        first | (subst hk; simp [noGlobalAccessBool]) | (rcases hk with rfl | rfl <;> simp [noGlobalAccessBool])

private theorem noGlobalAccess_compileClosureCandidateAt
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argCode : List Instruction) (argKinds : Array AbiKind)
    (target : LCNF.Decl .impure) (paramKinds : Array AbiKind) (fixed : Nat)
    (hArg : argCode.all noGlobalAccessBool = true)
    (p : List Instruction × List Instruction)
    (h : Fir.Wasm.compileClosureCandidateAt declId closureId resultKind argCode argKinds
      target paramKinds fixed = some p) :
    p.1.all noGlobalAccessBool = true ∧ p.2.all noGlobalAccessBool = true := by
  unfold Fir.Wasm.compileClosureCandidateAt at h
  dsimp only at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · split at h; · cases h
    injection h with hEq; subst hEq
    refine ⟨by simp [noGlobalAccessBool], noGlobalAccess_append _ _ (noGlobalAccess_append _ _
      (noGlobalAccess_compileFixedClosureFields _ _ _ _ _) hArg) (by simp [noGlobalAccessBool])⟩
  · cases hRes : Fir.Wasm.effectiveDeclarationResultKind? target with
    | none => rw [hRes] at h; cases h
    | some rk =>
        rw [hRes] at h; simp only [Bind.bind, Option.bind] at h
        split at h; · cases h
        injection h with hEq; subst hEq
        refine ⟨by simp [noGlobalAccessBool], noGlobalAccess_append _ _ (noGlobalAccess_append _ _
          (noGlobalAccess_compileFixedClosureFields _ _ _ _ _) hArg) (by simp [noGlobalAccessBool])⟩

private theorem noGlobalAccess_compileClosureDispatch
    (ctx : Fir.Wasm.Context) (declId closureId : FVarId) (resultKind : AbiKind)
    (argCode : List Instruction) (argKinds : Array AbiKind)
    (hArg : argCode.all noGlobalAccessBool = true) :
    (Fir.Wasm.compileClosureDispatch ctx declId closureId resultKind argCode argKinds).all noGlobalAccessBool = true := by
  unfold Fir.Wasm.compileClosureDispatch
  apply noGlobalAccess_append _ _ _ (by simp [noGlobalAccessBool])
  apply noGlobalAccess_compileClosureCandidateChainFrom
  · unfold Fir.Wasm.compileClosureFallback
    split
    · apply noGlobalAccess_append _ _ (noGlobalAccess_append _ _ (by simp [noGlobalAccessBool]) ?_) (by simp [noGlobalAccessBool])
      rw [List.all_eq_true]; intro i hi
      rw [List.mem_map] at hi; obtain ⟨⟨inst, k⟩, hMem, rfl⟩ := hi
      dsimp only; split
      · simp [noGlobalAccessBool]
      · exact List.all_eq_true.mp hArg inst (List.of_mem_zip hMem).1
    · simp [noGlobalAccessBool]
  · intro p hp
    rw [List.mem_flatMap] at hp; obtain ⟨target, _, hT⟩ := hp
    unfold Fir.Wasm.compileClosureCandidatesForTarget at hT
    cases hPK : Fir.Wasm.declarationParameterKinds? ctx.program target with
    | none => rw [hPK] at hT; cases hT
    | some pks =>
        rw [hPK] at hT; dsimp only at hT
        split at hT; · cases hT
        rw [List.mem_filterMap] at hT; obtain ⟨fixed, _, hAt⟩ := hT
        exact noGlobalAccess_compileClosureCandidateAt _ _ _ _ _ _ _ _ hArg p hAt

private theorem noGlobalAccess_applyFunction (program : Fir.LeanIR.ImpureProgram)
    (targets : Array (LCNF.Decl .impure)) (n : Nat) :
    (Fir.Wasm.applyFunction program targets n).body.all noGlobalAccessBool = true := by
  unfold Fir.Wasm.applyFunction
  dsimp only
  apply noGlobalAccess_append _ _ _ (by simp [noGlobalAccessBool])
  rw [Fir.Wasm.compileClosureCandidateChain_eq]
  apply noGlobalAccess_compileClosureCandidateChainFrom _ _ (by simp [noGlobalAccessBool])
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
          have hArgNG : ak.1.all noGlobalAccessBool = true := by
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
                    ∀ r ∈ ys, noGlobalAccessBool r.1 = true := by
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
                                split at h1; · injection h1 with hE; rw [← hE]; simp [noGlobalAccessBool]
                                split at h1; · injection h1 with hE; rw [← hE]; simp [noGlobalAccessBool]
                                cases h1
                              · exact ih v2 h2 r hr'
                exact hMemP _ pairs hM q hq
          have hExcessNG : ∀ k, (Fir.Wasm.applyExcess n k).all noGlobalAccessBool = true := by
            intro k; unfold Fir.Wasm.applyExcess
            apply noGlobalAccess_append _ _ (noGlobalAccess_append _ _ (by simp [noGlobalAccessBool]) ?_) (by simp [noGlobalAccessBool])
            rw [List.all_eq_true]; intro i hi; rw [List.mem_map] at hi; obtain ⟨_, _, rfl⟩ := hi; simp [noGlobalAccessBool]
          split at hAt
          · cases hC : Fir.Wasm.compileClosureCandidateAt Fir.Wasm.applyErasedId Fir.Wasm.applyClosureId .erased
                ak.1 ak.2 target pks fixed with
            | none => rw [hC] at hAt; cases hAt
            | some q =>
                rw [hC] at hAt; dsimp only at hAt
                have hQ := noGlobalAccess_compileClosureCandidateAt _ _ _ _ _ _ _ _ hArgNG q hC
                split at hAt <;> (injection hAt with hEq; rw [← hEq])
                · exact ⟨hQ.1, noGlobalAccess_append _ _ (noGlobalAccess_append _ _ hQ.2 (by simp [noGlobalAccessBool])) (hExcessNG _)⟩
                · exact ⟨hQ.1, noGlobalAccess_append _ _ hQ.2 (by simp [noGlobalAccessBool])⟩
          · cases hC : Fir.Wasm.compileClosureCandidateAt Fir.Wasm.applyResultId Fir.Wasm.applyClosureId .tobject
                ak.1 ak.2 target pks fixed with
            | none => rw [hC] at hAt; cases hAt
            | some q =>
                rw [hC] at hAt; dsimp only at hAt
                have hQ := noGlobalAccess_compileClosureCandidateAt _ _ _ _ _ _ _ _ hArgNG q hC
                split at hAt <;> (injection hAt with hEq; rw [← hEq])
                · exact ⟨hQ.1, noGlobalAccess_append _ _ hQ.2 (hExcessNG _)⟩
                · exact hQ

private theorem noGlobalAccess_compileDeclarationArgument (ctx : Fir.Wasm.Context)
    (param : LCNF.Param .impure) (arg : LCNF.Arg .impure)
    (instrs : List Instruction) (k : AbiKind)
    (h : Fir.Wasm.compileDeclarationArgument ctx param arg = .ok (instrs, k)) :
    instrs.all noGlobalAccessBool = true := by
  unfold Fir.Wasm.compileDeclarationArgument at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  cases hA : Fir.Wasm.compileArg ctx arg with
  | error _ => rw [hA] at h; cases h
  | ok p =>
      rw [hA] at h
      cases hK : Fir.Wasm.checkedAbiKind? param.type with
      | error _ => rw [hK] at h; cases h
      | ok ok? =>
          rw [hK] at h
          cases ok? with
          | none =>
              injection h with hE; obtain ⟨rfl, _⟩ := Prod.mk.inj hE
              simp [noGlobalAccessBool]
          | some _ =>
              injection h with hE; obtain ⟨rfl, _⟩ := Prod.mk.inj hE
              exact noGlobalAccess_compileArg ctx arg p.1 p.2 hA

private theorem noGlobalAccess_compileDeclarationArguments (ctx : Fir.Wasm.Context)
    (target : LCNF.Decl .impure) (args : Array (LCNF.Arg .impure))
    (q : List Instruction × Array AbiKind)
    (h : Fir.Wasm.compileDeclarationArguments ctx target args = .ok q) :
    q.1.all noGlobalAccessBool = true := by
  unfold Fir.Wasm.compileDeclarationArguments at h
  split at h; · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  let step : List Instruction × Array AbiKind → LCNF.Param .impure × LCNF.Arg .impure →
      Except Fir.Wasm.CompileError (List Instruction × Array AbiKind) :=
    fun (instructions, kinds) pair => do
      let expected ← Fir.Wasm.checkedDeclarationParamKind ctx.program target pair.fst
      let (argument, actual) ← Fir.Wasm.compileDeclarationArgument ctx pair.fst pair.snd
      unless actual.leanCompatible expected do
        throw (Fir.Wasm.CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
      return (instructions ++ argument, kinds.push actual)
  change (target.params.zip args).foldlM (init := ([], #[])) step = .ok q at h
  rw [← Array.foldlM_toList] at h
  have go : ∀ (xs : List (LCNF.Param .impure × LCNF.Arg .impure)) (acc : List Instruction) (aks : Array AbiKind),
      acc.all noGlobalAccessBool = true →
      xs.foldlM (init := (acc, aks)) step = .ok q →
      q.1.all noGlobalAccessBool = true := by
    intro xs; induction xs with
    | nil =>
        intro acc aks hAcc hF
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
        rw [← hF]; exact hAcc
    | cons pr tl ih =>
        intro acc aks hAcc hF
        rw [List.foldlM_cons] at hF
        have hStep : ∀ (p : List Instruction × Array AbiKind),
            step (acc, aks) pr = .ok p → p.1.all noGlobalAccessBool = true := by
          intro p hS
          simp only [step, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hS
          cases hE : Fir.Wasm.checkedDeclarationParamKind ctx.program target pr.fst with
          | error _ => rw [hE] at hS; cases hS
          | ok exp =>
              rw [hE] at hS
              cases hC : Fir.Wasm.compileDeclarationArgument ctx pr.fst pr.snd with
              | error _ => rw [hC] at hS; cases hS
              | ok cp =>
                  rw [hC] at hS; dsimp only at hS; split at hS
                  · injection hS with hEq; rw [← hEq]
                    exact noGlobalAccess_append _ _ hAcc
                      (noGlobalAccess_compileDeclarationArgument ctx pr.fst pr.snd cp.1 cp.2 hC)
                  · cases hS
        cases hS : step (acc, aks) pr with
        | error _ => simp only [hS, Bind.bind, Except.bind] at hF; cases hF
        | ok nxt =>
            simp only [hS, Bind.bind, Except.bind] at hF
            exact ih nxt.1 nxt.2 (hStep nxt hS) hF
  exact go (target.params.zip args).toList [] #[] rfl h

private theorem noGlobalAccess_compilePartialArgument (ctx : Fir.Wasm.Context)
    (param : LCNF.Param .impure) (expected : AbiKind) (arg : LCNF.Arg .impure)
    (instrs : List Instruction) (k : AbiKind)
    (h : Fir.Wasm.compilePartialArgument ctx param expected arg = .ok (instrs, k)) :
    instrs.all noGlobalAccessBool = true := by
  unfold Fir.Wasm.compilePartialArgument at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hA : Fir.Wasm.compileDeclarationArgument ctx param arg with
  | error _ => rw [hA] at h; cases h
  | ok p =>
      rw [hA] at h; dsimp only at h; split at h; · cases h
      injection h with hE; obtain ⟨rfl, _⟩ := Prod.mk.inj hE
      exact noGlobalAccess_compileDeclarationArgument ctx param arg p.1 p.2 hA

private theorem noGlobalAccess_compilePartialArguments (ctx : Fir.Wasm.Context)
    (target : LCNF.Decl .impure) (args : Array (LCNF.Arg .impure))
    (q : List Instruction × Array AbiKind)
    (h : Fir.Wasm.compilePartialArguments ctx target args = .ok q) :
    q.1.all noGlobalAccessBool = true := by
  unfold Fir.Wasm.compilePartialArguments at h
  split at h; · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  cases hPK : Fir.Wasm.checkedDeclarationParameterKinds ctx.program target with
  | error _ => simp only [hPK, Bind.bind, Except.bind] at h; cases h
  | ok pks =>
      simp only [hPK, Bind.bind, Except.bind] at h
      let step : List Instruction × Array AbiKind → (LCNF.Param .impure × LCNF.Arg .impure) × AbiKind →
          Except Fir.Wasm.CompileError (List Instruction × Array AbiKind) :=
        fun (instructions, kinds) pair => do
          let (argument, kind) ← Fir.Wasm.compilePartialArgument ctx pair.fst.fst pair.snd pair.fst.snd
          return (instructions ++ argument, kinds.push kind)
      change (((target.params.extract 0 args.size).zip args).zip (pks.extract 0 args.size)).foldlM
          (init := ([], #[])) step = .ok q at h
      rw [← Array.foldlM_toList] at h
      have go : ∀ (xs : List ((LCNF.Param .impure × LCNF.Arg .impure) × AbiKind))
          (acc : List Instruction) (aks : Array AbiKind),
          acc.all noGlobalAccessBool = true →
          xs.foldlM (init := (acc, aks)) step = .ok q →
          q.1.all noGlobalAccessBool = true := by
        intro xs; induction xs with
        | nil =>
            intro acc aks hAcc hF
            simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
            rw [← hF]; exact hAcc
        | cons pr tl ih =>
            intro acc aks hAcc hF
            rw [List.foldlM_cons] at hF
            cases hS : step (acc, aks) pr with
            | error _ => simp only [hS, Bind.bind, Except.bind] at hF; cases hF
            | ok nxt =>
                simp only [hS, Bind.bind, Except.bind] at hF
                have hNxt : nxt.1.all noGlobalAccessBool = true := by
                  simp only [step, Bind.bind, Except.bind, pure, Except.pure] at hS
                  cases hC : Fir.Wasm.compilePartialArgument ctx pr.fst.fst pr.snd pr.fst.snd with
                  | error _ => rw [hC] at hS; cases hS
                  | ok cp =>
                      rw [hC] at hS; injection hS with hEq; rw [← hEq]
                      exact noGlobalAccess_append _ _ hAcc
                        (noGlobalAccess_compilePartialArgument ctx pr.fst.fst pr.snd pr.fst.snd cp.1 cp.2 hC)
                exact ih nxt.1 nxt.2 hNxt hF
      exact go (((target.params.extract 0 args.size).zip args).zip (pks.extract 0 args.size)).toList [] #[] rfl h

private theorem strictCache_of_compileLetValue (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure)
    (instrs : List Instruction) (h : Fir.Wasm.compileLetValue ctx decl = .ok instrs) :
    StrictCacheGlobalsBacked ctx.cachedDeclarations instrs instrs := by
  have hGetNG : ∀ id inst k, Fir.Wasm.getLocal ctx id = .ok (inst, k) → noGlobalAccessBool inst = true := by
    intro id inst k hG; unfold Fir.Wasm.getLocal at hG
    cases hF : findLocalKind? ctx.localKinds id <;> rw [hF] at hG
    · cases hG
    · injection hG with hP; obtain ⟨rfl, _⟩ := Prod.mk.inj hP; simp [noGlobalAccessBool]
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
            apply strictCache_of_noGlobalAccess
            cases l <;> simp [Fir.Wasm.compileLiteral, noGlobalAccessBool]
          · cases h
      | erased =>
          rw [hVal] at h; dsimp only at h; injection h with hEq; rw [← hEq]
          exact strictCache_of_noGlobalAccess _ _ _ (by simp [noGlobalAccessBool])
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
                    exact strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG])
                  · injection h with hEq; rw [← hEq]
                    exact strictCache_of_noGlobalAccess _ _ _
                      (noGlobalAccess_compileClosureDispatch _ _ _ _ _ _ (noGlobalAccess_compileArgs _ _ _ _ hA))
      | ctor info args =>
          rw [hVal] at h; dsimp only at h; split at h
          · cases hA : Fir.Wasm.compileArgs ctx args with
            | error _ => rw [hA] at h; cases h
            | ok q =>
                rw [hA] at h; injection h with hEq; rw [← hEq]
                exact strictCache_of_noGlobalAccess _ _ _
                  (noGlobalAccess_append _ _ (noGlobalAccess_compileArgs _ _ _ _ hA) (by simp [noGlobalAccessBool]))
          · cases h
      | oproj idx id =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; injection h with hEq; rw [← hEq]
              exact strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG, noGlobalAccessBool])
      | uproj idx id =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; dsimp only at h; split at h
              · injection h with hEq; rw [← hEq]
                exact strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG, noGlobalAccessBool])
              · cases h
      | sproj w off id =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; injection h with hEq; rw [← hEq]
              exact strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG, noGlobalAccessBool])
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
                        have hSlotAt : ctx.cachedDeclarations[slot]? = some name := by
                          obtain ⟨hLt, hEqB, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hCI
                          rw [Array.getElem?_eq_getElem hLt]
                          exact congrArg some (beq_iff_eq.mp hEqB)
                        have hDiv1 : (2 * slot) / 2 = slot := by omega
                        have hDiv2 : (2 * slot + 1) / 2 = slot := by omega
                        have hCall : HasNonTailCall name
                            [.globalGet (2 * slot) .uint32,
                             .ifElse [] [.call (.declaration name), .call (.runtime (.cacheSet name trk)),
                               .globalSet (2 * slot + 1) trk, .i32Const .uint32 1,
                               .globalSet (2 * slot) .uint32],
                             .globalGet (2 * slot + 1) trk] := by
                          simp [hasNonTailCall_nil, hasNonTailCall_cons]
                        simp only [strictCache_nil, strictCache_cons]
                        refine ⟨⟨name, by rw [hDiv1]; exact hSlotAt, hCall⟩,
                          ⟨trivial, ⟨trivial, trivial, ⟨name, by rw [hDiv2]; exact hSlotAt, hCall⟩, trivial,
                            ⟨name, by rw [hDiv1]; exact hSlotAt, hCall⟩, trivial⟩⟩,
                          ⟨name, by rw [hDiv2]; exact hSlotAt, hCall⟩, trivial⟩
              · cases hDA : Fir.Wasm.compileDeclarationArguments ctx target args with
                | error _ => rw [hDA] at h; cases h
                | ok q =>
                    rw [hDA] at h; injection h with hEq; rw [← hEq]
                    exact strictCache_of_noGlobalAccess _ _ _
                      (noGlobalAccess_append _ _ (noGlobalAccess_compileDeclarationArguments ctx target args q hDA)
                        (by simp [noGlobalAccessBool]))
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
                  exact strictCache_of_noGlobalAccess _ _ _
                    (noGlobalAccess_append _ _ (noGlobalAccess_compilePartialArguments ctx target args q hPA)
                      (by simp [noGlobalAccessBool]))
      | reset cnt id =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; injection h with hEq; rw [← hEq]
              exact strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG, noGlobalAccessBool])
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
                  have hA' := noGlobalAccess_append _ _ (noGlobalAccess_compileArgs _ _ _ _ hA)
                    (by simp [noGlobalAccessBool] : ([Instruction.call (.runtime (.reuse info uh q.snd rk))]).all noGlobalAccessBool = true)
                  exact strictCache_of_noGlobalAccess _ _ _ (by simp [List.all_cons, hGetNG _ _ _ hG, hA'])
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
                  exact strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG, noGlobalAccessBool])
      | unbox id =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; injection h with hEq; rw [← hEq]
              exact strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG, noGlobalAccessBool])
      | isShared id =>
          rw [hVal] at h; dsimp only at h
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at h; cases h
          | ok p =>
              rw [hG] at h; dsimp only at h; split at h
              · injection h with hEq; rw [← hEq]
                exact strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG, noGlobalAccessBool])
              · cases h

private theorem noGlobalAccess_compileJump (ctx : Fir.Wasm.Context) (fvarId : FVarId)
    (args : Array (LCNF.Arg .impure)) (instrs : List Instruction)
    (h : Fir.Wasm.compileJump ctx fvarId args = .ok instrs) :
    instrs.all noGlobalAccessBool = true := by
  unfold Fir.Wasm.compileJump at h
  cases hJ : Fir.Wasm.findJoinPoint? ctx.joins fvarId with
  | none => simp only [hJ, throw, throwThe, MonadExceptOf.throw] at h; cases h
  | some decl =>
      simp only [hJ] at h
      split at h; · simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h; cases h
      let step : List Instruction → LCNF.Param .impure × LCNF.Arg .impure → Except Fir.Wasm.CompileError (List Instruction) :=
        fun instructions pair => do
          let expected ← Fir.Wasm.checkedJoinParamKind decl pair.fst
          let (argument, actual) ← match pair.snd, expected with
            | .erased, AbiKind.object => pure ([Instruction.i32Const AbiKind.object 0], AbiKind.object)
            | arg@(.fvar fvarId), AbiKind.object =>
                let compiled@(_, actual) ← Fir.Wasm.compileArg ctx arg
                if actual == AbiKind.tobject && Fir.Wasm.guardedObjectJoinParam decl pair.fst then
                  pure ([Instruction.localGetObject fvarId], AbiKind.object)
                else pure compiled
            | arg, _ => Fir.Wasm.compileArg ctx arg
          unless actual.leanCompatible expected do
            throw (Fir.Wasm.CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI")
          return instructions ++ argument
      change (do
        let arguments ← (decl.params.zip args).foldlM (init := []) step
        let assignments := decl.params.toList.reverse.map fun (param : LCNF.Param .impure) => Instruction.localSet param.fvarId
        return arguments ++ assignments ++ [Instruction.br fvarId]) = .ok instrs at h
      cases hFold : (decl.params.zip args).foldlM (init := ([] : List Instruction)) step with
      | error _ => simp only [hFold, Bind.bind, Except.bind] at h; cases h
      | ok argInstrs =>
          simp only [hFold, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h; rw [← h]
          have hArgNG : argInstrs.all noGlobalAccessBool = true := by
            rw [← Array.foldlM_toList] at hFold
            have go : ∀ (xs : List (LCNF.Param .impure × LCNF.Arg .impure)) (acc : List Instruction),
                acc.all noGlobalAccessBool = true →
                xs.foldlM (init := acc) step = .ok argInstrs →
                argInstrs.all noGlobalAccessBool = true := by
              intro xs; induction xs with
              | nil => intro acc hAcc hF; simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF; rw [← hF]; exact hAcc
              | cons pr tl ih =>
                  intro acc hAcc hF
                  rw [List.foldlM_cons] at hF
                  cases hS : step acc pr with
                  | error _ => simp only [hS, Bind.bind, Except.bind] at hF; cases hF
                  | ok nxt =>
                      simp only [hS, Bind.bind, Except.bind] at hF
                      have hNxt : nxt.all noGlobalAccessBool = true := by
                        simp only [step, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hS
                        cases hE : Fir.Wasm.checkedJoinParamKind decl pr.fst with
                        | error _ => rw [hE] at hS; cases hS
                        | ok exp =>
                            rw [hE] at hS; dsimp only at hS
                            cases hSnd : pr.snd with
                            | type _ hImp => nomatch hImp
                            | erased =>
                                cases hExp : exp <;> simp only [hSnd, hExp] at hS
                                all_goals
                                  first
                                  | (split at hS
                                     · injection hS with hEq'; rw [← hEq']
                                       exact noGlobalAccess_append _ _ hAcc (by simp [noGlobalAccessBool])
                                     · cases hS)
                                  | (cases hCA : Fir.Wasm.compileArg ctx .erased with
                                     | error _ => rw [hCA] at hS; cases hS
                                     | ok p' =>
                                         rw [hCA] at hS; dsimp only at hS; split at hS
                                         · injection hS with hEq'; rw [← hEq']
                                           exact noGlobalAccess_append _ _ hAcc (noGlobalAccess_compileArg ctx _ p'.1 p'.2 hCA)
                                         · cases hS)
                            | fvar fid =>
                                cases hExp : exp <;> simp only [hSnd, hExp] at hS
                                all_goals
                                  cases hCA : Fir.Wasm.compileArg ctx (.fvar fid) with
                                  | error _ => rw [hCA] at hS; cases hS
                                  | ok p' =>
                                      rw [hCA] at hS; dsimp only at hS
                                      first
                                      | (split at hS
                                         · split at hS
                                           · injection hS with hEq'; rw [← hEq']
                                             exact noGlobalAccess_append _ _ hAcc (by simp [noGlobalAccessBool])
                                           · cases hS
                                         · split at hS
                                           · injection hS with hEq'; rw [← hEq']
                                             exact noGlobalAccess_append _ _ hAcc (noGlobalAccess_compileArg ctx _ p'.1 p'.2 hCA)
                                           · cases hS)
                                      | (split at hS
                                         · injection hS with hEq'; rw [← hEq']
                                           exact noGlobalAccess_append _ _ hAcc (noGlobalAccess_compileArg ctx _ p'.1 p'.2 hCA)
                                         · cases hS)
                      exact ih nxt hNxt hF
            exact go (decl.params.zip args).toList [] rfl hFold
          have hAssNG : (decl.params.toList.reverse.map fun p => Instruction.localSet p.fvarId).all noGlobalAccessBool = true := by
            rw [List.all_eq_true]; intro i hi; rw [List.mem_map] at hi; obtain ⟨_, _, rfl⟩ := hi; simp [noGlobalAccessBool]
          exact noGlobalAccess_append _ _ (noGlobalAccess_append _ _ hArgNG hAssNG) (by simp [noGlobalAccessBool])

private theorem strictCache_of_compileCodeCore (code : LCNF.Code .impure) :
    ∀ (ctx : Fir.Wasm.Context) (instrs : List Instruction),
      Fir.Wasm.compileCodeCore ctx code = some (.ok instrs) →
      StrictCacheGlobalsBacked ctx.cachedDeclarations instrs instrs := by
  have hOkEq : ∀ {a b : List Instruction},
      (some (.ok a) : Fir.Wasm.CompileM (List Instruction)) = some (.ok b) → a = b :=
    fun h => Except.ok.inj (Option.some.inj h)
  have hErrNe : ∀ {e} {b : List Instruction},
      (some (.error e) : Fir.Wasm.CompileM (List Instruction)) = some (.ok b) → False :=
    fun h => by cases Option.some.inj h
  induction hSz : sizeOf code using Nat.strongRecOn generalizing code with
  | _ sz ihCode =>
      subst hSz; intro ctx instrs hCore
      have hGetNG : ∀ id inst k, Fir.Wasm.getLocal ctx id = .ok (inst, k) → noGlobalAccessBool inst = true := by
        intro id inst k hG; unfold Fir.Wasm.getLocal at hG
        cases hF : findLocalKind? ctx.localKinds id <;> rw [hF] at hG
        · cases hG
        · injection hG with hP; obtain ⟨rfl, _⟩ := Prod.mk.inj hP; simp [noGlobalAccessBool]
      rw [Fir.Wasm.compileCodeCore.eq_def] at hCore
      cases code with
      | «let» decl cont =>
          simp only [Fir.Wasm.liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont, Option.bind, ExceptT.mk, pure, ExceptT.pure] at hCore
          cases hLV : Fir.Wasm.compileLetValue ctx decl with
          | error _ => rw [hLV] at hCore; exact False.elim (hErrNe hCore)
          | ok vInstrs =>
              rw [hLV] at hCore
              cases hCont : Fir.Wasm.compileCodeCore ctx cont with
              | none => rw [hCont] at hCore; cases hCore
              | some r =>
                  rw [hCont] at hCore
                  cases r with
                  | error _ => exact False.elim (hErrNe hCore)
                  | ok rest =>
                      have hEq := hOkEq hCore; rw [← hEq]
                      have hV := strictCache_of_compileLetValue ctx decl vInstrs hLV
                      have hR := ihCode (sizeOf cont) (by simp +arith) cont rfl ctx rest hCont
                      have hV' := strictCache_mono ctx.cachedDeclarations
                        (b2 := vInstrs ++ [.localSet decl.fvarId] ++ rest)
                        (fun nm h => hasNonTailCall_append nm (vInstrs ++ [.localSet decl.fvarId]) rest
                          (Or.inl (hasNonTailCall_append nm vInstrs [.localSet decl.fvarId] (Or.inl h)))) vInstrs hV
                      have hR' := strictCache_mono ctx.cachedDeclarations
                        (b2 := vInstrs ++ [.localSet decl.fvarId] ++ rest)
                        (fun nm h => hasNonTailCall_append nm (vInstrs ++ [.localSet decl.fvarId]) rest (Or.inr h)) rest hR
                      exact strictCache_append _ _ _ _
                        (strictCache_append _ _ _ _ hV' (by simp [strictCache_nil, strictCache_cons])) hR'
      | «fun» _ _ imp => nomatch imp
      | jp decl cont =>
          simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.mk, pure, ExceptT.pure] at hCore
          let ctx' : Fir.Wasm.Context := { ctx with joins := (decl.fvarId, decl) :: ctx.joins }
          cases hE : Fir.Wasm.compileCodeCore ctx' cont with
          | none => rw [hE] at hCore; cases hCore
          | some re =>
              rw [hE] at hCore
              cases re with
              | error _ => simp only [ExceptT.bindCont, pure] at hCore; exact False.elim (hErrNe hCore)
              | ok entryInstrs =>
                  simp only [ExceptT.bindCont] at hCore
                  cases hB : Fir.Wasm.compileCodeCore ctx' decl.value with
                  | none => rw [hB] at hCore; cases hCore
                  | some rb =>
                      rw [hB] at hCore
                      cases rb with
                      | error _ => simp only [ExceptT.bindCont, pure] at hCore; exact False.elim (hErrNe hCore)
                      | ok bodyInstrs =>
                          simp only [ExceptT.bindCont] at hCore
                          have hEq := hOkEq hCore; rw [← hEq]
                          have hES := ihCode (sizeOf cont) (by simp +arith) cont rfl ctx' entryInstrs hE
                          have hBS := ihCode (sizeOf decl.value) (by cases decl; simp +arith [LCNF.FunDecl.value]) decl.value rfl ctx' bodyInstrs hB
                          have hES' := strictCache_mono ctx.cachedDeclarations
                            (b2 := [.block decl.fvarId entryInstrs] ++ bodyInstrs)
                            (fun nm h => by simp only [List.singleton_append, hasNonTailCall_cons]; exact Or.inl h) entryInstrs hES
                          have hBS' := strictCache_mono ctx.cachedDeclarations
                            (b2 := [.block decl.fvarId entryInstrs] ++ bodyInstrs)
                            (fun nm h => by simp only [List.singleton_append, hasNonTailCall_cons]; exact Or.inr h) bodyInstrs hBS
                          rw [List.singleton_append, strictCache_cons]
                          exact ⟨hES', hBS'⟩
      | jmp fvarId args =>
          exact strictCache_of_noGlobalAccess _ _ _
            (noGlobalAccess_compileJump ctx fvarId args instrs (Option.some.inj hCore))
      | cases cs =>
          simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.mk] at hCore
          have hAltLt : ∀ a ∈ cs.alts.toList, sizeOf a < sizeOf (LCNF.Code.cases cs) := by
            intro a ha
            cases cs with
            | mk tn rt d alts =>
                cases alts with
                | mk l =>
                    change a ∈ l at ha
                    have h1 := List.sizeOf_lt_of_mem ha
                    simp +arith at h1 ⊢; omega
          cases hFB : Fir.Wasm.compileCaseFallbackWithM (Fir.Wasm.compileCodeCore ctx) cs.alts.toList with
          | none => rw [hFB] at hCore; cases hCore
          | some rfb =>
              rw [hFB] at hCore
              cases rfb with
              | error _ => simp only [ExceptT.bindCont, pure] at hCore; exact False.elim (hErrNe hCore)
              | ok fb =>
                  simp only [ExceptT.bindCont] at hCore
                  have hFBS : StrictCacheGlobalsBacked ctx.cachedDeclarations fb fb := by
                    unfold Fir.Wasm.compileCaseFallbackWithM at hFB
                    cases hFind : cs.alts.toList.find? Fir.Wasm.isDefaultAlt with
                    | none =>
                        rw [hFind] at hFB
                        simp only [pure, ExceptT.pure, ExceptT.mk] at hFB
                        have hEq := hOkEq hFB; rw [← hEq]
                        exact strictCache_of_noGlobalAccess _ _ _ (by simp [noGlobalAccessBool])
                    | some alt =>
                        rw [hFind] at hFB
                        have hAltMem : alt ∈ cs.alts.toList := List.mem_of_find?_eq_some hFind
                        cases alt with
                        | alt _ _ _ imp => nomatch imp
                        | ctorAlt _ _ =>
                            simp only [pure, ExceptT.pure, ExceptT.mk] at hFB
                            have hEq := hOkEq hFB; rw [← hEq]
                            exact strictCache_of_noGlobalAccess _ _ _ (by simp [noGlobalAccessBool])
                        | default code =>
                            have hLt : sizeOf code < sizeOf (LCNF.Code.cases cs) :=
                              Nat.lt_trans (by simp +arith) (hAltLt _ hAltMem)
                            exact ihCode (sizeOf code) hLt code rfl ctx fb hFB
                  have hChain : ∀ (alts : List (LCNF.Alt .impure)) (res : List Instruction),
                      (∀ a ∈ alts, a ∈ cs.alts.toList) →
                      Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCodeCore ctx)
                        (Fir.Wasm.caseDiscriminatorMode ctx cs.discr) cs.discr alts fb = some (.ok res) →
                      StrictCacheGlobalsBacked ctx.cachedDeclarations res res := by
                    intro alts; induction alts with
                    | nil =>
                        intro res _ hCh
                        rw [Fir.Wasm.compileCaseChainWithM.eq_def] at hCh
                        simp only [pure, ExceptT.pure, ExceptT.mk] at hCh
                        have hEq := hOkEq hCh; rw [← hEq]; exact hFBS
                    | cons alt rest ih =>
                        intro res hSub hCh
                        rw [Fir.Wasm.compileCaseChainWithM.eq_def] at hCh
                        cases alt with
                        | alt _ _ _ imp => nomatch imp
                        | default _ =>
                            exact ih res (fun a ha => hSub a (List.mem_cons_of_mem _ ha)) hCh
                        | ctorAlt info body =>
                            simp only [Bind.bind, ExceptT.bind, Option.bind, ExceptT.mk, pure, ExceptT.pure,
                              throw, throwThe, MonadExceptOf.throw] at hCh
                            split at hCh
                            · cases hTh : Fir.Wasm.compileCodeCore ctx body with
                              | none => rw [hTh] at hCh; cases hCh
                              | some rth =>
                                  rw [hTh] at hCh
                                  cases rth with
                                  | error _ => simp only [ExceptT.bindCont, pure] at hCh; exact False.elim (hErrNe hCh)
                                  | ok thenB =>
                                      simp only [ExceptT.bindCont] at hCh
                                      cases hEl : Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCodeCore ctx)
                                          (Fir.Wasm.caseDiscriminatorMode ctx cs.discr) cs.discr rest fb with
                                      | none => rw [hEl] at hCh; cases hCh
                                      | some rel =>
                                          rw [hEl] at hCh
                                          cases rel with
                                          | error _ => simp only [ExceptT.bindCont, pure] at hCh; exact False.elim (hErrNe hCh)
                                          | ok elseB =>
                                              simp only [ExceptT.bindCont] at hCh
                                              have hEq := hOkEq hCh; rw [← hEq]
                                              have hAltMem := hSub _ List.mem_cons_self
                                              have hLt : sizeOf body < sizeOf (LCNF.Code.cases cs) :=
                                                Nat.lt_trans (by simp +arith) (hAltLt _ hAltMem)
                                              have hTS := ihCode (sizeOf body) hLt body rfl ctx thenB hTh
                                              have hES := ih elseB (fun a ha => hSub a (List.mem_cons_of_mem _ ha)) hEl
                                              have hTestNG : (Fir.Wasm.caseTagTest (Fir.Wasm.caseDiscriminatorMode ctx cs.discr) cs.discr info).all noGlobalAccessBool = true := by
                                                unfold Fir.Wasm.caseTagTest
                                                cases Fir.Wasm.caseDiscriminatorMode ctx cs.discr <;> simp [noGlobalAccessBool]
                                              have hTS' := strictCache_mono ctx.cachedDeclarations
                                                (fun nm h => hasNonTailCall_append nm
                                                  (Fir.Wasm.caseTagTest (Fir.Wasm.caseDiscriminatorMode ctx cs.discr) cs.discr info)
                                                  [Fir.Wasm.caseTagEq (Fir.Wasm.caseDiscriminatorMode ctx cs.discr), .ifElse thenB elseB]
                                                  (Or.inr (by
                                                    cases Fir.Wasm.caseDiscriminatorMode ctx cs.discr <;>
                                                      simp [Fir.Wasm.caseTagEq, hasNonTailCall_nil, hasNonTailCall_cons, h]))) _ hTS
                                              have hES' := strictCache_mono ctx.cachedDeclarations
                                                (fun nm h => hasNonTailCall_append nm
                                                  (Fir.Wasm.caseTagTest (Fir.Wasm.caseDiscriminatorMode ctx cs.discr) cs.discr info)
                                                  [Fir.Wasm.caseTagEq (Fir.Wasm.caseDiscriminatorMode ctx cs.discr), .ifElse thenB elseB]
                                                  (Or.inr (by
                                                    cases Fir.Wasm.caseDiscriminatorMode ctx cs.discr <;>
                                                      simp [Fir.Wasm.caseTagEq, hasNonTailCall_nil, hasNonTailCall_cons, h]))) _ hES
                                              apply strictCache_append _ _ _ _ (strictCache_of_noGlobalAccess _ _ _ hTestNG)
                                              rw [strictCache_cons, strictCache_cons, strictCache_nil]
                                              exact ⟨by cases Fir.Wasm.caseDiscriminatorMode ctx cs.discr <;> exact trivial, ⟨hTS', hES'⟩, trivial⟩
                            · exact False.elim (hErrNe hCh)
                  exact hChain cs.alts.toList instrs (fun _ h => h) hCore
      | «return» fvarId =>
          simp only [Fir.Wasm.liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont, Option.bind, ExceptT.mk, pure, ExceptT.pure] at hCore
          cases hG : Fir.Wasm.getLocal ctx fvarId with
          | error _ => rw [hG] at hCore; exact False.elim (hErrNe hCore)
          | ok p =>
              rw [hG] at hCore; have hEq := hOkEq hCore; rw [← hEq]
              exact strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG, noGlobalAccessBool])
      | unreach _ =>
          simp only [pure, ExceptT.pure, ExceptT.mk] at hCore
          have hEq := hOkEq hCore; rw [← hEq]
          exact strictCache_of_noGlobalAccess _ _ _ (by simp [noGlobalAccessBool])
      | oset id idx arg cont =>
          simp only [Fir.Wasm.liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont, Option.bind, ExceptT.mk, pure, ExceptT.pure] at hCore
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at hCore; exact False.elim (hErrNe hCore)
          | ok p =>
              rw [hG] at hCore
              cases hA : Fir.Wasm.compileArg ctx arg with
              | error _ => rw [hA] at hCore; exact False.elim (hErrNe hCore)
              | ok q =>
                  rw [hA] at hCore
                  cases hC : Fir.Wasm.compileCodeCore ctx cont with
                  | none => rw [hC] at hCore; cases hCore
                  | some r =>
                      rw [hC] at hCore; cases r with
                      | error _ => exact False.elim (hErrNe hCore)
                      | ok rest =>
                          have hEq := hOkEq hCore; rw [← hEq]
                          have hR := ihCode (sizeOf cont) (by simp +arith) cont rfl ctx rest hC
                          have hPrefNG : (p.1 :: q.1 ++ [Instruction.call (.runtime (.objectSet idx q.2))]).all noGlobalAccessBool = true := by
                            have h1 := noGlobalAccess_append _ _ (noGlobalAccess_compileArg _ _ _ _ hA)
                              (by simp [noGlobalAccessBool] : ([Instruction.call (.runtime (.objectSet idx q.2))]).all noGlobalAccessBool = true)
                            simpa [List.all_cons, hGetNG _ _ _ hG] using h1
                          have hR' := strictCache_mono ctx.cachedDeclarations
                            (fun nm h => by
                              have h1 := hasNonTailCall_append nm (p.1 :: q.1 ++ [.call (.runtime (.objectSet idx q.2))]) rest (Or.inr h)
                              simpa [List.cons_append, List.append_assoc] using h1) _ hR
                          have hS := strictCache_append ctx.cachedDeclarations _
                            (p.1 :: q.1 ++ [.call (.runtime (.objectSet idx q.2))]) rest
                            (strictCache_of_noGlobalAccess _ _ _ hPrefNG) hR'
                          simpa [List.cons_append, List.append_assoc] using hS
      | uset id idx fid cont =>
          simp only [Fir.Wasm.liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont, Option.bind, ExceptT.mk, pure, ExceptT.pure] at hCore
          cases hG1 : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG1] at hCore; exact False.elim (hErrNe hCore)
          | ok p1 =>
              rw [hG1] at hCore
              cases hG2 : Fir.Wasm.getLocal ctx fid with
              | error _ => rw [hG2] at hCore; exact False.elim (hErrNe hCore)
              | ok p2 =>
                  rw [hG2] at hCore
                  cases hC : Fir.Wasm.compileCodeCore ctx cont with
                  | none => rw [hC] at hCore; cases hCore
                  | some r =>
                      rw [hC] at hCore; cases r with
                      | error _ => exact False.elim (hErrNe hCore)
                      | ok rest =>
                          have hEq := hOkEq hCore; rw [← hEq]
                          have hR := ihCode (sizeOf cont) (by simp +arith) cont rfl ctx rest hC
                          have hR' := strictCache_mono ctx.cachedDeclarations
                            (fun nm h => hasNonTailCall_append nm
                              [p1.1, p2.1, .call (.runtime (.usizeSet idx))] rest (Or.inr h)) rest hR
                          exact strictCache_append _ _ _ _
                            (strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG1, hGetNG _ _ _ hG2, noGlobalAccessBool])) hR'
      | sset id w off fid _ cont =>
          simp only [Fir.Wasm.liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont, Option.bind, ExceptT.mk, pure, ExceptT.pure] at hCore
          cases hG1 : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG1] at hCore; exact False.elim (hErrNe hCore)
          | ok p1 =>
              rw [hG1] at hCore
              cases hG2 : Fir.Wasm.getLocal ctx fid with
              | error _ => rw [hG2] at hCore; exact False.elim (hErrNe hCore)
              | ok p2 =>
                  rw [hG2] at hCore
                  cases hC : Fir.Wasm.compileCodeCore ctx cont with
                  | none => rw [hC] at hCore; cases hCore
                  | some r =>
                      rw [hC] at hCore; cases r with
                      | error _ => exact False.elim (hErrNe hCore)
                      | ok rest =>
                          have hEq := hOkEq hCore; rw [← hEq]
                          have hR := ihCode (sizeOf cont) (by simp +arith) cont rfl ctx rest hC
                          have hR' := strictCache_mono ctx.cachedDeclarations
                            (fun nm h => hasNonTailCall_append nm
                              [p1.1, p2.1, .call (.runtime (.scalarSet w off p2.2))] rest (Or.inr h)) rest hR
                          exact strictCache_append _ _ _ _
                            (strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG1, hGetNG _ _ _ hG2, noGlobalAccessBool])) hR'
      | setTag id tag cont =>
          simp only [Fir.Wasm.liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont, Option.bind, ExceptT.mk, pure, ExceptT.pure] at hCore
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at hCore; exact False.elim (hErrNe hCore)
          | ok p =>
              rw [hG] at hCore
              cases hC : Fir.Wasm.compileCodeCore ctx cont with
              | none => rw [hC] at hCore; cases hCore
              | some r =>
                  rw [hC] at hCore; cases r with
                  | error _ => exact False.elim (hErrNe hCore)
                  | ok rest =>
                      have hEq := hOkEq hCore; rw [← hEq]
                      have hR := ihCode (sizeOf cont) (by simp +arith) cont rfl ctx rest hC
                      have hR' := strictCache_mono ctx.cachedDeclarations
                        (fun nm h => hasNonTailCall_append nm
                          [p.1, .call (.runtime (.setTag tag))] rest (Or.inr h)) rest hR
                      exact strictCache_append _ _ _ _
                        (strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG, noGlobalAccessBool])) hR'
      | inc id amt chk pers cont =>
          simp only [Fir.Wasm.liftCompileResult, Bind.bind, ExceptT.bind, Option.bind, ExceptT.mk, pure, ExceptT.pure] at hCore
          cases hC : Fir.Wasm.compileCodeCore ctx cont with
          | none => rw [hC] at hCore; cases hCore
          | some r =>
              rw [hC] at hCore; cases r with
              | error _ => simp only [ExceptT.bindCont, pure] at hCore; exact False.elim (hErrNe hCore)
              | ok rest =>
                  simp only [ExceptT.bindCont] at hCore
                  split at hCore
                  · have hEq := hOkEq hCore; rw [← hEq]
                    exact ihCode (sizeOf cont) (by simp +arith) cont rfl ctx rest hC
                  · cases hG : Fir.Wasm.getLocal ctx id with
                    | error _ => rw [hG] at hCore; simp only [pure] at hCore; exact False.elim (hErrNe hCore)
                    | ok p =>
                        rw [hG] at hCore
                        have hEq := hOkEq hCore; rw [← hEq]
                        have hR := ihCode (sizeOf cont) (by simp +arith) cont rfl ctx rest hC
                        have hR' := strictCache_mono ctx.cachedDeclarations
                          (fun nm h => hasNonTailCall_append nm
                            [p.1, .call (.runtime (.inc amt chk))] rest (Or.inr h)) rest hR
                        exact strictCache_append _ _ _ _
                          (strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG, noGlobalAccessBool])) hR'
      | dec id amt chk pers of? cont =>
          simp only [Fir.Wasm.liftCompileResult, Bind.bind, ExceptT.bind, Option.bind, ExceptT.mk, pure, ExceptT.pure] at hCore
          cases hC : Fir.Wasm.compileCodeCore ctx cont with
          | none => rw [hC] at hCore; cases hCore
          | some r =>
              rw [hC] at hCore; cases r with
              | error _ => simp only [ExceptT.bindCont, pure] at hCore; exact False.elim (hErrNe hCore)
              | ok rest =>
                  simp only [ExceptT.bindCont] at hCore
                  split at hCore
                  · have hEq := hOkEq hCore; rw [← hEq]
                    exact ihCode (sizeOf cont) (by simp +arith) cont rfl ctx rest hC
                  · cases hG : Fir.Wasm.getLocal ctx id with
                    | error _ => rw [hG] at hCore; simp only [pure] at hCore; exact False.elim (hErrNe hCore)
                    | ok p =>
                        rw [hG] at hCore
                        have hEq := hOkEq hCore; rw [← hEq]
                        have hR := ihCode (sizeOf cont) (by simp +arith) cont rfl ctx rest hC
                        have hR' := strictCache_mono ctx.cachedDeclarations
                          (fun nm h => hasNonTailCall_append nm
                            [p.1, .call (.runtime (.dec amt chk of?))] rest (Or.inr h)) rest hR
                        exact strictCache_append _ _ _ _
                          (strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG, noGlobalAccessBool])) hR'
      | del id cont =>
          simp only [Fir.Wasm.liftCompileResult, Bind.bind, ExceptT.bind, ExceptT.bindCont, Option.bind, ExceptT.mk, pure, ExceptT.pure] at hCore
          cases hG : Fir.Wasm.getLocal ctx id with
          | error _ => rw [hG] at hCore; exact False.elim (hErrNe hCore)
          | ok p =>
              rw [hG] at hCore
              cases hC : Fir.Wasm.compileCodeCore ctx cont with
              | none => rw [hC] at hCore; cases hCore
              | some r =>
                  rw [hC] at hCore; cases r with
                  | error _ => exact False.elim (hErrNe hCore)
                  | ok rest =>
                      have hEq := hOkEq hCore; rw [← hEq]
                      have hR := ihCode (sizeOf cont) (by simp +arith) cont rfl ctx rest hC
                      have hR' := strictCache_mono ctx.cachedDeclarations
                        (fun nm h => hasNonTailCall_append nm
                          [p.1, .call (.runtime .delete)] rest (Or.inr h)) rest hR
                      exact strictCache_append _ _ _ _
                        (strictCache_of_noGlobalAccess _ _ _ (by simp [hGetNG _ _ _ hG, noGlobalAccessBool])) hR'

private theorem array_filterMapM_mem {α β ε : Type} {f : α → Except ε (Option β)}
    {xs : Array α} {ys : Array β} (h : xs.filterMapM f = .ok ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok (some y) := by
  rw [← Array.toArray_toList (xs := xs), List.filterMapM_toArray] at h
  cases hL : xs.toList.filterMapM f with
  | error _ => rw [hL] at h; cases h
  | ok l =>
      rw [hL] at h; simp only [Functor.map, Except.map, Except.ok.injEq] at h
      rw [← h]
      have go : ∀ (xsL : List α) (bs : List β), xsL.filterMapM f = .ok bs →
          ∀ b ∈ bs, ∃ a ∈ xsL, f a = .ok (some b) := by
        intro xsL; induction xsL with
        | nil => intro bs hbs; simp [List.filterMapM_nil, pure, Except.pure] at hbs; subst hbs; intro _ h; cases h
        | cons a tl ih =>
            intro bs hbs; simp only [List.filterMapM_cons, Bind.bind, Except.bind, pure, Except.pure] at hbs
            cases h1 : f a with
            | error _ => rw [h1] at hbs; cases hbs
            | ok opt =>
                rw [h1] at hbs
                cases h2 : tl.filterMapM f with
                | error _ => rw [h2] at hbs; cases opt <;> cases hbs
                | ok rest =>
                    rw [h2] at hbs
                    cases opt with
                    | none =>
                        injection hbs with hEq; subst hEq
                        intro b hb; obtain ⟨x, hx, hfx⟩ := ih rest h2 b hb
                        exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
                    | some v =>
                        injection hbs with hEq; subst hEq
                        intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
                        · exact ⟨a, List.mem_cons_self, h1⟩
                        · obtain ⟨x, hx, hfx⟩ := ih rest h2 b hb'
                          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
      intro y hy
      obtain ⟨x, hx, hfx⟩ := go xs.toList l hL y (List.mem_toArray.mp hy)
      exact ⟨x, Array.mem_toList_iff.mp hx, hfx⟩

private theorem strictCache_of_lower {program : ImpureProgram} {raw : Fir.Wasm.Module}
    (hLow : Fir.Wasm.lower program = .ok raw) :
    ∀ f ∈ raw.functions, StrictCacheGlobalsBacked raw.initializers f.body f.body := by
  obtain ⟨declared, externals, hDeclOk, _, _, _, hRawMod⟩ :=
    Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp hLow
  intro f hf
  rw [hRawMod] at hf ⊢
  simp only [Fir.Wasm.loweredModule, Array.mem_append] at hf ⊢
  rcases hf with hD | hA
  · obtain ⟨decl, _, hRow⟩ := array_filterMapM_mem hDeclOk f hD
    unfold Fir.Wasm.lowerDeclWithClosureCandidates at hRow
    dsimp only [Option.map] at hRow
    cases hV : decl.value with
    | extern _ => rw [hV] at hRow; simp [pure, Except.pure] at hRow
    | code code =>
        rw [hV] at hRow; dsimp only at hRow
        simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hRow
        cases hP : Fir.Wasm.addDeclarationParams program decl with
        | error _ => rw [hP] at hRow; cases hRow
        | ok ps =>
            rw [hP] at hRow; dsimp only at hRow
            cases hL : Fir.Wasm.collectLocals [] code with
            | error _ => rw [hL] at hRow; cases hRow
            | ok ls =>
                rw [hL] at hRow; dsimp only at hRow
                cases hRL : Fir.Wasm.refineNamedCallLocalKinds program ls code with
                | error _ => rw [hRL] at hRow; cases hRow
                | ok ls' =>
                    rw [hRL] at hRow; dsimp only at hRow
                    cases hBody : Fir.Wasm.compileCode
                        { program := program, localKinds := ps.reverse ++ ls'.reverse,
                          cachedDeclarations := Fir.Wasm.cachedDeclarationNames program,
                          closureCandidates? := none } code with
                    | error _ => rw [hBody] at hRow; cases hRow
                    | ok body =>
                        rw [hBody] at hRow; dsimp only at hRow
                        cases hEff : Fir.Wasm.effectiveDeclarationResultKind? decl with
                        | some kind =>
                            rw [hEff] at hRow; injection hRow with hOpt; injection hOpt with hFEq; rw [← hFEq]
                            exact strictCache_of_compileCodeCore code _ body (Fir.Wasm.finishCompileResult_eq_ok_iff.mp hBody)
                        | none =>
                            rw [hEff] at hRow
                            cases hRes : Fir.Wasm.resultKinds decl.type with
                            | error _ => rw [hRes] at hRow; cases hRow
                            | ok rs =>
                                rw [hRes] at hRow; injection hRow with hOpt; injection hOpt with hFEq; rw [← hFEq]
                                exact strictCache_of_compileCodeCore code _ body (Fir.Wasm.finishCompileResult_eq_ok_iff.mp hBody)
  · obtain ⟨n, rfl⟩ := Fir.Wasm.mem_applyFunctions hA
    exact strictCache_of_noGlobalAccess _ _ _ (noGlobalAccess_applyFunction _ _ _)

private theorem strictCache_of_tailCall (inits : Array Name) (fn : Function)
    (h : StrictCacheGlobalsBacked inits fn.body fn.body) :
    StrictCacheGlobalsBacked inits (TailCall.rewriteFunction fn).1.body (TailCall.rewriteFunction fn).1.body := by
  have hRestartNG : ∀ lab, (tcRestartInstrs fn lab).all noGlobalAccessBool = true := fun lab =>
    List.all_eq_true.mpr fun x hx => (tcRestartInstrs_noGlobal_noRt fn lab).1 x hx
  have hRew : ∀ (lab : FVarId) (full : List Instruction),
      ∀ (xs : List Instruction),
        StrictCacheGlobalsBacked inits full xs →
        StrictCacheGlobalsBacked inits (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) full).1
          (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) xs).1 := by
    intro lab full xs
    generalize hFull : (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) full).1 = full'
    induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
    | _ sz ih =>
        subst hSz; intro hS
        cases xs with
        | nil => rw [tcRewriteInstrs_eq_match, strictCache_nil]; trivial
        | cons a rest =>
            rw [strictCache_cons] at hS
            obtain ⟨hA, hR⟩ := hS
            cases a with
            | block l b =>
                have hE : (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) (.block l b :: rest)).1 =
                    .block l (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) b).1 ::
                    (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) rest).1 := by
                  rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                rw [hE, strictCache_cons]
                exact ⟨ih (sizeOf b) (by simp +arith) b rfl hA, ih (sizeOf rest) (by simp +arith) rest rfl hR⟩
            | loop l b =>
                have hE : (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) (.loop l b :: rest)).1 =
                    .loop l (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) b).1 ::
                    (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) rest).1 := by
                  rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                rw [hE, strictCache_cons]
                exact ⟨ih (sizeOf b) (by simp +arith) b rfl hA, ih (sizeOf rest) (by simp +arith) rest rfl hR⟩
            | ifElse t e =>
                have hE : (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) (.ifElse t e :: rest)).1 =
                    .ifElse (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) t).1
                      (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) e).1 ::
                    (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) rest).1 := by
                  rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                rw [hE, strictCache_cons]
                exact ⟨⟨ih (sizeOf t) (by simp +arith) t rfl hA.1, ih (sizeOf e) (by simp +arith) e rfl hA.2⟩,
                       ih (sizeOf rest) (by simp +arith) rest rfl hR⟩
            | globalGet idx k =>
                have hE : (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) (.globalGet idx k :: rest)).1 =
                    .globalGet idx k :: (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) rest).1 := by
                  rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                rw [hE, strictCache_cons]
                obtain ⟨nm, hAt, hCall⟩ := hA
                exact ⟨⟨nm, hAt, hFull ▸ tcRewriteInstrs_preserves_hasNonTailCall fn lab (tcRestartInstrs fn lab) nm full hCall⟩,
                       ih (sizeOf rest) (by simp +arith) rest rfl hR⟩
            | globalSet idx k =>
                have hE : (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) (.globalSet idx k :: rest)).1 =
                    .globalSet idx k :: (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) rest).1 := by
                  rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                rw [hE, strictCache_cons]
                obtain ⟨nm, hAt, hCall⟩ := hA
                exact ⟨⟨nm, hAt, hFull ▸ tcRewriteInstrs_preserves_hasNonTailCall fn lab (tcRestartInstrs fn lab) nm full hCall⟩,
                       ih (sizeOf rest) (by simp +arith) rest rfl hR⟩
            | call tgt =>
                cases tgt with
                | runtime op =>
                    have hE : (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) (.call (.runtime op) :: rest)).1 =
                        .call (.runtime op) :: (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) rest).1 := by
                      rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                    rw [hE, strictCache_cons]; exact ⟨trivial, ih (sizeOf rest) (by simp +arith) rest rfl hR⟩
                | declaration c =>
                    cases rest with
                    | nil =>
                        have hE : (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) [.call (.declaration c)]).1 = [.call (.declaration c)] := by
                          rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]; dsimp only; rw [tcRewriteInstrs_eq_match]
                        rw [hE]; simp only [strictCache_nil, strictCache_cons]; exact ⟨trivial, trivial⟩
                    | cons b rest' =>
                        cases b with
                        | ret =>
                            cases rest' with
                            | nil =>
                                rw [tcRewriteInstrs_eq_match]; dsimp only; split
                                · exact strictCache_of_noGlobalAccess _ _ _ (hRestartNG lab)
                                · simp only [strictCache_nil, strictCache_cons]; exact ⟨trivial, trivial, trivial⟩
                            | cons u us' =>
                                have hE : (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) (.call (.declaration c) :: .ret :: u :: us')).1 =
                                    .call (.declaration c) :: (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) (.ret :: u :: us')).1 := by
                                  rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                                rw [hE, strictCache_cons]; exact ⟨trivial, ih _ (by simp +arith) _ rfl hR⟩
                        | localSet r =>
                            cases rest' with
                            | nil =>
                                have hE : (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) [.call (.declaration c), .localSet r]).1 =
                                    .call (.declaration c) :: (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) [.localSet r]).1 := by
                                  rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                                rw [hE, strictCache_cons]; exact ⟨trivial, ih _ (by simp +arith) _ rfl hR⟩
                            | cons x xs' =>
                                cases x with
                                | localGet r' =>
                                    cases xs' with
                                    | nil =>
                                        have hE : (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) [.call (.declaration c), .localSet r, .localGet r']).1 =
                                            .call (.declaration c) :: (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) [.localSet r, .localGet r']).1 := by
                                          rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                                        rw [hE, strictCache_cons]; exact ⟨trivial, ih _ (by simp +arith) _ rfl hR⟩
                                    | cons y ys' =>
                                        cases y with
                                        | ret =>
                                            cases ys' with
                                            | nil =>
                                                rw [tcRewriteInstrs_eq_match]; dsimp only; split
                                                · exact strictCache_of_noGlobalAccess _ _ _ (hRestartNG lab)
                                                · simp only [strictCache_nil, strictCache_cons]; exact ⟨trivial, trivial, trivial, trivial, trivial⟩
                                            | cons z zs' =>
                                                have hE : (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) (.call (.declaration c) :: .localSet r :: .localGet r' :: .ret :: z :: zs')).1 =
                                                    .call (.declaration c) :: (tcRewriteInstrs fn lab (tcRestartInstrs fn lab) (.localSet r :: .localGet r' :: .ret :: z :: zs')).1 := by
                                                  rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]
                                                rw [hE, strictCache_cons]; exact ⟨trivial, ih _ (by simp +arith) _ rfl hR⟩
                                        | _ =>
                                            rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]; dsimp only
                                            rw [strictCache_cons]; exact ⟨trivial, ih _ (by simp +arith) _ rfl hR⟩
                                | _ =>
                                    rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]; dsimp only
                                    rw [strictCache_cons]; exact ⟨trivial, ih _ (by simp +arith) _ rfl hR⟩
                        | _ =>
                            rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]; dsimp only
                            rw [strictCache_cons]; exact ⟨trivial, ih _ (by simp +arith) _ rfl hR⟩
            | _ =>
                rw [tcRewriteInstrs_eq_match]; dsimp only; rw [tcRewriteInstr_eq_match]; dsimp only
                rw [strictCache_cons]; exact ⟨trivial, ih (sizeOf rest) (by simp +arith) rest rfl hR⟩
  unfold TailCall.rewriteFunction
  dsimp only
  split
  · exact h
  · dsimp only
    have hCore := hRew (tcFreshLoopLabel fn) fn.body fn.body h
    split
    · simp only [strictCache_nil, strictCache_cons]
      refine ⟨strictCache_append _ _ _ _ ?_ (by simp [strictCache_nil, strictCache_cons]), trivial⟩
      exact strictCache_mono inits
        (fun nm hc => by
          rw [hasNonTailCall_cons]
          exact Or.inl (hasNonTailCall_append nm _ [.ret] (Or.inl hc))) _ hCore
    · simp only [strictCache_nil, strictCache_cons]
      exact ⟨strictCache_mono inits (fun nm hc => by simp [hasNonTailCall_nil, hasNonTailCall_cons, hc]) _ hCore, trivial⟩

private theorem strictCache_of_bnInstrs (inits : Array Name) (rename : Name → Name)
    (full : List Instruction) :
    ∀ xs, StrictCacheGlobalsBacked inits full xs →
      StrictCacheGlobalsBacked (inits.map rename) (bnInstrs rename full) (bnInstrs rename xs) := by
  intro xs
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro hS
      cases xs with
      | nil => rw [bnInstrs, strictCache_nil]; trivial
      | cons i rest =>
          rw [strictCache_cons] at hS
          obtain ⟨hI, hR⟩ := hS
          have hRest := ih (sizeOf rest) (by simp +arith) rest rfl hR
          cases i with
          | globalGet idx k | globalSet idx k =>
              simp only [bnInstrs, strictCache_cons]
              obtain ⟨nm, hAt, hCall⟩ := hI
              refine ⟨⟨rename nm, ?_, bnInstrs_preserves_hasNonTailCall rename nm full hCall⟩, hRest⟩
              simp [Array.getElem?_map, hAt]
          | block l b =>
              simp only [bnInstrs, strictCache_cons]
              exact ⟨ih (sizeOf b) (by simp +arith) b rfl hI, hRest⟩
          | loop l b =>
              simp only [bnInstrs, strictCache_cons]
              exact ⟨ih (sizeOf b) (by simp +arith) b rfl hI, hRest⟩
          | ifElse t e =>
              simp only [bnInstrs, strictCache_cons]
              exact ⟨⟨ih (sizeOf t) (by simp +arith) t rfl hI.1,
                      ih (sizeOf e) (by simp +arith) e rfl hI.2⟩, hRest⟩
          | localGet _ | localGetObject _ | localSet _ =>
              simp only [bnInstrs, strictCache_cons]; exact ⟨trivial, hRest⟩
          | call tgt =>
              cases tgt <;> (simp only [bnInstrs, strictCache_cons]; exact ⟨trivial, hRest⟩)
          | _ =>
              simp only [bnInstrs, strictCache_cons]; exact ⟨trivial, hRest⟩

private theorem strictCache_of_prepare (m : Fir.Wasm.Module)
    (h : ∀ f ∈ m.functions, StrictCacheGlobalsBacked m.initializers f.body f.body) :
    ∀ f ∈ (BinaryNames.prepare m).functions,
      StrictCacheGlobalsBacked (BinaryNames.prepare m).initializers f.body f.body := by
  unfold BinaryNames.prepare; dsimp only
  split
  · exact h
  · intro f hf
    simp only [bnRew, Array.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact strictCache_of_bnInstrs m.initializers _ g.body g.body (h g hg)

private theorem cacheGlobalBacked_nil (m : Fir.Wasm.Module) (fnName : Name) (calls : List Name) :
    CacheGlobalIndicesBackedInInstrs m fnName calls [] = True := by
  rw [CacheGlobalIndicesBackedInInstrs]

private theorem cacheGlobalBacked_cons (m : Fir.Wasm.Module) (fnName : Name) (calls : List Name)
    (i : Instruction) (rest : List Instruction) :
    CacheGlobalIndicesBackedInInstrs m fnName calls (i :: rest) =
    ((match i with
      | .globalGet idx _ | .globalSet idx _ =>
          idx < m.cacheGlobalCount →
            ∃ initName, m.initializers[idx / 2]? = some initName ∧
              (fnName = initName ∨ initName ∈ calls)
      | .block _ b | .loop _ b => CacheGlobalIndicesBackedInInstrs m fnName calls b
      | .ifElse t e =>
          CacheGlobalIndicesBackedInInstrs m fnName calls t ∧
          CacheGlobalIndicesBackedInInstrs m fnName calls e
      | _ => True) ∧
     CacheGlobalIndicesBackedInInstrs m fnName calls rest) := by
  rw [CacheGlobalIndicesBackedInInstrs.eq_def]; rfl

private theorem cacheGlobalBacked_of_strict (m : Fir.Wasm.Module) (fn : Function)
    (h : StrictCacheGlobalsBacked m.initializers fn.body fn.body) :
    CacheGlobalIndicesBackedInInstrs m fn.name (functionCalls fn []) fn.body := by
  have go : ∀ xs, StrictCacheGlobalsBacked m.initializers fn.body xs →
      CacheGlobalIndicesBackedInInstrs m fn.name (functionCalls fn []) xs := by
    intro xs
    induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
    | _ sz ih =>
        subst hSz; cases xs with
        | nil => intro _; rw [cacheGlobalBacked_nil]; trivial
        | cons i rest =>
            intro hAll
            rw [strictCache_cons] at hAll
            rw [cacheGlobalBacked_cons]
            refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest rfl hAll.2⟩
            cases i with
            | globalGet idx k | globalSet idx k =>
                intro _; obtain ⟨nm, hAt, hCall⟩ := hAll.1
                exact ⟨nm, hAt, Or.inr (mem_instructionCalls_of_hasNonTailCall nm fn.body [] hCall)⟩
            | block _ b | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl hAll.1
            | ifElse t e =>
                exact ⟨ih (sizeOf t) (by simp +arith) t rfl hAll.1.1,
                  ih (sizeOf e) (by simp +arith) e rfl hAll.1.2⟩
            | _ => trivial
  exact go fn.body h

private theorem cacheGlobalsBacked_of_route (m routed : Fir.Wasm.Module) (entries : Array Name)
    (hInitNd : m.initializers.toList.Nodup)
    (hInit : ∀ f ∈ m.functions, StrictCacheGlobalsBacked m.initializers f.body f.body)
    (hRoute : CachedExport.route m entries = .ok routed) :
    CacheGlobalsBacked routed := by
  let Inv (mod : Fir.Wasm.Module) : Prop :=
    mod.initializers = m.initializers ∧
    ∀ f ∈ mod.functions,
      StrictCacheGlobalsBacked mod.initializers f.body f.body ∨
      ∃ slot kind target, mod.initializers[slot]? = some f.name ∧
        f.results = #[kind] ∧
        f.body = CachedExport.loadBody f.name slot kind target
  have hStep : ∀ (mod mod' : Fir.Wasm.Module) (nm : Name),
      Inv mod → ceRouteOne mod nm = .ok mod' → Inv mod' := by
    intro mod mod' nm ⟨hInEq, hInv⟩ hR1
    unfold ceRouteOne at hR1
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hR1
    cases hSlot : mod.initializers.findIdx? (· == nm) with
    | none => rw [hSlot] at hR1; injection hR1 with hEq; rw [← hEq]; exact ⟨hInEq, hInv⟩
    | some slot =>
        rw [hSlot] at hR1; dsimp only at hR1
        cases hIdx : mod.functions.findIdx? (·.name == nm) with
        | none => rw [hIdx] at hR1; injection hR1 with hEq; rw [← hEq]; exact ⟨hInEq, hInv⟩
        | some idx =>
            rw [hIdx] at hR1; dsimp only at hR1
            cases hKind : ceSingletonResult? mod.functions[idx]!.results with
            | none => rw [hKind] at hR1; cases hR1
            | some kind =>
                rw [hKind] at hR1; dsimp only at hR1
                split at hR1
                · have hSlotLt : slot < mod.initializers.size := (Array.findIdx?_eq_some_iff_getElem.mp hSlot).1
                  have hSlotAt : mod.initializers[slot]? = some nm := by
                    obtain ⟨_, hB, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hSlot
                    rw [Array.getElem?_eq_getElem hSlotLt]; exact congrArg some (beq_iff_eq.mp hB)
                  have hIdxLt : idx < mod.functions.size := (Array.findIdx?_eq_some_iff_getElem.mp hIdx).1
                  have hFnAt : mod.functions[idx]! = mod.functions[idx] :=
                    getElem!_pos mod.functions idx hIdxLt
                  have hFnNm : mod.functions[idx].name = nm :=
                    beq_iff_eq.mp (Array.findIdx?_eq_some_iff_getElem.mp hIdx).2.1
                  have hResSing : mod.functions[idx].results = #[kind] := by
                    rw [hFnAt] at hKind; unfold ceSingletonResult? at hKind
                    cases hR : mod.functions[idx].results with
                    | mk ls =>
                        cases ls with
                        | nil => rw [hR] at hKind; cases hKind
                        | cons k tl =>
                            cases tl with
                            | nil => rw [hR] at hKind; injection hKind with hK; subst hK; rfl
                            | cons _ _ => rw [hR] at hKind; cases hKind
                  have hBuild : ∀ (hEq : mod' = { mod with
                      functions := (mod.functions.set! idx { mod.functions[idx]! with
                          locals := #[], body := CachedExport.loadBody nm slot kind (ceFreshEvaluator mod nm) }).push
                        { mod.functions[idx]! with name := ceFreshEvaluator mod nm } }),
                      (∀ target, mod.functions[idx].body ≠ CachedExport.loadBody nm slot kind target) →
                      Inv mod' := by
                    intro hEq hNotLoad
                    refine ⟨by rw [hEq]; exact hInEq, fun f hf => ?_⟩
                    rw [hEq] at hf ⊢; dsimp only at hf ⊢
                    rcases Array.mem_push.mp hf with hSet | rfl
                    · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hSet
                      have hj' : j < mod.functions.size := by simpa [Array.size_set!] using hj
                      by_cases hJ : j = idx
                      · subst j
                        have hAt : (mod.functions.set! idx _)[idx]'hj =
                            { mod.functions[idx]! with locals := #[], body := CachedExport.loadBody nm slot kind (ceFreshEvaluator mod nm) } := by
                          simp [Array.set!, Array.setIfInBounds, hIdxLt]
                        rw [hAt]; right
                        exact ⟨slot, kind, ceFreshEvaluator mod nm, by simpa [hFnAt, hFnNm] using hSlotAt,
                          by simpa [hFnAt] using hResSing, by dsimp only; rw [hFnAt, hFnNm]⟩
                      · have hAt : (mod.functions.set! idx _)[j]'hj = mod.functions[j] := by
                          simp [Array.set!, Array.setIfInBounds, hIdxLt, Array.getElem_set, Ne.symm hJ]
                        rw [hAt]; exact hInv _ (Array.getElem_mem hj')
                    · left
                      have hOrigInv := hInv mod.functions[idx] (Array.getElem_mem hIdxLt)
                      rcases hOrigInv with hSt | ⟨s0, k0, t0, hAt0, hRes0, hBody0⟩
                      · simpa [hFnAt] using hSt
                      · exfalso
                        have hS0Lt : s0 < mod.initializers.size := by
                          cases hLt : decide (s0 < mod.initializers.size) with
                          | true => exact of_decide_eq_true hLt
                          | false =>
                              rw [Array.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hLt))] at hAt0
                              cases hAt0
                        have hAt0' : mod.initializers[s0] = nm := by
                          rw [Array.getElem?_eq_getElem hS0Lt] at hAt0
                          exact (Option.some.inj hAt0).trans hFnNm
                        have hAtSlot' : mod.initializers[slot] = nm := by
                          rw [Array.getElem?_eq_getElem hSlotLt] at hSlotAt
                          exact Option.some.inj hSlotAt
                        have hS0Eq : s0 = slot := by
                          have hModNd : mod.initializers.toList.Nodup := hInEq ▸ hInitNd
                          have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hModNd)
                          rcases Nat.lt_trichotomy s0 slot with hlt | heq | hgt
                          · exact absurd (hAt0'.trans hAtSlot'.symm) (hPw s0 slot (by simpa using hS0Lt) (by simpa using hSlotLt) hlt)
                          · exact heq
                          · exact absurd (hAtSlot'.trans hAt0'.symm) (hPw slot s0 (by simpa using hSlotLt) (by simpa using hS0Lt) hgt)
                        have hK0Eq : k0 = kind := by
                          have h1 := hRes0.symm.trans hResSing
                          have h2 := congrArg Array.toList h1
                          simpa using h2
                        subst hS0Eq; subst hK0Eq
                        exact hNotLoad t0 (by rw [← hFnNm]; exact hBody0)
                  split at hR1
                  · split at hR1
                    · injection hR1 with hEq; rw [← hEq]; exact ⟨hInEq, hInv⟩
                    · injection hR1 with hEq
                      exact hBuild hEq.symm (by
                        intro t hBEq; rename_i _ _ target' _ _ hMatch hIfNe
                        rw [hFnAt, hBEq] at hMatch hIfNe
                        have hTgtEq : t = target' := by
                          unfold CachedExport.loadBody at hMatch
                          injection hMatch with _ hM1
                          injection hM1 with hM2 _
                          injection hM2 with _ hM3
                          injection hM3 with hM4 _
                          injection hM4 with hM5
                          injection hM5 with hTgt
                        subst hTgtEq
                        have hSelf : (CachedExport.loadBody nm slot kind t == CachedExport.loadBody nm slot kind t) = true := by
                          have hAk : ∀ k : AbiKind, instBEqAbiKind.beq k k = true := by
                            intro k; cases k <;> rfl
                          have hCt1 : instBEqCallTarget.beq (.declaration t) (.declaration t) = true := by
                            change (t == t) = true; exact beq_self_eq_true t
                          have hCt2 : instBEqCallTarget.beq (.runtime (.cacheSet nm kind)) (.runtime (.cacheSet nm kind)) = true := by
                            change ((nm == nm) && (kind == kind)) = true
                            rw [beq_self_eq_true nm]; cases kind <;> rfl
                          unfold CachedExport.loadBody
                          simp only [BEq.beq, List.beq, Instruction.same, Instruction.sameCode,
                            Instruction.sameLeaf, hAk, hCt1, hCt2, decide_true, Bool.and_self]
                        exact hIfNe hSelf)
                  · injection hR1 with hEq
                    exact hBuild hEq.symm (by
                      intro t hBEq; rename_i hNoMatch
                      apply hNoMatch _ _ _ _
                      rw [hFnAt, hBEq]; rfl)
                · cases hR1
  have hFold : ∀ (xs : List Name) (cur res : Fir.Wasm.Module),
      Inv cur → xs.foldlM ceRouteOne cur = .ok res → Inv res := by
    intro xs; induction xs with
    | nil => intro cur res hI hF; simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF; rw [← hF]; exact hI
    | cons a tl ih =>
        intro cur res hI hF; simp only [List.foldlM_cons, Bind.bind, Except.bind] at hF
        cases h1 : ceRouteOne cur a with
        | error _ => rw [h1] at hF; cases hF
        | ok nxt => rw [h1] at hF; exact ih nxt res (hStep cur nxt a hI h1) hF
  have hInvR : Inv routed := hFold entries.toList m routed ⟨rfl, fun f hf => Or.inl (hInit f hf)⟩
    (by unfold CachedExport.route at hRoute; rw [← Array.foldlM_toList] at hRoute; exact hRoute)
  intro f hf
  rcases hInvR.2 f hf with hSt | ⟨slot, kind, target, hAt, _, hBody⟩
  · exact cacheGlobalBacked_of_strict routed f hSt
  · rw [hBody]; unfold CachedExport.loadBody
    have hDiv1 : (2 * slot) / 2 = slot := by omega
    have hDiv2 : (2 * slot + 1) / 2 = slot := by omega
    simp only [cacheGlobalBacked_nil, cacheGlobalBacked_cons]
    refine ⟨fun _ => ⟨f.name, by rw [hDiv1]; exact hAt, Or.inl rfl⟩,
      ⟨trivial, ⟨trivial, trivial, fun _ => ⟨f.name, by rw [hDiv2]; exact hAt, Or.inl rfl⟩, trivial,
        fun _ => ⟨f.name, by rw [hDiv1]; exact hAt, Or.inl rfl⟩, trivial⟩⟩,
      fun _ => ⟨f.name, by rw [hDiv2]; exact hAt, Or.inl rfl⟩, trivial, trivial⟩

private theorem route_fn_properties (m routed : Fir.Wasm.Module) (entries : Array Name)
    (P : Function → Prop)
    (hInit : ∀ f ∈ m.functions, P f)
    (hLoad : ∀ mod f nm slot kind, f ∈ mod.functions → P f → nm ∈ m.initializers → f.name = nm →
      P { f with locals := #[], body := CachedExport.loadBody nm slot kind (ceFreshEvaluator mod nm) })
    (hEval : ∀ mod f nm, f ∈ mod.functions → P f → nm ∈ m.initializers → f.name = nm →
      P { f with name := ceFreshEvaluator mod nm })
    (hRoute : CachedExport.route m entries = .ok routed) :
    ∀ f ∈ routed.functions, P f := by
  have hStep : ∀ (mod mod' : Fir.Wasm.Module) (nm : Name),
      mod.initializers = m.initializers → (∀ f ∈ mod.functions, P f) →
      ceRouteOne mod nm = .ok mod' → mod'.initializers = m.initializers ∧ ∀ f ∈ mod'.functions, P f := by
    intro mod mod' nm hInEq hP hR1
    unfold ceRouteOne at hR1
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hR1
    cases hSlot : mod.initializers.findIdx? (· == nm) with
    | none => rw [hSlot] at hR1; injection hR1 with hEq; rw [← hEq]; exact ⟨hInEq, hP⟩
    | some slot =>
        rw [hSlot] at hR1; dsimp only at hR1
        cases hIdx : mod.functions.findIdx? (·.name == nm) with
        | none => rw [hIdx] at hR1; injection hR1 with hEq; rw [← hEq]; exact ⟨hInEq, hP⟩
        | some idx =>
            rw [hIdx] at hR1; dsimp only at hR1
            cases hKind : ceSingletonResult? mod.functions[idx]!.results with
            | none => rw [hKind] at hR1; cases hR1
            | some kind =>
                rw [hKind] at hR1; dsimp only at hR1
                split at hR1
                · have hSlotLt : slot < mod.initializers.size := (Array.findIdx?_eq_some_iff_getElem.mp hSlot).1
                  have hNmIn : nm ∈ m.initializers := by
                    have hB := beq_iff_eq.mp (Array.findIdx?_eq_some_iff_getElem.mp hSlot).2.1
                    rw [← hInEq, ← hB]; exact Array.getElem_mem hSlotLt
                  have hIdxLt : idx < mod.functions.size := (Array.findIdx?_eq_some_iff_getElem.mp hIdx).1
                  have hFnAt : mod.functions[idx]! = mod.functions[idx] :=
                    getElem!_pos mod.functions idx hIdxLt
                  have hFnNm : mod.functions[idx].name = nm :=
                    beq_iff_eq.mp (Array.findIdx?_eq_some_iff_getElem.mp hIdx).2.1
                  have hBuild : ∀ (hEq : mod' = { mod with
                      functions := (mod.functions.set! idx { mod.functions[idx]! with
                          locals := #[], body := CachedExport.loadBody nm slot kind (ceFreshEvaluator mod nm) }).push
                        { mod.functions[idx]! with name := ceFreshEvaluator mod nm } }),
                      mod'.initializers = m.initializers ∧ ∀ f ∈ mod'.functions, P f := by
                    intro hEq; rw [hEq]; refine ⟨hInEq, fun f hf => ?_⟩
                    dsimp only at hf
                    rcases Array.mem_push.mp hf with hSet | rfl
                    · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hSet
                      have hj' : j < mod.functions.size := by simpa [Array.size_set!] using hj
                      by_cases hJ : j = idx
                      · subst j
                        have hAt : (mod.functions.set! idx _)[idx]'hj =
                            { mod.functions[idx]! with locals := #[], body := CachedExport.loadBody nm slot kind (ceFreshEvaluator mod nm) } := by
                          simp [Array.set!, Array.setIfInBounds, hIdxLt]
                        rw [hAt, hFnAt]
                        exact hLoad mod mod.functions[idx] nm slot kind (Array.getElem_mem hIdxLt)
                          (hP _ (Array.getElem_mem hIdxLt)) hNmIn hFnNm
                      · have hAt : (mod.functions.set! idx _)[j]'hj = mod.functions[j] := by
                          simp [Array.set!, Array.setIfInBounds, hIdxLt, Array.getElem_set, Ne.symm hJ]
                        rw [hAt]; exact hP _ (Array.getElem_mem hj')
                    · rw [hFnAt]
                      exact hEval mod mod.functions[idx] nm (Array.getElem_mem hIdxLt)
                        (hP _ (Array.getElem_mem hIdxLt)) hNmIn hFnNm
                  split at hR1
                  · split at hR1
                    · injection hR1 with hEq; rw [← hEq]; exact ⟨hInEq, hP⟩
                    · injection hR1 with hEq; exact hBuild hEq.symm
                  · injection hR1 with hEq; exact hBuild hEq.symm
                · cases hR1
  have hFold : ∀ (xs : List Name) (cur res : Fir.Wasm.Module),
      cur.initializers = m.initializers → (∀ f ∈ cur.functions, P f) →
      xs.foldlM ceRouteOne cur = .ok res → res.initializers = m.initializers ∧ ∀ f ∈ res.functions, P f := by
    intro xs; induction xs with
    | nil => intro cur res hI hP hF; simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF; rw [← hF]; exact ⟨hI, hP⟩
    | cons a tl ih =>
        intro cur res hI hP hF; simp only [List.foldlM_cons, Bind.bind, Except.bind] at hF
        cases h1 : ceRouteOne cur a with
        | error _ => rw [h1] at hF; cases hF
        | ok nxt =>
            rw [h1] at hF; obtain ⟨hI', hP'⟩ := hStep cur nxt a hI hP h1
            exact ih nxt res hI' hP' hF
  exact (hFold entries.toList m routed rfl hInit
    (by unfold CachedExport.route at hRoute; rw [← Array.foldlM_toList] at hRoute; exact hRoute)).2

private theorem route_preserves_extra_metadata {m routed : Fir.Wasm.Module} {entries : Array Name}
    (hRoute : CachedExport.route m entries = .ok routed) :
    routed.memory = m.memory ∧
    routed.dataSegments = m.dataSegments ∧
    routed.closureDispatch = m.closureDispatch ∧
    routed.closureDescriptors = m.closureDescriptors := by
  have hStep : ∀ (mod mod' : Fir.Wasm.Module) (nm : Name),
      ceRouteOne mod nm = .ok mod' →
      mod'.memory = mod.memory ∧ mod'.dataSegments = mod.dataSegments ∧
      mod'.closureDispatch = mod.closureDispatch ∧ mod'.closureDescriptors = mod.closureDescriptors := by
    intro mod mod' nm hR1
    unfold ceRouteOne at hR1
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hR1
    cases hS : mod.initializers.findIdx? (· == nm) with
    | none => rw [hS] at hR1; injection hR1 with hE; rw [← hE]; exact ⟨rfl, rfl, rfl, rfl⟩
    | some slot =>
        rw [hS] at hR1; dsimp only at hR1
        cases hI : mod.functions.findIdx? (·.name == nm) with
        | none => rw [hI] at hR1; injection hR1 with hE; rw [← hE]; exact ⟨rfl, rfl, rfl, rfl⟩
        | some idx =>
            rw [hI] at hR1; dsimp only at hR1
            cases hK : ceSingletonResult? mod.functions[idx]!.results with
            | none => rw [hK] at hR1; cases hR1
            | some kind =>
                rw [hK] at hR1; dsimp only at hR1
                split at hR1
                · split at hR1
                  · split at hR1
                    · injection hR1 with hE; rw [← hE]; exact ⟨rfl, rfl, rfl, rfl⟩
                    · injection hR1 with hE; rw [← hE]; exact ⟨rfl, rfl, rfl, rfl⟩
                  · injection hR1 with hE; rw [← hE]; exact ⟨rfl, rfl, rfl, rfl⟩
                · cases hR1
  have hFold : ∀ (xs : List Name) (cur res : Fir.Wasm.Module),
      xs.foldlM ceRouteOne cur = .ok res →
      res.memory = cur.memory ∧ res.dataSegments = cur.dataSegments ∧
      res.closureDispatch = cur.closureDispatch ∧ res.closureDescriptors = cur.closureDescriptors := by
    intro xs; induction xs with
    | nil => intro cur res hF; simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF; rw [← hF]; exact ⟨rfl, rfl, rfl, rfl⟩
    | cons a tl ih =>
        intro cur res hF; simp only [List.foldlM_cons, Bind.bind, Except.bind] at hF
        cases h1 : ceRouteOne cur a with
        | error _ => rw [h1] at hF; cases hF
        | ok nxt =>
            rw [h1] at hF
            obtain ⟨h1m, h1d, h1cd, h1cs⟩ := hStep cur nxt a h1
            obtain ⟨h2m, h2d, h2cd, h2cs⟩ := ih nxt res hF
            exact ⟨h2m.trans h1m, h2d.trans h1d, h2cd.trans h1cd, h2cs.trans h1cs⟩
  exact hFold entries.toList m routed
    (by unfold CachedExport.route at hRoute; rw [← Array.foldlM_toList] at hRoute; exact hRoute)

private theorem coreFamilyOfName_eq_zero_of_binaryName (n : Name) :
    coreFamilyOfName (binaryName n) = 0 := by
  have hHP : ∀ (s q : String), hasPrefix q "fir_" = true → hasPrefix s "fir_" = false → hasPrefix s q = false := by
    intro s q hq hF
    cases hP : hasPrefix s q with
    | false => rfl
    | true =>
        unfold hasPrefix at hq hF hP
        obtain ⟨t1, ht1⟩ := List.isPrefixOf_iff_prefix.mp hq
        obtain ⟨t2, ht2⟩ := List.isPrefixOf_iff_prefix.mp hP
        have hFir : "fir_".toList <+: s.toList := ⟨t1 ++ t2, by rw [← List.append_assoc, ht1, ht2]⟩
        rw [List.isPrefixOf_iff_prefix.mpr hFir] at hF; cases hF
  cases hBN : binaryName n with
  | anonymous => rfl
  | num _ _ => rfl
  | str p s =>
      cases p with
      | str _ _ => rfl
      | num _ _ => rfl
      | anonymous =>
          have hNotHP : hasPrefix s "fir_" = false := by
            cases hP : hasPrefix s "fir_" with
            | false => rfl
            | true =>
                unfold hasPrefix at hP
                obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp hP
                have hSEq : s = "fir_" ++ String.ofList t := by
                  apply String.ext; simpa [String.toList_append, String.toList_ofList] using ht.symm
                rw [hSEq] at hBN
                exact absurd hBN (lcSimpleFirNeBin n (String.ofList t))
          have hNeFir : ∀ (q : String), hasPrefix q "fir_" = true → (s == q) = false := by
            intro q hq; rw [beq_eq_false_iff_ne]; intro hEq; subst hEq; rw [hq] at hNotHP; cases hNotHP
          have hNotInList : ∀ (xs : List Name),
              (xs.all fun x => match x with | .str .anonymous q => hasPrefix q "fir_" | _ => false) = true →
              xs.contains (Name.str .anonymous s) = false := by
            intro xs hAll
            cases hC : xs.contains (Name.str .anonymous s) with
            | false => rfl
            | true =>
                have hM := List.mem_of_elem_eq_true hC
                have hQ := List.all_eq_true.mp hAll _ hM
                dsimp only at hQ; rw [hQ] at hNotHP; cases hNotHP
          have hNotInArr : ∀ (xs : Array Name),
              (xs.toList.all fun x => match x with | .str .anonymous q => hasPrefix q "fir_" | _ => false) = true →
              xs.contains (Name.str .anonymous s) = false := by
            intro xs hAll
            cases hC : xs.contains (Name.str .anonymous s) with
            | false => rfl
            | true =>
                have hM := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC)
                have hQ := List.all_eq_true.mp hAll _ hM
                dsimp only at hQ; rw [hQ] at hNotHP; cases hNotHP
          unfold coreFamilyOfName
          simp only [
            hNeFir "fir_getTag" (by decide +kernel),
            hNeFir "fir_isShared" (by decide +kernel),
            hHP s "fir_oproj_" (by decide +kernel) hNotHP,
            hHP s "fir_uproj_" (by decide +kernel) hNotHP,
            hHP s "fir_sproj_" (by decide +kernel) hNotHP,
            hNotInArr ResidentAllocator.installedFunctionNames (by decide +kernel),
            hHP s "fir_cproj_" (by decide +kernel) hNotHP,
            hNeFir "fir_take_closure_application" (by decide +kernel),
            hHP s "fir_cmatch_" (by decide +kernel) hNotHP,
            hHP s "fir_alloc_ctor_" (by decide +kernel) hNotHP,
            hHP s "fir_nat_literal_" (by decide +kernel) hNotHP,
            hHP s "fir_alloc_closure_" (by decide +kernel) hNotHP,
            hHP s "fir_setter_" (by decide +kernel) hNotHP,
            hNeFir "fir_inc_once" (by decide +kernel),
            hHP s "fir_inc_" (by decide +kernel) hNotHP,
            hNeFir "fir_release_header" (by decide +kernel),
            hNeFir "fir_dec_once" (by decide +kernel),
            hHP s "fir_release_" (by decide +kernel) hNotHP,
            hHP s "fir_set_tag_" (by decide +kernel) hNotHP,
            hNeFir "fir_mark_persistent" (by decide +kernel),
            hHP s "fir_cache_set_" (by decide +kernel) hNotHP,
            hNotInList [ResidentScalarBox.boxUInt8Name, ResidentScalarBox.boxUInt16Name,
              ResidentScalarBox.boxUInt16TaggedName, ResidentScalarBox.boxUInt32Name,
              ResidentScalarBox.boxUInt64Name, ResidentScalarBox.boxUInt64ObjectName,
              ResidentScalarBox.boxUSizeName, ResidentScalarBox.unboxUInt8Name,
              ResidentScalarBox.unboxUInt16Name, ResidentScalarBox.unboxUInt32Name,
              ResidentScalarBox.unboxUInt64Name, ResidentScalarBox.unboxUSizeName] (by decide +kernel),
            hNotInList lcRnumHelperNamesLit (by decide +kernel),
            hNotInList lcRbnHelperNamesLit (by decide +kernel),
            hNotInList [ResidentFloat.float32BoxName, ResidentFloat.float32UnboxName,
              ResidentFloat.boxName, ResidentFloat.unboxName] (by decide +kernel),
            hHP s "fir_string_literal_" (by decide +kernel) hNotHP,
            Bool.false_or, Bool.false_eq_true, ↓reduceIte]

private theorem freshEvaluator_disjoint (mod : Fir.Wasm.Module) (nm : Name) :
    let e := ceFreshEvaluator mod nm
    coreFamilyOfName e = 0 ∧
    e ≠ rlRewriteProbeName ∧
    e ∉ ResidentFallback.helperNames.toList ∧
    (∀ b ∈ (ResidentArray.boundsFunctions none).toList, e ≠ b.name) ∧
    (∀ r ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList, e ≠ r.name) ∧
    e ≠ ResidentPanicReport.appendName ∧
    e ≠ ResidentPanicReport.appendBoundsName ∧
    e ≠ ResidentPanicReport.resetName := by
  have hEvalShape : CachedExport.evaluateName nm = Name.str .anonymous "_fir_evaluate" ∨
      ¬ ∃ s, CachedExport.evaluateName nm = Name.str .anonymous s := by
    unfold CachedExport.evaluateName
    have hMS : (`_fir_evaluate : Name).hasMacroScopes = false := rfl
    simp only [HAppend.hAppend, Append.append, Name.append, hMS]
    cases hM : nm.hasMacroScopes with
    | false =>
        dsimp only [Name.appendCore]
        cases nm with
        | anonymous => exact Or.inl rfl
        | str _ _ => exact Or.inr fun ⟨_, h⟩ => by cases h
        | num _ _ => exact Or.inr fun ⟨_, h⟩ => by cases h
    | true =>
        dsimp only
        cases hSc : (extractMacroScopes nm).scopes with
        | nil =>
            simp only [MacroScopesView.review]
            cases (extractMacroScopes nm).name with
            | anonymous => exact Or.inl rfl
            | str _ _ => exact Or.inr fun ⟨_, h⟩ => by cases h
            | num _ _ => exact Or.inr fun ⟨_, h⟩ => by cases h
        | cons sc ss =>
            have hFoldlNum : ∀ (xs : List Nat) (p : Name) (k : Nat) (s : String),
                List.foldl Name.mkNum (Name.mkNum p k) xs ≠ Name.str .anonymous s := by
              intro xs; induction xs with
              | nil => intro p k s h; cases h
              | cons x rest ih => intro p k s h; exact ih (Name.mkNum p k) x s h
            simp only [MacroScopesView.review]
            exact Or.inr fun ⟨s, h⟩ => hFoldlNum ss _ sc s (by simpa only [List.foldl_cons] using h)
  have hCheck : ∀ (e : Name),
      (e = Name.str .anonymous "_fir_evaluate" ∨ ¬ ∃ s, e = Name.str .anonymous s) →
      coreFamilyOfName e = 0 ∧
      e ≠ rlRewriteProbeName ∧
      e ∉ ResidentFallback.helperNames.toList ∧
      (∀ b ∈ (ResidentArray.boundsFunctions none).toList, e ≠ b.name) ∧
      (∀ r ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList, e ≠ r.name) ∧
      e ≠ ResidentPanicReport.appendName ∧
      e ≠ ResidentPanicReport.appendBoundsName ∧
      e ≠ ResidentPanicReport.resetName := by
    intro e hE
    rcases hE with rfl | hNotS
    · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
      · intro b hb; have := List.all_eq_true.mp (by decide +kernel :
          ((ResidentArray.boundsFunctions none).toList.all fun b => b.name != `_fir_evaluate) = true) b hb
        exact (bne_iff_ne.mp this).symm
      · intro r hr; have := List.all_eq_true.mp (by decide +kernel :
          ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.all fun r => r.name != `_fir_evaluate) = true) r hr
        exact (bne_iff_ne.mp this).symm
    · have hNotAnon : ∀ (s : String), e ≠ Name.str .anonymous s := fun s h => hNotS ⟨s, h⟩
      refine ⟨?_, hNotAnon _, ?_, ?_, ?_, hNotAnon _, hNotAnon _, hNotAnon _⟩
      · cases e with
        | anonymous => rfl
        | num _ _ => rfl
        | str p s => cases p with | anonymous => exact absurd rfl (hNotAnon s) | _ => rfl
      · intro hMem
        have hAll := List.all_eq_true.mp (by decide +kernel :
          (ResidentFallback.helperNames.toList.all fun x => match x with | .str .anonymous _ => true | _ => false) = true) e hMem
        cases e with
        | str p s => cases p with | anonymous => exact hNotAnon s rfl | _ => simp at hAll
        | _ => simp at hAll
      · intro b hb hEq; subst hEq
        have hAll := List.all_eq_true.mp (by decide +kernel :
          ((ResidentArray.boundsFunctions none).toList.all fun b => match b.name with | .str .anonymous _ => true | _ => false) = true) b hb
        cases hB : b.name with
        | str p s => cases p with | anonymous => exact hNotAnon s hB | _ => rw [hB] at hAll; simp at hAll
        | _ => rw [hB] at hAll; simp at hAll
      · intro r hr hEq; subst hEq
        have hAll := List.all_eq_true.mp (by decide +kernel :
          ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.all fun r => match r.name with | .str .anonymous _ => true | _ => false) = true) r hr
        cases hR : r.name with
        | str p s => cases p with | anonymous => exact hNotAnon s hR | _ => rw [hR] at hAll; simp at hAll
        | _ => rw [hR] at hAll; simp at hAll
  unfold ceFreshEvaluator; dsimp only
  split
  · exact hCheck _ hEvalShape
  · exact hCheck _ (Or.inr fun ⟨_, h⟩ => by cases h)

private theorem coreLinkableOp_bnOp (rename : Name → Name) (op : RuntimeOp) :
    CoreLinkableRuntimeOp op → CoreLinkableRuntimeOp (bnOp rename op) := by
  intro h
  cases op with
  | cacheSet _ _ => exact trivial
  | partialApply _ _ _ _ _ => simpa [bnOp, CoreLinkableRuntimeOp] using h
  | closureMatches _ _ _ => simpa [bnOp, CoreLinkableRuntimeOp] using h
  | closureProj _ _ _ _ _ => simpa [bnOp, CoreLinkableRuntimeOp] using h
  | _ => exact h

private theorem coreLinkableModule_of_prepare (m : Fir.Wasm.Module) (h : CoreLinkableModule m) :
    CoreLinkableModule (BinaryNames.prepare m) := by
  unfold BinaryNames.prepare; dsimp only
  split
  · exact h
  · refine ⟨fun op hop => ?_, ?_, h.2.2.1, h.2.2.2⟩
    · simp only [bnRew, Array.mem_map] at hop
      obtain ⟨op0, hop0, rfl⟩ := hop
      exact coreLinkableOp_bnOp _ op0 (h.1 op0 hop0)
    · simp only [bnRew, Array.size_map]; exact h.2.1

private theorem binaryName_disjoint_all (n : Name) :
    coreFamilyOfName (binaryName n) = 0 ∧
    binaryName n ≠ rlRewriteProbeName ∧
    binaryName n ∉ ResidentFallback.helperNames.toList ∧
    (∀ b ∈ (ResidentArray.boundsFunctions none).toList, binaryName n ≠ b.name) ∧
    (∀ r ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList, binaryName n ≠ r.name) ∧
    binaryName n ≠ ResidentPanicReport.appendName ∧
    binaryName n ≠ ResidentPanicReport.appendBoundsName ∧
    binaryName n ≠ ResidentPanicReport.resetName := by
  have hNotFirSimple : ∀ (x : Name),
      (match x with | .str .anonymous s => hasPrefix s "fir_" | _ => false) = true →
      binaryName n ≠ x := by
    intro x hx hEq
    cases x with
    | anonymous => cases hx
    | num _ _ => cases hx
    | str p s =>
        cases p with
        | str _ _ => cases hx
        | num _ _ => cases hx
        | anonymous =>
            dsimp only at hx; unfold hasPrefix at hx
            obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp hx
            have hSEq : s = "fir_" ++ String.ofList t := by
              apply String.ext; simpa [String.toList_append, String.toList_ofList] using ht.symm
            rw [hSEq] at hEq
            exact lcSimpleFirNeBin n (String.ofList t) hEq
  have hBNames : ∀ opt : Option Name,
      ((ResidentArray.boundsFunctions opt).toList.map (·.name)) =
        [`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
         `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] := by
    intro opt
    have hRaw : (ResidentArray.boundsFunctions opt).toList.map (·.name) =
        [ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!,
         ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!] := rfl
    rw [hRaw, lcRfbAndRarrExtEval.2.1, lcRfbAndRarrExtEval.2.2.1, lcRfbAndRarrExtEval.2.2.2]
  have hNotInBounds : ∀ opt b, b ∈ (ResidentArray.boundsFunctions opt).toList → binaryName n ≠ b.name := by
    intro opt b hb
    have hIn : b.name ∈ (ResidentArray.boundsFunctions opt).toList.map (·.name) := List.mem_map.mpr ⟨b, hb, rfl⟩
    rw [hBNames opt] at hIn
    have hAll := List.all_eq_true.mp (by decide +kernel :
      ([`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
        `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!].all fun x =>
          match x with | .str .anonymous s => hasPrefix s "fir_" | _ => false) = true) b.name hIn
    exact hNotFirSimple b.name hAll
  refine ⟨coreFamilyOfName_eq_zero_of_binaryName n, lcBinNeProbe n, ?_,
    hNotInBounds none, hNotInBounds (some ResidentPanicReport.appendBoundsName),
    hNotFirSimple _ (by decide +kernel), hNotFirSimple _ (by decide +kernel), hNotFirSimple _ (by decide +kernel)⟩
  · intro hMem
    have hAll := List.all_eq_true.mp (by decide +kernel :
      (ResidentFallback.helperNames.toList.all fun x =>
        match x with | .str .anonymous s => hasPrefix s "fir_" | _ => false) = true) _ hMem
    exact hNotFirSimple _ hAll rfl

/-- **Stage 4 General Core + Closures Linker Coverage (`ResidentPanicReport.link`):**
For EVERY accepted, entry-supported Impure program with no external declarations
whose lowered module satisfies `CoreLinkableModule raw` (all core runtime ops,
closures, `usizeProj`/`usizeSet`, scalar boxes, floats, constructors, literals,
mutations, RC ops, and lazy cached constants; excluding `.reset`/`.reuse` which
have no linker step in `closedApplicationAvailablePolicy`), `lowerWithTailCalls`
and `ResidentPanicReport.link` under `closedApplicationAvailablePolicy` ALWAYS
succeed, producing a symbolically validated closed module with resident memory,
zero imports, zero runtime operations, and every requested entry exported and
defined! -/
theorem link_ok_of_general_core_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hNoExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr → False)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw)
    (hEntriesNd : entries.toList.Nodup) :
    ∃ source linked,
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok source ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare source) (entries.map binaryName))
        (BinaryNames.prepare source) = .ok (linked, floorReportDescriptor) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory.isSome = true ∧
      linked.imports = #[] ∧
      linked.runtimeOperations = #[] ∧
      (∀ e ∈ entries,
        binaryName e ∈ linked.exports ∧
        ∃ fn ∈ linked.functions, fn.name = binaryName e) := by
  have hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true :=
    fun d hd attr hExt => False.elim (hNoExterns d hd attr hExt)
  have hNoPanic : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr → Spec.isPanicCore d.name attr = false :=
    fun d hd attr hExt => False.elim (hNoExterns d hd attr hExt)
  have hNoErased := GeneralCoverage.noErasedCachedCalls_of_wasmSupported hSup.1
    (Coverage.accepted_program_names_unique hAcc)
  have hDirect := GeneralCoverage.directErasedJumpsProgram_of_wasmSupported hSup.1
  have hNoApply := GeneralCoverage.noApplyNameCollision_of_wasmSupported hSup.1
  obtain ⟨raw, lowered, installed, routed, hLow, hTail, hInst, hValInst, _, hRouteInst, hValR, hExpReady⟩ :=
    LinkCoverage.installFunctions_and_route_ok_of_accepted hAcc (Fir.Compiler.validatedEntries_of_supported hSup) hResExt hNoPanic hNoErased hDirect hNoApply
  have hValRaw : Fir.Wasm.validateModule raw = .ok () := by
    obtain ⟨r', hL', hVR'⟩ := (Coverage.lowerWithTailCalls_success_iff m.program).mp ⟨lowered, hTail⟩
    have hEqR : r' = raw := Except.ok.inj (hL'.symm.trans hLow)
    exact hEqR ▸ hVR'
  have hLowEq : lowered =
      { raw with functions := raw.functions.map fun f => (TailCall.rewriteFunction f).1 } :=
    Except.ok.inj (hTail.symm.trans (Coverage.lowerWithTailCalls_eq_of_valid hLow hValRaw))
  have hValLow : Fir.Wasm.validateModule lowered = .ok () := by
    have hNames := Coverage.accepted_program_names_unique hAcc
    obtain ⟨_, l', _, _, hT', hVL'⟩ := GeneralCoverage.lowerWithTailCalls_ok_of_supported hSup.1 hNames
    exact (Except.ok.inj (hT'.symm.trans hTail)) ▸ hVL'
  -- No external imports in `raw`, `lowered`, `prepared`, `installed`, `routed`
  obtain ⟨declared, externals, _, hExtOk, _, _, hRawMod⟩ :=
    Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp hLow
  have hExtEmpty : externals = #[] := by
    have hNone : ∀ d ∈ m.program.decls, Fir.Wasm.externalDeclarationRow d = .ok none := by
      intro d hd; unfold Fir.Wasm.externalDeclarationRow
      cases hV : d.value with
      | code _ => rfl
      | extern attr => exact False.elim (hNoExterns d hd attr hV)
    have go : ∀ (xs : List (LCNF.Decl .impure)),
        (∀ d ∈ xs, Fir.Wasm.externalDeclarationRow d = .ok none) →
        xs.filterMapM Fir.Wasm.externalDeclarationRow = .ok [] := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons d rest ih =>
          intro hxs; simp [List.filterMapM_cons, hxs d List.mem_cons_self,
            ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)), Bind.bind, Except.bind]
    have hList := go m.program.decls.toList (fun d hd => hNone d (Array.mem_toList_iff.mp hd))
    rw [← Array.toArray_toList (xs := m.program.decls), List.filterMapM_toArray] at hExtOk
    rw [hList] at hExtOk; simp only [Functor.map, Except.map, Except.ok.injEq] at hExtOk
    exact hExtOk.symm
  have hRawNoExt : raw.imports.filter (·.operation?.isNone) = #[] := by
    rw [hRawMod]; unfold Fir.Wasm.loweredModule; dsimp only
    rw [hExtEmpty, Array.append_empty]
    exact runtimeImports_filter_none _
  have hLowNoExt : lowered.imports.filter (·.operation?.isNone) = #[] := by rw [hLowEq]; exact hRawNoExt
  let prep := BinaryNames.prepare lowered
  have hPrepNoExt : prep.imports.filter (·.operation?.isNone) = #[] := by
    unfold prep BinaryNames.prepare; dsimp only; split
    · exact hLowNoExt
    · simp only [bnRew, Array.filter_eq_empty_iff]
      intro imp himp
      obtain ⟨imp0, himp0, rfl⟩ := Array.mem_map.mp himp
      have h0 := (Array.filter_eq_empty_iff.mp hLowNoExt) imp0 himp0
      cases hK : imp0.key with
      | runtime _ => simp [Import.operation?]
      | external _ => simp [Import.operation?, hK] at h0
  have hRawMem : raw.memory = none := by rw [hRawMod]; rfl
  have hRawData : raw.dataSegments = #[] := by rw [hRawMod]; rfl
  have hPrepMem : prep.memory = none := by
    unfold prep BinaryNames.prepare; dsimp only; split <;> simp [bnRew, hLowEq, hRawMem]
  have hPrepData : prep.dataSegments = #[] := by
    unfold prep BinaryNames.prepare; dsimp only; split <;> simp [bnRew, hLowEq, hRawData]
  have hValPrep : Fir.Wasm.validateModule prep = .ok () := by
    obtain ⟨_, l', _, _, hT', hVP', _, _, _, _⟩ :=
      EncodeCoverage.prepared_then_routed_ok_of_accepted hAcc hSup hResExt
    have hLEq : l' = lowered := Except.ok.inj (hT'.symm.trans hTail)
    subst hLEq; exact hVP'
  -- Every function in `prep` has `name = binaryName orig` and every export in `prep` is `binaryName orig`
  have hPrepFnBin : ∀ fn ∈ prep.functions, ∃ n, fn.name = binaryName n := by
    intro fn hfn
    have hIn : fn.name ∈ prep.functions.toList.map Function.name :=
      List.mem_map.mpr ⟨fn, Array.mem_toList_iff.mpr hfn, rfl⟩
    rw [BinaryNames.prepare_definitions lowered] at hIn
    obtain ⟨n, _, hEq⟩ := List.mem_map.mp hIn
    exact ⟨n, hEq.symm⟩
  have hPrepExpBin : ∀ e ∈ prep.exports, ∃ n, e = binaryName n := by
    intro e he
    have hDef : ∀ n ∈ lowered.exports.toList, n ∈ lowered.functions.toList.map Function.name := by
      intro n hn
      have hIn := ecExportsInFunctions (ecValidateModuleParts hValLow).1 n (Array.mem_toList_iff.mp hn)
      simpa [Array.toList_map] using Array.mem_toList_iff.mpr hIn
    have hIn : e ∈ prep.exports.toList := Array.mem_toList_iff.mpr he
    rw [BinaryNames.prepare_exports lowered hDef] at hIn
    obtain ⟨n, _, hEq⟩ := List.mem_map.mp hIn
    exact ⟨n, hEq.symm⟩
  have hInstShape : installed = {
      prep with
      functions := prep.functions ++
        #[ResidentPanicReport.appendFunction floorReportDescriptor,
          ResidentPanicReport.resetFunction floorReportDescriptor]
      exports := prep.exports.push ResidentPanicReport.resetName
      memory := some ResidentRuntime.residentMemory } := by
    have hI2 := (LinkCoverage.installFunctions_ok_of_valid_no_panic hValPrep hPrepMem hPrepData
      (fun imp himp => by
        have h0 := (Array.filter_eq_empty_iff.mp hPrepNoExt) imp himp
        cases hK : imp.key <;> simp [ResidentPanicReport.isPanicImport, Import.declaration?, Import.operation?, hK] at h0 ⊢)
      (fun imp himp => by
        have h0 := (Array.filter_eq_empty_iff.mp hPrepNoExt) imp himp
        cases hK : imp.key <;> simp [Import.declaration?, Import.operation?, hK] at h0 ⊢)
      (fun fn hfn => by
        obtain ⟨n, hN⟩ := hPrepFnBin fn hfn
        have hD := binaryName_disjoint_all n
        rw [hN]; exact ⟨hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2⟩)
      (fun e he => by
        obtain ⟨n, rfl⟩ := hPrepExpBin e he
        exact (Symbol.binaryName_separate n).1)).1
    exact congrArg Prod.fst (Except.ok.inj (hInst.symm.trans hI2))
  -- Metadata of `routed` from `RoutedCoverage.route_preserves_metadata` + `route_preserves_extra_metadata`
  have hRM := RoutedCoverage.route_preserves_metadata hRouteInst
  have hRME := route_preserves_extra_metadata hRouteInst
  have hNoExtR : routed.imports.filter (·.operation?.isNone) = #[] := by
    rw [hRM.1, hInstShape]; exact hPrepNoExt
  have hMemR : routed.memory = some ResidentRuntime.residentMemory := by
    rw [hRME.1, hInstShape]
  have hDataR : routed.dataSegments = #[] := by
    rw [hRME.2.1, hInstShape]; exact hPrepData
  have hRtOpsR : routed.runtimeOperations = prep.runtimeOperations := by
    rw [hRM.2.2.2.1, hInstShape]
  have hCoreLow : CoreLinkableModule lowered := by
    have hCR := hCore raw hLow
    rw [hLowEq]; exact hCR
  have hCoreR : CoreLinkableModule routed := by
    have hCP := coreLinkableModule_of_prepare lowered hCoreLow
    refine ⟨by rw [hRtOpsR]; exact hCP.1,
      by rw [hRME.2.2.1, hInstShape]; exact hCP.2.1,
      by rw [hRME.2.2.2, hInstShape]; exact hCP.2.2.1,
      by rw [hRME.2.2.2, hInstShape]; exact hCP.2.2.2⟩
  -- `CacheGlobalsBacked routed` via `StrictCacheGlobalsBacked`!
  have hStrictLow : ∀ f ∈ lowered.functions, StrictCacheGlobalsBacked lowered.initializers f.body f.body := by
    intro f hf
    rw [hLowEq] at hf ⊢
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
    exact strictCache_of_tailCall raw.initializers g (strictCache_of_lower hLow g hg)
  have hStrictPrep := strictCache_of_prepare lowered hStrictLow
  have hStrictInst : ∀ f ∈ installed.functions, StrictCacheGlobalsBacked installed.initializers f.body f.body := by
    intro f hf
    rw [hInstShape] at hf ⊢; dsimp only at hf ⊢
    rcases Array.mem_append.mp hf with hP | hAR
    · exact hStrictPrep f hP
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hAR
      rcases hAR with rfl | rfl
      · exact strictCache_of_noGlobalAccess _ _ _ panicReport_noGlobalAccess.1
      · exact strictCache_of_noGlobalAccess _ _ _ panicReport_noGlobalAccess.2
  have hInstInitNd : installed.initializers.toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ ((moduleShapeFacts_iff installed).mp (ecValidateModuleParts hValInst).1).initializersNodup
  have hCacheR : CacheGlobalsBacked routed :=
    cacheGlobalsBacked_of_route installed routed _ hInstInitNd hStrictInst hRouteInst
  -- Track properties of every function in `routed.functions` via `route_fn_properties`
  have hInitBin : ∀ nm ∈ installed.initializers, ∃ n, nm = binaryName n := by
    intro nm hnm
    have hInFns : nm ∈ installed.functions.map (·.name) := by
      have hFactsI : ModuleShapeFacts installed := (moduleShapeFacts_iff installed).mp (ecValidateModuleParts hValInst).1
      obtain ⟨sig, hSig, _, _⟩ := hFactsI.initializersValid nm (Array.mem_toList_iff.mpr hnm)
      have hNoExtI : installed.imports.filter (·.operation?.isNone) = #[] := by rw [hInstShape]; exact hPrepNoExt
      have hIImps := imports_eq_runtimeImports_of_noExt installed hFactsI.importPrefixValid hNoExtI
      have hIFnNd := firstDuplicateIndexed?_none_nodup _ hFactsI.fnNamesNodup
      have hDecl := (checkIndex_eq_of_runtimeImports installed hIImps hIFnNd).2.1 nm
      rw [hDecl] at hSig
      cases hF : installed.functions.find? (·.name == nm) with
      | none => rw [hF] at hSig; cases hSig
      | some fn =>
          rw [← Array.find?_toList] at hF
          have hEqB := List.find?_some hF
          exact Array.mem_map.mpr ⟨fn, Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF),
            beq_iff_eq.mp hEqB⟩
    have hInPrep : nm ∈ prep.initializers := by rw [hInstShape] at hnm; exact hnm
    have hFactsP : ModuleShapeFacts prep := (moduleShapeFacts_iff prep).mp (ecValidateModuleParts hValPrep).1
    obtain ⟨sig, hSig, _, _⟩ := hFactsP.initializersValid nm (Array.mem_toList_iff.mpr hInPrep)
    have hPImps := imports_eq_runtimeImports_of_noExt prep hFactsP.importPrefixValid hPrepNoExt
    have hPFnNd := firstDuplicateIndexed?_none_nodup _ hFactsP.fnNamesNodup
    have hDecl := (checkIndex_eq_of_runtimeImports prep hPImps hPFnNd).2.1 nm
    rw [hDecl] at hSig
    cases hF : prep.functions.find? (·.name == nm) with
    | none => rw [hF] at hSig; cases hSig
    | some fn =>
        rw [← Array.find?_toList] at hF
        have hEqB := List.find?_some hF
        obtain ⟨n, hN⟩ := hPrepFnBin fn (Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF))
        exact ⟨n, (beq_iff_eq.mp hEqB).symm.trans hN⟩
  let PFn (fn : Function) : Prop :=
    coreFamilyOfName fn.name = 0 ∧
    fn.name ≠ rlRewriteProbeName ∧
    fn.name ∉ ResidentFallback.helperNames.toList ∧
    ((∀ b ∈ (ResidentArray.boundsFunctions none).toList, fn.name ≠ b.name) ∧
     (∀ r ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList, fn.name ≠ r.name)) ∧
    (∀ f ∈ (#[ResidentPanicReport.appendFunction floorReportDescriptor,
              ResidentPanicReport.appendBoundsFunction floorReportDescriptor,
              ResidentPanicReport.resetFunction floorReportDescriptor] : Array Function).toList,
      fn.name = f.name → fn = f) ∧
    ((fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
      fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
     (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
      fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false))
  have hRoutedFnAll : ∀ fn ∈ routed.functions, PFn fn := by
    have hArrNoPrefixed : ∀ (arr : Array (FVarId × AbiKind)) (tgt : FVarId),
        (∀ p ∈ arr, p.1.name.toString.startsWith "_fir_" = false ∧ p.1.name.toString.startsWith "inline" = false) →
        (tgt.name.toString.startsWith "_fir_" = true ∨ tgt.name.toString.startsWith "inline" = true) →
        arr.any (·.1 == tgt) = false := by
      intro arr tgt hArr hTgt
      rw [Array.any_eq_false]
      intro i hi hEq
      have hEq' := beq_iff_eq.mp hEq
      have hSW := hArr arr[i] (Array.getElem_mem hi)
      rw [hEq'] at hSW
      rcases hTgt with h1 | h2
      · rw [h1] at hSW; cases hSW.1
      · rw [h2] at hSW; cases hSW.2
    have hObjPref : rrInlineGetTagObjectLocal.name.toString.startsWith "_fir_" = true ∨
        rrInlineGetTagObjectLocal.name.toString.startsWith "inline" = true :=
      lcCallSiteLocalsPrefixed .getTag (by decide +kernel) rrGetTagCallSiteRewrite
        (by change rrGetTagCallSiteRewrite ∈ #[rrGetTagCallSiteRewrite]; simp)
        (rrInlineGetTagObjectLocal, .tobject) (by decide +kernel)
    have hResPref : rrInlineGetTagResultLocal.name.toString.startsWith "_fir_" = true ∨
        rrInlineGetTagResultLocal.name.toString.startsWith "inline" = true :=
      lcCallSiteLocalsPrefixed .getTag (by decide +kernel) rrGetTagCallSiteRewrite
        (by change rrGetTagCallSiteRewrite ∈ #[rrGetTagCallSiteRewrite]; simp)
        (rrInlineGetTagResultLocal, .uint64) (by decide +kernel)
    refine route_fn_properties installed routed _ PFn ?_ ?_ ?_ hRouteInst
    · intro fn hfn
      rw [hInstShape] at hfn; dsimp only at hfn
      rcases Array.mem_append.mp hfn with hP | hAR
      · obtain ⟨n, hN⟩ := hPrepFnBin fn hP
        have hD := binaryName_disjoint_all n
        have hLoc := BinaryNames.prepare_locals_separate lowered fn hP
        refine ⟨hN ▸ hD.1, hN ▸ hD.2.1, hN ▸ hD.2.2.1, ⟨hN ▸ hD.2.2.2.1, hN ▸ hD.2.2.2.2.1⟩, ?_, ?_⟩
        · intro f hf hEq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact absurd (hN.symm.trans hEq) hD.2.2.2.2.2.1
          · exact absurd (hN.symm.trans hEq) hD.2.2.2.2.2.2.1
          · exact absurd (hN.symm.trans hEq) hD.2.2.2.2.2.2.2
        · exact ⟨⟨hArrNoPrefixed fn.params _ hLoc.1 hObjPref,
                  hArrNoPrefixed fn.locals _ hLoc.2 hObjPref⟩,
                 ⟨hArrNoPrefixed fn.params _ hLoc.1 hResPref,
                  hArrNoPrefixed fn.locals _ hLoc.2 hResPref⟩⟩
      · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hAR
        rcases hAR with rfl | rfl
        · refine ⟨coreFamilyOfName_zero_specials.2.1, by decide +kernel, by decide +kernel,
            ⟨fun b hb => by
               have := List.all_eq_true.mp (by decide +kernel :
                 ((ResidentArray.boundsFunctions none).toList.all fun b => b.name != ResidentPanicReport.appendName) = true) b hb
               exact (bne_iff_ne.mp this).symm,
             fun r hr => by
               have := List.all_eq_true.mp (by decide +kernel :
                 ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.all fun r => r.name != ResidentPanicReport.appendName) = true) r hr
               exact (bne_iff_ne.mp this).symm⟩,
            ?_,
            ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩⟩
          intro f hf hEq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl <;> first | rfl | exact absurd hEq (by decide +kernel)
        · refine ⟨coreFamilyOfName_zero_specials.2.2.2.1, by decide +kernel, by decide +kernel,
            ⟨fun b hb => by
               have := List.all_eq_true.mp (by decide +kernel :
                 ((ResidentArray.boundsFunctions none).toList.all fun b => b.name != ResidentPanicReport.resetName) = true) b hb
               exact (bne_iff_ne.mp this).symm,
             fun r hr => by
               have := List.all_eq_true.mp (by decide +kernel :
                 ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.all fun r => r.name != ResidentPanicReport.resetName) = true) r hr
               exact (bne_iff_ne.mp this).symm⟩,
            ?_,
            ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩⟩
          intro f hf hEq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl <;> first | rfl | exact absurd hEq (by decide +kernel)
    · intro mod fn nm slot kind _ hP hNmIn hFnNm
      obtain ⟨n, hBin⟩ := hInitBin nm hNmIn
      have hD := binaryName_disjoint_all n
      refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, ?_,
        ⟨⟨hP.2.2.2.2.2.1.1, by simp⟩, ⟨hP.2.2.2.2.2.2.1, by simp⟩⟩⟩
      intro f hf hEq
      have hNmEq : binaryName n = f.name := hBin.symm.trans (hFnNm.symm.trans hEq)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact absurd hNmEq hD.2.2.2.2.2.1
      · exact absurd hNmEq hD.2.2.2.2.2.2.1
      · exact absurd hNmEq hD.2.2.2.2.2.2.2
    · intro mod fn nm _ hP _ _
      have hFE := freshEvaluator_disjoint mod nm
      refine ⟨hFE.1, hFE.2.1, hFE.2.2.1, ⟨hFE.2.2.2.1, hFE.2.2.2.2.1⟩, ?_, hP.2.2.2.2.2⟩
      intro f hf hEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact absurd hEq hFE.2.2.2.2.2.1
      · exact absurd hEq hFE.2.2.2.2.2.2.1
      · exact absurd hEq hFE.2.2.2.2.2.2.2
  -- Discharge `linkModule_and_finalize_ok_of_core`!
  obtain ⟨pruned, final, hLinkModOk, hInstBoundsEq, hResOk⟩ :=
    linkModule_and_finalize_ok_of_core prep installed routed entries
      hEntriesNd hValInst hRouteInst hValR hCacheR hMemR hDataR hNoExtR
      (by rw [hRtOpsR]) (by rw [hRtOpsR]) hCoreR
      (fun fn hfn => (hRoutedFnAll fn (Array.mem_toList_iff.mp hfn)).1)
      (fun fn hfn => (hRoutedFnAll fn (Array.mem_toList_iff.mp hfn)).2.1)
      (fun fn hfn => (hRoutedFnAll fn (Array.mem_toList_iff.mp hfn)).2.2.1)
      (fun fn hfn => (hRoutedFnAll fn (Array.mem_toList_iff.mp hfn)).2.2.2.1)
      (fun f hf c hc hEq => (hRoutedFnAll c (Array.mem_toList_iff.mp hc)).2.2.2.2.1 f hf hEq)
      (by
        rw [hRM.2.1, hInstShape]; dsimp only
        rw [Array.any_eq_false]
        intro i hi hEqB
        have hEqMem := beq_iff_eq.mp hEqB
        have hMem : (prep.exports.push ResidentPanicReport.resetName)[i] ∈
            prep.exports.push ResidentPanicReport.resetName := Array.getElem_mem hi
        rcases Array.mem_push.mp hMem with hP | hEq
        · obtain ⟨n, hN⟩ := hPrepExpBin _ hP
          rw [hN] at hEqMem; exact (Symbol.binaryName_separate n).1 hEqMem
        · rw [hEq] at hEqMem; exact lcResetNeMem hEqMem)
      (fun e he => Array.mem_toList_iff.mpr (hExpReady e (Array.mem_toList_iff.mp he)).1)
      (by rw [hRM.2.1, hInstShape]; simp)
      (fun fn hfn => (hRoutedFnAll fn (Array.mem_toList_iff.mp hfn)).2.2.2.2.2)
  -- Compose `ResidentPanicReport.link`
  have hLinkOk : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy prep (entries.map binaryName))
      prep = .ok (final, floorReportDescriptor) := by
    change ResidentPanicReport.installFunctions { capacity := floorReportBytes } prep =
      .ok (installed, floorReportDescriptor) at hInst
    unfold ResidentPanicReport.link
    simp only [hInst, Bind.bind, Except.bind, Except.mapError, pure, Except.pure]
    have hPolEq :
        { ResidentLinker.closedApplicationAvailablePolicy prep (entries.map binaryName) with
          publicExports :=
            (ResidentLinker.closedApplicationAvailablePolicy prep (entries.map binaryName)).publicExports.map
              (·.push ResidentPanicReport.resetName) } =
        closedReportPolicy prep entries := rfl
    rw [hPolEq, hLinkModOk]; dsimp only; rw [hInstBoundsEq, hResOk]
  obtain ⟨hValFin, hMemFin, hOpsFin, hImpFin, _, hAllE⟩ :=
    LinkCoverage.link_postconditions_of_ok hLinkOk
  exact ⟨lowered, final, hTail, hLinkOk, hValFin, hMemFin, hImpFin, hOpsFin, hAllE⟩

/-- **Stage 4 General Core + Closures `compileBinaryArtifact` Coverage:**
Composes `link_ok_of_general_core_accepted` with `LinkCoverage.compileBinaryArtifact_of_link_ok`:
for EVERY accepted, entry-supported Impure program with no external declarations
whose lowered module satisfies `CoreLinkableModule raw`, `compileBinaryArtifact`
NEVER fails in lowering, tail-call rewriting, name preparation, export routing,
resident linking, closure checks, or binary encoding — it either produces a
valid `BinaryArtifact` within `maxBinaryBytes` (exporting and defining every
`binaryName e`) or hits `binaryTooLargeError`. -/
theorem compileBinaryArtifact_ok_of_general_core_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hNoExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr → False)
    (hCore : ∀ raw, Fir.Wasm.lower m.program = .ok raw → CoreLinkableModule raw)
    (hEntriesNd : entries.toList.Nodup) :
    (∃ art : BinaryArtifact,
      compileBinaryArtifact m.program entries = .ok art ∧
      art.bytes.size ≤ maxBinaryBytes ∧
      (∀ e ∈ entries,
        binaryName e ∈ art.linked.exports ∧
        ∃ fn ∈ art.linked.functions, fn.name = binaryName e)) ∨
    ∃ n, compileBinaryArtifact m.program entries = .error (binaryTooLargeError n) := by
  obtain ⟨source, linked, hTail, hLink, _, _, _, _, _⟩ :=
    link_ok_of_general_core_accepted hAcc hSup hNoExterns hCore hEntriesNd
  rcases LinkCoverage.compileBinaryArtifact_of_link_ok hTail hLink with
    ⟨art, hArt, _, _, hSz, hAllE⟩ | hLarge
  · exact Or.inl ⟨art, hArt, hSz, hAllE⟩
  · exact Or.inr hLarge

/-! ### Positive General Regression Witness (Closures + Lazy Cached Constant + Ctor/UProj/USet/Cases/RC) -/

mutual
private def instrAllRuntimeOpsBool (p : RuntimeOp → Bool) : Instruction → Bool
  | .call (.runtime op) => p op
  | .block _ b | .loop _ b => instrsAllRuntimeOpsBool p b
  | .ifElse t e => instrsAllRuntimeOpsBool p t && instrsAllRuntimeOpsBool p e
  | _ => true
private def instrsAllRuntimeOpsBool (p : RuntimeOp → Bool) : List Instruction → Bool
  | [] => true
  | i :: rest => instrAllRuntimeOpsBool p i && instrsAllRuntimeOpsBool p rest
end

mutual
private def instrRuntimeOpCount : Instruction → Nat
  | .call (.runtime _) => 1
  | .block _ b | .loop _ b => instrsRuntimeOpCount b
  | .ifElse t e => instrsRuntimeOpCount t + instrsRuntimeOpCount e
  | _ => 0
private def instrsRuntimeOpCount : List Instruction → Nat
  | [] => 0
  | i :: rest => instrRuntimeOpCount i + instrsRuntimeOpCount rest
end

mutual
private theorem collectInstruction_bounds (p : RuntimeOp → Bool) (i : Instruction)
    (st : Array RuntimeOp × Std.HashSet RuntimeOp)
    (hSt : ∀ op ∈ st.1, p op = true) (hP : instrAllRuntimeOpsBool p i = true) :
    (∀ op ∈ (collectRuntimeOpsFrom.collectInstruction st i).1, p op = true) ∧
    (collectRuntimeOpsFrom.collectInstruction st i).1.size ≤ st.1.size + instrRuntimeOpCount i := by
  cases i with
  | call tgt =>
      cases tgt with
      | declaration _ =>
          unfold collectRuntimeOpsFrom.collectInstruction
          exact ⟨hSt, Nat.le_add_right _ _⟩
      | runtime op =>
          unfold collectRuntimeOpsFrom.collectInstruction
          split
          · exact ⟨hSt, by simp [instrRuntimeOpCount]⟩
          · refine ⟨fun x hx => ?_, by simp [instrRuntimeOpCount]⟩
            rcases Array.mem_push.mp hx with hIn | rfl
            · exact hSt x hIn
            · exact hP
  | block _ b =>
      unfold collectRuntimeOpsFrom.collectInstruction
      exact collectInstructions_bounds p b st hSt hP
  | loop _ b =>
      unfold collectRuntimeOpsFrom.collectInstruction
      exact collectInstructions_bounds p b st hSt hP
  | ifElse t e =>
      unfold collectRuntimeOpsFrom.collectInstruction
      simp only [instrAllRuntimeOpsBool, Bool.and_eq_true] at hP
      obtain ⟨hT1, hT2⟩ := collectInstructions_bounds p t st hSt hP.1
      obtain ⟨hE1, hE2⟩ := collectInstructions_bounds p e _ hT1 hP.2
      exact ⟨hE1, by simp only [instrRuntimeOpCount]; omega⟩
  | _ =>
      unfold collectRuntimeOpsFrom.collectInstruction
      exact ⟨hSt, Nat.le_add_right _ _⟩

private theorem collectInstructions_bounds (p : RuntimeOp → Bool) (xs : List Instruction)
    (st : Array RuntimeOp × Std.HashSet RuntimeOp)
    (hSt : ∀ op ∈ st.1, p op = true) (hP : instrsAllRuntimeOpsBool p xs = true) :
    (∀ op ∈ (xs.foldl collectRuntimeOpsFrom.collectInstruction st).1, p op = true) ∧
    (xs.foldl collectRuntimeOpsFrom.collectInstruction st).1.size ≤ st.1.size + instrsRuntimeOpCount xs := by
  cases xs with
  | nil => exact ⟨hSt, by simp [instrsRuntimeOpCount]⟩
  | cons hd tl =>
      simp only [instrsAllRuntimeOpsBool, Bool.and_eq_true] at hP
      obtain ⟨h1, h2⟩ := collectInstruction_bounds p hd st hSt hP.1
      obtain ⟨h3, h4⟩ := collectInstructions_bounds p tl _ h1 hP.2
      exact ⟨h3, by simp only [List.foldl_cons, instrsRuntimeOpCount] at h4 ⊢; omega⟩
end

private theorem collectRuntimeOps_bounds (p : RuntimeOp → Bool) (fns : Array Function)
    (hAll : fns.toList.all (fun f => instrsAllRuntimeOpsBool p f.body) = true) :
    (∀ op ∈ collectRuntimeOps fns, p op = true) ∧
    (collectRuntimeOps fns).size ≤ fns.foldl (fun n f => n + instrsRuntimeOpCount f.body) 0 := by
  have hFns : ∀ (fs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp) (acc : Nat),
      (∀ op ∈ st.1, p op = true) → st.1.size ≤ acc →
      fs.all (fun f => instrsAllRuntimeOpsBool p f.body) = true →
      (∀ op ∈ (fs.foldl (fun s f => f.body.foldl collectRuntimeOpsFrom.collectInstruction s) st).1, p op = true) ∧
      (fs.foldl (fun s f => f.body.foldl collectRuntimeOpsFrom.collectInstruction s) st).1.size ≤
        fs.foldl (fun n f => n + instrsRuntimeOpCount f.body) acc := by
    intro fs; induction fs with
    | nil => intro st acc hSt hSz _; exact ⟨hSt, hSz⟩
    | cons f rest ih =>
        intro st acc hSt hSz hA
        simp only [List.all_cons, Bool.and_eq_true, List.foldl_cons] at hA ⊢
        obtain ⟨h1, h2⟩ := collectInstructions_bounds p f.body st hSt hA.1
        exact ih _ (acc + instrsRuntimeOpCount f.body) h1 (by omega) hA.2
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
  exact hFns fns.toList (#[], _) 0 (fun _ h => by simp at h) (Nat.le_refl 0) hAll

private theorem collectClosureDispatch_size_le (ops : Array RuntimeOp) :
    (Fir.Wasm.collectClosureDispatch ops).size ≤ ops.size := by
  have go : ∀ (xs : List RuntimeOp) (acc : Array Name),
      (xs.foldl (fun targets operation =>
        match operation.closureTarget? with
        | none => targets
        | some target => if targets.contains target then targets else targets.push target) acc).size ≤
      acc.size + xs.length := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons op rest ih =>
        intro acc; simp only [List.foldl_cons, List.length_cons]
        have h1 : (match op.closureTarget? with
            | none => acc
            | some target => if acc.contains target then acc else acc.push target).size ≤ acc.size + 1 := by
          cases op.closureTarget? with
          | none => dsimp only; omega
          | some t => dsimp only; split <;> simp
        exact Nat.le_trans (ih _) (by omega)
  unfold Fir.Wasm.collectClosureDispatch
  rw [← Array.foldl_toList]
  have hG := go ops.toList #[]
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at hG
  exact hG

private theorem collectClosureDescriptors_bounds (ops : Array RuntimeOp) :
    (Fir.Wasm.collectClosureDescriptors ops).size ≤ ops.size ∧
    ∀ d ∈ Fir.Wasm.collectClosureDescriptors ops,
      ∃ op ∈ ops, op.closureDescriptor? = some d := by
  have go : ∀ (xs : List RuntimeOp) (acc : Array (Array AbiKind)),
      (∀ d ∈ acc, ∃ op ∈ ops, op.closureDescriptor? = some d) →
      (∀ op ∈ xs, op ∈ ops) →
      (xs.foldl (fun descriptors operation =>
        match operation.closureDescriptor? with
        | none => descriptors
        | some descriptor =>
            if descriptors.contains descriptor then descriptors else descriptors.push descriptor) acc).size ≤
        acc.size + xs.length ∧
      ∀ d ∈ xs.foldl (fun descriptors operation =>
        match operation.closureDescriptor? with
        | none => descriptors
        | some descriptor =>
            if descriptors.contains descriptor then descriptors else descriptors.push descriptor) acc,
        ∃ op ∈ ops, op.closureDescriptor? = some d := by
    intro xs; induction xs with
    | nil => intro acc hAcc _; exact ⟨by simp, hAcc⟩
    | cons op rest ih =>
        intro acc hAcc hSub; simp only [List.foldl_cons, List.length_cons]
        have hStep : (match op.closureDescriptor? with
            | none => acc
            | some d => if acc.contains d then acc else acc.push d).size ≤ acc.size + 1 ∧
            ∀ d ∈ (match op.closureDescriptor? with
              | none => acc
              | some d => if acc.contains d then acc else acc.push d),
              ∃ op' ∈ ops, op'.closureDescriptor? = some d := by
          cases hD : op.closureDescriptor? with
          | none => dsimp only; exact ⟨by omega, hAcc⟩
          | some d0 =>
              dsimp only; split
              · exact ⟨by omega, hAcc⟩
              · refine ⟨by simp, fun d hd => ?_⟩
                rcases Array.mem_push.mp hd with hIn | rfl
                · exact hAcc d hIn
                · exact ⟨op, hSub op List.mem_cons_self, hD⟩
        obtain ⟨hS1, hS2⟩ := ih _ hStep.2 (fun y hy => hSub y (List.mem_cons_of_mem _ hy))
        exact ⟨Nat.le_trans hS1 (by omega), hS2⟩
  unfold Fir.Wasm.collectClosureDescriptors
  rw [← Array.foldl_toList]
  have hRes := go ops.toList #[] (fun _ h => by simp at h) (fun _ h => Array.mem_toList_iff.mp h)
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at hRes
  exact hRes

/-- Minimal non-vacuity and regression witness exercising:
- a lazy cached constant (`cachedVal : object`, emitting `.allocCtor`+`.uset` and `initializers = #[`cachedVal]`),
- a 2-function closure program (`mkPair : object → object → object`, partially applied via `.pap` and invoked via `.fvar` closure dispatch — verifying `35ee1743a` without any `ClosureMatchIncReady` assumption!),
- constructor allocation (`.ctor` with 2 object fields + 1 `usize` field), `.uset`, `.uproj`, `.oproj`, `.inc`, `.dec`, and `.cases` (`.getTag`). -/
private def witnessLeafCtorInfo : LCNF.CtorInfo :=
  { name := `Leaf.mk, cidx := 0, size := 0, usize := 1, ssize := 0 }

private def witnessCtorInfo : LCNF.CtorInfo :=
  { name := `PairU.mk, cidx := 0, size := 2, usize := 1, ssize := 0 }

private def witnessCachedCode : LCNF.Code .impure :=
  .let { fvarId := ⟨`u7⟩, binderName := `u7, type := LCNF.ImpureType.usize,
         value := .lit (.usize 7) }
  (.let { fvarId := ⟨`leaf⟩, binderName := `leaf, type := LCNF.ImpureType.object,
          value := .ctor witnessLeafCtorInfo #[] }
  (.uset ⟨`leaf⟩ 0 ⟨`u7⟩
    (.return ⟨`leaf⟩)))

private def witnessCachedDecl : LCNF.Decl .impure := {
  name := `cachedVal
  levelParams := []
  type := LCNF.ImpureType.object
  params := #[]
  value := .code witnessCachedCode
  inlineAttr? := none }

private def witnessMkPairCode : LCNF.Code .impure :=
  .let { fvarId := ⟨`u0⟩, binderName := `u0, type := LCNF.ImpureType.usize,
         value := .lit (.usize 42) }
  (.let { fvarId := ⟨`box⟩, binderName := `box, type := LCNF.ImpureType.object,
          value := .ctor witnessCtorInfo #[.fvar ⟨`a⟩, .fvar ⟨`b⟩] }
  (.uset ⟨`box⟩ 2 ⟨`u0⟩
    (.return ⟨`box⟩)))

private def witnessMkPairDecl : LCNF.Decl .impure := {
  name := `mkPair
  levelParams := []
  type := LCNF.ImpureType.object
  params := #[
    { fvarId := ⟨`a⟩, binderName := `a, type := LCNF.ImpureType.object, borrow := false },
    { fvarId := ⟨`b⟩, binderName := `b, type := LCNF.ImpureType.object, borrow := false }]
  value := .code witnessMkPairCode
  inlineAttr? := none }

private def witnessMainCode : LCNF.Code .impure :=
  .let { fvarId := ⟨`cv⟩, binderName := `cv, type := LCNF.ImpureType.object,
         value := .fap `cachedVal #[] }
  (.inc ⟨`cv⟩ 1 true false
  (.let { fvarId := ⟨`cls⟩, binderName := `cls, type := LCNF.ImpureType.tobject,
          value := .pap `mkPair #[.fvar ⟨`cv⟩] }
  (.let { fvarId := ⟨`pair⟩, binderName := `pair, type := LCNF.ImpureType.tobject,
          value := .fvar ⟨`cls⟩ #[.fvar ⟨`cv⟩] }
  (.cases ⟨`PairU, LCNF.ImpureType.usize, ⟨`pair⟩, #[
      .ctorAlt witnessCtorInfo (
        .let { fvarId := ⟨`fst⟩, binderName := `fst, type := LCNF.ImpureType.tobject,
               value := .oproj 0 ⟨`pair⟩ }
        (.let { fvarId := ⟨`uOut⟩, binderName := `uOut, type := LCNF.ImpureType.usize,
                value := .uproj 2 ⟨`pair⟩ }
        (.dec ⟨`pair⟩ 1 true false none
          (.return ⟨`uOut⟩)))),
      .default (
        .dec ⟨`pair⟩ 1 true false none
        (.let { fvarId := ⟨`uDef⟩, binderName := `uDef, type := LCNF.ImpureType.usize,
                value := .lit (.usize 0) }
          (.return ⟨`uDef⟩)))]⟩))))

private def witnessMainDecl : LCNF.Decl .impure := {
  name := `main
  levelParams := []
  type := LCNF.ImpureType.usize
  params := #[]
  value := .code witnessMainCode
  inlineAttr? := none }

private def generalCoreWitnessProgram : ImpureProgram :=
  { decls := #[witnessCachedDecl, witnessMkPairDecl, witnessMainDecl] }

private def generalCoreWitnessModule : Spec.Module :=
  Spec.Module.ofProgram generalCoreWitnessProgram
    (metadata := fun n => if n == `cachedVal || n == `main then { initClass := .closedLazy } else {})

private theorem witness_bindersUnique_go_nil (seen : Std.HashSet Name) :
    ImpureHygiene.bindersUnique.go seen [] = true := by
  unfold ImpureHygiene.bindersUnique.go; rfl

/-- Declaring the cached constants adds at most one operation for each of them. -/
private theorem addDeclaredCacheOps_size_le (names : Array Name) (declared : Array Function)
    (operations : Array RuntimeOp) :
    (Fir.Wasm.addDeclaredCacheOps names declared operations).size ≤ operations.size + names.size := by
  unfold Fir.Wasm.addDeclaredCacheOps
  apply Array.foldl_induction
    (motive := fun (i : Nat) (ops : Array RuntimeOp) => ops.size ≤ operations.size + i)
  · exact Nat.le_refl _
  · intro i ops h
    have hUniq : ∀ op : RuntimeOp, (Fir.Wasm.addUnique ops op).size ≤ ops.size + 1 := by
      intro op; unfold Fir.Wasm.addUnique; split <;> simp
    split
    · split
      · split
        · exact Nat.le_trans (hUniq _) (by omega)
        · omega
      · omega
    · omega

/-- Both constants of the witness get a cache slot: `cachedVal`, which is called, and `main`. -/
private theorem generalCoreWitness_cachedDeclarationNames :
    Fir.Wasm.cachedDeclarationNames generalCoreWitnessProgram = #[`cachedVal, `main] := by
  decide +kernel

private theorem witness_bindersUnique_go_cons (seen : Std.HashSet Name) (x : FVarId) (xs : List FVarId) :
    ImpureHygiene.bindersUnique.go seen (x :: xs) =
      (!seen.contains x.name && ImpureHygiene.bindersUnique.go (seen.insert x.name) xs) := by
  conv => lhs; unfold ImpureHygiene.bindersUnique.go

/-- Positive general regression witness: `generalCoreWitnessModule` (combining a
lazy cached constant, a 2-function partial-application/closure-dispatch chain,
`ctor`/`oproj`/`uproj`/`uset`, `inc`/`dec`, and `cases`/`getTag`) satisfies
`Accepted`, `(binaryBackend lookupExport).Supported`, and `CoreLinkableModule`,
and compiles cleanly through `link_ok_of_general_core_accepted` and
`compileBinaryArtifact_ok_of_general_core_accepted`! -/
theorem generalCoreWitness_compiles {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted generalCoreWitnessModule `main ∧
    (binaryBackend lookupExport).Supported generalCoreWitnessModule.program #[`main, `cachedVal] ∧
    (∃ source linked,
      Fir.Compiler.Contract.lowerWithTailCalls generalCoreWitnessModule.program = .ok source ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare source) (#[`main, `cachedVal].map binaryName))
        (BinaryNames.prepare source) = .ok (linked, floorReportDescriptor) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory.isSome = true ∧
      linked.imports = #[] ∧
      linked.runtimeOperations = #[] ∧
      (∀ e ∈ #[`main, `cachedVal],
        binaryName e ∈ linked.exports ∧
        ∃ fn ∈ linked.functions, fn.name = binaryName e)) ∧
    ((∃ art : BinaryArtifact,
      compileBinaryArtifact generalCoreWitnessModule.program #[`main, `cachedVal] = .ok art ∧
      art.bytes.size ≤ maxBinaryBytes ∧
      (∀ e ∈ #[`main, `cachedVal],
        binaryName e ∈ art.linked.exports ∧
        ∃ fn ∈ art.linked.functions, fn.name = binaryName e)) ∨
     ∃ n, compileBinaryArtifact generalCoreWitnessModule.program #[`main, `cachedVal] = .error (binaryTooLargeError n)) := by
  have hHygCached : ImpureHygiene.declHygienic witnessCachedDecl = true := by
    simp [ImpureHygiene.declHygienic, witnessCachedDecl, witnessCachedCode, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, witness_bindersUnique_go_cons,
      witness_bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
      ImpureHygiene.argsScoped, LCNF.ImpureType.object, LCNF.ImpureType.usize]
  have hHygMkPair : ImpureHygiene.declHygienic witnessMkPairDecl = true := by
    simp [ImpureHygiene.declHygienic, witnessMkPairDecl, witnessMkPairCode, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, witness_bindersUnique_go_cons,
      witness_bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
      ImpureHygiene.argsScoped, ImpureHygiene.argScoped,
      LCNF.ImpureType.object, LCNF.ImpureType.usize]
  have hHygMain : ImpureHygiene.declHygienic witnessMainDecl = true := by
    have hBind : ImpureHygiene.bindersUnique
        (ImpureHygiene.paramIds witnessMainDecl.params ++ ImpureHygiene.codeBinders witnessMainCode) = true := by
      simp [witnessMainDecl, witnessMainCode, ImpureHygiene.paramIds, ImpureHygiene.codeBinders,
        ImpureHygiene.altsBinders, LCNF.Cases.alts, LCNF.Alt.getCode, ImpureHygiene.bindersUnique,
        witness_bindersUnique_go_cons, witness_bindersUnique_go_nil]
    have hSc : ImpureHygiene.codeScoped { vars := ImpureHygiene.paramIds witnessMainDecl.params } witnessMainCode = true := by
      decide +kernel
    have hTy : ImpureHygiene.exprScoped (ImpureHygiene.paramIds witnessMainDecl.params) witnessMainDecl.type = true := by
      decide +kernel
    unfold ImpureHygiene.declHygienic
    dsimp only
    rw [show witnessMainDecl.value = .code witnessMainCode from rfl]
    dsimp only
    rw [hBind, hTy, hSc]; simp [witnessMainDecl]
  have hUnref : Unrefined.unrefined generalCoreWitnessModule `main = true := by
    apply Unrefined.unrefined_of_program
    intro d hd p hp
    simp only [generalCoreWitnessModule, Spec.Module.ofProgram, generalCoreWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [witnessCachedDecl] at hp
    · simp only [witnessMkPairDecl, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl
    · simp [witnessMainDecl] at hp
  have hMod : Spec.checkModule .bits32 generalCoreWitnessModule = true := by
    have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC generalCoreWitnessProgram = true := by
      simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
      refine ⟨⟨by decide +kernel, ?_⟩, ?_⟩
      · rw [Array.all_eq_true']; intro d hd
        simp only [generalCoreWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact hHygCached
        · exact hHygMkPair
        · exact hHygMain
      · rw [Array.all_eq_true']; intro d hd
        simp only [generalCoreWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> decide +kernel
    simp only [Spec.checkModule, generalCoreWitnessModule, Spec.Module.ofProgram, hTyped,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rw [Array.all_eq_true']; intro d hd
    simp only [generalCoreWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel
  have hAcc : Accepted generalCoreWitnessModule `main := by
    refine ⟨?_, hUnref⟩
    unfold Spec.checkTier1Wide
    cases h1 : Spec.checkTier1Closures .bits32 generalCoreWitnessModule `main with
    | ok _ => rfl
    | error _ =>
        simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hCert : (Spec.RC.certifyClosures true .bits32 generalCoreWitnessModule `main).isOk = true := by
          decide +kernel
        cases hC1 : Spec.RC.certifyClosures true .bits32 generalCoreWitnessModule `main with
        | ok _ => rfl
        | error _ => simp [hC1, Except.isOk, Except.toBool] at hCert
  have hWasmSup : Fir.Wasm.WasmSupported generalCoreWitnessProgram := by
    unfold Fir.Wasm.WasmSupported Fir.Wasm.supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
    rw [Array.all_eq_true']; intro d hd
    simp only [generalCoreWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp only [Fir.Wasm.supportedDecl, hHygCached]; decide +kernel
    · simp only [Fir.Wasm.supportedDecl, hHygMkPair]; decide +kernel
    · simp only [Fir.Wasm.supportedDecl, hHygMain]; decide +kernel
  have hSupEntries : SupportedEntries generalCoreWitnessModule.program #[`main, `cachedVal] := by
    refine ⟨hWasmSup, by decide +kernel, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨witnessMainDecl, by simp [generalCoreWitnessModule, Spec.Module.ofProgram, generalCoreWitnessProgram], rfl, _, rfl⟩
    · exact ⟨witnessCachedDecl, by simp [generalCoreWitnessModule, Spec.Module.ofProgram, generalCoreWitnessProgram], rfl, _, rfl⟩
  have hNoExterns : ∀ d ∈ generalCoreWitnessModule.program.decls, ∀ attr, d.value = .extern attr → False := by
    intro d hd attr hExt
    simp only [generalCoreWitnessModule, Spec.Module.ofProgram, generalCoreWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> cases hExt
  have hResExt : ∀ d ∈ generalCoreWitnessModule.program.decls, ∀ attr,
      d.value = .extern attr → residentExtern d = true :=
    fun d hd attr hExt => False.elim (hNoExterns d hd attr hExt)
  have hEntriesNd : (#[`main, `cachedVal] : Array Name).toList.Nodup := by decide +kernel
  -- Compute exact concrete lowered module `rawC` (zero `WellFounded.fix` or `Std.HashSet` in `decide`!)
  have hAbiObj : Fir.Wasm.checkedAbiKind LCNF.ImpureType.object = .ok .object := rfl
  have hAbiTObj : Fir.Wasm.checkedAbiKind LCNF.ImpureType.tobject = .ok .tobject := rfl
  have hAbiUsize : Fir.Wasm.checkedAbiKind LCNF.ImpureType.usize = .ok .usize := rfl
  let cachedFn : Function := {
    name := `cachedVal, params := #[], results := #[.object]
    locals := #[(⟨`u7⟩, .usize), (⟨`leaf⟩, .object)]
    body := [
      .i32Const .usize 7, .localSet ⟨`u7⟩,
      .call (.runtime (.allocCtor witnessLeafCtorInfo #[] .object)), .localSet ⟨`leaf⟩,
      .localGet ⟨`leaf⟩, .localGet ⟨`u7⟩, .call (.runtime (.usizeSet 0)),
      .localGet ⟨`leaf⟩, .ret] }
  let mkPairFn : Function := {
    name := `mkPair
    params := #[(⟨`a⟩, .object), (⟨`b⟩, .object)], results := #[.object]
    locals := #[(⟨`u0⟩, .usize), (⟨`box⟩, .object)]
    body := [
      .i32Const .usize 42, .localSet ⟨`u0⟩,
      .localGet ⟨`a⟩, .localGet ⟨`b⟩,
      .call (.runtime (.allocCtor witnessCtorInfo #[.object, .object] .object)), .localSet ⟨`box⟩,
      .localGet ⟨`box⟩, .localGet ⟨`u0⟩, .call (.runtime (.usizeSet 2)),
      .localGet ⟨`box⟩, .ret] }
  let mainCtx : Fir.Wasm.Context := {
    program := generalCoreWitnessProgram
    localKinds := [(⟨`cv⟩, .object), (⟨`cls⟩, .tobject), (⟨`pair⟩, .tobject),
      (⟨`fst⟩, .tobject), (⟨`uOut⟩, .usize), (⟨`uDef⟩, .usize)]
    cachedDeclarations := #[`cachedVal, `main]
    closureCandidates? := none }
  let mainDispatchC : List Instruction :=
    Fir.Wasm.compileClosureDispatch mainCtx ⟨`pair⟩ ⟨`cls⟩ .tobject [.localGet ⟨`cv⟩] #[.object]
  let mainBody : List Instruction :=
    [.globalGet 0 .uint32,
     .ifElse [] [.call (.declaration `cachedVal), .call (.runtime (.cacheSet `cachedVal .object)),
       .globalSet 1 .object, .i32Const .uint32 1, .globalSet 0 .uint32],
     .globalGet 1 .object, .localSet ⟨`cv⟩,
     .localGet ⟨`cv⟩, .call (.runtime (.inc 1 true)),
     .localGet ⟨`cv⟩, .call (.runtime (.partialApply `mkPair 2 1 #[.object] .tobject)), .localSet ⟨`cls⟩] ++
    mainDispatchC ++
    [.localSet ⟨`pair⟩,
     .localGet ⟨`pair⟩, .call (.runtime .getTag), .i64Const .uint64 0, .i64Eq,
     .ifElse
       [.localGet ⟨`pair⟩, .call (.runtime (.objectProj 0 .tobject)), .localSet ⟨`fst⟩,
        .localGet ⟨`pair⟩, .call (.runtime (.usizeProj 2)), .localSet ⟨`uOut⟩,
        .localGet ⟨`pair⟩, .call (.runtime (.dec 1 true none)),
        .localGet ⟨`uOut⟩, .ret]
       [.localGet ⟨`pair⟩, .call (.runtime (.dec 1 true none)),
        .i32Const .usize 0, .localSet ⟨`uDef⟩, .localGet ⟨`uDef⟩, .ret]]
  let mainFn : Function := {
    name := `main, params := #[], results := #[.usize]
    locals := #[(⟨`cv⟩, .object), (⟨`cls⟩, .tobject), (⟨`pair⟩, .tobject),
      (⟨`fst⟩, .tobject), (⟨`uOut⟩, .usize), (⟨`uDef⟩, .usize)]
    body := mainBody }
  let declaredC : Array Function := #[cachedFn, mkPairFn, mainFn]
  have hAppliedEmpty : Fir.Wasm.applyFunctions generalCoreWitnessProgram generalCoreWitnessProgram.decls declaredC = #[] := by
    unfold Fir.Wasm.applyFunctions
    have hCnt : declaredC.foldl (init := 0) (fun n f => max n (Instruction.applyCountCode f.body)) = 0 := by
      decide +kernel
    simp [hCnt]
  have hCN := generalCoreWitness_cachedDeclarationNames
  let opsC : Array RuntimeOp :=
    Fir.Wasm.addDeclaredCacheOps #[`cachedVal, `main] declaredC (collectRuntimeOps declaredC)
  let rawC : Fir.Wasm.Module := {
    imports := opsC.mapIdx Fir.Wasm.runtimeImport
    functions := declaredC
    exports := declaredC.map (·.name)
    initializers := #[`cachedVal, `main]
    runtimeOperations := opsC
    closureDispatch := Fir.Wasm.collectClosureDispatch opsC
    closureDescriptors := Fir.Wasm.collectClosureDescriptors opsC }
  have hLowerC : Fir.Wasm.lower generalCoreWitnessProgram = .ok rawC := by
    rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff]
    refine ⟨declaredC, #[], ?_, rfl, ?_, ?_, ?_⟩
    · have hCachedC : Fir.Wasm.lowerDeclWithClosureCandidates generalCoreWitnessProgram #[`cachedVal, `main] none witnessCachedDecl =
          .ok (some cachedFn) := by
        have hP : Fir.Wasm.addDeclarationParams generalCoreWitnessProgram witnessCachedDecl = .ok [] := rfl
        have hL : Fir.Wasm.collectLocals [] witnessCachedCode = .ok [(⟨`leaf⟩, .object), (⟨`u7⟩, .usize)] := by
          simp [Fir.Wasm.collectLocals, Fir.Wasm.collectLocalKindInsertions, Fir.Wasm.applyLocalKindInsertions,
            Fir.Wasm.letValueKind, witnessCachedCode, hAbiObj, hAbiUsize,
            Fir.Wasm.insertLocal, Bind.bind, Except.bind, pure, Except.pure]
        have hRL : Fir.Wasm.refineNamedCallLocalKinds generalCoreWitnessProgram
            [(⟨`leaf⟩, .object), (⟨`u7⟩, .usize)] witnessCachedCode = .ok [(⟨`leaf⟩, .object), (⟨`u7⟩, .usize)] := by
          simp [Fir.Wasm.refineNamedCallLocalKinds, Fir.Wasm.collectEffectiveLocalKindUpdates,
            Fir.Wasm.applyEffectiveLocalKindUpdates, Fir.Wasm.effectiveLetValueKind, witnessCachedCode,
            Fir.Wasm.letValueKind, hAbiObj, hAbiUsize, Bind.bind, Except.bind, pure, Except.pure]; rfl
        let cachedCtx : Fir.Wasm.Context := {
          program := generalCoreWitnessProgram, localKinds := [(⟨`u7⟩, .usize), (⟨`leaf⟩, .object)],
          cachedDeclarations := #[`cachedVal, `main], closureCandidates? := none }
        have hCode : Fir.Wasm.compileCode cachedCtx witnessCachedCode = .ok cachedFn.body := by
          unfold witnessCachedCode
          exact Fir.Wasm.compileCode_let (valueCode := [.i32Const .usize 7]) rfl
            (Fir.Wasm.compileCode_let (valueCode := [.call (.runtime (.allocCtor witnessLeafCtorInfo #[] .object))]) rfl
              (Fir.Wasm.compileCode_uset rfl rfl
                (Fir.Wasm.compileCode_return rfl)))
        unfold Fir.Wasm.lowerDeclWithClosureCandidates
        rw [show witnessCachedDecl.value = .code witnessCachedCode from rfl]
        simp only [Bind.bind, Except.bind, pure, Except.pure, hP, hL, hRL,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        dsimp only [cachedCtx] at hCode
        rw [hCode]; rfl
      have hMkPairC : Fir.Wasm.lowerDeclWithClosureCandidates generalCoreWitnessProgram #[`cachedVal, `main] none witnessMkPairDecl =
          .ok (some mkPairFn) := by
        have hP : Fir.Wasm.addDeclarationParams generalCoreWitnessProgram witnessMkPairDecl =
            .ok [(⟨`b⟩, .object), (⟨`a⟩, .object)] := rfl
        have hL : Fir.Wasm.collectLocals [] witnessMkPairCode = .ok [(⟨`box⟩, .object), (⟨`u0⟩, .usize)] := by
          simp [Fir.Wasm.collectLocals, Fir.Wasm.collectLocalKindInsertions, Fir.Wasm.applyLocalKindInsertions,
            Fir.Wasm.letValueKind, witnessMkPairCode, hAbiObj, hAbiUsize,
            Fir.Wasm.insertLocal, Bind.bind, Except.bind, pure, Except.pure]
        have hRL : Fir.Wasm.refineNamedCallLocalKinds generalCoreWitnessProgram
            [(⟨`box⟩, .object), (⟨`u0⟩, .usize)] witnessMkPairCode = .ok [(⟨`box⟩, .object), (⟨`u0⟩, .usize)] := by
          simp [Fir.Wasm.refineNamedCallLocalKinds, Fir.Wasm.collectEffectiveLocalKindUpdates,
            Fir.Wasm.applyEffectiveLocalKindUpdates, Fir.Wasm.effectiveLetValueKind, witnessMkPairCode,
            Fir.Wasm.letValueKind, hAbiObj, hAbiUsize, Bind.bind, Except.bind, pure, Except.pure]; rfl
        let mkPairCtx : Fir.Wasm.Context := {
          program := generalCoreWitnessProgram,
          localKinds := [(⟨`a⟩, .object), (⟨`b⟩, .object), (⟨`u0⟩, .usize), (⟨`box⟩, .object)],
          cachedDeclarations := #[`cachedVal, `main], closureCandidates? := none }
        have hCode : Fir.Wasm.compileCode mkPairCtx witnessMkPairCode = .ok mkPairFn.body := by
          unfold witnessMkPairCode
          exact Fir.Wasm.compileCode_let (valueCode := [.i32Const .usize 42]) rfl
            (Fir.Wasm.compileCode_let
              (valueCode := [.localGet ⟨`a⟩, .localGet ⟨`b⟩,
                .call (.runtime (.allocCtor witnessCtorInfo #[.object, .object] .object))]) rfl
              (Fir.Wasm.compileCode_uset rfl rfl
                (Fir.Wasm.compileCode_return rfl)))
        unfold Fir.Wasm.lowerDeclWithClosureCandidates
        rw [show witnessMkPairDecl.value = .code witnessMkPairCode from rfl]
        simp only [Bind.bind, Except.bind, pure, Except.pure, hP, hL, hRL,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        dsimp only [mkPairCtx] at hCode
        rw [hCode]; rfl
      have hMainC : Fir.Wasm.lowerDeclWithClosureCandidates generalCoreWitnessProgram #[`cachedVal, `main] none witnessMainDecl =
          .ok (some mainFn) := by
        have hP : Fir.Wasm.addDeclarationParams generalCoreWitnessProgram witnessMainDecl = .ok [] := rfl
        have hL : Fir.Wasm.collectLocals [] witnessMainCode =
            .ok [(⟨`uDef⟩, .usize), (⟨`uOut⟩, .usize), (⟨`fst⟩, .tobject), (⟨`pair⟩, .tobject), (⟨`cls⟩, .tobject), (⟨`cv⟩, .object)] := by
          simp [Fir.Wasm.collectLocals, Fir.Wasm.collectLocalKindInsertions, Fir.Wasm.collectLocalKindInsertionsAlts,
            Fir.Wasm.applyLocalKindInsertions, Fir.Wasm.letValueKind, witnessMainCode, LCNF.Cases.alts,
            LCNF.Alt.getCode, hAbiObj, hAbiTObj, hAbiUsize, Fir.Wasm.insertLocal,
            Bind.bind, Except.bind, pure, Except.pure]
        have hFindC : generalCoreWitnessProgram.findDecl? `cachedVal = some witnessCachedDecl := rfl
        have hEffC : Fir.Wasm.effectiveDeclarationResultKind? witnessCachedDecl = some .object := rfl
        have hRL : Fir.Wasm.refineNamedCallLocalKinds generalCoreWitnessProgram
            [(⟨`uDef⟩, .usize), (⟨`uOut⟩, .usize), (⟨`fst⟩, .tobject), (⟨`pair⟩, .tobject), (⟨`cls⟩, .tobject), (⟨`cv⟩, .object)] witnessMainCode =
            .ok [(⟨`uDef⟩, .usize), (⟨`uOut⟩, .usize), (⟨`fst⟩, .tobject), (⟨`pair⟩, .tobject), (⟨`cls⟩, .tobject), (⟨`cv⟩, .object)] := by
          simp [Fir.Wasm.refineNamedCallLocalKinds, Fir.Wasm.collectEffectiveLocalKindUpdates,
            Fir.Wasm.collectEffectiveLocalKindUpdatesAlts, Fir.Wasm.applyEffectiveLocalKindUpdates,
            Fir.Wasm.effectiveLetValueKind, witnessMainCode, Fir.Wasm.letValueKind, LCNF.Cases.alts,
            LCNF.Alt.getCode, hAbiObj, hAbiTObj, hAbiUsize, hFindC, hEffC, AbiKind.leanCompatible,
            Bind.bind, Except.bind, pure, Except.pure]; rfl
        have hThen : Fir.Wasm.compileCode mainCtx (
            .let { fvarId := ⟨`fst⟩, binderName := `fst, type := LCNF.ImpureType.tobject, value := .oproj 0 ⟨`pair⟩ }
            (.let { fvarId := ⟨`uOut⟩, binderName := `uOut, type := LCNF.ImpureType.usize, value := .uproj 2 ⟨`pair⟩ }
            (.dec ⟨`pair⟩ 1 true false none (.return ⟨`uOut⟩)))) =
            .ok [.localGet ⟨`pair⟩, .call (.runtime (.objectProj 0 .tobject)), .localSet ⟨`fst⟩,
                 .localGet ⟨`pair⟩, .call (.runtime (.usizeProj 2)), .localSet ⟨`uOut⟩,
                 .localGet ⟨`pair⟩, .call (.runtime (.dec 1 true none)),
                 .localGet ⟨`uOut⟩, .ret] :=
          Fir.Wasm.compileCode_let (valueCode := [.localGet ⟨`pair⟩, .call (.runtime (.objectProj 0 .tobject))]) rfl
            (Fir.Wasm.compileCode_let (valueCode := [.localGet ⟨`pair⟩, .call (.runtime (.usizeProj 2))]) rfl
              (Fir.Wasm.compileCode_dec rfl
                (Fir.Wasm.compileCode_return rfl)))
        have hDef : Fir.Wasm.compileCode mainCtx (
            .dec ⟨`pair⟩ 1 true false none
            (.let { fvarId := ⟨`uDef⟩, binderName := `uDef, type := LCNF.ImpureType.usize, value := .lit (.usize 0) }
              (.return ⟨`uDef⟩))) =
            .ok [.localGet ⟨`pair⟩, .call (.runtime (.dec 1 true none)),
                 .i32Const .usize 0, .localSet ⟨`uDef⟩, .localGet ⟨`uDef⟩, .ret] :=
          Fir.Wasm.compileCode_dec rfl
            (Fir.Wasm.compileCode_let (valueCode := [.i32Const .usize 0]) rfl
              (Fir.Wasm.compileCode_return rfl))
        have hCases : Fir.Wasm.compileCode mainCtx (.cases ⟨`PairU, LCNF.ImpureType.usize, ⟨`pair⟩, #[
              .ctorAlt witnessCtorInfo (
                .let { fvarId := ⟨`fst⟩, binderName := `fst, type := LCNF.ImpureType.tobject, value := .oproj 0 ⟨`pair⟩ }
                (.let { fvarId := ⟨`uOut⟩, binderName := `uOut, type := LCNF.ImpureType.usize, value := .uproj 2 ⟨`pair⟩ }
                (.dec ⟨`pair⟩ 1 true false none (.return ⟨`uOut⟩)))),
              .default (
                .dec ⟨`pair⟩ 1 true false none
                (.let { fvarId := ⟨`uDef⟩, binderName := `uDef, type := LCNF.ImpureType.usize, value := .lit (.usize 0) }
                  (.return ⟨`uDef⟩)))]⟩) =
            .ok [.localGet ⟨`pair⟩, .call (.runtime .getTag), .i64Const .uint64 0, .i64Eq,
                 .ifElse
                   [.localGet ⟨`pair⟩, .call (.runtime (.objectProj 0 .tobject)), .localSet ⟨`fst⟩,
                    .localGet ⟨`pair⟩, .call (.runtime (.usizeProj 2)), .localSet ⟨`uOut⟩,
                    .localGet ⟨`pair⟩, .call (.runtime (.dec 1 true none)),
                    .localGet ⟨`uOut⟩, .ret]
                   [.localGet ⟨`pair⟩, .call (.runtime (.dec 1 true none)),
                    .i32Const .usize 0, .localSet ⟨`uDef⟩, .localGet ⟨`uDef⟩, .ret]] := by
          apply Fir.Wasm.compileCode_cases
          · unfold Fir.Wasm.compileCaseFallback Fir.Wasm.compileCaseFallbackWithM
            simp only [LCNF.Cases.alts, List.find?, Fir.Wasm.isDefaultAlt]
            exact hDef
          · unfold Fir.Wasm.compileCaseChain Fir.Wasm.compileCaseChainWith
            simp only [LCNF.Cases.alts, LCNF.Cases.discr]
            rw [Fir.Wasm.compileCaseChainWithM.eq_def]
            dsimp only
            have hMode : Fir.Wasm.caseDiscriminatorMode mainCtx ⟨`pair⟩ = .objectTag := rfl
            have hFits : Fir.Wasm.caseConstructorTagFits .objectTag witnessCtorInfo = true := by decide +kernel
            rw [hMode, hFits]
            simp only [↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
            rw [hThen]
            rw [Fir.Wasm.compileCaseChainWithM.eq_def]
            dsimp only
            rw [Fir.Wasm.compileCaseChainWithM.eq_def]
            rfl
        have hCv : Fir.Wasm.compileLetValue mainCtx
            { fvarId := ⟨`cv⟩, binderName := `cv, type := LCNF.ImpureType.object,
              value := .fap `cachedVal #[] } =
            .ok [.globalGet 0 .uint32,
              .ifElse [] [.call (.declaration `cachedVal), .call (.runtime (.cacheSet `cachedVal .object)),
                .globalSet 1 .object, .i32Const .uint32 1, .globalSet 0 .uint32],
              .globalGet 1 .object] := by
          unfold Fir.Wasm.compileLetValue
          have hParamsEmpty : witnessCachedDecl.params.isEmpty = true := rfl
          have hIdx : (#[`cachedVal, `main] : Array Name).findIdx? (· == `cachedVal) = some 0 := by decide +kernel
          simp only [mainCtx, hFindC, hEffC, hParamsEmpty, hIdx, Array.isEmpty_empty,
            Bool.and_self, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
          rfl
        have hPap : Fir.Wasm.compileLetValue mainCtx
            { fvarId := ⟨`cls⟩, binderName := `cls, type := LCNF.ImpureType.tobject,
              value := .pap `mkPair #[.fvar ⟨`cv⟩] } =
            .ok [.localGet ⟨`cv⟩, .call (.runtime (.partialApply `mkPair 2 1 #[.object] .tobject))] := by
          unfold Fir.Wasm.compileLetValue
          have hFindM : generalCoreWitnessProgram.findDecl? `mkPair = some witnessMkPairDecl := rfl
          have hCpa : Fir.Wasm.compilePartialArguments mainCtx witnessMkPairDecl #[.fvar ⟨`cv⟩] =
              .ok ([.localGet ⟨`cv⟩], #[.object]) := by
            unfold Fir.Wasm.compilePartialArguments
            have hExpK : Fir.Wasm.checkedDeclarationParameterKinds generalCoreWitnessProgram witnessMkPairDecl =
                .ok #[.object, .object] := by
              unfold Fir.Wasm.checkedDeclarationParameterKinds
              rw [← Array.toArray_toList (xs := witnessMkPairDecl.params), List.mapM_toArray]
              rfl
            dsimp only [mainCtx]
            rw [hExpK]
            let argsCv : Array (LCNF.Arg .impure) := #[.fvar ⟨`cv⟩]
            have hNotGt : ¬ (argsCv.size > witnessMkPairDecl.params.size) := by
              simp [argsCv, witnessMkPairDecl]
            have hZip : (((witnessMkPairDecl.params.extract 0 argsCv.size).zip argsCv).zip
                (#[AbiKind.object, AbiKind.object].extract 0 argsCv.size)).toList =
                [(({ fvarId := ⟨`a⟩, binderName := `a, type := LCNF.ImpureType.object, borrow := false },
                   (LCNF.Arg.fvar ⟨`cv⟩ : LCNF.Arg .impure)), AbiKind.object)] := by
              simp [argsCv, witnessMkPairDecl]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hNotGt)]
            simp only [Bind.bind, Except.bind, pure, Except.pure]
            rw [← Array.foldlM_toList, hZip]
            rfl
          dsimp only [mainCtx] at hCpa ⊢
          rw [hFindM]
          simp only [Bind.bind, Except.bind, pure, Except.pure, hCpa]
          rfl
        have hFvar : Fir.Wasm.compileLetValue mainCtx
            { fvarId := ⟨`pair⟩, binderName := `pair, type := LCNF.ImpureType.tobject,
              value := .fvar ⟨`cls⟩ #[.fvar ⟨`cv⟩] } = .ok mainDispatchC := rfl
        have hCode : Fir.Wasm.compileCode mainCtx witnessMainCode = .ok mainFn.body := by
          unfold witnessMainCode
          have h1 := Fir.Wasm.compileCode_let hCv
            (Fir.Wasm.compileCode_inc (objectId := ⟨`cv⟩) (amount := 1) (check := true) rfl
              (Fir.Wasm.compileCode_let hPap
                (Fir.Wasm.compileCode_let hFvar hCases)))
          simpa [mainFn, mainBody, mainDispatchC, List.append_assoc] using h1
        unfold Fir.Wasm.lowerDeclWithClosureCandidates
        rw [show witnessMainDecl.value = .code witnessMainCode from rfl]
        simp only [Bind.bind, Except.bind, pure, Except.pure, hP, hL, hRL,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        dsimp only [mainCtx] at hCode
        rw [hCode]; rfl
      have hDecls : generalCoreWitnessProgram.decls.toList = [witnessCachedDecl, witnessMkPairDecl, witnessMainDecl] := rfl
      dsimp only [Option.map]
      rw [hCN, ← Array.toArray_toList (xs := generalCoreWitnessProgram.decls), List.filterMapM_toArray, hDecls]
      simp only [List.filterMapM_cons, List.filterMapM_nil, hCachedC, hMkPairC, hMainC,
        Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      rfl
    · intro d hd
      simp only [generalCoreWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> decide +kernel
    · dsimp only [Option.map, Option.getD]
      rw [hAppliedEmpty, Array.append_empty]
      intro op hop
      rcases Fir.Wasm.mem_addDeclaredCacheOps_iff.mp hop with hOld | ⟨_, _, _, kind, _, _, hNe, rfl⟩
      · exact (collectRuntimeOps_bounds RuntimeOp.abiWellFormed declaredC (by decide +kernel)).1 op hOld
      · simp [RuntimeOp.abiWellFormed, bne_iff_ne, hNe]
    · dsimp only [Option.map, Option.getD]
      rw [hAppliedEmpty]
      unfold Fir.Wasm.loweredModule
      simp only [hCN, Array.append_empty, rawC, opsC]
  have hCore : ∀ raw, Fir.Wasm.lower generalCoreWitnessModule.program = .ok raw → CoreLinkableModule raw := by
    intro raw hLow
    have hEqR : raw = rawC := Except.ok.inj (hLow.symm.trans hLowerC)
    subst hEqR
    let coreOpBool : RuntimeOp → Bool := fun op =>
      match op with
      | .getTag | .isShared | .delete | .cacheSet _ _ => true
      | .objectProj idx res =>
          (ResidentRuntime.readProjectionName? (.objectProj idx res)).isSome &&
          decide (ConstructorField.slotOffset idx < UInt32.size)
      | .usizeProj idx => decide (ConstructorField.slotOffset idx < UInt32.size)
      | .scalarProj w o res =>
          (ResidentRuntime.readProjectionName? (.scalarProj w o res)).isSome &&
          decide (ConstructorField.scalarOffset w o < UInt32.size)
      | .closureProj _ _ _ idx res =>
          (ResidentRuntime.closureProjectionName? (.closureProj `r (idx + 2) (idx + 1) idx res)).isSome &&
          decide (Concrete.headerBytes + Concrete.captureSlotBytes * idx < UInt32.size)
      | .closureMatches _ ar fix => decide (ar < UInt32.size) && decide (fix < UInt32.size)
      | .allocCtor info fields res => (ResidentConstructor.constructorFunction 0 (.allocCtor info fields res)).isOk
      | .literal (.nat v) res =>
          ResidentLiteral.isNaturalLiteral (.literal (.nat v) res) &&
          (ResidentLiteral.literalFunction 0 (.literal (.nat v) res)).isOk
      | .literal (.str v) res =>
          ResidentLiteral.isStringLiteral (.literal (.str v) res) &&
          (ResidentLiteral.literalFunction 0 (.literal (.str v) res)).isOk
      | .partialApply _ ar _ fields res =>
          res.isObjectLike && decide (ar < UInt32.size) && decide (fields.size < UInt32.size) &&
          decide ((Concrete.ClosureLayout.ofCaptures fields).allocationBytes < UInt32.size)
      | .objectSet idx fld => (ResidentMutation.setterFunction 0 (.objectSet idx fld)).isOk
      | .usizeSet idx => (ResidentMutation.setterFunction 0 (.usizeSet idx)).isOk
      | .scalarSet w o fld => (ResidentMutation.setterFunction 0 (.scalarSet w o fld)).isOk
      | .inc .. => true
      | .dec amt _ _ => decide (amt < UInt32.size)
      | .setTag tag => decide (tag < UInt32.size)
      | _ => false
    obtain ⟨hOldAll, hOldSz⟩ := collectRuntimeOps_bounds coreOpBool declaredC (by decide +kernel)
    have hOpsAll : ∀ op ∈ opsC, coreOpBool op = true := by
      intro op hop
      rcases Fir.Wasm.mem_addDeclaredCacheOps_iff.mp hop with hOld | ⟨_, _, _, _, _, _, _, rfl⟩
      · exact hOldAll op hOld
      · rfl
    have hOpsSz : opsC.size ≤ (collectRuntimeOps declaredC).size + 2 :=
      addDeclaredCacheOps_size_le #[`cachedVal, `main] declaredC (collectRuntimeOps declaredC)
    have hOpsLt : opsC.size < UInt32.size :=
      Nat.lt_of_le_of_lt (Nat.le_trans hOpsSz (Nat.add_le_add_right hOldSz 2)) (by decide +kernel)
    have hOpCore : ∀ op ∈ opsC, CoreLinkableRuntimeOp op := by
      intro op hop
      have hOpB := hOpsAll op hop
      cases op with
      | getTag | isShared | delete | cacheSet _ _ => trivial
      | objectProj idx res =>
          simp only [coreOpBool, Bool.and_eq_true, decide_eq_true_eq] at hOpB; exact hOpB
      | usizeProj idx =>
          simp only [coreOpBool, decide_eq_true_eq] at hOpB; exact hOpB
      | scalarProj w o res =>
          simp only [coreOpBool, Bool.and_eq_true, decide_eq_true_eq] at hOpB; exact hOpB
      | closureProj _ _ _ idx res =>
          simp only [coreOpBool, Bool.and_eq_true, decide_eq_true_eq] at hOpB; exact hOpB
      | closureMatches _ ar fix =>
          simp only [coreOpBool, Bool.and_eq_true, decide_eq_true_eq] at hOpB; exact hOpB
      | allocCtor info fields res => exact hOpB
      | literal lit res =>
          cases lit with
          | nat v => simp only [coreOpBool, Bool.and_eq_true] at hOpB; exact hOpB
          | str v => simp only [coreOpBool, Bool.and_eq_true] at hOpB; exact hOpB
          | _ => cases hOpB
      | partialApply _ ar _ fields res =>
          simp only [coreOpBool, Bool.and_eq_true, decide_eq_true_eq] at hOpB
          exact ⟨hOpB.1.1.1, hOpB.1.1.2, hOpB.1.2, hOpB.2⟩
      | objectSet idx fld => exact hOpB
      | usizeSet idx => exact hOpB
      | scalarSet w o fld => exact hOpB
      | inc _ _ => trivial
      | dec amt _ _ => simp only [coreOpBool, decide_eq_true_eq] at hOpB; exact hOpB
      | setTag tag => simp only [coreOpBool, decide_eq_true_eq] at hOpB; exact hOpB
      | _ => cases hOpB
    obtain ⟨hDescSz, hDescMem⟩ := collectClosureDescriptors_bounds opsC
    have hDispatchLt : (Fir.Wasm.collectClosureDispatch opsC).size < UInt32.size :=
      Nat.lt_of_le_of_lt (collectClosureDispatch_size_le opsC) hOpsLt
    have hDescLt : (Fir.Wasm.collectClosureDescriptors opsC).size < UInt32.size :=
      Nat.lt_of_le_of_lt hDescSz hOpsLt
    unfold CoreLinkableModule
    dsimp only [rawC]
    refine ⟨hOpCore, hDispatchLt, hDescLt, fun d hd => ?_⟩
    obtain ⟨op, hop, hOpD⟩ := hDescMem d hd
    have hCO := hOpCore op hop
    cases op with
    | partialApply _ _ _ fields _ =>
        simp only [RuntimeOp.closureDescriptor?, Option.some.injEq] at hOpD
        subst hOpD; exact hCO.2.2.1
    | _ => simp [RuntimeOp.closureDescriptor?] at hOpD
  exact ⟨hAcc, ⟨validatedEntries_of_supported hSupEntries, hResExt⟩,
    link_ok_of_general_core_accepted hAcc hSupEntries hNoExterns hCore hEntriesNd,
    compileBinaryArtifact_ok_of_general_core_accepted hAcc hSupEntries hNoExterns hCore hEntriesNd⟩

end Part55


end Fir.Compiler.LinkCoverageGeneral
