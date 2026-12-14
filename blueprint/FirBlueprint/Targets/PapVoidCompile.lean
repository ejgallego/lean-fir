import FirBlueprint.Targets.PapVoidEnv

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem compileDeclarationArgument_normalizeVoid
    (context : Fir.Wasm.Context)
    (param : LCNF.Param .impure)
    (arg : LCNF.Arg .impure)
    {res : List Fir.Wasm.Instruction × AbiKind}
    (h : compileDeclarationArgument context param arg = .ok res) :
    compileDeclarationArgument context param
      (match checkedAbiKind? param.type with
       | .ok none => LCNF.Arg.erased
       | _ => arg) = .ok res := by
  cases hkind : checkedAbiKind? param.type with
  | error _ => exact h
  | ok kind? =>
      cases kind? with
      | some _ => exact h
      | none =>
          unfold compileDeclarationArgument at h ⊢
          cases harg : compileArg context arg with
          | error _ =>
              simp [harg, Bind.bind, Except.bind] at h
          | ok _ =>
              simp [harg, hkind, Bind.bind, Except.bind, pure, Except.pure] at h
              subst h
              simp [compileArg, hkind, Bind.bind, Except.bind, pure, Except.pure]

private theorem compilePartialArgument_normalizeVoid
    (context : Fir.Wasm.Context)
    (param : LCNF.Param .impure)
    (expected : AbiKind)
    (arg : LCNF.Arg .impure)
    {res : List Fir.Wasm.Instruction × AbiKind}
    (h : compilePartialArgument context param expected arg = .ok res) :
    compilePartialArgument context param expected
      (match checkedAbiKind? param.type with
       | .ok none => LCNF.Arg.erased
       | _ => arg) = .ok res := by
  unfold compilePartialArgument at h ⊢
  cases hdecl : compileDeclarationArgument context param arg with
  | error _ =>
      simp [hdecl, Bind.bind, Except.bind] at h
  | ok _ =>
      have hnorm := compileDeclarationArgument_normalizeVoid context param arg hdecl
      rw [hdecl] at h
      rw [hnorm]
      exact h

private theorem list_zip_map_snd
    {α β : Type} (f : α × β → β) :
    ∀ (xs : List α) (ys : List β),
      xs.zip ((xs.zip ys).map f) =
        (xs.zip ys).map fun pair => (pair.1, f pair)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      simp [list_zip_map_snd f xs ys]

private theorem list_zip_map_fst
    {α β γ : Type} (f : α → β) :
    ∀ (xs : List α) (zs : List γ),
      (xs.map f).zip zs = (xs.zip zs).map fun pair => (f pair.1, pair.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, z :: zs => by
      simp [list_zip_map_fst f xs zs]

private theorem list_foldlM_map_except
    {α β ε : Type}
    {f : α → α}
    {step : β → α → Except ε β}
    (hstep : ∀ acc x acc', step acc x = .ok acc' → step acc (f x) = .ok acc') :
    ∀ (xs : List α) (init res : β),
      xs.foldlM step init = .ok res →
      (xs.map f).foldlM step init = .ok res
  | [], _, _, h => h
  | x :: xs, init, res, h => by
      simp only [List.foldlM_cons, List.map_cons, Bind.bind, Except.bind] at h ⊢
      cases hx : step init x with
      | error _ =>
          simp [hx] at h
      | ok next =>
          rw [hx] at h
          rw [hstep init x next hx]
          exact list_foldlM_map_except hstep xs next res h

/-- Replacing every argument at a `void` target parameter position with
`LCNF.Arg.erased` preserves `compilePartialArguments` identically (both emitted
instructions and capture-field ABI kinds), while leaving all non-`void`
arguments untouched. -/
theorem papVoid_compile_normalize
    {context : Fir.Wasm.Context}
    {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction}
    {fields : Array AbiKind}
    (h : compilePartialArguments context target args = .ok (code, fields)) :
    compilePartialArguments context target
      (normalizePapArgs (target.params.extract 0 args.size).toList args.toList).toArray =
        .ok (code, fields) := by
  unfold compilePartialArguments at h ⊢
  by_cases hgt : args.size > target.params.size
  · simp [hgt, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  · have hle : args.size ≤ target.params.size := Nat.le_of_not_gt hgt
    have hnormSize :
        (normalizePapArgs (target.params.extract 0 args.size).toList args.toList).toArray.size =
          args.size := by
      simp [normalizePapArgs_length, Nat.min_eq_left hle]
    simp only [hgt, ↓reduceIte, Bind.bind, Except.bind] at h
    rw [hnormSize]
    unfold normalizePapArgs
    simp only [hgt, ↓reduceIte, Bind.bind, Except.bind]
    cases hexp : checkedDeclarationParameterKinds context.program target with
    | error _ =>
        simp [hexp] at h
    | ok expectedKinds =>
        rw [hexp] at h
        simp only [← Array.foldlM_toList] at h ⊢
        simp only [Array.toList_zip] at h ⊢
        rw [list_zip_map_snd, list_zip_map_fst]
        refine list_foldlM_map_except ?_ _ _ _ h
        intro acc pair acc' hstep
        rcases pair with ⟨⟨param, arg⟩, expected⟩
        cases hpart : compilePartialArgument context param expected arg with
        | error _ =>
            simp [hpart] at hstep
        | ok _ =>
            have hpartNorm :=
              compilePartialArgument_normalizeVoid context param expected arg hpart
            rw [hpart] at hstep
            erw [hpartNorm]
            exact hstep

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
