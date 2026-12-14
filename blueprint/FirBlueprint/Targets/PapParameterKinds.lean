import FirBlueprint.Targets.GeneratedUnderapplicationDispatch

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem list_mapM_option_of_except
    {α β ε : Type} {f : α → Except ε β} {g : α → Option β}
    (compat : ∀ a b, f a = .ok b → g a = some b)
    (xs : List α) {ys : List β}
    (h : xs.mapM f = .ok ys) :
    xs.mapM g = some ys := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure] at h
    cases Except.ok.inj h
    rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, Bind.bind, Except.bind, pure, Except.pure] at h
    cases hx : f x with
    | error _ =>
      simp [hx] at h
    | ok y =>
      rw [hx] at h
      cases hxs : xs.mapM f with
      | error _ =>
        simp [hxs] at h
      | ok ys' =>
        rw [hxs] at h
        cases Except.ok.inj h
        simp only [List.mapM_cons, compat x y hx, ih hxs, Bind.bind, Option.bind, pure]

private theorem array_mapM_option_of_except
    {α β ε : Type} {f : α → Except ε β} {g : α → Option β}
    (compat : ∀ a b, f a = .ok b → g a = some b)
    (xs : Array α) {ys : Array β}
    (h : xs.mapM f = .ok ys) :
    xs.mapM g = some ys := by
  rcases xs with ⟨l⟩
  change l.toArray.mapM f = .ok ys at h
  change l.toArray.mapM g = some ys
  rw [List.mapM_toArray] at h ⊢
  cases hl : l.mapM f with
  | error _ =>
    simp [hl, Functor.map, Except.map] at h
  | ok l' =>
    rw [hl] at h
    simp only [Functor.map, Except.map] at h
    cases Except.ok.inj h
    rw [list_mapM_option_of_except compat l hl]
    rfl

private theorem declarationParamKind?_of_checked
    {program : Fir.LeanIR.ImpureProgram} {decl : LCNF.Decl .impure}
    {param : LCNF.Param .impure} {kind : AbiKind}
    (h : checkedDeclarationParamKind program decl param = .ok kind) :
    declarationParamKind? program decl param = some kind := by
  unfold checkedDeclarationParamKind checkedAbiKind? at h
  unfold declarationParamKind?
  cases habi : abiKind? param.type with
  | error _ =>
    simp [habi, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  | ok kind? =>
    cases kind? with
    | none =>
      simp [habi, pure, Except.pure, Bind.bind, Except.bind] at h
      cases h
      rfl
    | some k =>
      simp [habi, pure, Except.pure, Bind.bind, Except.bind] at h
      cases h
      cases erasedOnlyParameter program decl param <;> rfl

private theorem declarationParameterKinds?_of_checked
    {program : Fir.LeanIR.ImpureProgram} {decl : LCNF.Decl .impure}
    {expected : Array AbiKind}
    (h : checkedDeclarationParameterKinds program decl = .ok expected) :
    declarationParameterKinds? program decl = some expected :=
  array_mapM_option_of_except (fun _ _ => declarationParamKind?_of_checked) decl.params h

/-- Successful compilation of partial-application arguments guarantees that the
target declaration's checked and optional parameter ABI kinds both succeed with
the same array of size equal to the declaration's parameter count. -/
theorem papParameters_of_partial
    {context : Fir.Wasm.Context}
    {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction}
    {fields : Array AbiKind}
    (h : compilePartialArguments context target args = .ok (code, fields)) :
    ∃ expected,
      checkedDeclarationParameterKinds context.program target = .ok expected ∧
        declarationParameterKinds? context.program target = some expected ∧
        expected.size = target.params.size := by
  unfold compilePartialArguments at h
  by_cases hgt : args.size > target.params.size
  · simp [hgt, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  · simp only [hgt, ↓reduceIte, Bind.bind, Except.bind] at h
    cases hexp : checkedDeclarationParameterKinds context.program target with
    | error _ =>
      simp [hexp] at h
    | ok expected =>
      have hopt : declarationParameterKinds? context.program target = some expected :=
        declarationParameterKinds?_of_checked hexp
      exact ⟨expected, rfl, hopt,
        FirTalos.Concrete.declarationParameterKinds?_size_of_some hopt⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
