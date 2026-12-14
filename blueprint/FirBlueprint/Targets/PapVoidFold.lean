import Fir.Wasm.Lower

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem compilePartialArgument_eq_compileArg_of_erasedSafe
    {context : Context} {param : LCNF.Param .impure}
    {expected : AbiKind} {arg : LCNF.Arg .impure}
    {res : List Instruction × AbiKind}
    (hpartial : compilePartialArgument context param expected arg = .ok res)
    (herased : checkedAbiKind? param.type = .ok none → arg = .erased) :
    compileArg context arg = .ok res := by
  unfold compilePartialArgument compileDeclarationArgument at hpartial
  cases harg : compileArg context arg with
  | error err =>
      simp [harg, Bind.bind, Except.bind] at hpartial
  | ok compiled =>
      rcases compiled with ⟨argument, actual⟩
      cases hkind : checkedAbiKind? param.type with
      | error err =>
          simp [harg, hkind, Bind.bind, Except.bind] at hpartial
      | ok kind? =>
          cases kind? with
          | none =>
              have hargErased : arg = .erased := herased hkind
              subst hargErased
              simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at harg
              rcases harg with ⟨rfl, rfl⟩
              simp only [hkind, compileArg, Bind.bind, Except.bind, pure, Except.pure] at hpartial
              by_cases hcompat : AbiKind.erased.leanCompatible expected = true
              · simp [hcompat] at hpartial
                cases hpartial
                rfl
              · simp [hcompat, throw, throwThe, MonadExceptOf.throw] at hpartial
          | some k =>
              simp only [harg, hkind, Bind.bind, Except.bind, pure, Except.pure] at hpartial
              by_cases hcompat : actual.leanCompatible expected = true
              · simp [hcompat] at hpartial
                cases hpartial
                rfl
              · simp [hcompat, throw, throwThe, MonadExceptOf.throw] at hpartial

private theorem list_foldlM_partialArgs_eq_compileArgs_erasedSafe
    (context : Context) :
    ∀ (ps : List (LCNF.Param .impure)) (as : List (LCNF.Arg .impure)) (es : List AbiKind)
      (acc res : List Instruction × Array AbiKind),
      ps.length = as.length →
      es.length = as.length →
      (∀ pair ∈ ps.zip as, checkedAbiKind? pair.1.type = .ok none → pair.2 = .erased) →
      ((ps.zip as).zip es).foldlM (init := acc)
        (fun (instructions, kinds) pair => do
          let param := pair.fst.fst
          let arg := pair.fst.snd
          let expected := pair.snd
          let (argument, kind) ← compilePartialArgument context param expected arg
          return (instructions ++ argument, kinds.push kind)) = .ok res →
      as.foldlM (init := acc)
        (fun (instructions, kinds) arg => do
          let (argument, kind) ← compileArg context arg
          return (instructions ++ argument, kinds.push kind)) = .ok res
  | [], [], [], acc, res, _, _, _, hfold => by
      simpa using hfold
  | p :: ps, a :: as, e :: es, (instructions, kinds), res, hps, hes, herased, hfold => by
      simp only [List.zip_cons_cons, List.foldlM_cons] at hfold ⊢
      cases hstep : compilePartialArgument context p e a with
      | error err =>
          simp [hstep, Bind.bind, Except.bind] at hfold
      | ok pair =>
          rcases pair with ⟨argument, kind⟩
          have harg : compileArg context a = .ok (argument, kind) :=
            compilePartialArgument_eq_compileArg_of_erasedSafe hstep
              (herased (p, a) (by simp))
          simp only [hstep, Bind.bind, Except.bind, pure, Except.pure] at hfold
          simp only [harg, Bind.bind, Except.bind, pure, Except.pure]
          exact list_foldlM_partialArgs_eq_compileArgs_erasedSafe context ps as es
            (instructions ++ argument, kinds.push kind) res
            (Nat.succ.inj hps) (Nat.succ.inj hes)
            (fun pair hpair => herased pair (by simp [hpair]))
            hfold
  | [], _ :: _, _, _, _, hps, _, _, _ => by simp at hps
  | _ :: _, [], _, _, _, hps, _, _, _ => by simp at hps
  | _ :: _, _ :: _, [], _, _, _, hes, _, _ => by simp at hes

/-- A successful partial-application argument fold agrees with ordinary
`compileArgs` for arbitrary mixes of regular and void parameters whenever every
void parameter in the fixed prefix receives `.erased`. -/
theorem papArguments_erasedSafe
    {context : Context} {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)}
    {code : List Instruction} {fields : Array AbiKind}
    {expected : Array AbiKind}
    (partialOk : compilePartialArguments context target args = .ok (code, fields))
    (checked : checkedDeclarationParameterKinds context.program target = .ok expected)
    (fits : args.size ≤ target.params.size)
    (sizes : expected.size = target.params.size)
    (erasedSafe : ∀ pair ∈ (target.params.extract 0 args.size).toList.zip args.toList,
      checkedAbiKind? pair.1.type = .ok none → pair.2 = .erased) :
    compileArgs context args = .ok (code, fields) := by
  unfold compilePartialArguments at partialOk
  have hnotgt : ¬ args.size > target.params.size := Nat.not_lt.mpr fits
  simp only [hnotgt, ↓reduceIte, checked, Bind.bind, Except.bind] at partialOk
  rw [← Array.foldlM_toList] at partialOk
  rw [Array.toList_zip, Array.toList_zip] at partialOk
  unfold compileArgs
  rw [← Array.foldlM_toList]
  have hps : (target.params.extract 0 args.size).toList.length = args.toList.length := by
    simp only [Array.length_toList, Array.size_extract]
    omega
  have hes : (expected.extract 0 args.size).toList.length = args.toList.length := by
    simp only [Array.length_toList, Array.size_extract]
    omega
  exact list_foldlM_partialArgs_eq_compileArgs_erasedSafe context
    (target.params.extract 0 args.size).toList
    args.toList
    (expected.extract 0 args.size).toList
    ([], #[]) (code, fields)
    hps hes erasedSafe partialOk

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
