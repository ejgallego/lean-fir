import Fir.Wasm.Lower

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem compilePartialArgument_eq_compileArg_of_regular
    {context : Context} {param : LCNF.Param .impure}
    {expected : AbiKind} {arg : LCNF.Arg .impure}
    {res : List Instruction × AbiKind}
    (hpartial : compilePartialArgument context param expected arg = .ok res)
    (hregular : ∃ k, checkedAbiKind? param.type = .ok (some k)) :
    compileArg context arg = .ok res := by
  obtain ⟨k, hk⟩ := hregular
  unfold compilePartialArgument compileDeclarationArgument at hpartial
  cases harg : compileArg context arg with
  | error err =>
      simp [harg, Bind.bind, Except.bind] at hpartial
  | ok compiled =>
      rcases compiled with ⟨argument, actual⟩
      simp only [harg, hk, Bind.bind, Except.bind, pure, Except.pure] at hpartial
      by_cases hcompat : actual.leanCompatible expected = true
      · simp [hcompat] at hpartial
        cases hpartial
        rfl
      · simp [hcompat, throw, throwThe, MonadExceptOf.throw] at hpartial

private theorem list_foldlM_partialArgs_eq_compileArgs
    (context : Context) :
    ∀ (ps : List (LCNF.Param .impure)) (as : List (LCNF.Arg .impure)) (es : List AbiKind)
      (acc res : List Instruction × Array AbiKind),
      ps.length = as.length →
      es.length = as.length →
      (∀ p ∈ ps, ∃ k, checkedAbiKind? p.type = .ok (some k)) →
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
  | p :: ps, a :: as, e :: es, (instructions, kinds), res, hps, hes, hreg, hfold => by
      simp only [List.zip_cons_cons, List.foldlM_cons] at hfold ⊢
      cases hstep : compilePartialArgument context p e a with
      | error err =>
          simp [hstep, Bind.bind, Except.bind] at hfold
      | ok pair =>
          rcases pair with ⟨argument, kind⟩
          have harg : compileArg context a = .ok (argument, kind) :=
            compilePartialArgument_eq_compileArg_of_regular hstep
              (hreg p (List.mem_cons_self ..))
          simp only [hstep, Bind.bind, Except.bind, pure, Except.pure] at hfold
          simp only [harg, Bind.bind, Except.bind, pure, Except.pure]
          exact list_foldlM_partialArgs_eq_compileArgs context ps as es
            (instructions ++ argument, kinds.push kind) res
            (Nat.succ.inj hps) (Nat.succ.inj hes)
            (fun p' hp' => hreg p' (List.mem_cons_of_mem p hp'))
            hfold
  | [], _ :: _, _, _, _, hps, _, _, _ => by simp at hps
  | _ :: _, [], _, _, _, hps, _, _, _ => by simp at hps
  | _ :: _, _ :: _, [], _, _, _, hes, _, _ => by simp at hes

/-- A successful partial-application argument fold agrees with ordinary
`compileArgs` whenever every parameter in the fixed prefix has a non-void ABI
kind. Remaining unfixed parameters may still be void. -/
theorem papArguments_regular
    {context : Context} {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)}
    {code : List Instruction} {fields : Array AbiKind}
    {expected : Array AbiKind}
    (partialOk : compilePartialArguments context target args = .ok (code, fields))
    (checked : checkedDeclarationParameterKinds context.program target = .ok expected)
    (fits : args.size ≤ target.params.size)
    (sizes : expected.size = target.params.size)
    (regular : ∀ p ∈ target.params.extract 0 args.size, ∃ k, checkedAbiKind? p.type = .ok (some k)) :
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
  have hreg : ∀ p ∈ (target.params.extract 0 args.size).toList,
      ∃ k, checkedAbiKind? p.type = .ok (some k) := by
    intro p hp
    exact regular p (Array.mem_toList_iff.mp hp)
  exact list_foldlM_partialArgs_eq_compileArgs context
    (target.params.extract 0 args.size).toList
    args.toList
    (expected.extract 0 args.size).toList
    ([], #[]) (code, fields)
    hps hes hreg partialOk

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
