import FirBlueprint.Targets.EvaluatedArguments
import FirBlueprint.Targets.CompiledPap
import FirBlueprint.Targets.PapVoidEnv
import FirBlueprint.Targets.PapVoidFold
import FirBlueprint.Targets.PapVoidCompile

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension


/-- Captures supplied to void parameters can be ordinary variables when
they evaluate to the erased value. The real compiler canonicalizes their
physical lanes. This proof changes only the argument row used for
operand assembly, never the source program or the generated module. -/
theorem papOperands_void
    {context : Fir.Wasm.Context} {target : LCNF.Decl .impure}
    {env : Env} {fixed : Array (LCNF.Arg .impure)} {captures : Array Value}
    {argCode : List Fir.Wasm.Instruction} {fields : Array AbiKind}
    (values : ∀ pair ∈ (target.params.extract 0 fixed.size).toList.zip fixed.toList,
      checkedAbiKind? pair.1.type = .ok none → evalArg env pair.2 = .ok .erased)
    (compiled : compilePartialArguments context target fixed = .ok (argCode, fields))
    (evaluated : evalArgs env fixed = .ok captures) :
    PapOperands context target fixed env captures fields := by
  intro code actual success fits
  cases Except.ok.inj (compiled.symm.trans success)
  let ps := (target.params.extract 0 fixed.size).toList
  let normalized := (normalizePapArgs ps fixed.toList).toArray
  have length : ps.length = fixed.toList.length := by
    simp only [ps, Array.length_toList, Array.size_extract]
    omega
  have size : normalized.size = fixed.size := by
    simp [normalized, normalizePapArgs_length, length]
  have same : evalArgs env normalized = .ok captures := by
    simpa [normalized, evaluated] using papVoid_eval_normalize env ps fixed.toList length values
  have normalizedOk : compilePartialArguments context target normalized = .ok (argCode, fields) :=
    papVoid_compile_normalize compiled
  obtain ⟨params, checked, _, paramSize⟩ := papParameters_of_partial compiled
  refine ⟨rfl, normalized, papArguments_erasedSafe normalizedOk checked
    (by rw [size]; exact fits) paramSize ?_, same⟩
  rw [size]
  simpa only [normalized, List.toList_toArray] using papVoid_normalize_erased ps fixed.toList

private theorem erasedPrefix {prog : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {env : Env} {ps : List (LCNF.Param .impure)} {ks : List AbiKind}
    {args : List (LCNF.Arg .impure)} {vs : List Value}
    (params : List.Forall₂ (fun p k => declarationParamKind? prog d p = some k) ps ks)
    (typed : SemanticValuesAtAbi (ks.take args.length) vs)
    (read : List.Forall₂ (fun a v => evalArg env a = .ok v) args vs) :
    ∀ pair ∈ (ps.take args.length).zip args,
      checkedAbiKind? pair.1.type = .ok none → evalArg env pair.2 = .ok .erased := by
  induction params generalizing args vs with
  | nil => simp
  | @cons p k ps ks kind _ ih =>
    cases args with
    | nil => simp
    | cons a args =>
      obtain ⟨v, rest, h, hs, rfl⟩ := List.forall₂_cons_left_iff.mp read
      simp only [List.length_cons, List.take_succ_cons] at typed ⊢
      cases typed with
      | cons head tail =>
        intro pair mem
        rcases List.mem_cons.mp mem with rfl | mem
        · intro void
          change checkedAbiKind? p.type = .ok none at void
          have erased : k = .erased := by
            unfold checkedAbiKind? at void
            unfold declarationParamKind? at kind
            cases abi : abiKind? p.type with
            | error _ => rw [abi] at void; cases void
            | ok t =>
              rw [abi] at void kind
              cases t with
              | some _ => cases void
              | none => exact (Option.some.inj kind).symm
          subst k
          cases head
          exact h
        · exact ih tail hs pair mem

/-- Every void formal in the supplied prefix receives the erased value.
This applies to either a partial application or a full named call. -/
theorem voidOperands_typed
    {prog : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure} {ks : Array AbiKind}
    {env : Env} {args : Array (LCNF.Arg .impure)} {caps : Array Value}
    (params : declarationParameterKinds? prog d = some ks)
    (typed : SemanticValuesAtAbi (ks.extract 0 caps.size).toList caps.toList)
    (read : evalArgs env args = .ok caps) :
    ∀ pair ∈ (d.params.extract 0 args.size).toList.zip args.toList,
      checkedAbiKind? pair.1.type = .ok none → evalArg env pair.2 = .ok .erased := by
  unfold declarationParameterKinds? at params
  rw [Array.mapM_eq_mapM_toList] at params
  cases k : d.params.toList.mapM (declarationParamKind? prog d) with
  | none => simp [k] at params
  | some kinds =>
    have keq : ks = kinds.toArray := by simpa [k] using params.symm
    rw [evalArgs_size_of_ok read] at typed
    simp only [keq, Array.toList_extract, List.extract_eq_take_drop,
      List.toList_toArray, Nat.sub_zero, List.drop_zero] at typed ⊢
    simpa using erasedPrefix (List.mapM_eq_some_iff_forall₂.mp k)
      (args := args.toList) (by simpa using typed) (evaluatedArguments read)

/-- Semantic typing supplies the void-slot premise of `papOperands_void`.
In particular a captured variable need not compile as a literal zero
under raw argument compilation. -/
theorem papOperands_typed
    {ctx : Fir.Wasm.Context} {d : LCNF.Decl .impure} {ks fields : Array AbiKind}
    {env : Env} {args : Array (LCNF.Arg .impure)} {caps : Array Value}
    {code : List Instruction}
    (params : declarationParameterKinds? ctx.program d = some ks)
    (typed : SemanticValuesAtAbi (ks.extract 0 caps.size).toList caps.toList)
    (compiled : compilePartialArguments ctx d args = .ok (code, fields))
    (read : evalArgs env args = .ok caps) :
    PapOperands ctx d args env caps fields := by
  apply papOperands_void _ compiled read
  exact voidOperands_typed params typed read

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
