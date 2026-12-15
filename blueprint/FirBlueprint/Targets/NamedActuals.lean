import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-! Entry arity, semantic parameter binding, and concrete local-layout facts for
arbitrary generated internal declarations given represented physical actuals. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem constructorArgumentsRelated_semanticLength
    {w : RefinementWitness} {kinds : List AbiKind}
    {physicals : List Wasm.Value} {semantics : List Value}
    (represented : ConstructorArgumentsRelated w kinds physicals semantics) :
    semantics.length = kinds.length := by
  induction represented with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem sourceParamsSize
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : AdaptedModule}
    {kinds : Array AbiKind}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (known : declarationParameterKinds? p d = some kinds) :
    fn.params.size = d.params.size := by
  have kindsSize : kinds.size = d.params.size := row.parameterKindsSize known
  have bindingsLen := congrArg List.length (row.sourceParameterBindings known)
  simp only [Array.length_toList, List.length_map, List.length_zip] at bindingsLen
  rw [kindsSize] at bindingsLen
  simpa using bindingsLen

private theorem inputsLength_eq_paramsSize
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : AdaptedModule}
    {w : RefinementWitness} {kinds : Array AbiKind}
    {inputs : List Wasm.Value} {args : Array Value}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (known : declarationParameterKinds? p d = some kinds)
    (represented : ConstructorArgumentsRelated w kinds.toList inputs.reverse args.toList) :
    inputs.length = d.params.size := by
  have physLen : inputs.reverse.length = kinds.toList.length := represented.physicalLength
  simp only [List.length_reverse, Array.length_toList] at physLen
  exact physLen.trans (row.parameterKindsSize known)

/-- Source arity and target parameter count for an arbitrary generated internal
declaration row with represented physical actuals. Both void and erased-only
source parameters retain `.erased` lanes in `declarationParameterKinds?` and
`addDeclarationParams`, so all three counts agree with `d.params.size`. -/
theorem arity
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : AdaptedModule}
    {w : RefinementWitness} {kinds : Array AbiKind}
    {inputs : List Wasm.Value} {args : Array Value}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (known : declarationParameterKinds? p d = some kinds)
    (represented : ConstructorArgumentsRelated w kinds.toList inputs.reverse args.toList) :
    args.size = d.params.size ∧
    kinds.size = d.params.size ∧
    inputs.length = row.targetFunction.numParams := by
  have kindsSize : kinds.size = d.params.size := row.parameterKindsSize known
  have argsSize : args.size = d.params.size := by
    have semLen := constructorArgumentsRelated_semanticLength represented
    simp only [Array.length_toList] at semLen
    exact semLen.trans kindsSize
  have inputsLen : inputs.length = d.params.size :=
    inputsLength_eq_paramsSize row known represented
  have fnParamsLen : fn.params.size = d.params.size := sourceParamsSize row known
  obtain ⟨targetParamsLen, _, _⟩ := function_preserves_signature row.functionAdapted
  refine ⟨argsSize, kindsSize, ?_⟩
  simp [Wasm.Function.numParams, targetParamsLen, fnParamsLen, inputsLen]

/-- Semantic parameter binding succeeds uniquely and relates the resulting entry
environment to the concrete Wasm local frame built from `inputs.reverse`. -/
theorem entryEnv
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : AdaptedModule}
    {w : RefinementWitness} {kinds : Array AbiKind}
    {inputs : List Wasm.Value} {args : Array Value}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (known : declarationParameterKinds? p d = some kinds)
    (represented : ConstructorArgumentsRelated w kinds.toList inputs.reverse args.toList) :
    ∃ env,
      bindParams d.params args = .ok env ∧
      (∀ env', bindParams d.params args = .ok env' → env' = env) ∧
      EnvLocalsRelated w (functionBindings fn) env
        (row.targetFunction.toLocals inputs.reverse) := by
  have argsSize : args.size = d.params.size := (arity row known represented).1
  let env : Env :=
    (d.params.toList.zip args.toList).foldl
      (fun acc pair => bind acc pair.fst.fvarId pair.snd) []
  have bound : bindParams d.params args = .ok env := by
    have sizeEq : (d.params.size == args.size) = true := beq_iff_eq.mpr argsSize.symm
    simp [bindParams, sizeEq, env]
  refine ⟨env, bound, ?_, row.entryEnvLocalsRelatedOfBoundParameters known bound represented⟩
  intro env' bound'
  exact Except.ok.inj (bound'.symm.trans bound)

/-- Exact concrete and symbolic local-frame lengths at declaration entry. -/
theorem localLayout
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : AdaptedModule}
    {w : RefinementWitness} {kinds : Array AbiKind}
    {inputs : List Wasm.Value} {args : Array Value}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (known : declarationParameterKinds? p d = some kinds)
    (represented : ConstructorArgumentsRelated w kinds.toList inputs.reverse args.toList) :
    row.targetFunction.params.length = fn.params.size ∧
    row.targetFunction.locals.length = fn.locals.size ∧
    fn.params.size = d.params.size ∧
    inputs.length = fn.params.size ∧
    (row.targetFunction.toLocals inputs.reverse).params.length = fn.params.size ∧
    (row.targetFunction.toLocals inputs.reverse).locals.length = fn.locals.size ∧
    (functionBindings fn).length = fn.params.size + fn.locals.size := by
  obtain ⟨targetParams, targetLocals, _⟩ := function_preserves_signature row.functionAdapted
  have fnParamsLen : fn.params.size = d.params.size := sourceParamsSize row known
  have inputsLen : inputs.length = fn.params.size :=
    (inputsLength_eq_paramsSize row known represented).trans fnParamsLen.symm
  refine ⟨by simp [targetParams], by simp [targetLocals], fnParamsLen, inputsLen, ?_, ?_, ?_⟩
  · simpa [Wasm.Function.toLocals] using inputsLen
  · simp [Wasm.Function.toLocals, targetLocals]
  · simp [functionBindings]

/-- Entry-frame alignment predicate directly consumable by
`ConcreteReuseCapacityCacheFrame` and related frame constructors. -/
theorem localFrameAligned
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : AdaptedModule}
    {w : RefinementWitness} {kinds : Array AbiKind}
    {inputs : List Wasm.Value} {args : Array Value}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (known : declarationParameterKinds? p d = some kinds)
    (represented : ConstructorArgumentsRelated w kinds.toList inputs.reverse args.toList)
    (runtime : RuntimeState) (env : Env) (st : Wasm.Store Host) :
    ConcreteLocalFrameAligned fn runtime env st
      (row.targetFunction.toLocals inputs.reverse) w := by
  obtain ⟨_, _, _, _, toLocalsParams, toLocalsLocals, _⟩ := localLayout row known represented
  exact ⟨toLocalsParams, toLocalsLocals⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
