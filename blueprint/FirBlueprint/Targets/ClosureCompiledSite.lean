import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Invert a successful `compileLetValue` on a nonempty closure application
`.fvar closureId args`, recovering the checked result ABI kind, the compiled
closure local, the compiled argument code and kinds, and the exact emitted
`compileClosureDispatch` instruction list. -/
theorem compileLetValue_fvar_invert
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {closureId : FVarId} {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction}
    (valueEq : decl.value = .fvar closureId args)
    (nonempty : args.isEmpty = false)
    (compiled : compileLetValue context decl = .ok code) :
    ∃ resultKind closureKind argumentCode argumentKinds,
      checkedAbiKind decl.type = .ok resultKind ∧
      getLocal context closureId = .ok (.localGet closureId, closureKind) ∧
      compileArgs context args = .ok (argumentCode, argumentKinds) ∧
      code = compileClosureDispatch context decl.fvarId closureId resultKind
        argumentCode argumentKinds := by
  unfold compileLetValue letValueKind at compiled
  rw [valueEq] at compiled
  cases hKind : checkedAbiKind decl.type with
  | error err =>
      simp [hKind, Bind.bind, Except.bind] at compiled
  | ok resultKind =>
      simp only [hKind, Bind.bind, Except.bind] at compiled
      cases hClosure : findLocalKind? context.localKinds closureId with
      | none =>
          simp [getLocal, hClosure] at compiled
      | some closureKind =>
          have closureCompiled :
              getLocal context closureId = .ok (.localGet closureId, closureKind) := by
            simp [getLocal, hClosure]
          simp only [closureCompiled] at compiled
          cases hArgs : compileArgs context args with
          | error err =>
              simp [hArgs] at compiled
          | ok argPair =>
              rcases argPair with ⟨argumentCode, argumentKinds⟩
              simp only [hArgs, nonempty, Bool.false_eq_true, ↓reduceIte,
                pure, Except.pure, Except.ok.injEq] at compiled
              exact ⟨resultKind, closureKind, argumentCode, argumentKinds,
                rfl, closureCompiled, rfl, compiled.symm⟩

/-- Construct a `SaturatedClosureCallSite` from a successful nonempty `.fvar`
`compileLetValue`, deriving `closureCompiled`, `argumentsCompiled`, and the
exact `compileClosureDispatch` code equality by compiler inversion. -/
theorem closureSite_of_compile
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    {closureId : FVarId} {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction} {v : Value} {values : Array Value}
    {resultKind : AbiKind}
    (valueEq : decl.value = .fvar closureId args)
    (nonempty : args.isEmpty = false)
    (compiled : compileLetValue context decl = .ok code)
    (sourceLookup : lookup sourceEnv closureId = some v)
    (argumentsEvaluated : evalArgs sourceEnv args = .ok values)
    (kindEq : checkedAbiKind decl.type = .ok resultKind)
    (resultCompiled : getLocal context decl.fvarId = .ok (.localGet decl.fvarId, resultKind))
    (selectedTargetsFromProgram :
      ∀ {candidate},
        candidate ∈ (context.closureCandidates?.getD context.program.decls).toList →
          candidate ∈ context.program.decls.toList) :
    ∃ site : SaturatedClosureCallSite context decl sourceEnv,
      site.closureId = closureId ∧
      site.args = args ∧
      site.sourceClosure = v ∧
      site.semanticArgs = values ∧
      site.resultKind = resultKind ∧
      compileClosureDispatch context decl.fvarId site.closureId site.resultKind
        site.argumentCode site.argumentKinds = code := by
  obtain ⟨compiledKind, closureKind, argumentCode, argumentKinds,
      compiledKindEq, closureCompiled, argumentsCompiled, codeEq⟩ :=
    compileLetValue_fvar_invert valueEq nonempty compiled
  rw [kindEq] at compiledKindEq
  cases Except.ok.inj compiledKindEq
  refine ⟨{
    closureId
    closureKind
    sourceClosure := v
    args
    argumentCode
    argumentKinds
    semanticArgs := values
    resultKind
    valueEq
    kindEq
    closureCompiled
    argumentsCompiled
    argumentsEvaluated
    nonempty
    sourceLookup
    resultCompiled
    selectedTargetsFromProgram }, rfl, rfl, rfl, rfl, rfl, codeEq.symm⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
