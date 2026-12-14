import FirBlueprint.Targets.ClosureCompiledSite
import FirBlueprint.Targets.ClosureSelection

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Build a `SaturatedClosureCallSite` witness directly from a compiled nonempty
`.fvar` let-declaration, source-environment evaluation, a result-local typing
invariant, and a filtered closure-candidate table. -/
theorem closure_compiled_witness
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    {id : FVarId} {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction} {v : Value} {vs : Array Value}
    {names : Option (Array Name)}
    (valueEq : decl.value = .fvar id args)
    (nonempty : args.isEmpty = false)
    (compiled : compileLetValue context decl = .ok code)
    (sourceLookup : lookup env id = some v)
    (argumentsEvaluated : evalArgs env args = .ok vs)
    (resultLocal :
      ∀ k, checkedAbiKind decl.type = .ok k →
        getLocal context decl.fvarId = .ok (.localGet decl.fvarId, k))
    (candidates :
      context.closureCandidates? =
        names.map fun ns =>
          context.program.decls.filter fun d => ns.contains d.name) :
    ∃ site : SaturatedClosureCallSite context decl env,
      site.sourceClosure = v ∧
      site.semanticArgs = vs ∧
      site.args = args ∧
      site.closureId = id ∧
      compileClosureDispatch context decl.fvarId site.closureId site.resultKind
        site.argumentCode site.argumentKinds = code := by
  obtain ⟨resultKind, _, _, _, kindEq, _, _, _⟩ :=
    compileLetValue_fvar_invert valueEq nonempty compiled
  have resultCompiled :
      getLocal context decl.fvarId = .ok (.localGet decl.fvarId, resultKind) :=
    resultLocal resultKind kindEq
  have selectedTargetsFromProgram :
      ∀ {candidate},
        candidate ∈ (context.closureCandidates?.getD context.program.decls).toList →
          candidate ∈ context.program.decls.toList :=
    fun hMem => ((closureSelection_iff candidates).mp hMem).1
  obtain ⟨site, hClosureId, hArgs, hSource, hSemArgs, _, hCode⟩ :=
    closureSite_of_compile valueEq nonempty compiled sourceLookup argumentsEvaluated
      kindEq resultCompiled selectedTargetsFromProgram
  exact ⟨site, hSource, hSemArgs, hArgs, hClosureId, hCode⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
