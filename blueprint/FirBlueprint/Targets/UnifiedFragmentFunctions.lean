import FirBlueprint.Targets.UnifiedFragmentValues

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment

/-- The selected numeric declaration uses the whole parameter row when building
its entry frame, including mixed i32/i64 argument lists. -/
theorem generatedEntryFrame {program decl ctx source symbolic fn target kinds env values w args}
    (row : ConcreteGeneratedInternalDeclaration program decl ctx source symbolic fn target)
    (known : declarationParameterKinds? program decl = some kinds)
    (bound : bindParams decl.params values = .ok env)
    (related : ConstructorArgumentsRelated w kinds.toList args values.toList) :
    LocalFrame fn w env (row.targetFunction.toLocals args) ∧ row.targetFunction.numParams = args.length := by
  have n := row.parameterKindsSize known
  have length := congrArg List.length (row.sourceParameterBindings known)
  simp only [Array.length_toList, List.length_map, List.length_zip] at length
  rw [← n] at length
  have arity : args.length = fn.params.size := by
    simpa using related.physicalLength.trans (by simpa using length.symm)
  obtain ⟨ps, ls, _⟩ := function_preserves_signature row.functionAdapted
  refine ⟨⟨row.entryEnvLocalsRelatedOfBoundParameters known bound related, ?_, rfl⟩, ?_⟩
  · simp [Wasm.Function.toLocals, functionBindings, ls, arity]
  · simp [Wasm.Function.numParams, ps, arity]

/-- Consume an explicit source return at a generated internal function
boundary. All later fuels produce the same physical word and store. -/
theorem generatedFunctionReturns {program decl ctx source symbolic fn target hosts args st w final value reserve}
    (row : ConcreteGeneratedInternalDeclaration program decl ctx source symbolic fn target)
    (arity : row.targetFunction.numParams = args.length)
    (body : BodyRun target.wasmModule hosts fn [] row.sourceResultKind row.targetFunction.body st
      (row.targetFunction.toLocals args) w final (.returned value) reserve) :
    ∃ after next physical, w.Extends next ∧ ExecutionState unifiedProvider final after next reserve ∧
      PhysicalValueRel next row.sourceResultKind physical value ∧
      Wasm.TerminatesWith hosts.env target.wasmModule row.targetFunctionIndex st args.reverse
        (ExactReturnPost after physical []) := by
  obtain ⟨next, control, ext, post, ran⟩ := body
  cases post with
  | @returned v physical after state repr =>
    refine ⟨after, next, physical, ext, state, repr, ?_⟩
    apply terminatesWith_of_wp_body_at row.notImport row.targetFunctionFound
    have arityRev : row.targetFunction.numParams = args.reverse.length := by simpa using arity
    rw [arityRev, List.take_length, List.reverse_reverse]
    apply Wasm.wp.conseq _ ran
    rintro _ rfl
    simp [FunctionBodyPost, ExactReturnPost, row.singleResult, arityRev]

theorem ValueRun.internalCall {wasm hosts code st ls w middle kind value reserve args after next physical idx}
    (prepared : ConstructorArgsReady ls code args) (empty : ls.values = [])
    (called : Wasm.TerminatesWith hosts.env wasm idx st args.reverse (ExactReturnPost after physical []))
    (growth : w.Extends next) (state : ExecutionState unifiedProvider middle after next reserve)
    (repr : PhysicalValueRel next kind physical value) :
    ValueRun wasm hosts (code ++ [.call idx]) st ls w middle kind value reserve := by
  refine ⟨after, next, physical, growth, state, repr, ?_⟩
  intro rest Q tail
  rw [List.append_assoc]
  apply prepared.wp (tail := ls.values)
  apply Wasm.wp_call_tw (by simpa [empty] using called)
  rintro t vs ⟨rfl, rfl⟩
  exact tail

end FirBlueprint.Targets.UnifiedFragment
