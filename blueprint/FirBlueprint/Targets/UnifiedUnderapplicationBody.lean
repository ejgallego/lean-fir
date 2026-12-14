import FirBlueprint.Targets.UnifiedReuseClosureExtension

open Lean Lean.Compiler Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private compileClosureCandidateAt_matcher declaration_eq_of_programNamesUnique
  from FirTalos.ConcreteReuseCapacityCacheCorrectness

/-- Under top-level name uniqueness and program membership of selected closure
candidates, the underapplication matcher for `(target, fixed)` uniquely
determines the emitted partial-application branch body in the full candidate
enumeration (ruling out both other targets and any saturated row). -/
theorem underapplicationCandidate_body_iff
    {context : Fir.Wasm.Context} {target : LCNF.Decl .impure}
    {resultId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode body : List Fir.Wasm.Instruction} {argumentKinds parameterKinds : Array AbiKind}
    {fixed : Nat}
    (unique : context.program.NamesUnique)
    (fromProgram : ∀ t ∈ (context.closureCandidates?.getD context.program.decls).toList,
      t ∈ context.program.decls.toList)
    (selected : target ∈ (context.closureCandidates?.getD context.program.decls).toList)
    (parameters : declarationParameterKinds? context.program target = some parameterKinds)
    (nonempty : argumentKinds.isEmpty = false)
    (under : fixed + argumentKinds.size < parameterKinds.size)
    (arguments : kindsLeanCompatible argumentKinds
      (parameterKinds.extract fixed (fixed + argumentKinds.size)) = true)
    (heapResult : resultKind = .object ∨ resultKind = .tobject) :
    ([.localGet closureId, .call (.runtime (.closureMatches target.name parameterKinds.size fixed))],
      body) ∈ (context.closureCandidates?.getD context.program.decls).toList.flatMap (fun callee =>
        compileClosureCandidatesForTarget context.program resultId closureId resultKind
          argumentCode argumentKinds callee) ↔
    body = compileFixedClosureFields closureId target parameterKinds.size fixed parameterKinds ++
        argumentCode ++ [.call (.runtime (.partialApply target.name parameterKinds.size
          (fixed + argumentKinds.size) (parameterKinds.extract 0 (fixed + argumentKinds.size))
          resultKind)), .localSet resultId] := by
  constructor
  · intro hMem
    obtain ⟨callee, calleeMem, generatedMem⟩ := List.mem_flatMap.mp hMem
    unfold compileClosureCandidatesForTarget at generatedMem
    cases calleeParamsFound : declarationParameterKinds? context.program callee with
    | none => simp [calleeParamsFound] at generatedMem
    | some calleeParameterKinds =>
        simp only [calleeParamsFound] at generatedMem
        split at generatedMem
        · simp at generatedMem
        · obtain ⟨candidateFixed, _, compiled⟩ := List.mem_filterMap.mp generatedMem
          have matcherEq :
              ([.localGet closureId,
                .call (.runtime (.closureMatches callee.name
                  calleeParameterKinds.size candidateFixed))] :
                  List Fir.Wasm.Instruction) =
                [.localGet closureId,
                  .call (.runtime (.closureMatches target.name
                    parameterKinds.size fixed))] :=
            (compileClosureCandidateAt_matcher compiled).symm
          have operationEq :
              Fir.Wasm.RuntimeOp.closureMatches callee.name
                  calleeParameterKinds.size candidateFixed =
                .closureMatches target.name parameterKinds.size fixed := by
            have callsEq :=
              congrArg (fun xs : List Fir.Wasm.Instruction => xs[1]?) matcherEq
            simpa using callsEq
          obtain ⟨calleeNameEq, _, fixedEq⟩ :=
            Fir.Wasm.RuntimeOp.closureMatches.inj operationEq
          have calleeEq : callee = target :=
            declaration_eq_of_programNamesUnique unique
              (fromProgram callee calleeMem) (fromProgram target selected) calleeNameEq
          subst callee
          have parameterKindsEq : calleeParameterKinds = parameterKinds := by
            rw [parameters] at calleeParamsFound
            exact (Option.some.inj calleeParamsFound).symm
          subst calleeParameterKinds
          subst candidateFixed
          have heapLike : resultKind.isObjectLike = true := by
            rcases heapResult with rfl | rfl <;> rfl
          have fixedLt : fixed < parameterKinds.size := by omega
          have combinedFits : fixed + argumentKinds.size ≤ parameterKinds.size := by omega
          simp [compileClosureCandidateAt, Nat.not_le.mpr fixedLt, Nat.not_lt.mpr combinedFits,
            arguments, under, heapLike, List.append_assoc] at compiled
          simpa only [List.append_assoc] using compiled.symm
  · rintro rfl
    exact underapplicationCandidate_mem selected parameters nonempty under arguments heapResult

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
