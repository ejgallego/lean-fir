import FirBlueprint.Targets.UnifiedUnderapplicationBody

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Under name uniqueness, candidate-table membership, and runtime refinement for
a live mapped closure at an underapplication site, the compiled candidate list
has a canonical first matching entry whose guard evaluates to `1` and whose
source pair is the exact underapplication matcher and partial-application body. -/
theorem firstUnderapplicationMatch
    {context : Fir.Wasm.Context} {target : LCNF.Decl .impure}
    {resultId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Fir.Wasm.Instruction} {argumentKinds parameterKinds : Array AbiKind}
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {module : Wasm.Module} {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host} {closureIndex : Nat} {address : Word32}
    {witness : RefinementWitness} {runtime : RuntimeState}
    {location : Location} {cell : HeapCell} {captures : Array Value}
    (unique : context.program.NamesUnique)
    (fromProgram : ∀ t ∈ (context.closureCandidates?.getD context.program.decls).toList,
      t ∈ context.program.decls.toList)
    (targetSelected : target ∈ (context.closureCandidates?.getD context.program.decls).toList)
    (parameters : declarationParameterKinds? context.program target = some parameterKinds)
    (nonempty : argumentKinds.isEmpty = false)
    (under : captures.size + argumentKinds.size < parameterKinds.size)
    (arguments : kindsLeanCompatible argumentKinds
      (parameterKinds.extract captures.size (captures.size + argumentKinds.size)) = true)
    (heapResult : resultKind = .object ∨ resultKind = .tobject)
    (candidates : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (candidatesEq :
      (context.closureCandidates?.getD context.program.decls).toList.flatMap (fun callee =>
        compileClosureCandidatesForTarget context.program resultId closureId resultKind
          argumentCode argumentKinds callee) =
        candidates.map (·.source))
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? location = some address)
    (cellFound : findCell? runtime.heap location = some cell)
    (cellLive : cell.live = true)
    (cellObjectEq : cell.object = .closure target.name parameterKinds.size captures) :
    ∃ (before : List
          (ClosureCandidateCase sourceModule sourceFunction labels module spec
            initial closureId closureIndex address))
        (selected :
          ClosureCandidateCase sourceModule sourceFunction labels module spec
            initial closureId closureIndex address)
        (suffix : List
          (ClosureCandidateCase sourceModule sourceFunction labels module spec
            initial closureId closureIndex address)),
      candidates = before ++ selected :: suffix ∧
        (∀ candidate, candidate ∈ before → candidate.matched = (0 : UInt32)) ∧
        selected.matched = (1 : UInt32) ∧
        selected.source =
          ([.localGet closureId,
            .call (.runtime (.closureMatches target.name parameterKinds.size captures.size))],
           compileFixedClosureFields closureId target parameterKinds.size captures.size
               parameterKinds ++
             argumentCode ++
             [.call (.runtime (.partialApply target.name parameterKinds.size
               (captures.size + argumentKinds.size)
               (parameterKinds.extract 0 (captures.size + argumentKinds.size))
               resultKind)), .localSet resultId]) := by
  let expectedMatcher : List Fir.Wasm.Instruction :=
    [.localGet closureId,
      .call (.runtime (.closureMatches target.name parameterKinds.size captures.size))]
  let expectedBody : List Fir.Wasm.Instruction :=
    compileFixedClosureFields closureId target parameterKinds.size captures.size parameterKinds ++
      argumentCode ++ [.call (.runtime (.partialApply target.name parameterKinds.size
        (captures.size + argumentKinds.size)
        (parameterKinds.extract 0 (captures.size + argumentKinds.size))
        resultKind)), .localSet resultId]
  have generatedMem :
      (expectedMatcher, expectedBody) ∈
        (context.closureCandidates?.getD context.program.decls).toList.flatMap (fun callee =>
          compileClosureCandidatesForTarget context.program resultId closureId resultKind
            argumentCode argumentKinds callee) :=
    (underapplicationCandidate_body_iff unique fromProgram targetSelected parameters nonempty under
      arguments heapResult).mpr rfl
  rw [candidatesEq] at generatedMem
  obtain ⟨witnessCandidate, witnessMem, witnessSourceEq⟩ := List.mem_map.mp generatedMem
  have containsMatch :
      ∃ candidate ∈ candidates,
        (target.name == candidate.function && parameterKinds.size == candidate.arity &&
          captures.size == candidate.fixed) = true := by
    refine ⟨witnessCandidate, witnessMem, ?_⟩
    have matcherEq :
        ([Fir.Wasm.Instruction.localGet closureId,
          .call (.runtime (.closureMatches witnessCandidate.function witnessCandidate.arity
            witnessCandidate.fixed))] : List Fir.Wasm.Instruction) = expectedMatcher :=
      witnessCandidate.sourceMatcher.symm.trans (congrArg Prod.fst witnessSourceEq)
    have operationEq :
        Fir.Wasm.RuntimeOp.closureMatches witnessCandidate.function witnessCandidate.arity
            witnessCandidate.fixed =
          .closureMatches target.name parameterKinds.size captures.size := by
      have callsEq := congrArg (fun xs : List Fir.Wasm.Instruction => xs[1]?) matcherEq
      simpa [expectedMatcher] using callsEq
    obtain ⟨functionEq, arityEq, fixedEq⟩ := Fir.Wasm.RuntimeOp.closureMatches.inj operationEq
    simp [functionEq, arityEq, fixedEq]
  obtain ⟨before, selected, suffix, candidatesSplit, beforeZero, selectedNonzero⟩ :=
    closureCandidates_exists_first_match_of_refines candidates runtimeRelated dispatchEq
      descriptorsEq mapped cellFound cellLive cellObjectEq containsMatch
  have classified :=
    selected.matched_eq_of_refines runtimeRelated dispatchEq descriptorsEq mapped cellFound cellLive
      cellObjectEq
  have selectedCond :
      (target.name == selected.function && parameterKinds.size == selected.arity &&
        captures.size == selected.fixed) = true := by
    rw [classified] at selectedNonzero
    cases hCond :
        (target.name == selected.function && parameterKinds.size == selected.arity &&
          captures.size == selected.fixed) with
    | false => simp [hCond] at selectedNonzero
    | true => rfl
  have selectedMatched : selected.matched = (1 : UInt32) := by
    rw [classified, selectedCond]
    rfl
  have ⟨⟨functionEq, arityEq⟩, fixedEq⟩ :
      (target.name = selected.function ∧ parameterKinds.size = selected.arity) ∧
        captures.size = selected.fixed := by
    simpa [Bool.and_eq_true, beq_iff_eq] using selectedCond
  have selectedMatcherEq : selected.source.1 = expectedMatcher := by
    simpa [expectedMatcher, functionEq, arityEq, fixedEq] using selected.sourceMatcher
  have selectedMem : selected ∈ candidates := by
    rw [candidatesSplit]
    simp
  have selectedSourceMem :
      (expectedMatcher, selected.source.2) ∈
        (context.closureCandidates?.getD context.program.decls).toList.flatMap (fun callee =>
          compileClosureCandidatesForTarget context.program resultId closureId resultKind
            argumentCode argumentKinds callee) := by
    rw [candidatesEq]
    exact List.mem_map.mpr ⟨selected, selectedMem, Prod.ext selectedMatcherEq rfl⟩
  have selectedBodyEq : selected.source.2 = expectedBody :=
    (underapplicationCandidate_body_iff unique fromProgram targetSelected parameters nonempty under
      arguments heapResult).mp selectedSourceMem
  have selectedSourceEq : selected.source = (expectedMatcher, expectedBody) :=
    Prod.ext selectedMatcherEq selectedBodyEq
  exact ⟨before, selected, suffix, candidatesSplit, beforeZero, selectedMatched, selectedSourceEq⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
