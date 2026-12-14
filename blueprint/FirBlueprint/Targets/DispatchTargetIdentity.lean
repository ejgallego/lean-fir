import FirBlueprint.Targets.CallMatcherCriterion
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private compileClosureCandidateAt_matcher declaration_eq_of_programNamesUnique
  from FirTalos.ConcreteReuseCapacityCacheCorrectness

variable {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
  {env : Env}

/-- Under program-wide declaration name uniqueness, any declaration in the
selected closure-candidate table that emits a matcher naming `target.name`
must be `target` itself. -/
theorem dispatch_candidate_target_eq
    (site : SaturatedClosureCallSite context decl env)
    {target candidate : LCNF.Decl .impure} {arity fixed : Nat}
    {body : List Fir.Wasm.Instruction}
    (unique : context.program.NamesUnique)
    (selected : target ∈ (context.closureCandidates?.getD context.program.decls).toList)
    (candidateSelected :
      candidate ∈ (context.closureCandidates?.getD context.program.decls).toList)
    (generated :
      ([.localGet site.closureId, .call (.runtime (.closureMatches target.name arity fixed))],
        body) ∈
        compileClosureCandidatesForTarget context.program decl.fvarId site.closureId
          site.resultKind site.argumentCode site.argumentKinds candidate) :
    candidate = target := by
  unfold compileClosureCandidatesForTarget at generated
  cases candidateParams : declarationParameterKinds? context.program candidate with
  | none => simp [candidateParams] at generated
  | some candidateKs =>
      simp only [candidateParams] at generated
      split at generated
      · simp at generated
      · obtain ⟨candidateFixed, _, compiled⟩ := List.mem_filterMap.mp generated
        have matcherEq :
            ([.localGet site.closureId,
              .call (.runtime (.closureMatches target.name arity fixed))] :
                List Fir.Wasm.Instruction) =
              [.localGet site.closureId,
                .call (.runtime (.closureMatches candidate.name
                  candidateKs.size candidateFixed))] :=
          compileClosureCandidateAt_matcher compiled
        have operationEq :
            Fir.Wasm.RuntimeOp.closureMatches target.name arity fixed =
              .closureMatches candidate.name candidateKs.size candidateFixed := by
          have callsEq :=
            congrArg (fun xs : List Fir.Wasm.Instruction => xs[1]?) matcherEq
          simpa using callsEq
        obtain ⟨nameEq, _, _⟩ := Fir.Wasm.RuntimeOp.closureMatches.inj operationEq
        exact declaration_eq_of_programNamesUnique unique
          (site.selectedTargetsFromProgram candidateSelected)
          (site.selectedTargetsFromProgram selected)
          nameEq.symm

/-- A matcher/body pair for `target` appears in the full selected closure
dispatch table if and only if it is emitted by `target` itself. -/
theorem dispatch_matcher_pair_mem_iff
    (site : SaturatedClosureCallSite context decl env)
    {target : LCNF.Decl .impure} {arity fixed : Nat}
    {body : List Fir.Wasm.Instruction}
    (unique : context.program.NamesUnique)
    (selected : target ∈ (context.closureCandidates?.getD context.program.decls).toList) :
    ([.localGet site.closureId, .call (.runtime (.closureMatches target.name arity fixed))],
      body) ∈
      (context.closureCandidates?.getD context.program.decls).toList.flatMap (fun d =>
        compileClosureCandidatesForTarget context.program decl.fvarId site.closureId
          site.resultKind site.argumentCode site.argumentKinds d) ↔
      ([.localGet site.closureId, .call (.runtime (.closureMatches target.name arity fixed))],
        body) ∈
        compileClosureCandidatesForTarget context.program decl.fvarId site.closureId
          site.resultKind site.argumentCode site.argumentKinds target := by
  constructor
  · intro hMem
    obtain ⟨d, dSelected, generated⟩ := List.mem_flatMap.mp hMem
    have hEq := dispatch_candidate_target_eq site unique selected dSelected generated
    subst hEq
    exact generated
  · intro hMem
    exact List.mem_flatMap.mpr ⟨target, selected, hMem⟩

/-- Presence of a matcher for `(target, arity, fixed)` anywhere in the full
selected table is equivalent to `HasCallMatcher site target arity fixed`. -/
theorem dispatch_matcher_mem_iff
    (site : SaturatedClosureCallSite context decl env)
    {target : LCNF.Decl .impure} {arity fixed : Nat}
    (unique : context.program.NamesUnique)
    (selected : target ∈ (context.closureCandidates?.getD context.program.decls).toList) :
    (∃ body, ([.localGet site.closureId, .call (.runtime (.closureMatches target.name arity fixed))],
      body) ∈
      (context.closureCandidates?.getD context.program.decls).toList.flatMap (fun d =>
        compileClosureCandidatesForTarget context.program decl.fvarId site.closureId
          site.resultKind site.argumentCode site.argumentKinds d)) ↔
      HasCallMatcher site target arity fixed := by
  unfold HasCallMatcher
  exact exists_congr fun _ => dispatch_matcher_pair_mem_iff site unique selected

/-- Full-table analogue of `callRefinement_iff_matcher_without_gap`: directional
ABI refinement holds exactly when the full selected dispatch table emits the
saturated matcher for `(target, ks.size, fixed)` and no object slot has a
directional refinement gap. -/
theorem callRefinement_iff_dispatch_matcher_without_gap
    (site : SaturatedClosureCallSite context decl env)
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {fixed : Nat}
    (unique : context.program.NamesUnique)
    (selected : target ∈ (context.closureCandidates?.getD context.program.decls).toList)
    (params : declarationParameterKinds? context.program target = some ks)
    (strict : fixed < ks.size)
    (sat : fixed + site.argumentKinds.size = ks.size) :
    CallRefinement site target ks fixed ↔
      (∃ body, ([.localGet site.closureId, .call (.runtime (.closureMatches target.name ks.size fixed))],
        body) ∈
        (context.closureCandidates?.getD context.program.decls).toList.flatMap (fun d =>
          compileClosureCandidatesForTarget context.program decl.fvarId site.closureId
            site.resultKind site.argumentCode site.argumentKinds d)) ∧
      ¬ CallGap site target (ks.extract fixed ks.size) := by
  rw [dispatch_matcher_mem_iff site unique selected]
  exact callRefinement_iff_matcher_without_gap site params strict sat

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
