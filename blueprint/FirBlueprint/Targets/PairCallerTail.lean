import FirBlueprint.Targets.PairCaptureCompile
import FirBlueprint.Targets.PairDispatch
import FirBlueprint.Targets.PairResults
import FirTalos.ConcreteStructuredSimulation

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram

/-- For any compiler context whose `localKinds` binds `c` to some ABI kind and
`p` to `.tobject`, `compileLetValue` on `PairProgram.applyPair` reduces exactly
to `compileClosureDispatch`. -/
theorem compileLetValue_applyPair_eq_compileClosureDispatch
    (ctx : Fir.Wasm.Context) {closureKind : AbiKind}
    (hC : findLocalKind? ctx.localKinds c = some closureKind)
    (hP : findLocalKind? ctx.localKinds p = some .tobject) :
    compileLetValue ctx PairProgram.applyPair =
      .ok (compileClosureDispatch ctx r c .tobject [.localGet p] #[.tobject]) :=
  compileLetValue_fvar_dispatch ctx r c ty #[.fvar p] .tobject closureKind
    [.localGet p] #[.tobject] rfl
    (by unfold getLocal; rw [hC])
    (compileArgs_local (by unfold getLocal; rw [hP]))
    rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)
  {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts}

/-- When the context uses the unfiltered candidate list (`ctx.closureCandidates? = none`),
`compileLetValue ctx applyPair` produces the exact four-branch `PairProgram.dispatch`
instruction sequence. -/
theorem compileLetValue_applyPair_eq_dispatch
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction q.source ctx (body q.steps) sym (entryRow q.steps)
      target hosts)
    (hCandidates : ctx.closureCandidates? = none) :
    compileLetValue ctx applyPair = .ok dispatch := by
  rw [PapTargets.compileLetValue_applyPair_eq_compileClosureDispatch ctx (closureKind := .tobject)
    (by rw [spec.localKindsExact]; rfl) (by rw [spec.localKindsExact]; rfl)]
  rw [compileClosureDispatch_eq_dispatch ctx q.first q.steps spec.contextProgram hCandidates
    (project_declarationParameterKinds? q.first q.steps)
    (entry_declarationParameterKinds? q.first q.steps)
    (project_effective_result q.first)
    (entry_effective_result q.steps)]

/-- An adapted suffix exposes the dispatcher, the write to the
result binding and the caller return, before any trailing instructions. -/
theorem caller_tail_tape_of_unfiltered
    {tape : Wasm.Program}
    (spec : ConcreteSupportedFunction q.source ctx (body q.steps) sym
      (entryRow q.steps) target hosts)
    (all : ctx.closureCandidates? = none)
    (adapted : CodeAdaptedWithSuffix ctx sym (entryRow q.steps) []
      (.let applyPair (.return r)) tape) :
    ∃ dispatchTape suffix,
      instructions sym (entryRow q.steps) [] dispatch = .ok dispatchTape ∧
      tape = dispatchTape ++ [.localSet 3, .localGet 3, .ret] ++ suffix := by
  obtain ⟨code, branch, tail, idx, compiled, adaptedCall, found, next, whole⟩ :=
    CodeAdaptedWithSuffix.let_eq adapted
  cases Except.ok.inj (compiled.symm.trans (q.compileLetValue_applyPair_eq_dispatch spec all))
  obtain ⟨_, index, suffix, _, lookup, _, endEq⟩ :=
    CodeAdaptedWithSuffix.return_eq spec.localsAligned next
  have i : idx = 3 := Option.some.inj (found.symm.trans rfl)
  have j : index = 3 := Option.some.inj (lookup.symm.trans rfl)
  refine ⟨branch, suffix, adaptedCall, ?_⟩
  rw [whole, endEq, i, j, List.append_assoc]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
