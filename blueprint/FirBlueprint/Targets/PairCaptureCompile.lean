import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairCallerLowering
import FirBlueprint.Targets.PairKinds
import FirTalos.Correctness.Semantics

/-!
Context-parametric capture compilation and `compiledPap_dispatch` side
conditions for `PairProgram.Invocation`. Every theorem holds for an arbitrary
`Fir.Wasm.Context` whose `program` and `localKinds` match `q.source` and
`functionBindings (entryRow q.steps)`, without constraining `joins`,
`cachedDeclarations`, or `closureCandidates?`.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open private target_parameters from FirBlueprint.Targets.PairCallerLowering

private theorem compileArg_u
    (q : Invocation) {ctx : Fir.Wasm.Context}
    (hLocals : ctx.localKinds = functionBindings (entryRow q.steps)) :
    compileArg ctx (.fvar u) = .ok ([.localGet u], .tobject) := by
  unfold compileArg
  rw [hLocals]
  rfl

private theorem capture_compilePartialArguments
    (q : Invocation) {ctx : Fir.Wasm.Context}
    (hProgram : ctx.program = q.source)
    (hLocals : ctx.localKinds = functionBindings (entryRow q.steps)) :
    compilePartialArguments ctx (project q.first) #[.fvar u] =
      .ok ([.localGet u], #[.tobject]) := by
  have hParams :
      checkedDeclarationParameterKinds ctx.program (project q.first) =
        .ok #[.tobject, .tobject] := by
    rw [hProgram]
    exact target_parameters q.first q.steps
  have hArg := compileArg_u q hLocals
  have hPart :
      compilePartialArgument ctx (param x ty) .tobject (.fvar u) =
        .ok ([.localGet u], .tobject) := by
    unfold compilePartialArgument compileDeclarationArgument
    simp only [hArg, Bind.bind, Except.bind]
    rfl
  have hZip :
      (((project q.first).params.extract 0 (#[.fvar u] : Array (LCNF.Arg .impure)).size).zip
          (#[.fvar u] : Array (LCNF.Arg .impure))).zip
        ((#[.tobject, .tobject] : Array AbiKind).extract 0
          (#[.fvar u] : Array (LCNF.Arg .impure)).size) =
        #[((param x ty, LCNF.Arg.fvar u), .tobject)] := by
    simp [project, decl]
  unfold compilePartialArguments
  rw [hParams]
  simp only [Bind.bind, Except.bind, hZip]
  rw [← Array.foldlM_toList]
  simp only [List.foldlM_cons, List.foldlM_nil, hPart, Bind.bind, Except.bind, pure, Except.pure]
  rfl

/-- Compiling `capture` in any context matching `q.source` and
`functionBindings (entryRow q.steps)` emits the exact partial-application
sequence, independently of `joins`, `cachedDeclarations`, and
`closureCandidates?`. -/
theorem capture_compileLetValue
    (q : Invocation) {ctx : Fir.Wasm.Context}
    (hProgram : ctx.program = q.source)
    (hLocals : ctx.localKinds = functionBindings (entryRow q.steps)) :
    compileLetValue ctx capture =
      .ok [.localGet u, .call (.runtime (partialOp `project))] := by
  have hProd : capture.value = .pap `project #[.fvar u] := rfl
  have hFound : ctx.program.findDecl? `project = some (project q.first) := by
    rw [hProgram]
    rfl
  have hKind : letValueKind capture = .ok .tobject := rfl
  have hOperands := capture_compilePartialArguments q hProgram hLocals
  unfold compileLetValue
  simp only [hKind, hProd, hFound, hOperands, Bind.bind, Except.bind]
  rfl

/-- The destination local `c` of `capture` resolves to `(.localGet c, .tobject)`
in any context with `ctx.localKinds = functionBindings (entryRow q.steps)`. -/
theorem capture_result_local
    (q : Invocation) {ctx : Fir.Wasm.Context}
    (hLocals : ctx.localKinds = functionBindings (entryRow q.steps)) :
    getLocal ctx c = .ok (.localGet c, .tobject) := by
  unfold getLocal
  rw [hLocals]
  rfl

/-- Compiling the fixed capture argument `#[.fvar u]` yields
`([.localGet u], #[.tobject])` in any context with
`ctx.localKinds = functionBindings (entryRow q.steps)`. -/
theorem capture_compileArgs
    (q : Invocation) {ctx : Fir.Wasm.Context}
    (hLocals : ctx.localKinds = functionBindings (entryRow q.steps)) :
    compileArgs ctx #[.fvar u] = .ok ([.localGet u], #[.tobject]) := by
  have hArg := compileArg_u q hLocals
  unfold compileArgs
  rw [← Array.foldlM_toList]
  simp only [List.foldlM_cons, List.foldlM_nil, hArg, Bind.bind, Except.bind, pure, Except.pure]
  rfl

/-- Evaluating the fixed capture argument `#[.fvar u]` in `q.parameters`
produces `#[q.left]`. -/
theorem capture_evalArgs (q : Invocation) :
    evalArgs q.parameters #[.fvar u] = .ok #[q.left] := by
  unfold evalArgs
  rw [Array.mapM_eq_mapM_toList]
  simp [evalArg, Invocation.parameters, Fir.LeanIR.Impure.bind, lookup, u, p,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Target regularity side condition of `compiledPap_dispatch` for `project q.first`
and fixed argument row `#[.fvar u]`. -/
theorem capture_regular (q : Invocation) :
    ∀ p ∈ (project q.first).params.extract 0 (#[.fvar u] : Array (LCNF.Arg .impure)).size,
      ∃ k, checkedAbiKind? p.type = .ok (some k) := by
  intro p hp
  have hExtract :
      (project q.first).params.extract 0 (#[.fvar u] : Array (LCNF.Arg .impure)).size =
        #[param x ty] := rfl
  rw [hExtract] at hp
  have hpEq : p = param x ty := by simpa using hp
  subst hpEq
  exact ⟨.tobject, by simp [param, ty, checkedAbiKind?, abiKind?_tobject, pure, Except.pure]⟩

/-- Target `refines` side condition of `compiledPap_dispatch` with captured fields
`#[.tobject]`, derived via `PairKinds.project_declarationParameterKinds?`. -/
theorem capture_refines
    (q : Invocation) {ctx : Fir.Wasm.Context}
    (hProgram : ctx.program = q.source) :
    ∀ params, declarationParameterKinds? ctx.program (project q.first) = some params →
      kindsRefine #[.tobject] (params.extract 0 (#[.tobject] : Array AbiKind).size) = true := by
  intro params hParams
  rw [hProgram] at hParams
  have hProj := project_declarationParameterKinds? q.first q.steps
  change declarationParameterKinds? (program q.first q.steps) (project q.first) = some params at hParams
  rw [hProj] at hParams
  cases Option.some.inj hParams
  simp [kindsRefine, AbiKind.refines]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
