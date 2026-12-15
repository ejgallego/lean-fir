import FirBlueprint.Targets.PapScanDispatch
import FirBlueprint.Targets.PapTargetPair
import FirBlueprint.Targets.PairCallerLowering
import FirBlueprint.Targets.PairScheduleCode
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.InterpreterExamples

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation
open private target_parameters from FirBlueprint.Targets.PairCallerLowering

private def pairFilteredContext (q : PairProgram.Invocation) : Fir.Wasm.Context :=
  { program := q.source
    localKinds := [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)]
    cachedDeclarations := #[]
    closureCandidates? := some #[project q.first] }

private theorem pairFiltered_capture_compiled (q : PairProgram.Invocation) :
    compileLetValue (pairFilteredContext q) capture =
      .ok [.localGet u, .call (.runtime (partialOp `project))] := by
  have params := target_parameters q.first q.steps
  have operands :
      compilePartialArguments (pairFilteredContext q) (project q.first) #[.fvar u] =
        .ok ([.localGet u], #[.tobject]) := by
    unfold compilePartialArguments
    rw [show (pairFilteredContext q).program = program q.first q.steps from rfl, params]
    cbv
  have prod : capture.value = .pap `project #[.fvar u] := rfl
  have found : (pairFilteredContext q).program.findDecl? `project = some (project q.first) := rfl
  have kind : letValueKind capture = .ok .tobject := rfl
  unfold compileLetValue
  simp only [kind, prod, found, operands, Bind.bind, Except.bind]
  rfl

private theorem pairFiltered_body_compiled (q : PairProgram.Invocation) :
    compileCode (pairFilteredContext q) (body q.steps) = .ok (pairRow q.steps).body := by
  have returned : getLocal (pairFilteredContext q) r = .ok (.localGet r, .tobject) := rfl
  have applied := compileCode_let (compileLetValue_applyPair_eq_pairDispatch q (pairFilteredContext q) rfl rfl rfl)
    (compileCode_return returned)
  have tail := compileCode_rcPrefix (pairFilteredContext q) q.steps _ _ rfl applied
  have whole := compileCode_let (pairFiltered_capture_compiled q) tail
  have hCap : capture.fvarId = c := rfl
  have hApp : applyPair.fvarId = r := rfl
  simpa only [pairRow, body, hCap, hApp, List.append_assoc, List.cons_append, List.nil_append]
    using whole

/-- Lowering the `PairProgram` caller with closure dispatch restricted to
`#[project q.first]` produces `pairRow q.steps`. -/
theorem pair_entry_lowered_filtered (q : PairProgram.Invocation) :
    lowerDeclWithClosureCandidates q.source #[] (some #[project q.first]) (entry q.steps) =
      .ok (some (pairRow q.steps)) := by
  have added := entry_addDeclarationParams q.first q.steps
  have code : (entry q.steps).value = .code (body q.steps) := rfl
  have compiled := pairFiltered_body_compiled q
  have locals : (entryRow q.steps).locals.toList = [(c, AbiKind.tobject), (r, .tobject)] := rfl
  have ctxEq :
      ({ program := q.source
         cachedDeclarations := #[]
         localKinds := [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)]
         closureCandidates? := some #[project q.first] } : Fir.Wasm.Context) =
        pairFilteredContext q := rfl
  unfold lowerDeclWithClosureCandidates
  rw [code]
  simp only [Invocation.source, added, collectLocals_body, refineNamedCallLocalKinds_body,
    Bind.bind, Except.bind]
  simp only [locals, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append,
    show ({ program := program q.first q.steps
            cachedDeclarations := #[]
            localKinds := [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)]
            closureCandidates? := some #[project q.first] } : Fir.Wasm.Context) =
      pairFilteredContext q from ctxEq,
    compiled, entry_effective_result, pure, Except.pure]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
