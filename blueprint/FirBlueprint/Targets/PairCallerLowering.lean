import FirBlueprint.Targets.PairScheduleCode
import FirBlueprint.Targets.PairLocalKinds
import FirBlueprint.Targets.PairResults
import FirBlueprint.Targets.PairDispatch
import FirBlueprint.Targets.PairProgram
import FirBlueprint.Targets.PairKinds
import Batteries.Tactic.OpenPrivate
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.InterpreterExamples

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

open private project_checkedDeclarationParamKind from FirBlueprint.Targets.PairKinds

private theorem target_parameters (first : Bool) (steps : List (Bool × Nat)) :
    checkedDeclarationParameterKinds (program first steps) (project first) =
      .ok #[.tobject, .tobject] := by
  have hx := project_checkedDeclarationParamKind first steps (q := param x ty) rfl
  have hy := project_checkedDeclarationParamKind first steps (q := param y ty) rfl
  have ps : (project first).params = #[param x ty, param y ty] := rfl
  unfold checkedDeclarationParameterKinds
  rw [ps, Array.mapM_eq_mapM_toList]
  simp [hx, hy, Bind.bind, Except.bind, pure, Except.pure]

private def caller (first : Bool) (steps : List (Bool × Nat)) : Fir.Wasm.Context :=
  { program := program first steps
    localKinds := [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)]
    cachedDeclarations := #[] }

private theorem capture_compiled (first : Bool) (steps : List (Bool × Nat))
    (params : checkedDeclarationParameterKinds (program first steps) (project first) =
      .ok #[.tobject, .tobject]) :
    compileLetValue (caller first steps) capture =
      .ok [.localGet u, .call (.runtime (partialOp `project))] := by
  have operands : compilePartialArguments (caller first steps) (project first) #[.fvar u] =
      .ok ([.localGet u], #[.tobject]) := by
    unfold compilePartialArguments
    rw [show (caller first steps).program = program first steps from rfl, params]
    cbv
  have prod : capture.value = .pap `project #[.fvar u] := rfl
  have found : (caller first steps).program.findDecl? `project = some (project first) := rfl
  have kind : letValueKind capture = .ok .tobject := rfl
  unfold compileLetValue
  simp only [kind, prod, found, operands, Bind.bind, Except.bind]
  rfl

private theorem call_compiled (first : Bool) (steps : List (Bool × Nat))
    (chain : compileClosureDispatch (caller first steps) r c .tobject [.localGet p] #[.tobject] =
      dispatch) :
    compileLetValue (caller first steps) applyPair = .ok dispatch := by
  rw [← chain]
  rfl

private theorem body_compiled (first : Bool) (steps : List (Bool × Nat))
    (params : checkedDeclarationParameterKinds (program first steps) (project first) =
      .ok #[.tobject, .tobject])
    (chain : compileClosureDispatch (caller first steps) r c .tobject [.localGet p] #[.tobject] =
      dispatch) :
    compileCode (caller first steps) (body steps) = .ok (entryRow steps).body := by
  have returned : getLocal (caller first steps) r = .ok (.localGet r, .tobject) := rfl
  have applied := compileCode_let (call_compiled first steps chain) (compileCode_return returned)
  have tail := compileCode_rcPrefix (caller first steps) steps _ _ rfl applied
  have whole := compileCode_let (capture_compiled first steps params) tail
  simpa only [entryRow, body, List.append_assoc, List.cons_append, List.nil_append] using! whole

/-- The caller lowers with the same four dispatch branches for either
projection and every finite count schedule. This is a compilation result.
Execution additionally requires ownership to stay live without overflow. -/
theorem pair_entry_lowered_steps (first : Bool) (steps : List (Bool × Nat)) :
    lowerDeclWithClosureCandidates (program first steps) #[] none (entry steps) =
      .ok (some (entryRow steps)) := by
  have added := entry_addDeclarationParams first steps
  have params := target_parameters first steps
  have chain := compileClosureDispatch_eq_dispatch (caller first steps) first steps rfl rfl
    (project_declarationParameterKinds? first steps) (entry_declarationParameterKinds? first steps)
    (project_effective_result first) (entry_effective_result steps)
  have code : (entry steps).value = .code (body steps) := rfl
  unfold lowerDeclWithClosureCandidates
  rw [code]
  simp only [added, collectLocals_body, refineNamedCallLocalKinds_body, Bind.bind, Except.bind]
  have compiled := body_compiled first steps params chain
  have locals : (entryRow steps).locals.toList = [(c, AbiKind.tobject), (r, .tobject)] := rfl
  simp only [locals, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append,
    show ({
      program := program first steps, cachedDeclarations := #[],
      localKinds := [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)],
      closureCandidates? := none} : Fir.Wasm.Context) = caller first steps from rfl,
    compiled, entry_effective_result, pure, Except.pure]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
