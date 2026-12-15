import FirBlueprint.Targets.PapCheckBody
import FirBlueprint.Targets.PapCheckResolve
import FirBlueprint.Targets.PapCheckProject
import FirBlueprint.Targets.PapCheckCount
import FirBlueprint.Targets.PapCheckImports
import FirBlueprint.Targets.PapCheckHosts
import FirBlueprint.Targets.PapCheckLimit
import FirBlueprint.Targets.PapCheckContext
import FirBlueprint.Targets.PapCheckRelocation
import FirBlueprint.Targets.PapCheckShape
import Batteries.Tactic.OpenPrivate

open private validateModuleShapeWithIndex validateLazyCacheInitializers validateFunctionWithIndex
  from Fir.Wasm.Validate
open private pairForM_ok from FirBlueprint.Targets.PairModuleValidation

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

open FirTalos.Concrete (hostFn?)

/-- Both declarations validate against the shortened import index. -/
theorem pairModule_valid (q : Invocation) :
    validateModule (pairModule q) = .ok () := by
  have shape := pairModule_shape q
  unfold validateModuleShape at shape
  simp only [validateModule, shape, pairModule_lazyCacheInitializers_valid, Bind.bind, Except.bind]
  exact pairForM_ok (pairModule_projectRow_valid q) (validatePairRow q)

/-- Reuse the projection and count slots from ordinary lowering. The
declaration index shifts with the number of imports. -/
def filteredBody (q : Invocation) (i : ScheduleIndices q) : Wasm.Program :=
  [.localGet 0, .call i.projPartial, .localSet 2] ++
    i.counts.flatMap (fun id => [Wasm.Instruction.localGet 2, .call id]) ++
    pairDispatchTape i.projMatch0 i.projPartial i.projMatch1 i.projField
      (pairModule q).imports.size ++ [.localSet 3, .localGet 3, .ret]

private theorem slots_unique {α : Type} (f : α → Option Nat)
    {xs : List α} {ys zs : List Nat}
    (h : List.Forall₂ (fun x y => f x = some y) xs ys)
    (k : List.Forall₂ (fun x z => f x = some z) xs zs) : ys = zs := by
  induction h generalizing zs with
  | nil => cases k; rfl
  | cons a _ ih =>
    cases k with
    | cons b tail => exact congrArg₂ List.cons (Option.some.inj (a.symm.trans b)) (ih tail)

/-- Every ordinary index witness yields the exact filtered caller.
In particular the count tape is unchanged. -/
theorem filtered_numeric (q : Invocation) (i : ScheduleIndices q) :
    instructions (pairModule q) (pairRow q.steps) [] (pairRow q.steps).body =
      .ok (filteredBody q i) := by
  have keep : ∀ op ∈ [partialOp `project, .closureMatches `project 2 0,
        .closureMatches `project 2 1, fieldOp `project],
      callIndex? (pairModule q) (.runtime op) = callIndex? q.symbolicModule (.runtime op) :=
    fun op mem => retained_callIndex q ((mem_pairModule_runtimeOperations_iff q op).mpr (.inl mem))
  have partialIdx := (keep (partialOp `project) (by simp)).trans i.hProjPartial
  have disp := instructions_pairDispatch_of_callIndices q
    ((keep (.closureMatches `project 2 0) (by simp)).trans i.hProjMatch0)
    partialIdx ((keep (.closureMatches `project 2 1) (by simp)).trans i.hProjMatch1)
    ((keep (fieldOp `project) (by simp)).trans i.hProjField) (pairModule_callIndex_project q)
  obtain ⟨ids, paired, counts⟩ := pairModule_countCode_adapt q
  have eq : ids = i.counts := slots_unique
    (fun s : Bool × Nat => callIndex? (pairModule q)
      (.runtime (if s.1 then .inc s.2 true else .dec s.2 true none))) paired (retained_counts q i)
  subst ids
  have capture : instructions (pairModule q) (pairRow q.steps) []
      [.localGet u, .call (.runtime (partialOp `project)), .localSet c] =
        .ok [.localGet 0, .call i.projPartial, .localSet 2] := by
    have hu : findFVar? ((pairRow q.steps).params.toList ++ (pairRow q.steps).locals.toList) u =
        some 0 := rfl
    have hc : findFVar? ((pairRow q.steps).params.toList ++ (pairRow q.steps).locals.toList) c =
        some 2 := rfl
    simp only [instructions, instruction, hu, hc, partialIdx, Bind.bind, Except.bind, pure, Except.pure]
  change instructions _ _ _ ([_ , _, _] ++ countCode q.steps ++ pairDispatch ++
    [.localSet r, .localGet r, .ret]) = _
  simp only [instructions_append, capture, counts, disp, instructions_pairRow_eq_entryRow,
    q.return_tail_adapted, Bind.bind, Except.bind, pure, Except.pure]
  rfl

/-- Both lowerings resolve. Retained operations use identical numeric
slots and select the same concrete functions from the two environments. -/
theorem filtered_runtime (q : Invocation) :
    ∃ full small,
      FirTalos.Concrete.resolveHosts q.symbolicModule = .ok full ∧
      FirTalos.Concrete.resolveHosts (pairModule q) = .ok small ∧
      small.hosts.length = 4 + q.steps.eraseDups.length ∧
      ∀ op ∈ (pairModule q).runtimeOperations, ∃ idx,
        callIndex? (pairModule q) (.runtime op) = some idx ∧
        callIndex? q.symbolicModule (.runtime op) = some idx ∧
        small.env.funcs[idx]? = full.env.funcs[idx]? ∧
        small.env.funcs[idx]? = hostFn? op := by
  obtain ⟨full, hf, _⟩ := q.resolved_schedule q.schedule_valid
  obtain ⟨small, hs, _⟩ := pairModule_resolved q (pairModule_valid q)
  refine ⟨full, small, hf, hs, (pairModule_resolved_keys_iff q hs).2.1, ?_⟩
  intro op mem
  obtain ⟨idx, _, _, found, _⟩ := pairModule_runtimeOp_callIndex q mem
  have orig := (retained_callIndex q mem).symm.trans found
  have correct := resolveHosts_env_funcs_at_callIndex hs found
  exact ⟨idx, found, orig, correct.trans (resolveHosts_env_funcs_at_callIndex hf orig).symm, correct⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
