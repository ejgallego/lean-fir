import FirBlueprint.Targets.ExceptBind
import FirTalos.ConcreteResidualLocalAlignment
import FirTalos.ConcreteReuseCapacityCacheCorrectness
import Batteries.Tactic.OpenPrivate

/-!
# Checked projection results

The compiler inserts each parameter by name. The resulting table has unique
names, so the validator's index agrees with the compiler's list lookup.
An adapted module therefore supplies the compatibility check at a return.
-/

open Lean Lean.Compiler Fir.Wasm FirTalos FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open private declarationParamStep exceptArrayForM_ok_of_mem
  from FirTalos.ConcreteReuseCapacityCacheCorrectness
open private findLocalKind?_eq_some_mem from FirTalos.ConcreteResidualLocalAlignment
open private validateFunctionWithIndex
  from Fir.Wasm.Validate

/-- Even repeated source names give a unique table after compiler insertion. -/
theorem addDeclarationParams_names_nodup {prog : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ps : LocalKinds} (ok : addDeclarationParams prog d = .ok ps) :
    (ps.map (·.1.name)).Nodup := by
  change d.params.foldlM (declarationParamStep prog d) [] = .ok ps at ok
  rw [← Array.foldlM_toList] at ok
  suffices ∀ (xs : List (LCNF.Param .impure)) (acc : LocalKinds),
      (acc.map (·.1.name)).Nodup →
      xs.foldlM (declarationParamStep prog d) acc = .ok ps →
      (ps.map (·.1.name)).Nodup from this _ [] (by simp) ok
  intro xs
  induction xs with
  | nil =>
    intro acc nd h
    cases Except.ok.inj (show Except.ok (ε := CompileError) acc = .ok ps from h)
    exact nd
  | cons x xs ih =>
    intro acc nd h
    rw [List.foldlM_cons] at h
    obtain ⟨next, step, tail⟩ := exceptBindOk h
    unfold declarationParamStep at step
    obtain ⟨kind, _, eq⟩ := exceptBindOk step
    cases Except.ok.inj (show Except.ok (ε := CompileError)
        (insertLocal acc x.fvarId kind) = .ok next from eq)
    exact ih _ (insertLocal_names_nodup acc x.fvarId kind nd) tail

private def indexed (xs : Array (FVarId × AbiKind)) :=
  xs.foldl (init := Std.HashMap.emptyWithCapacity (α := Name) xs.size)
    fun acc pair => acc.insert pair.1.name pair.2

private theorem get_fold {xs : LocalKinds} (acc : Std.HashMap Name AbiKind)
    (id : FVarId) (nd : (xs.map (·.1.name)).Nodup) :
    (xs.foldl (fun acc pair => acc.insert pair.1.name pair.2) acc).get? id.name =
      (findLocalKind? xs id).or (acc.get? id.name) := by
  induction xs generalizing acc with
  | nil => simp [findLocalKind?]
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rw [List.foldl_cons, ih _ nd.2]
    simp only [findLocalKind?, Std.HashMap.get?_insert]
    split
    · rename_i eq
      have none : findLocalKind? xs id = none := by
        cases found : findLocalKind? xs id with
        | none => rfl
        | some k =>
          obtain ⟨y, mem, same⟩ := findLocalKind?_eq_some_mem found
          exact False.elim (nd.1 (List.mem_map.mpr ⟨_, mem, same.trans (eq_of_beq eq).symm⟩))
      simp [none]
    · simp

private theorem checked_ret {ctx : CheckContext} {kind result : AbiKind}
    {id : FVarId} {flow : Flow}
    (slot : ctx.localKind? id = some kind) (out : ctx.function.results = #[result])
    (ok : checkInstructions ctx (some []) [.localGet id, .ret] = .ok flow) :
    kind.leanCompatible result = true := by
  by_contra h
  simp [checkInstructions_cons, checkInstruction, slot, out, stackMatches, h,
    Bind.bind, Except.bind, pure, Except.pure, throw] at ok

/-- A projecting function in an adapted module passed the semantic return check. -/
theorem checked_projection {sm : Fir.Wasm.Module} {m : AdaptedModule}
    {sf : Fir.Wasm.Function} {id : FVarId} {kind result : AbiKind}
    (adapted : FirTalos.adapt sm = .ok m) (mem : sf ∈ sm.functions)
    (out : sf.results = #[result]) (body : sf.body = [.localGet id, .ret])
    (nd : ((sf.params ++ sf.locals).toList.map (·.1.name)).Nodup)
    (found : findLocalKind? (sf.params ++ sf.locals).toList id = some kind) :
    kind.leanCompatible result = true := by
  have valid := LazyCacheGeneratedEnvironment.validated_of_adapt adapted
  unfold validateModule at valid
  obtain ⟨_, _, valid⟩ := exceptBindOk valid
  obtain ⟨_, _, valid⟩ := exceptBindOk valid
  have check := exceptArrayForM_ok_of_mem valid mem
  unfold validateFunctionWithIndex at check
  dsimp only at check
  split at check
  · contradiction
  split at check
  · contradiction
  obtain ⟨_, ran, _⟩ := exceptBindOk check
  rw [body] at ran
  refine checked_ret (kind := kind) ?_ out ran
  change (indexed _).get? id.name = _
  unfold indexed
  rw [← Array.foldl_toList, get_fold _ _ nd, found]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
