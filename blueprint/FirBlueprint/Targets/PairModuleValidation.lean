import FirBlueprint.Targets.CoreFragmentAcceptance
import FirTalos.ConcreteRuntimeAlignment
import FirBlueprint.Targets.PairProgram
import Fir.Wasm.Validate
import Batteries.Tactic.OpenPrivate
import Std.Data.HashSet.Lemmas

open Lean Fir.Wasm
open private validateFunctionWithIndex validateLazyCacheInitializers from Fir.Wasm.Validate

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

-- The check index depends on signatures, so both projections use the same
-- lookups. Reduce the calls by their proved lookup equations to keep the
-- validator proof independent of the internal representation of a hash set.
private def pairIndex := (symbolic false).checkIndex

private theorem collected (rows : List Fir.Wasm.Import) (ops : List RuntimeOp)
    (keys : rows.map Import.operation? = ops.map some)
    (init : Std.HashSet RuntimeOp) (op : RuntimeOp) :
    (rows.foldl (fun calls row =>
      match row.operation? with
      | some o => calls.insert o
      | none => calls) init).contains op =
      (init.contains op || ops.contains op) := by
  induction rows generalizing ops init with
  | nil => cases ops <;> simp_all
  | cons row rest ih =>
    cases ops with
    | nil => simp at keys
    | cons o os =>
      simp only [List.map_cons, List.cons.injEq] at keys
      simp only [List.foldl_cons, keys.1, ih os keys.2, Std.HashSet.contains_insert,
        List.contains_cons]
      rw [show (op == o) = (o == op) from BEq.comm]
      simp only [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

private theorem index_calls (op : RuntimeOp) :
    pairIndex.callSignature? (.runtime op) =
      if operations.contains op then some op.signature else none := by
  have indexed : pairIndex.runtimeCalls.contains op = operations.contains op := by
    have keys : (symbolic false).imports.toList.map Import.operation? =
        operations.toList.map some := by cbv
    simp only [pairIndex, Module.checkIndex, ← Array.foldl_toList]
    simpa using! collected _ _ keys (Std.HashSet.emptyWithCapacity (symbolic false).runtimeOperations.size) op
  exact congrArg (fun b => if b then some op.signature else none) indexed

open private FirBlueprint.Targets.CoreFragment.indexDeclarationLookup from FirBlueprint.Targets.CoreFragmentAcceptance

private theorem index_decl (name : Name) :
    pairIndex.callSignature? (.declaration name) = (symbolic false).callSignature? (.declaration name) := by
  exact FirBlueprint.Targets.CoreFragment.indexDeclarationLookup _ _

attribute [local cbv_opaque] pairIndex
attribute [local cbv_eval] index_calls index_decl

set_option maxHeartbeats 450000 in
private theorem entryValid (module : Fir.Wasm.Module) :
    validateFunctionWithIndex pairIndex module (entryRow schedule) = .ok () := by
  cbv

private theorem pairForM_ok {α ε : Type} {f : α → Except ε Unit} {a b : α}
    (ha : f a = .ok ()) (hb : f b = .ok ()) :
    (#[a, b] : Array α).forM f = .ok () := by
  simp [Array.forM, Array.foldlM, Array.foldlM.loop, ha, hb,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem projectValid (index : CheckIndex) (module : Fir.Wasm.Module) (first : Bool) :
    validateFunctionWithIndex index module (projectRow first) = .ok () := by
  cases first <;> cbv

private theorem lazyValid (first : Bool) :
    validateLazyCacheInitializers (symbolic first) = .ok () := by
  cases first <;> cbv

theorem pair_valid (first : Bool) (shape : validateModuleShape (symbolic first) = .ok ()) :
    validateModule (symbolic first) = .ok () := by
  have indexed : (symbolic first).checkIndex = pairIndex := by cases first <;> rfl
  unfold validateModuleShape at shape
  simp only [validateModule, shape, lazyValid first, Bind.bind, Except.bind]
  rw [indexed]
  exact pairForM_ok (projectValid _ _ first) (entryValid _)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
