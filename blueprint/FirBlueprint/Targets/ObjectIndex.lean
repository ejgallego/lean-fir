import FirBlueprint.Targets.ObjectBoundaryReached
import FirBlueprint.Targets.CoreFragmentAcceptance
import Fir.Wasm.Validate
import Batteries.Tactic.OpenPrivate
import Std.Data.HashSet.Lemmas

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram
open private FirBlueprint.Targets.CoreFragment.indexDeclarationLookup from FirBlueprint.Targets.CoreFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem foldl_runtimeCalls_contains (rows : List Fir.Wasm.Import) (ops : List RuntimeOp)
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

private theorem import_operation?_map (s : Shape) :
    s.symbolic.imports.toList.map Import.operation? = s.operations.toList.map some := by
  apply List.ext_getElem
  · simp [symbolic]
  · intro i h1 h2
    simp [symbolic, runtimeImport, Import.operation?]

/-- Runtime-operation lookup through `s.symbolic.checkIndex` agrees with
membership in `s.operations` for every object-boundary shape `s`. -/
theorem checkIndex_callSignature?_runtime (s : Shape) (op : RuntimeOp) :
    s.symbolic.checkIndex.callSignature? (.runtime op) =
      if s.operations.contains op then some op.signature else none := by
  have indexed : s.symbolic.checkIndex.runtimeCalls.contains op = s.operations.contains op := by
    simp only [Module.checkIndex, ← Array.foldl_toList]
    simpa using! foldl_runtimeCalls_contains _ _ (import_operation?_map s)
      (Std.HashSet.emptyWithCapacity s.symbolic.runtimeOperations.size) op
  exact congrArg (fun b => if b then some op.signature else none) indexed

/-- Declaration lookup through `s.symbolic.checkIndex` agrees with
`s.symbolic.callSignature?` for every object-boundary shape `s`. -/
theorem checkIndex_callSignature?_declaration (s : Shape) (name : Name) :
    s.symbolic.checkIndex.callSignature? (.declaration name) =
      s.symbolic.callSignature? (.declaration name) := by
  exact FirBlueprint.Targets.CoreFragment.indexDeclarationLookup s.symbolic name

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
