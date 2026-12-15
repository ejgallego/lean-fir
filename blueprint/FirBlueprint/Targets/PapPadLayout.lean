import FirBlueprint.Targets.PapFuelCost
import FirBlueprint.Targets.PapLiftEquivalence

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation ObjectBoundary.Shape

/-- The caller precedes all the projections, including the only target
of a partial application. The filtered runtime imports stay fixed. -/
def paddedModule (q : Invocation) (extras : List (Name × Bool)) : Fir.Wasm.Module :=
  let fs := (pairRow q.steps :: (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++
    [projectRow q.first])).toArray
  { pairModule q with functions := fs, exports := fs.map (·.name) }

/-- The first internal function is the caller. Its call to the final
projection skips the caller itself and all intervening functions. -/
def paddedBody (q : Invocation) (i : ScheduleIndices q) (n : Nat) : Wasm.Program :=
  [.localGet 0, .call i.projPartial, .localSet 2] ++
    i.counts.flatMap (fun id => [Wasm.Instruction.localGet 2, .call id]) ++
    pairDispatchTape i.projMatch0 i.projPartial i.projMatch1 i.projField
      ((pairModule q).imports.size + (n + 1)) ++ [.localSet 3, .localGet 3, .ret]

/-- Every intervening declaration and the final target have this shape.
The selector alone determines which local is returned. -/
def paddedProjection (first : Bool) : Wasm.Function :=
  { params := [.i32, .i32], locals := [], results := [.i32]
    body := [.localGet (if first then 0 else 1), .ret] }

/-- Predict the adapted function order and the actual compiler's export
lookup, so an input need not carry any precomputed export indices. -/
def paddedPhysical (q : Invocation) (i : ScheduleIndices q)
    (extras : List (Name × Bool)) : Wasm.Module :=
  let sym := paddedModule q extras
  { funcs := { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32]
               body := paddedBody q i extras.length } ::
      (extras.map (fun e => paddedProjection e.2) ++ [paddedProjection q.first])
    imports := sym.imports.toList.map FirTalos.importDecl
    exports := sym.exports.toList.filterMap fun name =>
      (sym.functions.findIdx? (·.name == name)).map fun index =>
        { name := name.toString, funcIdx := sym.imports.size + index }
    memory := none
    memoryExports := []
    globals := [] }

/-- An actual run of the original filtered caller supplies a matching
trace after changing only the list of function identifiers. This step
does not yet use the relocated call instruction. -/
theorem projection_with_ids (q : Invocation) (i : ScheduleIndices q)
    {hosts : ResolvedHosts} (resolved : resolveHosts (pairModule q) = .ok hosts)
    (provider : ConcreteExternalImpl) (share : Bool) (ids : List Nat) :
    let start := initialStore (pairModule q) (filteredPhysical q (filteredBody q i)) provider
    ∃ (heap : MemoryState) (x y : Word32) (final : Wasm.Store Host),
      let a := physicalOfLane (.word32 x)
      let b := physicalOfLane (.word32 y)
      let out := if q.first then a else b
      let ready := replaceHeap start heap
      prepareTags start.host.runtime.heap share q.a q.b = .ok (heap, x, y) ∧
      (∀ tail, RefinedReturnPost q.consumed q.answer .tobject tail
        { final with functionIds := ids } (out :: tail)) ∧
      ProjectionTrace (filteredPhysical q (filteredBody q i)) hosts.env i.counts
        { ready with functionIds := ids } { final with functionIds := ids } a ∧
      ∀ tail fuel, Wasm.run fuel (filteredPhysical q (filteredBody q i))
        ((pairModule q).imports.size + 1) ready (b :: a :: tail) hosts.env =
        if fuel < 4 then .OutOfFuel else .Success (out :: tail) final := by
  intro start
  obtain ⟨heap, x, y, w, prep, _, _, _, _, state, _, _, dispatch, desc,
    _, _, _, _, _, _, left, right, _⟩ :=
    filteredPhysical_prepareTags q (filteredBody q i) provider share
  obtain ⟨_, final, _, _, _, _, _, _, _, _, post, trace, run⟩ :=
    filtered_run_ready q i resolved state dispatch desc left right
  have lifted := ProjectionTrace.extend q i resolved trace #[] ids (by
    rw [dispatch]
    exact ⟨0, by simp [closureTargetId, ClosureDispatchTable.resolve?, uint32Field]⟩)
  have last : final.host.closureDispatch = #[`project] := by
    obtain ⟨addr, live, counted, _, _, same, _, hit, _⟩ := trace
    rw [← dispatch, ← same]
    obtain ⟨_, _, _, _, _, h⟩ := closureMatchesStep_return_inv hit
    rcases h with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  refine ⟨heap, x, y, final, prep, post, ?_, run⟩
  dsimp only at lifted
  rw [dispatch, Array.append_empty] at lifted
  have finalEq : relocateStore #[`project] ids final = { final with functionIds := ids } := by
    rw [← last]
    rfl
  rw [finalEq] at lifted
  have startEq : relocateStore #[`project] ids (replaceHeap start heap) =
      { replaceHeap start heap with functionIds := ids } := by
    rw [← dispatch]
    rfl
  rw [← startEq]
  exact lifted

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
