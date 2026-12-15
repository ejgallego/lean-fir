import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PairModuleFamily
import FirBlueprint.Targets.PairRuntimeMembers
import FirBlueprint.Targets.PapScanImports

/-! Exact prefix and four-operation tail decomposition relating `(pairModule q)` to
`q.symbolicModule` for both `runtimeOperations` and `imports`, for arbitrary
`q : PairProgram.Invocation`. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram PairProgram.Invocation

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open private stepOp dispatchOps collectRuntimeList CollectorAligned
  collectorAligned_collectInstruction_runtime collectRuntimeOps_pair_eq
  from FirBlueprint.Targets.PairRuntimeMembers

open private pairDispatchOps collectRuntimeOps_pairModule_eq
  from FirBlueprint.Targets.PapScanImports

private theorem collectRuntimeList_append
    (xs ys : List RuntimeOp) (state : Array RuntimeOp × Std.HashSet RuntimeOp) :
    collectRuntimeList (xs ++ ys) state =
      collectRuntimeList ys (collectRuntimeList xs state) := by
  simp only [collectRuntimeList, List.foldl_append]

private theorem collectorAligned_collectRuntimeList
    (ops : List RuntimeOp) {state : Array RuntimeOp × Std.HashSet RuntimeOp}
    (hAligned : CollectorAligned state) :
    CollectorAligned (collectRuntimeList ops state) := by
  induction ops generalizing state with
  | nil => exact hAligned
  | cons r rest ih =>
      exact ih (collectorAligned_collectInstruction_runtime hAligned)

private theorem collectInstruction_runtime_of_not_mem
    {state : Array RuntimeOp × Std.HashSet RuntimeOp} {r : RuntimeOp}
    (hAligned : CollectorAligned state) (hFresh : r ∉ state.1) :
    collectInstruction state (.call (.runtime r)) =
      (state.1.push r, state.2.insert r) := by
  unfold collectInstruction
  have hc : state.2.contains r = false := by
    cases h : state.2.contains r with
    | false => rfl
    | true => exact absurd (hAligned r h) hFresh
  simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem collectRuntimeList_fresh
    (ops : List RuntimeOp) {state : Array RuntimeOp × Std.HashSet RuntimeOp}
    (hAligned : CollectorAligned state)
    (hNodup : ops.Nodup)
    (hDisj : ∀ op ∈ ops, op ∉ state.1) :
    (collectRuntimeList ops state).1.toList = state.1.toList ++ ops := by
  induction ops generalizing state with
  | nil => simp [collectRuntimeList]
  | cons r rest ih =>
      rcases List.nodup_cons.mp hNodup with ⟨hrNotRest, hRestNodup⟩
      have hrFresh : r ∉ state.1 := hDisj r List.mem_cons_self
      have hStep : collectInstruction state (.call (.runtime r)) =
          (state.1.push r, state.2.insert r) :=
        collectInstruction_runtime_of_not_mem hAligned hrFresh
      have hAligned' : CollectorAligned (state.1.push r, state.2.insert r) := by
        rw [← hStep]
        exact collectorAligned_collectInstruction_runtime hAligned
      have hDisj' : ∀ op ∈ rest, op ∉ state.1.push r := by
        intro op hop hIn
        rcases Array.mem_push.mp hIn with hOld | rfl
        · exact hDisj op (List.mem_cons_of_mem r hop) hOld
        · exact hrNotRest hop
      change (collectRuntimeList rest (collectInstruction state (.call (.runtime r)))).1.toList = _
      rw [hStep, ih hAligned' hRestNodup hDisj', Array.toList_push, List.append_assoc,
        List.singleton_append]

private theorem mainDispatchOps_nodup :
    ([.closureMatches `main 2 0, partialOp `main,
      .closureMatches `main 2 1, fieldOp `main] : List RuntimeOp).Nodup := by
  simp only [partialOp, fieldOp, List.nodup_cons, List.nodup_nil,
    List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true,
    reduceCtorEq, RuntimeOp.closureMatches.injEq, Nat.zero_ne_one, and_false]

private theorem mainDispatchOp_not_mem_pairModule (q : PairProgram.Invocation) :
    ∀ op ∈ ([.closureMatches `main 2 0, partialOp `main,
      .closureMatches `main 2 1, fieldOp `main] : List RuntimeOp),
      op ∉ (pairModule q).runtimeOperations := by
  have hmp : (`main : Name) ≠ `project := by decide
  intro op hOp hMem
  rcases (mem_pairModule_runtimeOperations_iff q op).mp hMem with hBase | ⟨⟨b, n⟩, _, hStep⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hOp hBase
    rcases hOp with rfl | rfl | rfl | rfl <;>
      rcases hBase with hEq | hEq | hEq | hEq <;>
      simp [partialOp, fieldOp, hmp] at hEq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hOp
    rcases hOp with rfl | rfl | rfl | rfl <;>
      cases b <;> simp [partialOp, fieldOp] at hStep

/-- Exact list-append decomposition of `q.symbolicModule.runtimeOperations`:
filtering out `main` from closure dispatch removes precisely the four trailing
`main` dispatch operations. -/
theorem symbolicModule_runtimeOperations_toList_eq_append (q : PairProgram.Invocation) :
    q.symbolicModule.runtimeOperations.toList =
      (pairModule q).runtimeOperations.toList ++
        [.closureMatches `main 2 0, partialOp `main,
         .closureMatches `main 2 1, fieldOp `main] := by
  let prefixOps : List RuntimeOp :=
    partialOp `project :: (q.steps.map stepOp ++ pairDispatchOps)
  let tailOps : List RuntimeOp :=
    [.closureMatches `main 2 0, partialOp `main,
     .closureMatches `main 2 1, fieldOp `main]
  let initState : Array RuntimeOp × Std.HashSet RuntimeOp :=
    (#[], Std.HashSet.emptyWithCapacity 2)
  let midState := collectRuntimeList prefixOps initState
  have hInit : CollectorAligned initState := by
    intro x hx
    simp [initState, Std.HashSet.contains_emptyWithCapacity] at hx
  have hAligned : CollectorAligned midState :=
    collectorAligned_collectRuntimeList prefixOps hInit
  have hMidEq : midState.1 = (pairModule q).runtimeOperations :=
    (collectRuntimeOps_pairModule_eq q.first q.steps).symm
  have hDisj : ∀ op ∈ tailOps, op ∉ midState.1 := by
    rw [hMidEq]
    exact mainDispatchOp_not_mem_pairModule q
  have hOpsEq :
      partialOp `project :: (q.steps.map stepOp ++ dispatchOps) = prefixOps ++ tailOps := by
    simp only [prefixOps, tailOps, dispatchOps, pairDispatchOps,
      List.cons_append, List.nil_append, List.append_assoc]
  change (collectRuntimeOps #[projectRow q.first, entryRow q.steps]).toList = _
  rw [collectRuntimeOps_pair_eq q.first q.steps, hOpsEq, collectRuntimeList_append]
  change (collectRuntimeList tailOps midState).1.toList = _
  rw [collectRuntimeList_fresh tailOps hAligned mainDispatchOps_nodup hDisj, hMidEq]

/-- The runtime operations of `pairModule q` form an exact prefix of those of
`q.symbolicModule`. -/
theorem pairModule_runtimeOperations_isPrefix (q : PairProgram.Invocation) :
    (pairModule q).runtimeOperations.toList <+: q.symbolicModule.runtimeOperations.toList :=
  ⟨[.closureMatches `main 2 0, partialOp `main,
    .closureMatches `main 2 1, fieldOp `main],
   (symbolicModule_runtimeOperations_toList_eq_append q).symm⟩

/-- Exact list-append decomposition of `q.symbolicModule.imports`:
every import ordinal in `pairModule q` is preserved verbatim, followed by the
four trailing `main` runtime imports numbered from `(pairModule q).runtimeOperations.size`. -/
theorem symbolicModule_imports_toList_eq_append (q : PairProgram.Invocation) :
    q.symbolicModule.imports.toList =
      (pairModule q).imports.toList ++
        [runtimeImport (pairModule q).runtimeOperations.size (.closureMatches `main 2 0),
         runtimeImport ((pairModule q).runtimeOperations.size + 1) (partialOp `main),
         runtimeImport ((pairModule q).runtimeOperations.size + 2) (.closureMatches `main 2 1),
         runtimeImport ((pairModule q).runtimeOperations.size + 3) (fieldOp `main)] := by
  change (q.symbolicModule.runtimeOperations.mapIdx runtimeImport).toList =
    ((pairModule q).runtimeOperations.mapIdx runtimeImport).toList ++ _
  rw [Array.toList_mapIdx, Array.toList_mapIdx,
    symbolicModule_runtimeOperations_toList_eq_append q, List.mapIdx_append]
  simp only [Array.length_toList, List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add]
  rw [Nat.add_comm 1,
    show 1 + 1 + (pairModule q).runtimeOperations.size =
      (pairModule q).runtimeOperations.size + 2 by omega,
    show 1 + 1 + 1 + (pairModule q).runtimeOperations.size =
      (pairModule q).runtimeOperations.size + 3 by omega]

/-- The imports of `pairModule q` form an exact prefix of those of `q.symbolicModule`. -/
theorem pairModule_imports_isPrefix (q : PairProgram.Invocation) :
    (pairModule q).imports.toList <+: q.symbolicModule.imports.toList :=
  ⟨[runtimeImport (pairModule q).runtimeOperations.size (.closureMatches `main 2 0),
    runtimeImport ((pairModule q).runtimeOperations.size + 1) (partialOp `main),
    runtimeImport ((pairModule q).runtimeOperations.size + 2) (.closureMatches `main 2 1),
    runtimeImport ((pairModule q).runtimeOperations.size + 3) (fieldOp `main)],
   (symbolicModule_imports_toList_eq_append q).symm⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
