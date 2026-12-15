import FirBlueprint.Targets.PapLiftDomain
import FirBlueprint.Targets.PapPhysicalInitial
import FirBlueprint.Targets.PairScheduleTables
import FirBlueprint.Targets.WarmPreparation

/-! Exact start-store and `prepareTags` lifting between the ordinary lowered
pair module `(q.symbolicModule, q.physicalModule ordinaryBody)` and the
filtered pair module `(pairModule q, filteredPhysical q filteredBody)`.

The two initial stores agree after adjusting the function ids and the closure dispatch table. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open ObjectBoundary.Shape

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- Exact initial-store identity between the ordinary and filtered pair
modules. Every store field agrees except `functionIds` (which grows by the four
retained `main` import slots) and `host.closureDispatch` (which expands from
`#[`project]` to `#[`project, `main]`). -/
theorem ordinary_initialStore_eq_filtered_updated
    (q : Invocation) (ordinaryBody filteredBody : Wasm.Program)
    (provider : ConcreteExternalImpl) :
    let st := initialStore (pairModule q) (filteredPhysical q filteredBody) provider
    initialStore q.symbolicModule (q.physicalModule ordinaryBody) provider =
      { st with
          functionIds := List.range (q.symbolicModule.imports.size + 2)
          host := { st.host with closureDispatch := #[`project, `main] } } := by
  dsimp only
  have hCacheOrd : cacheDeclarations q.symbolicModule = [] := rfl
  have hCacheFilt : cacheDeclarations (pairModule q) = [] := rfl
  have hOrdDisp : closureDispatch q.symbolicModule = #[`project, `main] :=
    q.symbolicModule_closureDispatch
  have hOrdDesc : closureDescriptors q.symbolicModule = #[#[.tobject]] :=
    q.symbolicModule_closureDescriptors
  have hFiltDesc : closureDescriptors (pairModule q) = #[#[.tobject]] :=
    pairModule_closureDescriptors q
  simp only [initialStore, initialHost, Wasm.Module.initialStore,
    hCacheOrd, hCacheFilt, hOrdDisp, hOrdDesc, hFiltDesc,
    physicalModule, filteredPhysical,
    List.length_map, Array.length_toList, List.length_cons, List.length_nil]

/-- Because `q.symbolicModule` has four more imports than `pairModule q`, the
two initial stores have strictly different `functionIds` (hence updating only
`host.closureDispatch` cannot make the whole `Wasm.Store` equal). -/
theorem ordinary_initialStore_functionIds_ne_filtered
    (q : Invocation) (ordinaryBody filteredBody : Wasm.Program)
    (provider : ConcreteExternalImpl) :
    (initialStore q.symbolicModule (q.physicalModule ordinaryBody) provider).functionIds ≠
      (initialStore (pairModule q) (filteredPhysical q filteredBody) provider).functionIds := by
  intro hEq
  have hLen := congrArg List.length hEq
  have hOrd :
      (initialStore q.symbolicModule (q.physicalModule ordinaryBody) provider).functionIds.length =
        q.symbolicModule.imports.size + 2 := by
    simp only [initialStore, Wasm.Module.initialStore, physicalModule,
      List.length_range, List.length_map, Array.length_toList, List.length_cons, List.length_nil]
  have hFilt :
      (initialStore (pairModule q) (filteredPhysical q filteredBody) provider).functionIds.length =
        (pairModule q).imports.size + 2 := by
    simp only [initialStore, Wasm.Module.initialStore, filteredPhysical, physicalModule,
      List.length_range, List.length_map, Array.length_toList, List.length_cons, List.length_nil]
  have hImports := symbolicModule_imports_size_eq_pairModule_add_four q
  omega


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
