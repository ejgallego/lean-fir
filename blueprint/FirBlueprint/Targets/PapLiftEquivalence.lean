import FirBlueprint.Targets.PapLiftStart
import FirBlueprint.Targets.PapLiftCompile
import FirBlueprint.Targets.PapLiftTrace
import FirBlueprint.Targets.PapLiftRun
import FirBlueprint.Targets.PapRunReturns

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation ObjectBoundary.Shape

/-- A single pair of compiled modules works for all inputs. The ordinary
caller accepts *any* environment that agrees on the filtered prefix. Its
entire result store is determined by the filtered run and the two tables
whose contents change when adding the four imports. -/
theorem projection_equivalence (first : Bool) (steps : List (Bool × Nat))
    {owners : Nat} (balance : rcBalance 1 steps = some owners) :
    let template : Invocation := ⟨first, steps, 0, 0, owners, balance⟩
    let m := pairModule template
    ∃ (compiled : UnifiedCompilation), ∃ target hosts,
      checkUnifiedCompilation template.source = .ok compiled ∧
      Fir.Wasm.lowerSupportedWithClosureTargets template.source (targets template.source) = .ok m ∧
      FirTalos.adapt m = .ok target ∧ resolveHosts m = .ok hosts ∧
      compiled.symbolic.imports.size = m.imports.size + 4 ∧
      target.wasmModule.findExport "main" = some (m.imports.size + 1) ∧
      compiled.target.wasmModule.findExport "main" = some (m.imports.size + 5) ∧
      (∀ j, j < m.imports.size → compiled.hosts.env.funcs[j]? = hosts.env.funcs[j]?) ∧
      ∀ (a b : UInt64) (provider : ConcreteExternalImpl) (share : Bool),
        let q : Invocation := ⟨first, steps, a, b, owners, balance⟩
        let small := initialStore m target.wasmModule provider
        let full := initialStore compiled.symbolic compiled.target.wasmModule provider
        ∃ (heap : MemoryState) (x y : Word32) (final : Wasm.Store Host),
          let ax := physicalOfLane (.word32 x)
          let bx := physicalOfLane (.word32 y)
          let out := if first then ax else bx
          let larger := relocateStore #[`project, `main]
            (List.range (compiled.symbolic.imports.size + 2)) final
          prepareTags small.host.runtime.heap share a b = .ok (heap, x, y) ∧
          prepareTags full.host.runtime.heap share a b = .ok (heap, x, y) ∧
          (∀ tail, RefinedReturnPost q.consumed q.answer .tobject tail final (out :: tail) ∧
            RefinedReturnPost q.consumed q.answer .tobject tail larger (out :: tail)) ∧
          ∀ tail fuel,
            Wasm.run fuel target.wasmModule (m.imports.size + 1)
              (replaceHeap small heap) (bx :: ax :: tail) hosts.env =
              (if fuel < 4 then .OutOfFuel else .Success (out :: tail) final) ∧
            ∀ env : Wasm.HostEnv Host,
              (∀ j, j < m.imports.size → env.funcs[j]? = hosts.env.funcs[j]?) →
              Wasm.run fuel compiled.target.wasmModule (m.imports.size + 5)
                (replaceHeap full heap) (bx :: ax :: tail) env =
                if fuel < 4 then .OutOfFuel else .Success (out :: tail) larger := by
  intro template m
  obtain ⟨j, target, hosts, lower, adapt, _, found, filtered, _⟩ := filtered_accepted template
  obtain ⟨compiled, checked, sym, phys, resolved⟩ := pap_schedule_checked_compilation template j
  have shift : compiled.symbolic.imports.size = m.imports.size + 4 := by
    rw [sym, symbolicModule_imports_size_eq_pairModule_add_four]
  have agrees : ∀ k, k < m.imports.size → compiled.hosts.env.funcs[k]? = hosts.env.funcs[k]? :=
    fun _ lt => (filteredHosts_env_funcs_getElem?_eq template filtered resolved lt).symm
  refine ⟨compiled, target, hosts, checked, lower, adapt, filtered, shift, found, ?_, agrees, ?_⟩
  · rw [phys, physicalModule_findExport_main, ← sym, shift]
  intro a b provider share q
  obtain ⟨i, target', _, _, adapt', same, _⟩ := filtered_accepted q
  have eq : target = target' := Except.ok.inj (adapt.symm.trans adapt')
  subst target'
  obtain ⟨fullSym, fullPhys, fullHosts⟩ := pap_schedule_compilation_equations q i checked
  rw [same, fullSym, fullPhys]
  intro small full
  have init : full = relocateStore #[`project, `main]
      (List.range (q.symbolicModule.imports.size + 2)) small :=
    ordinary_initialStore_eq_filtered_updated q _ _ provider
  obtain ⟨heap, x, y, w, prep, _, _, _, _, state, _, _, dispatch, desc,
    _, _, _, _, _, _, left, right, _⟩ :=
    filteredPhysical_prepareTags q (filteredBody q i) provider share
  obtain ⟨_, final, _, _, _, _, _, _, _, _, post, trace, run⟩ :=
    filtered_run_ready q i filtered state dispatch desc left right
  have lifted := ProjectionTrace.extend q i filtered trace #[`main]
    (List.range (q.symbolicModule.imports.size + 2)) (by
      rw [dispatch]
      exact ⟨0, by simp [closureTargetId, ClosureDispatchTable.resolve?, uint32Field]⟩)
  dsimp only at lifted
  rw [dispatch] at lifted
  refine ⟨heap, x, y, final, prep, ?_, fun tail => ⟨post tail, post tail⟩,
    fun tail fuel => ⟨run tail fuel, ?_⟩⟩
  · rw [init]
    exact prep
  intro env agree
  have index : m.imports.size + 5 = q.symbolicModule.imports.size + 1 := by
    exact congrArg (· + 1) (symbolicModule_imports_size_eq_pairModule_add_four q).symm
  rw [index, init]
  exact ProjectionTrace.ordinary q i filtered fullHosts lifted env
    (fun k lt => (agree k lt).trans (agrees k lt).symm) _ tail fuel


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
