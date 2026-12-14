import FirBlueprint.Targets.UnifiedFragmentFunctions
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem listMapM_getElem?_eq_some
    {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    {index : Nat} {x : α}
    (mapped : xs.mapM f = .ok ys)
    (found : xs[index]? = some x) :
    ∃ y, f x = .ok y ∧ ys[index]? = some y := by
  induction xs generalizing ys index with
  | nil => simp at found
  | cons head tail ih =>
      cases headResult : f head with
      | error err =>
          simp only [List.mapM_cons, headResult, Bind.bind, Except.bind] at mapped
          contradiction
      | ok headVal =>
          cases tailResult : tail.mapM f with
          | error err =>
              simp only [List.mapM_cons, headResult, tailResult, Bind.bind, Except.bind] at mapped
              contradiction
          | ok tailVals =>
              simp only [List.mapM_cons, headResult, tailResult, Bind.bind, Except.bind,
                pure, Except.pure, Except.ok.injEq] at mapped
              subst ys
              cases index with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at found
                  subst x
                  exact ⟨headVal, headResult, rfl⟩
              | succ idx =>
                  simp only [List.getElem?_cons_succ] at found
                  obtain ⟨y, hy, hat⟩ := ih tailResult found
                  exact ⟨y, hy, by simpa using hat⟩

/-- When a supported function package's target function index points to the
adapted row of its symbolic function, whole-module adaptation recovers the exact
`FirTalos.function` equation between `sf` and `spec.targetFunction`. -/
theorem supportedFunction_functionAdapted
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {source : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context source sm sf module hosts)
    (sameRow : spec.targetFunctionIndex = sm.imports.size + spec.sourceFunctionIndex) :
    FirTalos.function sm sf = .ok spec.targetFunction := by
  obtain ⟨funcs, funcsAdapted, layout⟩ :=
    FirTalos.Correctness.adapt_preserves_module_layout spec.adapted
  have importCount : module.wasmModule.imports.length = sm.imports.size :=
    FirTalos.Correctness.adapt_preserves_import_count spec.adapted
  have sourceFoundList : sm.functions.toList[spec.sourceFunctionIndex]? = some sf := by
    simpa using spec.sourceFunctionFound
  obtain ⟨tf, fnAdapted, tfAt⟩ := listMapM_getElem?_eq_some funcsAdapted sourceFoundList
  have targetAt : funcs[spec.sourceFunctionIndex]? = some spec.targetFunction := by
    have hFound := spec.targetFunctionFound
    rw [sameRow, importCount, Nat.add_sub_cancel_left, layout] at hFound
    exact hFound
  have tfEq : tf = spec.targetFunction := Option.some.inj (tfAt.symm.trans targetAt)
  subst tfEq
  exact fnAdapted

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
