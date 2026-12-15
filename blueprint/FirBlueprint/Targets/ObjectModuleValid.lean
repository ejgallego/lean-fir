import FirBlueprint.Targets.ObjectBoundaryReached
import Fir.Wasm.Validate
import Batteries.Tactic.OpenPrivate

open Lean Fir.Wasm
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram
open private validateFunctionWithIndex validateLazyCacheInitializers from Fir.Wasm.Validate

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem pairForM_ok {α ε : Type} {f : α → Except ε Unit} {a b : α}
    (ha : f a = .ok ()) (hb : f b = .ok ()) :
    (#[a, b] : Array α).forM f = .ok () := by
  simp [Array.forM, Array.foldlM, Array.foldlM.loop, ha, hb,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem targetValid (index : CheckIndex) (module : Fir.Wasm.Module) (s : Shape) :
    validateFunctionWithIndex index module s.targetRow = .ok () := by
  rcases s with ⟨tp, _⟩
  cases tp <;> cbv

/-- The lowered projection function validates for every object-boundary shape. -/
theorem targetRow_valid (s : Shape) :
    validateFunction s.symbolic s.targetRow = .ok () :=
  targetValid s.symbolic.checkIndex s.symbolic s

private theorem lazyValid (s : Shape) :
    validateLazyCacheInitializers s.symbolic = .ok () := by
  simp [validateLazyCacheInitializers, Module.lazyCacheInitializersValid, symbolic,
    listAllUnique, pure, Except.pure]

/-- Whole-module symbolic validation for every object-boundary shape, given
module-shape validation and caller-function validation. -/
theorem module_valid (s : Shape)
    (shape : validateModuleShape s.symbolic = .ok ())
    (caller : validateFunction s.symbolic s.callerRow = .ok ()) :
    validateModule s.symbolic = .ok () := by
  unfold validateModuleShape at shape
  unfold validateFunction at caller
  simp only [validateModule, shape, lazyValid s, Bind.bind, Except.bind]
  exact pairForM_ok (targetValid _ _ s) caller

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
