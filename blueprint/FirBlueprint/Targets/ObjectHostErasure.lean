import FirBlueprint.Targets.ObjectModuleShape
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)


private theorem resolveHosts_eq_of_valid_imports
    {m₁ m₂ : Fir.Wasm.Module}
    (hValid₁ : validateModule m₁ = .ok ())
    (hValid₂ : validateModule m₂ = .ok ())
    (hImports : m₁.imports = m₂.imports) :
    resolveHosts m₁ = resolveHosts m₂ := by
  simp only [resolveHosts, hValid₁, hValid₂, hImports]

private theorem operations_eq_of_taggedBinder {s t : Shape}
    (hBinder : s.taggedBinder = t.taggedBinder) :
    s.operations = t.operations := by
  simp only [operations, hBinder]

private theorem symbolic_imports_eq_of_taggedBinder {s t : Shape}
    (hBinder : s.taggedBinder = t.taggedBinder) :
    s.symbolic.imports = t.symbolic.imports := by
  simp only [symbolic, operations_eq_of_taggedBinder hBinder]

/-- Host resolution depends on a validated `Shape.symbolic` module only through
its `imports`, which in turn depend only on `s.taggedBinder`. -/
theorem resolveHosts_eq_of_taggedBinder
    (s t : Shape)
    (hValidS : validateModule s.symbolic = .ok ())
    (hValidT : validateModule t.symbolic = .ok ())
    (hBinder : s.taggedBinder = t.taggedBinder) :
    resolveHosts s.symbolic = resolveHosts t.symbolic :=
  resolveHosts_eq_of_valid_imports hValidS hValidT
    (symbolic_imports_eq_of_taggedBinder hBinder)

open private closureDispatch_eq closureDescriptors_eq from FirBlueprint.Targets.ObjectModuleShape

/-- All four variants install the same closure tables. The ninth import
changes neither the list of callees nor the layout of the captured field. -/
theorem initialStore_eq_shape
    (s t : Shape) (target : Wasm.Module) (provider : ConcreteExternalImpl) :
    initialStore s.symbolic target provider =
      initialStore t.symbolic target provider := by
  have dispatch : s.symbolic.closureDispatch = t.symbolic.closureDispatch :=
    (closureDispatch_eq s).trans (closureDispatch_eq t).symm
  have descriptors : s.symbolic.closureDescriptors = t.symbolic.closureDescriptors :=
    (closureDescriptors_eq s).trans (closureDescriptors_eq t).symm
  have cache : cacheDeclarations s.symbolic = cacheDeclarations t.symbolic := rfl
  simp only [initialStore, initialHost, closureDispatch, closureDescriptors, dispatch,
    descriptors, cache]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
