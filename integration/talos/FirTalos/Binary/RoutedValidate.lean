module

public import FirTalos.Binary.RoutedImports
public import FirTalos.Binary.RoutedFunctions
public import FirTalos.Binary.RoutedShape
import all Fir.Wasm.Validate
import all FirTalos.ExportRoutingRefinementRoute

/-!
# Export routing preserves symbolic validation

For every successful route, a validated module stays valid. The proof
checks the loader and the evaluator separately, retains the indexed import
prefix and permits the order of first use in function bodies to change.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.RoutedOps

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit.CachedExport FirTalos.ExportRoutingRefinement
open Fir.Wasm.Emit.CachedExport (routeOne)
open private one_internal from FirTalos.ExportRoutingRefinementRoute
open private forM_ok_of_all from Fir.Wasm.Validate
open Fir.Wasm (validateModuleShapeWithIndex validateLazyCacheInitializers)

variable {m n : Fir.Wasm.Module}

theorem replace_valid {i : Nat} {s : Slot} (valid : validateModule m = .ok ())
    (init : m.initializers.findIdx? (· == s.name) = some s.slot)
    (found : m.functions.findIdx? (·.name == s.name) = some i)
    (results : m.functions[i]!.results = #[s.kind])
    (has : RuntimeOp.cacheSet s.name s.kind ∈ m.runtimeOperations)
    (ok : routeOne m s.name = .ok (replace m i s)) :
    validateModule (replace m i s) = .ok () := by
  let out := replace m i s
  obtain ⟨shape, lazyCheck⟩ := replace_shape valid (replace_imports valid ok)
  have all : out.functions.forM (validateFunction out) = .ok () :=
    forM_ok_of_all _ _ (replace_functions valid init found results has)
  change (do validateModuleShapeWithIndex out.checkIndex out
             validateLazyCacheInitializers out
             out.functions.forM (validateFunction out)) = .ok ()
  rw [shape, lazyCheck, all]
  rfl

theorem routeOne_valid {name : Name} (valid : validateModule m = .ok ())
    (ok : routeOne m name = .ok n) : validateModule n = .ok () := by
  cases init : m.initializers.findIdx? (· == name) with
  | none =>
    simp [routeOne, init, pure, Except.pure] at ok
    exact ok ▸ valid
  | some slot =>
    cases found : m.functions.findIdx? (·.name == name) with
    | none =>
      simp [routeOne, init, found, pure, Except.pure] at ok
      exact ok ▸ valid
    | some i =>
      obtain ⟨kind, results, has, row⟩ := one_internal init found ok
      have h := row 0 0
      split at h
      · exact h.symm ▸ valid
      · subst n
        exact replace_valid (s := ⟨name, kind, slot, 0, 0⟩) valid init found results has ok

/-- A successful route of any list of requested names preserves the
validator result, including repeated requests and imported constants. -/
theorem validate_route {entries : Array Name} (valid : validateModule m = .ok ())
    (ok : route m entries = .ok n) : validateModule n = .ok () := by
  rw [route, ← Array.foldlM_toList] at ok
  generalize entries.toList = names at ok
  induction names generalizing m with
  | nil => cases ok; exact valid
  | cons name names ih =>
    rw [List.foldlM_cons] at ok
    cases first : routeOne m name with
    | error e => rw [first] at ok; cases ok
    | ok step =>
      rw [first] at ok
      exact ih (routeOne_valid valid first) ok

end FirTalos.RoutedOps
