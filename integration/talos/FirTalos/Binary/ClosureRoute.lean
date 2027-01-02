module

public import FirTalos.Binary.HostedClosureStart
public import FirTalos.Binary.RoutedValidate
import all FirTalos.Binary.HostedClosureStart

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Fir.Wasm Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (routeOne)
open private validateModule_facts has_fragment_of_collectRuntimeOps
  from FirTalos.Binary.HostedClosureStart

private theorem routeList_preserves_runtimeOperations
    (names : List Lean.Name) (module out : Fir.Wasm.Module)
    (routed : names.foldlM routeOne module = .ok out) :
    out.runtimeOperations = module.runtimeOperations := by
  induction names generalizing module out with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at routed
      subst out
      rfl
  | cons name rest ih =>
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at routed
      cases hStep : routeOne module name with
      | error error => rw [hStep] at routed; cases routed
      | ok next =>
          have hRest : rest.foldlM routeOne next = .ok out := by
            simpa [hStep, pure, Except.pure, Bind.bind, Except.bind] using routed
          have hStepOps := routeOne_preserves_runtimeOperations module name next hStep
          exact (ih next out hRest).trans hStepOps

/-- Cached export routing preserves live closure operations and a function
body witness for each operation already present in a validated input. -/
theorem closure_route_op
    {m routed : Fir.Wasm.Module} {exports : Array Lean.Name} {op : RuntimeOp}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hOp : op ∈ m.runtimeOperations)
    (hNotCache : ∀ n k, op ≠ .cacheSet n k)
    (hRoute : Fir.Wasm.Emit.CachedExport.route m exports = .ok routed) :
    op ∈ routed.runtimeOperations ∧
      ∃ f ∈ routed.functions, Fir.Compiler.Coverage.Fragment [.call (.runtime op)] f.body := by
  have hOpsEq : routed.runtimeOperations = m.runtimeOperations := by
    change exports.foldlM routeOne m = .ok routed at hRoute
    rw [← Array.foldlM_toList] at hRoute
    exact routeList_preserves_runtimeOperations exports.toList m routed hRoute
  have hRoutedValid : Fir.Wasm.validateModule routed = .ok () :=
    FirTalos.RoutedOps.validate_route hValid hRoute
  have hRoutedOp : op ∈ routed.runtimeOperations := hOpsEq ▸ hOp
  have hCollect : op ∈ Fir.Wasm.collectRuntimeOps routed.functions := by
    rcases (validateModule_facts hRoutedValid).2.2.2 op hRoutedOp with hCol | hDC
    · exact hCol
    · cases op with
      | cacheSet n k => exact absurd rfl (hNotCache n k)
      | _ => simp [Fir.Wasm.isDeclaredInitializerCacheSet] at hDC
  exact ⟨hRoutedOp, has_fragment_of_collectRuntimeOps hCollect⟩

end FirTalos.Linking
