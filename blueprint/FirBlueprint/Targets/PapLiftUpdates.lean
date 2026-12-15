import FirTalos.ConcreteRuntime

/-! Stability of reference-count increment and decrement host steps under
replacing only `host.closureDispatch`. -/

open Fir.Wasm.Concrete FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Replacing only `host.closureDispatch` commutes with any successful
`incrementStep`, since `incrementReference` reads only `host.runtime.heap`. -/
theorem incrementStep_return_closureDispatch
    {amount : Nat} {check : Bool} {st next : Wasm.Store Host}
    {args res : List Wasm.Value} (d : ClosureDispatchTable) (funcs : List Nat)
    (h : incrementStep amount check st args = .Return res next) :
    incrementStep amount check
        { st with functionIds := funcs, host := { st.host with closureDispatch := d } } args =
      .Return res
        { next with functionIds := funcs, host := { next.host with closureDispatch := d } } := by
  unfold incrementStep at h ⊢
  cases args with
  | nil =>
    simp only [trap] at h
    cases h
  | cons v rest =>
    cases rest with
    | cons _ _ =>
      simp only [trap] at h
      cases h
    | nil =>
      cases v with
      | i32 bits =>
        cases hInc :
            incrementReference st.host.runtime.heap (Word32.ofUInt32 bits) amount check with
        | error failure =>
          simp only [clearFailure, hInc, trap] at h
          cases h
        | ok heap =>
          simp only [clearFailure, hInc, Wasm.HostResult.Return.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [clearFailure, hInc, replaceHeap]
      | _ =>
        simp only [trap] at h
        cases h

/-- Replacing only `host.closureDispatch` commutes with any successful
`decrementStep` (including freeing closures), since `decrementReference` reads
`host.runtime.heap` and `host.closureDescriptors`, never `host.closureDispatch`. -/
theorem decrementStep_return_closureDispatch
    {amount : Nat} {check : Bool} {objectFields? : Option Nat}
    {st next : Wasm.Store Host} {args res : List Wasm.Value}
    (d : ClosureDispatchTable) (funcs : List Nat)
    (h : decrementStep amount check objectFields? st args = .Return res next) :
    decrementStep amount check objectFields?
        { st with functionIds := funcs, host := { st.host with closureDispatch := d } } args =
      .Return res
        { next with functionIds := funcs, host := { next.host with closureDispatch := d } } := by
  unfold decrementStep at h ⊢
  cases args with
  | nil =>
    simp only [trap] at h
    cases h
  | cons v rest =>
    cases rest with
    | cons _ _ =>
      simp only [trap] at h
      cases h
    | nil =>
      cases v with
      | i32 bits =>
        cases hDec :
            decrementReference st.host.runtime.heap (Word32.ofUInt32 bits) amount check
              st.host.closureDescriptors with
        | error failure =>
          simp only [clearFailure, hDec, trap] at h
          cases h
        | ok heap =>
          simp only [clearFailure, hDec, Wasm.HostResult.Return.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [clearFailure, hDec, replaceHeap]
      | _ =>
        simp only [trap] at h
        cases h

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
