import FirTalos.ConcreteRuntime

/-! Independence of `closureProjStep` from `closureDispatch` and all host fields
other than `closureApplication?`. -/

open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Any successful `closureProjStep` only clears `failure?` on the store and
transfers identically to any store carrying the same `closureApplication?`. -/
theorem closureProjStep_return_eq_clearFailure_and_transfer
    (name : Lean.Name) (arity fixed index : Nat) (kind : AbiKind)
    {st st' : Wasm.Store Host} {args res : List Wasm.Value}
    {next : Wasm.Store Host}
    (appEq : st'.host.closureApplication? = st.host.closureApplication?)
    (step : closureProjStep name arity fixed index kind st args = .Return res next) :
    next = clearFailure st ∧
      closureProjStep name arity fixed index kind st' args =
        .Return res (clearFailure st') := by
  cases args with
  | nil =>
      simp [closureProjStep, trap] at step
  | cons v rest =>
      cases rest with
      | cons _ _ =>
          simp [closureProjStep, trap] at step
      | nil =>
          cases v with
          | i32 bits =>
              simp only [closureProjStep] at step ⊢
              have hClear : (clearFailure st').host.closureApplication? =
                  (clearFailure st).host.closureApplication? := appEq
              rw [hClear]
              cases hApp : (clearFailure st).host.closureApplication? with
              | none =>
                  simp [hApp, trap] at step
              | some application =>
                  simp only [hApp] at step ⊢
                  cases hProj : application.project (Word32.ofUInt32 bits)
                      name arity fixed index kind with
                  | error failure =>
                      simp [hProj, trap] at step
                  | ok lane =>
                      simp only [hProj] at step ⊢
                      cases step
                      exact ⟨rfl, rfl⟩
          | _ =>
              simp [closureProjStep, trap] at step

/-- Any trapping `closureProjStep` records the exact host failure on the store
and traps identically on any store carrying the same `closureApplication?`. -/
theorem closureProjStep_trap_transfer_of_closureApplication_eq
    (name : Lean.Name) (arity fixed index : Nat) (kind : AbiKind)
    {st st' : Wasm.Store Host} {args : List Wasm.Value}
    {next : Wasm.Store Host} {msg : String}
    (appEq : st'.host.closureApplication? = st.host.closureApplication?)
    (step : closureProjStep name arity fixed index kind st args = .Trap next msg) :
    ∃ failure : HostFailure,
      next = { st with host := { st.host with failure? := some failure } } ∧
      closureProjStep name arity fixed index kind st' args =
        trap (clearFailure st') failure ∧
      closureProjStep name arity fixed index kind st' args =
        .Trap { st' with host := { st'.host with failure? := some failure } } msg := by
  cases args with
  | nil =>
      simp only [closureProjStep] at step ⊢
      unfold trap at step
      cases step
      exact ⟨.arityMismatch 1 0, rfl, rfl, rfl⟩
  | cons v rest =>
      cases rest with
      | cons w tail =>
          simp only [closureProjStep] at step ⊢
          unfold trap at step
          cases step
          exact ⟨.arityMismatch 1 (List.length (v :: w :: tail)), rfl, rfl, rfl⟩
      | nil =>
          cases v with
          | i32 bits =>
              simp only [closureProjStep] at step ⊢
              have hClear : (clearFailure st').host.closureApplication? =
                  (clearFailure st).host.closureApplication? := appEq
              rw [hClear]
              cases hApp : (clearFailure st).host.closureApplication? with
              | none =>
                  simp only [hApp] at step ⊢
                  unfold trap at step
                  cases step
                  exact ⟨.runtime
                    ((Fir.Wasm.Concrete.ConcreteError.target
                      .closureMetadataMismatch).toTrap), rfl, rfl, rfl⟩
              | some application =>
                  simp only [hApp] at step ⊢
                  cases hProj : application.project (Word32.ofUInt32 bits)
                      name arity fixed index kind with
                  | ok lane =>
                      simp only [hProj] at step
                      cases step
                  | error failure =>
                      simp only [hProj] at step ⊢
                      unfold trap at step
                      cases step
                      exact ⟨.runtime failure.toTrap, rfl, rfl, rfl⟩
          | _ =>
              simp only [closureProjStep] at step ⊢
              unfold trap at step
              cases step
              exact ⟨.laneMismatch 0 .i32, rfl, rfl, rfl⟩

/-- `closureProjStep` return behavior is completely independent of
`closureDispatch`. -/
theorem closureProjStep_return_redispatch
    (name : Lean.Name) (arity fixed index : Nat) (kind : AbiKind)
    (st : Wasm.Store Host) (args : List Wasm.Value)
    {res : List Wasm.Value} {next : Wasm.Store Host}
    (step : closureProjStep name arity fixed index kind st args = .Return res next)
    (d : ClosureDispatchTable) (funcs : List Nat) :
    closureProjStep name arity fixed index kind
        { st with functionIds := funcs, host := { st.host with closureDispatch := d } } args =
      .Return res { next with functionIds := funcs, host := { next.host with closureDispatch := d } } := by
  obtain ⟨hNext, hTransfer⟩ :=
    closureProjStep_return_eq_clearFailure_and_transfer
      name arity fixed index kind
      (st := st)
      (st' := { st with functionIds := funcs, host := { st.host with closureDispatch := d } })
      rfl step
  subst hNext
  exact hTransfer

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
