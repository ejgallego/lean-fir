import FirBlueprint.Targets.ClosureAllocation

/-! Dispatch-table independence for concrete partial-application closure allocation
(`partialApplyStep`) and prefix stability for `closureTargetId`. -/

open Lean Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- `allocateClosure` reads `dispatch` solely through `closureTargetId`, so any two
dispatch tables assigning the same target id to `name` produce identical results
without restricting arity or capture layout. -/
theorem allocateClosure_eq_of_closureTargetId_eq
    (state : MemoryState) (d₁ d₂ : ClosureDispatchTable)
    (descriptors : ClosureDescriptorTable)
    (name : Name) (arity : Nat)
    (kinds : Array AbiKind) (captures : Array LaneValue)
    (hTarget : closureTargetId d₁ name = closureTargetId d₂ name) :
    allocateClosure state d₁ descriptors name arity kinds captures =
      allocateClosure state d₂ descriptors name arity kinds captures := by
  unfold allocateClosure
  rw [hTarget]

/-- Successful `partialApplyStep` returns commute with replacing the host closure
dispatch table whenever the new table assigns the same `closureTargetId` to `name`.
No arity restriction is required. -/
theorem partialApplyStep_redispatch_return
    (st next : Wasm.Store Host) (d : ClosureDispatchTable) (funcs : List Nat)
    (name : Name) (arity fixed : Nat) (kinds : Array AbiKind) (result : AbiKind)
    (args res : List Wasm.Value)
    (hStep : partialApplyStep name arity fixed kinds result st args = .Return res next)
    (hTarget : closureTargetId d name = closureTargetId st.host.closureDispatch name) :
    partialApplyStep name arity fixed kinds result
        { st with functionIds := funcs, host := { st.host with closureDispatch := d } } args =
      .Return res { next with functionIds := funcs, host := { next.host with closureDispatch := d } } := by
  obtain ⟨caps, heap, addr, len, decoded, alloc, rfl, rfl⟩ := partialApplyStep_return_iff.mp hStep
  apply partialApplyStep_return_iff.mpr
  refine ⟨caps, heap, addr, len, decoded, ?_, rfl, rfl⟩
  exact (allocateClosure_eq_of_closureTargetId_eq _ _ _ _ _ _ _ _ hTarget).trans alloc

private theorem resolve?_append_of_some
    (base extra : ClosureDispatchTable) (name : Name) (idx : Nat)
    (h : base.resolve? name = some idx) :
    (base ++ extra).resolve? name = some idx := by
  unfold ClosureDispatchTable.resolve? at h ⊢
  simp only [Array.findIdx?_append, h]
  rfl

/-- Appending entries to a closure dispatch table preserves any already-resolved
`closureTargetId`. -/
theorem closureTargetId_append_of_ok
    (base extra : ClosureDispatchTable) (name : Name) (targetId : UInt32)
    (hBase : closureTargetId base name = .ok targetId) :
    closureTargetId (base ++ extra) name = .ok targetId := by
  unfold closureTargetId at hBase ⊢
  cases hRes : base.resolve? name with
  | none =>
      simp only [hRes] at hBase
      cases hBase
  | some idx =>
      have hApp : (base ++ extra).resolve? name = some idx :=
        resolve?_append_of_some base extra name idx hRes
      simp only [hRes] at hBase
      simp only [hApp]
      exact hBase

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
