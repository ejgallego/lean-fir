import Fir.Wasm.Concrete.ClosureRuntime
import FirTalos.ConcreteRuntime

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
  unfold partialApplyStep at hStep ⊢
  simp only [clearFailure] at hStep ⊢
  by_cases hLen : args.length = fixed
  · simp only [hLen, ↓reduceIte] at hStep ⊢
    cases hDec : decodePhysicalLanes 0 kinds.toList args with
    | error failure =>
        simp only [hDec, trap] at hStep
        cases hStep
    | ok captures =>
        simp only [hDec] at hStep ⊢
        rw [allocateClosure_eq_of_closureTargetId_eq
          st.host.runtime.heap d st.host.closureDispatch st.host.closureDescriptors
          name arity kinds captures.toArray hTarget]
        cases hAlloc : allocateClosure st.host.runtime.heap st.host.closureDispatch
            st.host.closureDescriptors name arity kinds captures.toArray with
        | error failure =>
            simp only [hAlloc, trap] at hStep
            cases hStep
        | ok pair =>
            rcases pair with ⟨heap, word⟩
            simp only [hAlloc] at hStep
            cases hStep
            rfl
  · simp only [hLen, ↓reduceIte, trap] at hStep
    cases hStep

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
