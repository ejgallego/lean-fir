import FirTalos.ConcreteRuntime

/-! Preservation of bytes outside an object's common header — and in particular
closure capture slots starting at `closureCaptureAddress addr.value index` —
across any successful concrete `incrementStep` host call. -/

open Fir.Wasm
open Fir.Wasm.Concrete
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem writeLiveHeader_preserves_readByte_outside_header
    {state result : MemoryState} {addr : Word32} {header : Header}
    (hInBounds : addr.value + headerBytes ≤ state.memory.size)
    (hWrite : writeLiveHeader state addr header = .ok result)
    {other : Nat}
    (hDisjoint : other < addr.value ∨ addr.value + headerBytes ≤ other) :
    result.memory.readByte other = state.memory.readByte other := by
  unfold writeLiveHeader at hWrite
  cases hMem : header.write state.memory addr with
  | error err =>
      simp [hMem, liftMemory, Bind.bind, Except.bind] at hWrite
  | ok memory =>
      simp only [hMem, liftMemory, Bind.bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hWrite
      subst result
      exact Header.readByte_of_write_eq_ok_other state.memory memory addr header
        other hInBounds hMem hDisjoint

private theorem incrementReference_preserves_readByte_outside_header
    {state result : MemoryState} {addr : Word32} {n : Nat} {check : Bool}
    (hInc : incrementReference state addr n check = .ok result)
    {other : Nat}
    (hDisjoint : other < addr.value ∨ addr.value + headerBytes ≤ other) :
    result.memory.readByte other = state.memory.readByte other := by
  unfold incrementReference at hInc
  cases hClass : addr.classify with
  | immediate =>
      simp only [hClass] at hInc
      cases check with
      | true =>
          simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at hInc
          subst result
          rfl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hInc
          contradiction
  | heap =>
      simp only [hClass, Bind.bind, Except.bind] at hInc
      cases hRead : state.readLiveHeader addr with
      | error err =>
          simp [hRead, liftMemory] at hInc
      | ok header =>
          simp only [hRead, liftMemory] at hInc
          by_cases hPromoted : header.isPromotedTag = true
          · simp only [hPromoted, ↓reduceIte] at hInc
            cases check with
            | true =>
                simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at hInc
                subst result
                rfl
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hInc
                contradiction
          · simp only [hPromoted, Bool.false_eq_true, ↓reduceIte] at hInc
            by_cases hPersistent : header.persistent = true
            · simp only [hPersistent, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hInc
              subst result
              rfl
            · simp only [hPersistent, Bool.false_eq_true, ↓reduceIte] at hInc
              cases hCount : uint32Field "reference count" (header.refCount.toNat + n) with
              | error err =>
                  simp [hCount] at hInc
              | ok refCount =>
                  simp only [hCount] at hInc
                  obtain ⟨_, _, _, hMin, _, hExtent⟩ :=
                    MemoryState.PrefixExtension.readLiveHeader_facts state addr header hRead
                  have hInBounds : addr.value + headerBytes ≤ state.memory.size := by omega
                  exact writeLiveHeader_preserves_readByte_outside_header hInBounds hInc hDisjoint
  | sentinel =>
      simp [hClass] at hInc
  | invalid =>
      simp [hClass] at hInc

/-- Any successful concrete `incrementStep` on `addr` leaves every byte outside
`[addr.value, addr.value + headerBytes)` unchanged, with no extra assumptions
on `addr` or its header. -/
theorem papRunRawInc_readByte_outside_header
    {n : Nat} {check : Bool} {st next : Wasm.Store Host} {addr : Word32}
    (hStep : incrementStep n check st [.i32 (UInt32.ofNat addr.value)] = .Return [] next)
    {other : Nat}
    (hDisjoint : other < addr.value ∨ addr.value + headerBytes ≤ other) :
    next.host.runtime.heap.memory.readByte other =
      st.host.runtime.heap.memory.readByte other := by
  unfold incrementStep at hStep
  dsimp only at hStep
  rw [Word32.ofUInt32_ofNat_value] at hStep
  cases hInc : incrementReference (clearFailure st).host.runtime.heap addr n check with
  | error err =>
      simp [hInc, trap] at hStep
  | ok heap =>
      simp only [hInc, Wasm.HostResult.Return.injEq] at hStep
      rcases hStep with ⟨_, hNext⟩
      subst next
      simpa [replaceHeap, clearFailure] using
        incrementReference_preserves_readByte_outside_header hInc hDisjoint

/-- Any successful concrete `incrementStep` on `addr` preserves every closure
capture slot `closureCaptureAddress addr.value index` at any ABI kind. -/
theorem papRunRawInc_readClosureCapture
    {n : Nat} {check : Bool} {st next : Wasm.Store Host} {addr : Word32}
    (hStep : incrementStep n check st [.i32 (UInt32.ofNat addr.value)] = .Return [] next)
    (index : Nat) (kind : AbiKind) :
    next.host.runtime.heap.memory.readClosureCapture
        (closureCaptureAddress addr.value index) kind =
      st.host.runtime.heap.memory.readClosureCapture
        (closureCaptureAddress addr.value index) kind := by
  apply LinearMemory.readClosureCapture_of_byteFrame
  intro offset _hOffset
  apply papRunRawInc_readByte_outside_header hStep
  right
  simp only [closureCaptureAddress]
  omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
