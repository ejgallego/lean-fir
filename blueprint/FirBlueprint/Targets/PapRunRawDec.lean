import Fir.Wasm.Concrete.ClosureRuntime
import FirTalos.ConcreteRuntime

/-! Preservation of closure-capture reads across a nonterminal concrete
`decrementStep` (`n < h.refCount.toNat`, `h.persistent = false`). Each
decrement iteration updates only the 32-byte common header at `addr`, framing
all bytes outside `[addr.value, addr.value + headerBytes)` and therefore
preserving `LinearMemory.readClosureCapture (closureCaptureAddress addr.value _) _`. -/

open Fir.Wasm
open Fir.Wasm.Concrete
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem nonterminal_decrementReferenceOnce_spec
    {state result : MemoryState} {addr : Word32} {h : Header}
    {check : Bool} {descriptors : ClosureDescriptorTable}
    (hRead : state.readLiveHeader addr = .ok h)
    (hPersist : h.persistent = false)
    (hOneLt : 1 < h.refCount.toNat)
    (hDec : decrementReferenceOnce state addr check descriptors = .ok result) :
    result.readLiveHeader addr =
      .ok { h with refCount := UInt32.ofNat (h.refCount.toNat - 1) } ∧
    result.memory.size = state.memory.size ∧
    ∀ other, other < addr.value ∨ addr.value + headerBytes ≤ other →
      result.memory.readByte other = state.memory.readByte other := by
  obtain ⟨hClass, _, hLive, hMin, hAlign, hExtent⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts state addr h hRead
  have hInBounds : addr.value + headerBytes ≤ state.memory.size := by omega
  have hNotPromoted : h.isPromotedTag = false := by
    simp [Header.isPromotedTag, hPersist]
  have hNeZero : (h.refCount == 0) = false := by
    cases hEq : (h.refCount == 0) with
    | false => rfl
    | true =>
        have hZero : h.refCount = 0 := eq_of_beq hEq
        rw [hZero] at hOneLt
        simp at hOneLt
  let h' : Header := { h with refCount := UInt32.ofNat (h.refCount.toNat - 1) }
  simp only [decrementReferenceOnce, decrementReferenceOnceFuel, hClass, hRead,
    liftMemory, Bind.bind, Except.bind, hNotPromoted, hPersist, hNeZero,
    Bool.false_eq_true, hOneLt, ↓reduceIte] at hDec
  have hWriteLive : writeLiveHeader state addr h' = .ok result := by
    simpa [h', hPersist] using hDec
  unfold writeLiveHeader at hWriteLive
  cases hWrite : h'.write state.memory addr with
  | error err =>
      simp [hWrite, liftMemory, Bind.bind, Except.bind] at hWriteLive
  | ok mem =>
      simp only [hWrite, liftMemory, Bind.bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hWriteLive
      subst result
      have hSize : mem.size = state.memory.size :=
        Header.write_preserves_size state.memory mem addr h' hInBounds hWrite
      have hHeaderRead : Header.read mem addr = .ok h' :=
        Header.read_of_write_eq_ok state.memory mem addr h' hInBounds hWrite
      refine ⟨?_, hSize, ?_⟩
      · unfold MemoryState.readLiveHeader
        simp only [hClass, ↓reduceIte, hHeaderRead, Bind.bind, Except.bind]
        have hLive' : h'.live = true := hLive
        have hMin' : headerBytes ≤ h'.allocationBytes.toNat := hMin
        have hAlign' : h'.allocationBytes.toNat % target.heapAlignment = 0 := hAlign
        have hExtent' : addr.value + h'.allocationBytes.toNat ≤ mem.size := by
          simpa [h', hSize] using hExtent
        simp only [hLive', ↓reduceIte, hMin', hAlign', hExtent',
          decide_true, Bool.and_self, pure, Except.pure]
        rfl
      · intro other hDisj
        exact Header.readByte_of_write_eq_ok_other state.memory mem addr h' other
          hInBounds hWrite hDisj

/-- A successful nonterminal `decrementReference` (`n < h.refCount.toNat`,
`h.persistent = false`) rewrites only the 32-byte common header at `addr`,
decrementing `refCount` by `n` while preserving memory size and every byte
outside `[addr.value, addr.value + headerBytes)`. Note that `addr.classify = .heap`
is implied automatically by `state.readLiveHeader addr = .ok h`. -/
theorem nonterminal_decrementReference_header_and_byteFrame
    {state result : MemoryState} {addr : Word32} {h : Header}
    {n : Nat} {check : Bool} {descriptors : ClosureDescriptorTable}
    (hRead : state.readLiveHeader addr = .ok h)
    (hPersist : h.persistent = false)
    (hLt : n < h.refCount.toNat)
    (hDec : decrementReference state addr n check descriptors = .ok result) :
    result.readLiveHeader addr =
      .ok { h with refCount := UInt32.ofNat (h.refCount.toNat - n) } ∧
    result.memory.size = state.memory.size ∧
    ∀ other, other < addr.value ∨ addr.value + headerBytes ≤ other →
      result.memory.readByte other = state.memory.readByte other := by
  induction n generalizing state h with
  | zero =>
      simp only [decrementReference, List.replicate_zero, List.foldlM_nil,
        pure, Except.pure, Except.ok.injEq] at hDec
      subst result
      have hRefEq : UInt32.ofNat (h.refCount.toNat - 0) = h.refCount := by
        apply UInt32.toNat_inj.mp
        simp only [Nat.sub_zero, UInt32.toNat_ofNat',
          Nat.mod_eq_of_lt h.refCount.toNat_lt]
      refine ⟨?_, rfl, fun _ _ => rfl⟩
      simpa [hRefEq] using hRead
  | succ k ih =>
      simp only [decrementReference, List.replicate_succ, List.foldlM_cons,
        Bind.bind, Except.bind] at hDec
      cases hStep : decrementReferenceOnce state addr check descriptors with
      | error err =>
          rw [hStep] at hDec
          contradiction
      | ok mid =>
          rw [hStep] at hDec
          have hOneLt : 1 < h.refCount.toNat := by omega
          obtain ⟨hMidRead, hMidSize, hMidFrame⟩ :=
            nonterminal_decrementReferenceOnce_spec hRead hPersist hOneLt hStep
          let h1 : Header :=
            { h with refCount := UInt32.ofNat (h.refCount.toNat - 1) }
          have h1Ref : h1.refCount.toNat = h.refCount.toNat - 1 := by
            have hBound : h.refCount.toNat - 1 < 4294967296 := by
              have hRefLt := h.refCount.toNat_lt
              omega
            simp only [h1, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hBound]
          have h1Lt : k < h1.refCount.toNat := by omega
          obtain ⟨hResRead, hResSize, hResFrame⟩ :=
            ih hMidRead hPersist h1Lt hDec
          have hSubEq : h1.refCount.toNat - k = h.refCount.toNat - (k + 1) := by
            omega
          refine ⟨?_, hResSize.trans hMidSize, ?_⟩
          · rw [hSubEq] at hResRead
            exact hResRead
          · intro other hDisj
            exact (hResFrame other hDisj).trans (hMidFrame other hDisj)

/-- Any successful nonterminal `decrementStep` on `addr` (`n < h.refCount.toNat`,
`h.persistent = false`) leaves every `readClosureCapture` slot of `addr`
unchanged. `addr.classify = .heap` follows automatically from `hRead`. -/
theorem nonterminal_decrementStep_preserves_readClosureCapture
    {n index : Nat} {check : Bool} {objectFields? : Option Nat}
    {kind : AbiKind} {st next : Wasm.Store Host}
    {addr : Word32} {h : Header}
    (hStep : decrementStep n check objectFields? st
      [.i32 (UInt32.ofNat addr.value)] = .Return [] next)
    (hRead : st.host.runtime.heap.readLiveHeader addr = .ok h)
    (hLt : n < h.refCount.toNat)
    (hPersist : h.persistent = false) :
    next.host.runtime.heap.memory.readClosureCapture
        (closureCaptureAddress addr.value index) kind =
      st.host.runtime.heap.memory.readClosureCapture
        (closureCaptureAddress addr.value index) kind := by
  simp only [decrementStep, Word32.ofUInt32_ofNat_value] at hStep
  cases hDec : decrementReference (clearFailure st).host.runtime.heap addr n check
      (clearFailure st).host.closureDescriptors with
  | error err =>
      simp [hDec, trap] at hStep
  | ok heap =>
      simp only [hDec, Wasm.HostResult.Return.injEq] at hStep
      rcases hStep with ⟨_, hNext⟩
      subst next
      simp only [replaceHeap, clearFailure]
      have hDec' :
          decrementReference st.host.runtime.heap addr n check
            st.host.closureDescriptors = .ok heap := hDec
      obtain ⟨_, _, hByteFrame⟩ :=
        nonterminal_decrementReference_header_and_byteFrame hRead hPersist hLt hDec'
      apply LinearMemory.readClosureCapture_of_byteFrame
      intro offset _
      exact hByteFrame (closureCaptureAddress addr.value index + offset)
        (.inr (by simp [closureCaptureAddress]; omega))


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
