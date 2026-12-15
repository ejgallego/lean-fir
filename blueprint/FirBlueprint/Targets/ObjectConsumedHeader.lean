import FirBlueprint.Targets.ObjectPhysicalErasure

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem deadHeader_closureMatchesStep_trap
    {st : Wasm.Store Host} {addr : Word32}
    (hHeap : addr.classify = .heap)
    (hDead : st.host.runtime.heap.readLiveHeader addr = .error (.deadObject addr))
    (fn : Lean.Name) (arity fixed : Nat) :
    closureMatchesStep fn arity fixed st [.i32 (UInt32.ofNat addr.value)] =
      trap (clearFailure st) (.runtime (.source (.address (.deadObject addr)))) := by
  have hClosureHdr :
      readClosureHeader st.host.runtime.heap addr =
        .error (.sourceAddress (.deadObject addr)) := by
    unfold readClosureHeader
    simp [hHeap, hDead, liftMemory, ConcreteError.ofMemory, Bind.bind, Except.bind]
  have hMatches :
      closureMatches st.host.runtime.heap st.host.closureDispatch st.host.closureDescriptors
        addr fn arity fixed = .error (.sourceAddress (.deadObject addr)) := by
    unfold closureMatches readClosureMetadata
    simp [hClosureHdr, Bind.bind, Except.bind]
  unfold closureMatchesStep
  simp only [clearFailure, Word32.ofUInt32_ofNat_value]
  rw [hMatches]
  rfl

/-- The selected closure has been released. Its header records a freed
cell and a second attempt to match the same address traps. -/
theorem consumed_closure_dead
    {provider : ConcreteExternalImpl} {a b : UInt64} {st : Wasm.Store Host}
    {w : RefinementWitness} {reserve : Nat} {addr : Word32}
    (state : ExecutionState provider (pair a b).consumed st w reserve)
    (mapped : w.locations.lookup? 0 = some addr) :
    DeadCellRel st.host.runtime.heap addr ∧
    st.host.runtime.heap.readLiveHeader addr = .error (.deadObject addr) ∧
    (∃ hdr : Header,
      Header.read st.host.runtime.heap.memory addr = .ok hdr ∧
      addr.classify = .heap ∧
      hdr.kind = .freed ∧
      hdr.persistent = false ∧
      hdr.live = false ∧
      hdr.refCount = 0 ∧
      hdr.aux0 = 0 ∧ hdr.aux1 = 0 ∧ hdr.aux2 = 0 ∧ hdr.aux3 = 0 ∧
      hdr.isCanonicalFreedAt st.host.runtime.heap addr = true ∧
      headerBytes ≤ hdr.allocationBytes.toNat ∧
      hdr.allocationBytes.toNat % Fir.Wasm.Concrete.target.heapAlignment = 0 ∧
      addr.value + hdr.allocationBytes.toNat ≤ st.host.runtime.heap.heapCursor) ∧
    (∀ fn arity fixed,
      closureMatchesStep fn arity fixed st [.i32 (UInt32.ofNat addr.value)] =
        trap (clearFailure st) (.runtime (.source (.address (.deadObject addr))))) := by
  have hHeapRel : LiveHeapRel st.host.runtime.heap w (pair a b).consumed :=
    state.related.heap
  have hCell :
      findCell? (pair a b).consumed.heap 0 =
        some { semanticClosureCell `project 2 #[(pair a b).left] with rc := 0, live := false } :=
    rfl
  have hDeadCell : DeadCellRel st.host.runtime.heap addr :=
    hHeapRel.deadCellRel (.mapped mapped) hCell rfl
  have hReadErr : st.host.runtime.heap.readLiveHeader addr = .error (.deadObject addr) :=
    hDeadCell.readLiveHeader_eq
  obtain ⟨hdr, hRaw, hHeap, hKind, hPers, hLive, hRc, hAux0, hAux1, hAux2, hAux3,
      hMin, hAlign, hMemBound⟩ := hDeadCell.header
  obtain ⟨_, _, hCellRel⟩ := hHeapRel.concreteToSemantic 0 addr mapped
  obtain ⟨desc, hDesc⟩ := hCellRel.descriptor
  obtain ⟨regHdr, hRegRead, _, _, hCursorBound⟩ := hHeapRel.descriptorRegion addr desc hDesc
  rw [hRaw] at hRegRead
  cases Except.ok.inj hRegRead
  have hCanonical : hdr.isCanonicalFreedAt st.host.runtime.heap addr = true := by
    unfold Header.isCanonicalFreedAt
    simp [hKind, hPers, hLive, hRc, hAux0, hAux1, hAux2, hAux3, hMin, hAlign, hMemBound]
    decide
  refine ⟨hDeadCell, hReadErr,
    ⟨hdr, hRaw, hHeap, hKind, hPers, hLive, hRc, hAux0, hAux1, hAux2, hAux3,
      hCanonical, hMin, hAlign, hCursorBound⟩, ?_⟩
  exact deadHeader_closureMatchesStep_trap hHeap hReadErr


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
