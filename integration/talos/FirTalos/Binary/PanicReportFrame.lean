import FirTalos.Binary.PanicReportImage
import FirTalos.Binary.HostedStoreRel

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete
open FirTalos.Binary.BinaryModel FirTalos.Resident.Reuse
open Fir.Wasm.Emit.ResidentPanicReport

variable {n : Wasm.Module} {T : Table} {start g world0 : Nat}
  {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
  {observe : ConcreteExternalEvent → Option Observed}

/-- Append one public report to the resident report area while preserving the
hosted/linked store relation. The linked memory may change inside the report
descriptor, but its page count and every byte outside the descriptor are
preserved. -/
theorem hostedStoreRel_reportImage_push
    {a : Store Host} {b : Store Unit} {finalMem : Wasm.Mem}
    {e : ConcreteExternalEvent} {msg : String}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors
      (ReportImage n observe) a b)
    (hReportLow : heapBase ≤ (reportDescriptor n).start)
    (hReportHigh : (reportDescriptor n).finish ≤ start)
    (observed : observe e = some (.report msg))
    (samePages : finalMem.pages = b.mem.pages)
    (frame : ∀ addr : Nat,
      addr < (reportDescriptor n).start ∨ (reportDescriptor n).finish ≤ addr →
        finalMem.bytes addr = b.mem.bytes addr)
    (appendEffect : ∀ reports overflow,
      readPanicReports b.mem (reportDescriptor n) = .ok (reports, overflow) →
      readPanicReports finalMem (reportDescriptor n) =
        if overflow then .ok (reports, true)
        else if (b.mem.read32 (UInt32.ofNat (reportDescriptor n).start)).toNat +
            recordHeaderBytes + msg.utf8ByteSize ≤ (reportDescriptor n).capacity then
          .ok (reports.push (.report msg), false)
        else .ok (reports, true)) :
    HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe)
      (replaceRuntime a {a.host.runtime with trace := a.host.runtime.trace.push e})
      {b with mem := finalMem} := by
  have hReportPages : (reportDescriptor n).finish ≤ b.mem.pages * wasmPageBytes := by
    obtain ⟨_, resident, mirror⟩ := rel.store.memory
    have size := mirror.frontier.cursorInBounds
    rw [mirror.cursor, resident.size_eq] at size
    exact hReportHigh.trans (rel.startLe.trans size)
  have hReportU32 : (reportDescriptor n).finish ≤ UInt32.size :=
    hReportHigh.trans (rel.startLe.trans (Nat.le_of_lt rel.store.lists.fits))
  let a' := replaceRuntime a {a.host.runtime with trace := a.host.runtime.trace.push e}
  let b' : Store Unit := {b with mem := finalMem}
  have heapEq : a'.host.runtime.heap = a.host.runtime.heap := by
    simp [a', replaceRuntime, clearFailure]
  have traceEq : a'.host.runtime.trace = a.host.runtime.trace.push e := by
    simp [a', replaceRuntime, clearFailure]
  have hStartLe : start ≤ a'.host.runtime.heap.heapCursor := by
    rw [heapEq]
    exact rel.startLe
  have hStoreMem : ∃ t', ResidentMemoryRel t' b'.mem ∧
      Mirrors start a'.host.runtime.heap t' := by
    obtain ⟨t, hMemRel, hMirrors⟩ := rel.store.memory
    let t' := FirTalos.Binary.PanicReportProof.syncMemoryBytes t finalMem
    have hMemRel' : ResidentMemoryRel t' finalMem :=
      FirTalos.Binary.PanicReportProof.syncMemoryBytes_residentMemoryRel
        (by rw [samePages]; exact hMemRel.size_eq) hMemRel.size_le
    have hMirrors' : Mirrors start a.host.runtime.heap t' := by
      refine {
        bytes := ?_
        size := ?_
        cursor := ?_
        frontier := ?_
        low := ?_
        aligned := ?_
        least := ?_
      }
      · intro x own inBounds
        have hStartX : start ≤ x := own.1
        have hReportEndX : (reportDescriptor n).finish ≤ x :=
          Nat.le_trans hReportHigh hStartX
        have hFrameX := frame x (Or.inr hReportEndX)
        have hInOld : x < t.memory.size := Nat.lt_of_lt_of_le inBounds hMirrors.size
        have hIn' : x < t'.memory.size := by simpa [t'] using hInOld
        have hValue : t'.memory[x] = t.memory[x] := by
          rw [← hMemRel'.byte_eq x hIn']
          exact hFrameX.trans (hMemRel.byte_eq x hInOld)
        have hSync : t'.memory[x]? = t.memory[x]? := by
          calc
            t'.memory[x]? = some t'.memory[x] := Array.getElem?_eq_getElem hIn'
            _ = some t.memory[x] := congrArg some hValue
            _ = t.memory[x]? := (Array.getElem?_eq_getElem hInOld).symm
        rw [hSync]
        exact hMirrors.bytes x own inBounds
      · simpa [t'] using hMirrors.size
      · change t.heapCursor = a.host.runtime.heap.heapCursor
        exact hMirrors.cursor
      · refine {
          cursorAligned := hMirrors.frontier.cursorAligned
          cursorInBounds := by simpa [t'] using hMirrors.frontier.cursorInBounds
          unusedZero := ?_
        }
        intro x hCursor hIn
        have hInOld : x < t.memory.size := by simpa [t'] using hIn
        have hReportEndX : (reportDescriptor n).finish ≤ x := by
          calc
            (reportDescriptor n).finish ≤ start := hReportHigh
            _ ≤ t.heapCursor := by
              calc
                start ≤ a.host.runtime.heap.heapCursor := rel.startLe
                _ = t.heapCursor := hMirrors.cursor.symm
            _ ≤ x := hCursor
        have hFinalZero : finalMem.bytes x = 0 := by
          have hOldZero : t.memory[x] = 0 := by
            have hOldZeroOpt := hMirrors.frontier.unusedZero x hCursor hInOld
            rw [Array.getElem?_eq_getElem hInOld] at hOldZeroOpt
            exact Option.some.inj hOldZeroOpt
          rw [frame x (Or.inr hReportEndX), hMemRel.byte_eq x hInOld, hOldZero]
        rw [Array.getElem?_eq_getElem hIn]
        rw [← hMemRel'.byte_eq x hIn, hFinalZero]
      · exact hMirrors.low
      · simpa [t'] using hMirrors.aligned
      · exact hMirrors.least
    exact ⟨t', hMemRel', by simpa [a', replaceRuntime, clearFailure] using hMirrors'⟩
  have hLists : FreeLists b'.mem a'.host.runtime.heap.heapCursor
      a'.host.runtime.heap.released := by
    have hFrameWatched : ∀ x, Watched a.host.runtime.heap.released x →
        finalMem.bytes x = b.mem.bytes x := by
      intro x watched
      rcases watched with hLow | ⟨blk, inReleased, hAddr, hEnd⟩
      · exact frame x (Or.inl (lt_of_lt_of_le hLow hReportLow))
      · have hStartBlk : start ≤ blk.address.value := rel.releasedAbove blk inReleased
        exact frame x (Or.inr (Nat.le_trans hReportHigh (Nat.le_trans hStartBlk hAddr)))
    have hCursorEq : a'.host.runtime.heap.heapCursor = a.host.runtime.heap.heapCursor := by
      rw [heapEq]
    have hLists' : FreeLists finalMem a'.host.runtime.heap.heapCursor
        a.host.runtime.heap.released :=
      free_lists_frame (mem' := finalMem)
        (frontier' := a'.host.runtime.heap.heapCursor) rel.store.lists
        (by rw [hCursorEq])
        (by rw [hCursorEq]; exact rel.store.lists.fits) hFrameWatched
    simpa [a', b', replaceRuntime, clearFailure] using hLists'
  have hReportImage : ReportImage n observe finalMem.bytes
      a'.host.runtime.trace := by
    have appended := ReportImage.append rel.low hReportPages hReportU32 observed
      samePages appendEffect
    rw [traceEq]
    exact appended
  refine {
    store := {
      memory := hStoreMem
      lists := hLists
      frontier := by simpa [a', b', replaceRuntime, clearFailure] using rel.store.frontier
    }
    startBase := rel.startBase
    startLe := by simpa [a', replaceRuntime, clearFailure] using hStartLe
    releasedAbove := by
      simpa [a', replaceRuntime, clearFailure] using rel.releasedAbove
    frontier := by simpa [a', replaceRuntime, clearFailure] using rel.frontier
    pageAlign := by simpa [a', replaceRuntime, clearFailure] using rel.pageAlign
    zeroTail := ?_
    cap := by
      change finalMem.pages ≤ b.memoryCap n 0
      rw [samePages]
      exact rel.cap
    separate := by simpa [a', replaceRuntime, clearFailure] using rel.separate
    distinct := by simpa [a', replaceRuntime, clearFailure] using rel.distinct
    globals := by simpa [a', b', replaceRuntime, clearFailure] using rel.globals
    world := by simpa [a', replaceRuntime, clearFailure] using rel.world
    low := hReportImage
    dispatchEq := by simpa [a', replaceRuntime, clearFailure] using rel.dispatchEq
    descriptorsEq := by simpa [a', replaceRuntime, clearFailure] using rel.descriptorsEq
    noFailure := rfl
  }
  · intro x hPages
    have hPagesOld : b.mem.pages * wasmPageBytes ≤ x := by
      rw [← samePages]
      exact hPages
    have hAtReportEnd : (reportDescriptor n).finish ≤ x := hReportPages.trans hPagesOld
    rw [frame x (Or.inr hAtReportEnd)]
    exact rel.zeroTail x hPagesOld

end FirTalos.Linking
