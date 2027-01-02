module

public import FirTalos.Binary.HostedAgrees

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm.Concrete Fir.Wasm.Emit.ResidentPanicReport
open Fir.Compiler Fir.Compiler.Contract
open FirTalos.Binary.BinaryModel

variable {n : Wasm.Module} {observe : ConcreteExternalEvent → Option Observed}

private theorem readPanicReports_pages_irrel
    {desc : Descriptor} {bytes : Nat → UInt8} {pages₁ pages₂ : Nat}
    (fits₁ : desc.finish ≤ pages₁ * wasmPageBytes)
    (fits₂ : desc.finish ≤ pages₂ * wasmPageBytes)
    (hU32 : desc.finish ≤ UInt32.size) :
    readPanicReports ⟨pages₁, bytes⟩ desc = readPanicReports ⟨pages₂, bytes⟩ desc := by
  unfold readPanicReports
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]
  rw [ite_eq_left fits₁, ite_eq_left fits₂]
  by_cases hHeaderRoom : reportHeaderBytes ≤ desc.byteLength
  · have hStartNat : (UInt32.ofNat desc.start).toNat = desc.start := by
      apply UInt32.toNat_ofNat_of_lt'
      unfold Descriptor.finish reportHeaderBytes at *
      omega
    have hFlagNat : (UInt32.ofNat (desc.start + overflowOffset)).toNat =
        desc.start + overflowOffset := by
      apply UInt32.toNat_ofNat_of_lt'
      unfold Descriptor.finish reportHeaderBytes overflowOffset at *
      omega
    have hUsedEq : (⟨pages₁, bytes⟩ : Wasm.Mem).read32 (UInt32.ofNat desc.start) =
        (⟨pages₂, bytes⟩ : Wasm.Mem).read32 (UInt32.ofNat desc.start) := by
      apply FirTalos.Binary.PanicReportProof.read32_of_bytes_eq
      intro k hk
      rw [hStartNat]
    have hFlagEq : (⟨pages₁, bytes⟩ : Wasm.Mem).read32
          (UInt32.ofNat (desc.start + overflowOffset)) =
        (⟨pages₂, bytes⟩ : Wasm.Mem).read32
          (UInt32.ofNat (desc.start + overflowOffset)) := by
      apply FirTalos.Binary.PanicReportProof.read32_of_bytes_eq
      intro k hk
      rw [hFlagNat]
    by_cases hValid :
        (decide (reportHeaderBytes +
            ((⟨pages₂, bytes⟩ : Wasm.Mem).read32 (UInt32.ofNat desc.start)).toNat ≤
              desc.byteLength) &&
          decide (((⟨pages₂, bytes⟩ : Wasm.Mem).read32
            (UInt32.ofNat (desc.start + overflowOffset))).toNat ≤ 1)) = true
    · have hValid₁ :
          (decide (reportHeaderBytes +
              ((⟨pages₁, bytes⟩ : Wasm.Mem).read32 (UInt32.ofNat desc.start)).toNat ≤
                desc.byteLength) &&
            decide (((⟨pages₁, bytes⟩ : Wasm.Mem).read32
              (UInt32.ofNat (desc.start + overflowOffset))).toNat ≤ 1)) = true := by
        rw [hUsedEq, hFlagEq]
        exact hValid
      rw [ite_eq_left hValid₁, ite_eq_left hValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
      rw [hUsedEq, hFlagEq]
      have hDecodeBound : desc.start + (reportHeaderBytes +
          ((⟨pages₂, bytes⟩ : Wasm.Mem).read32 (UInt32.ofNat desc.start)).toNat) ≤ UInt32.size := by
        have hU32' : desc.start + desc.byteLength ≤ UInt32.size := by
          simpa [Descriptor.finish] using hU32
        omega
      have hRecordsEq := FirTalos.Binary.PanicReportProof.decodeReportRecords_congr
        (m₁ := (⟨pages₁, bytes⟩ : Wasm.Mem)) (m₂ := (⟨pages₂, bytes⟩ : Wasm.Mem))
        (rangeStart := desc.start)
        (endOffset := reportHeaderBytes +
          ((⟨pages₂, bytes⟩ : Wasm.Mem).read32 (UInt32.ofNat desc.start)).toNat)
        (offset := reportHeaderBytes) (acc := #[])
        (by omega) hDecodeBound (by intro _ _ _; rfl)
      rw [← hRecordsEq]
    · have hValid₁ :
          ¬ (decide (reportHeaderBytes +
              ((⟨pages₁, bytes⟩ : Wasm.Mem).read32 (UInt32.ofNat desc.start)).toNat ≤
                desc.byteLength) &&
            decide (((⟨pages₁, bytes⟩ : Wasm.Mem).read32
              (UInt32.ofNat (desc.start + overflowOffset))).toNat ≤ 1)) = true := by
        intro hValid₁
        rw [hUsedEq, hFlagEq] at hValid₁
        exact hValid hValid₁
      rw [ite_eq_right hValid₁, ite_eq_right hValid]
  · have hValid₁ :
        ¬ (decide (reportHeaderBytes +
            ((⟨pages₁, bytes⟩ : Wasm.Mem).read32 (UInt32.ofNat desc.start)).toNat ≤
              desc.byteLength) &&
          decide (((⟨pages₁, bytes⟩ : Wasm.Mem).read32
            (UInt32.ofNat (desc.start + overflowOffset))).toNat ≤ 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    have hValid₂ :
        ¬ (decide (reportHeaderBytes +
            ((⟨pages₂, bytes⟩ : Wasm.Mem).read32 (UInt32.ofNat desc.start)).toNat ≤
              desc.byteLength) &&
          decide (((⟨pages₂, bytes⟩ : Wasm.Mem).read32
            (UInt32.ofNat (desc.start + overflowOffset))).toNat ≤ 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [ite_eq_right hValid₁, ite_eq_right hValid₂]

private theorem tracePrefixRel_pushRight
    {α : Type} {xs ys : Array α} {x : α}
    (hPrefix : TracePrefixRel Eq xs ys) :
    TracePrefixRel Eq xs (ys.push x) := by
  rcases hPrefix with ⟨sizeLe, pointwise⟩
  refine ⟨by simp; omega, ?_⟩
  intro i hx hy
  have hyOld : i < ys.size := Nat.lt_of_lt_of_le hx sizeLe
  simpa only [Array.getElem_push_lt hyOld] using pointwise i hx hyOld

/-- A successful dynamic report append preserves the report image whether the
area was already overflowed, this append overflows, or the new record fits.
The append hypothesis is stated directly on `readPanicReports`, so the linked
append proof can supply its concrete postcondition without a parallel effect
definition. -/
theorem ReportImage.append
    {initial final : Wasm.Mem}
    {trace : Array ConcreteExternalEvent} {e : ConcreteExternalEvent} {msg : String}
    (prior : ReportImage n observe initial.bytes trace)
    (initialFits : (reportDescriptor n).finish ≤ initial.pages * wasmPageBytes)
    (hU32 : (reportDescriptor n).finish ≤ UInt32.size)
    (observed : observe e = some (.report msg))
    (samePages : final.pages = initial.pages)
    (appendEffect : ∀ reports overflow,
      readPanicReports initial (reportDescriptor n) = .ok (reports, overflow) →
      readPanicReports final (reportDescriptor n) =
        if overflow then .ok (reports, true)
        else if (initial.read32 (UInt32.ofNat (reportDescriptor n).start)).toNat +
            recordHeaderBytes + msg.utf8ByteSize ≤ (reportDescriptor n).capacity then
          .ok (reports.push (.report msg), false)
        else .ok (reports, true)) :
    ReportImage n observe final.bytes (trace.push e) := by
  obtain ⟨reports, overflow, read, hPrefix, complete⟩ := prior
  have initialRead : readPanicReports initial (reportDescriptor n) = .ok (reports, overflow) := by
    simpa using read initial.pages initialFits
  have tracePush : (trace.push e).filterMap observe =
      (trace.filterMap observe).push (.report msg) := by
    rw [Array.filterMap_push (by simp), observed]
  have finalFits : (reportDescriptor n).finish ≤ final.pages * wasmPageBytes := by
    rw [samePages]
    exact initialFits
  have newReadAt (pages : Nat) (fits : (reportDescriptor n).finish ≤ pages * wasmPageBytes) :
      readPanicReports ⟨pages, final.bytes⟩ (reportDescriptor n) =
        readPanicReports final (reportDescriptor n) := by
    calc
      readPanicReports ⟨pages, final.bytes⟩ (reportDescriptor n) =
          readPanicReports ⟨final.pages, final.bytes⟩ (reportDescriptor n) :=
        readPanicReports_pages_irrel fits finalFits hU32
      _ = readPanicReports final (reportDescriptor n) := by cases final; rfl
  cases overflow with
  | true =>
      refine ⟨reports, true, ?_, ?_, ?_⟩
      · intro pages fits
        rw [newReadAt pages fits]
        simpa using appendEffect reports true initialRead
      · rw [tracePush]
        exact tracePrefixRel_pushRight hPrefix
      · intro hFalse
        cases hFalse
  | false =>
      let used := (initial.read32 (UInt32.ofNat (reportDescriptor n).start)).toNat
      by_cases room : used + recordHeaderBytes + msg.utf8ByteSize ≤ (reportDescriptor n).capacity
      · have reportsEq : reports = trace.filterMap observe := Array.ext (complete rfl) hPrefix.2
        refine ⟨reports.push (.report msg), false, ?_, ?_, ?_⟩
        · intro pages fits
          rw [newReadAt pages fits]
          simpa [used, room] using appendEffect reports false initialRead
        · rw [tracePush, reportsEq]
          exact (TraceRel.refl _).toPrefix
        · intro _
          rw [reportsEq, tracePush]
      · refine ⟨reports, true, ?_, ?_, ?_⟩
        · intro pages fits
          rw [newReadAt pages fits]
          simpa [used, room] using appendEffect reports false initialRead
        · rw [tracePush]
          exact tracePrefixRel_pushRight hPrefix
        · intro hFalse
          cases hFalse

end FirTalos.Linking
