module

public import FirTalos.Binary.ClosureJointProjection
public import FirTalos.Binary.ClosureRegion
import all FirTalos.Binary.ClosureAppState
import all FirTalos.Binary.HostedClosureMatches
import all FirTalos.Binary.LinkerClosureRead

/-! A pending projection can read an exclusive closure after the matcher has
consumed its last reference. The strict projection guard supplies the snapshot
of the captures. The matcher supplies the region and its size. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking
open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete
open Fir.Wasm.Concrete.SpecHeap Fir.Compiler FirTalos.Concrete
open FirTalos.Binary.BinaryModel
open private closureHeader_facts closureMetadata_facts from FirTalos.Binary.LinkerClosureRead
open private readClosureCapture_of_bytes_eq readClosureCaptures_getElem from FirTalos.Binary.ClosureAppState
open private readClosureHeader_of_bytes_eq from FirTalos.Binary.HostedClosureMatches

theorem ClosureJustified.region {a : Store Host} {bits : UInt32} {hdr : Header}
    (live : ClosureJustified a [.i32 bits])
    (read : a.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) = .ok hdr) :
    ClosureRegion a.host.runtime.heap (Word32.ofUInt32 bits) hdr := by
  obtain ⟨_, _, am, mem, _, _, w, l, c, arg, val, atLive, _⟩ := live
  have eq : Word32.ofUInt32 bits = w := by
    simp only [objectArg, List.cons.injEq, Value.i32.injEq, and_true] at arg
    rw [arg, Word32.ofUInt32_ofNat_value]
  rw [eq] at read ⊢
  obtain ⟨cell, alive⟩ := Spec.live_ok atLive
  have map : am l = some w := by cases val with | heap _ _ h _ => exact h
  obtain ⟨_, other, limit, _⟩ := mem.1.at_live cell alive map
  cases read.symm.trans other
  exact ⟨read, (mem.2.headers.header l c w hdr cell alive map read).2.1, limit,
    fun x hx => (mem.2.blocks.live x hx l c w hdr cell alive map read).symm⟩

/-- Only the header and the slot selected by this projection need to agree. -/
theorem ClosureRegion.project {s t : MemoryState} {start index : Nat}
    {app : ClosureApplication} {hdr : Header} {ak : AbiKind} {lane : LaneValue}
    (region : ClosureRegion s app.object hdr) (mirrors : Mirrors start s t)
    (ready : app.Ready s s.released) (size : app.captureKinds.size = hdr.aux2.toNat)
    (kind : app.captureKinds[index]? = some ak) (value : app.captures[index]? = some lane) :
    readClosureHeader t app.object = .ok hdr ∧
    t.memory.readClosureCapture (closureCaptureAddress app.object.value index) ak = .ok lane := by
  obtain ⟨h, header, _, captures⟩ := ready
  obtain ⟨_, _, _, read, _, _, required, _⟩ := closureHeader_facts header
  cases region.read.symm.trans read
  have idx : index < hdr.aux2.toNat := size ▸ (Array.getElem?_eq_some_iff.mp kind).1
  have align : headerBytes + captureSlotBytes * hdr.aux2.toNat ≤
      align8 (headerBytes + captureSlotBytes * hdr.aux2.toNat) := by unfold align8; omega
  have length : captureSlotBytes * index + captureSlotBytes ≤ captureSlotBytes * hdr.aux2.toNat := by
    unfold captureSlotBytes; omega
  have slot := (readClosureCaptures_getElem _ _ 0 _ _ captures).2 index ak lane
    (by simpa using kind) (by simpa using value)
  rw [Nat.zero_add] at slot
  exact ⟨readClosureHeader_of_bytes_eq mirrors.size header
      (fun x lo hi => region.bytes mirrors x lo (by omega)),
    readClosureCapture_of_bytes_eq slot (fun i hi =>
      region.bytes mirrors _ (by unfold closureCaptureAddress; omega)
        (by unfold closureCaptureAddress; omega))⟩

namespace Joint

/-- Agreement between the application held by the host and the two application
globals. Ownership of the allocation outlasts the matcher's count change. -/
def Pending (_ : Fir.Wasm.Module) (obj rem : Nat) (a : Store Host) (b : Store Unit) : Prop :=
  ∃ (app : ClosureApplication) (bits count : UInt32) (hdr : Header),
    a.host.closureApplication? = some app ∧
    b.globals.globals[obj]? = some (.i32 bits) ∧
    b.globals.globals[rem]? = some (.i32 count) ∧
    count ≠ 0 ∧ count.toNat = a.host.closureRemaining ∧
    app.object = Word32.ofUInt32 bits ∧
    app.captureKinds.size = hdr.aux2.toNat ∧
    ClosureRegion a.host.runtime.heap app.object hdr

theorem Pending.busy {linked obj rem a b} (pending : Pending linked obj rem a b) :
    a.host.closureRemaining ≠ 0 := by
  obtain ⟨_, _, count, _, _, _, _, pos, eq, _⟩ := pending
  intro zero
  exact pos (UInt32.toNat_inj.mp (eq.trans zero))

theorem Pending.keeps {linked obj rem} {a a' : Store Host} {b b' : Store Unit}
    (pending : Pending linked obj rem a b) (host : a'.host = a.host)
    (_mem : b'.mem = b.mem)
    (one : b'.globals.globals[obj]? = b.globals.globals[obj]?)
    (two : b'.globals.globals[rem]? = b.globals.globals[rem]?) :
    Pending linked obj rem a' b' := by
  unfold Pending
  rw [host, one, two]
  exact pending

theorem ClosureActive.pending {eligible linked obj rem a b}
    (active : ClosureActive eligible linked obj rem a b) : Pending linked obj rem a b := by
  obtain ⟨app, bits, count, md, cur, one, two, pos, num, object, _, _, kinds, _, metadata, _, live, _⟩ :=
    active
  have facts := closureMetadata_facts metadata
  refine ⟨app, bits, count, md.header, cur, one, two, pos, num, object, ?_, ?_⟩
  · rw [kinds]; exact facts.2.2.2.2.2.2.2
  · rw [object]; exact live.region (closureHeader_facts facts.1).2.2.2.1

end Joint
end FirTalos.Linking
