import FirTalos.Binary.HostedDecrement
import FirTalos.Binary.HostedStoreRel
import FirTalos.Binary.PanicReportImage
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.Resident.Reuse
open FirTalos.Binary.BinaryModel
open Fir.Wasm.Emit.ResidentRelease
open private decrementWrapper from Fir.Wasm.Emit.ResidentRelease

variable {n : Wasm.Module} {T : Table} {start g world0 : Nat}
  {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
  {observe : ConcreteExternalEvent → Option Observed}
  {tables : ClosureTables} {sm : Fir.Wasm.Module}

/-- A non-promoted heap decrement does not inspect the wrapper's `check` bit.
This is the concrete bridge from the check-true source release to panicCore's
unchecked wrapper call. -/
theorem decrementReferenceOnceFuel_check_irrel
    {fuel : Nat} {s : MemoryState} {ptr : Word32} {hdr : Header}
    (class_ : ptr.classify = .heap)
    (read : s.readLiveHeader ptr = .ok hdr)
    (notPromoted : hdr.isPromotedTag = false)
    (ds : ClosureDescriptorTable) :
    decrementReferenceOnceFuel fuel s ptr false ds =
      decrementReferenceOnceFuel fuel s ptr true ds := by
  cases fuel with
  | zero =>
      simp [decrementReferenceOnceFuel, class_, read, liftMemory, notPromoted,
        Bind.bind, Except.bind]
  | succ fuel =>
      simp [decrementReferenceOnceFuel, class_, read, liftMemory, notPromoted,
        Bind.bind, Except.bind, pure, Except.pure]

/-- The released-list model is also check independent for a non-promoted heap
object. -/
theorem releaseFuel_check_irrel
    {fuel : Nat} {r : MemoryState × ReleasedBlockIndex} {ptr : Word32} {hdr : Header}
    (class_ : ptr.classify = .heap)
    (read : r.1.readLiveHeader ptr = .ok hdr)
    (notPromoted : hdr.isPromotedTag = false)
    (ds : ClosureDescriptorTable) :
    releaseFuel ds fuel r ptr false = releaseFuel ds fuel r ptr true := by
  cases fuel with
  | zero =>
      change (decrementReferenceOnceFuel 0 r.1 ptr false ds).map (fun state => (state, r.2)) =
        (decrementReferenceOnceFuel 0 r.1 ptr true ds).map (fun state => (state, r.2))
      rw [decrementReferenceOnceFuel_check_irrel class_ read notPromoted ds]
  | succ fuel =>
      unfold releaseFuel
      rw [decrementReferenceOnceFuel_check_irrel class_ read notPromoted ds]

/-- `releaseOnce` inherits check independence from `releaseFuel`. -/
theorem releaseOnce_check_irrel
    {r : MemoryState × ReleasedBlockIndex} {ptr : Word32} {hdr : Header}
    (class_ : ptr.classify = .heap)
    (read : r.1.readLiveHeader ptr = .ok hdr)
    (notPromoted : hdr.isPromotedTag = false)
    (ds : ClosureDescriptorTable) :
    releaseOnce r ptr false ds = releaseOnce r ptr true ds := by
  unfold releaseOnce
  exact releaseFuel_check_irrel class_ read notPromoted ds

/-- Run panicCore's actual generated release wrapper on a live string after
the panic report has been appended. The host release result is the successful
check-true `releaseOnce`; string headers make that result identical to the
wrapper's check-false call. The same release preserves the report image. -/
theorem panicMessageRelease_runs
    {a : Store Host} {b : Store Unit}
    {h h' : Spec.Heap .bits32} {am : AddrMap} {loc : Spec.Location}
    {ptr : Word32} {hdr : Header}
    {finalMem : MemoryState} {blocks : ReleasedBlockIndex}
    {ordinal idx self release recycle : Nat} {f : Fir.Wasm.Function} {gf : Wasm.Function}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe) a b)
    (hReportLow : heapBase ≤ (reportDescriptor n).start)
    (hReportHigh : (reportDescriptor n).finish ≤ start)
    (hStartFits : start ≤ UInt32.size)
    (memRel : MemRel true tables h a.host.runtime.heap am)
    (object : SpecObjectRel am ptr (.object (.heap loc)))
    (releaseStep : Spec.releaseAt h.size h (.object (.heap loc)) = .ok h')
    (class_ : ptr.classify = .heap)
    (read : a.host.runtime.heap.readLiveHeader ptr = .ok hdr)
    (kind : hdr.kind = .string)
    (released : releaseOnce (a.host.runtime.heap, a.host.runtime.heap.released)
      ptr true tables.descriptors = .ok (finalMem, blocks))
    (made : decrementWrapper ordinal 1 false = .ok f)
    (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (adapted : FirTalos.function sm f = .ok gf)
    (closed : n.imports = [])
    (found : n.funcs[idx]? = some gf)
    (installed : Installed n self release recycle g
      (closureProgram self recycle tables.descriptors.toList 0))
    (closure : ClosureCode tables.descriptors n self recycle
      (closureProgram self recycle tables.descriptors.toList 0)) :
    ∃ b3 : Store Unit,
      TerminatesWith {} n idx b [.i32 (UInt32.ofNat ptr.value)]
        (fun final values => final = b3 ∧ values = []) ∧
      HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe)
        (setHeap a finalMem blocks) b3 ∧ b3.globals = b.globals := by
  have notPromoted : hdr.isPromotedTag = false := by
    unfold Header.isPromotedTag
    rw [kind]
    have notNat : (ObjectKind.string == ObjectKind.natural) = false := by decide
    simp [notNat]
  have releaseFalse : releaseOnce (a.host.runtime.heap, a.host.runtime.heap.released)
      ptr false tables.descriptors = .ok (finalMem, blocks) := by
    calc
      _ = releaseOnce (a.host.runtime.heap, a.host.runtime.heap.released)
          ptr true tables.descriptors :=
        releaseOnce_check_irrel class_ read notPromoted tables.descriptors
      _ = .ok (finalMem, blocks) := released
  have lowCongr : LowCongr start (ReportImage n observe) :=
    reportImage_lowCongr hReportLow hReportHigh hStartFits
  let writing : Writing
      (HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe))
      HostedExhausted start g := by
    exact hostedStoreRel_writing rel.startBase lowCongr
  have view0 : StoreView start g
      (setHeap a a.host.runtime.heap a.host.runtime.heap.released) b := by
    simpa [setHeap, replaceHeap, clearFailure] using (hostedStoreRel_clear rel).store
  have initial : Releasing start g tables am a [] h
      (a.host.runtime.heap, a.host.runtime.heap.released) b := by
    exact ⟨memRel.1, by simpa using memRel.2, view0⟩
  have enough : liveCount h ≤ a.host.runtime.heap.heapCursor / headerBytes + 1 := by
    exact Nat.le_trans memRel.1.liveCount_le_fuel (Nat.le_succ _)
  have checks :
      ((.object (.heap loc) : Spec.Value .bits32) = .erased ∨
        ∃ p small, (.object (.heap loc) : Spec.Value .bits32) = .object (.tagged p small)) → false = true := by
    intro bad
    rcases bad with bad | ⟨p, small, bad⟩ <;> cases bad
  obtain ⟨r', mem', releaseRun, near, _, after, keeps, helperRun⟩ :=
    release_linked (held := []) (tables := tables) installed closure writing.base h.size
      (by simp) initial object enough checks releaseStep
  have rEq : r' = (finalMem, blocks) := by
    have releaseFuelFalse : releaseFuel tables.descriptors
        (a.host.runtime.heap.heapCursor / headerBytes + 1)
        (a.host.runtime.heap, a.host.runtime.heap.released) ptr false = .ok (finalMem, blocks) := by
      simpa [releaseOnce] using releaseFalse
    exact Except.ok.inj (releaseRun.symm.trans releaseFuelFalse)
  subst r'
  let b3 : Store Unit := { b with mem := mem' }
  have quiet : NoAlloc start a.host.runtime.heap
      { finalMem with released := blocks } b.mem mem' := by
    refine ⟨near.size, near.cursor, ?_, keeps⟩
    intro block member
    exact (near.blocks block member).elim Or.inl Or.inr
  have relation : HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe)
      (setHeap a finalMem blocks) b3 := by
    have view' : StoreView start g (setHeap a finalMem blocks) b3 := by
      simpa [b3, setHeap, replaceHeap, clearFailure, rel.noFailure] using after.view
    have out := writing.replace rel quiet view'
    simpa [b3, setHeap, replaceHeap, rel.noFailure] using out
  have runBody : ∀ Q : Assertion Unit, Q (.Return b3 []) →
      wp n (wrapperProgram self false) Q b
        ⟨[.i32 (UInt32.ofNat ptr.value)], [], []⟩ {} := by
    intro Q done
    exact wp_wrapper_call (heap_word class_).1 (heap_word class_).2 helperRun done
  have wrapperRun := wrapper_runs (tail := []) made own adapted closed found runBody
  refine ⟨b3, ?_, relation, rfl⟩
  obtain ⟨N, run⟩ := wrapperRun
  refine ⟨N, fun fuel fuelLe => ?_⟩
  obtain ⟨out, final, ran, outEq, finalEq⟩ := run fuel fuelLe
  exact ⟨out, final, ran, finalEq, outEq⟩

end FirTalos.Linking
