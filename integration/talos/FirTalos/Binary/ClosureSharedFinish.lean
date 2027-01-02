module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.ClosureBegin
import all FirTalos.Binary.LinkerClosureRead

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler.Primitives FirTalos.Concrete FirTalos.Binary.BinaryModel
open Fir.Wasm.Emit.ResidentRuntime (projectedCaptureCount)
open private closureMetadata_facts from FirTalos.Binary.LinkerClosureRead

/-- Finish a successful shared closure match. The application returned by
`takeClosureApplication` remains live in the source heap relation, while the
binary side installs the projected capture count in its application globals. -/
theorem shared_finish
    {sm : Fir.Wasm.Module} {T : Table} {g obj rem : Nat}
    {R : Store Host → Store Unit → Prop}
    {a a' : Store Host} {b : Store Unit} {bits : UInt32} {md : ClosureMetadata}
    {fn : Name} {arity fixed : Nat}
    {tables : ClosureTables} {h' : Spec.Heap .bits32} {am : AddrMap}
    {l : Spec.Location} {cell : Spec.HeapCell .bits32}
    {t : MemoryState} {app : ClosureApplication} {mem : Wasm.Mem}
    (update : SetApplication T g obj rem R)
    (idle : Idle T g obj rem a b)
    (read : readClosureMetadata a.host.runtime.heap a.host.closureDispatch
      a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md)
    (ran : closureMatchesReuse fn arity fixed a [.i32 bits] = .Return [.i32 1] a')
    (many : md.header.refCount ≠ 1)
    (took : takeClosureApplication a.host.runtime.heap a.host.closureDispatch
      a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok (t, app))
    (rel : R (replaceHeap a t) { b with mem := mem })
    (live : MemRel true tables h' t am)
    (mapped : am l = some (Word32.ofUInt32 bits))
    (alive : Spec.live h' l = .ok cell)
    (stable : Untouched a.host.runtime.heap md.header l
      (Word32.ofUInt32 bits) h' t)
    (released : t.released = a.host.runtime.heap.released) :
    let count := UInt32.ofNat (projectedCaptureCount md.captureKinds)
    AppState sm T g obj rem R a'
      (if count == 0 then
        { b with globals := { globals := (b.globals.globals.set obj (.i32 0)).set rem (.i32 0) }, mem := mem }
      else
        { b with globals := { globals := (b.globals.globals.set obj (.i32 bits)).set rem (.i32 count) }, mem := mem }) := by
  intro count
  obtain ⟨hit, takenHeap, takenApp, takeFromRun, word, kinds, after⟩ :=
    match_hit idle.host read ran
  have pairEq : (takenHeap, takenApp) = (t, app) :=
    Except.ok.inj (takeFromRun.symm.trans took)
  cases pairEq
  have size := (closureMetadata_facts read).2.2.2.2.2.2.2
  have num : count.toNat = projectedCaptures md.captureKinds := projectedCount_word size
  have shared : (md.header.persistent || md.header.refCount != 1) = true := by
    simp [many]
  have began : beginApplicationIn (a.host.runtime.heap, a.host.runtime.heap.released)
      a.host.closureDispatch a.host.closureDescriptors (Word32.ofUInt32 bits) =
      .ok ((t, a.host.runtime.heap.released), app, projectedCaptures md.captureKinds) := by
    rw [beginApplicationIn_shared read shared, took]
    rfl
  let enter := fun (u : Store Host) =>
    { u with host := { u.host with
      closureApplication? := some app, closureRemaining := projectedCaptures md.captureKinds } }
  have returned := after t a.host.runtime.heap.released
    (projectedCaptures md.captureKinds) began
  have returned' : a' = enter (setHeap a t a.host.runtime.heap.released) := by
    simpa [enter] using returned
  have setEq : setHeap a t a.host.runtime.heap.released = replaceHeap a t := by
    rw [setHeap, ← released]
  have sourceEq : a' =
      { replaceHeap a t with host := { (replaceHeap a t).host with
        closureApplication? := some app, closureRemaining := projectedCaptures md.captureKinds } } := by
    change a' = enter (replaceHeap a t)
    exact returned'.trans (congrArg enter setEq)
  have sourceGlobals : (replaceHeap a t).globals = a.globals := by
    cases a
    rfl
  have parts : CellsApart T g obj rem (replaceHeap a t) { b with mem := mem } :=
    idle.toCellsApart.change sourceGlobals rfl
  have activeRegion : ∃ hdr, app.captureKinds.size = hdr.aux2.toNat ∧
      ClosureRegion t app.object hdr := by
    obtain ⟨atCell, cellLive⟩ := spec_live_iff.mp alive
    have heapRel : HeapRel tables h' t am := live.heap
    have free : Free t.released h' t am := live.2
    obtain ⟨actualHdr, actualRead, limit, _, _⟩ := heapRel.at_live atCell cellLive mapped
    obtain ⟨⟨_, stableRead, shape⟩, _⟩ := stable cell atCell cellLive
    cases actualRead.symm.trans stableRead
    have aux2Eq : actualHdr.aux2.toNat = md.header.aux2.toNat := by
      have fields := congrArg (fun hdr : Header => hdr.aux2.toNat) shape
      simpa using fields
    have appSize : app.captureKinds.size = actualHdr.aux2.toNat := by
      rw [kinds, size]
      exact aux2Eq.symm
    have canonical := free.headers.header l cell (Word32.ofUInt32 bits) actualHdr
      atCell cellLive mapped actualRead
    have region : ClosureRegion t (Word32.ofUInt32 bits) actualHdr := by
      refine ⟨actualRead, canonical.2.1, limit, ?_⟩
      intro block blockMem
      exact (free.blocks.live block blockMem l cell (Word32.ofUInt32 bits) actualHdr
        atCell cellLive mapped actualRead).symm
    refine ⟨actualHdr, appSize, ?_⟩
    simpa [word] using region
  rw [sourceEq]
  simpa using update.start rel parts num word (fun _ => activeRegion)

end FirTalos.Linking.Joint
