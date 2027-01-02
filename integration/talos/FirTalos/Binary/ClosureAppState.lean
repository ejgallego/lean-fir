module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.AllocOpsPlaced
public import FirTalos.Binary.HostedClosureMatches
public import FirTalos.Binary.HostedClosureStart
public import FirTalos.Binary.ClosureDispatchStart
public import FirTalos.Binary.RuntimeHeadroomGrowth
public import FirTalos.Binary.RuntimeHeadroomRelease
import all FirTalos.Binary.LinkerClosureRead
import all FirTalos.Binary.HostedClosureMatches

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete
open Fir.Wasm.Concrete.SpecHeap hiding offset
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open FirTalos.Binary.Endless FirTalos.Resident.Reuse
open Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Renaming (renOp)

open Fir.Wasm.Emit.ResidentRuntime (ClosureApplicationGlobals.mk ClosureApplicationGlobals.object
  ClosureApplicationGlobals.remaining)
open private closureHeader_facts
  from FirTalos.Binary.LinkerClosureRead
open private readClosureHeader_of_bytes_eq
  from FirTalos.Binary.HostedClosureMatches

/-! ## Reading captured values from mirrored memory -/

private theorem readClosureCapture_of_bytes_eq {m₁ m₂ : LinearMemory} {addr : Nat}
    {kind : AbiKind} {lane : LaneValue}
    (hRead : m₁.readClosureCapture addr kind = .ok lane)
    (hBytes : ∀ i, i < captureSlotBytes → m₂.readByte (addr + i) = m₁.readByte (addr + i)) :
    m₂.readClosureCapture addr kind = .ok lane := by
  have same := LinearMemory.readClosureCapture_of_byteFrame m₁ m₂ addr kind
    (fun i hi => hBytes i (by unfold captureSlotBytes; omega))
  rw [hRead] at same
  exact same

/-- The resident memory agrees with the hosted heap on the live header and
an in-bounds capture. Only the bytes of these reads need to agree. -/
theorem liveClosureCapture_mirrors {start g index : Nat}
    {a : Store Host} {b : Store Unit} {bits : UInt32} {hdr : Header}
    {actualKind : AbiKind} {lane : LaneValue}
    (sv : StoreView start g a b)
    (hJust : ClosureJustified a [.i32 bits])
    (hHdr : readClosureHeader a.host.runtime.heap (Word32.ofUInt32 bits) = .ok hdr)
    (hIdx : index < hdr.aux2.toNat)
    (hCap : a.host.runtime.heap.memory.readClosureCapture
      (closureCaptureAddress (Word32.ofUInt32 bits).value index) actualKind = .ok lane) :
    ∃ t, ResidentMemoryRel t b.mem ∧
      Mirrors start a.host.runtime.heap t ∧
      readClosureHeader t (Word32.ofUInt32 bits) = .ok hdr ∧
      t.memory.readClosureCapture
        (closureCaptureAddress (Word32.ofUInt32 bits).value index) actualKind = .ok lane := by
  obtain ⟨tables, h, am, memRel, _, _, w, l, c, hArgEq, hVal, hLiveSpec, _⟩ := hJust
  have hW : Word32.ofUInt32 bits = w := by
    simp only [objectArg, List.cons.injEq, Value.i32.injEq, and_true] at hArgEq
    rw [hArgEq, Word32.ofUInt32_ofNat_value]
  rw [hW] at hHdr hCap ⊢
  obtain ⟨hCell, hCellLive⟩ : h[l]? = some c ∧ c.live = true := by
    unfold Spec.live Spec.need Spec.ensure at hLiveSpec
    cases hAt : h[l]? with
    | none => simp [hAt, Bind.bind, Except.bind] at hLiveSpec
    | some cell =>
      rw [hAt] at hLiveSpec
      cases hLv : cell.live with
      | false => simp [hLv, Bind.bind, Except.bind] at hLiveSpec
      | true =>
        simp only [hLv, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at hLiveSpec
        subst hLiveSpec; exact ⟨rfl, hLv⟩
  have hMap : am l = some w := by
    cases hVal with
    | heap _ _ hM _ => exact hM
  obtain ⟨t, hResMem, hMir⟩ := sv.memory
  obtain ⟨_, _, _, hLiveHdr, _, _, hReqLe, _⟩ := closureHeader_facts hHdr
  obtain ⟨_, _, _, hAllocGe, _, hInside⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts a.host.runtime.heap w hdr hLiveHdr
  have hByteEq : ∀ x, w.value ≤ x → x < w.value + hdr.allocationBytes.toNat →
      t.memory.readByte x = a.host.runtime.heap.memory.readByte x := by
    intro x hLo hHi
    have hOwn := hMir.own memRel.2.blocks hCell hCellLive hMap hLiveHdr hLo hHi
    have hB := hMir.bytes x hOwn
    have hLtA : x < a.host.runtime.heap.memory.size := by omega
    have hLtT : x < t.memory.size := by have := hMir.size; omega
    cases hByte : a.host.runtime.heap.memory[x]? with
    | none =>
      have hPast := (Array.getElem?_eq_none_iff).mp hByte
      omega
    | some byte =>
      have hTargetByte : t.memory[x]? = some byte := by
        have same := hB hLtA
        rw [hByte] at same
        exact same
      unfold LinearMemory.readByte
      rw [hTargetByte, hByte]
  have hHdrT : readClosureHeader t w = .ok hdr :=
    readClosureHeader_of_bytes_eq hMir.size hHdr (fun x hLo hHi => hByteEq x hLo (by omega))
  have hCapBound : closureCaptureAddress w.value index + captureSlotBytes ≤
      w.value + hdr.allocationBytes.toNat := by
    unfold closureCaptureAddress
    have hAlign : headerBytes + captureSlotBytes * hdr.aux2.toNat ≤
        align8 (headerBytes + captureSlotBytes * hdr.aux2.toNat) := by
      unfold align8; omega
    have hMulLe : captureSlotBytes * index + captureSlotBytes ≤ captureSlotBytes * hdr.aux2.toNat := by
      unfold captureSlotBytes; omega
    omega
  have hCapT : t.memory.readClosureCapture (closureCaptureAddress w.value index) actualKind = .ok lane :=
    readClosureCapture_of_bytes_eq hCap (fun i hi => by
      have hLo : w.value ≤ closureCaptureAddress w.value index + i := by
        unfold closureCaptureAddress; omega
      have hHi : closureCaptureAddress w.value index + i < w.value + hdr.allocationBytes.toNat := by
        omega
      exact hByteEq _ hLo hHi)
  exact ⟨t, hResMem, hMir, hHdrT, hCapT⟩

/-! ## Idle and active applications -/

theorem hostedStoreRel_closureRemaining
    {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Store Host} {b : Store Unit}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (remaining : Nat) :
    HostedStoreRel n T start g world0 dispatch descriptors lowInv
      { a with host := { a.host with closureRemaining := remaining } } b := by
  cases rel with
  | mk store startBase startLe releasedAbove frontier pageAlign zeroTail cap separate distinct globals world low dispatchEq descriptorsEq noFailure =>
    exact ⟨⟨store.memory, store.lists, store.frontier⟩, startBase, startLe, releasedAbove,
      frontier, pageAlign, zeroTail, cap, separate, distinct, globals, world, low, dispatchEq,
      descriptorsEq, noFailure⟩

/-- Structural separation of the two resident closure-application globals
`(objGlobal, remGlobal)` from the heap frontier `g` and all mapped source
globals `T.global i`. -/
structure ClosureGlobalsSeparate (T : Table) (g objGlobal remGlobal : Nat)
    (a : Store Host) (b : Store Unit) : Prop where
  objInBounds : ∃ v, b.globals.globals[objGlobal]? = some v
  remInBounds : ∃ v, b.globals.globals[remGlobal]? = some v
  objNeFront : objGlobal ≠ g
  remNeFront : remGlobal ≠ g
  objNeRem : objGlobal ≠ remGlobal
  objSeparate : ∀ i, T.live i → i < a.globals.globals.length → T.global i ≠ objGlobal
  remSeparate : ∀ i, T.live i → i < a.globals.globals.length → T.global i ≠ remGlobal

theorem ClosureGlobalsIdle.toSeparate {T : Table} {g objGlobal remGlobal : Nat}
    {a : Store Host} {b : Store Unit}
    (idle : ClosureGlobalsIdle T g objGlobal remGlobal a b) :
    ClosureGlobalsSeparate T g objGlobal remGlobal a b where
  objInBounds := ⟨.i32 0, idle.objZero⟩
  remInBounds := idle.remInBounds
  objNeFront := idle.objNeFront
  remNeFront := idle.remNeFront
  objNeRem := idle.objNeRem
  objSeparate := idle.objSeparate
  remSeparate := idle.remSeparate

theorem ClosureGlobalsSeparate.toIdle {T : Table} {g objGlobal remGlobal : Nat}
    {a : Store Host} {b : Store Unit}
    (sep : ClosureGlobalsSeparate T g objGlobal remGlobal a b)
    (hZero : b.globals.globals[objGlobal]? = some (.i32 0)) :
    ClosureGlobalsIdle T g objGlobal remGlobal a b where
  objZero := hZero
  remInBounds := sep.remInBounds
  objNeFront := sep.objNeFront
  remNeFront := sep.remNeFront
  objNeRem := sep.objNeRem
  objSeparate := sep.objSeparate
  remSeparate := sep.remSeparate

theorem hostedStoreRel_setClosureGlobals {n : Wasm.Module} {T : Table}
    {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Store Host} {b : Store Unit} {gs' : List Value}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (hFront : gs'[g]? = b.globals.globals[g]?)
    (hMap : ∀ i, T.live i → i < a.globals.globals.length →
      gs'[T.global i]? = b.globals.globals[T.global i]?) :
    HostedStoreRel n T start g world0 dispatch descriptors lowInv
      (clearFailure a) { b with globals := { globals := gs' } } where
  store := {
    memory := rel.store.memory
    lists := rel.store.lists
    frontier := by rw [hFront]; exact rel.store.frontier
  }
  startBase := rel.startBase
  startLe := rel.startLe
  releasedAbove := rel.releasedAbove
  frontier := rel.frontier
  pageAlign := rel.pageAlign
  zeroTail := rel.zeroTail
  cap := rel.cap
  separate := rel.separate
  distinct := rel.distinct
  globals := fun i v alive hAt => by
    have hLt : i < a.globals.globals.length := (List.getElem?_eq_some_iff.mp hAt).1
    rw [hMap i alive hLt]
    exact rel.globals i v alive hAt
  world := rel.world
  low := rel.low
  dispatchEq := rel.dispatchEq
  descriptorsEq := rel.descriptorsEq
  noFailure := rfl

private theorem nextClosureGlobals_getElem?_ne {objGlobal remGlobal idx : Nat}
    {gs : List Value} {rem : UInt32}
    (hNeObj : idx ≠ objGlobal) (hNeRem : idx ≠ remGlobal) :
    (nextClosureGlobals objGlobal remGlobal gs rem)[idx]? = gs[idx]? := by
  unfold nextClosureGlobals
  split
  · rw [List.getElem?_set_ne hNeRem.symm, List.getElem?_set_ne hNeObj.symm,
      List.getElem?_set_ne hNeRem.symm]
  · rw [List.getElem?_set_ne hNeRem.symm]

theorem hostedStoreRel_nextClosureGlobals {n : Wasm.Module} {T : Table}
    {start g world0 objGlobal remGlobal : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Store Host} {b : Store Unit} {rem : UInt32}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (sep : ClosureGlobalsSeparate T g objGlobal remGlobal a b) :
    HostedStoreRel n T start g world0 dispatch descriptors lowInv
      (clearFailure a)
      { b with globals := { globals := nextClosureGlobals objGlobal remGlobal b.globals.globals rem } } :=
  hostedStoreRel_setClosureGlobals rel
    (nextClosureGlobals_getElem?_ne sep.objNeFront.symm sep.remNeFront.symm)
    (fun i alive hLt =>
      nextClosureGlobals_getElem?_ne (sep.objSeparate i alive hLt) (sep.remSeparate i alive hLt))

/-- The active application depends on the host and the two runtime cells.
The header predicate distinguishes the cases of the last projection. -/
def ClosureSnapshot (eligible : Header → Prop) (host : Host)
    (object remaining : Option Value) (justified : UInt32 → Prop) : Prop :=
  ∃ (app : ClosureApplication) (bits rem : UInt32) (md : ClosureMetadata),
    host.closureApplication? = some app ∧
    object = some (.i32 bits) ∧
    remaining = some (.i32 rem) ∧
    rem ≠ 0 ∧
    rem.toNat = host.closureRemaining ∧
    app.object = Word32.ofUInt32 bits ∧
    app.function = md.function ∧
    app.arity = md.arity ∧
    app.captureKinds = md.captureKinds ∧
    app.captures.size = md.fixed ∧
    readClosureMetadata host.runtime.heap host.closureDispatch
      host.closureDescriptors (Word32.ofUInt32 bits) = .ok md ∧
    eligible md.header ∧
    justified bits ∧
    ∀ idx ak lane,
      idx < md.captureKinds.size →
      md.captureKinds[idx]? = some ak →
      app.captures[idx]? = some lane →
      host.runtime.heap.memory.readClosureCapture
        (closureCaptureAddress (Word32.ofUInt32 bits).value idx) ak = .ok lane

def ActivePersistentClosureApp (objGlobal remGlobal : Nat)
    (a : Store Host) (b : Store Unit) : Prop :=
  ClosureSnapshot (fun h => h.persistent = true) a.host
    b.globals.globals[objGlobal]? b.globals.globals[remGlobal]?
    (fun bits => ClosureJustified a [.i32 bits])

/-- An application can be idle or have projections pending. -/
structure ClosureAppStateFor (eligible : Header → Prop)
    (T : Table) (g objGlobal remGlobal : Nat) (a : Store Host) (b : Store Unit) : Prop where
  sep : ClosureGlobalsSeparate T g objGlobal remGlobal a b
  state : (b.globals.globals[objGlobal]? = some (.i32 0) ∧ a.host.closureRemaining = 0) ∨
    ClosureSnapshot eligible a.host b.globals.globals[objGlobal]? b.globals.globals[remGlobal]?
      (fun bits => ClosureJustified a [.i32 bits])

abbrev ClosureAppPersistentState := ClosureAppStateFor (fun h => h.persistent = true)

/-- A shared closure keeps a positive reference count after the matcher.
Like a persistent closure it survives the final projection. -/
def SurvivesProjection (h : Header) : Prop :=
  h.persistent = true ∨ h.refCount ≠ 0

theorem ClosureGlobalsIdle.toPersistentState {T : Table} {g objGlobal remGlobal : Nat}
    {a : Store Host} {b : Store Unit}
    (idle : ClosureGlobalsIdle T g objGlobal remGlobal a b)
    (zero : a.host.closureRemaining = 0) :
    ClosureAppPersistentState T g objGlobal remGlobal a b :=
  ⟨idle.toSeparate, .inl ⟨idle.objZero, zero⟩⟩

private theorem readClosureCaptures_getElem :
    ∀ (s : MemoryState) (obj : Word32) (base : Nat) (ks : List AbiKind) (lanes : List LaneValue),
      readClosureCaptures s obj base ks = .ok lanes →
      lanes.length = ks.length ∧
      ∀ idx ak lane,
        ks[idx]? = some ak →
        lanes[idx]? = some lane →
        s.memory.readClosureCapture (closureCaptureAddress obj.value (base + idx)) ak = .ok lane
  | _, _, _, [], lanes, h => by
    simp only [readClosureCaptures, Except.ok.injEq] at h
    subst lanes
    exact ⟨rfl, fun _ _ _ hk _ => by simp at hk⟩
  | s, obj, base, k :: ks, lanes, h => by
    unfold readClosureCaptures at h
    cases hRd : s.memory.readClosureCapture (closureCaptureAddress obj.value base) k with
    | error e => simp [hRd, liftMemory, Bind.bind, Except.bind] at h
    | ok l =>
      simp only [hRd, liftMemory, Bind.bind, Except.bind] at h
      cases hRest : readClosureCaptures s obj (base + 1) ks with
      | error e => simp [hRest] at h
      | ok ls =>
        simp only [hRest, pure, Except.pure, Except.ok.injEq] at h
        subst lanes
        obtain ⟨hLen, hIH⟩ := readClosureCaptures_getElem s obj (base + 1) ks ls hRest
        refine ⟨by simp [hLen], fun idx ak lane hk hl => ?_⟩
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hl
          subst ak lane
          simpa using hRd
        | succ idx =>
          simp only [List.getElem?_cons_succ] at hk hl
          have hStep := hIH idx ak lane hk hl
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hStep

end FirTalos.Linking
