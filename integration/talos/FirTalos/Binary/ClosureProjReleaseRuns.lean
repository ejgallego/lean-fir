module

public import FirTalos.Binary.LinkerClosureRead
public import FirTalos.Binary.ClosureReleaseCode
public import FirTalos.ConcreteResidentRelease
import all FirTalos.Binary.LinkerClosureRead
import all Fir.Wasm.Emit.ResidentRuntime

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
  FirTalos.ExecSteps FirTalos.ResidentUnbox
open Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open FirTalos.Concrete.ResidentRelease
open private closureHeader_facts from FirTalos.Binary.LinkerClosureRead
open FirTalos.Linking (closureHeapProgram)
open private equalsConst loadFlags requireFlag liveClosureBody checkedProjectionOffset
  checkedClosureWord
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (clearClosureApplication)
open Fir.Wasm.Emit.ResidentRuntime (ClosureApplicationGlobals ClosureApplicationGlobals.mk
  ClosureApplicationGlobals.object ClosureApplicationGlobals.remaining closureHeapBody
  requireActiveClosureApplication finishClosureProjection closureProjectionSuffix?
  closureProjectionFunction)
open Fir.Wasm.Emit.ResidentRuntime (offset)

/-- A final linked projection of an exclusive closure runs the emitted release
body and recycler, clears both closure-application globals, and returns the
typed capture. The recycler call supplies the host-specific execution premise. -/
theorem closureProj_linked_releasing_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {objGlobal remGlobal : Nat}
    {index idx recycler : Nat} {result actualKind : AbiKind}
    {f : Fir.Wasm.Function} {g : Wasm.Function} {s : MemoryState} {b : Store Unit}
    {bits : UInt32} {mem : Wasm.Mem} {hdr : Header} {lane : LaneValue} {tail : List Value}
    (memRel : ResidentMemoryRel s b.mem)
    (emitted : closureProjectionFunction (ClosureApplicationGlobals.mk objGlobal remGlobal) true
      index result true = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some g)
    (hDist : objGlobal ≠ remGlobal)
    (hObjG : b.globals.globals[objGlobal]? = some (.i32 bits))
    (hRemG : b.globals.globals[remGlobal]? = some (.i32 1))
    (hHdr : readClosureHeader s (Word32.ofUInt32 bits) = .ok hdr)
    (pers : hdr.persistent = false)
    (zero : hdr.refCount = 0)
    (hRef : actualKind.refines result = true)
    (hRead : s.memory.readClosureCapture
      (closureCaptureAddress (Word32.ofUInt32 bits).value index) actualKind = .ok lane)
    (target : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recycler)
    (call : TerminatesWith {} n recycler
      { b with
        globals := { globals := b.globals.globals.set remGlobal (.i32 0) }
        mem := releaseHeaderMemory b.mem bits }
      [.i32 bits]
      (fun st out =>
        st = { b with
          globals := { globals := b.globals.globals.set remGlobal (.i32 0) }
          mem := mem } ∧ out = [])) :
    TerminatesWith {} n idx b (.i32 bits :: tail)
      (fun final values =>
        final = { b with
          globals := { globals := nextClosureGlobals objGlobal remGlobal b.globals.globals 1 }
          mem := mem } ∧
        values = physicalOfLane lane :: tail) := by
  obtain ⟨hOffLt, releaseProg, hReleaseInst, hBody⟩ :=
    closureProjLinked_adapted emitted adapted
  obtain ⟨_, _, hP, hR, hL, _⟩ := closureProjectionFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have params : g.params.length = 1 := by rw [paramsEq, hP]; rfl
  have locals_ : g.locals.map Wasm.ValueType.zero = [Wasm.ValueType.zero (FirTalos.abiKind result)] := by
    rw [localsEq, hL]; rfl
  have results : g.results.length = 1 := by rw [resultsEq, hR]; rfl
  have obj : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) objectParam = some 0 := by
    rw [hP, hL]
    cases result <;> simp [FirTalos.findFVar?]
  have releaseAdapted := closureRelease_adapted (labels := [none, none, none]) obj target
  have hReleaseProg : releaseProg = closureReleaseProgram recycler :=
    Except.ok.inj (hReleaseInst.symm.trans releaseAdapted)
  obtain ⟨hCls, _, _, hLive, hKind, _, _, _⟩ := closureHeader_facts hHdr
  have hChecks := heapWord_checks hCls
  have hw := liveHeaderWords_of_readLiveHeader memRel hLive
  have hLiveMem := liveHeaderMem_of_readLiveHeader memRel hLive
  have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
    simp [Word32.ofUInt32]
  rw [hWordEq] at hw hLiveMem
  have hObjLt : objGlobal < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp hObjG).1
  have hRemLt : remGlobal < b.globals.globals.length :=
    (List.getElem?_eq_some_iff.mp hRemG).1
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, closureProjLinkedProgram, closureHeapProgram, List.cons_append,
    hReleaseProg]
  -- The function requires the matching object and a positive remaining count.
  simp only [Wasm.wp_globalGet_cons, hObjG, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ite_true, List.getElem?_cons_zero,
    Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  simp only [Wasm.wp_nil, Wasm.wp_globalGet_cons, hRemG, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, show (1 : UInt32) ≠ 0 from by decide, ite_false]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_nil]
  -- Validate the live header and load the capture lane before decrementing.
  refine closureProj_linked_capture_prefix hw hChecks.2.1 hChecks.2.2 hKind
    memRel hRef hOffLt hRead ?_
  have hOne : (1 : UInt32) - 1 = 0 := by decide
  have hGs1Rem : (b.globals.globals.set remGlobal (.i32 0))[remGlobal]? =
      some (.i32 0) := List.getElem?_set_self hRemLt
  simp only [Wasm.wp_globalGet_cons, hRemG, Wasm.wp_const_cons, Wasm.wp_sub_cons,
    hOne, Wasm.wp_globalSet_cons, Wasm.wp_globalGet_cons, hGs1Rem,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  have hBnd := hLiveMem.bound
  obtain ⟨fl, hFlRead, _, hFlPers⟩ := hLiveMem.flags
  have hFlBnd : ¬ (bits.toNat + (UInt32.ofNat (4 * 1)).toNat + 4 > b.mem.pages * 65536) := by
    have : (UInt32.ofNat (4 * 1)).toNat = 4 := rfl
    rw [this]; unfold headerBytes wasmPageBytes at hBnd; omega
  have hRcBnd : ¬ (bits.toNat + (UInt32.ofNat (4 * 2)).toNat + 4 > b.mem.pages * 65536) := by
    have : (UInt32.ofNat (4 * 2)).toNat = 8 := rfl
    rw [this]; unfold headerBytes wasmPageBytes at hBnd; omega
  have hFlagsNotPersistent : fl &&& persistentFlag ≠ persistentFlag := by
    intro hPersBit
    have hPersistent : hdr.persistent = true := hFlPers.mp hPersBit
    rw [pers] at hPersistent
    cases hPersistent
  have hLoc0 : (⟨[.i32 bits], [physicalOfLane lane], []⟩ : Wasm.Locals).get 0 =
      some (.i32 bits) := rfl
  let bZero : Store Unit :=
    { b with globals := { globals := b.globals.globals.set remGlobal (.i32 0) } }
  have hCall : TerminatesWith {} n recycler
      { bZero with mem := releaseHeaderMemory bZero.mem bits }
      [.i32 bits] (fun st out => st = { bZero with mem := mem } ∧ out = []) := by
    simpa [bZero] using call
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hFlBnd, ite_false]
  change Wasm.wp n (.const persistentFlag :: _) _ _
    { params := [.i32 bits], locals := [physicalOfLane lane],
      values := [.i32 (b.mem.read32 (bits + UInt32.ofNat headerFlagsOffset))] } {}
  rw [hFlRead]
  simp only [Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [UInt32.and_comm]
  simp only [Wasm.wp_eq_cons, hFlagsNotPersistent, ite_false]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hRcBnd, ite_false]
  change Wasm.wp n (.const 0 :: _) _ _
    { params := [.i32 bits], locals := [physicalOfLane lane],
      values := [.i32 (b.mem.read32 (bits + UInt32.ofNat headerRefCountOffset))] } {}
  rw [hLiveMem.refCount, zero]
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  refine wp_closureRelease hLoc0 rfl ?_ hCall ?_
  · exact hLiveMem.bound
  · have hGs0Obj :
        (b.globals.globals.set remGlobal (.i32 0))[objGlobal]? = some (.i32 bits) := by
      rw [List.getElem?_set_ne hDist.symm]; exact hObjG
    have hGsRemAfterObj :
        ((b.globals.globals.set remGlobal (.i32 0)).set objGlobal (.i32 0))[remGlobal]? =
          some (.i32 0) := by
      rw [List.getElem?_set_ne hDist]
      exact List.getElem?_set_self hRemLt
    simp only [Wasm.wp_nil, Wasm.wp_const_cons, Wasm.wp_globalSet_cons,
      Wasm.wp_const_cons, Wasm.wp_globalSet_cons,
      Wasm.Locals.get, Wasm.wp_ret_cons,
      FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params,
      results, nextClosureGlobals]
    rw [hGs0Obj, hGsRemAfterObj]
    simp

end FirTalos.Linking
