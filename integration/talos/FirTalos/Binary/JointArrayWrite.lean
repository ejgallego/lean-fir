import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.ArrayPushSignature
import FirTalos.Binary.ArraySlotRead
import FirTalos.Binary.JointArrayAllocCore
import FirTalos.Binary.JointArrayRead
import FirTalos.Binary.JointStringRead
import FirTalos.Binary.JointTable
import FirTalos.Binary.LinkerArrayWrite
import FirTalos.Binary.LinkerArrayWriteFull
import FirTalos.Binary.RegionHeader
import Fir.Compiler.ArrayWriteHost

/-! Linked Array.push write preservation, installation, and marked-OOM steps. -/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayWrite

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.HelperExports FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.LinkerArrayWrite FirTalos.Binary.LinkerArrayWriteFull
open FirTalos.Linking.Joint.ArrayAlloc
open FirTalos.Linking.Joint.ArrayRead (NoOtherArraySteps noOtherArraySteps_planInvariant
  noOtherArraySteps_start)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.ResidentArrayReads (HeaderAt)
open FirTalos.Linker (HeapStart)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction allocateName oomTrapFunction oomTrapName oomFrontierMark)
open Fir.Wasm.Emit.ResidentReferenceCount (incrementOnceName)
open Fir.Wasm.Emit.ResidentRelease (decrementOnceName)

open private applyStep isTailCallStep callSiteRewritesForStep callSitePolicyForStep
  from Fir.Wasm.Emit.ResidentLinker
open private internalizeSelected_trusted_decomp mem_selectedHelperNames_of_mem
  from FirTalos.Binary.LinkerArrayWrite
open private array_step_requires_core_names from FirTalos.Binary.JointArrayAllocCore
open private readResidentArrayHeader_of_facts from Fir.Compiler.ArrayWriteHost

/-- Every out-of-line Array declaration has its primary helper in the helper family. -/
theorem ArrayWriteOutOfLineDecl.helpers {n : Name} (h : ArrayWriteOutOfLineDecl n) :
    arrayWriteHelper n ∈ arrayWriteOwnHelpers n := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [arrayWriteHelper, arrayWriteOwnHelpers]

/-- A call to an owned out-of-line Array write becomes one call to its resident helper. -/
def arrayWriteOutOfLineMake (owns : Name → Prop) : Make := fun _ t p fs =>
  ∃ n, t = .declaration n ∧ owns n ∧
    p = [.call (.declaration (arrayWriteHelper n).name)] ∧ fs = [arrayWriteHelper n]

/-- The wrapper and every selected secondary helper are rooted by the
same installation. In particular, both constructors reach allocateEmpty. -/
private theorem arrayWrite_rooted {n : Name}
    (hDecl : ArrayWriteOutOfLineDecl n) {m out : FwModule}
    (ok : applyStep false .arraysTrustedAvailable m = .ok out)
    (hHas : Has out.functions (arrayWriteOwnHelpers n)) :
    ∀ u ∈ arrayWriteOwnHelpers n, Rooted out.functions u := by
  obtain ⟨hAlloc, hOom, hRec, hInc, hDec⟩ := array_step_requires_core_names ok
  intro u hu
  have hInv := arrayWriteOwnHelpers_invariants (.inl hDecl) u hu
  have hAE : ∀ (hIn : allocateEmptyFn ∈ arrayWriteOwnHelpers n),
      ∃ g ∈ out.functions, g.name = ResidentArray.allocateEmptyName := fun hIn =>
    let ⟨g, hG, hS⟩ := hHas allocateEmptyFn hIn; ⟨g, hG, hS.name⟩
  have hSE : ∀ (hIn : swapElementsFn ∈ arrayWriteOwnHelpers n),
      ∃ g ∈ out.functions, g.name = ResidentArray.swapElementsName := fun hIn =>
    let ⟨g, hG, hS⟩ := hHas swapElementsFn hIn; ⟨g, hG, hS.name⟩
  refine ⟨hHas u hu, hInv.settled, ?_, hInv.helper, hInv.real⟩
  rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl
  · change u ∈ [emptyWithCapacityFn, allocateEmptyFn] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact emptyWithCapacityFn_callees.imp (fun _ h => by
        rcases h with rfl | rfl
        · exact hOom
        · exact hAE (by change allocateEmptyFn ∈ [emptyWithCapacityFn, allocateEmptyFn]; simp)) _
    · exact allocateEmptyFn_callees.imp (fun _ h => by
        rcases h with rfl | rfl
        · exact hOom
        · exact hAlloc) _
  · change u ∈ [mkEmptyFn, allocateEmptyFn] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact mkEmptyFn_callees.imp (fun _ h => by
        rcases h with rfl | rfl
        · exact hOom
        · exact hAE (by change allocateEmptyFn ∈ [mkEmptyFn, allocateEmptyFn]; simp)) _
    · exact allocateEmptyFn_callees.imp (fun _ h => by
        rcases h with rfl | rfl
        · exact hOom
        · exact hAlloc) _
  · change u ∈ [pushTrustedFn] at hu; rw [List.mem_singleton.mp hu]
    exact pushTrustedFn_callees.imp (fun _ h => by
      rcases h with rfl | rfl | rfl | rfl <;> assumption) _
  · change u ∈ [usetTrustedFn] at hu; rw [List.mem_singleton.mp hu]
    exact usetTrustedFn_callees.imp (fun _ h => by
      rcases h with rfl | rfl | rfl | rfl <;> assumption) _
  · change u ∈ [popTrustedFn] at hu; rw [List.mem_singleton.mp hu]
    exact popTrustedFn_callees.imp (fun _ h => by
      rcases h with rfl | rfl | rfl | rfl <;> assumption) _
  · change u ∈ [swapTrustedFn, swapElementsFn] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact swapTrustedFn_callees.imp (fun _ h => by
        rcases h with rfl | rfl | rfl | rfl
        · exact hSE (by simp [arrayWriteOwnHelpers])
        · exact hOom
        · exact hAlloc
        · exact hInc) _
    · exact swapElementsFn_callees.imp (fun _ h => h.elim) _

section
open FirTalos.Linking.Joint.StringRead
open Fir.Wasm.Emit.BinaryNames (prepare)

private def PreArrayStep (s : ResidentLinker.Step) : Prop :=
  s ∈ ResidentLinker.commonSteps.toList ∨ PreArrayFamilyStep s

private theorem array_plan {n : Name} (decl : ArrayWriteOutOfLineDecl n) :
    ImportPlan n (arrayWriteOwnHelpers n) .arraysTrustedAvailable PreArrayStep where
  plain := rfl
  uncached := nofun
  keep := by
    intro step before m out imp ok
    rcases before with earlier | earlier
    · have outside : OutsideCommon n := by
        rcases decl with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold OutsideCommon <;> decide
      exact common_keeps_import outside earlier imp ok
    · have outside : OutsideNumeric n := by
        rcases decl with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold OutsideNumeric <;> decide +kernel
      exact preArrayFamily_keeps_import outside earlier imp ok
  install := by
    intro m out imp ok
    rcases arraysTrustedAvailable_outOfLine_installs decl ok with ⟨_, absent⟩ | ⟨_, has⟩
    · obtain ⟨row, inside, key⟩ := imp
      obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp inside
      have present : m.imports.any (·.declaration? == some n) = true :=
        Array.any_eq_true.mpr ⟨i, lt, by simp [Fir.Wasm.Import.declaration?, key]⟩
      rw [present] at absent
      cases absent
    · exact arrayWrite_rooted decl ok has

/-- Only the helper group of the called declaration is required. The same
proof works for both constructors and for writes with secondary helpers. -/
theorem compiled_arrayWriteOwnHelpers_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import} {n : Name}
    (decl : ArrayWriteOutOfLineDecl n)
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external n) :
    Kept art.linked.functions (arrayWriteOwnHelpers n) := by
  have quiet : n ≠ ResidentPanicReport.panicFunction.name := by
    rcases decl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hSplitArr : (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((ResidentLinker.availableCommonSteps (prepare art.source)).toList ++
        [.numericAvailable, .bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable]) ++
      .arraysTrustedAvailable ::
      [.byteArraysTrustedAvailable, .natModAvailable, .natShiftAvailable, .platformAvailable,
       .usizeAvailable, .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] := by
    simp [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.closedApplicationFamilySteps,
      Array.toList_append, List.append_assoc]
  have hPreAll : ∀ st ∈ (ResidentLinker.availableCommonSteps (prepare art.source)).toList ++
      [.numericAvailable, .bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable],
      PreArrayStep st := by
    intro st hst
    rcases List.mem_append.mp hst with hC | hF
    · left
      unfold ResidentLinker.availableCommonSteps at hC
      exact Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hC)).1
    · right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl <;> simp [PreArrayFamilyStep]
  exact (array_plan decl).compiled (arrayWriteOwnHelpers_invariants (.inl decl)) quiet
    ⟨_, _, hSplitArr, hPreAll⟩ compiled srcAt key

end

/-- The trusted available step installs every owned out-of-line Array helper and preserves calls. -/
def arrayWriteOutOfLineInstalled (owns : Name → Prop)
    (clean : ∀ {n}, owns n → ArrayWriteOutOfLineDecl n) :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ owns n)
      (arrayWriteOutOfLineMake owns) :=
  .of_steps NoOtherArraySteps (fun _ _ _ => True) noOtherArraySteps_planInvariant (fun _ => .any)
    (fun ok install front => ⟨noOtherArraySteps_start ok install front, trivial⟩)
    (by
      rintro source _ ⟨n, rfl, hOwn⟩ s hNC hPlain ss m out hReady ok
      have hDecl := clean hOwn
      by_cases hArr : s = .arraysTrustedAvailable
      · subst hArr
        rcases arraysTrustedAvailable_outOfLine_installs hDecl ok with ⟨hSame, _⟩ | ⟨hCall, hHas⟩
        · refine ⟨_, .inl rfl, fun i f at_ cf => ?_⟩
          obtain ⟨g, atg, sl⟩ := hSame i f at_
          exact ⟨g, atg, (sl cf).2⟩
        · have hRoot := arrayWrite_rooted hDecl ok hHas
            (arrayWriteHelper n) (ArrayWriteOutOfLineDecl.helpers hDecl)
          have hNameEq : (arrayWriteHelper n).name = ResidentArray.externalName n := by
            rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          refine ⟨[.call (.declaration (arrayWriteHelper n).name)],
            .inr ⟨[arrayWriteHelper n], ⟨n, rfl, hOwn, rfl, rfl⟩,
              by simpa using hRoot, by simp [Calls, CallsOne]⟩,
            fun i fn at_ cf => ?_⟩
          obtain ⟨g, atg, sl⟩ := hCall i fn at_
          rw [← hNameEq] at sl
          exact ⟨g, atg, (sl cf).2⟩
      · have hNoOther := hReady s (List.mem_cons_self ..)
        have hSame := arrayWrite_other_step_slots_id (.inl hDecl) hNC hPlain
          hNoOther.1 hNoOther.2.1 hNoOther.2.2 hArr ok
        refine ⟨_, .inl rfl, fun i f at_ cf => ?_⟩
        obtain ⟨g, atg, sl⟩ := hSame i f at_
        exact ⟨g, atg, (sl cf).2⟩)
    (by
      rintro _ _ _ _ _ _ ⟨n, _, _, _, rfl⟩ _ hHead
      exact hHead (arrayWriteHelper n) rfl)

section StoreViewInPlace

private theorem mask_255_toUInt8 (v : UInt32) : (v &&& 255).toUInt8 = v.toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.reduceToNat]
  rw [show (255 : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private theorem byte32_eq_write32_byte {mem : Wasm.Mem} {off : Nat} {val : UInt32} {r : Nat}
    (hFit : off + 4 ≤ UInt32.size) (hr : r < 4) :
    (mem.write32 (UInt32.ofNat off) val).bytes (off + r) = LinearMemory.byte32 val (8 * r) := by
  have hBase : (UInt32.ofNat off).toNat = off := UInt32.toNat_ofNat_of_lt' (by omega)
  unfold Wasm.Mem.write32 LinearMemory.byte32
  dsimp only
  interval_cases r
  · rw [Nat.add_zero, hBase]
    simp only [↓reduceIte, mask_255_toUInt8]
    rfl
  · rw [hBase]
    simp only [show ¬ (off + 1 = off) by omega, ↓reduceIte, mask_255_toUInt8]
    rfl
  · rw [hBase]
    simp only [show ¬ (off + 2 = off) by omega, show ¬ (off + 2 = off + 1) by omega,
      ↓reduceIte, mask_255_toUInt8]
    rfl
  · rw [hBase]
    simp only [show ¬ (off + 3 = off) by omega, show ¬ (off + 3 = off + 1) by omega,
      show ¬ (off + 3 = off + 2) by omega, ↓reduceIte, mask_255_toUInt8]
    rfl

private theorem getElem?_of_readByte_eq {m1 m2 : LinearMemory} {x : Nat}
    (hSz : m1.size = m2.size) (h : m1.readByte x = m2.readByte x) : m1[x]? = m2[x]? := by
  unfold LinearMemory.readByte at h
  by_cases hx : x < m1.size
  · have hx2 : x < m2.size := by omega
    rw [Array.getElem?_eq_getElem hx, Array.getElem?_eq_getElem hx2] at h ⊢
    exact congrArg some (Except.ok.inj h)
  · have hx2 : ¬ (x < m2.size) := by omega
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hx), Array.getElem?_eq_none (Nat.le_of_not_lt hx2)]

private theorem getElem?_of_readByte_ok {m : LinearMemory} {x : Nat} {b : UInt8}
    (h : m.readByte x = .ok b) : m[x]? = some b := by
  unfold LinearMemory.readByte at h
  cases hA : m[x]? with
  | none => rw [hA] at h; cases h
  | some v => rw [hA] at h; cases h; rfl

private theorem replaceHeap_replaceHeap (aH : Store Host) (s1 s2 : MemoryState) :
    replaceHeap (replaceHeap aH s1) s2 = replaceHeap aH s2 := by
  simp [replaceHeap, clearFailure]

private theorem storeView_same_heap {start g : Nat} {a1 a2 : Store Host} {b : Store Unit}
    (sv : StoreView start g a1 b) (hEq : a2.host.runtime.heap = a1.host.runtime.heap) :
    StoreView start g a2 b :=
  ⟨hEq ▸ sv.memory, hEq ▸ sv.lists, hEq ▸ sv.frontier⟩

private theorem writeResidentArrayElementRaw_ok_mem {s s1 : MemoryState} {a val : Word32} {k : Nat}
    (hW : writeResidentArrayElementRaw s a k val = .ok s1) :
    ∃ m1, s.memory.writeUInt32 (a.value + headerBytes + 4 * k) (UInt32.ofNat val.value) = .ok m1 ∧
      s1 = { s with memory := m1 } := by
  unfold writeResidentArrayElementRaw at hW
  simp only [bind, Except.bind] at hW
  cases hH : readResidentArrayHeader s a with
  | error _ => rw [hH] at hW; cases hW
  | ok hdr' =>
    rw [hH] at hW
    by_cases hLt : k < hdr'.aux1.toNat
    · simp only [hLt, ↓reduceIte, liftMemory, LinearMemory.writeWord32] at hW
      cases hWM : s.memory.writeUInt32 (a.value + headerBytes + target.semanticSlotBytes * k) (UInt32.ofNat val.value) with
      | error _ => rw [hWM] at hW; cases hW
      | ok m1 => rw [hWM] at hW; cases hW; exact ⟨m1, hWM, rfl⟩
    · simp only [hLt, ↓reduceIte] at hW; cases hW

/-- **Shared in-place 32-bit write `StoreView` + `NoAlloc` preservation lemma:**
Any single 32-bit write at `off` inside a live heap object `[a.value, a.value + hdr.allocationBytes.toNat)`
(where `a` is live in `MemRel true tables h s am`) preserves `StoreView start g`, `NoAlloc start`,
and `ZeroTail` unconditionally! Used by all 5 exclusive mutating `Array` ops (`swap`, `push`
in-place, `pop` exclusive size decrement, `uset` exclusive store, and inline `set` exclusive store). -/
theorem storeView_after_inPlace_write32 {start g off : Nat} {tables : ClosureTables}
    {h : Spec.Heap .bits32} {am : AddrMap} {l : Spec.Location} {c : Spec.HeapCell .bits32}
    {a : Word32} {hdr : Header} {val : UInt32} {aH : Store Host} {b : Store Unit}
    {memS' : LinearMemory}
    (sv : StoreView start g aH b)
    (hBase : heapBase ≤ start)
    (memRel : MemRel true tables h aH.host.runtime.heap am)
    (hCell : h[l]? = some c) (hLive : c.live = true) (hMap : am l = some a)
    (hRead : aH.host.runtime.heap.readLiveHeader a = .ok hdr)
    (hLo : a.value ≤ off) (hHi : off + 4 ≤ a.value + hdr.allocationBytes.toNat)
    (hWriteS : aH.host.runtime.heap.memory.writeUInt32 off val = .ok memS') :
    let s := aH.host.runtime.heap
    let s' : MemoryState := { s with memory := memS' }
    let mem' := b.mem.write32 (UInt32.ofNat off) val
    StoreView start g (replaceHeap aH s') { b with mem := mem' } ∧
    NoAlloc start s s' b.mem mem' ∧
    (UInt32.ofNat off).toNat + 4 ≤ b.mem.pages * wasmPageBytes := by
  dsimp only
  set s := aH.host.runtime.heap
  set s' : MemoryState := { s with memory := memS' }
  set mem' := b.mem.write32 (UInt32.ofNat off) val
  obtain ⟨u, hRelU, hMir⟩ := sv.memory
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr hRead
  have hLimit : a.value + hdr.allocationBytes.toNat ≤ s.heapCursor := by
    have := memRel.1.at_live hCell hLive hMap
    obtain ⟨hdr0, hR0, hL0, _, _⟩ := this
    cases Except.ok.inj (hRead.symm.trans hR0)
    exact hL0
  have hCurInS : s.heapCursor ≤ s.memory.size := memRel.1.frontier.cursorInBounds
  have hOffInS : off + 3 < s.memory.size := by omega
  have hOffInU : off + 3 < u.memory.size := Nat.lt_of_lt_of_le hOffInS hMir.size
  have hFitU32 : off + 4 ≤ UInt32.size := by
    have hLe := hRelU.size_le
    omega
  have hOffInPages : (UInt32.ofNat off).toNat + 4 ≤ b.mem.pages * wasmPageBytes := by
    rw [UInt32.toNat_ofNat_of_lt' (by omega), ← hRelU.size_eq]; omega
  obtain ⟨wMemS, hWSEq, hSzS, hS0, hS1, hS2, hS3, hSFrame⟩ :=
    LinearMemory.writeUInt32_spec s.memory off val hOffInS
  cases Except.ok.inj (hWriteS.symm.trans hWSEq)
  obtain ⟨uMem', hWUEq, hSzU, hU0, hU1, hU2, hU3, hUFrame⟩ :=
    LinearMemory.writeUInt32_spec u.memory off val hOffInU
  let u' : MemoryState := { u with memory := uMem' }
  have hRelU' : ResidentMemoryRel u' mem' := by
    refine ⟨by simpa [u', mem', hSzU] using hRelU.size_eq,
      by simpa [u', hSzU] using hRelU.size_le, fun x hx => ?_⟩
    have hxU : x < u.memory.size := by simpa [u', hSzU] using hx
    by_cases hIn : off ≤ x ∧ x < off + 4
    · have hR : x - off < 4 := by omega
      have hX : x = off + (x - off) := by omega
      have hEqByte : mem'.bytes x = LinearMemory.byte32 val (8 * (x - off)) := by
        conv => lhs; rw [hX]
        exact byte32_eq_write32_byte hFitU32 hR
      rw [hEqByte]
      have hGet : uMem'[x]? = some (LinearMemory.byte32 val (8 * (x - off))) := by
        conv => lhs; rw [hX]
        interval_cases (x - off)
        · exact getElem?_of_readByte_ok (by simpa using hU0)
        · exact getElem?_of_readByte_ok hU1
        · exact getElem?_of_readByte_ok hU2
        · exact getElem?_of_readByte_ok hU3
      have hx' : x < uMem'.size := by omega
      rw [Array.getElem?_eq_getElem hx'] at hGet
      exact (Option.some.inj hGet).symm
    · have hOut : x < off ∨ off + 4 ≤ x := by omega
      have hOutU32 : x < (UInt32.ofNat off).toNat ∨ (UInt32.ofNat off).toNat + 4 ≤ x := by
        rw [UInt32.toNat_ofNat_of_lt' (by omega)]; exact hOut
      rw [mem_write32_byte_outside hOutU32, hRelU.byte_eq x hxU]
      have hF := getElem?_of_readByte_eq hSzU (hUFrame x (by omega) (by omega) (by omega) (by omega))
      rw [Array.getElem?_eq_getElem (by simpa [u'] using hx), Array.getElem?_eq_getElem hxU] at hF
      exact (Option.some.inj hF).symm
  have hInObjS : InObject h am s s' := {
    size := hSzS
    cursor := rfl
    released := rfl
    bytes := .inr ⟨l, c, a, hdr, hCell, hLive, hMap, hRead, fun x hx =>
      getElem?_of_readByte_eq hSzS (hSFrame x (by omega) (by omega) (by omega) (by omega))⟩ }
  have hReadU : u.readLiveHeader a = .ok hdr := by
    have hAllocGe : headerBytes ≤ hdr.allocationBytes.toNat := hFacts.2.2.2.1
    refine readLiveHeader_of_bytes_eq (s₂ := u) hMir.size hRead fun p hp1 hp2 => ?_
    have hOwnP := hMir.own memRel.2.blocks hCell hLive hMap hRead (x := p) hp1 (by omega)
    have hLtPS : p < s.memory.size := by omega
    exact readByte_of_get (hMir.bytes p hOwnP hLtPS) hLtPS
  have hInObjU : InObject h am u u' := {
    size := hSzU
    cursor := rfl
    released := rfl
    bytes := .inr ⟨l, c, a, hdr, hCell, hLive, hMap, hReadU, fun x hx =>
      getElem?_of_readByte_eq hSzU (hUFrame x (by omega) (by omega) (by omega) (by omega))⟩ }
  have hSparesS := hInObjS.spares hMir memRel.2.blocks
  have hSparesU := hInObjU.spares_other hMir memRel.1 memRel.2.blocks
  have hShares : Shares (Mine start s) s'.memory u'.memory := by
    intro x ⟨hOwnX, hLtS⟩
    by_cases hIn : off ≤ x ∧ x < off + 4
    · have hX : x = off + (x - off) := by omega
      rw [hX]
      have hR : x - off < 4 := by omega
      interval_cases (x - off)
      · exact (getElem?_of_readByte_ok (by simpa [u'] using hU0)).trans
          (getElem?_of_readByte_ok (by simpa [s'] using hS0)).symm
      · exact (getElem?_of_readByte_ok hU1).trans (getElem?_of_readByte_ok hS1).symm
      · exact (getElem?_of_readByte_ok hU2).trans (getElem?_of_readByte_ok hS2).symm
      · exact (getElem?_of_readByte_ok hU3).trans (getElem?_of_readByte_ok hS3).symm
    · have hFS := getElem?_of_readByte_eq hSzS (hSFrame x (by omega) (by omega) (by omega) (by omega))
      have hFU := getElem?_of_readByte_eq hSzU (hUFrame x (by omega) (by omega) (by omega) (by omega))
      exact (hFU.trans (hMir.bytes x hOwnX hLtS)).trans hFS.symm
  have hValidU' : u'.FrontierInvariant := {
    cursorAligned := hMir.frontier.cursorAligned
    cursorInBounds := by simpa [u', hSzU] using hMir.frontier.cursorInBounds
    unusedZero := fun x hGe hLt => by
      have hCurU : u'.heapCursor = s.heapCursor := hMir.cursor
      have hOut : off ≠ x ∧ off + 1 ≠ x ∧ off + 2 ≠ x ∧ off + 3 ≠ x := by omega
      rw [show u'.memory = uMem' from rfl,
        getElem?_of_readByte_eq hSzU (hUFrame x hOut.1 hOut.2.1 hOut.2.2.1 hOut.2.2.2)]
      exact hMir.frontier.unusedZero x hGe (by simpa [u', hSzU] using hLt) }
  have hPos : 0 < s.heapCursor := by
    have := memRel.1.cursorPos; omega
  have hSV' := sv.spared hRelU hMir hPos hSparesS hSparesU hShares hRelU' hValidU' hBase
  have hQuiet := hSparesS.quiet hSparesU hRelU hRelU' (FirTalos.ResidentIncrement.SameTail.write32 hOffInPages)
  exact ⟨hSV', hQuiet, hOffInPages⟩

private theorem readByte_eq_of_readUInt32_eq {m1 m2 : LinearMemory} {p : Nat} {v : UInt32}
    (h1 : m1.readUInt32 p = .ok v) (h2 : m2.readUInt32 p = .ok v) (r : Nat) (hr : r < 4) :
    m1[p + r]? = m2[p + r]? := by
  have hExt : ∀ (m : LinearMemory), m.readUInt32 p = .ok v →
      m[p + r]? = some (LinearMemory.byte32 v (8 * r)) := by
    intro m hm
    unfold LinearMemory.readUInt32 at hm
    cases hb0 : m.readByte p with
    | error _ => rw [hb0] at hm; cases hm
    | ok b0 =>
      rw [hb0] at hm; dsimp only [Bind.bind, Except.bind] at hm
      cases hb1 : m.readByte (p + 1) with
      | error _ => rw [hb1] at hm; cases hm
      | ok b1 =>
        rw [hb1] at hm; dsimp only [Bind.bind, Except.bind] at hm
        cases hb2 : m.readByte (p + 2) with
        | error _ => rw [hb2] at hm; cases hm
        | ok b2 =>
          rw [hb2] at hm; dsimp only [Bind.bind, Except.bind] at hm
          cases hb3 : m.readByte (p + 3) with
          | error _ => rw [hb3] at hm; cases hm
          | ok b3 =>
            rw [hb3] at hm
            simp only [Pure.pure, Except.pure, Except.ok.injEq] at hm
            subst hm
            have hGet : ∀ q b, m.readByte q = .ok b → m[q]? = some b := by
              intro q b hq; unfold LinearMemory.readByte at hq
              cases hA : m[q]? with
              | none => rw [hA] at hq; cases hq
              | some x => rw [hA] at hq; cases hq; rfl
            have h0lt := b0.toNat_lt; have h1lt := b1.toNat_lt
            have h2lt := b2.toNat_lt; have h3lt := b3.toNat_lt
            have hSum : (b0.toUInt32 + b1.toUInt32 * 256 + b2.toUInt32 * 65536 +
                b3.toUInt32 * 16777216).toNat =
                b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 := by
              simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32, UInt32.reduceToNat]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hS0 : (UInt32.ofNat (8 * 0)).toNat % 32 = 0 := by decide
            have hS1 : (UInt32.ofNat (8 * 1)).toNat % 32 = 8 := by decide
            have hS2 : (UInt32.ofNat (8 * 2)).toNat % 32 = 16 := by decide
            have hS3 : (UInt32.ofNat (8 * 3)).toNat % 32 = 24 := by decide
            interval_cases r
            · rw [Nat.add_zero, hGet _ _ hb0]; apply congrArg some
              apply UInt8.toNat_inj.mp
              rw [LinearMemory.byte32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hSum, hS0,
                Nat.shiftRight_eq_div_pow]; omega
            · rw [hGet _ _ hb1]; apply congrArg some
              apply UInt8.toNat_inj.mp
              rw [LinearMemory.byte32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hSum, hS1,
                Nat.shiftRight_eq_div_pow]; omega
            · rw [hGet _ _ hb2]; apply congrArg some
              apply UInt8.toNat_inj.mp
              rw [LinearMemory.byte32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hSum, hS2,
                Nat.shiftRight_eq_div_pow]; omega
            · rw [hGet _ _ hb3]; apply congrArg some
              apply UInt8.toNat_inj.mp
              rw [LinearMemory.byte32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hSum, hS3,
                Nat.shiftRight_eq_div_pow]; omega
  exact (hExt m1 h1).trans (hExt m2 h2).symm

private theorem header_write_aux1_eq_writeUInt32 {mem memH m2 : LinearMemory} {a : Word32}
    {hdr : Header} {newAux1 : UInt32}
    (hIn : a.value + headerBytes ≤ mem.size)
    (hExact : hdr.ExactWords mem a)
    (hWH : Header.write mem a { hdr with aux1 := newAux1 } = .ok memH)
    (hWM : mem.writeUInt32 (a.value + headerAux1Offset) newAux1 = .ok m2) :
    memH = m2 := by
  have hAuxIn : a.value + headerAux1Offset + 3 < mem.size := by
    unfold headerBytes headerAux1Offset at *; omega
  obtain ⟨m2', hWM', hSz2, _, _, _, _, hFr2⟩ :=
    LinearMemory.writeUInt32_spec mem (a.value + headerAux1Offset) newAux1 hAuxIn
  cases Except.ok.inj (hWM.symm.trans hWM')
  obtain ⟨memH', hWH', hPostH⟩ := Header.write_spec mem a { hdr with aux1 := newAux1 } hIn
  cases Except.ok.inj (hWH.symm.trans hWH')
  apply Array.ext
  · rw [hPostH.size, hSz2]
  · intro i hi1 hi2
    have hEqOpt : memH[i]? = m2[i]? := by
      by_cases hInH : a.value ≤ i ∧ i < a.value + headerBytes
      · have hJ : (i - a.value) / 4 < 8 := by unfold headerBytes at hInH; omega
        have hR : (i - a.value) % 4 < 4 := Nat.mod_lt _ (by decide)
        by_cases hIs5 : (i - a.value) / 4 = 5
        · have hOff : i = a.value + headerAux1Offset + (i - a.value) % 4 := by
            unfold headerAux1Offset; omega
          rw [hOff]
          have hRdH := hPostH.wordAt 5 newAux1 (by simp [Header.words])
          have hRdM2 := LinearMemory.readUInt32_of_writeUInt32_eq_ok mem m2 (a.value + headerAux1Offset) newAux1 hAuxIn hWM
          exact readByte_eq_of_readUInt32_eq (by simpa [headerAux1Offset] using hRdH) hRdM2 ((i - a.value) % 4) hR
        · have hOutA : a.value + headerAux1Offset ≠ i ∧ a.value + headerAux1Offset + 1 ≠ i ∧
              a.value + headerAux1Offset + 2 ≠ i ∧ a.value + headerAux1Offset + 3 ≠ i := by
            unfold headerAux1Offset; omega
          rw [getElem?_of_readByte_eq hSz2 (hFr2 i hOutA.1 hOutA.2.1 hOutA.2.2.1 hOutA.2.2.2)]
          have hSameW : ({ hdr with aux1 := newAux1 } : Header).words[(i - a.value) / 4]? =
              some (hdr.words[(i - a.value) / 4]'(by simpa [Header.words] using hJ)) := by
            generalize hQ : (i - a.value) / 4 = q at hJ hIs5 ⊢
            interval_cases q <;> first | (simp [Header.words, Header.flags]; done) | exact absurd rfl hIs5
          have hRdH := hPostH.wordAt ((i - a.value) / 4) _ hSameW
          have hRdOld := hExact.wordAt ((i - a.value) / 4) _
            (List.getElem?_eq_getElem (by simpa [Header.words] using hJ))
          have hOff : i = a.value + 4 * ((i - a.value) / 4) + (i - a.value) % 4 := by omega
          rw [hOff]
          exact readByte_eq_of_readUInt32_eq hRdH hRdOld ((i - a.value) % 4) hR
      · have hH : headerBytes = 32 := rfl
        have hOutA : a.value + headerAux1Offset ≠ i ∧ a.value + headerAux1Offset + 1 ≠ i ∧
            a.value + headerAux1Offset + 2 ≠ i ∧ a.value + headerAux1Offset + 3 ≠ i := by
          unfold headerAux1Offset; omega
        rw [getElem?_of_readByte_eq hSz2 (hFr2 i hOutA.1 hOutA.2.1 hOutA.2.2.1 hOutA.2.2.2)]
        have hBF := hPostH.byteFrame i (by simpa [Header.words, headerBytes] using (by omega : i < a.value ∨ a.value + 32 ≤ i))
        have hiOld : i < mem.size := by rw [← hSz2]; exact hi2
        unfold LinearMemory.readByte at hBF
        rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hiOld] at hBF ⊢
        exact congrArg some (Except.ok.inj hBF)
    rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2] at hEqOpt
    exact Option.some.inj hEqOpt

private theorem headerAt_of_storeView_live {start g : Nat} {tables : ClosureTables}
    {h : Spec.Heap .bits32} {am : AddrMap} {l : Spec.Location} {c : Spec.HeapCell .bits32}
    {a : Word32} {hdr : Header} {aH : Store Host} {b : Store Unit}
    (sv : StoreView start g aH b)
    (memRel : MemRel true tables h aH.host.runtime.heap am)
    (hCell : h[l]? = some c) (hLive : c.live = true) (hMap : am l = some a)
    (hRead : aH.host.runtime.heap.readLiveHeader a = .ok hdr) :
    HeaderAt b.mem (UInt32.ofNat a.value) hdr := by
  exact FirTalos.Linking.readHeader sv
    (FirTalos.Binary.ArraySlotRead.region_of_live memRel hCell hLive hMap hRead)

end StoreViewInPlace

theorem liveArrayHeader_size_le_capacity {tables : ClosureTables}
    {h : Spec.Heap .bits32} {am : AddrMap} {s : MemoryState}
    {l : Spec.Location} {c : Spec.HeapCell .bits32} {xs : Array (Spec.Value .bits32)}
    {a : Word32} {hdr : Header}
    (memRel : MemRel true tables h s am)
    (hCell : h[l]? = some c) (hLive : c.live = true)
    (hObj : c.object = .array xs) (hMap : am l = some a)
    (hRead : s.readLiveHeader a = .ok hdr) :
    hdr.aux1.toNat ≤ hdr.aux2.toNat := by
  obtain ⟨hdr0, hRead0, _, _, hBody0⟩ := memRel.1.at_live hCell hLive hMap
  cases Except.ok.inj (hRead.symm.trans hRead0)
  simp only [ObjectRel, hObj] at hBody0
  obtain ⟨_, _, hSizeEq, hCapLe, _, _, _⟩ := hBody0
  omega

/-- **2. Exclusive in-place `Array.push` joint-table step preservation (ZERO extra premises!):**
Connects `pushTrusted_runs_inPlace` (`hdr.refCount = 1 ∧ hdr.aux1 < hdr.aux2`) directly with
`pushResidentArrayElementInPlaceRaw` preserving `StoreView`, `NoAlloc`, and `R` via `Writing.replace`! -/
theorem arrayPush_inPlace_storeView {start g idx : Nat}
    {sm : FwModule} {n : Wasm.Module} {gf : Wasm.Function}
    {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
    {tables : ClosureTables} {h : Spec.Heap .bits32} {am : AddrMap}
    {l : Spec.Location} {c : Spec.HeapCell .bits32} {xs : Array (Spec.Value .bits32)}
    {a valW : Word32} {hdr : Header} {e0 : UInt32} {tail : List Wasm.Value}
    {aH : Store Host} {b : Store Unit} {s' : MemoryState}
    (writing : Writing R ends start g) (rel : R aH b)
    (hClosed : n.imports = [])
    (hAdapt : FirTalos.function sm pushTrustedFn = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (memRel : MemRel true tables h aH.host.runtime.heap am)
    (hCell : h[l]? = some c) (hLive : c.live = true) (hObj : c.object = .array xs)
    (hMap : am l = some a)
    (hRead : aH.host.runtime.heap.readLiveHeader a = .ok hdr)
    (hExcl : hdr.refCount = 1)
    (hRoom : hdr.aux1 < hdr.aux2)
    (hPushHost : pushResidentArrayElementInPlaceRaw aH.host.runtime.heap a valW = .ok s') :
    TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat valW.value), .i32 (UInt32.ofNat a.value), .i32 e0] ++ tail)
      (fun b' out => out = .i32 (UInt32.ofNat a.value) :: tail ∧ R (replaceHeap aH s') b') := by
  have sv := writing.store rel
  have hHdrAt := headerAt_of_storeView_live sv memRel hCell hLive hMap hRead
  obtain ⟨hdr0, hR0, hLim0, _, hBody0⟩ := memRel.1.at_live hCell hLive hMap
  cases Except.ok.inj (hRead.symm.trans hR0)
  simp only [ObjectRel, hObj] at hBody0
  obtain ⟨hKind, hMark, hSzEq, _, hRes0, hAllocB, _⟩ := hBody0
  have hSizeLeCap := liveArrayHeader_size_le_capacity memRel hCell hLive hObj hMap hRead
  have hCapLe : xs.size ≤ hdr.aux2.toNat := by omega
  have hRoomNat : hdr.aux1.toNat < hdr.aux2.toNat := hRoom
  have hAl := align8_ge (headerBytes + 4 * hdr.aux2.toNat)
  have hSlotFit : a.value + headerBytes + 4 * hdr.aux1.toNat + 4 ≤ a.value + hdr.allocationBytes.toNat := by
    simp only [residentArrayAllocationBytes, Fir.Wasm.Concrete.target] at hAllocB; omega
  have hAux1Fit : a.value + headerAux1Offset + 4 ≤ a.value + hdr.allocationBytes.toNat := by
    have hF := (MemoryState.PrefixExtension.readLiveHeader_facts _ a hdr hRead).2.2.1
    unfold headerBytes headerAux1Offset at *; omega
  have hFitA : a.value < UInt32.size := by simpa [wordModulus] using a.isLt
  have hFitSlot : a.value + headerBytes + 4 * hdr.aux1.toNat < UInt32.size := by
    obtain ⟨u, hRelU, hMir⟩ := sv.memory; have := hRelU.size_le; have := hMir.size
    have := memRel.1.frontier.cursorInBounds; omega
  have hFitAux1 : a.value + headerAux1Offset < UInt32.size := by
    obtain ⟨u, hRelU, hMir⟩ := sv.memory; have := hRelU.size_le; have := hMir.size
    have := memRel.1.frontier.cursorInBounds; unfold headerAux1Offset headerBytes at *; omega
  have hSlotEq : arraySlotAddr (UInt32.ofNat a.value) hdr.aux1 =
      UInt32.ofNat (a.value + headerBytes + 4 * hdr.aux1.toNat) := by
    apply UInt32.toNat_inj.mp
    rw [arraySlotAddr_toNat (by rw [UInt32.toNat_ofNat_of_lt' hFitA]; omega),
      UInt32.toNat_ofNat_of_lt' hFitA, UInt32.toNat_ofNat_of_lt' hFitSlot]
  have hAux1Eq : UInt32.ofNat a.value + UInt32.ofNat headerAux1Offset =
      UInt32.ofNat (a.value + headerAux1Offset) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hFitA,
      UInt32.toNat_ofNat_of_lt' (by decide), UInt32.toNat_ofNat_of_lt' hFitAux1,
      Nat.mod_eq_of_lt hFitAux1]
  unfold pushResidentArrayElementInPlaceRaw at hPushHost
  simp only [bind, Except.bind] at hPushHost
  cases hRdSz : readResidentArraySize aH.host.runtime.heap a with
  | error _ => rw [hRdSz] at hPushHost; cases hPushHost
  | ok sz =>
    rw [hRdSz] at hPushHost; dsimp only at hPushHost
    have hSzVal : sz = hdr.aux1.toNat := by
      unfold readResidentArraySize at hRdSz
      simp only [bind, Except.bind, pure, Except.pure] at hRdSz
      have hArrH0 := readResidentArrayHeader_of_facts (MemoryState.PrefixExtension.readLiveHeader_facts _ a hdr hRead).1
        hRead hKind hMark hRes0 (by rw [hSzEq]; exact hCapLe) hAllocB
      rw [hArrH0] at hRdSz; cases hRdSz; rfl
    subst hSzVal
    cases hWCap : writeResidentArrayCapacityElementRaw aH.host.runtime.heap a hdr.aux1.toNat valW with
    | error _ => rw [hWCap] at hPushHost; cases hPushHost
    | ok s1 =>
      rw [hWCap] at hPushHost; dsimp only at hPushHost
      have hWM1Ex : ∃ m1, aH.host.runtime.heap.memory.writeUInt32 (a.value + headerBytes + 4 * hdr.aux1.toNat)
          (UInt32.ofNat valW.value) = .ok m1 ∧ s1 = { aH.host.runtime.heap with memory := m1 } := by
        unfold writeResidentArrayCapacityElementRaw at hWCap
        simp only [bind, Except.bind] at hWCap
        cases hH : readResidentArrayHeader aH.host.runtime.heap a with
        | error _ => rw [hH] at hWCap; cases hWCap
        | ok hdr' =>
          rw [hH] at hWCap
          by_cases hLt' : hdr.aux1.toNat < hdr'.aux2.toNat
          · simp only [hLt', ↓reduceIte, liftMemory, LinearMemory.writeWord32] at hWCap
            cases hWM : aH.host.runtime.heap.memory.writeUInt32
                (a.value + headerBytes + target.semanticSlotBytes * hdr.aux1.toNat) (UInt32.ofNat valW.value) with
            | error _ => rw [hWM] at hWCap; cases hWCap
            | ok m1 => rw [hWM] at hWCap; cases hWCap; exact ⟨m1, hWM, rfl⟩
          · simp only [hLt', ↓reduceIte] at hWCap; cases hWCap
      obtain ⟨m1, hWM1, rfl⟩ := hWM1Ex
      obtain ⟨hSV1, hQ1, hIn1⟩ := storeView_after_inPlace_write32 sv writing.base memRel hCell hLive hMap hRead
        (by omega) hSlotFit hWM1
      have hR1 := writing.replace rel hQ1 hSV1
      have hRead1 : ({ aH.host.runtime.heap with memory := m1 } : MemoryState).readLiveHeader a = .ok hdr := by
        obtain ⟨m1', hWM1', hSz1, _, _, _, _, hFr1⟩ := LinearMemory.writeUInt32_spec aH.host.runtime.heap.memory
          (a.value + headerBytes + 4 * hdr.aux1.toNat) (UInt32.ofNat valW.value) (by have := memRel.1.frontier.cursorInBounds; omega)
        cases Except.ok.inj (hWM1.symm.trans hWM1')
        refine readLiveHeader_of_bytes_eq (s₂ := { aH.host.runtime.heap with memory := m1 })
          (Nat.le_of_eq hSz1.symm) hRead fun p hp1 hp2 => ?_
        exact hFr1 p (by omega) (by omega) (by omega) (by omega)
      have hMemRel1 : MemRel true tables h { aH.host.runtime.heap with memory := m1 } am := by
        obtain ⟨m1', hWM1', hSz1, _, _, _, _, hFr1⟩ := LinearMemory.writeUInt32_spec aH.host.runtime.heap.memory
          (a.value + headerBytes + 4 * hdr.aux1.toNat) (UInt32.ofNat valW.value) (by have := memRel.1.frontier.cursorInBounds; omega)
        cases Except.ok.inj (hWM1.symm.trans hWM1')
        have hWr1 : WritesOnly aH.host.runtime.heap { aH.host.runtime.heap with memory := m1 }
            (a.value + headerBytes) (a.value + hdr.allocationBytes.toNat) :=
          ⟨rfl, hSz1, fun x hx => hFr1 x (by omega) (by omega) (by omega) (by omega)⟩
        have hSetSame : h.setIfInBounds l { c with object := .array xs } = h := by
          have hC : { c with object := .array xs } = c := by cases c; simp_all
          rw [hC]
          apply Array.ext
          · simp
          · intro idx hi1 hi2
            by_cases hEq : idx = l
            · subst hEq
              rw [Array.getElem_setIfInBounds_self]
              have hC' := hCell; rw [Array.getElem?_eq_getElem hi2] at hC'; exact (Option.some.inj hC').symm
            · rw [Array.getElem_setIfInBounds_ne hi2 (Ne.symm hEq)]
        rw [← hSetSame]
        refine memRel_array_inPlace_same memRel hCell hLive hObj hMap hRead hWr1 rfl rfl fun idx x hx => ?_
        have hIdxLt : idx < xs.size := (Array.getElem?_eq_some_iff.mp hx).1
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hMemE⟩ := readArrayWords_of_rel memRel.1 hCell hLive hObj hMap
        obtain ⟨w', hW', hO'⟩ := hMemE idx x hx
        refine ⟨w', ?_, hO'⟩
        unfold LinearMemory.readWord32 at hW' ⊢
        have hSlotInS : a.value + headerBytes + 4 * hdr.aux1.toNat + 3 < aH.host.runtime.heap.memory.size := by
          have := memRel.1.frontier.cursorInBounds; omega
        rw [LinearMemory.readUInt32_of_writeUInt32_eq_ok_other _ m1 (a.value + headerBytes + 4 * hdr.aux1.toNat) _ _ hSlotInS hWM1
          (by simp only [Fir.Wasm.Concrete.target]; omega)]
        exact hW'
      -- Step 2: `writeResidentArrayLogicalSizeRaw` writes `1 + hdr.aux1` at `headerAux1Offset`!
      have hNewSizeU : UInt32.ofNat (hdr.aux1.toNat + 1) = 1 + hdr.aux1 := by
        apply UInt32.toNat_inj.mp
        have hU32 : UInt32.size = 4294967296 := rfl
        have hLtU : hdr.aux1.toNat + 1 < UInt32.size := by have := hdr.aux2.toNat_lt; omega
        rw [UInt32.toNat_ofNat_of_lt' hLtU, UInt32.toNat_add, show (1 : UInt32).toNat = 1 by rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      have hWM2Ex : ∃ m2, m1.writeUInt32 (a.value + headerAux1Offset) (1 + hdr.aux1) = .ok m2 ∧
          s' = { aH.host.runtime.heap with memory := m2 } := by
        have hSz1 : m1.size = aH.host.runtime.heap.memory.size := by
          obtain ⟨m1', hWM1', hSz1, _⟩ := LinearMemory.writeUInt32_spec aH.host.runtime.heap.memory
            (a.value + headerBytes + 4 * hdr.aux1.toNat) (UInt32.ofNat valW.value) (by have := memRel.1.frontier.cursorInBounds; omega)
          cases Except.ok.inj (hWM1.symm.trans hWM1'); exact hSz1
        have hAuxIn1 : a.value + headerAux1Offset + 3 < m1.size := by
          have := memRel.1.frontier.cursorInBounds; omega
        obtain ⟨m2, hWM2, hSz2, hB0, hB1, hB2, hB3, hFr2⟩ :=
          LinearMemory.writeUInt32_spec m1 (a.value + headerAux1Offset) (1 + hdr.aux1) hAuxIn1
        refine ⟨m2, hWM2, ?_⟩
        -- Show `writeResidentArrayLogicalSizeRaw { s with memory := m1 } a (hdr.aux1.toNat + 1) = .ok { s with memory := m2 }`
        unfold writeResidentArrayLogicalSizeRaw at hPushHost
        simp only [bind, Except.bind] at hPushHost
        have hArrH1 : readResidentArrayHeader { aH.host.runtime.heap with memory := m1 } a = .ok hdr := by
          have hF1 := MemoryState.PrefixExtension.readLiveHeader_facts _ a hdr hRead1
          exact readResidentArrayHeader_of_facts hF1.1 hRead1 hKind hMark hRes0 (by rw [hSzEq]; exact hCapLe) hAllocB
        rw [hArrH1] at hPushHost
        simp only [show hdr.aux1.toNat + 1 ≤ hdr.aux2.toNat by omega, ↓reduceIte] at hPushHost
        have hU32F : uint32Field "Array logical size" (hdr.aux1.toNat + 1) = .ok (1 + hdr.aux1) := by
          unfold uint32Field
          have hU32 : UInt32.size = 4294967296 := rfl
          have hLtU : hdr.aux1.toNat + 1 < UInt32.size := by have := hdr.aux2.toNat_lt; omega
          simp [hLtU, hNewSizeU]
        rw [hU32F] at hPushHost
        unfold writeLiveHeader at hPushHost
        simp only [bind, Except.bind, pure, Except.pure] at hPushHost
        cases hWH : Header.write m1 a { hdr with aux1 := 1 + hdr.aux1 } with
        | error _ => rw [hWH] at hPushHost; cases hPushHost
        | ok memH =>
          rw [hWH] at hPushHost
          simp only [liftMemory, Except.ok.injEq] at hPushHost
          cases hPushHost
          have hInH : a.value + headerBytes ≤ m1.size := by
            have := memRel.1.frontier.cursorInBounds; omega
          have hEqMem := header_write_aux1_eq_writeUInt32 hInH
            (hMemRel1.2.headers.header l c a hdr hCell hLive hMap hRead1).2.1 hWH hWM2
          rw [hEqMem]
      obtain ⟨m2, hWM2, rfl⟩ := hWM2Ex
      obtain ⟨hSV2, hQ2, _⟩ := storeView_after_inPlace_write32 (aH := replaceHeap aH { aH.host.runtime.heap with memory := m1 })
        hSV1 writing.base hMemRel1 hCell hLive hMap hRead1 (by omega) hAux1Fit hWM2
      have hR2 := writing.replace hR1 hQ2 hSV2
      have hPushRun := pushTrusted_runs_inPlace (val := UInt32.ofNat valW.value) (e0 := e0) (tail := tail)
        hClosed hAdapt hFound hHdrAt hExcl hRoom (by rw [hSlotEq]; exact hIn1)
      obtain ⟨N, hN⟩ := hPushRun
      refine ⟨N, fun fuel hle => ?_⟩
      obtain ⟨vs, st', hRun, rfl, rfl⟩ := hN fuel hle
      refine ⟨_, _, hRun, rfl, ?_⟩
      rw [hSlotEq, hAux1Eq]
      rw [replaceHeap_replaceHeap] at hR2
      exact hR2

end FirTalos.Linking.Joint.ArrayWrite
