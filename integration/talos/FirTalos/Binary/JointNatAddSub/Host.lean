import FirTalos.Binary.LinkerCall
import FirTalos.Binary.JointReleased
import FirTalos.Binary.JointNumberCodeHas
import FirTalos.Binary.JointStringPosRaw
import FirTalos.Binary.JointArrayRead
import FirTalos.Binary.JointStringRead
import FirTalos.Binary.LinkerNatAddSubAlloc

/-! The host side of `Nat.sub` and the facts both operations use. -/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.NatAddSub

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.HelperExports FirTalos.Binary.LinkerStringRead
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Linking.NatDecision
open FirTalos.Resident.Reuse
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Linker (PlanResult persistentPlan probeModule bind_ok
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps
  prune_shape place)

open private callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyStepsPlanned applyPersistentPlan
  isTailCallStep requiresMaterializedBodies helperTailCalls callSiteRewritesForStep)
open Fir.Wasm.Emit.ResidentLinker (sourceTailCalls)
open private natAddCallSiteBody natSubCallSiteBody boxImmediatePayload inlineAddLeftLocal
  inlineAddRightLocal inlineAddPayloadLocal inlineAddResultLocal inlineSubLeftLocal
  inlineSubRightLocal inlineSubResultLocal
  from Fir.Wasm.Emit.ResidentBigNumeric
open Fir.Wasm.Emit.ResidentBigNumeric (natAddCallSiteRewriteFor natSubCallSiteRewriteFor)
open private trapWhenTrue requireAligned pagesForEnd from Fir.Wasm.Emit.ResidentAllocator
open Fir.Wasm.Emit.ResidentAllocator (reuseSearchBody oomWhenTrue validateCandidateBody bucketAddressBody)
open private array_to_two allLent_of_all_borrow findFVar_ne_of_ne
  from FirTalos.Binary.NatDecisionContract
open private findFVar_bounds findFVar_ge_of_not_mem_prefix
  from FirTalos.Binary.NonAllocatingCoreContract
open private target_of_external_slot from FirTalos.Binary.ExternalImport
open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead

/-! ## Section 1: Host Side (`Sub.Typed`, `Sub.served`) & External Host Extraction -/

/-- `Nat.sub` returns a new number for large results (`> maxImmediatePayload`). -/
def Sub.Typed (m : Spec.Module) (n : Name) : Prop := n = ``Nat.sub ∧ TwoObjects m n

/-- Complete host-side `Served` for `Nat.sub` over `tableHostIn`. -/
theorem Sub.served : Served tablePrimitives tableHostIn Sub.Typed :=
  .released fun w p ⟨name, decl⟩ wf typed live _ =>
    two_total reads_nat reads_nat (f := Nat.sub) w p decl wf typed live
      (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
      fun x => by unfold Leaf.give instLeafNat; dsimp only; split <;> rfl

/-- Extract the resolved external host function and ABI metadata for `Nat.add` or `Nat.sub`
from `TwoObjects`. -/
theorem natArith_external_host {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {art : BinaryArtifact} {hosted : HostedArtifact} {hosts : Concrete.ResolvedHosts}
    {l : Nat} {srcImp : Fir.Wasm.Import} {imp : Wasm.ImportDecl} {n : Name}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (decl : TwoObjects mod n)
    (priv : PrivatePrimitives mod)
    (same : hosted.symbolic.imports = art.source.imports)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (srcAt : hosted.symbolic.imports[l]? = some srcImp)
    (imported : hosted.adapted.wasmModule.imports[l]? = some imp)
    (key : srcImp.key = .external n) :
    ∃ op : ExternalOperation,
      hosts.env.funcs[l]? = some (externalFn op .tobject) ∧
      op.name = n ∧
      op.isPanicCore = false ∧
      (mod.metaOf n).publicIO = false ∧
      op.signature.params = #[.tobject, .tobject] ∧
      imp.params.length = 2 ∧
      imp.results.length = 1 := by
  have memSrc : srcImp ∈ art.source.imports := by
    rw [← same]; exact Array.mem_of_getElem? srcAt
  obtain ⟨d, attr, found, ext, emitted⟩ := sourceExternal_of_key accepted compiled memSrc key
  obtain ⟨d', attr', found', ext', hNotPanic, hParamTys, _, hRetTy⟩ := decl
  cases Option.some.inj (found.symm.trans found')
  cases (by injection ext.symm.trans ext' : attr = attr')
  have hPrivN : (mod.metaOf n).publicIO = false := priv n d found attr ext hNotPanic
  have hDName : d.name = n := by
    have hK := (Fir.Wasm.externalImport_names emitted).1
    rw [key] at hK
    exact (Fir.Wasm.ImportKey.external.inj hK).symm
  unfold Fir.Wasm.externalImport at emitted
  obtain ⟨sig, hSig, hImpEq⟩ := Linker.bind_ok emitted
  cases hImpEq
  have hSigEq : sig = { params := #[.tobject, .tobject], results := #[.tobject] } := by
    unfold Fir.Wasm.ExternalTypes.signature at hSig
    dsimp only at hSig
    obtain ⟨ps, hPs, hSig⟩ := Linker.bind_ok hSig
    obtain ⟨rs, hRs, hSig⟩ := Linker.bind_ok hSig
    cases hSig
    have hPsEq : ps = #[.tobject, .tobject] := by
      have hList : d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .tobject, some .tobject] :=
        hParamTys
      rcases hDps : d.params.toList with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp [hDps] at hList
      have hAbi0 := Fir.Wasm.abiKind?_eq_impureType_ofExpr? p0.type .tobject hList.1
      have hAbi1 := Fir.Wasm.abiKind?_eq_impureType_ofExpr? p1.type .tobject hList.2
      rw [← Array.foldlM_toList, Array.toList_map, hDps] at hPs
      simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil,
        hAbi0, hAbi1, Fir.Wasm.impureTypeToAbiKind?,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Array.push] at hPs
      cases hPs; rfl
    have hRsEq : rs = #[.tobject] := by
      have hAbiR := Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type .tobject hRetTy
      unfold Fir.Wasm.resultKinds at hRs
      simp only [hAbiR, Fir.Wasm.impureTypeToAbiKind?,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at hRs
      cases hRs; rfl
    rw [hPsEq, hRsEq]
  obtain ⟨types, resKind?, host, hTypes, hResEq, _, hHostAt, hFnEq⟩ :=
    Concrete.resolveHostsIn_external_at resolved srcAt key
  have hResKind : resKind? = some .tobject := by
    rw [hSigEq] at hResEq
    cases resKind? with
    | none => simp at hResEq
    | some k => simp only [Array.mk.injEq, List.cons.injEq, and_true] at hResEq; subst hResEq; rfl
  subst hResKind
  have hIsPanicFalse : types.isPanicCore = false := by
    simp only [ext, Option.some.injEq] at hTypes
    rw [← hTypes, hDName]
    exact hNotPanic
  have hEnvAt : hosts.env.funcs[l]? = some host.function := by
    simp [Concrete.ResolvedHosts.env, hHostAt]
  obtain ⟨srcImp', srcAt', _, hParamsAdapt, hResultsAdapt⟩ :=
    import_of_adapted_at (hosted := hosted) imported
  cases Option.some.inj (srcAt.symm.trans srcAt')
  let op : ExternalOperation := {
    name := n,
    paramTypes := types.params,
    resultType := types.result,
    signature := sig,
    isPanicCore := types.isPanicCore }
  refine ⟨op, by rw [hEnvAt, hFnEq], rfl, hIsPanicFalse, hPrivN, by dsimp [op]; rw [hSigEq], ?_, ?_⟩
  · rw [hParamsAdapt, hSigEq]; rfl
  · rw [hResultsAdapt, hSigEq]; rfl

/-- Recover canonical `NaturalRep` + `LiveNaturalBlock` + exact `tableHostIn` reply
from `TypedCall` for `Nat.add` or `Nat.sub`. -/
theorem typedCall_natPair_facts {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {s tMem : MemoryState} {start : Nat} {wL wR : Word32} {n : Name} {opFn : Nat → Nat → Nat}
    (prog : ProgramFacts mod entry)
    (hRow : leafTable n = some (fn2 opFn))
    (hNotRead : isArrayRead n = false)
    (hArgTypes : Spec.argTypes .bits32 n = some [.nat, .nat])
    (hOwnedFor : Spec.resultModeFor n = .owned)
    (hTwo : TwoObjects mod n)
    (hView : Mirrors start s tMem)
    (hBase : heapBase ≤ start)
    (hCall : TypedCall mod tables n #[.word32 wL, .word32 wR] s) :
    ∃ x y : Nat,
      NaturalRep tMem wL x ∧ NaturalRep tMem wR y ∧
      LiveNaturalBlock s wL x ∧ LiveNaturalBlock s wR y ∧
      ∀ w : Nat,
        tableHostIn mod n #[.word32 wL, .word32 wR] s w =
          if hFits : opFn x y ≤ maxImmediatePayload then
            .ok (.word32 (Word32.encodeImmediate (opFn x y) hFits)) s w none
          else
            place "allocate a primitive result" (cellBytes (.natural (opFn x y)))
              (allocateNatural · (opFn x y)) s w := by
  obtain ⟨q, h, am, rfl, wf, typed, live, _, mem, vals⟩ := hCall
  obtain ⟨_, d, found, ext, params, result, pub, mode, _, bound⟩ := wf
  obtain ⟨d', attr', found', ext', quiet, hTys, hBorrow, hRet⟩ := hTwo
  cases Option.some.inj (found.symm.trans found')
  cases (by injection ext.symm.trans ext' : q.attr = attr')
  have hPub : q.publicIO = false := pub.symm.trans (prog.priv _ d found _ ext quiet)
  have hLen : q.args.size = 2 := by
    have := vals.1; simpa using this.symm
  obtain ⟨v0, v1, hArgs⟩ := array_to_two hLen
  have hVal0 : SpecValueRel am (.word32 wL) v0 := by
    have h0 := vals.2 0 (by simp)
    simpa [hArgs] using h0
  have hVal1 : SpecValueRel am (.word32 wR) v1 := by
    have h1 := vals.2 1 (by simp)
    simpa [hArgs] using h1
  simp only [Spec.Request.typed, hPub, hArgTypes, hArgs, Bool.false_or, Bool.and_eq_true,
    List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
    List.all_cons, List.all_nil, Bool.and_true] at typed
  have hAd0 : Spec.ArgType.nat.admits h v0 = true := by simpa using typed.1.1.2.1
  have hAd1 : Spec.ArgType.nat.admits h v1 = true := by simpa using typed.1.1.2.2
  have hLive0 : LiveValue h v0 := fun l hp => live l (.root (by simp [hArgs]) hp)
  have hLive1 : LiveValue h v1 := fun l hp => live l (.root (by simp [hArgs]) hp)
  have hDecOf : ∀ {v : Spec.Value .bits32}, Spec.ArgType.nat.admits h v = true → LiveValue h v →
      ∃ c x, content h v = some c ∧ Leaf.read (α := Nat) c = some x ∧
        ((∃ hb, v = .object (.tagged x hb)) ∨
          (∃ l cell, v = .object (.heap l) ∧ h[l]? = some cell ∧ cell.object = .natural x)) := by
    intro v hAd hLv
    cases v with
    | object r =>
      cases r with
      | tagged x hb =>
        refine ⟨.tagged x hb, x, rfl, rfl, .inl ⟨hb, rfl⟩⟩
      | heap l =>
        dsimp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAd
        cases hAt : h[l]? with
        | none => rw [hAt] at hAd; cases hAd
        | some cell =>
          rw [hAt] at hAd; dsimp only at hAd
          cases hObj : cell.object with
          | natural x =>
            obtain ⟨c', hAt', hAlive'⟩ := hLv l rfl
            cases hAt.symm.trans hAt'
            exact ⟨.leaf (.natural x), x, by simp [content, hAt, hAlive', hObj, isLeaf], rfl,
              .inr ⟨l, cell, rfl, hAt, hObj⟩⟩
          | _ => simp [hObj] at hAd
    | scalar _ => dsimp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAd; cases hAd
    | erased => dsimp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAd; cases hAd
  obtain ⟨c0, x, hC0, hR0, hDec0⟩ := hDecOf hAd0 hLive0
  obtain ⟨c1, y, hC1, hR1, hDec1⟩ := hDecOf hAd1 hLive1
  have hCanon := StringPosRaw.canonicalNaturalHeap_of_memRel hView hBase mem
  obtain ⟨hRepL, hBlkL⟩ := liveNaturalBlock_of_specValueRel hView mem.heap mem.2.blocks hCanon hVal0 hLive0 hDec0
  obtain ⟨hRepR, hBlkR⟩ := liveNaturalBlock_of_specValueRel hView mem.heap mem.2.blocks hCanon hVal1 hLive1 hDec1
  refine ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, fun w => ?_⟩
  have hOwned : q.resultMode = .owned :=
    mode.symm.trans (((Spec.checkModule_sound (accepted_start prog.accepted).1).mode found).trans hOwnedFor)
  have hLent : allLent q.params q.args = true := by rw [params]; exact allLent_of_all_borrow hBorrow
  have hContents : contents h q.args = some [c0, c1] := by simp [contents, hArgs, hC0, hC1]
  have hRun : fn2 opFn [c0, c1] = some (Leaf.give (opFn x y)) := by simp [fn2, fn2?, hR0, hR1]
  have hHostEq : tableHostIn mod q.name #[.word32 wL, .word32 wR] s w = answerIn s w (Leaf.give (opFn x y)) := by
    simp only [tableHostIn, hNotRead, Bool.false_eq_true, ↓reduceIte]
    unfold leafHostIn
    obtain ⟨hSameC, hLentAt⟩ := arguments_eq mem.heap (fun _ m => LiveArgs.value live m) bound vals
    simp only [found, ← params, hLentAt, hLent, mode, hOwned,
      show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
      Bool.and_self, ↓reduceIte, hSameC, hContents, Option.bind_some]
    have hSc : scalarTable q.name [c0, c1] = some (Leaf.give (opFn x y)) := by
      change (do (← leafTable q.name) [c0, c1]) = _
      simp [hRow, hRun]
    rw [hSc]
    have hHasTy : hasType (Leaf.give (opFn x y)) .tobject = true := by
      unfold Leaf.give instLeafNat; dsimp only; split <;> rfl
    simp [hRet, hHasTy, Leaf.allowed]
  rw [hHostEq]
  unfold Leaf.give instLeafNat; dsimp only
  by_cases hFits : opFn x y ≤ maxImmediatePayload
  · simp [hFits, answerIn, answer]
  · simp [hFits, answerIn, allocateLeaf]

/-- In a bounded run (`s'.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536`), if `allocateIn`
succeeded for a heap `Natural`, the OOM condition `hNoRoom` of `NatOpOutcome.oom` is impossible. -/
theorem bounded_contradicts_oom {n : Wasm.Module} {s s' : MemoryState}
    {rest : ReleasedBlockIndex} {addr : Word32} {b : Store Unit} {value : Nat}
    (hAlloc : allocateIn (allocateNatural · value) s.released s = .ok (s', rest, addr))
    (hLarge : maxImmediatePayload < value)
    (hCurLt : s'.heapCursor < UInt32.size)
    (hCap : b.memoryCap n 0 = 65536)
    (hNoRoom :
      536870908 ≤ (naturalLimbs value).length ∨
      (ReleasedBlockIndex.takeExact s.released
          (align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)) = none ∧
        (UInt32.size ≤ s.heapCursor +
            align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) ∨
          (b.mem.pages < pagesFor (s.heapCursor +
              align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)) ∧
            b.memoryCap n 0 < pagesFor (s.heapCursor +
              align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)))))) :
    False := by
  set bytes := align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)
  have hBytesEq : bytes = headerBytes + naturalLimbBytes * (naturalLimbs value).length := by
    simp only [bytes, headerBytes, naturalLimbBytes, align8]
    omega
  have hNotSmall : ¬ value ≤ Fir.LeanIR.Impure.maxTaggedPayload := by
    have : Fir.LeanIR.Impure.maxTaggedPayload = maxImmediatePayload := rfl
    omega
  have hAllocPlain : ∀ s0 t0 a0, allocateNatural s0 value = .ok (t0, a0) →
      t0.heapCursor = align8 s0.heapCursor + bytes ∧ align8 s0.heapCursor + bytes ≤ wordModulus := by
    intro s0 t0 a0 hOk
    unfold allocateNatural at hOk
    rw [ite_eq_right hNotSmall] at hOk
    obtain ⟨lc, _, hOk⟩ := Linker.bind_ok hOk
    obtain ⟨⟨midState, addr0⟩, hLift, hOk⟩ := Linker.bind_ok hOk
    obtain ⟨mem', _, hOk⟩ := Linker.bind_ok hOk
    cases hOk
    have hAO : s0.allocateObject .natural (naturalLimbBytes * (naturalLimbs value).length)
        false bigNaturalMarker lc = .ok (midState, a0) := by
      unfold liftMemory at hLift
      cases hEq : s0.allocateObject .natural (naturalLimbBytes * (naturalLimbs value).length)
          false bigNaturalMarker lc with
      | error _ => rw [hEq] at hLift; cases hLift
      | ok res => rw [hEq] at hLift; cases hLift; rfl
    obtain ⟨mid, hAllocMid, _, hCurEq, _⟩ :=
      MemoryState.allocateObject_header s0 midState .natural
        (naturalLimbBytes * (naturalLimbs value).length) false bigNaturalMarker lc 0 0 a0 hAO
    have hPost := MemoryState.allocate_spec s0 mid bytes a0 hAllocMid
    refine ⟨?_, ?_⟩
    · dsimp only; rw [hCurEq, hPost.cursor, align8_align8]
    · have hEnd := hPost.endWithinAddressSpace
      rw [hPost.addressValue, align8_align8] at hEnd
      exact hEnd
  have hAlignGe : ∀ n, n ≤ align8 n := fun n => by unfold align8; omega
  have hInitAlign : align8 MemoryState.initial.heapCursor = MemoryState.initial.heapCursor := by
    decide +kernel
  have hInitCurPos : 32 ≤ MemoryState.initial.heapCursor := by decide +kernel
  unfold allocateIn at hAlloc
  cases hInit : allocateNatural .initial value with
  | error _ =>
    simp only [hInit, Except.map] at hAlloc
    cases hP : allocateNatural s value with
    | error _ => simp [hP] at hAlloc
    | ok p =>
      simp only [hP] at hAlloc; cases hAlloc
      obtain ⟨hCurEq, _⟩ := hAllocPlain s p.1 p.2 hP
      have hB : headerBytes = 32 := rfl
      have hL : naturalLimbBytes = 8 := rfl
      have hU : UInt32.size = 4294967296 := rfl
      have hAlS := hAlignGe s.heapCursor
      have hLenLt : (naturalLimbs value).length < 536870908 := by
        rw [hCurEq, hBytesEq, hB, hL, hU] at hCurLt; omega
      have hSumLt : s.heapCursor + bytes < UInt32.size := by rw [hCurEq] at hCurLt; omega
      have hPagesLe : pagesFor (s.heapCursor + bytes) ≤ 65536 := by
        unfold pagesFor wasmPageBytes; rw [hU] at hSumLt; omega
      rcases hNoRoom with hBig | ⟨_, hOver | ⟨_, hCapLt⟩⟩
      · omega
      · omega
      · rw [hCap] at hCapLt; omega
  | ok q =>
    simp only [hInit] at hAlloc
    obtain ⟨hInitCur, hInitBound⟩ := hAllocPlain .initial q.1 q.2 hInit
    have hDiff : q.1.heapCursor - MemoryState.initial.heapCursor = bytes := by
      rw [hInitCur, hInitAlign]; omega
    rw [hDiff] at hAlloc
    cases hTake : ReleasedBlockIndex.takeExact s.released bytes with
    | some br =>
      have hB : headerBytes = 32 := rfl
      have hL : naturalLimbBytes = 8 := rfl
      have hW : wordModulus = 4294967296 := rfl
      rcases hNoRoom with hBig | ⟨hNone, _⟩
      · rw [hInitAlign, hBytesEq, hB, hL, hW] at hInitBound; omega
      · rw [hTake] at hNone; cases hNone
    | none =>
      simp only [hTake, Except.map] at hAlloc
      cases hP : allocateNatural s value with
      | error _ => simp [hP] at hAlloc
      | ok p =>
        simp only [hP] at hAlloc; cases hAlloc
        obtain ⟨hCurEq, _⟩ := hAllocPlain s p.1 p.2 hP
        have hB : headerBytes = 32 := rfl
        have hL : naturalLimbBytes = 8 := rfl
        have hU : UInt32.size = 4294967296 := rfl
        have hAlS := hAlignGe s.heapCursor
        have hLenLt : (naturalLimbs value).length < 536870908 := by
          rw [hCurEq, hBytesEq, hB, hL, hU] at hCurLt; omega
        have hSumLt : s.heapCursor + bytes < UInt32.size := by rw [hCurEq] at hCurLt; omega
        have hPagesLe : pagesFor (s.heapCursor + bytes) ≤ 65536 := by
          unfold pagesFor wasmPageBytes; rw [hU] at hSumLt; omega
        rcases hNoRoom with hBig | ⟨_, hOver | ⟨_, hCapLt⟩⟩
        · omega
        · omega
        · rw [hCap] at hCapLt; omega

end FirTalos.Linking.Joint.NatAddSub
