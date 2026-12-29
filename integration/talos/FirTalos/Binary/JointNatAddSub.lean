import FirTalos.Binary.JointReleased
import FirTalos.Binary.JointNumberCodeHas
import FirTalos.Binary.JointStringPosRaw
import FirTalos.Binary.JointArrayRead
import FirTalos.Binary.JointStringRead
import FirTalos.Binary.LinkerNatAddSubAlloc

/-!
# Allocating Joint-Table Entries for `Nat.add` and `Nat.sub` over `tableHostIn`

Constructs the first complete allocating `HelperEntry tablePrimitives tableHostIn`
entries (with ZERO argument conditions in `covers`), covering both observing and
bounded execution modes (`JointTable.Mode`) across immediate fast paths, released-block
reuse, frontier bump allocation, and marked OOM:

1. **`natAddEntry : HelperEntry tablePrimitives tableHostIn`**:
   - `covers`: `Joint.Add.Typed` (`n = ``Nat.add ∧ TwoObjects m n`).
   - `served`: reuses `Joint.Add.served` from `JointReleased.lean`.
   - `installed` / `reserved` / `names` / `ordinary` / `free` / `falls`: reuses
     `JointNumberSteps.Number.final_natAdd` and `JointNumberCodeHas.NumberArith.natAdd_free_and_rooted`.
   - `operates`: decodes the inline `natAddCallSiteRewriteFor` fast path (both-immediate
     no-overflow boxing in zero calls, and both-immediate overflow or heap fallback to
     `ResidentBigNumeric.natAddFunction`), ships all transitive helpers (`allocateFunction g`,
     `oomTrapFunction g`, `ResidentNumeric.{allocateOneLimb, makeNatural, naturalSum}`, and
     `ResidentBigNumeric` add helpers) from `compileBinaryArtifact`, derives canonical
     `NaturalRep` + `LiveNaturalBlock` unconditionally from `MemRel true` via
     `Numbers.natural_admission`, and connects `LinkerNatAddSubAlloc.natAdd_allocating_refines`
     to `tableHostIn` in both observing and bounded `Mode` runs.
2. **`natSubEntry : HelperEntry tablePrimitives tableHostIn`**:
   - `covers`: `Sub.Typed` (`n = ``Nat.sub ∧ TwoObjects m n`).
   - `served`: `Sub.served` via `Served.released` + `two_total`.
   - `installed` / `reserved` / `names` / `ordinary` / `free` / `falls`: reuses
     `JointNumberSteps.Number.final_natSub` and `JointNumberCodeHas.NumberArith.natSub_free_and_rooted`.
   - `operates`: decodes the inline `natSubCallSiteRewriteFor` fast path (both-immediate
     saturating subtraction in zero calls, and heap fallback to `ResidentBigNumeric.natSubFunction`)
     and connects `LinkerNatAddSubAlloc.natSub_allocating_refines` to `tableHostIn`.
3. **Combined entries over `tableHostIn`**:
   - `entry := natAddEntry.union natSubEntry`
   - `all : HelperEntry tablePrimitives tableHostIn`: unified entry combining ALL 6
     table families over `tableHostIn`:
     `Fixed` ∪ `Decision` ∪ `ArrayRead` (`size`, `usize`, `ugetBorrowed`, `uget`) ∪
     `StringRead` (`compare`, `decEq`, `decidableLT`) ∪ `StringPosRaw` (`get`, `isValid`) ∪
     `NatAddSub` (`Nat.add`, `Nat.sub`).
-/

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

open private applyStep applySteps applyStepsPlanned applyPersistentPlan isTailCallStep
  requiresMaterializedBodies helperTailCalls sourceTailCalls callSiteRewritesForStep
  callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open private natAddCallSiteBody natAddCallSiteRewriteFor natSubCallSiteBody natSubCallSiteRewriteFor
  boxImmediatePayload inlineAddLeftLocal inlineAddRightLocal inlineAddPayloadLocal
  inlineAddResultLocal inlineSubLeftLocal inlineSubRightLocal inlineSubResultLocal
  from Fir.Wasm.Emit.ResidentBigNumeric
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
private theorem natArith_external_host {mod : Spec.Module} {entry : Name} {entries : Array Name}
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
private theorem typedCall_natPair_facts {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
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
  obtain ⟨q, h, am, rfl, wf, typed, live, mem, vals⟩ := hCall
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
  have hAd0 : Spec.ArgType.nat.admits h v0 = true := by simpa using typed.1.2.1
  have hAd1 : Spec.ArgType.nat.admits h v1 = true := by simpa using typed.1.2.2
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
private theorem bounded_contradicts_oom {n : Wasm.Module} {s s' : MemoryState}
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

/-! ## Section 2: Linker Side (`natAddCode`, `natSubCode`) & Transitive Helper Shipping -/

/-- `Number.NumberCode` specialized to `Nat.add` alone. -/
theorem natAddCode :
    Number.NumberCode (· = ``Nat.add)
      (fun _ => (natAddCallSiteRewriteFor `Nat.add (ResidentBigNumeric.externalName `Nat.add)).body)
      (fun n f => n = ``Nat.add ∧ f = ResidentBigNumeric.natAddFunction) where
  numeric := by rintro _ rfl; decide +kernel
  final := by rintro _ rfl; exact Number.final_natAdd
  has := by
    rintro _ rfl
    refine ⟨ResidentBigNumeric.natAddFunction, ⟨rfl, rfl⟩, ?_, NumberArith.natAdd_free_and_rooted.2⟩
    simp [natAddCallSiteRewriteFor, natAddCallSiteBody, boxImmediatePayload,
      ResidentBigNumeric.immediateNaturalPayload, ResidentBigNumeric.natAddFunction, Calls, CallsOne]

/-- `Number.NumberCode` specialized to `Nat.sub` alone. -/
theorem natSubCode :
    Number.NumberCode (· = ``Nat.sub)
      (fun _ => (natSubCallSiteRewriteFor `Nat.sub (ResidentBigNumeric.externalName `Nat.sub)).body)
      (fun n f => n = ``Nat.sub ∧ f = ResidentBigNumeric.natSubFunction) where
  numeric := by rintro _ rfl; decide +kernel
  final := by rintro _ rfl; exact Number.final_natSub
  has := by
    rintro _ rfl
    refine ⟨ResidentBigNumeric.natSubFunction, ⟨rfl, rfl⟩, ?_, NumberArith.natSub_free_and_rooted.2⟩
    simp [natSubCallSiteRewriteFor, natSubCallSiteBody, ResidentBigNumeric.natSubFunction, Calls, CallsOne]

/-- Scratch locals for `Nat.add`. -/
def natAddScratch : CallTarget → List FVarId
  | .declaration `Nat.add =>
    [inlineAddLeftLocal, inlineAddRightLocal, inlineAddPayloadLocal, inlineAddResultLocal]
  | _ => []

/-- Scratch locals for `Nat.sub`. -/
def natSubScratch : CallTarget → List FVarId
  | .declaration `Nat.sub =>
    [inlineSubLeftLocal, inlineSubRightLocal, inlineSubResultLocal]
  | _ => []

theorem natAddReserved {t : CallTarget} {v : FVarId} (mem : v ∈ natAddScratch t)
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) := by
  unfold natAddScratch at mem
  split at mem
  · exact NumberArith.natArithReserved (t := .declaration `Nat.add) (by simpa [NumberArith.natArithScratch] using mem) art entries
  · cases mem

theorem natSubReserved {t : CallTarget} {v : FVarId} (mem : v ∈ natSubScratch t)
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) := by
  unfold natSubScratch at mem
  split at mem
  · exact NumberArith.natArithReserved (t := .declaration `Nat.sub) (by simpa [NumberArith.natArithScratch] using mem) art entries
  · cases mem

/-! ### 2a. Generic helper-group shipping through `compileBinaryArtifact` -/

private theorem reuseSearchBody_still : Still reuseSearchBody := by
  intro ρ
  simp [reuseSearchBody, validateCandidateBody, bucketAddressBody, trapWhenTrue, requireAligned,
    Linker.regl, Linker.reglOne]

private theorem allocate_place (ρ : Nat → Nat) (g : Nat) :
    Linker.regl ρ (ResidentAllocator.allocateFunction g).body =
      (ResidentAllocator.allocateFunction (ρ g)).body := by
  unfold ResidentAllocator.allocateFunction
  dsimp only
  simp only [trapWhenTrue, requireAligned, pagesForEnd, oomWhenTrue,
    List.cons_append, List.nil_append, List.append_assoc]
  simp only [Linker.regl, Linker.reglOne, Linker.regl_append]
  rw [reuseSearchBody_still ρ]

private theorem oomTrap_place (ρ : Nat → Nat) (g : Nat) :
    Linker.regl ρ (ResidentAllocator.oomTrapFunction g).body =
      (ResidentAllocator.oomTrapFunction (ρ g)).body := by
  simp [ResidentAllocator.oomTrapFunction, Linker.regl, Linker.reglOne]

private theorem allocateFunction_body_inj {g₁ g₂ : Nat}
    (h : (ResidentAllocator.allocateFunction g₁).body = (ResidentAllocator.allocateFunction g₂).body) :
    g₁ = g₂ := by
  have h1 := congrArg (fun bs => bs[8]?) h
  simp [ResidentAllocator.allocateFunction, trapWhenTrue, requireAligned] at h1
  exact h1

private theorem has_stay_settled {a b : Array FwFunction} {fs : List FwFunction}
    (hHas : Has a fs) (hSet : ∀ f ∈ fs, Settled f) (hStay : Stay a b) : Has b fs := by
  intro f hf
  obtain ⟨g, hg, hSame⟩ := hHas f hf
  obtain ⟨h, hh, hSame'⟩ := hStay g hg (hSame.settled (hSet f hf))
  exact ⟨h, hh, hSame.trans hSame'⟩

private theorem applySteps_has_target {target : ResidentLinker.Step}
    (P : List FwFunction → Prop)
    (hStepInstall : ∀ m out, applyStep false target m = .ok out →
      ∃ fs, P fs ∧ (∀ f ∈ fs, Settled f) ∧ Has out.functions fs ∧
        (∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true)) :
    ∀ (xs : List ResidentLinker.Step) (m out : FwModule),
      target ∈ xs → applySteps false xs m = .ok out →
      ∃ fs, P fs ∧ (∀ f ∈ fs, Settled f) ∧ Has out.functions fs ∧
        (∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true)
  | [], _, _, hMem, _ => by cases hMem
  | s :: xs, m, out, hMem, ok => by
    rw [applySteps] at ok
    obtain ⟨mid, hFirst, hRest⟩ := bind_ok ok
    rcases List.mem_cons.mp hMem with rfl | hTail
    · obtain ⟨fs, hP, hSet, hHas, hReal⟩ := hStepInstall m mid hFirst
      exact ⟨fs, hP, hSet, has_stay_settled hHas hSet (HelperStays.steps xs mid out hRest), hReal⟩
    · exact applySteps_has_target P hStepInstall xs mid out hTail hRest

private theorem plan_has_target {target : ResidentLinker.Step}
    (P : List FwFunction → Prop)
    (hStepInstall : ∀ m out, applyStep false target m = .ok out →
      ∃ fs, P fs ∧ (∀ f ∈ fs, Settled f) ∧ Has out.functions fs ∧
        (∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true))
    {pending : Array ResidentLinker.Step} {m out : FwModule}
    (hIn : target ∈ pending.toList) (ok : applyPersistentPlan pending m = .ok out) :
    ∃ fs, P fs ∧ (∀ f ∈ fs, Settled f) ∧ Has out.functions fs := by
  rcases persistentPlan pending m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
  · cases pending with
    | mk l =>
      cases l with
      | nil => cases hIn
      | cons _ _ => simp [Array.isEmpty] at hEmpty
  · obtain ⟨fs, hP, hSet, hHasP, hReal⟩ :=
      applySteps_has_target P hStepInstall pending.toList (probeModule m) p hIn r.steps
    exact ⟨fs, hP, hSet, plan_new r hHasP hReal⟩

/-- Any closed `Group` installed by a non-tail, non-materialized step `target` stays present
after `applyStepsPlanned`. -/
private theorem planned_has_group {target : ResidentLinker.Step}
    (hNotTail : isTailCallStep target = false)
    (hNotMat : requiresMaterializedBodies target = false)
    (P : List FwFunction → Prop)
    (hStepInstall : ∀ m out, applyStep false target m = .ok out →
      ∃ fs, P fs ∧ Group fs ∧ Has out.functions fs ∧
        (∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true))
    (base : Nat) :
    ∀ (steps : List ResidentLinker.Step) (pending : Array ResidentLinker.Step)
      (m out : FwModule),
      applyStepsPlanned base steps pending m = .ok out →
      (target ∈ pending.toList ∨ target ∈ steps) →
      ∃ fs, P fs ∧ Group fs ∧ Has out.functions fs := by
  have hPlanHas : ∀ {pending : Array ResidentLinker.Step} {m out : FwModule},
      target ∈ pending.toList → applyPersistentPlan pending m = .ok out →
      ∃ fs, P fs ∧ Group fs ∧ Has out.functions fs := by
    intro pending m out hIn ok
    obtain ⟨fs, ⟨hP, hGrp⟩, _, hHas⟩ :=
      plan_has_target (fun fs => P fs ∧ Group fs)
        (fun m0 out0 h0 => by
          obtain ⟨fs, hP, hGrp, hHas, hReal⟩ := hStepInstall m0 out0 h0
          exact ⟨fs, ⟨hP, hGrp⟩, fun f hf => (hGrp f hf).1, hHas, hReal⟩)
        hIn ok
    exact ⟨fs, hP, hGrp, hHas⟩
  intro steps
  induction steps with
  | nil =>
    intro pending m out ok hIn
    rw [applyStepsPlanned] at ok
    exact hPlanHas (hIn.resolve_right (by simp)) ok
  | cons s xs ih =>
    intro pending m out ok hIn
    rw [applyStepsPlanned] at ok
    split at ok
    · next hTail =>
      obtain ⟨a, hPlan, hRun⟩ := bind_ok ok
      rcases hIn with hPend | hMem
      · obtain ⟨fs, hP, hGrp, hHasA⟩ := hPlanHas hPend hPlan
        have hHasB := hHasA.stay hGrp (tails_stay base a)
        exact ⟨fs, hP, hGrp, planned_keeps base hGrp xs #[] _ out hRun hHasB⟩
      · rcases List.mem_cons.mp hMem with rfl | hRest
        · rw [hNotTail] at hTail; cases hTail
        · exact ih #[] _ out hRun (.inr hRest)
    · split at ok
      · next hMat =>
        obtain ⟨a, hPlan, hMore⟩ := bind_ok ok
        obtain ⟨b, hStep, hRun⟩ := bind_ok hMore
        rcases hIn with hPend | hMem
        · obtain ⟨fs, hP, hGrp, hHasA⟩ := hPlanHas hPend hPlan
          have hHasB := hHasA.stay hGrp (HelperStays.step s a b hStep)
          exact ⟨fs, hP, hGrp, planned_keeps base hGrp xs #[] b out hRun hHasB⟩
        · rcases List.mem_cons.mp hMem with rfl | hRest
          · rw [hNotMat] at hMat; cases hMat
          · exact ih #[] b out hRun (.inr hRest)
      · exact ih (pending.push s) m out ok (by
          rcases hIn with hPend | hMem
          · exact .inl (by simp [hPend])
          · rcases List.mem_cons.mp hMem with rfl | hRest
            · exact .inl (by simp)
            · exact .inr hRest)

/-- Strip an arbitrary prefix of steps from `applyStepsPlanned`. -/
private theorem planned_after_prefix (base : Nat) {Q : FwModule → Prop} :
    ∀ (pre rest : List ResidentLinker.Step) (pending : Array ResidentLinker.Step)
      (m out : FwModule),
      applyStepsPlanned base (pre ++ rest) pending m = .ok out →
      (∀ p' m', applyStepsPlanned base rest p' m' = .ok out → Q out) →
      Q out
  | [], rest, pending, m, out, ok, hRest => hRest pending m ok
  | s :: pre, rest, pending, m, out, ok, hRest => by
    rw [List.cons_append, applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, _, hRun⟩ := bind_ok ok
      exact planned_after_prefix base pre rest #[] (helperTailCalls base a) out hRun hRest
    · split at ok
      · obtain ⟨a, _, hMore⟩ := bind_ok ok
        obtain ⟨b, _, hRun⟩ := bind_ok hMore
        exact planned_after_prefix base pre rest #[] b out hRun hRest
      · exact planned_after_prefix base pre rest (pending.push s) m out ok hRest

/-- Inside the final batch ending with `.directSelfTailCallsAvailable` (no intermediate barriers),
any `Settled` helper list installed by `target` survives `applyStepsPlanned` without needing `Group`. -/
private theorem planned_tail_batch_has {target : ResidentLinker.Step}
    {fs : List FwFunction}
    (hSet : ∀ f ∈ fs, Settled f)
    (hReal : ∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true)
    (hInstall : ∀ m out, applyStep false target m = .ok out → Has out.functions fs)
    (base : Nat) :
    ∀ (tail : List ResidentLinker.Step) (pending : Array ResidentLinker.Step)
      (m out : FwModule),
      applyStepsPlanned base (tail ++ [.directSelfTailCallsAvailable]) pending m = .ok out →
      (∀ s ∈ tail, isTailCallStep s = false ∧ requiresMaterializedBodies s = false) →
      (target ∈ pending.toList ∨ target ∈ tail) →
      Has out.functions fs
  | [], pending, m, out, ok, _, hIn => by
    have hPend : target ∈ pending.toList := hIn.resolve_right (by simp)
    rw [List.nil_append, applyStepsPlanned] at ok
    simp only [isTailCallStep, ↓reduceIte] at ok
    obtain ⟨a, hPlan, hRun⟩ := bind_ok ok
    rw [applyStepsPlanned] at hRun
    have hEqOut : out = helperTailCalls base a := by
      simp [applyPersistentPlan, pure, Except.pure] at hRun
      exact hRun.symm
    obtain ⟨_, rfl, _, hHasA⟩ :=
      plan_has_target (· = fs) (fun m0 out0 h0 => ⟨fs, rfl, hSet, hInstall m0 out0 h0, hReal⟩)
        hPend hPlan
    rw [hEqOut]
    exact has_stay_settled hHasA hSet (tails_stay base a)
  | s :: tail, pending, m, out, ok, hNoBar, hIn => by
    have ⟨hNT, hNM⟩ := hNoBar s (by simp)
    rw [List.cons_append, applyStepsPlanned] at ok
    simp only [hNT, hNM, Bool.false_eq_true, ↓reduceIte] at ok
    refine planned_tail_batch_has hSet hReal hInstall base tail (pending.push s) m out ok
      (fun x hx => hNoBar x (by simp [hx])) ?_
    rcases hIn with hPend | hMem
    · exact .inl (by simp [hPend])
    · rcases List.mem_cons.mp hMem with rfl | hRest
      · exact .inl (by simp)
      · exact .inr hRest

/-- Lift a list of `Settled`, `Still`, `Free` helpers installed by a step in the final
`closedApplicationFamilySteps` batch (ending at `.directSelfTailCallsAvailable`) through
`ResidentPanicReport.link`. -/
private theorem link_tail_batch_ships {target : ResidentLinker.Step}
    {fs : List FwFunction}
    (hSet : ∀ f ∈ fs, Settled f)
    (hStill : ∀ f ∈ fs, Still f.body)
    (hFree : ∀ f ∈ fs, Linker.Free f.name)
    (hReal : ∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true)
    (hInstall : ∀ m out, applyStep false target m = .ok out → Has out.functions fs)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : FwModule} {d : ResidentPanicReport.Descriptor}
    (once : policy.validateEachStep = false)
    (hSplit : ∃ pre tail,
      policy.steps.toList = pre ++ (tail ++ [.directSelfTailCallsAvailable]) ∧
      target ∈ tail ∧
      ∀ s ∈ tail, isTailCallStep s = false ∧ requiresMaterializedBodies s = false)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    Kept out.functions fs := by
  obtain ⟨pre, tail, hStepsEq, hMemTail, hNoBar⟩ := hSplit
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨l, hLinked, ok⟩ := bind_ok ok
  obtain ⟨r, hLast, ok⟩ := bind_ok ok
  cases ok
  have hLinked' : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l :=
    CompiledAbi.mapError_ok hLinked
  have hHasFromPlanned : ∀ base s x,
      applyStepsPlanned base policy.steps.toList #[] s = .ok x → Has x.functions fs := by
    intro base s x hRun
    rw [hStepsEq] at hRun
    exact planned_after_prefix base (Q := fun m => Has m.functions fs)
      pre (tail ++ [.directSelfTailCallsAvailable]) #[] s x hRun
      fun p' m' hRest =>
        planned_tail_batch_has hSet hReal hInstall base tail p' m' x hRest hNoBar (.inr hMemTail)
  have hKeptL : Kept l.functions fs := by
    unfold ResidentLinker.linkModule at hLinked'
    rw [once] at hLinked'
    simp only [Bool.false_eq_true, ↓reduceIte] at hLinked'
    obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
    split at hLinked'
    case h_2 => cases hLinked'
    cases pub : policy.publicExports with
    | none =>
      simp only [pub, Option.map_none] at hLinked'
      obtain ⟨_, h1, hLinked'⟩ := bind_ok hLinked'; cases h1
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨s, _, hLinked'⟩ := bind_ok hLinked'
      split at hLinked'
      case h_2 => cases hLinked'
      obtain ⟨x, hSteps, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨_, h2, hLinked'⟩ := bind_ok hLinked'; cases h2
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      cases hLinked'
      exact Kept.of_has (hHasFromPlanned _ s _ hSteps)
    | some exports =>
      simp only [pub, Option.map_some] at hLinked'
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨s, _, hLinked'⟩ := bind_ok hLinked'
      split at hLinked'
      case h_2 => cases hLinked'
      obtain ⟨x, hSteps, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨y, hPruned, hLinked'⟩ := bind_ok hLinked'
      obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
      cases hLinked'
      have hHas := hHasFromPlanned _ s x hSteps
      obtain ⟨live, names, at_, old, new, pruned⟩ := prune_shape (CompiledAbi.mapError_ok hPruned)
      generalize place names at_ old new _ = ρ at pruned
      intro f hf ⟨h, hThere, hName⟩
      obtain ⟨k, hIn, hSame⟩ := hHas f hf
      have hThereList : h ∈ l.functions.toList := by simpa using hThere
      rw [pruned.functions] at hThereList
      obtain ⟨h', hMem', rfl⟩ := List.mem_map.mp hThereList
      have hAlive := (List.mem_filter.mp hMem').2
      refine ⟨{ k with body := Linker.regl ρ k.body }, ?_,
        hSame.name, hSame.params, hSame.results, hSame.locals, ?_⟩
      · have hInOut : { k with body := Linker.regl ρ k.body } ∈ l.functions.toList := by
          rw [pruned.functions]
          refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨by simpa using hIn, ?_⟩, rfl⟩
          have hNameK : k.name = h'.name := hSame.name.trans hName.symm
          have hLive : live k.name = live h'.name := congrArg live hNameK
          rw [hLive]; exact hAlive
        simpa using hInOut
      · dsimp only; rw [hSame.body, hStill f hf ρ]
  intro f hf ⟨h, hAt, hName⟩
  have hF := hFree f hf
  have hThere : ∃ h ∈ l.functions, h.name = f.name := by
    obtain ⟨k, hMemK, hEq⟩ := reserveRange_names hLast hAt
    rcases installBounds_names hMemK with hBad | ⟨k', hMemK', hEq'⟩
    · exact absurd ((hName.symm.trans hEq.symm).trans hBad) hF.2.1
    · exact ⟨k', hMemK', hEq'.trans (hEq.trans hName)⟩
  obtain ⟨k, hAtK, hSame⟩ := hKeptL f hf hThere
  have hNamed : Linker.Free k.name := hSame.name ▸ hF
  exact ⟨k, reserveRange_keeps hLast (installBounds_keeps _ _ hAtK hNamed) hNamed.1, hSame⟩

/-- Extract `ResidentAllocator.oomTrapFunction g` in `art.linked.functions` from
`compileBinaryArtifact` and `HeapStart art.linked g` (via `.allocator` + `allocateFunction` injectivity). -/
theorem compiled_oomTrap_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {g : Nat}
    (ok : compileBinaryArtifact program entries = .ok art)
    (valid : Fir.Wasm.validateModule art.linked = .ok ())
    (frontier : Linker.HeapStart art.linked g) :
    Kept art.linked.functions [ResidentAllocator.oomTrapFunction g] := by
  unfold compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hLinkedEq : art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | split at ok | cases ok
    rfl
  rw [hLinkedEq] at valid frontier ⊢
  have hLink := CompiledAbi.mapError_ok hMade
  unfold ResidentPanicReport.link at hLink
  obtain ⟨⟨p, d'⟩, _, hLink⟩ := bind_ok hLink; dsimp only at hLink
  obtain ⟨l, hLM, hLink⟩ := bind_ok hLink
  obtain ⟨r, hLast, hLink⟩ := bind_ok hLink
  cases hLink
  have hLM' : ResidentLinker.linkModule {
      ResidentLinker.closedApplicationAvailablePolicy (prepare source)
        (entries.map Fir.Wasm.Symbol.binaryName) with
      publicExports := (ResidentLinker.closedApplicationAvailablePolicy (prepare source)
        (entries.map Fir.Wasm.Symbol.binaryName)).publicExports.map
        (·.push ResidentPanicReport.resetName) } p = .ok l := CompiledAbi.mapError_ok hLM
  have hHasAllocStep : .allocator ∈ (ResidentLinker.closedApplicationAvailablePolicy
      (prepare source) (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList := by
    obtain ⟨pre, mid, hOrd, _⟩ := HelperStays.available_order (prepare source)
    unfold ResidentLinker.closedApplicationAvailablePolicy
    rw [hOrd]; simp
  have hInstallAlloc : ∀ m0 out0, applyStep false .allocator m0 = .ok out0 →
      ∃ fs, (∃ k, fs = [ResidentAllocator.allocateFunction k, ResidentAllocator.oomTrapFunction k]) ∧
        Group fs ∧ Has out0.functions fs ∧
        (∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true) := by
    intro m0 out0 h0
    unfold applyStep at h0; dsimp only at h0
    have h0' := CompiledAbi.mapError_ok h0
    have hP : Post (fun r => ∃ k, ResidentAllocator.allocateFunction k ∈ r.functions ∧
        ResidentAllocator.oomTrapFunction k ∈ r.functions)
        (ResidentAllocator.install m0 false) := by
      unfold ResidentAllocator.install; simp only [Bool.false_eq_true, ite_false]; post
      all_goals
        refine ⟨m0.cacheGlobalCount + m0.globals.size, ?_, ?_⟩ <;>
          (apply Array.mem_append_right; simp [ResidentAllocator.functions])
    obtain ⟨k, hA, hO⟩ := hP out0 h0'
    refine ⟨[ResidentAllocator.allocateFunction k, ResidentAllocator.oomTrapFunction k],
      ⟨k, rfl⟩, ?_, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · refine ⟨allocateFunction_settled k, ?_⟩
        exact Calls.imp (fun _ h => False.elim h) _ (by
          simp [ResidentAllocator.allocateFunction, trapWhenTrue, requireAligned,
            reuseSearchBody, validateCandidateBody, bucketAddressBody, oomWhenTrue,
            pagesForEnd, Calls, CallsOne])
      · refine ⟨oomTrapFunction_settled k, ?_⟩
        simp [ResidentAllocator.oomTrapFunction, Calls, CallsOne]
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨_, hA, .refl _⟩
      · exact ⟨_, hO, .refl _⟩
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact allocateFunction_real k
      · exact ⟨by simp [ResidentAllocator.oomTrapFunction], isHelper_oomTrapName⟩
  unfold ResidentLinker.linkModule at hLM'
  simp only [ResidentLinker.closedApplicationAvailablePolicy, Bool.false_eq_true, ↓reduceIte,
    Option.map_some] at hLM'
  obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
  split at hLM'
  case h_2 => cases hLM'
  obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
  obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
  obtain ⟨s0, _, hLM'⟩ := bind_ok hLM'
  split at hLM'
  case h_2 => cases hLM'
  obtain ⟨x, hSteps, hLM'⟩ := bind_ok hLM'
  obtain ⟨y, hPruned, hLM'⟩ := bind_ok hLM'
  obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
  cases hLM'
  obtain ⟨fs, ⟨k, rfl⟩, _, hHasX⟩ := planned_has_group rfl rfl
    (fun fs => ∃ k, fs = [ResidentAllocator.allocateFunction k, ResidentAllocator.oomTrapFunction k])
    hInstallAlloc _ _ #[] s0 x hSteps (.inr hHasAllocStep)
  obtain ⟨live, names, at_, old, new, pruned⟩ := prune_shape (CompiledAbi.mapError_ok hPruned)
  generalize place names at_ old new _ = ρ at pruned
  have allocateFunction_free : Linker.Free ResidentAllocator.allocateName :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have oomTrapFunction_free : Linker.Free ResidentAllocator.oomTrapName :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hKeptPair : Kept linked.functions
      [ResidentAllocator.allocateFunction (ρ k), ResidentAllocator.oomTrapFunction (ρ k)] := by
    intro f hf ⟨h, hAt, hName⟩
    have hFreeF : Linker.Free f.name := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact allocateFunction_free
      · exact oomTrapFunction_free
    have hThere : ∃ h ∈ l.functions, h.name = f.name := by
      obtain ⟨q, hMemQ, hEq⟩ := reserveRange_names hLast hAt
      rcases installBounds_names hMemQ with hBad | ⟨q', hMemQ', hEq'⟩
      · exact absurd ((hName.symm.trans hEq.symm).trans hBad) hFreeF.2.1
      · exact ⟨q', hMemQ', hEq'.trans (hEq.trans hName)⟩
    obtain ⟨h0, hInY, hName0⟩ := hThere
    have hInYList : h0 ∈ l.functions.toList := by simpa using hInY
    rw [pruned.functions] at hInYList
    obtain ⟨h', hMem', rfl⟩ := List.mem_map.mp hInYList
    have hAlive := (List.mem_filter.mp hMem').2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · obtain ⟨kA, hInX, hSameA⟩ := hHasX (ResidentAllocator.allocateFunction k) (by simp)
      have hInOutY : { kA with body := Linker.regl ρ kA.body } ∈ l.functions := by
        have hMemL : { kA with body := Linker.regl ρ kA.body } ∈ l.functions.toList := by
          rw [pruned.functions]
          refine List.mem_map.mpr ⟨kA, List.mem_filter.mpr ⟨by simpa using hInX, ?_⟩, rfl⟩
          have hEqN : kA.name = h'.name := hSameA.name.trans hName0.symm
          rw [hEqN]; exact hAlive
        simpa using hMemL
      have hFreeK : Linker.Free kA.name := hSameA.name ▸ allocateFunction_free
      have hInLinked := reserveRange_keeps hLast (installBounds_keeps _ _ hInOutY hFreeK) hFreeK.1
      exact ⟨{ kA with body := Linker.regl ρ kA.body }, hInLinked,
        hSameA.name, hSameA.params, hSameA.results, hSameA.locals,
        by dsimp only; rw [hSameA.body, allocate_place]⟩
    · obtain ⟨kO, hInX, hSameO⟩ := hHasX (ResidentAllocator.oomTrapFunction k) (by simp)
      have hInOutY : { kO with body := Linker.regl ρ kO.body } ∈ l.functions := by
        have hMemL : { kO with body := Linker.regl ρ kO.body } ∈ l.functions.toList := by
          rw [pruned.functions]
          refine List.mem_map.mpr ⟨kO, List.mem_filter.mpr ⟨by simpa using hInX, ?_⟩, rfl⟩
          have hEqN : kO.name = h'.name := hSameO.name.trans hName0.symm
          rw [hEqN]; exact hAlive
        simpa using hMemL
      have hFreeK : Linker.Free kO.name := hSameO.name ▸ oomTrapFunction_free
      have hInLinked := reserveRange_keeps hLast (installBounds_keeps _ _ hInOutY hFreeK) hFreeK.1
      exact ⟨{ kO with body := Linker.regl ρ kO.body }, hInLinked,
        hSameO.name, hSameO.params, hSameO.results, hSameO.locals,
        by dsimp only; rw [hSameO.body, oomTrap_place]⟩
  obtain ⟨kA, hMemA, hSameA⟩ := hKeptPair (ResidentAllocator.allocateFunction (ρ k)) (by simp)
    ⟨ResidentAllocator.allocateFunction g, frontier.allocator, rfl⟩
  have hEqA : kA = ResidentAllocator.allocateFunction g := by
    obtain ⟨i1, h1, hEq1⟩ := Array.mem_iff_getElem.mp hMemA
    obtain ⟨i2, h2, hEq2⟩ := Array.mem_iff_getElem.mp frontier.allocator
    have hFnNodup : (linked.functions.toList.map (·.name)).Nodup := by
      simpa using (List.nodup_append.mp
        (FirTalos.Concrete.declarationNames_nodup_of_validateModule valid)).2.1
    have hIdxEq : i1 = i2 := by
      have hN1 : (linked.functions.toList.map (·.name))[i1]'(by simpa using h1) =
          ResidentAllocator.allocateName := by
        rw [List.getElem_map, Array.getElem_toList, hEq1, hSameA.name]; rfl
      have hN2 : (linked.functions.toList.map (·.name))[i2]'(by simpa using h2) =
          ResidentAllocator.allocateName := by
        rw [List.getElem_map, Array.getElem_toList, hEq2]; rfl
      exact (List.Nodup.getElem_inj_iff hFnNodup).mp (hN1.trans hN2.symm)
    subst hIdxEq; exact hEq1.symm.trans hEq2
  have hRhoEq : ρ k = g := allocateFunction_body_inj (by rw [← hSameA.body, hEqA])
  rw [hRhoEq] at hKeptPair
  intro f hf hThere
  exact hKeptPair f (by simp [List.mem_singleton.mp hf]) hThere

/-- The 3 `ResidentNumeric` helpers needed by `Nat.add` and `Nat.sub`. -/
private def numericArithHelpers : List FwFunction := [
  ResidentNumeric.allocateOneLimbFunction,
  ResidentNumeric.makeNaturalFunction,
  ResidentNumeric.naturalSumFunction]

/-- The 19 `ResidentBigNumeric` helpers needed by `Nat.add` and `Nat.sub`. -/
private def bigNatAddSubHelpers : List FwFunction := [
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentBigNumeric.magnitudeCountFunction,
  ResidentBigNumeric.magnitudeLowFunction,
  ResidentBigNumeric.magnitudeHighFunction,
  ResidentBigNumeric.allocateFunction,
  ResidentBigNumeric.sumCarryFromFunction,
  ResidentBigNumeric.writeSumFromFunction,
  ResidentBigNumeric.natAddFunction,
  ResidentBigNumeric.compareAtFunction,
  ResidentBigNumeric.compareFunction,
  ResidentBigNumeric.differenceScanFromFunction,
  ResidentBigNumeric.writeDifferenceFromFunction,
  ResidentBigNumeric.differenceLowFunction,
  ResidentBigNumeric.differenceHighFunction,
  ResidentBigNumeric.natSubFunction]

private theorem numericArithHelpers_inv : ∀ f ∈ numericArithHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [numericArithHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])

private theorem bigNatAddSubHelpers_inv : ∀ f ∈ bigNatAddSubHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [bigNatAddSubHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natAddHelpers_invariants _ (by simp [natAddHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])
  · exact natSubHelpers_invariants _ (by simp [natSubHelpers])

private theorem numericArithHelpers_real :
    ∀ f ∈ numericArithHelpers, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f hf
  simp only [numericArithHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> exact ⟨by decide, by decide +kernel⟩

private theorem bigNatAddSubHelpers_real :
    ∀ f ∈ bigNatAddSubHelpers, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f hf
  simp only [bigNatAddSubHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by decide, by decide +kernel⟩

private theorem closedFamily_split (m : FwModule) (target : ResidentLinker.Step)
    (hMem : target ∈ [ResidentLinker.Step.numericAvailable, .bigNumeric, .natArithmeticAvailable,
      .fixedWidthAvailable, .floatAvailable, .arraysTrustedAvailable, .byteArraysTrustedAvailable,
      .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable,
      .stringOperationsAvailable, .hashAvailable, .nameAvailable, .stringLiterals,
      .fallbacksAvailable]) :
    ∃ pre tail,
      (ResidentLinker.closedApplicationAvailablePolicy m (Array.map Fir.Wasm.Symbol.binaryName #[])).steps.toList =
        pre ++ (tail ++ [.directSelfTailCallsAvailable]) ∧
      target ∈ tail ∧
      ∀ s ∈ tail, isTailCallStep s = false ∧ requiresMaterializedBodies s = false := by
  refine ⟨(ResidentLinker.availableCommonSteps m).toList,
    [.numericAvailable, .bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
      .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable, .natShiftAvailable,
      .platformAvailable, .usizeAvailable, .stringOperationsAvailable, .hashAvailable, .nameAvailable,
      .stringLiterals, .fallbacksAvailable], ?_, hMem, ?_⟩
  · unfold ResidentLinker.closedApplicationAvailablePolicy ResidentLinker.closedApplicationFamilySteps
    simp
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem compiled_numericArith_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact}
    (ok : compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions numericArithHelpers := by
  unfold compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hLinkedEq : art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | split at ok | cases ok
    rfl
  rw [hLinkedEq]
  refine link_tail_batch_ships (target := .numericAvailable)
    (fun f hf => (numericArithHelpers_inv f hf).settled)
    (fun f hf => (numericArithHelpers_inv f hf).still)
    (fun f hf => (numericArithHelpers_inv f hf).free)
    numericArithHelpers_real ?_ rfl ?_ (CompiledAbi.mapError_ok hMade)
  · intro m0 out0 h0
    unfold applyStep at h0; dsimp only at h0
    have hP : Post (fun r => ∀ f ∈ ResidentNumeric.internalFunctions, f ∈ r.functions)
        (ResidentNumeric.internalizeAvailable m0 false) := by
      unfold ResidentNumeric.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
      intro f hf
      exact Array.mem_append_left _ (Array.mem_append_right _ hf)
    have hInt := hP out0 (CompiledAbi.mapError_ok h0)
    intro f hf
    simp only [numericArithHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      exact ⟨_, hInt _ (by simp [ResidentNumeric.internalFunctions]), .refl _⟩
  · simpa [ResidentLinker.closedApplicationAvailablePolicy] using
      closedFamily_split (prepare source) .numericAvailable (by simp)

theorem compiled_bigNatAddSub_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact}
    (ok : compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions bigNatAddSubHelpers := by
  unfold compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hLinkedEq : art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | split at ok | cases ok
    rfl
  rw [hLinkedEq]
  refine link_tail_batch_ships (target := .bigNumeric)
    (fun f hf => (bigNatAddSubHelpers_inv f hf).settled)
    (fun f hf => (bigNatAddSubHelpers_inv f hf).still)
    (fun f hf => (bigNatAddSubHelpers_inv f hf).free)
    bigNatAddSubHelpers_real ?_ rfl ?_ (CompiledAbi.mapError_ok hMade)
  · intro m0 out0 h0
    have ⟨hInt, hExt⟩ := bigNumeric_step_installs_all h0
    intro f hf
    simp only [bigNatAddSubHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine ⟨_, hExt _ ?_, .refl _⟩; simp [ResidentBigNumeric.externalFunctions]; done)
      | (refine ⟨_, hInt _ ?_, .refl _⟩; simp [ResidentBigNumeric.internalFunctions,
          ResidentBigNumeric.validationAndAccessFunctions, ResidentBigNumeric.limbFunctions])
  · simpa [ResidentLinker.closedApplicationAvailablePolicy] using
      closedFamily_split (prepare source) .bigNumeric (by simp)

/-! ### 2b. Transitive `NatAddInstalled` and `NatSubInstalled` extraction from `Decoded` -/

private theorem callee_mem_of_valid {linked : FwModule} {f : FwFunction} {callee : Name}
    (valid : Fir.Wasm.validateModule linked = .ok ())
    (closed : linked.imports = #[])
    (mem : f ∈ linked.functions)
    (called : .declaration callee ∈ FirTalos.Renaming.callees f.body) :
    ∃ h ∈ linked.functions, h.name = callee := by
  have ok := Fir.Wasm.validateFunction_ok_of_validateModule linked f valid (by simpa using mem)
  obtain ⟨_, _, _, checked, _⟩ := Fir.Wasm.validateFunction_facts ok
  obtain ⟨_, sig⟩ := FirTalos.Renaming.checked_calls checked (.declaration callee) called
  have sig' := (FirTalos.Renaming.checkIndex_signature linked (.declaration callee)).symm.trans sig
  simp only [Fir.Wasm.Module.callSignature?, closed, Array.find?_empty] at sig'
  cases hF : linked.functions.find? (·.name == callee) with
  | none => simp [hF] at sig'
  | some h => exact ⟨h, Array.mem_of_find?_eq_some hF, beq_iff_eq.mp (by simpa using Array.find?_some hF)⟩

private theorem callIndex_of_mem_name {linked : FwModule} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {nm : Name}
    (d : Decoded linked bytes rows decoded)
    (hThere : ∃ h ∈ linked.functions, h.name = nm) :
    ∃ idx, FirTalos.callIndex? linked (.declaration nm) = some idx := by
  obtain ⟨h, hMem, hNm⟩ := hThere
  obtain ⟨idx, _, hCall, _, _, _⟩ := decoded_func_of_mem d hMem
  rw [hNm] at hCall; exact ⟨idx, hCall⟩

private theorem kept_decode_same {linked : FwModule} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {fs : List FwFunction}
    (d : Decoded linked bytes rows decoded)
    (hKept : Kept linked.functions fs) {u : FwFunction} (hu : u ∈ fs)
    (hThere : ∃ h ∈ linked.functions, h.name = u.name) :
    ∃ idx actual fn,
      actual ∈ linked.functions ∧
      Same u actual ∧
      FirTalos.callIndex? linked (.declaration u.name) = some idx ∧
      FirTalos.function linked actual = .ok fn ∧
      (translated linked rows).funcs[idx]? = some fn := by
  obtain ⟨actual, hMem, hSame⟩ := hKept u hu hThere
  obtain ⟨idx, fn, hCall, _, hAdapt, hAt⟩ := decoded_func_of_mem d hMem
  rw [hSame.name] at hCall
  exact ⟨idx, actual, fn, hMem, hSame, hCall, hAdapt, hAt⟩

/-- Extract `NatBigCoreInstalled` whenever `validateNatural`, `makeNatural`,
`ResidentBigNumeric.allocate`, `magnitudeCount`, `magnitudeLow`, and `magnitudeHigh`
are present in `art.linked`. -/
private theorem natBigCoreInstalled_of_mem {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName)
    (hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName)
    (hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName)
    (hMC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeCountName)
    (hML : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeLowName)
    (hMH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeHighName) :
    Nonempty (NatBigCoreInstalled art.linked (translated art.linked rows) g) := by
  have hKeptNum := compiled_numericArith_ships compiled
  have hKeptBig := compiled_bigNatAddSub_ships compiled
  have hKeptOom := compiled_oomTrap_ships compiled d.valid frontier
  obtain ⟨allocIdx, allocFn, hAllocCall, _, hAllocAdapt, hAllocAt⟩ :=
    decoded_func_of_mem d frontier.allocator
  obtain ⟨vnIdx, vnAct, vnFn, hVnMem, hVnSame, hVnCall, hVnAdapt, hVnAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.validateNaturalFunction)
      (by simp [bigNatAddSubHelpers]) hVN
  have hVC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateCommonName :=
    callee_mem_of_valid d.valid d.closed hVnMem (hVnSame.body ▸ (by decide +kernel))
  obtain ⟨vcIdx, vcAct, vcFn, _, hVcSame, hVcCall, hVcAdapt, hVcAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.validateCommonFunction)
      (by simp [bigNatAddSubHelpers]) hVC
  obtain ⟨mnIdx, mnAct, mnFn, hMnMem, hMnSame, hMnCall, hMnAdapt, hMnAt⟩ :=
    kept_decode_same d hKeptNum (u := ResidentNumeric.makeNaturalFunction)
      (by simp [numericArithHelpers]) hMN
  have hOL : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.allocateOneLimbName :=
    callee_mem_of_valid d.valid d.closed hMnMem (hMnSame.body ▸ (by decide +kernel))
  obtain ⟨olIdx, olAct, olFn, _, hOlSame, hOlCall, hOlAdapt, hOlAt⟩ :=
    kept_decode_same d hKeptNum (u := ResidentNumeric.allocateOneLimbFunction)
      (by simp [numericArithHelpers]) hOL
  obtain ⟨baIdx, baAct, baFn, hBaMem, hBaSame, hBaCall, hBaAdapt, hBaAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.allocateFunction)
      (by simp [bigNatAddSubHelpers]) hBA
  have hOomThere : ∃ h ∈ art.linked.functions, h.name = ResidentAllocator.oomTrapName :=
    callee_mem_of_valid d.valid d.closed hBaMem (hBaSame.body ▸ (by decide +kernel))
  obtain ⟨oomIdx, oomAct, oomFn, _, hOomSame, hOomCall, hOomAdapt, hOomAt⟩ :=
    kept_decode_same d hKeptOom (u := ResidentAllocator.oomTrapFunction g)
      (by simp) hOomThere
  have hOomEq : oomAct = ResidentAllocator.oomTrapFunction g :=
    same_eq_of_locals_empty hOomSame rfl
  rw [hOomEq] at hOomAdapt
  obtain ⟨mcIdx, mcAct, mcFn, hMcMem, hMcSame, hMcCall, hMcAdapt, hMcAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.magnitudeCountFunction)
      (by simp [bigNatAddSubHelpers]) hMC
  obtain ⟨mlIdx, mlAct, mlFn, hMlMem, hMlSame, hMlCall, hMlAdapt, hMlAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.magnitudeLowFunction)
      (by simp [bigNatAddSubHelpers]) hML
  obtain ⟨mhIdx, mhAct, mhFn, hMhMem, hMhSame, hMhCall, hMhAdapt, hMhAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.magnitudeHighFunction)
      (by simp [bigNatAddSubHelpers]) hMH
  have hNC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalCountName :=
    callee_mem_of_valid d.valid d.closed hMcMem (hMcSame.body ▸ (by decide +kernel))
  have hNL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalLowName :=
    callee_mem_of_valid d.valid d.closed hMlMem (hMlSame.body ▸ (by decide +kernel))
  have hNH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalHighName :=
    callee_mem_of_valid d.valid d.closed hMhMem (hMhSame.body ▸ (by decide +kernel))
  obtain ⟨ncIdx, ncAct, ncFn, _, hNcSame, hNcCall, hNcAdapt, hNcAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalCountFunction)
      (by simp [bigNatAddSubHelpers]) hNC
  obtain ⟨nlIdx, nlAct, nlFn, _, hNlSame, hNlCall, hNlAdapt, hNlAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalLowFunction)
      (by simp [bigNatAddSubHelpers]) hNL
  obtain ⟨nhIdx, nhAct, nhFn, _, hNhSame, hNhCall, hNhAdapt, hNhAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalHighFunction)
      (by simp [bigNatAddSubHelpers]) hNH
  have hIC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerCountName :=
    callee_mem_of_valid d.valid d.closed hMcMem (hMcSame.body ▸ (by decide +kernel))
  have hIL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerLowName :=
    callee_mem_of_valid d.valid d.closed hMlMem (hMlSame.body ▸ (by decide +kernel))
  have hIH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerHighName :=
    callee_mem_of_valid d.valid d.closed hMhMem (hMhSame.body ▸ (by decide +kernel))
  obtain ⟨icIdx, hIcCall⟩ := callIndex_of_mem_name d hIC
  obtain ⟨ilIdx, hIlCall⟩ := callIndex_of_mem_name d hIL
  obtain ⟨ihIdx, hIhCall⟩ := callIndex_of_mem_name d hIH
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hMem32 : (translated art.linked rows).memIs64 = false := by
    unfold Wasm.Module.memIs64 translated
    cases art.linked.memory <;> rfl
  let core : NatCoreInstalled art.linked (translated art.linked rows) := {
    validateCommonIdx := vcIdx, validateNaturalIdx := vnIdx,
    naturalCountIdx := ncIdx, naturalLowIdx := nlIdx, naturalHighIdx := nhIdx,
    makeNaturalIdx := mnIdx,
    validateCommonActual := vcAct, validateNaturalActual := vnAct,
    naturalLowActual := nlAct, naturalHighActual := nhAct,
    validateCommonFn := vcFn, validateNaturalFn := vnFn,
    naturalCountFn := ncFn, naturalLowFn := nlFn, naturalHighFn := nhFn,
    makeNaturalFn := mnFn,
    validateCommonFound := hVcCall, validateNaturalFound := hVnCall,
    naturalCountFound := hNcCall, naturalLowFound := hNlCall, naturalHighFound := hNhCall,
    makeNaturalFound := hMnCall,
    validateCommonSame := hVcSame, validateNaturalSame := hVnSame,
    naturalLowSame := hNlSame, naturalHighSame := hNhSame,
    validateCommonAdapted := hVcAdapt, validateNaturalAdapted := hVnAdapt,
    naturalCountAdapted := naturalCount_adapt_of_same hNcSame hNcAdapt,
    naturalLowAdapted := hNlAdapt, naturalHighAdapted := hNhAdapt,
    makeNaturalAdapted := makeNatural_adapt_of_same hMnSame hMnAdapt,
    validateCommonNotImp := by simp [hClosed],
    validateNaturalNotImp := by simp [hClosed],
    naturalCountNotImp := by simp [hClosed],
    naturalLowNotImp := by simp [hClosed],
    naturalHighNotImp := by simp [hClosed],
    makeNaturalNotImp := by simp [hClosed],
    validateCommonAt := by simpa [hClosed] using hVcAt,
    validateNaturalAt := by simpa [hClosed] using hVnAt,
    naturalCountAt := by simpa [hClosed] using hNcAt,
    naturalLowAt := by simpa [hClosed] using hNlAt,
    naturalHighAt := by simpa [hClosed] using hNhAt,
    makeNaturalAt := by simpa [hClosed] using hMnAt }
  exact ⟨{
    closed := hClosed, memory32 := hMem32, core := core,
    allocIdx := allocIdx, oomIdx := oomIdx, oneLimbIdx := olIdx, bigAllocIdx := baIdx,
    magCountIdx := mcIdx, magLowIdx := mlIdx, magHighIdx := mhIdx,
    intCountIdx := icIdx, intLowIdx := ilIdx, intHighIdx := ihIdx,
    allocFn := allocFn, oomFn := oomFn, oneLimbFn := olFn, bigAllocFn := baFn,
    magCountFn := mcFn, magLowActual := mlAct, magLowFn := mlFn,
    magHighActual := mhAct, magHighFn := mhFn,
    allocCall := hAllocCall, oomCall := hOomCall, oneLimbCall := hOlCall, bigAllocCall := hBaCall,
    magCountCall := hMcCall, magLowCall := hMlCall, magHighCall := hMhCall,
    intCountCall := hIcCall, intLowCall := hIlCall, intHighCall := hIhCall,
    allocAdapted := hAllocAdapt, allocFound := hAllocAt,
    oomAdapted := hOomAdapt, oomFound := hOomAt,
    oneLimbAdapted := allocateOneLimb_adapt_of_same hOlSame hOlAdapt, oneLimbFound := hOlAt,
    bigAllocAdapted := bigAllocate_adapt_of_same hBaSame hBaAdapt, bigAllocFound := hBaAt,
    magCountAdapted := magnitudeCount_adapt_of_same hMcSame hMcAdapt, magCountFound := hMcAt,
    magLowSame := hMlSame, magLowAdapted := hMlAdapt, magLowFound := hMlAt,
    magHighSame := hMhSame, magHighAdapted := hMhAdapt, magHighFound := hMhAt }⟩

/-- Whenever `ResidentBigNumeric.natAddFunction` survives pruning in `art.linked`,
extract the complete `NatAddInstalled` record at its exact `callIndex?`! -/
theorem natAddInstalled_of_decoded {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (there : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.natAddFunction.name) :
    ∃ (inst : NatAddInstalled art.linked (translated art.linked rows) g),
      FirTalos.callIndex? art.linked (.declaration ResidentBigNumeric.natAddFunction.name) =
        some inst.natAddIdx := by
  have hKeptNum := compiled_numericArith_ships compiled
  have hKeptBig := compiled_bigNatAddSub_ships compiled
  obtain ⟨addIdx, addAct, addFn, hAddMem, hAddSame, hAddCall, hAddAdapt, hAddAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.natAddFunction)
      (by simp [bigNatAddSubHelpers]) there
  have hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName :=
    callee_mem_of_valid d.valid d.closed hAddMem (hAddSame.body ▸ (by decide +kernel))
  have hNS : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.naturalSumName :=
    callee_mem_of_valid d.valid d.closed hAddMem (hAddSame.body ▸ (by decide +kernel))
  have hMC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeCountName :=
    callee_mem_of_valid d.valid d.closed hAddMem (hAddSame.body ▸ (by decide +kernel))
  have hSC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.sumCarryFromName :=
    callee_mem_of_valid d.valid d.closed hAddMem (hAddSame.body ▸ (by decide +kernel))
  have hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName :=
    callee_mem_of_valid d.valid d.closed hAddMem (hAddSame.body ▸ (by decide +kernel))
  have hWS : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.writeSumFromName :=
    callee_mem_of_valid d.valid d.closed hAddMem (hAddSame.body ▸ (by decide +kernel))
  obtain ⟨nsIdx, nsAct, nsFn, hNsMem, hNsSame, hNsCall, hNsAdapt, hNsAt⟩ :=
    kept_decode_same d hKeptNum (u := ResidentNumeric.naturalSumFunction)
      (by simp [numericArithHelpers]) hNS
  obtain ⟨scIdx, scAct, scFn, hScMem, hScSame, hScCall, hScAdapt, hScAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.sumCarryFromFunction)
      (by simp [bigNatAddSubHelpers]) hSC
  obtain ⟨wsIdx, wsAct, wsFn, _, hWsSame, hWsCall, hWsAdapt, hWsAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.writeSumFromFunction)
      (by simp [bigNatAddSubHelpers]) hWS
  have hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName :=
    callee_mem_of_valid d.valid d.closed hNsMem (hNsSame.body ▸ (by decide +kernel))
  have hML : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeLowName :=
    callee_mem_of_valid d.valid d.closed hScMem (hScSame.body ▸ (by decide +kernel))
  have hMH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeHighName :=
    callee_mem_of_valid d.valid d.closed hScMem (hScSame.body ▸ (by decide +kernel))
  obtain ⟨big⟩ := natBigCoreInstalled_of_mem compiled d frontier hVN hMN hBA hMC hML hMH
  exact ⟨{
    big := big,
    natSumIdx := nsIdx, sumCarryIdx := scIdx, writeSumIdx := wsIdx, natAddIdx := addIdx,
    natSumFn := nsFn, sumCarryActual := scAct, sumCarryFn := scFn,
    writeSumActual := wsAct, writeSumFn := wsFn,
    natAddActual := addAct, natAddFn := addFn,
    natSumCall := hNsCall, sumCarryCall := hScCall, writeSumCall := hWsCall,
    natSumAdapted := naturalSum_adapt_of_same hNsSame hNsAdapt, natSumFound := hNsAt,
    sumCarrySame := hScSame, sumCarryAdapted := hScAdapt, sumCarryFound := hScAt,
    writeSumSame := hWsSame, writeSumAdapted := hWsAdapt, writeSumFound := hWsAt,
    natAddSame := hAddSame, natAddAdapted := hAddAdapt, natAddFound := hAddAt }, hAddCall⟩

/-- Whenever `ResidentBigNumeric.natSubFunction` survives pruning in `art.linked`,
extract the complete `NatSubInstalled` record at its exact `callIndex?`! -/
theorem natSubInstalled_of_decoded {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (there : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.natSubFunction.name) :
    ∃ (inst : NatSubInstalled art.linked (translated art.linked rows) g),
      FirTalos.callIndex? art.linked (.declaration ResidentBigNumeric.natSubFunction.name) =
        some inst.natSubIdx := by
  have hKeptBig := compiled_bigNatAddSub_ships compiled
  obtain ⟨subIdx, subAct, subFn, hSubMem, hSubSame, hSubCall, hSubAdapt, hSubAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.natSubFunction)
      (by simp [bigNatAddSubHelpers]) there
  have hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hCmp : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.compareName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hDS : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.differenceScanFromName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hDL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.differenceLowName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hDH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.differenceHighName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hWD : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.writeDifferenceFromName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  obtain ⟨cmpIdx, cmpAct, cmpFn, hCmpMem, hCmpSame, hCmpCall, hCmpAdapt, hCmpAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.compareFunction)
      (by simp [bigNatAddSubHelpers]) hCmp
  have hCmpAtT : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.compareAtName :=
    callee_mem_of_valid d.valid d.closed hCmpMem (hCmpSame.body ▸ (by decide +kernel))
  obtain ⟨caIdx, caAct, caFn, _, hCaSame, hCaCall, hCaAdapt, hCaAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.compareAtFunction)
      (by simp [bigNatAddSubHelpers]) hCmpAtT
  obtain ⟨dsIdx, dsAct, dsFn, hDsMem, hDsSame, hDsCall, hDsAdapt, hDsAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.differenceScanFromFunction)
      (by simp [bigNatAddSubHelpers]) hDS
  obtain ⟨dlIdx, dlAct, dlFn, _, hDlSame, hDlCall, hDlAdapt, hDlAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.differenceLowFunction)
      (by simp [bigNatAddSubHelpers]) hDL
  obtain ⟨dhIdx, dhAct, dhFn, _, hDhSame, hDhCall, hDhAdapt, hDhAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.differenceHighFunction)
      (by simp [bigNatAddSubHelpers]) hDH
  obtain ⟨wdIdx, wdAct, wdFn, _, hWdSame, hWdCall, hWdAdapt, hWdAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.writeDifferenceFromFunction)
      (by simp [bigNatAddSubHelpers]) hWD
  have hMC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeCountName :=
    callee_mem_of_valid d.valid d.closed hSubMem (hSubSame.body ▸ (by decide +kernel))
  have hML : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeLowName :=
    callee_mem_of_valid d.valid d.closed hDsMem (hDsSame.body ▸ (by decide +kernel))
  have hMH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.magnitudeHighName :=
    callee_mem_of_valid d.valid d.closed hDsMem (hDsSame.body ▸ (by decide +kernel))
  obtain ⟨big⟩ := natBigCoreInstalled_of_mem compiled d frontier hVN hMN hBA hMC hML hMH
  exact ⟨{
    big := big,
    cmpAtIdx := caIdx, cmpIdx := cmpIdx, diffScanIdx := dsIdx, diffLowIdx := dlIdx,
    diffHighIdx := dhIdx, writeDiffIdx := wdIdx, natSubIdx := subIdx,
    cmpAtActual := caAct, cmpAtFn := caFn, cmpActual := cmpAct, cmpFn := cmpFn,
    diffScanActual := dsAct, diffScanFn := dsFn, diffLowActual := dlAct, diffLowFn := dlFn,
    diffHighActual := dhAct, diffHighFn := dhFn, writeDiffActual := wdAct, writeDiffFn := wdFn,
    natSubActual := subAct, natSubFn := subFn,
    cmpAtCall := hCaCall, cmpCall := hCmpCall, diffScanCall := hDsCall, diffLowCall := hDlCall,
    diffHighCall := hDhCall, writeDiffCall := hWdCall,
    cmpAtSame := hCaSame, cmpAtAdapted := hCaAdapt, cmpAtFound := hCaAt,
    cmpSame := hCmpSame, cmpAdapted := hCmpAdapt, cmpFound := hCmpAt,
    diffScanSame := hDsSame, diffScanAdapted := hDsAdapt, diffScanFound := hDsAt,
    diffLowSame := hDlSame, diffLowAdapted := hDlAdapt, diffLowFound := hDlAt,
    diffHighSame := hDhSame, diffHighAdapted := hDhAdapt, diffHighFound := hDhAt,
    writeDiffSame := hWdSame, writeDiffAdapted := hWdAdapt, writeDiffFound := hWdAt,
    natSubSame := hSubSame, natSubAdapted := hSubAdapt, natSubFound := hSubAt }, hSubCall⟩

/-! ## Section 3: Inline Call-Site Decode, `Walk`/`Exhausts` Combinators, & `Operation` -/

/-- Decoded Wasm program for `natAddCallSiteBody`. -/
def natAddCallSiteProgram (i leftIdx rightIdx payloadIdx resIdx : Nat) : Wasm.Program :=
  [ .localSet rightIdx,
    .localSet leftIdx,
    .localGet leftIdx, .const 1, .and,
    .localGet rightIdx, .const 1, .and,
    .and,
    .iff 0 0
      [ .localGet leftIdx, .const 1, .shrU,
        .localGet rightIdx, .const 1, .shrU,
        .add,
        .localSet payloadIdx,
        .localGet payloadIdx, .const 2147483648, .ltU,
        .iff 0 0
          [ .localGet payloadIdx, .extendUI32, .constI64 1, .shlI64, .constI64 1, .orI64, .wrapI64,
            .localSet resIdx ]
          [ .localGet leftIdx, .localGet rightIdx, .call i, .localSet resIdx ] ]
      [ .localGet leftIdx, .localGet rightIdx, .call i, .localSet resIdx ],
    .localGet resIdx ]

/-- Decoded Wasm program for `natSubCallSiteBody`. -/
def natSubCallSiteProgram (i leftIdx rightIdx resIdx : Nat) : Wasm.Program :=
  [ .localSet rightIdx,
    .localSet leftIdx,
    .localGet leftIdx, .const 1, .and,
    .localGet rightIdx, .const 1, .and,
    .and,
    .iff 0 0
      [ .localGet leftIdx, .localGet rightIdx, .ltU,
        .iff 0 0
          [ .const 1, .localSet resIdx ]
          [ .localGet leftIdx, .localGet rightIdx, .sub, .const 1, .add, .extendUI32, .wrapI64,
            .localSet resIdx ] ]
      [ .localGet leftIdx, .localGet rightIdx, .call i, .localSet resIdx ],
    .localGet resIdx ]

private theorem instructions_natAddCallSite_decode {out : FwModule}
    {g : FwFunction} {L : FirTalos.LabelContext} {q : Wasm.Program}
    (hCode : FirTalos.instructions out g L
      (natAddCallSiteBody ResidentBigNumeric.natAddFunction.name) = .ok q) :
    ∃ leftIdx rightIdx payloadIdx resIdx i,
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddLeftLocal = some leftIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddRightLocal = some rightIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddPayloadLocal = some payloadIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddResultLocal = some resIdx ∧
      FirTalos.callIndex? out (.declaration ResidentBigNumeric.natAddFunction.name) = some i ∧
      leftIdx ≠ rightIdx ∧ payloadIdx ≠ leftIdx ∧ payloadIdx ≠ rightIdx ∧
      q = natAddCallSiteProgram i leftIdx rightIdx payloadIdx resIdx := by
  unfold natAddCallSiteBody at hCode
  obtain ⟨j1, q1, h1, hCode1, rfl⟩ := Linker.instructions_cons hCode
  obtain ⟨j2, q2, h2, hCode2, rfl⟩ := Linker.instructions_cons hCode1
  obtain ⟨j3, q3, h3, hCode3, rfl⟩ := Linker.instructions_cons hCode2
  obtain ⟨j4, q4, h4, hCode4, rfl⟩ := Linker.instructions_cons hCode3
  obtain ⟨j5, q5, h5, hCode5, rfl⟩ := Linker.instructions_cons hCode4
  obtain ⟨j6, q6, h6, hCode6, rfl⟩ := Linker.instructions_cons hCode5
  obtain ⟨j7, q7, h7, hCode7, rfl⟩ := Linker.instructions_cons hCode6
  obtain ⟨j8, q8, h8, hCode8, rfl⟩ := Linker.instructions_cons hCode7
  obtain ⟨j9, q9, h9, hCode9, rfl⟩ := Linker.instructions_cons hCode8
  obtain ⟨jIf, q10, hIf, hCode10, rfl⟩ := Linker.instructions_cons hCode9
  obtain ⟨jLast, q11, hLast, hNil, rfl⟩ := Linker.instructions_cons hCode10
  rw [FirTalos.instructions] at hNil; cases hNil
  rw [FirTalos.instruction] at h1; dsimp only at h1
  cases hR : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddRightLocal with
  | none => rw [hR] at h1; cases h1
  | some rightIdx =>
  rw [hR] at h1; cases h1
  rw [FirTalos.instruction] at h2; dsimp only at h2
  cases hL : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddLeftLocal with
  | none => rw [hL] at h2; cases h2
  | some leftIdx =>
  rw [hL] at h2; cases h2
  rw [FirTalos.instruction] at h3; dsimp only at h3; rw [hL] at h3; cases h3
  rw [FirTalos.instruction] at h4; cases h4
  rw [FirTalos.instruction] at h5; cases h5
  rw [FirTalos.instruction] at h6; dsimp only at h6; rw [hR] at h6; cases h6
  rw [FirTalos.instruction] at h7; cases h7
  rw [FirTalos.instruction] at h8; cases h8
  rw [FirTalos.instruction] at h9; cases h9
  rw [FirTalos.instruction] at hLast; dsimp only at hLast
  cases hRes : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddResultLocal with
  | none => rw [hRes] at hLast; cases hLast
  | some resIdx =>
  rw [hRes] at hLast; cases hLast
  rw [FirTalos.instruction] at hIf
  obtain ⟨thenP, hThen, hIf⟩ := Linker.bind_ok hIf
  obtain ⟨elseP, hElse, hIf⟩ := Linker.bind_ok hIf
  cases hIf
  -- Decode `elseP` to get `callIndex?` = `some i`
  obtain ⟨e1, eq1, he1, hE1, rfl⟩ := Linker.instructions_cons hElse
  obtain ⟨e2, eq2, he2, hE2, rfl⟩ := Linker.instructions_cons hE1
  obtain ⟨e3, eq3, he3, hE3, rfl⟩ := Linker.instructions_cons hE2
  obtain ⟨e4, eq4, he4, hENil, rfl⟩ := Linker.instructions_cons hE3
  rw [FirTalos.instructions] at hENil; cases hENil
  rw [FirTalos.instruction] at he1; dsimp only at he1; rw [hL] at he1; cases he1
  rw [FirTalos.instruction] at he2; dsimp only at he2; rw [hR] at he2; cases he2
  rw [FirTalos.instruction] at he3
  cases hCall : FirTalos.callIndex? out (.declaration ResidentBigNumeric.natAddFunction.name) with
  | none => rw [hCall] at he3; cases he3
  | some i =>
  rw [hCall] at he3; cases he3
  rw [FirTalos.instruction] at he4; dsimp only at he4; rw [hRes] at he4; cases he4
  -- Decode `thenP`
  simp only [ResidentBigNumeric.immediateNaturalPayload, List.cons_append, List.nil_append] at hThen
  obtain ⟨t1, tq1, ht1, hT1, rfl⟩ := Linker.instructions_cons hThen
  obtain ⟨t2, tq2, ht2, hT2, rfl⟩ := Linker.instructions_cons hT1
  obtain ⟨t3, tq3, ht3, hT3, rfl⟩ := Linker.instructions_cons hT2
  obtain ⟨t4, tq4, ht4, hT4, rfl⟩ := Linker.instructions_cons hT3
  obtain ⟨t5, tq5, ht5, hT5, rfl⟩ := Linker.instructions_cons hT4
  obtain ⟨t6, tq6, ht6, hT6, rfl⟩ := Linker.instructions_cons hT5
  obtain ⟨t7, tq7, ht7, hT7, rfl⟩ := Linker.instructions_cons hT6
  obtain ⟨t8, tq8, ht8, hT8, rfl⟩ := Linker.instructions_cons hT7
  obtain ⟨t9, tq9, ht9, hT9, rfl⟩ := Linker.instructions_cons hT8
  obtain ⟨t10, tq10, ht10, hT10, rfl⟩ := Linker.instructions_cons hT9
  obtain ⟨t11, tq11, ht11, hT11, rfl⟩ := Linker.instructions_cons hT10
  obtain ⟨t12, tq12, ht12, hTNil, rfl⟩ := Linker.instructions_cons hT11
  rw [FirTalos.instructions] at hTNil; cases hTNil
  rw [FirTalos.instruction] at ht1; dsimp only at ht1; rw [hL] at ht1; cases ht1
  rw [FirTalos.instruction] at ht2; cases ht2
  rw [FirTalos.instruction] at ht3; cases ht3
  rw [FirTalos.instruction] at ht4; dsimp only at ht4; rw [hR] at ht4; cases ht4
  rw [FirTalos.instruction] at ht5; cases ht5
  rw [FirTalos.instruction] at ht6; cases ht6
  rw [FirTalos.instruction] at ht7; cases ht7
  rw [FirTalos.instruction] at ht8; dsimp only at ht8
  cases hPay : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineAddPayloadLocal with
  | none => rw [hPay] at ht8; cases ht8
  | some payloadIdx =>
  rw [hPay] at ht8; cases ht8
  rw [FirTalos.instruction] at ht9; dsimp only at ht9; rw [hPay] at ht9; cases ht9
  rw [FirTalos.instruction] at ht10; cases ht10
  rw [FirTalos.instruction] at ht11; cases ht11
  rw [FirTalos.instruction] at ht12
  obtain ⟨itP, hIt, ht12⟩ := Linker.bind_ok ht12
  obtain ⟨ieP, hIe, ht12⟩ := Linker.bind_ok ht12
  cases ht12
  simp only [boxImmediatePayload, List.cons_append, List.nil_append] at hIt
  obtain ⟨b1, bq1, hb1, hB1, rfl⟩ := Linker.instructions_cons hIt
  obtain ⟨b2, bq2, hb2, hB2, rfl⟩ := Linker.instructions_cons hB1
  obtain ⟨b3, bq3, hb3, hB3, rfl⟩ := Linker.instructions_cons hB2
  obtain ⟨b4, bq4, hb4, hB4, rfl⟩ := Linker.instructions_cons hB3
  obtain ⟨b5, bq5, hb5, hB5, rfl⟩ := Linker.instructions_cons hB4
  obtain ⟨b6, bq6, hb6, hB6, rfl⟩ := Linker.instructions_cons hB5
  obtain ⟨b7, bq7, hb7, hB7, rfl⟩ := Linker.instructions_cons hB6
  obtain ⟨b8, bq8, hb8, hBNil, rfl⟩ := Linker.instructions_cons hB7
  rw [FirTalos.instructions] at hBNil; cases hBNil
  rw [FirTalos.instruction] at hb1; dsimp only at hb1; rw [hPay] at hb1; cases hb1
  rw [FirTalos.instruction] at hb2; cases hb2
  rw [FirTalos.instruction] at hb3; cases hb3
  rw [FirTalos.instruction] at hb4; cases hb4
  rw [FirTalos.instruction] at hb5; cases hb5
  rw [FirTalos.instruction] at hb6; cases hb6
  rw [FirTalos.instruction] at hb7; cases hb7
  rw [FirTalos.instruction] at hb8; dsimp only at hb8; rw [hRes] at hb8; cases hb8
  obtain ⟨f1, fq1, hf1, hF1, rfl⟩ := Linker.instructions_cons hIe
  obtain ⟨f2, fq2, hf2, hF2, rfl⟩ := Linker.instructions_cons hF1
  obtain ⟨f3, fq3, hf3, hF3, rfl⟩ := Linker.instructions_cons hF2
  obtain ⟨f4, fq4, hf4, hFNil, rfl⟩ := Linker.instructions_cons hF3
  rw [FirTalos.instructions] at hFNil; cases hFNil
  rw [FirTalos.instruction] at hf1; dsimp only at hf1; rw [hL] at hf1; cases hf1
  rw [FirTalos.instruction] at hf2; dsimp only at hf2; rw [hR] at hf2; cases hf2
  rw [FirTalos.instruction] at hf3; rw [hCall] at hf3; cases hf3
  rw [FirTalos.instruction] at hf4; dsimp only at hf4; rw [hRes] at hf4; cases hf4
  exact ⟨leftIdx, rightIdx, payloadIdx, resIdx, i, rfl, rfl, rfl, rfl, rfl,
    findFVar_ne_of_ne (by intro h; injection h with h'; exact absurd h' (by decide)) hL hR,
    findFVar_ne_of_ne (by intro h; injection h with h'; exact absurd h' (by decide)) hPay hL,
    findFVar_ne_of_ne (by intro h; injection h with h'; exact absurd h' (by decide)) hPay hR, rfl⟩

private theorem instructions_natSubCallSite_decode {out : FwModule}
    {g : FwFunction} {L : FirTalos.LabelContext} {q : Wasm.Program}
    (hCode : FirTalos.instructions out g L
      (natSubCallSiteBody ResidentBigNumeric.natSubFunction.name) = .ok q) :
    ∃ leftIdx rightIdx resIdx i,
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineSubLeftLocal = some leftIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineSubRightLocal = some rightIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineSubResultLocal = some resIdx ∧
      FirTalos.callIndex? out (.declaration ResidentBigNumeric.natSubFunction.name) = some i ∧
      leftIdx ≠ rightIdx ∧
      q = natSubCallSiteProgram i leftIdx rightIdx resIdx := by
  unfold natSubCallSiteBody at hCode
  obtain ⟨j1, q1, h1, hCode1, rfl⟩ := Linker.instructions_cons hCode
  obtain ⟨j2, q2, h2, hCode2, rfl⟩ := Linker.instructions_cons hCode1
  obtain ⟨j3, q3, h3, hCode3, rfl⟩ := Linker.instructions_cons hCode2
  obtain ⟨j4, q4, h4, hCode4, rfl⟩ := Linker.instructions_cons hCode3
  obtain ⟨j5, q5, h5, hCode5, rfl⟩ := Linker.instructions_cons hCode4
  obtain ⟨j6, q6, h6, hCode6, rfl⟩ := Linker.instructions_cons hCode5
  obtain ⟨j7, q7, h7, hCode7, rfl⟩ := Linker.instructions_cons hCode6
  obtain ⟨j8, q8, h8, hCode8, rfl⟩ := Linker.instructions_cons hCode7
  obtain ⟨j9, q9, h9, hCode9, rfl⟩ := Linker.instructions_cons hCode8
  obtain ⟨jIf, q10, hIf, hCode10, rfl⟩ := Linker.instructions_cons hCode9
  obtain ⟨jLast, q11, hLast, hNil, rfl⟩ := Linker.instructions_cons hCode10
  rw [FirTalos.instructions] at hNil; cases hNil
  rw [FirTalos.instruction] at h1; dsimp only at h1
  cases hR : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineSubRightLocal with
  | none => rw [hR] at h1; cases h1
  | some rightIdx =>
  rw [hR] at h1; cases h1
  rw [FirTalos.instruction] at h2; dsimp only at h2
  cases hL : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineSubLeftLocal with
  | none => rw [hL] at h2; cases h2
  | some leftIdx =>
  rw [hL] at h2; cases h2
  rw [FirTalos.instruction] at h3; dsimp only at h3; rw [hL] at h3; cases h3
  rw [FirTalos.instruction] at h4; cases h4
  rw [FirTalos.instruction] at h5; cases h5
  rw [FirTalos.instruction] at h6; dsimp only at h6; rw [hR] at h6; cases h6
  rw [FirTalos.instruction] at h7; cases h7
  rw [FirTalos.instruction] at h8; cases h8
  rw [FirTalos.instruction] at h9; cases h9
  rw [FirTalos.instruction] at hLast; dsimp only at hLast
  cases hRes : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineSubResultLocal with
  | none => rw [hRes] at hLast; cases hLast
  | some resIdx =>
  rw [hRes] at hLast; cases hLast
  rw [FirTalos.instruction] at hIf
  obtain ⟨thenP, hThen, hIf⟩ := Linker.bind_ok hIf
  obtain ⟨elseP, hElse, hIf⟩ := Linker.bind_ok hIf
  cases hIf
  obtain ⟨e1, eq1, he1, hE1, rfl⟩ := Linker.instructions_cons hElse
  obtain ⟨e2, eq2, he2, hE2, rfl⟩ := Linker.instructions_cons hE1
  obtain ⟨e3, eq3, he3, hE3, rfl⟩ := Linker.instructions_cons hE2
  obtain ⟨e4, eq4, he4, hENil, rfl⟩ := Linker.instructions_cons hE3
  rw [FirTalos.instructions] at hENil; cases hENil
  rw [FirTalos.instruction] at he1; dsimp only at he1; rw [hL] at he1; cases he1
  rw [FirTalos.instruction] at he2; dsimp only at he2; rw [hR] at he2; cases he2
  rw [FirTalos.instruction] at he3
  cases hCall : FirTalos.callIndex? out (.declaration ResidentBigNumeric.natSubFunction.name) with
  | none => rw [hCall] at he3; cases he3
  | some i =>
  rw [hCall] at he3; cases he3
  rw [FirTalos.instruction] at he4; dsimp only at he4; rw [hRes] at he4; cases he4
  obtain ⟨t1, tq1, ht1, hT1, rfl⟩ := Linker.instructions_cons hThen
  obtain ⟨t2, tq2, ht2, hT2, rfl⟩ := Linker.instructions_cons hT1
  obtain ⟨t3, tq3, ht3, hT3, rfl⟩ := Linker.instructions_cons hT2
  obtain ⟨t4, tq4, ht4, hTNil, rfl⟩ := Linker.instructions_cons hT3
  rw [FirTalos.instructions] at hTNil; cases hTNil
  rw [FirTalos.instruction] at ht1; dsimp only at ht1; rw [hL] at ht1; cases ht1
  rw [FirTalos.instruction] at ht2; dsimp only at ht2; rw [hR] at ht2; cases ht2
  rw [FirTalos.instruction] at ht3; cases ht3
  rw [FirTalos.instruction] at ht4
  obtain ⟨itP, hIt, ht4⟩ := Linker.bind_ok ht4
  obtain ⟨ieP, hIe, ht4⟩ := Linker.bind_ok ht4
  cases ht4
  obtain ⟨a1, aq1, ha1, hA1, rfl⟩ := Linker.instructions_cons hIt
  obtain ⟨a2, aq2, ha2, hANil, rfl⟩ := Linker.instructions_cons hA1
  rw [FirTalos.instructions] at hANil; cases hANil
  rw [FirTalos.instruction] at ha1; cases ha1
  rw [FirTalos.instruction] at ha2; dsimp only at ha2; rw [hRes] at ha2; cases ha2
  obtain ⟨b1, bq1, hb1, hB1, rfl⟩ := Linker.instructions_cons hIe
  obtain ⟨b2, bq2, hb2, hB2, rfl⟩ := Linker.instructions_cons hB1
  obtain ⟨b3, bq3, hb3, hB3, rfl⟩ := Linker.instructions_cons hB2
  obtain ⟨b4, bq4, hb4, hB4, rfl⟩ := Linker.instructions_cons hB3
  obtain ⟨b5, bq5, hb5, hB5, rfl⟩ := Linker.instructions_cons hB4
  obtain ⟨b6, bq6, hb6, hB6, rfl⟩ := Linker.instructions_cons hB5
  obtain ⟨b7, bq7, hb7, hB7, rfl⟩ := Linker.instructions_cons hB6
  obtain ⟨b8, bq8, hb8, hBNil, rfl⟩ := Linker.instructions_cons hB7
  rw [FirTalos.instructions] at hBNil; cases hBNil
  rw [FirTalos.instruction] at hb1; dsimp only at hb1; rw [hL] at hb1; cases hb1
  rw [FirTalos.instruction] at hb2; dsimp only at hb2; rw [hR] at hb2; cases hb2
  rw [FirTalos.instruction] at hb3; cases hb3
  rw [FirTalos.instruction] at hb4; cases hb4
  rw [FirTalos.instruction] at hb5; cases hb5
  rw [FirTalos.instruction] at hb6; cases hb6
  rw [FirTalos.instruction] at hb7; cases hb7
  rw [FirTalos.instruction] at hb8; dsimp only at hb8; rw [hRes] at hb8; cases hb8
  exact ⟨leftIdx, rightIdx, resIdx, i, rfl, rfl, rfl, rfl,
    findFVar_ne_of_ne (by intro h; injection h with h'; exact absurd h' (by decide)) hL hR, rfl⟩

/-! ### 3a. Clean `Walk` and `Exhausts` combinators for inline allocating calls -/

private theorem walk_before_step {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {depth : Nat} {b b' : Store Unit} {x y z : StructuredWasmState Unit}
    (hStep : StructuredWasmStep n {} x y) (hStore : y.store = b)
    (hRest : Walk n (Quiet view depth b') (Quiet view depth b) y z) :
    Walk n (Quiet view depth b') (Quiet view depth b) x z :=
  .before hStep (.inr (congrArg view hStore)) hRest

private theorem walk_after_step {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {depth : Nat} {b' : Store Unit} {x y z : StructuredWasmState Unit}
    (hStep : StructuredWasmStep n {} x y) (hStore : y.store = b')
    (hRest : Walk n (Quiet view depth b') (Quiet view depth b') y z) :
    Walk n (Quiet view depth b') (Quiet view depth b') x z :=
  .after hStep (.inr (congrArg view hStore)) hRest

/-- Stitch a `Walk n new old x y` with a post-phase `Walk n new new y z` whenever `new y`. -/
private theorem walk_trans_after {n : Wasm.Module} {new old : StructuredWasmState Unit → Prop}
    {x y z : StructuredWasmState Unit}
    (h1 : Walk n new old x y) (hNew : new y) (h2 : Walk n new new y z) :
    Walk n new old x z := by
  induction h1 with
  | one step => exact .after step hNew h2
  | before step hOld _ ih => exact .before step hOld (ih hNew h2)
  | after step hN _ ih => exact .after step hN (ih hNew h2)

/-- Lift an allocating helper call `Wasm.run N n i b s.values {} = .Success vs' b'`
(where `b'` may differ from `b`) into `Walk` transitioning cleanly from `b` to `b'`. -/
private theorem walk_call_alloc {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {b b' : Store Unit} {s : Wasm.Locals} {vs' : List Wasm.Value} {i N : Nat}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (closed : n.imports = []) (emitted : FirTalos.ExecSteps.Emitted n)
    (hRun : Wasm.run N n i b s.values {} = .Success vs' b') :
    Walk n (Quiet view (Binary.Endless.callDepth frames) b')
      (Quiet view (Binary.Endless.callDepth frames) b)
      ⟨b, .running s (.call i :: rest), frames⟩
      ⟨b', .running { s with values := vs' } rest, frames⟩ := by
  obtain ⟨count, path⟩ := FirTalos.ExecSteps.run_steps (rest := []) (frames := []) emitted hRun
  generalize e : (⟨b', .running { s with values := vs' } [], []⟩ : StructuredWasmState Unit) = y at path
  have hStoreY : y.store = b' := by rw [← e]
  cases path with
  | refl => exact absurd (congrArg StructuredWasmState.control e) (by simp)
  | cons first tailPath =>
    cases first with
    | atomic atom => exact atom.elim
    | importedCall imp' => rw [closed] at imp'; simp at imp'
    | enterCall none' found' =>
      have hLift := lift_path tailPath (by rw [← e]) rest frames
        (old := Quiet view (Binary.Endless.callDepth frames) b')
        (new := Quiet view (Binary.Endless.callDepth frames) b')
        (fun w hw => .inl hw) (fs := []) rfl
      rw [hStoreY] at hLift
      exact .after (.enterCall none' found') (.inl (by simp [Binary.Endless.callDepth])) hLift

private theorem exhausts_step {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {cut : Store Unit → Prop} {b : Store Unit} {x y : StructuredWasmState Unit}
    (hStep : StructuredWasmStep n {} x y)
    (hEx : Exhausts n view cut b y) : Exhausts n view cut b x := by
  obtain ⟨last, st, msg, path, trap, hCut, hView⟩ := hEx
  exact ⟨last, st, msg, (finiteReaches_of_step hStep).trans path, trap, hCut, hView⟩

private theorem exhausts_call_trap {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {cut : Store Unit → Prop} {b b' : Store Unit} {s : Wasm.Locals} {i N : Nat} {msg : String}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (emitted : FirTalos.ExecSteps.Emitted n)
    (hRun : Wasm.run N n i b s.values {} = .Trap b' msg)
    (hCut : cut b') (hView : view b' = view b) :
    Exhausts n view cut b ⟨b, .running s (.call i :: rest), frames⟩ := by
  obtain ⟨last, path, trap⟩ := FirTalos.ExecSteps.run_traps (rest := rest) (frames := frames) emitted hRun
  exact ⟨last, b', msg, path, trap, hCut, hView⟩

private theorem setWith_values {u u' : Wasm.Locals} {idx : Nat} {v : Wasm.Value}
    (vs : List Wasm.Value) (hSet : u.set? idx v = some u') :
    ({ u with values := vs } : Wasm.Locals).set? idx v = some { u' with values := vs } := by
  unfold Wasm.Locals.set? at hSet ⊢
  split at hSet
  · cases hSet; simp_all
  · split at hSet
    · cases hSet; simp_all
    · cases hSet

/-- Unpack an `externalFn op .tobject` invocation returning `.Return vs a'` against
`typedTarget mod tables (tableHostIn mod)` for a binary `Nat` operation (`Nat.add` / `Nat.sub`). -/
private theorem unpack_natPair_return {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {a a' : Store Host} {tMem : MemoryState} {start : Nat} {op : ExternalOperation}
    {args vs : List Wasm.Value} {opFn : Nat → Nat → Nat}
    (prog : ProgramFacts mod entry)
    (hRow : leafTable op.name = some (fn2 opFn))
    (hNotRead : isArrayRead op.name = false)
    (hArgTypes : Spec.argTypes .bits32 op.name = some [.nat, .nat])
    (hOwnedFor : Spec.resultModeFor op.name = .owned)
    (hTwo : TwoObjects mod op.name)
    (hPin : a.host.externals = hostedServices.externals (typedTarget mod tables (tableHostIn mod)))
    (hNotPanic : op.isPanicCore = false)
    (_hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hView : Mirrors start a.host.runtime.heap tMem)
    (hBase : heapBase ≤ start)
    (hInv : (externalFn op .tobject).invoke a args = .Return vs a') :
    ∃ (uL uR : UInt32) (x y : Nat) (e : ConcreteExternalEvent),
      args = [.i32 uL, .i32 uR] ∧
      NaturalRep tMem (Word32.ofUInt32 uL) x ∧
      NaturalRep tMem (Word32.ofUInt32 uR) y ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uL) x ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uR) y ∧
      hostedServices.observe (typedTarget mod tables (tableHostIn mod)) e = none ∧
      ((∃ hFits : opFn x y ≤ maxImmediatePayload,
          vs = [.i32 (UInt32.ofNat (Word32.encodeImmediate (opFn x y) hFits).value)] ∧
          a' = replaceRuntime (clearFailure a)
            { a.host.runtime with trace := a.host.runtime.trace.push e }) ∨
       (∃ (_ : maxImmediatePayload < opFn x y) (s' : MemoryState)
            (rest : ReleasedBlockIndex) (addr : Word32),
          allocateIn (allocateNatural · (opFn x y))
            a.host.runtime.heap.released a.host.runtime.heap = .ok (s', rest, addr) ∧
          vs = [.i32 (UInt32.ofNat addr.value)] ∧
          a' = replaceRuntime (setHeap (clearFailure a) s' rest)
            { (setHeap (clearFailure a) s' rest).host.runtime with
                trace := a.host.runtime.trace.push e })) := by
  simp only [externalFn, externalStep, hParams,
    show (#[AbiKind.tobject, AbiKind.tobject]).toList = [.tobject, .tobject] from rfl] at hInv
  cases hDec : decodePhysicalLanes 0 [.tobject, .tobject] args with
  | error e => rw [hDec] at hInv; simp [trap] at hInv
  | ok lanes =>
    rw [hDec] at hInv
    cases args with
    | nil => simp [decodePhysicalLanes] at hDec
    | cons v0 rest0 =>
      cases rest0 with
      | nil =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
          bind, Except.bind] at hDec
      | cons v1 rest1 =>
        cases rest1 with
        | cons _ _ =>
          cases v0 <;> cases v1 <;>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec
        | nil =>
          cases v0 with
          | i32 uL =>
            cases v1 with
            | i32 uR =>
              simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
              subst hDec
              have hArrMap : Array.map ConcreteValue.ofLaneValue
                  #[LaneValue.word32 (Word32.ofUInt32 uL), LaneValue.word32 (Word32.ofUInt32 uR)] =
                  #[ConcreteValue.word32 (Word32.ofUInt32 uL),
                    ConcreteValue.word32 (Word32.ofUInt32 uR)] := by
                simp [ConcreteValue.ofLaneValue]
              simp only [ConcreteExternalImpl.invoke, hPin, hostedServices,
                concreteExternalRequest, hNotPanic, Bool.false_eq_true, ↓reduceIte,
                typedTarget] at hInv
              rw [hArrMap] at hInv
              by_cases hTC : TypedCall mod tables op.name
                  #[.word32 (Word32.ofUInt32 uL), .word32 (Word32.ofUInt32 uR)]
                  a.host.runtime.heap
              · obtain ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, hTgt⟩ :=
                  typedCall_natPair_facts prog hRow hNotRead hArgTypes hOwnedFor hTwo hView hBase hTC
                have hCallEq := hTgt a.host.runtime.world
                simp only [hTC, ↓reduceIte, hCallEq] at hInv
                by_cases hFits : opFn x y ≤ maxImmediatePayload
                · simp only [hFits, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
                    ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                    physicalOfLane, ConcreteRuntimeState.applyExternalResponse] at hInv
                  cases hInv
                  refine ⟨uL, uR, x, y, _, rfl, hRepL, hRepR, hBlkL, hBlkR, ?_,
                    .inl ⟨hFits, rfl, rfl⟩⟩
                  simp [hostedServices, ConcreteExternalRequest.event, ConcreteValue.ofLaneValue,
                    typedTarget, hTC, hCallEq, hFits]
                · have hLarge : maxImmediatePayload < opFn x y := Nat.lt_of_not_le hFits
                  simp only [hFits, ↓reduceDIte, Primitives.place] at hInv
                  cases hAl : allocateIn (allocateNatural · (opFn x y))
                      a.host.runtime.heap.released a.host.runtime.heap with
                  | error err =>
                    by_cases hLack : wordModulus - a.host.runtime.heap.heapCursor <
                        cellBytes (.natural (opFn x y))
                    · simp [hAl, hLack, trap] at hInv
                    · simp [hAl, hLack, trap] at hInv
                  | ok res =>
                    obtain ⟨s', rest, addr⟩ := res
                    rw [hAl] at hInv
                    simp only [bind, Except.bind, pure, Except.pure,
                      ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                      physicalOfLane, ConcreteRuntimeState.applyExternalResponse] at hInv
                    cases hInv
                    refine ⟨uL, uR, x, y, _, rfl, hRepL, hRepR, hBlkL, hBlkR, ?_,
                      .inr ⟨hLarge, s', rest, addr, hAl, rfl, rfl⟩⟩
                    simp [hostedServices, ConcreteExternalRequest.event, ConcreteValue.ofLaneValue,
                      typedTarget, hTC, hCallEq, hFits, Primitives.place, hAl]
              · simp only [hTC, ↓reduceIte, bind, Except.bind, trap] at hInv
                cases hInv
            | _ =>
              simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind] at hDec
          | _ =>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec

/-- Unpack an `externalFn op .tobject` invocation trapping with `HostedExhausted a'`
against `typedTarget mod tables (tableHostIn mod)`. -/
private theorem unpack_natPair_trap {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {a a' : Store Host} {tMem : MemoryState} {start : Nat} {op : ExternalOperation}
    {args : List Wasm.Value} {msg : String} {opFn : Nat → Nat → Nat}
    (prog : ProgramFacts mod entry)
    (hRow : leafTable op.name = some (fn2 opFn))
    (hNotRead : isArrayRead op.name = false)
    (hArgTypes : Spec.argTypes .bits32 op.name = some [.nat, .nat])
    (hOwnedFor : Spec.resultModeFor op.name = .owned)
    (hTwo : TwoObjects mod op.name)
    (hPin : a.host.externals = hostedServices.externals (typedTarget mod tables (tableHostIn mod)))
    (hNotPanic : op.isPanicCore = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hView : Mirrors start a.host.runtime.heap tMem)
    (hBase : heapBase ≤ start)
    (hInv : (externalFn op .tobject).invoke a args = .Trap a' msg)
    (hEx : HostedExhausted a') :
    ∃ (uL uR : UInt32) (x y : Nat),
      args = [.i32 uL, .i32 uR] ∧
      NaturalRep tMem (Word32.ofUInt32 uL) x ∧
      NaturalRep tMem (Word32.ofUInt32 uR) y ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uL) x ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uR) y ∧
      maxImmediatePayload < opFn x y ∧
      ∃ err, allocateIn (allocateNatural · (opFn x y))
        a.host.runtime.heap.released a.host.runtime.heap = .error err := by
  simp only [externalFn, externalStep, hParams,
    show (#[AbiKind.tobject, AbiKind.tobject]).toList = [.tobject, .tobject] from rfl] at hInv
  cases hDec : decodePhysicalLanes 0 [.tobject, .tobject] args with
  | error e =>
    rw [hDec] at hInv; simp only [trap] at hInv; cases hInv
    have hBad := decodePhysicalLanes_error_not_runtime hDec
    rcases hEx with ⟨_, h⟩ | ⟨_, h⟩ <;> (simp at h; exact absurd h (hBad _))
  | ok lanes =>
    rw [hDec] at hInv
    cases args with
    | nil => simp [decodePhysicalLanes] at hDec
    | cons v0 rest0 =>
      cases rest0 with
      | nil =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
          bind, Except.bind] at hDec
      | cons v1 rest1 =>
        cases rest1 with
        | cons _ _ =>
          cases v0 <;> cases v1 <;>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec
        | nil =>
          cases v0 with
          | i32 uL =>
            cases v1 with
            | i32 uR =>
              simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
              subst hDec
              have hArrMap : Array.map ConcreteValue.ofLaneValue
                  #[LaneValue.word32 (Word32.ofUInt32 uL), LaneValue.word32 (Word32.ofUInt32 uR)] =
                  #[ConcreteValue.word32 (Word32.ofUInt32 uL),
                    ConcreteValue.word32 (Word32.ofUInt32 uR)] := by
                simp [ConcreteValue.ofLaneValue]
              simp only [ConcreteExternalImpl.invoke, hPin, hostedServices,
                concreteExternalRequest, hNotPanic, Bool.false_eq_true, ↓reduceIte,
                typedTarget] at hInv
              rw [hArrMap] at hInv
              by_cases hTC : TypedCall mod tables op.name
                  #[.word32 (Word32.ofUInt32 uL), .word32 (Word32.ofUInt32 uR)]
                  a.host.runtime.heap
              · obtain ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, hTgt⟩ :=
                  typedCall_natPair_facts prog hRow hNotRead hArgTypes hOwnedFor hTwo hView hBase hTC
                have hCallEq := hTgt a.host.runtime.world
                simp only [hTC, ↓reduceIte, hCallEq] at hInv
                by_cases hFits : opFn x y ≤ maxImmediatePayload
                · simp only [hFits, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
                    ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                    physicalOfLane] at hInv
                  cases hInv
                · have hLarge : maxImmediatePayload < opFn x y := Nat.lt_of_not_le hFits
                  simp only [hFits, ↓reduceDIte, Primitives.place] at hInv
                  cases hAl : allocateIn (allocateNatural · (opFn x y))
                      a.host.runtime.heap.released a.host.runtime.heap with
                  | ok res =>
                    rw [hAl] at hInv
                    simp only [bind, Except.bind, pure, Except.pure,
                      ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                      physicalOfLane] at hInv
                    cases hInv
                  | error err =>
                    exact ⟨uL, uR, x, y, rfl, hRepL, hRepR, hBlkL, hBlkR, hLarge, err, hAl⟩
              · simp only [hTC, ↓reduceIte, bind, Except.bind, trap] at hInv
                cases hInv
                rcases hEx with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [ConcreteError.toTrap] at h
            | _ =>
              simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind] at hDec
          | _ =>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec

private theorem natRep_imm_of_odd {tMem : MemoryState} {u : UInt32} {n : Nat}
    (hRep : NaturalRep tMem (Word32.ofUInt32 u) n)
    (hOdd : (1 : UInt32) &&& u ≠ 0) :
    ∃ hFits : n ≤ maxImmediatePayload, Word32.ofUInt32 u = Word32.encodeImmediate n hFits := by
  cases hRep with
  | immediate hF hW => exact ⟨hF, hW⟩
  | heap hdr hAdm =>
    exfalso
    have hRead := hAdm.headerRead
    unfold MemoryState.readLiveHeader at hRead
    by_cases hCls : (Word32.ofUInt32 u).classify = .heap
    · have hEven : (Word32.ofUInt32 u).value % 2 = 0 := by
        unfold Word32.classify at hCls
        simp only [Word32.ofUInt32] at hCls ⊢
        by_cases hZ : u.toNat = 0
        · simp [hZ] at hCls
        · simp only [hZ, ↓reduceIte] at hCls
          by_cases hO : u.toNat % 2 = 1
          · simp [hO] at hCls
          · omega
      have hZero : (1 : UInt32) &&& u = 0 := by
        apply UInt32.toNat_inj.mp
        simp only [UInt32.toNat_and, UInt32.reduceToNat, Nat.and_comm 1, Nat.and_one_is_mod]
        simpa [Word32.ofUInt32] using hEven
      exact hOdd hZero
    · simp [hCls, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRead

private theorem natRep_odd_left_of_both {uL uR : UInt32} (hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0) :
    (1 : UInt32) &&& uL ≠ 0 := by
  intro h; rw [h] at hBoth; simp at hBoth

private theorem natRep_odd_right_of_both {uL uR : UInt32} (hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0) :
    (1 : UInt32) &&& uR ≠ 0 := by
  intro h; rw [h] at hBoth; simp at hBoth

/-! ### 3b. Unified `Operation` for `Nat.add` inline call-site + fallback -/

/-- **Complete `Linking.Operation` for `Nat.add` over `tableHostIn` and arbitrary `Mode`!**
Covers both observing and bounded runs across:
- both-immediate fit (zero calls, inline `i64` boxing),
- both-immediate overflow (`x + y ≥ 2^31`, falls back to `natAddFunction`),
- heap operands (falls back to `natAddFunction`),
- reuse, bump, AND marked OOM! -/
private theorem operation_natAdd_inline {V : Type} {m n : Wasm.Module} {env env' : HostEnv Host}
    {mod : Spec.Module} {entry : Name} {tables : ClosureTables} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k leftIdx rightIdx payloadIdx resIdx : Nat}
    {imp : Wasm.ImportDecl} {op : ExternalOperation} {sm : FwModule}
    (prog : ProgramFacts mod entry)
    (hTwo : TwoObjects mod ``Nat.add)
    (store : HelperStore (typedTarget mod tables (tableHostIn mod)) n start g
      dispatch descriptors R view full ends)
    (mode : Mode n env env' g R cut ends)
    (emitted : FirTalos.ExecSteps.Emitted n)
    (inst : NatAddInstalled sm n g)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 2)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op .tobject))
    (hName : op.name = ``Nat.add)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf ``Nat.add).publicIO = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hLeftLo : z.own ≤ leftIdx) (hLeftHi : leftIdx < z.own + z.extra)
    (hRightLo : z.own ≤ rightIdx) (hRightHi : rightIdx < z.own + z.extra)
    (hPayLo : z.own ≤ payloadIdx) (hPayHi : payloadIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (hNeLR : leftIdx ≠ rightIdx) (hNePL : payloadIdx ≠ leftIdx) (hNePR : payloadIdx ≠ rightIdx) :
    Operation m n env' R view cut ends z k
      (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx) := by
  obtain ⟨hf', at', returns, traps⟩ := mode.row host
  have hClosed := inst.big.closed
  have hBase : heapBase ≤ start := store.allocating.startBase
  have hWordEq : ∀ u : UInt32, UInt32.ofNat (Word32.ofUInt32 u).value = u := fun u => by
    apply UInt32.toNat_inj.mp
    simp [Word32.ofUInt32]
  refine ⟨?_, ?_⟩
  · -- `returns`
    intro a a' b s s' t fuel rel more done
    obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
    have hGlobal : g < b.globals.globals.length :=
      (List.getElem?_eq_some_iff.mp (store.reading.store rel).frontier).1
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at done
      simp only [Wasm.run, imported, at'] at done
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Trap => rw [inv] at done; cases done
      | Throw => rw [inv] at done; cases done
      | Return vs a1 =>
        rw [inv] at done; cases done
        obtain ⟨hHostInv, hCapOrCut⟩ := returns rel inv
        obtain ⟨uL, uR, x, y, e, hArgs, hRepL, hRepR, hBlkL, hBlkR, hSilent, hOutcome⟩ :=
          unpack_natPair_return prog (by rw [hName]; rfl : leafTable op.name = some (fn2 (· + ·)))
            (by rw [hName]; decide) (by rw [hName]; rfl) (by rw [hName]; rfl) (hName ▸ hTwo)
            (store.pinned rel) hNotPanic (hName ▸ hPriv) hParams hMir hBase hHostInv
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [paramsLen] at hArgs
            have := congrArg List.reverse hArgs
            simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        obtain ⟨t1, hSetR, hGetR1, _, hMore1⟩ := more.setExtra (v := .i32 uR) hRightLo hRightHi
        obtain ⟨t2, hSetL, hGetL, hOtherL, hMore2⟩ := hMore1.setExtra (v := .i32 uL) hLeftLo hLeftHi
        have hGetR : t2.get rightIdx = some (.i32 uR) :=
          (hOtherL rightIdx hNeLR.symm).trans hGetR1
        have hSetL' := setWith_values (.i32 uL :: tail) hSetL
        -- Common prefix steps: set right, set left, compute `(uL &&& 1) &&& (uR &&& 1)`
        have hPrefixWalk : ∀ {b' : Store Unit} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
            {target : StructuredWasmState Unit},
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running { t2 with values := .i32 ((1 &&& uR) &&& (1 &&& uL)) :: tail }
                ([.iff 0 0
                  [ .localGet leftIdx, .const 1, .shrU,
                    .localGet rightIdx, .const 1, .shrU, .add,
                    .localSet payloadIdx,
                    .localGet payloadIdx, .const 2147483648, .ltU,
                    .iff 0 0
                      [ .localGet payloadIdx, .extendUI32, .constI64 1, .shlI64, .constI64 1, .orI64, .wrapI64,
                        .localSet resIdx ]
                      [ .localGet leftIdx, .localGet rightIdx, .call inst.natAddIdx, .localSet resIdx ] ]
                  [ .localGet leftIdx, .localGet rightIdx, .call inst.natAddIdx, .localSet resIdx ],
                  .localGet resIdx] ++ rest), frames⟩ target →
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running t (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx ++ rest),
                frames⟩ target := by
          intro b' rest frames target hRest
          unfold natAddCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl hRest
        have hPrefixEx : ∀ {rest : Wasm.Program} {frames : List StructuredWasmFrame},
            Exhausts n view cut b
              ⟨b, .running { t2 with values := .i32 ((1 &&& uR) &&& (1 &&& uL)) :: tail }
                ([.iff 0 0
                  [ .localGet leftIdx, .const 1, .shrU,
                    .localGet rightIdx, .const 1, .shrU, .add,
                    .localSet payloadIdx,
                    .localGet payloadIdx, .const 2147483648, .ltU,
                    .iff 0 0
                      [ .localGet payloadIdx, .extendUI32, .constI64 1, .shlI64, .constI64 1, .orI64, .wrapI64,
                        .localSet resIdx ]
                      [ .localGet leftIdx, .localGet rightIdx, .call inst.natAddIdx, .localSet resIdx ] ]
                  [ .localGet leftIdx, .localGet rightIdx, .call inst.natAddIdx, .localSet resIdx ],
                  .localGet resIdx] ++ rest), frames⟩ →
            Exhausts n view cut b
              ⟨b, .running t (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx ++ rest),
                frames⟩ := by
          intro rest frames hRest
          unfold natAddCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          exact exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) hRest
        -- Helper: execute fallback `.call inst.natAddIdx` from `tBase` (which has `leftIdx = uL`, `rightIdx = uR`)
        have hFallback : ∀ {tBase : Wasm.Locals} {moreBase : More z s tBase}
            (hBaseL : tBase.get leftIdx = some (.i32 uL))
            (hBaseR : tBase.get rightIdx = some (.i32 uR))
            (hWrapWalk : ∀ {b' : Store Unit} {wOut : Word32} {tRes : Wasm.Locals}
              (hSetRes : tBase.set? resIdx (.i32 (UInt32.ofNat wOut.value)) = some tRes)
              (hGetRes : tRes.get resIdx = some (.i32 (UInt32.ofNat wOut.value))),
              ∀ rest frames,
                (∀ rest0 frames0,
                  Walk n (Quiet view (Binary.Endless.callDepth frames0) b')
                    (Quiet view (Binary.Endless.callDepth frames0) b)
                    ⟨b, .running { tBase with values := tail }
                      ([.localGet leftIdx, .localGet rightIdx, .call inst.natAddIdx, .localSet resIdx] ++ rest0),
                      frames0⟩
                    ⟨b', .running { tRes with values := tail } rest0, frames0⟩) →
                Walk n (Quiet view (Binary.Endless.callDepth frames) b')
                  (Quiet view (Binary.Endless.callDepth frames) b)
                  ⟨b, .running t (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx ++ rest),
                    frames⟩
                  ⟨b', .running { tRes with values := .i32 (UInt32.ofNat wOut.value) :: tail } rest, frames⟩)
            (hWrapEx : ∀ rest frames,
              (∀ rest0 frames0,
                Exhausts n view cut b
                  ⟨b, .running { tBase with values := tail }
                    ([.localGet leftIdx, .localGet rightIdx, .call inst.natAddIdx, .localSet resIdx] ++ rest0),
                    frames0⟩) →
              Exhausts n view cut b
                ⟨b, .running t (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx ++ rest),
                  frames⟩),
            (∃ b' t', R a' b' ∧ More z
                { s with values := vs.take imp.results.length ++ s.values.drop imp.params.length } t' ∧
              ∀ rest frames,
                Walk n (Quiet view (Binary.Endless.callDepth frames) b')
                  (Quiet view (Binary.Endless.callDepth frames) b)
                  ⟨b, .running t (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx ++ rest),
                    frames⟩
                  ⟨b', .running t' rest, frames⟩) ∨
            ∀ rest frames, Exhausts n view cut b
              ⟨b, .running t (natAddCallSiteProgram inst.natAddIdx leftIdx rightIdx payloadIdx resIdx ++ rest),
                frames⟩ := by
          intro tBase moreBase hBaseL hBaseR hWrapWalk hWrapEx
          have hRef := natAdd_allocating_refines store.allocating inst rel hMemRel hRepL hRepR
            hBlkL hBlkR hGlobal (tail := tail)
          cases hRef with
          | immediate hFits hRun =>
            rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
            · obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              let resW := Word32.encodeImmediate (x + y) hFits
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                moreBase.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
              refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
                store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x + y) hFits').value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat resW.value) :: tail := by
                  simp [resultsLen, paramsLen, tail, resW]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hWrapWalk hSetRes hGetRes rest frames fun rest0 frames0 => ?_
                simp only [List.cons_append, List.nil_append]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tBase with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hBaseL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tBase with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hBaseR])) rfl ?_
                have hCW := walk_call_alloc (view := view) (s := { tBase with values := .i32 uR :: .i32 uL :: tail })
                  (rest := .localSet resIdx :: rest0) (frames := frames0) hClosed emitted hRan
                refine walk_trans_after hCW (.inr rfl) ?_
                exact .one (.atomic (fuel := 1) (by trivial) (by
                  rw [execOne.eq_def]; dsimp only
                  rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes]))
            · omega
          | allocated hLarge s'W restW addrW b' hHostW hRelW hRun =>
            rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
            · omega
            · cases hHostW.symm.trans hHost'
              obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                moreBase.setExtra (v := .i32 (UInt32.ofNat addrW.value)) hResLo hResHi
              refine .inl ⟨b', { tRes with values := .i32 (UInt32.ofNat addrW.value) :: tail },
                store.silent hRelW hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat addrW.value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat addrW.value) :: tail := by
                  simp [resultsLen, paramsLen, tail]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hWrapWalk hSetRes hGetRes rest frames fun rest0 frames0 => ?_
                simp only [List.cons_append, List.nil_append]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tBase with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hBaseL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tBase with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hBaseR])) rfl ?_
                have hCW := walk_call_alloc (view := view) (s := { tBase with values := .i32 uR :: .i32 uL :: tail })
                  (rest := .localSet resIdx :: rest0) (frames := frames0) hClosed emitted hRan
                refine walk_trans_after hCW (.inr rfl) ?_
                exact .one (.atomic (fuel := 1) (by trivial) (by
                  rw [execOne.eq_def]; dsimp only
                  rw [setWith_values (.i32 (UInt32.ofNat addrW.value) :: tail) hSetRes]))
          | oom hLarge hNoRoom _ hViewOom hTrap =>
            rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
            · omega
            · rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
              · exact (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom).elim
              · refine .inr fun rest frames => hWrapEx rest frames fun rest0 frames0 => ?_
                obtain ⟨N, hTrap⟩ := hTrap
                have hRan := hTrap N (Nat.le_refl _)
                rw [hWordEq, hWordEq] at hRan
                simp only [List.cons_append, List.nil_append]
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tBase with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hBaseL])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tBase with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hBaseR])) ?_
                exact exhausts_call_trap emitted hRan hCut hViewOom
        -- Now dispatch on `((1 &&& uR) &&& (1 &&& uL)) ≠ 0`!
        by_cases hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0
        · -- Both operands MUST be immediate!
          obtain ⟨hFitsL, hWL⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
          obtain ⟨hFitsR, hWR⟩ := natRep_imm_of_odd hRepR (natRep_odd_right_of_both hBoth)
          have hShrL : uL >>> (1 : UInt32) = UInt32.ofNat x := by
            rw [← hWordEq uL, hWL]; exact NaturalRep.immediate_shr1 hFitsL
          have hShrR : uR >>> (1 : UInt32) = UInt32.ofNat y := by
            rw [← hWordEq uR, hWR]; exact NaturalRep.immediate_shr1 hFitsR
          let pay : UInt32 := UInt32.ofNat x + UInt32.ofNat y
          have hPayVal : pay.toNat = x + y := by
            have hX : x < 2 ^ 31 := by unfold maxImmediatePayload at hFitsL; omega
            have hY : y < 2 ^ 31 := by unfold maxImmediatePayload at hFitsR; omega
            simp only [pay, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega : x < UInt32.size),
              UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega : y < UInt32.size)]
            exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨tPay, hSetPay, hGetPay, hOtherPay, hMorePay⟩ :=
            hMore2.setExtra (v := .i32 pay) hPayLo hPayHi
          have hGetLPay : tPay.get leftIdx = some (.i32 uL) :=
            (hOtherPay leftIdx hNePL.symm).trans hGetL
          have hGetRPay : tPay.get rightIdx = some (.i32 uR) :=
            (hOtherPay rightIdx hNePR.symm).trans hGetR
          by_cases hFitsSum : x + y ≤ maxImmediatePayload
          · -- Fast path: `pay < 2147483648` → inline boxing, ZERO calls!
            rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
            · let resW := Word32.encodeImmediate (x + y) hFitsSum
              have hPayLt : pay < (2147483648 : UInt32) := by
                rw [UInt32.lt_iff_toNat_lt, hPayVal]; unfold maxImmediatePayload at hFitsSum; simp; omega
              have hBoxEq : UInt32.ofNat ((((UInt64.ofNat pay.toNat <<< (1 : UInt64)) ||| (1 : UInt64))).toNat % 2 ^ 32) =
                  UInt32.ofNat resW.value := by
                apply UInt32.toNat_inj.mp
                have hSmall : x + y < 2 ^ 31 := by unfold maxImmediatePayload at hFitsSum; omega
                have hPayU64 : (UInt64.ofNat pay.toNat).toNat = x + y := by
                  rw [hPayVal, UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
                have hShl : (UInt64.ofNat pay.toNat <<< (1 : UInt64)).toNat = (x + y) * 2 := by
                  rw [UInt64.toNat_shiftLeft, hPayU64]
                  simp only [UInt64.reduceToNat, show 1 % 64 = 1 from rfl, Nat.shiftLeft_eq]
                  exact Nat.mod_eq_of_lt (by omega)
                have hOr : ((UInt64.ofNat pay.toNat <<< (1 : UInt64)) ||| (1 : UInt64)).toNat = (x + y) * 2 + 1 := by
                  rw [UInt64.toNat_or, hShl]
                  apply Nat.eq_of_testBit_eq
                  intro k
                  rw [Nat.testBit_or]
                  cases k with
                  | zero => simp [Nat.testBit_zero]
                  | succ k =>
                    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
                      show (1 : UInt64).toNat = 1 from rfl,
                      show ((x + y) * 2) / 2 = x + y by omega,
                      show (1 : Nat) / 2 = 0 from rfl,
                      show ((x + y) * 2 + 1) / 2 = x + y by omega]
                    simp
                rw [hOr, Nat.mod_eq_of_lt (by omega),
                  UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega),
                  Word32.encodeImmediate_uint32_toNat (x + y) hFitsSum]
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMorePay.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
              refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
                store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x + y) hFits').value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat resW.value) :: tail := by
                  simp [resultsLen, paramsLen, tail, resW]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hPrefixWalk ?_
                refine walk_before_step (.enterIffThen hBoth) rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [show (1 : UInt32) % 32 = 1 from rfl, hShrL]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (UInt32.ofNat x) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [show (1 : UInt32) % 32 = 1 from rfl, hShrR]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [show UInt32.ofNat y + UInt32.ofNat x = pay from UInt32.add_comm _ _]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 pay :: tail) hSetPay])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := tail } : Wasm.Locals).get payloadIdx = some (.i32 pay) from hGetPay])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [ite_eq_left hPayLt]
                refine walk_before_step (.enterIffThen (by decide : (1 : UInt32) ≠ 0)) rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := tail } : Wasm.Locals).get payloadIdx = some (.i32 pay) from hGetPay])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                dsimp only
                rw [show (1 : UInt64) % 64 = 1 from rfl, hBoxEq]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes])) rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                simp only [List.take_zero, List.nil_append]
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat resW.value)) from hGetRes]))
            · omega
          · -- Overflow path: `¬ pay < 2147483648` → inner else calls `inst.natAddIdx`!
            have hNotPayLt : ¬ pay < (2147483648 : UInt32) := by
              rw [UInt32.lt_iff_toNat_lt, hPayVal]; unfold maxImmediatePayload at hFitsSum; simp; omega
            refine hFallback (tBase := tPay) (moreBase := hMorePay) hGetLPay hGetRPay ?_ ?_
            · intro b' wOut tRes hSetRes hGetRes rest frames hCallW
              refine hPrefixWalk ?_
              refine walk_before_step (.enterIffThen hBoth) rfl ?_
              simp only [List.drop_zero]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              rw [show (1 : UInt32) % 32 = 1 from rfl, hShrL]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (UInt32.ofNat x) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              rw [show (1 : UInt32) % 32 = 1 from rfl, hShrR]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              rw [show UInt32.ofNat y + UInt32.ofNat x = pay from UInt32.add_comm _ _]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 pay :: tail) hSetPay])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := tail } : Wasm.Locals).get payloadIdx = some (.i32 pay) from hGetPay])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
              rw [ite_eq_right hNotPayLt]
              refine walk_before_step .enterIffElse rfl ?_
              simp only [List.drop_zero]
              have hW := hCallW [] (.label 0 tail [] :: .label 0 tail (.localGet resIdx :: rest) :: frames)
              simp only [List.append_nil, Binary.Endless.callDepth] at hW
              refine walk_trans_after hW (.inr rfl) ?_
              refine walk_after_step .leaveLabel rfl ?_
              refine walk_after_step .leaveLabel rfl ?_
              simp only [List.take_zero, List.nil_append]
              exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat wOut.value)) from hGetRes]))
            · intro rest frames hCallE
              refine hPrefixEx ?_
              refine exhausts_step (.enterIffThen hBoth) ?_
              simp only [List.drop_zero]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              rw [show (1 : UInt32) % 32 = 1 from rfl, hShrL]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (UInt32.ofNat x) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              rw [show (1 : UInt32) % 32 = 1 from rfl, hShrR]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              rw [show UInt32.ofNat y + UInt32.ofNat x = pay from UInt32.add_comm _ _]
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 pay :: tail) hSetPay])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := tail } : Wasm.Locals).get payloadIdx = some (.i32 pay) from hGetPay])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
              rw [ite_eq_right hNotPayLt]
              refine exhausts_step .enterIffElse ?_
              simp only [List.drop_zero]
              simpa [List.append_nil] using hCallE [] (.label 0 tail [] :: .label 0 tail (.localGet resIdx :: rest) :: frames)
        · -- Outer else: at least one operand is a heap `BigNat` → calls `inst.natAddIdx`!
          have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := Classical.byContradiction hBoth
          refine hFallback (tBase := t2) (moreBase := hMore2) hGetL hGetR ?_ ?_
          · intro b' wOut tRes hSetRes hGetRes rest frames hCallW
            refine hPrefixWalk ?_
            rw [hZero]
            refine walk_before_step .enterIffElse rfl ?_
            simp only [List.drop_zero]
            have hW := hCallW [] (.label 0 tail (.localGet resIdx :: rest) :: frames)
            simp only [List.append_nil, Binary.Endless.callDepth] at hW
            refine walk_trans_after hW (.inr rfl) ?_
            refine walk_after_step .leaveLabel rfl ?_
            simp only [List.take_zero, List.nil_append]
            exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat wOut.value)) from hGetRes]))
          · intro rest frames hCallE
            refine hPrefixEx ?_
            rw [hZero]
            refine exhausts_step .enterIffElse ?_
            simp only [List.drop_zero]
            simpa [List.append_nil] using hCallE [] (.label 0 tail (.localGet resIdx :: rest) :: frames)
  · -- `traps`
    intro a a' b s t fuel msg rel more done ended rest frames
    obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
    have hGlobal : g < b.globals.globals.length :=
      (List.getElem?_eq_some_iff.mp (store.reading.store rel).frontier).1
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at done
      simp only [Wasm.run, imported, at'] at done
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Return => rw [inv] at done; cases done
      | Throw => rw [inv] at done; cases done
      | Trap a1 m1 =>
        rw [inv] at done; cases done
        obtain ⟨hHostTrap, hCut⟩ := traps rel inv ended
        obtain ⟨uL, uR, x, y, hArgs, hRepL, hRepR, hBlkL, hBlkR, hLarge, err, hAlErr⟩ :=
          unpack_natPair_trap prog (by rw [hName]; rfl : leafTable op.name = some (fn2 (· + ·)))
            (by rw [hName]; decide) (by rw [hName]; rfl) (by rw [hName]; rfl) (hName ▸ hTwo)
            (store.pinned rel) hNotPanic hParams hMir hBase hHostTrap (store.exhausted _ ended)
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [paramsLen] at hArgs
            have := congrArg List.reverse hArgs
            simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        obtain ⟨t1, hSetR, hGetR1, _, hMore1⟩ := more.setExtra (v := .i32 uR) hRightLo hRightHi
        obtain ⟨t2, hSetL, hGetL, hOtherL, hMore2⟩ := hMore1.setExtra (v := .i32 uL) hLeftLo hLeftHi
        have hGetR : t2.get rightIdx = some (.i32 uR) :=
          (hOtherL rightIdx hNeLR.symm).trans hGetR1
        have hSetL' := setWith_values (.i32 uL :: tail) hSetL
        -- `natAdd_allocating_refines` MUST produce `.oom` since `hLarge` and `allocateIn = .error err`!
        have hTrapCall : ∃ N, ∀ f ≥ N,
            Wasm.run f n inst.natAddIdx b ([.i32 uR, .i32 uL] ++ tail) {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" ∧
            view (setFrontierStore b g ResidentAllocator.oomFrontierMark) = view b := by
          have hRef := natAdd_allocating_refines store.allocating inst rel hMemRel hRepL hRepR
            hBlkL hBlkR hGlobal (tail := tail)
          cases hRef with
          | immediate hFits _ => omega
          | allocated _ _ _ _ _ hHostW _ _ => rw [hAlErr] at hHostW; cases hHostW
          | oom _ _ _ hViewOom hTrap =>
            obtain ⟨N, hTrap⟩ := hTrap
            exact ⟨N, fun f hf => by have hR := hTrap f hf; rw [hWordEq, hWordEq] at hR; exact ⟨hR, hViewOom⟩⟩
        obtain ⟨N, hTrapCall⟩ := hTrapCall
        obtain ⟨hRanTrap, hViewOom⟩ := hTrapCall N (Nat.le_refl _)
        unfold natAddCallSiteProgram; simp only [List.cons_append, List.nil_append]
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        by_cases hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0
        · obtain ⟨hFitsL, hWL⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
          obtain ⟨hFitsR, hWR⟩ := natRep_imm_of_odd hRepR (natRep_odd_right_of_both hBoth)
          have hShrL : uL >>> (1 : UInt32) = UInt32.ofNat x := by
            rw [← hWordEq uL, hWL]; exact NaturalRep.immediate_shr1 hFitsL
          have hShrR : uR >>> (1 : UInt32) = UInt32.ofNat y := by
            rw [← hWordEq uR, hWR]; exact NaturalRep.immediate_shr1 hFitsR
          let pay : UInt32 := UInt32.ofNat x + UInt32.ofNat y
          have hPayVal : pay.toNat = x + y := by
            have hX : x < 2 ^ 31 := by unfold maxImmediatePayload at hFitsL; omega
            have hY : y < 2 ^ 31 := by unfold maxImmediatePayload at hFitsR; omega
            simp only [pay, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega : x < UInt32.size),
              UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega : y < UInt32.size)]
            exact Nat.mod_eq_of_lt (by omega)
          have hNotPayLt : ¬ pay < (2147483648 : UInt32) := by
            rw [UInt32.lt_iff_toNat_lt, hPayVal]; unfold maxImmediatePayload at hLarge; simp; omega
          obtain ⟨tPay, hSetPay, hGetPay, hOtherPay, _⟩ := hMore2.setExtra (v := .i32 pay) hPayLo hPayHi
          have hGetLPay : tPay.get leftIdx = some (.i32 uL) := (hOtherPay leftIdx hNePL.symm).trans hGetL
          have hGetRPay : tPay.get rightIdx = some (.i32 uR) := (hOtherPay rightIdx hNePR.symm).trans hGetR
          refine exhausts_step (.enterIffThen hBoth) ?_
          simp only [List.drop_zero]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          rw [show (1 : UInt32) % 32 = 1 from rfl, hShrL]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (UInt32.ofNat x) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          rw [show (1 : UInt32) % 32 = 1 from rfl, hShrR]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          rw [show UInt32.ofNat y + UInt32.ofNat x = pay from UInt32.add_comm _ _]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 pay :: tail) hSetPay])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := tail } : Wasm.Locals).get payloadIdx = some (.i32 pay) from hGetPay])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
          rw [ite_eq_right hNotPayLt]
          refine exhausts_step .enterIffElse ?_
          simp only [List.drop_zero]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetLPay])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tPay with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetRPay])) ?_
          exact exhausts_call_trap emitted hRanTrap hCut hViewOom
        · have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := Classical.byContradiction hBoth
          rw [hZero]
          refine exhausts_step .enterIffElse ?_
          simp only [List.drop_zero]
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
          refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
          exact exhausts_call_trap emitted hRanTrap hCut hViewOom

/-! ### 3c. Unified `Operation` for `Nat.sub` inline call-site + fallback -/

/-- **Complete `Linking.Operation` for `Nat.sub` over `tableHostIn` and arbitrary `Mode`!**
Covers both observing and bounded runs across:
- both-immediate fast path (`x < y → 1`, `y ≤ x → (uL - uR) + 1`, zero calls),
- heap operands (falls back to `natSubFunction`),
- immediate result, reuse, bump, AND marked OOM! -/
private theorem operation_natSub_inline {V : Type} {m n : Wasm.Module} {env env' : HostEnv Host}
    {mod : Spec.Module} {entry : Name} {tables : ClosureTables} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k leftIdx rightIdx resIdx : Nat}
    {imp : Wasm.ImportDecl} {op : ExternalOperation} {sm : FwModule}
    (prog : ProgramFacts mod entry)
    (hTwo : TwoObjects mod ``Nat.sub)
    (store : HelperStore (typedTarget mod tables (tableHostIn mod)) n start g
      dispatch descriptors R view full ends)
    (mode : Mode n env env' g R cut ends)
    (emitted : FirTalos.ExecSteps.Emitted n)
    (inst : NatSubInstalled sm n g)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 2)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op .tobject))
    (hName : op.name = ``Nat.sub)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf ``Nat.sub).publicIO = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hLeftLo : z.own ≤ leftIdx) (hLeftHi : leftIdx < z.own + z.extra)
    (hRightLo : z.own ≤ rightIdx) (hRightHi : rightIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (hNeLR : leftIdx ≠ rightIdx) :
    Operation m n env' R view cut ends z k
      (natSubCallSiteProgram inst.natSubIdx leftIdx rightIdx resIdx) := by
  obtain ⟨hf', at', returns, traps⟩ := mode.row host
  have hClosed := inst.big.closed
  have hBase : heapBase ≤ start := store.allocating.startBase
  have hWordEq : ∀ u : UInt32, UInt32.ofNat (Word32.ofUInt32 u).value = u := fun u => by
    apply UInt32.toNat_inj.mp
    simp [Word32.ofUInt32]
  refine ⟨?_, ?_⟩
  · -- `returns`
    intro a a' b s s' t fuel rel more done
    obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at done
      simp only [Wasm.run, imported, at'] at done
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Trap => rw [inv] at done; cases done
      | Throw => rw [inv] at done; cases done
      | Return vs a1 =>
        rw [inv] at done; cases done
        obtain ⟨hHostInv, hCapOrCut⟩ := returns rel inv
        obtain ⟨uL, uR, x, y, e, hArgs, hRepL, hRepR, hBlkL, hBlkR, hSilent, hOutcome⟩ :=
          unpack_natPair_return prog (by rw [hName]; rfl : leafTable op.name = some (fn2 (· - ·)))
            (by rw [hName]; decide) (by rw [hName]; rfl) (by rw [hName]; rfl) (hName ▸ hTwo)
            (store.pinned rel) hNotPanic (hName ▸ hPriv) hParams hMir hBase hHostInv
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [paramsLen] at hArgs
            have := congrArg List.reverse hArgs
            simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        obtain ⟨t1, hSetR, hGetR1, _, hMore1⟩ := more.setExtra (v := .i32 uR) hRightLo hRightHi
        obtain ⟨t2, hSetL, hGetL, hOtherL, hMore2⟩ := hMore1.setExtra (v := .i32 uL) hLeftLo hLeftHi
        have hGetR : t2.get rightIdx = some (.i32 uR) :=
          (hOtherL rightIdx hNeLR.symm).trans hGetR1
        have hSetL' := setWith_values (.i32 uL :: tail) hSetL
        have hPrefixWalk : ∀ {b' : Store Unit} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
            {target : StructuredWasmState Unit},
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running { t2 with values := .i32 ((1 &&& uR) &&& (1 &&& uL)) :: tail }
                ([.iff 0 0
                  [ .localGet leftIdx, .localGet rightIdx, .ltU,
                    .iff 0 0
                      [ .const 1, .localSet resIdx ]
                      [ .localGet leftIdx, .localGet rightIdx, .sub, .const 1, .add, .extendUI32, .wrapI64,
                        .localSet resIdx ] ]
                  [ .localGet leftIdx, .localGet rightIdx, .call inst.natSubIdx, .localSet resIdx ],
                  .localGet resIdx] ++ rest), frames⟩ target →
            Walk n (Quiet view (Binary.Endless.callDepth frames) b')
              (Quiet view (Binary.Endless.callDepth frames) b)
              ⟨b, .running t (natSubCallSiteProgram inst.natSubIdx leftIdx rightIdx resIdx ++ rest),
                frames⟩ target := by
          intro b' rest frames target hRest
          unfold natSubCallSiteProgram; simp only [List.cons_append, List.nil_append]
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
          refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl hRest
        by_cases hBoth : ((1 &&& uR) &&& (1 &&& uL)) ≠ 0
        · -- Both operands MUST be immediate → `x - y ≤ x ≤ maxImmediatePayload` (ZERO calls!)
          obtain ⟨hFitsL, hWL⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
          obtain ⟨hFitsR, hWR⟩ := natRep_imm_of_odd hRepR (natRep_odd_right_of_both hBoth)
          have hFitsDiff : x - y ≤ maxImmediatePayload := Nat.le_trans (Nat.sub_le x y) hFitsL
          have hULNat : uL.toNat = x * 2 + 1 := by
            have := Word32.encodeImmediate_uint32_toNat x hFitsL
            rwa [← hWL, hWordEq] at this
          have hURNat : uR.toNat = y * 2 + 1 := by
            have := Word32.encodeImmediate_uint32_toNat y hFitsR
            rwa [← hWR, hWordEq] at this
          rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
          · let resW := Word32.encodeImmediate (x - y) hFitsDiff
            obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
              hMore2.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
            refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
              store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
            · rw [hVs]
              have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x - y) hFits').value)].take
                  imp.results.length ++ s.values.drop imp.params.length =
                  .i32 (UInt32.ofNat resW.value) :: tail := by
                simp [resultsLen, paramsLen, tail, resW]
              rw [hTakeOut]; exact hMoreRes.withValues _
            · refine hPrefixWalk ?_
              refine walk_before_step (.enterIffThen hBoth) rfl ?_
              simp only [List.drop_zero]
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
              refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
              by_cases hLtXY : x < y
              · have hLtU : uL < uR := by rw [UInt32.lt_iff_toNat_lt, hULNat, hURNat]; omega
                have hEnc0 : (1 : UInt32) = UInt32.ofNat resW.value := by
                  simp [resW, Word32.encodeImmediate, Nat.sub_eq_zero_of_le (Nat.le_of_lt hLtXY)]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [ite_eq_left hLtU]
                refine walk_before_step (.enterIffThen (by decide : (1 : UInt32) ≠ 0)) rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [hEnc0]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes])) rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                simp only [List.take_zero, List.nil_append]
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat resW.value)) from hGetRes]))
              · have hNotLtU : ¬ uL < uR := by rw [UInt32.lt_iff_toNat_lt, hULNat, hURNat]; omega
                have hSubEnc : UInt32.ofNat ((UInt64.ofNat ((1 : UInt32) + (uL - uR)).toNat).toNat % 2 ^ 32) =
                    UInt32.ofNat resW.value := by
                  have hAddEq : (1 : UInt32) + (uL - uR) = UInt32.ofNat resW.value := by
                    apply UInt32.toNat_inj.mp
                    rw [UInt32.toNat_add, UInt32.toNat_sub, hULNat, hURNat,
                      Word32.encodeImmediate_uint32_toNat (x - y) hFitsDiff]
                    simp only [UInt32.reduceToNat]
                    unfold maxImmediatePayload at hFitsL hFitsR; omega
                  rw [hAddEq]
                  apply UInt32.toNat_inj.mp
                  have hLt : (UInt32.ofNat resW.value).toNat < 2 ^ 32 := (UInt32.ofNat resW.value).toBitVec.isLt
                  rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega),
                    Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using hLt)]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [ite_eq_right hNotLtU]
                refine walk_before_step .enterIffElse rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) rfl ?_
                rw [hSubEnc]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes])) rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                refine walk_before_step .leaveLabel rfl ?_
                simp only [List.take_zero, List.nil_append]
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat resW.value)) from hGetRes]))
          · omega
        · -- Outer else: fallback to `inst.natSubIdx`!
          have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := Classical.byContradiction hBoth
          have hRef := natSub_allocating_refines store.allocating inst rel hMemRel hRepL hRepR
            hBlkL hBlkR (tail := tail)
          cases hRef with
          | immediate hFits hRun =>
            rcases hOutcome with ⟨hFits', hVs, rfl⟩ | ⟨hLarge, _⟩
            · obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              let resW := Word32.encodeImmediate (x - y) hFits
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMore2.setExtra (v := .i32 (UInt32.ofNat resW.value)) hResLo hResHi
              refine .inl ⟨b, { tRes with values := .i32 (UInt32.ofNat resW.value) :: tail },
                store.silent (store.reading.clear rel) hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat (Word32.encodeImmediate (x - y) hFits').value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat resW.value) :: tail := by
                  simp [resultsLen, paramsLen, tail, resW]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hPrefixWalk ?_
                rw [hZero]
                refine walk_before_step .enterIffElse rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                have hCW := walk_call_alloc (view := view) (s := { t2 with values := .i32 uR :: .i32 uL :: tail })
                  (rest := [.localSet resIdx]) (frames := .label 0 tail (.localGet resIdx :: rest) :: frames)
                  hClosed emitted hRan
                simp only [Binary.Endless.callDepth] at hCW
                refine walk_trans_after hCW (.inr rfl) ?_
                refine walk_after_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat resW.value) :: tail) hSetRes])) rfl ?_
                refine walk_after_step .leaveLabel rfl ?_
                simp only [List.take_zero, List.nil_append]
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat resW.value)) from hGetRes]))
            · omega
          | allocated hLarge s'W restW addrW b' hHostW hRelW hRun =>
            rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', hVs, rfl⟩
            · omega
            · cases hHostW.symm.trans hHost'
              obtain ⟨N, hRun⟩ := hRun
              obtain ⟨out', bOut, hRan, hBOut, hOut'⟩ := hRun N (Nat.le_refl _)
              rw [hBOut, hOut', hWordEq, hWordEq] at hRan
              obtain ⟨tRes, hSetRes, hGetRes, _, hMoreRes⟩ :=
                hMore2.setExtra (v := .i32 (UInt32.ofNat addrW.value)) hResLo hResHi
              refine .inl ⟨b', { tRes with values := .i32 (UInt32.ofNat addrW.value) :: tail },
                store.silent hRelW hSilent, ?_, fun rest frames => ?_⟩
              · rw [hVs]
                have hTakeOut : [Wasm.Value.i32 (UInt32.ofNat addrW.value)].take
                    imp.results.length ++ s.values.drop imp.params.length =
                    .i32 (UInt32.ofNat addrW.value) :: tail := by
                  simp [resultsLen, paramsLen, tail]
                rw [hTakeOut]; exact hMoreRes.withValues _
              · refine hPrefixWalk ?_
                rw [hZero]
                refine walk_before_step .enterIffElse rfl ?_
                simp only [List.drop_zero]
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) rfl ?_
                refine walk_before_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) rfl ?_
                have hCW := walk_call_alloc (view := view) (s := { t2 with values := .i32 uR :: .i32 uL :: tail })
                  (rest := [.localSet resIdx]) (frames := .label 0 tail (.localGet resIdx :: rest) :: frames)
                  hClosed emitted hRan
                simp only [Binary.Endless.callDepth] at hCW
                refine walk_trans_after hCW (.inr rfl) ?_
                refine walk_after_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [setWith_values (.i32 (UInt32.ofNat addrW.value) :: tail) hSetRes])) rfl ?_
                refine walk_after_step .leaveLabel rfl ?_
                simp only [List.take_zero, List.nil_append]
                exact .one (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ tRes with values := tail } : Wasm.Locals).get resIdx = some (.i32 (UInt32.ofNat addrW.value)) from hGetRes]))
          | oom hLarge hNoRoom _ hViewOom hTrap =>
            rcases hOutcome with ⟨hFits', _⟩ | ⟨_, s', rest', addr', hHost', _, rfl⟩
            · omega
            · rcases hCapOrCut with ⟨hCurLt, hCap⟩ | hCut
              · exact (bounded_contradicts_oom hHost' hLarge hCurLt hCap hNoRoom).elim
              · refine .inr fun rest frames => ?_
                obtain ⟨N, hTrap⟩ := hTrap
                have hRan := hTrap N (Nat.le_refl _)
                rw [hWordEq, hWordEq] at hRan
                unfold natSubCallSiteProgram; simp only [List.cons_append, List.nil_append]
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
                rw [hZero]
                refine exhausts_step .enterIffElse ?_
                simp only [List.drop_zero]
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
                refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
                exact exhausts_call_trap emitted hRan hCut hViewOom
  · -- `traps`
    intro a a' b s t fuel msg rel more done ended rest frames
    obtain ⟨tMem, hMemRel, hMir⟩ := (store.reading.store rel).memory
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at done
      simp only [Wasm.run, imported, at'] at done
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Return => rw [inv] at done; cases done
      | Throw => rw [inv] at done; cases done
      | Trap a1 m1 =>
        rw [inv] at done; cases done
        obtain ⟨hHostTrap, hCut⟩ := traps rel inv ended
        obtain ⟨uL, uR, x, y, hArgs, hRepL, hRepR, hBlkL, hBlkR, hLarge, err, hAlErr⟩ :=
          unpack_natPair_trap prog (by rw [hName]; rfl : leafTable op.name = some (fn2 (· - ·)))
            (by rw [hName]; decide) (by rw [hName]; rfl) (by rw [hName]; rfl) (hName ▸ hTwo)
            (store.pinned rel) hNotPanic hParams hMir hBase hHostTrap (store.exhausted _ ended)
        let tail := s.values.drop 2
        have hVals : s.values = .i32 uR :: .i32 uL :: tail := by
          have hTake : s.values.take 2 = [.i32 uR, .i32 uL] := by
            rw [paramsLen] at hArgs
            have := congrArg List.reverse hArgs
            simpa using this
          have hSplit := (List.take_append_drop 2 s.values).symm
          rw [hTake] at hSplit; simpa [tail] using hSplit
        have hTvals : t.values = .i32 uR :: .i32 uL :: tail := by rw [more.values, hVals]
        obtain ⟨t1, hSetR, hGetR1, _, hMore1⟩ := more.setExtra (v := .i32 uR) hRightLo hRightHi
        obtain ⟨t2, hSetL, hGetL, hOtherL, _⟩ := hMore1.setExtra (v := .i32 uL) hLeftLo hLeftHi
        have hGetR : t2.get rightIdx = some (.i32 uR) :=
          (hOtherL rightIdx hNeLR.symm).trans hGetR1
        have hSetL' := setWith_values (.i32 uL :: tail) hSetL
        -- `x - y > maxImmediatePayload` forces `x > maxImmediatePayload`, so `uL` CANNOT be immediate!
        have hZero : ((1 &&& uR) &&& (1 &&& uL)) = 0 := by
          by_contra hBoth
          obtain ⟨hFitsL, _⟩ := natRep_imm_of_odd hRepL (natRep_odd_left_of_both hBoth)
          omega
        have hTrapCall : ∃ N, ∀ f ≥ N,
            Wasm.run f n inst.natSubIdx b ([.i32 uR, .i32 uL] ++ tail) {} =
              .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" ∧
            view (setFrontierStore b g ResidentAllocator.oomFrontierMark) = view b := by
          have hRef := natSub_allocating_refines store.allocating inst rel hMemRel hRepL hRepR
            hBlkL hBlkR (tail := tail)
          cases hRef with
          | immediate hFits _ => omega
          | allocated _ _ _ _ _ hHostW _ _ => rw [hAlErr] at hHostW; cases hHostW
          | oom _ _ _ hViewOom hTrap =>
            obtain ⟨N, hTrap⟩ := hTrap
            exact ⟨N, fun f hf => by have hR := hTrap f hf; rw [hWordEq, hWordEq] at hR; exact ⟨hR, hViewOom⟩⟩
        obtain ⟨N, hTrapCall⟩ := hTrapCall
        obtain ⟨hRanTrap, hViewOom⟩ := hTrapCall N (Nat.le_refl _)
        unfold natSubCallSiteProgram; simp only [List.cons_append, List.nil_append]
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; simp only [hTvals]; rw [hSetR])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [hSetL'])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 (1 &&& uL) :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def])) ?_
        rw [hZero]
        refine exhausts_step .enterIffElse ?_
        simp only [List.drop_zero]
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := tail } : Wasm.Locals).get leftIdx = some (.i32 uL) from hGetL])) ?_
        refine exhausts_step (.atomic (fuel := 1) (by trivial) (by rw [execOne.eq_def]; dsimp only; rw [show ({ t2 with values := .i32 uL :: tail } : Wasm.Locals).get rightIdx = some (.i32 uR) from hGetR])) ?_
        exact exhausts_call_trap emitted hRanTrap hCut hViewOom

/-! ## Section 4: `natAddEntry`, `natSubEntry`, `entry`, and Unified `all` over `tableHostIn` -/

private theorem natAddCallSiteBody_still (ρ : Nat → Nat) :
    Linker.regl ρ (natAddCallSiteBody (ResidentBigNumeric.externalName `Nat.add)) =
      natAddCallSiteBody (ResidentBigNumeric.externalName `Nat.add) := by
  simp [natAddCallSiteBody, ResidentBigNumeric.immediateNaturalPayload, boxImmediatePayload,
    Linker.regl, Linker.reglOne]

private theorem natSubCallSiteBody_still (ρ : Nat → Nat) :
    Linker.regl ρ (natSubCallSiteBody (ResidentBigNumeric.externalName `Nat.sub)) =
      natSubCallSiteBody (ResidentBigNumeric.externalName `Nat.sub) := by
  simp [natSubCallSiteBody, Linker.regl, Linker.reglOne]

/-- **Complete allocating `HelperEntry tablePrimitives tableHostIn` for `Nat.add`!**
Zero argument conditions in `covers`; covers both observing and bounded runs. -/
noncomputable def natAddEntry : HelperEntry tablePrimitives tableHostIn where
  covers m t := ∃ n, t = .declaration n ∧ Add.Typed m n
  owns t := ∃ n, t = .declaration n ∧ n = ``Nat.add
  owned := fun ⟨n, eq, h⟩ => ⟨n, eq, h.1⟩
  make _ t p fs := ∃ n f, t = .declaration n ∧ n = ``Nat.add ∧
    (n = ``Nat.add ∧ f = ResidentBigNumeric.natAddFunction) ∧
    p = (natAddCallSiteRewriteFor `Nat.add (ResidentBigNumeric.externalName `Nat.add)).body ∧
    fs = [f]
  scratch := natAddScratch
  reserved := natAddReserved
  names := by rintro _ _ ⟨_, eq, rfl, _⟩; cases eq; exact NumberArith.natArith_names (.inl rfl)
  ordinary := by
    rintro m n d attr ⟨_, eq, rfl, d', attr', found', ext', notPanic, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases (by injection ext'.symm.trans ext : attr' = attr)
    exact notPanic
  free := by
    rintro _ _ _ _ ⟨_, _, _, _, ⟨_, rfl⟩, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact NumberArith.natAdd_free_and_rooted.1
  falls := by
    rintro _ _ _ _ ⟨_, _, _, _, _, rfl, _⟩
    exact NumberArith.natArith_falls (.inl rfl)
  served := {
    total := by rintro _ _ _ _ _ _ _ w p ⟨_, eq, t⟩; cases eq; exact Add.served.total w p t
    related := by rintro _ _ _ _ _ _ _ _ _ _ _ p ⟨_, eq, t⟩; cases eq; exact Add.served.related p t }
  installed := natAddCode.installed
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made _ clean n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hTwo⟩ := covered
    have key : row.key = .external ``Nat.add := by
      have eq : targetOf art.source row = .declaration ``Nat.add := eq
      unfold targetOf at eq
      split at eq
      · next k => cases eq; exact k
      · cases eq
    have teq : t = .declaration ``Nat.add := eq
    rw [teq] at made clean
    obtain ⟨_, _, _, _, _, hTarget, _⟩ := made
    have srcAtArt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨op, hHostAt, hOpName, hNotPanic, hPriv, hOpParams, hPLen, hRLen⟩ :=
      natArith_external_host site.program.accepted site.compiled hTwo site.program.priv
        site.imports.same site.resolved orig at_ key
    obtain ⟨f, gf, t0, L, atF, memG, placed, hCallS, calls, hCode⟩ := hit
    have extAt : FirTalos.findImportTarget? before (.declaration ``Nat.add) = some l := by
      have pAt := compiled_prepared_external_import_index site.compiled srcAtArt key
      unfold FirTalos.findImportTarget? at pAt ⊢; rw [site.imports.base]; exact pAt
    cases target_of_external_slot extAt hCallS
    rw [hTarget] at hCode
    dsimp only [natAddCallSiteRewriteFor] at hCode
    rw [natAddCallSiteBody_still ρ] at hCode
    obtain ⟨leftIdx, rightIdx, payIdx, resIdx, i, hL, hR, hPay, hRes, hCallIdx, hNeLR, hNePL, hNePR, rfl⟩ :=
      instructions_natAddCallSite_decode hCode
    obtain ⟨kFn, _, _, memFn, nameEq, _, _⟩ := decoded_func_of_callIndex site.bytes hCallIdx
    obtain ⟨inst, hIdxInst⟩ := natAddInstalled_of_decoded site.compiled site.bytes site.frontier ⟨kFn, memFn, nameEq⟩
    cases Option.some.inj (hCallIdx.symm.trans hIdxInst)
    obtain ⟨_, _, _, hFindG⟩ := Linker.find_name site.bytes.valid memG
    rw [placed.name] at hFindG
    have hShape : (Linker.table before art.linked c ρ).shape j =
        ⟨f.params.size + f.locals.size, gf.locals.size - f.locals.size⟩ := by
      simp [Linker.table, atF, hFindG]
    obtain ⟨extra, hExtra⟩ := placed.locals
    have hLocGe : f.locals.size ≤ gf.locals.size := by
      have hLen := congrArg List.length hExtra
      simp only [Linker.slots, List.length_map, List.length_append, Array.length_toList] at hLen
      omega
    have hPrefixEq : (gf.params.toList ++ gf.locals.toList).map (·.1) =
        (f.params.toList ++ f.locals.toList).map (·.1) ++ extra.map (·.1) := by
      have hMap := congrArg (List.map (·.1)) hExtra
      simp only [Linker.slots, List.map_append, List.map_map, Function.comp_def] at hMap
      rw [List.map_append, List.map_append, placed.params, hMap, List.append_assoc]
    have hCleanF := clean f (Array.mem_of_getElem? atF) calls
    have hNoV : ∀ v ∈ natAddScratch (.declaration ``Nat.add),
        ∀ e ∈ f.params.toList ++ f.locals.toList, e.1 ≠ v := fun v hv e he =>
      (List.mem_append.mp he).elim
        (fun h => fun eq => hCleanF.1 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
        (fun h => fun eq => hCleanF.2 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
    have hLeftGe : f.params.size + f.locals.size ≤ leftIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineAddLeftLocal (by simp [natAddScratch])) hL
    have hRightGe : f.params.size + f.locals.size ≤ rightIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineAddRightLocal (by simp [natAddScratch])) hR
    have hPayGe : f.params.size + f.locals.size ≤ payIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineAddPayloadLocal (by simp [natAddScratch])) hPay
    have hResGe : f.params.size + f.locals.size ≤ resIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineAddResultLocal (by simp [natAddScratch])) hRes
    have hLeftLt : leftIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hL
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hRightLt : rightIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hR
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hPayLt : payIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hPay
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hResLt : resIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hRes
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    rw [hShape]
    exact operation_natAdd_inline site.program hTwo store mode (translated_emitted site.bytes) inst
      at_ hPLen hRLen hHostAt hOpName hNotPanic hPriv hOpParams
      hLeftGe (by dsimp only; omega) hRightGe (by dsimp only; omega)
      hPayGe (by dsimp only; omega) hResGe (by dsimp only; omega) hNeLR hNePL hNePR

/-- **Complete allocating `HelperEntry tablePrimitives tableHostIn` for `Nat.sub`!**
Zero argument conditions in `covers`; covers both observing and bounded runs. -/
noncomputable def natSubEntry : HelperEntry tablePrimitives tableHostIn where
  covers m t := ∃ n, t = .declaration n ∧ Sub.Typed m n
  owns t := ∃ n, t = .declaration n ∧ n = ``Nat.sub
  owned := fun ⟨n, eq, h⟩ => ⟨n, eq, h.1⟩
  make _ t p fs := ∃ n f, t = .declaration n ∧ n = ``Nat.sub ∧
    (n = ``Nat.sub ∧ f = ResidentBigNumeric.natSubFunction) ∧
    p = (natSubCallSiteRewriteFor `Nat.sub (ResidentBigNumeric.externalName `Nat.sub)).body ∧
    fs = [f]
  scratch := natSubScratch
  reserved := natSubReserved
  names := by rintro _ _ ⟨_, eq, rfl, _⟩; cases eq; exact NumberArith.natArith_names (.inr rfl)
  ordinary := by
    rintro m n d attr ⟨_, eq, rfl, d', attr', found', ext', notPanic, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases (by injection ext'.symm.trans ext : attr' = attr)
    exact notPanic
  free := by
    rintro _ _ _ _ ⟨_, _, _, _, ⟨_, rfl⟩, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact NumberArith.natSub_free_and_rooted.1
  falls := by
    rintro _ _ _ _ ⟨_, _, _, _, _, rfl, _⟩
    exact NumberArith.natArith_falls (.inr rfl)
  served := {
    total := by rintro _ _ _ _ _ _ _ w p ⟨_, eq, t⟩; cases eq; exact Sub.served.total w p t
    related := by rintro _ _ _ _ _ _ _ _ _ _ _ p ⟨_, eq, t⟩; cases eq; exact Sub.served.related p t }
  installed := natSubCode.installed
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made _ clean n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hTwo⟩ := covered
    have key : row.key = .external ``Nat.sub := by
      have eq : targetOf art.source row = .declaration ``Nat.sub := eq
      unfold targetOf at eq
      split at eq
      · next k => cases eq; exact k
      · cases eq
    have teq : t = .declaration ``Nat.sub := eq
    rw [teq] at made clean
    obtain ⟨_, _, _, _, _, hTarget, _⟩ := made
    have srcAtArt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨op, hHostAt, hOpName, hNotPanic, hPriv, hOpParams, hPLen, hRLen⟩ :=
      natArith_external_host site.program.accepted site.compiled hTwo site.program.priv
        site.imports.same site.resolved orig at_ key
    obtain ⟨f, gf, t0, L, atF, memG, placed, hCallS, calls, hCode⟩ := hit
    have extAt : FirTalos.findImportTarget? before (.declaration ``Nat.sub) = some l := by
      have pAt := compiled_prepared_external_import_index site.compiled srcAtArt key
      unfold FirTalos.findImportTarget? at pAt ⊢; rw [site.imports.base]; exact pAt
    cases target_of_external_slot extAt hCallS
    rw [hTarget] at hCode
    dsimp only [natSubCallSiteRewriteFor] at hCode
    rw [natSubCallSiteBody_still ρ] at hCode
    obtain ⟨leftIdx, rightIdx, resIdx, i, hL, hR, hRes, hCallIdx, hNeLR, rfl⟩ :=
      instructions_natSubCallSite_decode hCode
    obtain ⟨kFn, _, _, memFn, nameEq, _, _⟩ := decoded_func_of_callIndex site.bytes hCallIdx
    obtain ⟨inst, hIdxInst⟩ := natSubInstalled_of_decoded site.compiled site.bytes site.frontier ⟨kFn, memFn, nameEq⟩
    cases Option.some.inj (hCallIdx.symm.trans hIdxInst)
    obtain ⟨_, _, _, hFindG⟩ := Linker.find_name site.bytes.valid memG
    rw [placed.name] at hFindG
    have hShape : (Linker.table before art.linked c ρ).shape j =
        ⟨f.params.size + f.locals.size, gf.locals.size - f.locals.size⟩ := by
      simp [Linker.table, atF, hFindG]
    obtain ⟨extra, hExtra⟩ := placed.locals
    have hLocGe : f.locals.size ≤ gf.locals.size := by
      have hLen := congrArg List.length hExtra
      simp only [Linker.slots, List.length_map, List.length_append, Array.length_toList] at hLen
      omega
    have hPrefixEq : (gf.params.toList ++ gf.locals.toList).map (·.1) =
        (f.params.toList ++ f.locals.toList).map (·.1) ++ extra.map (·.1) := by
      have hMap := congrArg (List.map (·.1)) hExtra
      simp only [Linker.slots, List.map_append, List.map_map, Function.comp_def] at hMap
      rw [List.map_append, List.map_append, placed.params, hMap, List.append_assoc]
    have hCleanF := clean f (Array.mem_of_getElem? atF) calls
    have hNoV : ∀ v ∈ natSubScratch (.declaration ``Nat.sub),
        ∀ e ∈ f.params.toList ++ f.locals.toList, e.1 ≠ v := fun v hv e he =>
      (List.mem_append.mp he).elim
        (fun h => fun eq => hCleanF.1 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
        (fun h => fun eq => hCleanF.2 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
    have hLeftGe : f.params.size + f.locals.size ≤ leftIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineSubLeftLocal (by simp [natSubScratch])) hL
    have hRightGe : f.params.size + f.locals.size ≤ rightIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineSubRightLocal (by simp [natSubScratch])) hR
    have hResGe : f.params.size + f.locals.size ≤ resIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineSubResultLocal (by simp [natSubScratch])) hRes
    have hLeftLt : leftIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hL
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hRightLt : rightIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hR
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hResLt : resIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hRes
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    rw [hShape]
    exact operation_natSub_inline site.program hTwo store mode (translated_emitted site.bytes) inst
      at_ hPLen hRLen hHostAt hOpName hNotPanic hPriv hOpParams
      hLeftGe (by dsimp only; omega) hRightGe (by dsimp only; omega)
      hResGe (by dsimp only; omega) hNeLR

/-- Combined allocating entry for `Nat.add` and `Nat.sub` over `tableHostIn`. -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn :=
  natAddEntry.union natSubEntry (by
    rintro _ ⟨_, rfl, rfl⟩ ⟨_, eq, h⟩
    cases eq; exact absurd h (by decide))

/-! ### Lifting non-allocating families to `tableHostIn` and forming the unified `all` entry -/

/-- All four `Array` read entries (`size`, `usize`, `ugetBorrowed`, `uget`) lifted to `tableHostIn`. -/
noncomputable def arrayReadReleased : HelperEntry tablePrimitives tableHostIn :=
  ArrayRead.entry.released
    (by
      intro m t h
      rcases h with ((⟨n, eq, _⟩ | ⟨n, eq, _⟩) | ⟨n, eq, _⟩) | ⟨n, eq, _⟩ <;> exact ⟨n, eq⟩)
    (by
      intro m entry q h w p cov wf typed live
      rcases cov with ((⟨_, eq, t⟩ | ⟨_, eq, t⟩) | ⟨_, eq, t⟩) | ⟨_, eq, t⟩
      · cases eq; exact .inl (by rw [t.1]; rfl)
      · cases eq; exact .inl (by rw [t.1]; rfl)
      · cases eq; exact .inl (by rw [t.1]; rfl)
      · cases eq; exact .inl (by rw [t.1]; rfl))

/-- `String.{compare, decEq, decidableLT}` lifted to `tableHostIn`. -/
noncomputable def stringCmpReleased : HelperEntry tablePrimitives tableHostIn :=
  StringRead.stringCmpEntry.released
    (fun ⟨n, eq, _⟩ => ⟨n, eq⟩)
    (fun w p ⟨_, eq, t⟩ wf typed live => by
      cases eq
      obtain ⟨_, hAll⟩ := StringRead.stringCmp_answers p t wf typed live
      exact .inr ⟨_, (hAll w).1⟩)

/-- `String.Pos.Raw.{get, isValid}` lifted to `tableHostIn`. -/
noncomputable def stringPosRawReleased : HelperEntry tablePrimitives tableHostIn :=
  StringPosRaw.entry.released
    (fun ⟨n, eq, _⟩ => ⟨n, eq⟩)
    (fun w p ⟨_, eq, t⟩ wf typed live => by
      cases eq
      obtain ⟨_, eqM, _⟩ := StringPosRaw.answers p t wf typed live w
      exact .inr ⟨_, eqM⟩)

/-- **Unified `HelperEntry tablePrimitives tableHostIn`** combining ALL 6 proved families:
1. `Fixed` (fixed-width arithmetic/bitwise/comparison/shifts)
2. `Decision` (`Nat.{decEq, decLt, decLe}`, `Int.{decEq, decLt, decLe}`)
3. `ArrayRead` (`Array.{size, usize, ugetBorrowed, uget}`)
4. `StringRead` (`String.{compare, decEq, decidableLT}`)
5. `StringPosRaw` (`String.Pos.Raw.{get, isValid}`)
6. `NatAddSub` (`Nat.add`, `Nat.sub` — full arbitrary-precision allocating!) -/
noncomputable def all : HelperEntry tablePrimitives tableHostIn :=
  ((((Fixed.released.union Decision.released (by
      rintro _ ⟨n, rfl, supp⟩ ⟨_, eq, dec⟩
      cases eq
      have hP := supp.1
      unfold LinkerFixedWidth.PureFixedWidthExt at hP
      revert hP
      rcases dec with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> cases k <;> decide +kernel)).union
    arrayReadReleased (by
      intro t h1 h2
      rcases h1 with ⟨n, rfl, supp⟩ | ⟨n, rfl, dec⟩
      · rcases h2 with ((⟨_, eq, rfl⟩ | ⟨_, eq, rfl⟩) | ⟨_, eq, rfl⟩) | h
        · cases eq; exact absurd (Fixed.not_read supp.1) (by decide)
        · cases eq; exact absurd (Fixed.not_read supp.1) (by decide)
        · cases eq; exact absurd (Fixed.not_read supp.1) (by decide)
        · cases h; exact absurd (Fixed.not_read supp.1) (by decide)
      · rcases h2 with ((⟨_, eq, rfl⟩ | ⟨_, eq, rfl⟩) | ⟨_, eq, rfl⟩) | h
        · cases eq; exact absurd (Decision.not_read dec) (by decide)
        · cases eq; exact absurd (Decision.not_read dec) (by decide)
        · cases eq; exact absurd (Decision.not_read dec) (by decide)
        · cases h; exact absurd (Decision.not_read dec) (by decide))).union
    stringCmpReleased (by
      intro t h1 ⟨m, hEq, hStr⟩
      subst hEq
      rcases h1 with (⟨n, eq, supp⟩ | ⟨n, eq, dec⟩) | (((⟨n, eq, rfl⟩ | ⟨n, eq, rfl⟩) | ⟨n, eq, rfl⟩) | h)
      · cases eq
        have hP := supp.1
        unfold LinkerFixedWidth.PureFixedWidthExt at hP
        revert hP
        rcases hStr with rfl | rfl | rfl <;> decide +kernel
      · cases eq
        rcases dec with ⟨k, hK⟩ | ⟨k, hK⟩ <;> cases k <;> rcases hStr with rfl | rfl | rfl <;>
          exact absurd hK (by decide)
      · cases eq; rcases hStr with hE | hE | hE <;> exact absurd hE (by decide)
      · cases eq; rcases hStr with hE | hE | hE <;> exact absurd hE (by decide)
      · cases eq; rcases hStr with hE | hE | hE <;> exact absurd hE (by decide)
      · cases h; rcases hStr with hE | hE | hE <;> exact absurd hE (by decide))).union
    stringPosRawReleased (by
      intro t h1 ⟨m, hEq, hPos⟩
      subst hEq
      rcases h1 with ((⟨n, eq, supp⟩ | ⟨n, eq, dec⟩) | (((⟨n, eq, rfl⟩ | ⟨n, eq, rfl⟩) | ⟨n, eq, rfl⟩) | h)) | ⟨n, eq, hStr⟩
      · cases eq
        have hP := supp.1
        unfold LinkerFixedWidth.PureFixedWidthExt at hP
        revert hP
        rcases hPos with rfl | rfl <;> decide +kernel
      · cases eq
        rcases dec with ⟨k, hK⟩ | ⟨k, hK⟩ <;> cases k <;> rcases hPos with rfl | rfl <;>
          exact absurd hK (by decide)
      · cases eq; rcases hPos with hE | hE <;> exact absurd hE (by decide)
      · cases eq; rcases hPos with hE | hE <;> exact absurd hE (by decide)
      · cases eq; rcases hPos with hE | hE <;> exact absurd hE (by decide)
      · cases h; rcases hPos with hE | hE <;> exact absurd hE (by decide)
      · cases eq; rcases hStr with rfl | rfl | rfl <;> rcases hPos with hE | hE <;> exact absurd hE (by decide))).union
    entry (by
      intro t h1 h2
      have hArith : t = .declaration ``Nat.add ∨ t = .declaration ``Nat.sub := by
        rcases h2 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · exact .inl rfl
        · exact .inr rfl
      rcases hArith with rfl | rfl
      all_goals
        rcases h1 with (((⟨n, eq, supp⟩ | ⟨n, eq, dec⟩) | (((⟨n, eq, rfl⟩ | ⟨n, eq, rfl⟩) | ⟨n, eq, rfl⟩) | h)) | ⟨n, eq, hStr⟩) | ⟨n, eq, hPos⟩
        · cases eq; have hP := supp.1; unfold LinkerFixedWidth.PureFixedWidthExt at hP; revert hP; decide +kernel
        · cases eq; rcases dec with ⟨k, hK⟩ | ⟨k, hK⟩ <;> cases k <;> exact absurd hK (by decide)
        · injection eq with hE; exact absurd hE (by decide)
        · injection eq with hE; exact absurd hE (by decide)
        · injection eq with hE; exact absurd hE (by decide)
        · injection h with hE; exact absurd hE (by decide)
        · cases eq; rcases hStr with hE | hE | hE <;> exact absurd hE (by decide)
        · cases eq; rcases hPos with hE | hE <;> exact absurd hE (by decide))

end FirTalos.Linking.Joint.NatAddSub
