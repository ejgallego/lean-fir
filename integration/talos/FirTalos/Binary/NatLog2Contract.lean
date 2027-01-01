import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.LinkerNatArith
import FirTalos.Binary.StringReadContract

/-!
# End-to-End `ResidentLinker` Placement, `MixedPlacement`, and `Nat.log2` Control

Connects `FirTalos.Binary.LinkerNatArith` (`Nat.log2`) directly to `ExternalSlots.MixedPlacement`,
`compileBinaryArtifact`, and executable compiled `.wasm` verification:

1. **`natLog2_typed_meaning` & `natLog2_tobject_operation` (`ScalarHelperOperation` for
   `#[.tobject] → #[.tobject]` `Nat.log2`):**
   Matches the exact lowered signature required by `ResidentNatShift.expectedSignature? ``Nat.log2`
   (`#[.tobject] → #[.tobject]`) over `natLog2DomTarget` (canonical live `Natural` arguments with
   `n.log2 ≤ maxImmediatePayload`, covering ALL immediate `Nat`s and every heap `Natural` up to
   `2^25` limbs = 256 MiB!).
2. **Zero-hypothesis `ResidentLinker` installation & `Kept` preservation
   (`natLog2_installs`, `natCore6_kept`, `natLog2_link_joint`, `natLog2_mixedPlacement`):**
   Proves directly from `compileBinaryArtifact mod.program entries = .ok art` that
   `closedApplicationAvailablePolicy` + `ResidentDeadCode.pruneToExports` installs
   `ResidentNatShift.log2Function` and keeps all 6 core `Nat` callees
   (`validateCommon`, `validateNatural`, `naturalCount`, `naturalLow`, `naturalHigh`,
   `makeNatural`), discharging `ExternalSlots.MixedPlacement` with ZERO `Installs`,
   `HelperFacts`, or `Kept` hypotheses!
3. **Closed compiled non-vacuity control (`natLog2Program`, `natLog2Mod`,
   `natLog2Control_mixedPlacement`, tagged `program-instance` / `retain-control`):**
   Compiles a real LeanIR program calling `Nat.log2` to `.wasm` bytes via `typedBinaryBackend`,
   verifies concrete Wasm execution on both immediate `Nat`s (`0, 1, 2, 1024, 2^30`) AND a
   2-limb heap `Natural` (`2^64 → 64`), and discharges closed `MixedPlacement`.
-/

set_option autoImplicit false

namespace FirTalos.Binary.NatLog2Contract

open Lean Lean.Compiler Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Linking FirTalos.Linking.Headroom
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.HelperStays FirTalos.Binary.WasmBinaryDecoder
open FirTalos.Binary.LinkerStringRead
open FirTalos.Binary.LinkerNatArith
open FirTalos.Binary.StringReadContract
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Linker (Code Free Front Placed keep andThen substOne planCode PlanResult persistentPlan
  probeModule planTargets bind_ok shape_moves linkModule_runs rewriteFunctionBatch_keeps
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private applyStep applySteps applyPersistentPlan applyStepsPlanned isTailCallStep
  requiresMaterializedBodies rewriteProbeName rewriteProbeLabel RewritePlan helperTailCalls
  from Fir.Wasm.Emit.ResidentLinker
open private Guarded KnownUnder.guarded KnownRecycled.underReady alloc_disjoint
  from FirTalos.Binary.AllocOpsPlaced
open private calls_of_declCalls declCalls hasRuntimeCall
  adapted_import_results_length decodePhysicalLanes_singleton decodePhysicalLane_word32
  from FirTalos.Binary.LinkerStringRead
open private nat_from_content word32_of_specValueRel_nat terminatesWith_mono
  natShift_internalizeAvailable_extract
  callSite_slots callTarget_ne_of_beq_false
  from FirTalos.Binary.LinkerNatArith
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatShift
open private live_heap_cell mem_array_head admits_nat from FirTalos.Binary.StringReadContract

/-! ## Section 1: `Nat.log2` `Request.typed` bridge & `tobject → tobject` `ScalarHelperOperation` -/

/-- The 6 core `Nat` callees required by `natCoreInstalled_of_kept` (shared across
`Nat.log2`, `Nat.shiftRight`, `Nat.land`, `Nat.lor`, `Nat.add`, and `Nat.sub`). -/
def natCore6Helpers : List Fir.Wasm.Function := [
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentNumeric.makeNaturalFunction]

/-- `Spec.Request.typed` bridge for `Nat.log2`: well-typed live calls supply either a tagged
immediate `n ≤ maxTaggedPayload` (whose `n.log2 ≤ 30 ≤ maxTaggedPayload` unconditionally) or
a live heap `.natural n`. -/
theorem natLog2_typed_meaning {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {w : Nat}
    (hName : q.name = ``Nat.log2)
    (hPriv : q.publicIO = false)
    (hMode : q.resultMode = .owned)
    (hRes : q.result = .tobject ∨ q.result = .tagged)
    (hParams : ∃ p0, q.params = #[p0] ∧ p0.borrow = true)
    (hTyped : q.typed h = true)
    (hLive : LiveArgs h q.args) :
    (∃ (n : Nat) (hb : n ≤ WordSize.bits32.maxTaggedPayload)
        (hLog : n.log2 ≤ WordSize.bits32.maxTaggedPayload),
      q.args = #[.object (.tagged n hb)] ∧
      scalarPrimitives.meaning q h w = .ok (.object (.tagged n.log2 hLog)) h w none) ∨
    (∃ (l : Spec.Location) (c : Spec.HeapCell .bits32) (n : Nat),
      q.args = #[.object (.heap l)] ∧ h[l]? = some c ∧ c.live = true ∧ c.object = .natural n ∧
      ∀ (hLog : n.log2 ≤ WordSize.bits32.maxTaggedPayload),
        scalarPrimitives.meaning q h w = .ok (.object (.tagged n.log2 hLog)) h w none) := by
  unfold Spec.Request.typed at hTyped
  rw [hName, hPriv] at hTyped
  simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes] at hTyped
  obtain ⟨⟨⟨hLen, hAll⟩, _⟩, _⟩ := hTyped
  have hSz : q.args.size = 1 := by
    have : 1 = q.args.size := by simpa using hLen
    omega
  obtain ⟨v0, hArgs⟩ : ∃ v0, q.args = #[v0] := by
    cases hL : q.args.toList with
    | nil => simp [Array.size_eq_length_toList, hL] at hSz
    | cons a l1 =>
      cases l1 with
      | nil => exact ⟨a, Array.toList_inj.mp (by simpa using hL)⟩
      | cons _ _ => simp [Array.size_eq_length_toList, hL] at hSz
  rw [hArgs] at hAll hLive
  have hAdm0 : Spec.ArgType.admits h v0 .nat = true := by
    change ([Spec.ArgType.nat].zip [v0]).all (fun (t, v) => t.admits h v) = true at hAll
    simpa using hAll
  obtain ⟨p0, hPs, hB0⟩ := hParams
  have hMatch : ∀ (m : Nat) (hm : m ≤ WordSize.bits32.maxTaggedPayload),
      Spec.Value.matchesType (.object (.tagged m hm) : Spec.Value .bits32) q.result = true := by
    intro m hm
    rcases hRes with hR | hR
    · rw [hR]; simp [Spec.Value.matchesType]; exact .inr rfl
    · rw [hR]; simp [Spec.Value.matchesType]; exact .inl rfl
  rcases admits_nat hAdm0 with ⟨n, hb, rfl⟩ | ⟨l, c, n, rfl, hCell, hObj⟩
  · have hLog : n.log2 ≤ WordSize.bits32.maxTaggedPayload := Nat.le_trans (Nat.log2_le_self n) hb
    refine .inl ⟨n, hb, hLog, hArgs, ?_⟩
    change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
    unfold leafMeaning
    have hLent : allLent q.params q.args = true := by
      simp [allLent, hPs, hArgs, hB0, Spec.Value.loc?]
    have hCont : contents h q.args = some [.tagged n hb] := by
      simp [contents, hArgs, content]
    have hTab : (leafTable q.name).bind (fun f => f [.tagged n hb]) =
        some (.tagged n.log2 hLog) := by
      rw [hName]
      change some (if h : n.log2 ≤ WordSize.bits32.maxTaggedPayload then
          Content.tagged n.log2 h else Content.leaf (Spec.HeapObject.natural n.log2)) = _
      rw [dite_eq_left hLog]
    simp [hLent, hMode, hCont, hTab, answerable, build, hMatch]; rfl
  · obtain ⟨c', hCell', hCLive⟩ := live_heap_cell hLive (mem_array_head _ _)
    rw [hCell] at hCell'; cases hCell'
    refine .inr ⟨l, c, n, hArgs, hCell, hCLive, hObj, fun hLog => ?_⟩
    change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
    unfold leafMeaning
    have hLent : allLent q.params q.args = true := by
      simp [allLent, hPs, hArgs, hB0, Spec.Value.loc?]
    have hCont : contents h q.args = some [.leaf (.natural n)] := by
      simp [contents, hArgs, content, hCell, hCLive, hObj, isLeaf]
    have hTab : (leafTable q.name).bind (fun f => f [.leaf (.natural n)]) =
        some (.tagged n.log2 hLog) := by
      rw [hName]
      change some (if h : n.log2 ≤ WordSize.bits32.maxTaggedPayload then
          Content.tagged n.log2 h else Content.leaf (Spec.HeapObject.natural n.log2)) = _
      rw [dite_eq_left hLog]
    simp [hLent, hMode, hCont, hTab, answerable, build, hMatch]; rfl

/-- Canonical live-call domain guard for `Nat.log2` restricting to inputs whose mathematical
result `n.log2` fits in an immediate tagged word (`n.log2 ≤ maxImmediatePayload`, i.e., every
resident `Nat` up to `2^25` limbs = 256 MiB, including ALL `.tagged` inputs). Works for the
real `#[.tobject] → #[.tobject]` signature required by `ResidentNatShift.expectedSignature?`. -/
def NatLog2ImmediateCall (m : Spec.Module) (tables : ClosureTables) (n : Name)
    (xs : Array ConcreteValue) (s : MemoryState) : Prop :=
  LinkerNatArith.CanonicalNatLiveCall m tables n xs s ∧
  (n = ``Nat.log2 →
    ∃ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (am : AddrMap),
      q.name = ``Nat.log2 ∧ q.wellFormed m ∧ LiveArgs h q.args ∧
      MemRel true tables h s am ∧ CanonicalNaturalHeap h s am ∧
      TraceRel (SpecValueRel am) xs q.args ∧
      ∃ (v0 : Spec.Value .bits32) (c0 : Content) (nVal : Nat),
        q.args = #[v0] ∧ content h v0 = some c0 ∧
        (Leaf.read c0 : Option Nat) = some nVal ∧ nVal.log2 ≤ maxImmediatePayload)

/-- Target oracle guarded by `NatLog2ImmediateCall`. -/
noncomputable def natLog2DomTarget (m : Spec.Module) (tables : ClosureTables)
    (tgt : TargetOracle) : TargetOracle :=
  open Classical in
  fun n xs s w =>
    if NatLog2ImmediateCall m tables n xs s then tgt n xs s w else .refuse "non-immediate log2"

private theorem call_of_natLog2Dom {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {req : ConcreteExternalRequest} {rt : ConcreteRuntimeState} {resp : ConcreteExternalResponse}
    (ok : (hostedServices.externals (natLog2DomTarget m tables tgt)).call req rt = .ok resp) :
    (hostedServices.externals tgt).call req rt = .ok resp := by
  cases panic : req.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using ok
  | false =>
      by_cases pass : NatLog2ImmediateCall m tables req.name
          (req.args.map ConcreteValue.ofLaneValue) rt.heap
      · simpa only [hostedServices, panic, ExternalOracleReply, natLog2DomTarget, pass,
          ↓reduceIte] using ok
      · simp [hostedServices, panic, ExternalOracleReply, natLog2DomTarget, pass] at ok

theorem natLog2Dom_cursorGrow {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {Ext : Name → Prop}
    (hGrow : ExternalCallCursorGrow Ext (hostedServices.externals tgt)) :
    ExternalCallCursorGrow Ext (hostedServices.externals (natLog2DomTarget m tables tgt)) := by
  intro req rt resp mem ok
  exact hGrow mem (call_of_natLog2Dom ok)

private theorem natLog2Dom_observe_none {m : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {e : ConcreteExternalEvent}
    (silent : hostedServices.observe tgt e = none) :
    hostedServices.observe (natLog2DomTarget m tables tgt) e = none := by
  cases panic : e.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using silent
  | false =>
      by_cases pass : NatLog2ImmediateCall m tables e.name
          (e.args.map ConcreteValue.ofLaneValue) e.heapBefore
      · simpa only [hostedServices, panic, natLog2DomTarget, pass, ↓reduceIte] using silent
      · simp [hostedServices, panic, natLog2DomTarget, pass]

private theorem natLog2Dom_of_return {m : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {a a' : Wasm.Store Host} {op : ExternalOperation} {kind : AbiKind}
    {args vs : List Wasm.Value} {lanes : List LaneValue}
    (pinned : a.host.externals = hostedServices.externals (natLog2DomTarget m tables tgt))
    (ord : op.isPanicCore = false)
    (dec : decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes)
    (ran : (externalFn op kind).invoke a args = .Return vs a') :
    NatLog2ImmediateCall m tables op.name
      (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
  by_contra bad
  have refused : a.host.externals.call (concreteExternalRequest op kind lanes.toArray)
      a.host.runtime =
      .error (.source (.externalFailure op.name "non-immediate log2")) := by
    rw [pinned]
    simp only [hostedServices, concreteExternalRequest, ord, Bool.false_eq_true,
      ↓reduceIte, ExternalOracleReply, natLog2DomTarget, bad]
  simp [externalFn, externalStep, dec, ConcreteExternalImpl.invoke, refused, trap] at ran

private theorem natLog2Dom_noExhaust {mod : Spec.Module} {tables : ClosureTables} :
    ∀ xs s w e, natLog2DomTarget mod tables (scalarExternalTarget mod) ``Nat.log2 xs s w ≠
      .exhausted e := by
  intro xs s w e hEx
  unfold natLog2DomTarget at hEx
  split at hEx
  · rename_i hDom
    obtain ⟨q, hSpec, am, hQName, hWf, hLiveArgs, hMemRel, _, hVals,
      v0, c0, nVal, hQArgs, hC0, hRead0, hSmall⟩ := hDom.2 rfl
    unfold scalarExternalTarget withPublicHost at hEx
    split at hEx
    · simp at hEx
    · unfold leafHost at hEx
      obtain ⟨_, dDecl, hFind, _, hPs, _, _, _, _, hBind⟩ := hWf
      rw [hQName] at hFind
      simp only [hFind] at hEx
      split at hEx
      · have hSameArgs := arguments_eq hMemRel.1
          (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
        rw [← hPs, hSameArgs.1] at hEx
        have hCont : contents hSpec q.args = some [c0] := by simp [contents, hQArgs, hC0]
        rw [hCont] at hEx
        have hSmallT : nVal.log2 ≤ WordSize.bits32.maxTaggedPayload := hSmall
        have hTab : scalarTable ``Nat.log2 [c0] = some (.tagged nVal.log2 hSmallT) := by
          change fn1 Nat.log2 [c0] = _
          unfold fn1 fn1?
          simp only [hRead0, Bind.bind, Option.bind, Pure.pure, Leaf.give,
            dite_eq_left hSmallT]
        simp only [Option.bind_some, hTab] at hEx
        split at hEx
        · simp [answer] at hEx
        · cases hEx
      · cases hEx
  · cases hEx

/-- **Binary `ScalarHelperOperation` for `#[.tobject] → #[.tobject]` `Nat.log2`:**
Refines `natLog2DomTarget` (covering ALL immediate `Nat`s and every canonical heap `Natural`
with `n.log2 ≤ maxImmediatePayload`, i.e., up to 256 MiB!) directly with `ResidentNatShift.log2Function`,
without requiring `d.type` to be `.tagged` (works on the exact `.tobject` signature linked by
`ResidentNatShift`). -/
theorem natLog2_tobject_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (kept : Kept art.linked.functions natCore6Helpers)
    (hExt : OrdinaryExternalImport hosted l ``Nat.log2) :
    ScalarHelperOperation art hosted
      (natLog2DomTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``Nat.log2 l ResidentNatShift.log2Function := by
  intro rows decoded hosts d _ resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g _ R ends store V view full z
  have hResSz := hExt.1 srcImp srcAt key
  obtain ⟨rKind, hResEq⟩ : ∃ rKind, srcImp.signature.results = #[rKind] := by
    cases hR : srcImp.signature.results.toList with
    | nil =>
      have : srcImp.signature.results.size = 0 := by simpa using congrArg List.length hR
      omega
    | cons rk tl =>
      cases tl with
      | nil => exact ⟨rk, Array.toList_inj.mp (by simpa using hR)⟩
      | cons _ _ =>
        have : srcImp.signature.results.size ≥ 2 := by
          have := congrArg List.length hR; simp at this; omega
        omega
  obtain ⟨types, hTypes, _, hHostAt⟩ := resolveHostsIn_external_at resolved srcAt key hResEq
  let op : ExternalOperation := {
    name := ``Nat.log2
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hOrd : op.isPanicCore = false := hExt.2 srcImp types srcAt key hTypes
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  have hImpResLen : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, hResEq]; rfl
  obtain ⟨vnIdx, hVNIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.validateNaturalName) same hAdapt (by decide)
  obtain ⟨ncIdx, hNCIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalCountName) same hAdapt (by decide)
  obtain ⟨nlIdx, hNLIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalLowName) same hAdapt (by decide)
  obtain ⟨nhIdx, hNHIdx⟩ := callIndex_of_same_contains
    (callee := ResidentBigNumeric.naturalHighName) same hAdapt (by decide)
  obtain ⟨mnIdx, hMNIdx⟩ := callIndex_of_same_contains
    (callee := ResidentNumeric.makeNaturalName) same hAdapt (by decide)
  obtain ⟨core, _, _, _, _, _⟩ := natCoreInstalled_of_kept d kept
    (by simp [natCore6Helpers]) (by simp [natCore6Helpers]) (by simp [natCore6Helpers])
    (by simp [natCore6Helpers]) (by simp [natCore6Helpers]) (by simp [natCore6Helpers])
    hVNIdx hNCIdx hNLIdx hNHIdx hMNIdx
  rw [function_eq_of_same_ret same rfl] at hAdapt
  refine operation_helper hClosed hEmitted hFunc impAt hHostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    refine .inl ?_
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, _, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hOrd ran
    have hDom := natLog2Dom_of_return (store.pinned rel) hOrd hDec ran
    have hScalar : scalarExternalTarget mod ``Nat.log2
        (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev := by
      dsimp only [op] at hTgt
      rw [natLog2DomTarget, ite_eq_left hDom] at hTgt
      exact hTgt
    obtain ⟨_, dDecl, cArgs, cRes, hFindD, _, _, hContentsAt, hTbl, _, _, hAns⟩ :=
      scalarExternalTarget_ok_decomp hScalar
    obtain ⟨q, hSpec, am, hQName, hWf, hLiveArgs, hMemRel, hCanonNat, hVals,
      v0, c0, nVal, hQArgs, hC0, hRead0, hSmall⟩ := hDom.2 rfl
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [hQName] at hFindWf
    cases hFindD.symm.trans hFindWf
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
    rw [← hParamsWf] at hContentsAt
    rw [hSameArgs.1] at hContentsAt
    have hCArgsEq : cArgs = [c0] := by
      have hCont : contents hSpec q.args = some [c0] := by
        simp [contents, hQArgs, hC0]
      rw [hCont] at hContentsAt; cases hContentsAt; rfl
    rw [hCArgsEq] at hTbl
    change (fn1 Nat.log2) [c0] = some cRes at hTbl
    unfold fn1 fn1? at hTbl
    simp only [hRead0, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTbl
    have hSmallT : nVal.log2 ≤ WordSize.bits32.maxTaggedPayload := hSmall
    have hCRes : cRes = .tagged nVal.log2 hSmallT := by
      rw [← hTbl]; exact dite_eq_left hSmallT
    rw [hCRes] at hAns
    simp only [answer, TargetReply.ok.injEq] at hAns
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hAns
    have hLanesLen : lanes.length = 1 := by
      have h := hVals.1; rw [hQArgs] at h; simpa using h
    obtain ⟨l0, rfl⟩ : ∃ l0, lanes = [l0] := by
      match lanes with
      | [l0] => exact ⟨l0, rfl⟩
      | [] | _ :: _ :: _ => simp at hLanesLen
    obtain ⟨k0, a0, _, hArgsEq, hDec0⟩ := decodePhysicalLanes_singleton hDec
    subst hArgsEq
    have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) v0 := by
      have h := hVals.2 0 (by simp) (by rw [hQArgs]; simp); simpa [hQArgs] using h
    have hAlive0 : LiveValue hSpec v0 := LiveArgs.value hLiveArgs (by rw [hQArgs]; simp)
    have hNat0 := nat_from_content hC0 hRead0
    obtain ⟨w0, rfl⟩ := word32_of_specValueRel_nat hVal0 hNat0
    have hA0 : a0 = .i32 (UInt32.ofNat w0.value) := decodePhysicalLane_word32 hDec0
    subst hA0
    obtain ⟨t, hMemT, hMirr⟩ := store.mirror rel
    have hRep0 : NaturalRep t w0 nVal :=
      naturalRep_of_specValueRel hMirr hMemRel.1 hMemRel.2.blocks hCanonNat hVal0 hAlive0 hNat0
    have hPagesPos : 0 < b.mem.pages := by
      have hCurPos : 0 < a.host.runtime.heap.heapCursor := hMemRel.1.cursorPos
      have hCurLe : a.host.runtime.heap.heapCursor ≤ a.host.runtime.heap.memory.size :=
        hMemRel.1.frontier.cursorInBounds
      have hSzEq : t.memory.size = b.mem.pages * wasmPageBytes := hMemT.size_eq
      have hMirrSz : a.host.runtime.heap.memory.size ≤ t.memory.size := hMirr.size
      have hPagePos : 0 < wasmPageBytes := by decide
      have hProdPos : 0 < b.mem.pages * wasmPageBytes := by omega
      exact Nat.pos_of_mul_pos_right hProdPos
    have hRuns := terminatesWith_log2_immediate (env := {}) core (log2Idx := i) (log2Fn := adapted)
      (tail := tail) hAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hFunc)
      hMemT hPagesPos hRep0 hSmall
    have hPostRel : R a' b := by
      rw [hA']
      refine store.response rel rfl rfl ?_
      refine natLog2Dom_observe_none ?_
      exact hostedServices_observe_scalar_none hOrd hScalar
    refine terminatesWith_mono hRuns ?_
    rintro final values ⟨rfl, rfl⟩
    refine ⟨?_, hPostRel⟩
    simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
      List.nil_append, ConcreteValue.toLaneValue, physicalOfLane]
  · intro a a' b args tail msg rel trapped ended
    exact absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) hOrd
        (natLog2Dom_noExhaust (mod := mod) (tables := ClosureTables.ofModule hosted.symbolic))
        trapped)

/-! ## Section 2: Zero-hypothesis `ResidentLinker` installation, `Kept`, and `MixedPlacement` for `Nat.log2` -/

/-- Single-helper relation pairing `Nat.log2` with `ResidentNatShift.log2Function`. -/
def NatLog2Helper (n : Name) (f : Fir.Wasm.Function) : Prop :=
  n = ``Nat.log2 ∧ f = ResidentNatShift.log2Function

private theorem natShift_numericHelpers_present {m out : Fir.Wasm.Module}
    (ok : applyStep false .natShiftAvailable m = .ok out)
    (hNeedsLog2 : m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration) = true) :
    ∀ nm ∈ [ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
      ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName,
      ResidentNumeric.makeNaturalName], ∃ g ∈ m.functions, g.name = nm := by
  have hFor : ∀ (xs : List Name),
      (ForIn.forIn xs PUnit.unit fun (name : Name) (_ : PUnit) =>
        (if (m.functions.any fun x => x.name == name) = true then
          pure (ForInStep.yield PUnit.unit)
         else do
          throw (ResidentNatShift.LinkError.missingNumericHelper name)
          pure (ForInStep.yield PUnit.unit) :
          Except ResidentNatShift.LinkError (ForInStep PUnit))) = .ok PUnit.unit →
      ∀ x ∈ xs, (m.functions.any fun f => f.name == x) = true := by
    intro xs
    induction xs with
    | nil => intro _ x hx; cases hx
    | cons hd tl ih =>
      intro hRun x hx
      simp only [List.forIn_cons] at hRun
      cases hAny : (m.functions.any fun f => f.name == hd) with
      | false => simp [hAny, throw, Except.bind, bind] at hRun
      | true =>
        simp only [hAny, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hRun
        rcases List.mem_cons.mp hx with rfl | hTl
        · exact hAny
        · exact ih hRun x hTl
  unfold applyStep at ok; dsimp only at ok
  have run := CompiledAbi.mapError_ok ok
  unfold ResidentNatShift.internalizeAvailable at run
  simp only [Bool.false_eq_true, ite_false] at run
  cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
  | false => simp [hMem, Bind.bind, Except.bind] at run
  | true =>
    simp only [hMem, ite_true, hNeedsLog2, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false] at run
    obtain ⟨u, hLoop, _⟩ := bind_ok run
    cases u
    let arr :=
      (if m.imports.any (·.declaration? == some ResidentNatShift.declaration) = true
        then #[ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
          ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName,
          ResidentBigNumeric.allocateName]
        else #[]) ++
      #[ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
        ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName] ++
      #[ResidentNumeric.makeNaturalName]
    have hLoopL : (ForIn.forIn arr.toList PUnit.unit fun (name : Name) (_ : PUnit) =>
        (if (m.functions.any fun x => x.name == name) = true then
          pure (ForInStep.yield PUnit.unit)
         else do
          throw (ResidentNatShift.LinkError.missingNumericHelper name)
          pure (ForInStep.yield PUnit.unit) :
          Except ResidentNatShift.LinkError (ForInStep PUnit))) = .ok PUnit.unit := by
      rw [Array.forIn_toList]; exact hLoop
    have hAll := hFor arr.toList hLoopL
    intro nm hNm
    have hIn : nm ∈ arr.toList := by
      dsimp only [arr]
      simp only [Array.toList_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hNm ⊢
      rcases hNm with rfl | rfl | rfl | rfl | rfl
      · exact .inl (.inr (.inl rfl))
      · exact .inl (.inr (.inr (.inl rfl)))
      · exact .inl (.inr (.inr (.inr (.inl rfl))))
      · exact .inl (.inr (.inr (.inr (.inr rfl))))
      · exact .inr rfl
    have hAny := hAll nm hIn
    obtain ⟨idx, hLt, hEq⟩ := Array.any_eq_true.mp hAny
    exact ⟨m.functions[idx], Array.getElem_mem hLt, eq_of_beq hEq⟩

private theorem natShift_preserves_names {m out : Fir.Wasm.Module}
    (ok : applyStep false .natShiftAvailable m = .ok out)
    {nm : Name} (hIn : ∃ g ∈ m.functions, g.name = nm) :
    ∃ g ∈ out.functions, g.name = nm := by
  have hTrack := step_track (W := fun _ => False) (step := .natShiftAvailable) rfl
    (fun _ h => h.elim) m out ok
  obtain ⟨g, hG, rfl⟩ := hIn
  obtain ⟨idx, hLt, rfl⟩ := Array.mem_iff_getElem.mp hG
  obtain ⟨g', hG', hLink⟩ := hTrack idx m.functions[idx] (Array.getElem?_eq_getElem hLt)
  obtain ⟨hLt', hEq'⟩ := Array.getElem?_eq_some_iff.mp hG'
  exact ⟨g', hEq' ▸ Array.getElem_mem hLt', hLink.name⟩

/-- Rooted helper installation (generalizing `ExternalSlots.Installs` to helpers that call
other resident helpers, dropping `Calls (fun _ => False)`). -/
def RootedInstalls (F : Name → Fir.Wasm.Function → Prop) (n : Name)
    (s : ResidentLinker.Step) : Prop :=
  ∀ m out, applyStep false s m = .ok out →
    Slots n n m.functions out.functions ∨
    ∃ f, F n f ∧ Rooted out.functions f ∧ Slots n f.name m.functions out.functions

/-- `RootedInstalls` for `Nat.log2` across every non-cache, non-tail
`ResidentLinker.Step` (covering every step of `closedApplicationAvailablePolicy`). -/
theorem natLog2_installs {s : ResidentLinker.Step}
    (nc : s ≠ .cacheSets) (light : isTailCallStep s = false) :
    RootedInstalls NatLog2Helper ``Nat.log2 s := by
  intro m out ok
  by_cases hShift : s = .natShiftAvailable
  · subst hShift
    cases hNeeds : m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration) with
    | false =>
      left
      unfold applyStep at ok; dsimp only at ok
      have run := CompiledAbi.mapError_ok ok
      cases hSR : m.imports.any (·.declaration? == some ResidentNatShift.declaration) with
      | false =>
        unfold ResidentNatShift.internalizeAvailable at run
        simp only [Bool.false_eq_true, ite_false] at run
        cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
        | false => simp [hMem, Bind.bind, Except.bind] at run
        | true =>
          simp only [hMem, ite_true, hSR, hNeeds, Bool.not_false, Bool.and_self,
            pure, Except.pure] at run
          cases run; exact .refl _ _
      | true =>
        have hBoth : (!(m.imports.any (·.declaration? == some ResidentNatShift.declaration)) &&
            !(m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration))) = false := by
          simp [hSR]
        obtain ⟨fs, rewriteRun, hFns⟩ := natShift_internalizeAvailable_extract run hBoth
        rw [hFns]; simp only [hSR, hNeeds, Bool.false_eq_true, ↓reduceIte]
        have hAway : ∀ x ∈ ResidentNatShift.callSiteRewrites, x.target ≠ .declaration ``Nat.log2 := by
          intro x hx
          simp only [ResidentNatShift.callSiteRewrites, Array.mem_def,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx; exact callTarget_ne_of_beq_false (by decide +kernel)
        have hRW : ResidentCallSite.rewriteModuleFunctions ResidentNatShift.callSiteRewrites m = .ok fs := by
          simpa [hSR] using CompiledAbi.mapError_ok rewriteRun
        have hS1 := callSite_slots (n := ``Nat.log2) hAway hRW
        have hS2 : Slots ``Nat.log2 ``Nat.log2 fs
            (fs.map fun c => { c with body := c.body.map (rewriteInstruction true false) }) :=
          Slots.map (Slot.map (φ := rewriteInstruction true false) (Rewriter.mapCalls _ _).block (by
            simp [rewriteInstruction, Instruction.mapCalls, ResidentNatShift.declaration, ResidentNatShift.log2Declaration]))
        exact Slots.push _ (hS1.trans hS2)
    | true =>
      have hBoth : (!(m.imports.any (·.declaration? == some ResidentNatShift.declaration)) &&
          !(m.imports.any (·.declaration? == some ResidentNatShift.log2Declaration))) = false := by
        simp [hNeeds]
      have hPrereqs := natShift_numericHelpers_present ok hNeeds
      have hOkOrig := ok
      unfold applyStep at ok; dsimp only at ok
      have run := CompiledAbi.mapError_ok ok
      obtain ⟨fs, rewriteRun, hFns⟩ := natShift_internalizeAvailable_extract run hBoth
      have hAway : ∀ x ∈ (if m.imports.any (·.declaration? == some ResidentNatShift.declaration) = true
          then ResidentNatShift.callSiteRewrites else #[]), x.target ≠ .declaration ``Nat.log2 := by
        intro x hx
        split at hx
        · simp only [ResidentNatShift.callSiteRewrites, Array.mem_def,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx; exact callTarget_ne_of_beq_false (by decide +kernel)
        · simp at hx
      have hS1 := callSite_slots (n := ``Nat.log2) hAway (CompiledAbi.mapError_ok rewriteRun)
      have hInOut : ResidentNatShift.log2Function ∈ out.functions := by
        rw [hFns]; simp only [hNeeds, ↓reduceIte]; exact Array.mem_push_self ..
      have hSlots : Slots ``Nat.log2 ResidentNatShift.log2HelperName m.functions out.functions := by
        rw [hFns]; simp only [hNeeds, ↓reduceIte]
        refine Slots.push _ ?_
        cases hSR : m.imports.any (·.declaration? == some ResidentNatShift.declaration) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hS1.trans (Slots.map (Slot.map (φ := rewriteInstruction false true) (Rewriter.mapCalls _ _).block (by
            simp [rewriteInstruction, Instruction.mapCalls, ResidentNatShift.declaration, ResidentNatShift.log2Declaration])))
        | true =>
          simp only [↓reduceIte]
          exact Slots.push _ (hS1.trans (Slots.map (Slot.map (φ := rewriteInstruction true true) (Rewriter.mapCalls _ _).block (by
            simp [rewriteInstruction, Instruction.mapCalls, ResidentNatShift.declaration, ResidentNatShift.log2Declaration]))))
      have hRoot : Rooted out.functions ResidentNatShift.log2Function := by
        refine ⟨⟨_, hInOut, .refl _⟩, natLog2_invariants.settled, ?_,
          natLog2_invariants.helper, natLog2_invariants.real⟩
        refine calls_of_declCalls _ (by decide +kernel) (fun nm hNm => ?_)
        have hList : declCalls ResidentNatShift.log2Function.body =
            [ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
             ResidentBigNumeric.naturalHighName, ResidentBigNumeric.naturalLowName,
             ResidentNumeric.makeNaturalName] := by decide +kernel
        rw [hList] at hNm
        have hInM : ∃ g ∈ m.functions, g.name = nm := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hNm
          rcases hNm with rfl | rfl | rfl | rfl | rfl
          · exact hPrereqs _ (by simp)
          · exact hPrereqs _ (by simp)
          · exact hPrereqs _ (by simp)
          · exact hPrereqs _ (by simp)
          · exact hPrereqs _ (by simp)
        exact natShift_preserves_names hOkOrig hInM
      exact .inr ⟨ResidentNatShift.log2Function, ⟨rfl, rfl⟩, hRoot, hSlots⟩
  · exact .inl (natLog2_other_step_slots_id nc light hShift ok)

private def RootedDeclStage (F : Name → Fir.Wasm.Function → Prop) (Ext : Name → Prop)
    (a : Array Fir.Wasm.Function) (c : Code) : Prop :=
  ∀ n, Ext n →
    c (.declaration n) = [.call (.declaration n)] ∨
    ∃ f, F n f ∧ Rooted a f ∧ c (.declaration n) = [.call (.declaration f.name)]

private theorem RootedDeclStage.unchanged {F : Name → Fir.Wasm.Function → Prop} {Ext : Name → Prop}
    {a : Array Fir.Wasm.Function} {c : Code}
    (same : ∀ n, c (.declaration n) = [.call (.declaration n)]) :
    RootedDeclStage F Ext a c := fun n _ => .inl (same n)

private theorem RootedDeclStage.trans {F : Name → Fir.Wasm.Function → Prop} {Ext : Name → Prop}
    {G : Maker} {D : RuntimeOp → Prop} {k : Nat}
    {a b : Array Fir.Wasm.Function} {c d : Code}
    (one : RootedDeclStage F Ext a c) (two : RootedDeclStage F Ext b d)
    (next : Stage G D k a b d) : RootedDeclStage F Ext b (andThen c d) := by
  intro n ext
  rcases one n ext with same | ⟨f, made, root, call⟩
  · rw [andThen, same, FirTalos.Linker.subst_single, substOne]
    exact two n ext
  · refine .inr ⟨f, made, next.roots _ root, ?_⟩
    obtain ⟨g, mem, eq⟩ := root.here
    rw [andThen, call, FirTalos.Linker.subst_single, substOne, ← eq.name, next.calls g mem]

private theorem helper_slots_rooted {n : Name} {a b : Array Fir.Wasm.Function}
    (helper : isHelper n = true) (track : Track (fun _ => False) a b) : Slots n n a b := by
  intro i f at_
  obtain ⟨g, there, link⟩ := track i f at_
  refine ⟨g, there, fun cells => ⟨(link.cells cells).cells, ?_⟩⟩
  intro j l block
  exact (link.cells cells).stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨helper, trivial⟩)

private theorem rooted_steps_slots {F : Name → Fir.Wasm.Function → Prop} {n : Name}
    (steps : List ResidentLinker.Step)
    (all : ∀ s ∈ steps, isTailCallStep s = false ∧ RootedInstalls F n s)
    {m out : Fir.Wasm.Module} (ok : applySteps false steps m = .ok out) :
    Slots n n m.functions out.functions ∨
      ∃ f, F n f ∧ Rooted out.functions f ∧ Slots n f.name m.functions out.functions := by
  induction steps generalizing m with
  | nil =>
    rw [applySteps] at ok
    cases ok
    exact .inl (.refl _ _)
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := bind_ok ok
    have more := fun t mem => all t (List.mem_cons_of_mem s mem)
    rcases (all s (by simp)).2 m a first with same | ⟨f, made, root, slots⟩
    · rcases ih more rest with names | ⟨f, made, root, slots⟩
      · exact .inl (same.trans names)
      · exact .inr ⟨f, made, root, same.trans slots⟩
    · have track := steps_track (W := fun _ => False) xs
        (fun t mem => ⟨(more t mem).1, fun _ h => h.elim⟩) a out rest
      exact .inr ⟨f, made, root.next track.stay track.names,
        slots.trans (helper_slots_rooted root.helper track)⟩

private theorem closedApplicationAvailablePolicy_has_numeric_big (m : Fir.Wasm.Module) (es : Array Name) :
    .numericAvailable ∈ (ResidentLinker.closedApplicationAvailablePolicy m es).steps.toList ∧
    .bigNumeric ∈ (ResidentLinker.closedApplicationAvailablePolicy m es).steps.toList := by
  unfold ResidentLinker.closedApplicationAvailablePolicy
  simp only [Array.toList_append, List.mem_append]
  exact ⟨.inr (by simp [ResidentLinker.closedApplicationFamilySteps]),
         .inr (by simp [ResidentLinker.closedApplicationFamilySteps])⟩

private theorem numericAvailable_rooted_makeNatural {m out : Fir.Wasm.Module}
    (ok : applyStep false .numericAvailable m = .ok out) :
    Rooted out.functions ResidentNumeric.makeNaturalFunction := by
  obtain ⟨hMk, hAlloc, _⟩ := numeric_step_installs_core (.inl rfl) ok
  refine ⟨⟨_, hMk, .refl _⟩, makeNatural_invariants.settled, ?_,
    makeNatural_invariants.helper, makeNatural_invariants.real⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun nm hNm => ?_)
  have hList : declCalls ResidentNumeric.makeNaturalFunction.body =
      [ResidentNumeric.allocateOneLimbName, ResidentNumeric.allocateOneLimbName] := by decide +kernel
  rw [hList] at hNm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hNm
  rcases hNm with rfl | rfl <;> exact ⟨ResidentNumeric.allocateOneLimbFunction, hAlloc, rfl⟩

private theorem bigNumeric_rooted_core {m out : Fir.Wasm.Module}
    (ok : applyStep false .bigNumeric m = .ok out) :
    Rooted out.functions ResidentBigNumeric.validateCommonFunction ∧
    Rooted out.functions ResidentBigNumeric.validateNaturalFunction ∧
    Rooted out.functions ResidentBigNumeric.naturalCountFunction ∧
    Rooted out.functions ResidentBigNumeric.naturalLowFunction ∧
    Rooted out.functions ResidentBigNumeric.naturalHighFunction := by
  obtain ⟨hInt, _⟩ := bigNumeric_step_installs_all ok
  have hVC : ResidentBigNumeric.validateCommonFunction ∈ out.functions :=
    hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions])
  have hVN : ResidentBigNumeric.validateNaturalFunction ∈ out.functions :=
    hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions])
  have hNC : ResidentBigNumeric.naturalCountFunction ∈ out.functions :=
    hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions])
  have hNL : ResidentBigNumeric.naturalLowFunction ∈ out.functions :=
    hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions])
  have hNH : ResidentBigNumeric.naturalHighFunction ∈ out.functions :=
    hInt _ (by simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions])
  have mkNoCalls : ∀ f (hIn : f ∈ out.functions) (hInv : ReadHelperInvariants f),
      declCalls f.body = [] → hasRuntimeCall f.body = false → Rooted out.functions f := by
    intro f hIn hInv hDC hNoRt
    refine ⟨⟨_, hIn, .refl _⟩, hInv.settled,
      calls_of_declCalls _ hNoRt (fun _ h => by rw [hDC] at h; cases h), hInv.helper, hInv.real⟩
  refine ⟨mkNoCalls _ hVC bigValidateCommon_invariants (by decide +kernel) (by decide +kernel), ?_,
    mkNoCalls _ hNC bigNaturalCount_invariants (by decide +kernel) (by decide +kernel),
    mkNoCalls _ hNL bigNaturalLow_invariants (by decide +kernel) (by decide +kernel),
    mkNoCalls _ hNH bigNaturalHigh_invariants (by decide +kernel) (by decide +kernel)⟩
  refine ⟨⟨_, hVN, .refl _⟩, bigValidateNatural_invariants.settled, ?_,
    bigValidateNatural_invariants.helper, bigValidateNatural_invariants.real⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun nm hNm => ?_)
  have hList : declCalls ResidentBigNumeric.validateNaturalFunction.body =
      [ResidentBigNumeric.validateCommonName, ResidentBigNumeric.naturalLowName,
       ResidentBigNumeric.naturalHighName, ResidentBigNumeric.naturalHighName,
       ResidentBigNumeric.naturalLowName] := by decide +kernel
  rw [hList] at hNm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hNm
  rcases hNm with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hVC, rfl⟩
  · exact ⟨_, hNL, rfl⟩
  · exact ⟨_, hNH, rfl⟩
  · exact ⟨_, hNH, rfl⟩
  · exact ⟨_, hNL, rfl⟩

private theorem steps_rooted_of_step {step : ResidentLinker.Step} {f : Fir.Wasm.Function}
    (hInstall : ∀ m out, applyStep false step m = .ok out → Rooted out.functions f)
    (steps : List ResidentLinker.Step)
    (light : ∀ s ∈ steps, isTailCallStep s = false)
    (hMem : step ∈ steps)
    {m out : Fir.Wasm.Module} (ok : applySteps false steps m = .ok out) :
    Rooted out.functions f := by
  induction steps generalizing m with
  | nil => cases hMem
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := bind_ok ok
    have more := fun t mem => light t (List.mem_cons_of_mem s mem)
    rcases List.mem_cons.mp hMem with rfl | hTail
    · have hRoot := hInstall m a first
      have track := steps_track (W := fun _ => False) xs
        (fun t mem => ⟨more t mem, fun _ h => h.elim⟩) a out rest
      exact hRoot.next track.stay track.names
    · exact ih more hTail rest

private theorem plan_probed_helper {xs : Array ResidentLinker.Step}
    {m out p : Fir.Wasm.Module} {plan : RewritePlan}
    (r : PlanResult xs m out p plan)
    (light : ∀ s ∈ xs, isTailCallStep s = false)
    {nm : Name} (helper : isHelper nm = true)
    (hIn : ∃ g ∈ p.functions, g.name = nm) :
    ∃ g ∈ out.functions, g.name = nm := by
  have names : Names m.functions out.functions := by
    obtain ⟨fs, mapped, eq⟩ := r.functions
    intro f mem
    obtain ⟨g, at_, one⟩ := mapM_image mapped f mem
    exact ⟨g, by rw [eq]; exact Array.mem_append_left _ at_,
      (rewriteFunctionBatch_keeps (plan_stays r mem) one).name⟩
  have track := steps_track (W := fun _ => False) xs.toList
    (fun s mem => ⟨light s (by simpa using mem), fun _ h => h.elim⟩) (probeModule m) p r.steps
  obtain ⟨g, mem, name⟩ := hIn
  obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
  obtain ⟨fs, _, eq⟩ := r.functions
  rcases Nat.lt_trichotomy i m.functions.size with small | rfl | big
  · obtain ⟨g', there, link⟩ := track i { m.functions[i] with body := [] } (by
      simp only [probeModule]; rw [Array.getElem?_push_lt (by simpa using small)]; simp)
    rw [Array.getElem?_eq_getElem lt] at there
    cases there
    obtain ⟨k, mem, same⟩ := names _ (Array.getElem_mem small)
    exact ⟨k, mem, same.trans (link.name.symm.trans name)⟩
  · have := r.probe
    rw [getElem!_pos p.functions _ lt, name] at this
    rw [this] at helper
    exact absurd helper (by decide +kernel)
  · refine ⟨_, ?_, name⟩
    rw [eq]
    refine Array.mem_append_right _ (Array.mem_iff_getElem.mpr
      ⟨i - (m.functions.size + 1), by simp; omega, ?_⟩)
    rw [Array.getElem_extract]
    congr 1; omega

private theorem plan_rooted_of_probe {xs : Array ResidentLinker.Step}
    {m out p : Fir.Wasm.Module} {plan : RewritePlan}
    (r : PlanResult xs m out p plan)
    (light : ∀ s ∈ xs, isTailCallStep s = false)
    {f : Fir.Wasm.Function} (root : Rooted p.functions f) :
    Rooted out.functions f := by
  refine ⟨?_, root.settled, ?_, root.helper, root.real⟩
  · exact plan_new r (fs := [f])
      (fun k mem => by rw [List.mem_singleton.mp mem]; exact root.here)
      (fun k mem => by rw [List.mem_singleton.mp mem]; exact ⟨root.real, root.helper⟩)
      f (by simp)
  · have hCalls : Calls (fun nm => isHelper nm = true ∧ ∃ g ∈ p.functions, g.name = nm) f.body :=
      Calls.and f.body root.settled.calls root.calls
    exact hCalls.imp (fun nm ⟨hH, hIn⟩ => plan_probed_helper r light hH hIn) _

private theorem rooted_decl_plan {F : Name → Fir.Wasm.Function → Prop} {Ext : Name → Prop}
    {xs : Array ResidentLinker.Step} {m out p : Fir.Wasm.Module}
    {plan : RewritePlan} (r : PlanResult xs m out p plan)
    (all : ∀ s ∈ xs, isTailCallStep s = false ∧ ∀ n, Ext n → RootedInstalls F n s) :
    RootedDeclStage F Ext out.functions (planCode plan) := by
  have light : ∀ s ∈ xs, isTailCallStep s = false := fun s mem => (all s mem).1
  intro n ext
  rcases r.code (.declaration n) with same | ⟨i, _, target, block⟩
  · exact .inl same
  have slots := rooted_steps_slots (F := F) (n := n) xs.toList
    (fun s mem => let h := all s (by simpa using mem); ⟨h.1, h.2 n ext⟩) r.steps
  have get : ∀ t, Slots n t (probeModule m).functions p.functions →
      planCode plan (.declaration n) = [.call (.declaration t)] := by
    intro t rows
    let probe : Fir.Wasm.Function :=
      { name := rewriteProbeName, params := #[], results := #[], locals := #[],
        body := (planTargets m).toList.zipIdx.map fun (t, i) =>
          Fir.Wasm.Instruction.block (rewriteProbeLabel i) [.call t] }
    have at_ : (probeModule m).functions[m.functions.size]? = some probe := by
      simp only [probeModule]
      rw [Array.getElem?_push, ite_eq_left (by simp)]
    have cells : Cells probe := ⟨by show rewriteProbeName ≠ _; decide +kernel, fun i mem => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem; exact ⟨_, _, rfl⟩⟩
    have here : probe.body[i]? = some (.block (rewriteProbeLabel i) [.call (.declaration n)]) := by
      show (List.map _ _)[i]? = _
      rw [List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList, target]
      simp
    obtain ⟨g, there, put⟩ := rows _ _ at_
    obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp there
    rw [getElem!_pos p.functions _ lt, eq, (put cells).2 i _ here] at block
    exact (Fir.Wasm.Instruction.block.inj (Option.some.inj block)).2.symm
  rcases slots with same | ⟨f, made, root, slots⟩
  · exact .inl (get _ same)
  · exact .inr ⟨f, made, plan_rooted_of_probe r light root, get _ slots⟩

private structure RootedJoint (G : Maker) (D : RuntimeOp → Prop)
    (F : Name → Fir.Wasm.Function → Prop) (Ext : Name → Prop)
    (k : Nat) (a b : Array Fir.Wasm.Function) (c : Code) : Prop where
  runtime : Stage G D k a b c
  decl : RootedDeclStage F Ext b c

private theorem RootedJoint.trans {G : Maker} {D : RuntimeOp → Prop}
    {F : Name → Fir.Wasm.Function → Prop} {Ext : Name → Prop} {k : Nat}
    {a b z : Array Fir.Wasm.Function} {c d : Code}
    (x : RootedJoint G D F Ext k a b c) (y : RootedJoint G D F Ext k b z d) :
    RootedJoint G D F Ext k a z (andThen c d) :=
  ⟨x.runtime.trans y.runtime, x.decl.trans y.decl y.runtime⟩

private def RootedBatchStep (I : List ResidentLinker.Step → Fir.Wasm.Module → Prop)
    (G : Maker) (D : RuntimeOp → Prop) (F : Name → Fir.Wasm.Function → Prop)
    (Ext : Name → Prop) (s : ResidentLinker.Step) : Prop :=
  isTailCallStep s = false ∧ KnownUnder I G D s ∧ ∀ n, Ext n → RootedInstalls F n s

private theorem rooted_planned_joint {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    {G : Maker} {D : RuntimeOp → Prop} {F : Name → Fir.Wasm.Function → Prop} {Ext : Name → Prop}
    (inv : PlanInvariant I) (own : Caches G D) (k : Nat) (steps : List ResidentLinker.Step)
    (all : ∀ s ∈ steps, s ≠ .cacheSets → isTailCallStep s = false → RootedBatchStep I G D F Ext s)
    (pending : Array ResidentLinker.Step)
    (known : ∀ s ∈ pending, RootedBatchStep I G D F Ext s)
    {m out : Fir.Wasm.Module} (ready : I (pending.toList ++ steps) m)
    (ok : applyStepsPlanned k steps pending m = .ok out) :
    ∃ c, RootedJoint G D F Ext k m.functions out.functions c ∧
      (.numericAvailable ∈ pending.toList ++ steps →
        Rooted out.functions ResidentNumeric.makeNaturalFunction) ∧
      (.bigNumeric ∈ pending.toList ++ steps →
        Rooted out.functions ResidentBigNumeric.validateCommonFunction ∧
        Rooted out.functions ResidentBigNumeric.validateNaturalFunction ∧
        Rooted out.functions ResidentBigNumeric.naturalCountFunction ∧
        Rooted out.functions ResidentBigNumeric.naturalLowFunction ∧
        Rooted out.functions ResidentBigNumeric.naturalHighFunction) := by
  have batch : ∀ {rest : List ResidentLinker.Step} {xs : Array ResidentLinker.Step}
      {a b : Fir.Wasm.Module}, (∀ s ∈ xs, RootedBatchStep I G D F Ext s) →
      I (xs.toList ++ rest) a → applyPersistentPlan xs a = .ok b →
      ∃ c, RootedJoint G D F Ext k a.functions b.functions c ∧
        (.numericAvailable ∈ xs.toList → Rooted b.functions ResidentNumeric.makeNaturalFunction) ∧
        (.bigNumeric ∈ xs.toList →
          Rooted b.functions ResidentBigNumeric.validateCommonFunction ∧
          Rooted b.functions ResidentBigNumeric.validateNaturalFunction ∧
          Rooted b.functions ResidentBigNumeric.naturalCountFunction ∧
          Rooted b.functions ResidentBigNumeric.naturalLowFunction ∧
          Rooted b.functions ResidentBigNumeric.naturalHighFunction) := by
    intro rest xs a b known ready ok
    rcases persistentPlan xs a b ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by
        have := Array.isEmpty_iff.mp hEmpty; subst this; rfl
      refine ⟨keep, ⟨.refl _ _, .unchanged (fun _ => rfl)⟩,
        (fun h => by rw [hNil] at h; cases h), (fun h => by rw [hNil] at h; cases h)⟩
    · have hL : ∀ s ∈ xs, isTailCallStep s = false := fun s mem => (known s mem).1
      refine ⟨planCode plan,
        ⟨plan_stage_of inv rest (fun s mem => let h := known s mem; ⟨h.1, h.2.1 h.1⟩) ready r k,
         rooted_decl_plan r (fun s mem => let h := known s mem; ⟨h.1, h.2.2⟩)⟩,
        fun h => plan_rooted_of_probe r hL (steps_rooted_of_step
          (fun _ _ ok => numericAvailable_rooted_makeNatural ok) xs.toList
          (fun s ms => hL s (by simpa using ms)) h r.steps),
        fun h =>
          ⟨plan_rooted_of_probe r hL (steps_rooted_of_step (fun _ _ ok => (bigNumeric_rooted_core ok).1)
             xs.toList (fun s ms => hL s (by simpa using ms)) h r.steps),
           plan_rooted_of_probe r hL (steps_rooted_of_step (fun _ _ ok => (bigNumeric_rooted_core ok).2.1)
             xs.toList (fun s ms => hL s (by simpa using ms)) h r.steps),
           plan_rooted_of_probe r hL (steps_rooted_of_step (fun _ _ ok => (bigNumeric_rooted_core ok).2.2.1)
             xs.toList (fun s ms => hL s (by simpa using ms)) h r.steps),
           plan_rooted_of_probe r hL (steps_rooted_of_step (fun _ _ ok => (bigNumeric_rooted_core ok).2.2.2.1)
             xs.toList (fun s ms => hL s (by simpa using ms)) h r.steps),
           plan_rooted_of_probe r hL (steps_rooted_of_step (fun _ _ ok => (bigNumeric_rooted_core ok).2.2.2.2)
             xs.toList (fun s ms => hL s (by simpa using ms)) h r.steps)⟩⟩
  induction steps generalizing pending m out with
  | nil =>
    rw [applyStepsPlanned] at ok
    obtain ⟨c, j, hMk, hBN⟩ := batch known ready ok
    exact ⟨c, j, fun h => hMk (by simpa using h), fun h => hBN (by simpa using h)⟩
  | cons s xs ih =>
    have rest := ih fun t mem => all t (List.mem_cons_of_mem s mem)
    have left := fun a first => inv.plan (xs := pending) (out := a)
      (fun t mem => (known t mem).1) ready first
    rw [applyStepsPlanned] at ok
    split at ok
    · next hTail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨c, one, hMk1, hBN1⟩ := batch known ready first
      obtain ⟨d, two, hMk2, hBN2⟩ := rest #[] (by simp) (inv.tails k hTail (left a first)) run
      refine ⟨_, (one.trans ⟨tails_stage k a, .unchanged (fun _ => rfl)⟩).trans two, fun hMem => ?_, fun hMem => ?_⟩
      · simp only [List.mem_append, List.mem_cons] at hMem
        rcases hMem with hPend | rfl | hXs
        · exact two.runtime.roots _ ((tails_stage (G := G) (D := D) k a).roots _ (hMk1 hPend))
        · simp [isTailCallStep] at hTail
        · exact hMk2 (by simpa using hXs)
      · simp only [List.mem_append, List.mem_cons] at hMem
        rcases hMem with hPend | rfl | hXs
        · obtain ⟨r1, r2, r3, r4, r5⟩ := hBN1 hPend
          exact ⟨two.runtime.roots _ ((tails_stage (G := G) (D := D) k a).roots _ r1),
                 two.runtime.roots _ ((tails_stage (G := G) (D := D) k a).roots _ r2),
                 two.runtime.roots _ ((tails_stage (G := G) (D := D) k a).roots _ r3),
                 two.runtime.roots _ ((tails_stage (G := G) (D := D) k a).roots _ r4),
                 two.runtime.roots _ ((tails_stage (G := G) (D := D) k a).roots _ r5)⟩
        · simp [isTailCallStep] at hTail
        · exact hBN2 (by simpa using hXs)
    next plain =>
    split at ok
    · next materialized =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      obtain ⟨c, one, hMk1, hBN1⟩ := batch known ready first
      have cache : s = .cacheSets := by
        cases s <;> first | rfl |
          (simp only [requiresMaterializedBodies, Bool.false_eq_true] at materialized; done) |
          (simp only [isTailCallStep, not_true_eq_false] at plain)
      subst cache
      obtain ⟨d, two, decl, _⟩ := cache_stage_marked (own.at a) second k
      obtain ⟨e, three, hMk3, hBN3⟩ := rest #[] (by simp) (inv.step rfl (left a first) second) run
      refine ⟨_, (one.trans ⟨two, .unchanged decl⟩).trans three, fun hMem => ?_, fun hMem => ?_⟩
      · simp only [List.mem_append, List.mem_cons] at hMem
        rcases hMem with hPend | hEq | hXs
        · exact three.runtime.roots _ (two.roots _ (hMk1 hPend))
        · cases hEq
        · exact hMk3 (by simpa using hXs)
      · simp only [List.mem_append, List.mem_cons] at hMem
        rcases hMem with hPend | hEq | hXs
        · obtain ⟨r1, r2, r3, r4, r5⟩ := hBN1 hPend
          exact ⟨three.runtime.roots _ (two.roots _ r1),
                 three.runtime.roots _ (two.roots _ r2),
                 three.runtime.roots _ (two.roots _ r3),
                 three.runtime.roots _ (two.roots _ r4),
                 three.runtime.roots _ (two.roots _ r5)⟩
        · cases hEq
        · exact hBN3 (by simpa using hXs)
    · rename_i light
      have hPush : (pending.push s).toList ++ xs = pending.toList ++ s :: xs := by
        simp [List.append_assoc]
      obtain ⟨c, stage, hMk, hBN⟩ := rest (pending.push s) (fun t mem => by
        rcases Array.mem_push.mp mem with mem | rfl
        · exact known t mem
        · exact all t (by simp) (by rintro rfl; exact light rfl) (by simpa using plain))
        (hPush.symm ▸ ready) ok
      exact ⟨c, stage, fun h => hMk (hPush.symm ▸ h), fun h => hBN (hPush.symm ▸ h)⟩

private theorem same_of_moved_still {ρ : Nat → Nat} {f g : Fir.Wasm.Function}
    (moved : Moved ρ f g) (still : Still f.body) : Same f g :=
  ⟨moved.name, moved.params, moved.results, moved.locals, moved.body.trans (still ρ)⟩

private theorem natLog2_link_joint_policy
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {source out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (plain : policy.validateEachStep = false)
    (order : AllocatorOrder policy)
    (hasNumeric : .numericAvailable ∈ policy.steps.toList)
    (hasBig : .bigNumeric ∈ policy.steps.toList)
    (ok : ResidentPanicReport.link config policy source = .ok (out, d)) :
    ∃ p s, ∃ (c : Linker.Code) (ρ : Nat → Nat),
      ResidentPanicReport.installFunctions config source = .ok (p, d) ∧
      Linker.Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      (∀ f ∈ s.functions, Linker.Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) →
          ∃ g ∈ out.functions, Linker.Placed c ρ f g)) ∧
      Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ ∧
      Resolved (AllocatingMaker source) AllocatingOps out c ρ ∧
      DeclResolved NatLog2Helper (fun n => n = ``Nat.log2) out c ρ ∧
      Kept out.functions natCore6Helpers := by
  let G := (Guarded NonAllocatingRecycledMaker NonAllocatingOps).or
    (Guarded (AllocatingMaker source) AllocatingOps)
  let D := fun op => NonAllocatingOps op ∨ AllocatingOps op
  have notCache : ∀ op, D op → ResidentCache.isCacheSet op = false := fun op h =>
    h.elim (nonAllocating_not_cacheSet op) (allocating_not_cache op)
  have core : ∀ st, st ≠ .cacheSets → KnownUnder (AllocReady source) G D st := fun st nc =>
    (KnownUnder.guarded (KnownRecycled.underReady nonAllocatingRecycled_knownRecycled source nc)).or
      (KnownUnder.guarded (allocating_known source st))
  have hRuntimeFree : ∀ op p f, D op → G op p f → Linker.Free f.name := by
    rintro op p f _ (⟨non, made⟩ | ⟨_, made⟩)
    · exact nonAllocatingRecycled_free _ _ _ non made
    · exact (allocating_core made).free
  have hCaches : Caches G D := fun op h set => by rw [notCache op h] at set; cases set
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, first, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨l, linked, ok⟩ := bind_ok ok
  obtain ⟨r, last, ok⟩ := bind_ok ok
  cases ok
  have linked' : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l := by
    revert linked
    cases ResidentLinker.linkModule { policy with
        publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p with
    | error => intro h; cases h
    | ok => intro h; cases h; rfl
  obtain ⟨s, x, front, steps, ending⟩ := linkModule_runs (by exact plain) linked'
  obtain ⟨c, joint, hMkRoot, hBNRoot⟩ :=
    rooted_planned_joint (F := NatLog2Helper) (Ext := fun n => n = ``Nat.log2)
      (allocReady_invariant source) hCaches s.functions.size policy.steps.toList
      (fun t _ nc light => ⟨light, core t nc, fun n hn => by subst hn; exact natLog2_installs nc light⟩)
      #[] (by simp) (allocReady_start order.before first front) steps
  have hMkX := hMkRoot (by simpa using hasNumeric)
  obtain ⟨hVCX, hVNX, hNCX, hNLX, hNHX⟩ := hBNRoot (by simpa using hasBig)
  obtain ⟨ρ, moves, _⟩ := FirTalos.Linker.last_places ending
  have shape := shape_moves joint.runtime.keeps moves
  have back : ∀ {n : Name}, Free n → (∃ g ∈ out.functions, g.name = n) →
      ∃ g ∈ l.functions, g.name = n := by
    intro n free ⟨g, memG, same⟩
    obtain ⟨h, memH, eq⟩ := reserveRange_names last memG
    rcases installBounds_names memH with bad | ⟨k, memK, eq'⟩
    · exact absurd ((same.symm.trans eq.symm).trans bad) free.2.1
    · exact ⟨k, memK, eq'.trans (eq.trans same)⟩
  have forth : ∀ {g : Fir.Wasm.Function}, Free g.name → g ∈ l.functions → g ∈ out.functions :=
    fun free mem => reserveRange_keeps last (installBounds_keeps _ _ mem free) free.1
  have image : ∀ {f : Fir.Wasm.Function}, Free f.name → Rooted x.functions f →
      (∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Moved ρ f g := by
    intro f free rooted there
    obtain ⟨g, mem, same⟩ := rooted.here
    obtain ⟨h, memH, eq⟩ := back free there
    have at_ := moves g mem ⟨h, memH, eq.trans same.name.symm⟩
    exact ⟨_, forth (by show Free g.name; rw [same.name]; exact free) at_,
      same.name, same.params, same.results, same.locals, by dsimp only; rw [same.body]⟩
  have keptOfRoot : ∀ {f : Fir.Wasm.Function}, ReadHelperInvariants f → Rooted x.functions f →
      (∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Same f g := by
    intro f inv root there
    obtain ⟨g, mem, moved⟩ := image inv.free root there
    exact ⟨g, mem, same_of_moved_still moved inv.still⟩
  have allRes : Resolved G D out c ρ := by
    intro op inside
    rcases joint.runtime.code op inside with same | ⟨f, made, rooted, calls⟩
    · exact .inl same
    · exact .inr ⟨f, made, calls, image (hRuntimeFree _ _ _ inside made) rooted⟩
  have non : Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ := by
    refine allRes.pick (fun _ h => .inl h) ?_
    rintro op p f b (⟨_, made⟩ | ⟨a, _⟩)
    · exact made
    · exact (alloc_disjoint a b).elim
  have alloc : Resolved (AllocatingMaker source) AllocatingOps out c ρ := by
    refine allRes.pick (fun _ h => .inr h) ?_
    rintro op p f a (⟨b, _⟩ | ⟨_, made⟩)
    · exact (alloc_disjoint a b).elim
    · exact made
  have declRes : DeclResolved NatLog2Helper (fun n => n = ``Nat.log2) out c ρ := by
    intro n hn
    rcases joint.decl n hn with same | ⟨f, made, rooted, call⟩
    · exact .inl same
    · exact .inr ⟨f, made, call, image (by rcases made with ⟨_, rfl⟩; exact natLog2_invariants.free) rooted⟩
  have hKept : Kept out.functions natCore6Helpers := by
    intro f hF hThere
    simp only [natCore6Helpers, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
    · exact keptOfRoot bigValidateCommon_invariants hVCX hThere
    · exact keptOfRoot bigValidateNatural_invariants hVNX hThere
    · exact keptOfRoot bigNaturalCount_invariants hNCX hThere
    · exact keptOfRoot bigNaturalLow_invariants hNLX hThere
    · exact keptOfRoot bigNaturalHigh_invariants hNHX hThere
    · exact keptOfRoot makeNatural_invariants hMkX hThere
  exact ⟨p, s, c, ρ, first, front, fun f mem free => ⟨(shape f mem free.1).1, fun there => by
      obtain ⟨g, at_, placed⟩ := (shape f mem free.1).2 (back free there)
      exact ⟨g, forth (placed.name ▸ free) at_, placed⟩⟩,
    non, alloc, declRes, hKept⟩

/-- Combined core runtime, `Nat.log2` helper placement, AND `Kept art.linked.functions natCore6Helpers`
across `closedApplicationAvailablePolicy` directly from `compileBinaryArtifact`! -/
theorem natLog2_link_joint {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (compiled : compileBinaryArtifact program entries = .ok art) :
    ∃ p s d, ∃ (c : Linker.Code) (ρ : Nat → Nat),
      ResidentPanicReport.installFunctions { capacity := floorReportBytes }
        (prepare art.source) = .ok (p, d) ∧
      Linker.Front (Linker.artifactFrontPolicy art entries) p s ∧
      (∀ f ∈ s.functions, Linker.Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ art.linked.functions, g.name = f.name) →
          ∃ g ∈ art.linked.functions, Linker.Placed c ρ f g)) ∧
      Resolved NonAllocatingRecycledMaker NonAllocatingOps art.linked c ρ ∧
      Resolved (AllocatingMaker (prepare art.source)) AllocatingOps art.linked c ρ ∧
      DeclResolved NatLog2Helper (fun n => n = ``Nat.log2) art.linked c ρ ∧
      Kept art.linked.functions natCore6Helpers := by
  obtain ⟨d, link⟩ := FirTalos.Linker.compiled_link compiled
  have hProps := closedApplicationAvailablePolicy_has_numeric_big (prepare art.source)
    (entries.map Symbol.binaryName)
  obtain ⟨p, s, c, ρ, install, front, shape, non, alloc, decl, hKept⟩ :=
    natLog2_link_joint_policy rfl (closed_before_allocator _ _) hProps.1 hProps.2 link
  exact ⟨p, s, d, c, ρ, install, front, shape, non, alloc, decl, hKept⟩

/-- All 6 core `Nat` callees (`validateCommon`, `validateNatural`, `naturalCount`, `naturalLow`,
`naturalHigh`, `makeNatural`) are `Kept` intact in `art.linked.functions` for EVERY binary
compiled by `compileBinaryArtifact`! Reusable across `Nat.log2`, `Nat.shiftRight`, `Nat.land`,
`Nat.lor`, `Nat.add`, and `Nat.sub`. -/
theorem natCore6_kept {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (compiled : compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions natCore6Helpers :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, hKept⟩ := natLog2_link_joint compiled
  hKept

/-- **Zero-hypothesis `MixedPlacement` for `Nat.log2` modules** over `natLog2DomTarget`:
discharges `DeclResolved`, `HelperFacts`, `Kept art.linked.functions natCore6Helpers`, and
full `MixedPlacement` directly from `compileBinaryArtifact`! -/
theorem natLog2_mixedPlacement {mod : Spec.Module} {entries : Array Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (hOrd : ∀ k, OrdinaryExternalImport hosted k ``Nat.log2)
    (hDecl : ∃ d attr, mod.program.findDecl? ``Nat.log2 = some d ∧ d.value = .extern attr)
    (hNotPanic : ∀ imp ∈ art.source.imports, imp.declaration? = some ``Nat.log2 →
      ResidentPanicReport.isPanicImport imp = false)
    (unchanged : Unchanged art entries) :
    MixedPlacement (fun n => n = ``Nat.log2) entries art hosted
      (natLog2DomTarget mod (ClosureTables.ofModule hosted.symbolic) (scalarExternalTarget mod)) := by
  obtain ⟨p, s, d, c, ρ, install, front, shape, non, alloc, decl, hKept⟩ := natLog2_link_joint compiled
  have hFacts : HelperFacts NatLog2Helper (fun n => n = ``Nat.log2) art hosted
      (natLog2DomTarget mod (ClosureTables.ofModule hosted.symbolic) (scalarExternalTarget mod)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ _ _ ⟨_, rfl⟩; exact natLog2_invariants.free
    · rintro _ _ _ ⟨_, rfl⟩; exact natLog2_invariants.still
    · rintro _ _ rfl ⟨_, rfl⟩ k _
      exact natLog2_tobject_operation hKept (hOrd k)
  have hAbsent : ∀ n, n = ``Nat.log2 → ∀ f ∈ art.linked.functions, f.name ≠ n := by
    rintro _ rfl
    obtain ⟨dDecl, attr, hFind, hExt⟩ := hDecl
    have hLow := compileBinaryArtifact_source compiled
    have hMemExt : ``Nat.log2 ∈ Renaming.externals art.source :=
      (Renaming.lowered hLow).extern_iff _ |>.mpr
        ⟨dDecl, Array.mem_of_find?_eq_some hFind, by simpa [Program.findDecl?] using Array.find?_some hFind, attr, hExt⟩
    obtain ⟨imp, hImpMem, hImpDecl⟩ := Renaming.mem_externals.mp hMemExt
    exact ExternalNames.hierarchical_absent_of_import compiled
      (ExternalNames.closed_steps _ _) hImpMem hImpDecl (by rintro ⟨s, hEq⟩; cases hEq)
      (hNotPanic imp hImpMem hImpDecl)
  exact ⟨p, d, s, c, ρ, install, front, shape, unchanged p d install, non, alloc,
    decl.placed hFacts hAbsent⟩

/-! ## Section 3: Compiled Non-Vacuity Control (`program-instance`, `retain-control`) -/

private def natLog2Params : Array (LCNF.Param .impure) :=
  #[⟨⟨.num `x 0⟩, `x, LCNF.ImpureType.tobject, true⟩]

private def natLog2Call : LCNF.LetValue .impure :=
  .fap ``Nat.log2 #[.fvar ⟨.num `x 0⟩]

/-- Concrete LeanIR control calling `Nat.log2` on a borrowed `tobject` `Nat`.
Tagged `program-instance` / `retain-control`. -/
def natLog2Program : ImpureProgram :=
  ⟨#[{ name := `zero, params := natLog2Params, levelParams := [],
       type := LCNF.ImpureType.tobject, inlineAttr? := none,
       value := .code (.let ⟨⟨`y⟩, `y, LCNF.ImpureType.tobject, natLog2Call⟩ (.return ⟨`y⟩)) },
     { name := ``Nat.log2, params := natLog2Params, levelParams := [],
       type := LCNF.ImpureType.tobject, inlineAttr? := none,
       value := .extern ⟨[]⟩ }]⟩

def natLog2Mod : Spec.Module := Spec.Module.ofProgram natLog2Program fun n =>
  { initClass := .regular, publicIO := n != ``Nat.log2 }

#guard (Spec.checkTier1Ownership .bits32 natLog2Mod `zero).isOk
#guard (typedBinaryBackend.compile natLog2Mod.program #[`zero]).isOk
#guard (FirTalos.hostedBackend.compile natLog2Mod.program #[`zero]).isOk

/-- Executable Wasm check on the real compiled `.wasm` binary for `natLog2Program` on immediate
tagged `Nat` values (`n ≤ 2^31 - 1`). -/
private def runsNatLog2Immediate (n : Nat) (hFits : n ≤ maxImmediatePayload) (expected : Nat)
    (hExp : expected ≤ maxImmediatePayload) : Bool := Id.run do
  let .ok art := typedBinaryBackend.compile natLog2Program #[`zero] | return false
  let .ok d := decodeWasmModule art.bytes | return false
  let some (exp, _) := typedBinaryBackend.lookupExport art `zero | return false
  let base := linkedReportFinish art.linked
  let initMem : MemoryState := { memory := Array.replicate base 0, heapCursor := base }
  let init : TargetInit := {
    args := #[.word32 (Word32.encodeImmediate n hFits)]
    hostAddrs := [], world := 0
    state := { mem := initMem, caches := [] } }
  let .Success [.i32 y] _ := Wasm.run 50000 d exp (binaryInitialStore d (binarySlots art) init)
    (binaryEntryArgs init) {} | return false
  return y == UInt32.ofNat (Word32.encodeImmediate expected hExp).value

/-- Executable Wasm check on the real compiled `.wasm` binary for `natLog2Program` on a
multi-limb heap `Natural` (allocating `n` in linear memory via `allocateNatural`). -/
private def runsNatLog2Big (n : Nat) (expected : Nat)
    (hExp : expected ≤ maxImmediatePayload) : Bool := Id.run do
  let .ok art := typedBinaryBackend.compile natLog2Program #[`zero] | return false
  let .ok d := decodeWasmModule art.bytes | return false
  let some (exp, _) := typedBinaryBackend.lookupExport art `zero | return false
  let base := linkedReportFinish art.linked
  let initMem : MemoryState := { memory := Array.replicate base 0, heapCursor := base }
  let .ok (mem, addr) := allocateNatural initMem n | return false
  let init : TargetInit := {
    args := #[.word32 addr]
    hostAddrs := [], world := 0
    state := { mem, caches := [] } }
  let .Success [.i32 y] _ := Wasm.run 50000 d exp (binaryInitialStore d (binarySlots art) init)
    (binaryEntryArgs init) {} | return false
  return y == UInt32.ofNat (Word32.encodeImmediate expected hExp).value

#guard runsNatLog2Immediate 0 (by decide) 0 (by decide)
#guard runsNatLog2Immediate 1 (by decide) 0 (by decide)
#guard runsNatLog2Immediate 2 (by decide) 1 (by decide)
#guard runsNatLog2Immediate 1024 (by decide) 10 (by decide)
#guard runsNatLog2Immediate (2 ^ 30) (by decide) 30 (by decide)
#guard runsNatLog2Big (2 ^ 64) 64 (by decide)

/-- Frontend check for `natLog2Mod` verifying `NoCheckedImports` and `OrdinaryExternalImport`. -/
def natLog2Checks : Bool :=
  (match lowerWithTailCalls natLog2Mod.program with
   | .ok s => s.imports.all (fun i => i.key == .external ``Nat.log2)
   | .error _ => false) &&
  (match FirTalos.hostedBackend.compile natLog2Mod.program #[`zero] with
   | .ok art => art.symbolic.imports.all fun s =>
       (s.signature.results.size == 1) &&
       (match s.externalTypes? with | some ts => !ts.isPanicCore | none => true)
   | .error _ => false)

#guard natLog2Checks

open private hostedCompile_lower_and_route from FirTalos.HostedBackend
open private route_preserves_imports from FirTalos.HostedCacheABI

/-- **Closed `MixedPlacement` for the compiled `Nat.log2` control** (`program-instance`,
`retain-control`) consuming `natLog2_mixedPlacement`, `natLog2_tobject_operation`, and
`natCore6_kept` with ZERO `Installs`, `HelperFacts`, or `Kept` hypotheses! -/
theorem natLog2Control_mixedPlacement
    (checked : natLog2Checks = true)
    (artifact : CompiledArtifact typedBinaryBackend natLog2Mod.program #[`zero] `zero)
    (h : CompiledArtifact FirTalos.hostedBackend natLog2Mod.program #[`zero] `zero) :
    MixedPlacement (fun n => n = ``Nat.log2) #[`zero] artifact.artifact h.artifact
      (natLog2DomTarget natLog2Mod (ClosureTables.ofModule h.artifact.symbolic)
        (scalarExternalTarget natLog2Mod)) := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  unfold natLog2Checks at checked
  have hSrc : lowerWithTailCalls natLog2Mod.program = .ok artifact.artifact.source :=
    compileBinaryArtifact_source compiled
  rw [hSrc, h.compiled] at checked
  simp only [Bool.and_eq_true, Array.all_eq_true] at checked
  obtain ⟨hImps, hOrdCheck⟩ := checked
  have hNoChecked : NoCheckedImports artifact.artifact.source := by
    intro i hi a o hKey
    obtain ⟨idx, hLt, rfl⟩ := Array.getElem_of_mem hi
    have hExt := eq_of_beq (hImps idx hLt)
    rw [hKey] at hExt; cases hExt
  have hOrd : ∀ k, OrdinaryExternalImport h.artifact k ``Nat.log2 := by
    intro k
    refine ⟨fun s hAt _ => ?_, fun s ts hAt _ hTs => ?_⟩
    · obtain ⟨hLt, hEq⟩ := Array.getElem?_eq_some_iff.mp hAt
      have hAll := hOrdCheck k hLt; rw [hEq] at hAll
      exact (beq_iff_eq.mp hAll.1)
    · obtain ⟨hLt, hEq⟩ := Array.getElem?_eq_some_iff.mp hAt
      have hAll := hOrdCheck k hLt; rw [hEq] at hAll
      simpa [hTs] using hAll.2
  have hDecl : ∃ d attr, natLog2Mod.program.findDecl? ``Nat.log2 = some d ∧ d.value = .extern attr :=
    ⟨natLog2Program.decls[1]!, ⟨[]⟩, by simp [natLog2Mod, Spec.Module.ofProgram, Program.findDecl?, natLog2Program], rfl⟩
  have hNotPanic : ∀ imp ∈ artifact.artifact.source.imports, imp.declaration? = some ``Nat.log2 →
      ResidentPanicReport.isPanicImport imp = false := by
    intro imp hMem hDeclI
    have hKeyI : imp.key = .external ``Nat.log2 := by
      cases hK : imp.key <;> simp [Fir.Wasm.Import.declaration?, hK] at hDeclI ⊢; exact hDeclI
    obtain ⟨idx, hAt⟩ := Array.mem_iff_getElem?.mp hMem
    have hSymEq : h.artifact.symbolic.imports = artifact.artifact.source.imports := by
      have hLow := compileBinaryArtifact_source compiled
      obtain ⟨_, hLowH, hRouteH⟩ := hostedCompile_lower_and_route h.compiled
      cases Except.ok.inj (hLow.symm.trans hLowH)
      exact route_preserves_imports _ _ _ hRouteH
    refine ResidentPanicReport.isPanicImport_of_nonPanic (by rw [hDeclI]; decide) fun ts hTs =>
      (hOrd idx).2 imp ts (by rw [hSymEq]; exact hAt) hKeyI hTs
  exact natLog2_mixedPlacement compiled hOrd hDecl hNotPanic (hNoChecked.cold compiled)

end FirTalos.Binary.NatLog2Contract
