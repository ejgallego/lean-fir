import FirTalos.Binary.StringReadContract

/-!
# End-to-End `MeetsContract binaryModel` for All 7 Zero-Position `String`/`ByteArray` Reads

Extends `FirTalos.Binary.StringReadContract` to close end-to-end `MeetsContract binaryModel`
for all seven non-allocating zero-position `String` and `ByteArray` read externals proved
in `FirTalos.Binary.LinkerStringRead`:

- `ByteArray.size` (`.tagged`-returning)
- `ByteArray.uget`
- `String.compare`
- `String.decEq`
- `String.decidableLT`
- `String.utf8ByteSize` (`.tagged`-returning)
- `String.length` (`.tagged`-returning)

None of these seven externals take a `Nat` position argument, so none are affected by
`FIR-BUG-wasm-none-string-pos-multilimb-nat`.

## Structure

1. **Exact target equivalence (`canonicalLiveTarget_eq_liveTarget`) & `TypedNonLeaf` bridge:**
   Since `MemRel true` already carries `Free.headers : CanonicalFrom 0`,
   `canonicalLiveTarget m tables tgt = liveTarget m tables tgt` identically.
   Replacing `ScalarExternalNoLeaf` with `TypedNonLeaf` (which uses the return type check
   `hasType c t` already performed by `leafHost` and `leafMeaning`) covers `.tagged`-returning
   `ByteArray.size`, `String.utf8ByteSize`, and `String.length` uniformly alongside the four
   `UInt8`-returning reads. Also adds `Request.typed` bridges for `String.utf8ByteSize` and
   `String.length`.
2. **Multi-helper `Rooted` placement (`MultiInstalls`, `MultiDeclStage`, `multi_link_joint_policy`):**
   Generalizes `ExternalSlots.Installs`/`DeclStage` to multi-helper resident families whose
   internal callees are simultaneously `Rooted` (including `ResidentNumeric.makeNaturalFunction`
   installed unconditionally by `.numericAvailable`), deriving both `DeclResolved` and
   `Kept art.linked.functions (zeroPosReadDeps n)` directly from `compileBinaryArtifact`.
3. **Unified 7-external placement & contract (`zeroPosRead_mixedPlacement`,
   `zeroPosRead_meetsContract`):**
   Discharges `MixedPlacement` and proves universally quantified `MeetsContract binaryModel`
   for any accepted regular/simple-ground module whose externals are a subset of the seven
   zero-position `String`/`ByteArray` reads (zero `HelperFacts`, `Installs`, `MixedPlacement`,
   or `Kept` hypotheses).
4. **Closed compiled non-vacuity control (`stringEqControl_meetsContract`, tagged
   `program-instance` / `retain-control`):**
   Compiles a concrete LeanIR program calling `String.decEq` to `.wasm` bytes via
   `typedBinaryBackend`, checks concrete Wasm execution on ASCII and UTF-8 string pairs,
   and proves closed `MeetsContract binaryModel` consuming `zeroPosRead_meetsContract`
   with zero remaining hypotheses.
-/

set_option autoImplicit false

namespace FirTalos.Binary.StringReadContractAll

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Linking FirTalos.Linking.Headroom
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.HelperStays FirTalos.Binary.WasmBinaryDecoder
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Binary.LinkerStringRead FirTalos.Binary.StringReadContract
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Linker (Code Free Front Placed keep andThen substOne planCode PlanResult persistentPlan
  probeModule planTargets bind_ok shape_moves linkModule_runs rewriteFunctionBatch_keeps
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private bind_eq bindList from Fir.LeanIR.Spec.OwnershipParams
open private applyStep applySteps applyPersistentPlan applyStepsPlanned isTailCallStep
  requiresMaterializedBodies rewriteProbeName rewriteProbeLabel RewritePlan helperTailCalls
  from Fir.Wasm.Emit.ResidentLinker
open private checkPrerequisites internalizeSelected rewriteFunction implementationHelperNames
  from Fir.Wasm.Emit.ResidentString
open private compiled_code_entry from FirTalos.HostedVoidEntry
open private scalarMeaning_eq_table from FirTalos.Binary.ExternalOracleBridge
open private Guarded KnownUnder.guarded KnownRecycled.underReady alloc_disjoint
  from FirTalos.Binary.AllocOpsPlaced
open private decrementReferenceOnce_cursor from FirTalos.Binary.RuntimeHeadroomRelease
open private calls_of_declCalls declCalls decodePhysicalLanes_error_not_runtime
  from FirTalos.Binary.LinkerStringRead

/-! ## Section 1: `canonicalLiveTarget = liveTarget`, `TypedNonLeaf`, and `String` length `Request.typed` bridges -/

/-- Because `MemRel true tables h s am` carries `Free.headers : CanonicalFrom 0 h s am`,
`CanonicalLiveCall` and `LiveCall` are logically equivalent. -/
theorem canonicalLiveCall_iff_liveCall (m : Spec.Module) (tables : ClosureTables)
    (n : Name) (args : Array ConcreteValue) (s : MemoryState) :
    CanonicalLiveCall m tables n args s ↔ LiveCall m tables n args s := by
  constructor
  · exact CanonicalLiveCall.toLiveCall
  · rintro ⟨q, h, am, rfl, wf, live, mem, vals⟩
    exact ⟨q, h, am, rfl, wf, live, mem, mem.2.headers, vals⟩

theorem canonicalLive_oracleRel {m : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {src : Spec.ExternalOracle .bits32}
    (rel : OracleRel m (MemRel true tables) src tgt) :
    OracleRel m (MemRel true tables) src (canonicalLiveTarget m tables tgt) := by
  intro q h s am args w wf typed live mem vals
  have ok : CanonicalLiveCall m tables q.name args s :=
    ⟨q, h, am, rfl, wf, live, mem, mem.2.headers, vals⟩
  simpa only [canonicalLiveTarget, ok, ↓reduceIte] using rel q h s am args w wf typed live mem vals

theorem canonicalLive_frugal {m : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {src : Spec.ExternalOracle .bits32}
    (cost : Frugal m (MemRel true tables) src tgt) :
    Frugal m (MemRel true tables) src (canonicalLiveTarget m tables tgt) := by
  intro q h s am args w wf typed live mem vals
  have ok : CanonicalLiveCall m tables q.name args s :=
    ⟨q, h, am, rfl, wf, live, mem, mem.2.headers, vals⟩
  simpa only [canonicalLiveTarget, ok, ↓reduceIte] using cost q h s am args w wf typed live mem vals

private theorem observe_live_iff_canonical (m : Spec.Module) (tables : ClosureTables)
    (tgt : TargetOracle) (e : ConcreteExternalEvent) :
    hostedServices.observe (liveTarget m tables tgt) e =
      hostedServices.observe (canonicalLiveTarget m tables tgt) e := by
  cases hP : e.isPanicCore with
  | true => simp [hostedServices, hP]
  | false =>
    simp only [hostedServices, hP, Bool.false_eq_true, ↓reduceIte, liveTarget, canonicalLiveTarget]
    have hIff := canonicalLiveCall_iff_liveCall m tables e.name
      (e.args.map ConcreteValue.ofLaneValue) e.heapBefore
    by_cases hL : LiveCall m tables e.name (e.args.map ConcreteValue.ofLaneValue) e.heapBefore
    · have hC : CanonicalLiveCall m tables e.name (e.args.map ConcreteValue.ofLaneValue) e.heapBefore :=
        hIff.mpr hL
      simp only [hL, hC, ↓reduceIte]
    · have hC : ¬CanonicalLiveCall m tables e.name (e.args.map ConcreteValue.ofLaneValue) e.heapBefore :=
        mt hIff.mp hL
      simp only [hL, hC, ↓reduceIte]

/-- Transport any `ScalarHelperOperation` proved over `liveTarget` (such as
`byteArraySize_trusted_operation` and `byteArrayUget_trusted_operation`) directly to
`canonicalLiveTarget`, since `CanonicalLiveCall ↔ LiveCall`. -/
theorem scalarHelperOperation_live_to_canonicalLive {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {tgt : TargetOracle} {name : Name} {l : Nat} {helper : Function}
    (hExt : OrdinaryExternalImport hosted l name)
    (hOp : ScalarHelperOperation art hosted
      (liveTarget mod (ClosureTables.ofModule hosted.symbolic) tgt) name l helper) :
    ScalarHelperOperation art hosted
      (canonicalLiveTarget mod (ClosureTables.ofModule hosted.symbolic) tgt) name l helper := by
  intro rows decoded hosts d hSym resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g hStart R ends store V view full z
  let tables := ClosureTables.ofModule hosted.symbolic
  let swap (a : Wasm.Store Host) : Wasm.Store Host :=
    { a with host := { a.host with externals := hostedServices.externals (liveTarget mod tables tgt) } }
  let unswap (a : Wasm.Store Host) : Wasm.Store Host :=
    { a with host := { a.host with externals := hostedServices.externals (canonicalLiveTarget mod tables tgt) } }
  have hUnSwap : ∀ a : Wasm.Store Host,
      a.host.externals = hostedServices.externals (canonicalLiveTarget mod tables tgt) →
      unswap (swap a) = a := by
    intro a hE
    cases a with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst =>
      cases hst
      simp only [swap, unswap] at hE ⊢
      congr 1
      simp [hE]
  let R' (a : Wasm.Store Host) (b : Wasm.Store Unit) : Prop :=
    a.host.externals = hostedServices.externals (liveTarget mod tables tgt) ∧ R (unswap a) b
  let ends' (a : Wasm.Store Host) : Prop := ends (unswap a)
  have store' : ScalarStore (liveTarget mod tables tgt) (linkedReportFinish art.linked) g R' ends' :=
    { pinned := fun rel => rel.1
      memory := fun rel =>
        let hM := store.memory rel.2
        ⟨hM.memory, hM.lists, hM.frontier⟩
      clear := fun {a _} rel => store.clear (a := unswap a) rel.2
      exhausted := fun a hE => store.exhausted (unswap a) hE
      silent := fun {a b e} rel hObs => by
        have hObsC : hostedServices.observe (canonicalLiveTarget mod tables tgt) e = none := by
          rw [← observe_live_iff_canonical]; exact hObs
        refine ⟨rel.1, ?_⟩
        have hEq : unswap (replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e }) =
            replaceRuntime (unswap a) { (unswap a).host.runtime with trace := (unswap a).host.runtime.trace.push e } := by
          cases a; rfl
        rw [hEq]
        exact store.silent rel.2 hObsC }
  have hOp' := hOp d hSym resolved srcImp srcAt impAt key same hAdapt hFunc hStart store'
    (V := V) (view := view) (full := full) (z := z)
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
    name
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hCallAgree : ∀ (a : Wasm.Store Host) (args : List Wasm.Value),
      a.host.externals = hostedServices.externals (canonicalLiveTarget mod tables tgt) →
      (∀ vs a', (externalFn op rKind).invoke a args = .Return vs a' →
        (externalFn op rKind).invoke (swap a) args = .Return vs (swap a') ∧
        a'.host.externals = hostedServices.externals (canonicalLiveTarget mod tables tgt)) ∧
      (∀ a' msg, (externalFn op rKind).invoke a args = .Trap a' msg →
        HostedExhausted a' →
        (externalFn op rKind).invoke (swap a) args = .Trap (swap a') msg ∧
        a'.host.externals = hostedServices.externals (canonicalLiveTarget mod tables tgt)) := by
    intro a args hPin
    have hSameExt : ∀ (req : ConcreteExternalRequest) (rt : ConcreteRuntimeState),
        (∀ resp, (hostedServices.externals (canonicalLiveTarget mod tables tgt)).call req rt = .ok resp →
          (hostedServices.externals (liveTarget mod tables tgt)).call req rt = .ok resp) ∧
        (∀ e, (∀ msg, e ≠ .source (.externalFailure req.name msg)) →
          (hostedServices.externals (canonicalLiveTarget mod tables tgt)).call req rt = .error e →
          (hostedServices.externals (liveTarget mod tables tgt)).call req rt = .error e) := by
      intro req rt
      cases hP : req.isPanicCore with
      | true => simp [hostedServices, hP]
      | false =>
        have hIff := canonicalLiveCall_iff_liveCall mod tables req.name
          (req.args.map ConcreteValue.ofLaneValue) rt.heap
        by_cases hL : LiveCall mod tables req.name (req.args.map ConcreteValue.ofLaneValue) rt.heap
        · have hC := hIff.mpr hL
          simp [hostedServices, hP, ExternalOracleReply, canonicalLiveTarget, liveTarget, hL, hC]
        · have hC : ¬CanonicalLiveCall mod tables req.name
              (req.args.map ConcreteValue.ofLaneValue) rt.heap := mt hIff.mp hL
          refine ⟨fun resp h => ?_, fun e hNe h => ?_⟩
          · simp [hostedServices, hP, ExternalOracleReply, canonicalLiveTarget, hC] at h
          · simp only [hostedServices, hP, Bool.false_eq_true, ↓reduceIte, ExternalOracleReply,
              canonicalLiveTarget, hC] at h
            cases h
            exact absurd rfl (hNe _)
    have hSwapReplace : ∀ (a : Wasm.Store Host) (rt : ConcreteRuntimeState),
        swap (replaceRuntime a rt) = replaceRuntime (swap a) rt := by
      intro a rt; cases a; rfl
    constructor
    · intro vs a' hRet
      unfold externalFn externalStep at hRet ⊢
      cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
      | error e => simp [hDec, trap] at hRet
      | ok lanes =>
        simp only [hDec, ConcreteExternalImpl.invoke] at hRet ⊢
        rw [hPin] at hRet
        let req := concreteExternalRequest op rKind lanes.toArray
        cases hC : (hostedServices.externals (canonicalLiveTarget mod tables tgt)).call req a.host.runtime with
        | error e => simp [req, hC, trap, bind, Except.bind] at hRet
        | ok resp =>
          have hCL := (hSameExt req a.host.runtime).1 resp hC
          simp only [req, hC, bind, Except.bind, pure, Except.pure] at hRet
          by_cases hTy : (resp.value.valueType == rKind.valueType) = true
          · simp only [hTy, ↓reduceIte] at hRet
            cases hRet
            refine ⟨?_, ?_⟩
            · change (match (do
                  let response ← (hostedServices.externals (liveTarget mod tables tgt)).call req a.host.runtime
                  pure (a.host.runtime.applyExternalResponse req response, response.value)) with
                | .error failure => trap (clearFailure (swap a)) (.runtime failure.toTrap)
                | .ok (runtime, result) =>
                  if (result.valueType == rKind.valueType) = true then
                    Wasm.HostResult.Return [physicalOfLane result] (replaceRuntime (swap a) runtime)
                  else trap (clearFailure (swap a)) (.resultLaneMismatch rKind.valueType result.valueType)) = _
              simp only [hCL, hTy, ↓reduceIte, bind, Except.bind, pure, Except.pure, hSwapReplace]; rfl
            · cases a; exact hPin
          · simp [hTy, trap] at hRet
    · intro a' msg hTrap hExh
      unfold externalFn externalStep at hTrap ⊢
      cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
      | error e =>
        simp only [hDec, trap] at hTrap
        cases hTrap
        have hBad : ∀ t, e ≠ .runtime t := decodePhysicalLanes_error_not_runtime hDec
        rcases hExh with ⟨_, hF⟩ | ⟨_, hF⟩ <;> (simp at hF; exact absurd hF (hBad _))
      | ok lanes =>
        simp only [hDec, ConcreteExternalImpl.invoke] at hTrap ⊢
        rw [hPin] at hTrap
        let req := concreteExternalRequest op rKind lanes.toArray
        cases hC : (hostedServices.externals (canonicalLiveTarget mod tables tgt)).call req a.host.runtime with
        | error e =>
          simp only [req, hC, trap, bind, Except.bind] at hTrap
          cases hTrap
          have hNotSrc : ∀ m, e ≠ .source (.externalFailure req.name m) := by
            intro m hEq; subst hEq
            rcases hExh with ⟨_, hF⟩ | ⟨_, hF⟩ <;>
              simp [ConcreteError.toTrap] at hF
          have hCL := (hSameExt req a.host.runtime).2 e hNotSrc hC
          refine ⟨?_, ?_⟩
          · change (match (do
                let response ← (hostedServices.externals (liveTarget mod tables tgt)).call req a.host.runtime
                pure (a.host.runtime.applyExternalResponse req response, response.value)) with
              | .error failure => trap (clearFailure (swap a)) (.runtime failure.toTrap)
              | .ok (runtime, result) =>
                if (result.valueType == rKind.valueType) = true then
                  Wasm.HostResult.Return [physicalOfLane result] (replaceRuntime (swap a) runtime)
                else trap (clearFailure (swap a)) (.resultLaneMismatch rKind.valueType result.valueType)) = _
            simp only [hCL, trap, bind, Except.bind]
            congr 1
          · cases a; exact hPin
        | ok resp =>
          simp only [req, hC, bind, Except.bind, pure, Except.pure] at hTrap
          by_cases hTy : (resp.value.valueType == rKind.valueType) = true
          · simp [hTy] at hTrap
          · simp only [hTy, trap] at hTrap
            cases hTrap
            rcases hExh with ⟨_, hF⟩ | ⟨_, hF⟩ <;> simp at hF
  refine ⟨?_, ?_⟩
  · intro a a' b s s' t fuel rel more hExec
    have hPin := store.pinned rel
    have rel' : R' (swap a) b := ⟨rfl, by rw [hUnSwap a hPin]; exact rel⟩
    have hExec' : Wasm.execOne fuel hosted.adapted.wasmModule (swap a) s (.call l) hosts.env =
        .Fallthrough (swap a') s' ∧
        a'.host.externals = hostedServices.externals (canonicalLiveTarget mod tables tgt) := by
      cases fuel with
      | zero => rw [Wasm.execOne.eq_def] at hExec; cases hExec
      | succ fuel =>
        unfold Wasm.execOne at hExec ⊢
        unfold Wasm.run at hExec ⊢
        rw [impAt, hHostAt] at hExec ⊢
        dsimp only at hExec ⊢
        cases hInv : (externalFn op rKind).invoke a (s.values.take imp.params.length).reverse with
        | Trap _ _ => rw [hInv] at hExec; cases hExec
        | Throw _ _ _ => rw [hInv] at hExec; cases hExec
        | Return vs a1 =>
          rw [hInv] at hExec
          dsimp only at hExec
          cases hExec
          obtain ⟨hInv', hPin'⟩ := (hCallAgree a _ hPin).1 vs a' hInv
          rw [hInv']
          exact ⟨rfl, hPin'⟩
    rcases hOp'.returns rel' more hExec'.1 with ⟨b', t', hR', hMore', hWalk⟩ | hExh
    · left
      refine ⟨b', t', ?_, hMore', hWalk⟩
      have h := hR'.2
      rw [hUnSwap a' hExec'.2] at h
      exact h
    · exact .inr hExh
  · intro a a' b s t fuel msg rel more hExec hEnds
    have hPin := store.pinned rel
    have rel' : R' (swap a) b := ⟨rfl, by rw [hUnSwap a hPin]; exact rel⟩
    have hExhA' := store.exhausted a' hEnds
    have hExec' : Wasm.execOne fuel hosted.adapted.wasmModule (swap a) s (.call l) hosts.env =
        .Trap (swap a') msg ∧
        a'.host.externals = hostedServices.externals (canonicalLiveTarget mod tables tgt) := by
      cases fuel with
      | zero =>
        rw [Wasm.execOne.eq_def] at hExec; cases hExec
      | succ fuel =>
        unfold Wasm.execOne at hExec ⊢
        unfold Wasm.run at hExec ⊢
        rw [impAt, hHostAt] at hExec ⊢
        dsimp only at hExec ⊢
        cases hInv : (externalFn op rKind).invoke a (s.values.take imp.params.length).reverse with
        | Return _ _ => rw [hInv] at hExec; cases hExec
        | Throw _ _ _ => rw [hInv] at hExec; cases hExec
        | Trap a1 m1 =>
          rw [hInv] at hExec
          dsimp only at hExec
          cases hExec
          obtain ⟨hInv', hPin'⟩ := (hCallAgree a _ hPin).2 a' msg hInv hExhA'
          rw [hInv']
          exact ⟨rfl, hPin'⟩
    have hEnds' : ends' (swap a') := by
      show ends (unswap (swap a')); rw [hUnSwap a' hExec'.2]; exact hEnds
    exact hOp'.traps rel' more hExec'.1 hEnds'

/-- Every admitted external call in `Ext` returns a non-leaf `Content` given the declared
result type in `m`. This holds unconditionally for `UInt8`-returning reads (`ByteArray.uget`,
`String.compare`, `String.decEq`, `String.decidableLT`) and whenever a `Nat`-returning read
(`ByteArray.size`, `String.utf8ByteSize`, `String.length`) declares return type `.tagged`. -/
def TypedNonLeaf (m : Spec.Module) (Ext : Name → Prop) : Prop :=
  ∀ name, Ext name → ∀ d, m.program.findDecl? name = some d →
    ∀ args c, scalarTable name args = some c →
      ((ImpureType.ofExpr? d.type).any (hasType c)) = true →
      ∀ o, c ≠ .leaf o

private theorem matchesType_build_eq_hasType (h : Spec.Heap .bits32) (c : Content) (t : ImpureType) :
    (build h c).2.matchesType t = hasType c t := by
  cases c <;> rfl

private theorem answer_related_memRel_of_noLeaf {tables : ClosureTables}
    {h : Spec.Heap .bits32} {mem : MemoryState} {am : AddrMap}
    (rel : MemRel true tables h mem am) (w : Nat) {c : Content}
    (noLeaf : ∀ o, c ≠ .leaf o) :
    (∃ e, answer mem w c = .exhausted e) ∨
      ∃ x nextMem nextMap, answer mem w c = .ok x nextMem w none ∧
        h.size ≤ (build h c).1.size ∧ am.Extends nextMap ∧
        MemRel true tables (build h c).1 nextMem nextMap ∧
        SpecValueRel nextMap x (build h c).2 := by
  cases c with
  | erased =>
    refine .inr ⟨.word32 .zero, mem, am, rfl, ?_, .refl _, rel, .erased⟩
    simp [build]
  | scalar x =>
    refine .inr ⟨lane x, mem, am, rfl, ?_, .refl _, rel, lane_rel x⟩
    simp [build]
  | tagged n p =>
    refine .inr ⟨.word32 (.encodeImmediate n p), mem, am, rfl, ?_, .refl _, rel, .tagged n p⟩
    simp [build]
  | leaf o => exact (noLeaf o rfl).elim

private theorem meaning_nonleaf_of_typedNonLeaf {mod : Spec.Module} {Ext : Name → Prop}
    (covered : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr → Ext f)
    (typedNonLeaf : TypedNonLeaf mod Ext)
    {q : Spec.Request .bits32} (wf : q.wellFormed mod) {h : Spec.Heap .bits32} {w : Nat} {c : Content}
    (ok : (leafPrimitives scalarTable).meaning q h w = .ok (build h c).2 (build h c).1 w) :
    ∀ o, c ≠ .leaf o := by
  obtain ⟨_, d, found, ext, _, hRes, _, _, _⟩ := wf
  obtain ⟨_, _, ⟨args, tableValue, _, tableEq, _, typed, _, heapEq, _, _⟩⟩ := leafMeaning_ok ok
  have hHas : ((ImpureType.ofExpr? d.type).any (hasType tableValue)) = true := by
    rw [hRes, Option.any_some, ← matchesType_build_eq_hasType h]
    exact typed
  have hNotLeaf : ∀ o, tableValue ≠ .leaf o :=
    typedNonLeaf q.name (covered q.name d found q.attr ext) d found args tableValue tableEq hHas
  intro o hEq
  subst c
  have sizeEq := congrArg Array.size heapEq
  cases tableValue with
  | erased => simp [build, Spec.alloc] at sizeEq
  | scalar _ => simp [build, Spec.alloc] at sizeEq
  | tagged _ _ => simp [build, Spec.alloc] at sizeEq
  | leaf other => exact (hNotLeaf other rfl).elim

/-- `OracleRel` for `scalarExternalTarget mod` under `TypedNonLeaf` (covering `.tagged`-returning
`ByteArray.size`, `String.utf8ByteSize`, and `String.length` in addition to `UInt8` reads). -/
theorem typedNonLeaf_oracleRel {mod : Spec.Module} {Ext : Name → Prop} {tables : ClosureTables}
    (privateImports : PrivateScalarImports mod)
    (covered : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr → Ext f)
    (typedNonLeaf : TypedNonLeaf mod Ext)
    {src : Spec.ExternalOracle .bits32}
    (agrees : Interprets mod scalarPrimitives src) :
    OracleRel mod (MemRel true tables) src (scalarExternalTarget mod) := by
  intro q h mem am args w wf typed live rel vals
  have isPrivate : q.publicIO = false := privateScalarImports_request_private privateImports wf
  have srcEq : src q h w = (leafPrimitives scalarTable).meaning q h w := by
    calc
      src q h w = scalarPrimitives.meaning q h w := agrees q h w wf isPrivate
      _ = (leafPrimitives scalarTable).meaning q h w := scalarMeaning_eq_table q h w
  have io : (mod.metaOf q.name).publicIO = false := by
    obtain ⟨_, _, _, _, _, _, publicEq, _, _⟩ := wf
    rw [publicEq, isPrivate]
  have targetEq : scalarExternalTarget mod q.name args mem w =
      leafHost mod scalarTable q.name args mem w := by
    simp [scalarExternalTarget, withPublicHost, io]
  rcases leafHost_agrees (tables := tables) mod scalarTable w wf live rel.heap vals with
    ⟨reason, source, target⟩ | ⟨c, fine, source, target⟩
  · rw [srcEq, source, targetEq, target]
  · have contentNoLeaf := meaning_nonleaf_of_typedNonLeaf covered typedNonLeaf wf source
    rcases answer_related_memRel_of_noLeaf (tables := tables) rel w contentNoLeaf with
      ⟨witness, exhausted⟩ | ⟨x, nextMem, nextMap, answerEq, size, mapExt, nextRel, valueRel⟩
    · rw [srcEq, source]
      exact .inl ⟨witness, by rw [targetEq, target, exhausted]⟩
    · rw [srcEq, source]
      exact .inr ⟨x, nextMem, nextMap, none, by rw [targetEq, target, answerEq],
        size, mapExt, nextRel, valueRel, by simp [isPrivate]⟩

/-- `ExternalCallCursorGrow` for `scalarExternalTarget mod` under `TypedNonLeaf`:
every admitted call preserves `MemoryState` identically (zero heap growth). -/
theorem typedNonLeaf_cursorGrow {mod : Spec.Module} {Ext : Name → Prop}
    (typedNonLeaf : TypedNonLeaf mod Ext) :
    ExternalCallCursorGrow Ext (hostedServices.externals (scalarExternalTarget mod)) := by
  intro req rt resp member called
  cases panic : req.isPanicCore with
  | true =>
    simp only [hostedServices, panic, ↓reduceIte] at called
    split at called
    · obtain ⟨mid, inc, next⟩ := bind_ok called
      obtain ⟨⟨last, blocks⟩, release, done⟩ := bind_ok next
      cases done
      rename_i _ _ ptr _
      have mapped := releaseOnce_state (mid, mid.released) ptr true #[]
      rw [release] at mapped
      have dec := decrementReferenceOnce_cursor (state := mid) (state' := last) mapped.symm
      exact (dec.trans (incrementReference_cursor_eq inc)).symm.le
    · cases called
  | false =>
    simp only [hostedServices, panic, ExternalOracleReply] at called
    cases reply : scalarExternalTarget mod req.name
        (req.args.map ConcreteValue.ofLaneValue) rt.heap rt.world with
    | ok value after world event? =>
      rw [reply] at called
      cases called
      have hMemEq : after = rt.heap := by
        unfold scalarExternalTarget withPublicHost at reply
        cases hPub : (mod.metaOf req.name).publicIO with
        | true => simp [hPub] at reply
        | false =>
          simp only [hPub, leafHost] at reply
          cases found : mod.program.findDecl? req.name with
          | none => simp [found] at reply
          | some d =>
            simp only [found] at reply
            by_cases owned : allLentAt d.params (req.args.map ConcreteValue.ofLaneValue) &&
                (mod.metaOf req.name).resultMode == .owned
            · simp only [owned, ↓reduceIte] at reply
              cases hCont : contentsAt rt.heap d.params (req.args.map ConcreteValue.ofLaneValue) with
              | none => simp [hCont] at reply
              | some values =>
                cases hTab : scalarTable req.name values with
                | none => simp [hCont, hTab] at reply
                | some content =>
                  simp only [hCont, hTab, Option.bind_some] at reply
                  by_cases acc : answerable content &&
                      ((ImpureType.ofExpr? d.type).any (hasType content))
                  · simp only [acc, ↓reduceIte] at reply
                    have hHas : ((ImpureType.ofExpr? d.type).any (hasType content)) = true :=
                      (Bool.and_eq_true _ _ ▸ acc).2
                    exact answer_memory_eq_of_noLeaf
                      (typedNonLeaf req.name member d found values content hTab hHas) reply
                  · simp [acc] at reply
            · simp [owned] at reply
      rw [hMemEq]
    | refuse _ => rw [reply] at called; cases called
    | panic _ => rw [reply] at called; cases called
    | exhausted _ => rw [reply] at called; cases called

private theorem noGround_of_empty_hosted' {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (empty : art.artifact.symbolic.initializers = #[]) :
    ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program,
      (mod.metaOf n).initClass ≠ .simpleGround := by
  have noCaches : Fir.Wasm.cachedDeclarationNames mod.program = #[] := by
    rw [← hostedArtifact_initializers_eq art.compiled, empty]
  intro n mem
  rw [noCaches] at mem
  simp at mem

private theorem hostedMeetsContract_regular_or_ground_live_typed {Ext : Name → Prop}
    {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : art.artifact.symbolic.initializers = #[])
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (covered : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr → Ext f)
    (typedNonLeaf : TypedNonLeaf mod Ext)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src) :
    MeetsContract (hostedModelIn (.lists FirTalos.Concrete.CallGuard.strict) hostedServices)
      art src (canonicalLiveTarget mod (ClosureTables.ofModule art.artifact.symbolic) (scalarExternalTarget mod)) := by
  have hRel := canonicalLive_oracleRel (typedNonLeaf_oracleRel
    (tables := ClosureTables.ofModule art.artifact.symbolic) privateImports covered typedNonLeaf agrees)
  rcases kind with regular | ground
  · exact compiled_meetsContract_of_protocol art src _ accepted
      (noGround_of_empty_hosted' art empty) admissible hRel (.inl regular)
  · obtain ⟨d, body, t, found, code, repr⟩ := compiled_code_entry art accepted
    have nullary : d.params = #[] := by
      cases emptyParams : d.params.isEmpty with
      | true => simpa using emptyParams
      | false =>
        have reg := regular_of_nonempty_params accepted found emptyParams
        rw [ground] at reg
        cases reg
    exact compiled_meetsContract_of_simpleGround art src _ accepted
      (noGround_of_empty_hosted' art empty) admissible hRel found nullary ground code repr

set_option maxHeartbeats 1200000 in
/-- End-to-end 3-clause `MeetsContract binaryModel` for regular and simple-ground entries
whose external placement is proved over `liveTarget` under `TypedNonLeaf` (allowing
`.tagged`-returning `ByteArray.size`, `String.utf8ByteSize`, and `String.length` alongside
unconditionally non-leaf `UInt8` reads). -/
theorem binaryMeetsContract_regular_or_ground_live_typed {Ext : Name → Prop}
    {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (regExtern : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr →
      (mod.metaOf f).initClass = .regular)
    (covered : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr → Ext f)
    (typedNonLeaf : TypedNonLeaf mod Ext)
    (imports : ExternalImports Ext artifact.artifact.source)
    (noPanic : ¬ Ext ResidentPanicReport.panicFunction.name)
    (fresh : ∀ name, Ext name → ∀ f ∈ artifact.artifact.source.functions,
      name ≠ BinaryNames.reference artifact.artifact.source f.name)
    (placed : MixedPlacement Ext entries artifact.artifact h.artifact
      (canonicalLiveTarget mod (ClosureTables.ofModule h.artifact.symbolic) (scalarExternalTarget mod)))
    (handled : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      TypedScalarHandled mod src entry input)
    (transfer : ScalarWitnessTransfer artifact src) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  let tgt := canonicalLiveTarget mod (ClosureTables.ofModule h.artifact.symbolic) (scalarExternalTarget mod)
  have calls : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      ClosedSource.PrivatePureScalarCallsFrom mod (Spec.stickyRcPolicy .bits32) src entry input :=
    fun input legal => (handled input legal).callsFrom privateImports agrees accepted regExtern
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨c, ρ, layout, external, runtime⟩ :=
    placed.resolve compiled empty imports noPanic fresh
  obtain ⟨link, _, _⟩ := EntryLink.compiled compiled h empty
  have hosted : MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices) h src tgt :=
    hostedMeetsContract_regular_or_ground_live_typed h accepted link.empty kind privateImports
      covered typedNonLeaf admissible agrees
  have suppKeys : SupportedExternalKeys Ext artifact.artifact.source := by
    intro i mem
    rcases imports i mem with ⟨op, eq, _⟩ | supported
    · exact .inl ⟨op, eq⟩
    · exact .inr supported
  refine ⟨binaryArtifactRefines_of_pinned (tgt := tgt) artifact h accepted empty layout ?_ ?_ hosted.1,
    external_headroom_via (tgt := tgt) (scalarExternalTarget mod) artifact h accepted empty
      suppKeys admissible
      (canonicalLive_oracleRel (typedNonLeaf_oracleRel privateImports covered typedNonLeaf agrees))
      (canonicalLive_frugal (privateScalarLeaf_frugal privateImports agrees))
      (canonicalLive_cursorGrow (typedNonLeaf_cursorGrow typedNonLeaf))
      layout kind ?_ transfer ?_,
    binaryModel_validCutIsReal artifact src (scalarExternalTarget mod)⟩
  · intro same tables hosts resolved rows decoded d input init _ _
    exact (external.operations compiled imports runtime same tables resolved d init).1
  · intro input legal u run
    exact ClosedSource.outcome_privateScalar (accepted_start accepted).2 privateImports
      (calls input legal) run
  · intro input legal
    exact ClosedSource.noDefinedFailAtTime (accepted_start accepted).2 legal.trace privateImports
      (calls input legal)
  · intro same tables hosts resolved rows decoded d input init _ _
    exact (external.operations compiled imports runtime same tables resolved d init).2

private theorem admits_string' {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (hAdm : Spec.ArgType.admits h v .string = true) :
    ∃ l c s, v = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .string s := by
  cases v with
  | object r =>
    cases r with
    | tagged _ _ => cases hAdm
    | heap l =>
      simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm
      cases hCell : h[l]? with
      | none => rw [hCell] at hAdm; cases hAdm
      | some c =>
        rw [hCell] at hAdm
        cases hObj : c.object with
        | string s => exact ⟨l, c, s, rfl, hCell, hObj⟩
        | _ => simp [hObj] at hAdm
  | scalar _ | erased => cases hAdm

private theorem live_heap_cell' {h : Spec.Heap .bits32} {args : Array (Spec.Value .bits32)}
    {l : Spec.Location} (hLive : LiveArgs h args)
    (hMem : Spec.Value.object (.heap l) ∈ args) :
    ∃ c, h[l]? = some c ∧ c.live = true :=
  hLive l (.root hMem rfl)

/-- On `d4ee54c35`, `q.typed h = true` supplies the live `String` for `String.utf8ByteSize`;
when `s.utf8ByteSize ≤ maxTaggedPayload`, `scalarPrimitives.meaning` returns the tagged size. -/
theorem stringUtf8ByteSize_typed_meaning {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {w : Nat}
    (hName : q.name = ``String.utf8ByteSize)
    (hPriv : q.publicIO = false)
    (hMode : q.resultMode = .owned)
    (hRes : q.result = .tagged)
    (hParams : ∃ p0, q.params = #[p0] ∧ p0.borrow = true)
    (hTyped : q.typed h = true)
    (hLive : LiveArgs h q.args) :
    ∃ (l : Spec.Location) (c : Spec.HeapCell .bits32) (s : String),
      q.args = #[.object (.heap l)] ∧ h[l]? = some c ∧ c.live = true ∧ c.object = .string s ∧
      ∀ (hBound : s.utf8ByteSize ≤ WordSize.bits32.maxTaggedPayload),
        scalarPrimitives.meaning q h w = .ok (.object (.tagged s.utf8ByteSize hBound)) h w none := by
  unfold Spec.Request.typed at hTyped
  rw [hName, hPriv] at hTyped
  simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes] at hTyped
  obtain ⟨⟨hLen, hAll⟩, _⟩ := hTyped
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
  have hAdm0 : Spec.ArgType.admits h v0 .string = true := by
    change ([Spec.ArgType.string].zip [v0]).all (fun (t, v) => t.admits h v) = true at hAll
    simpa using hAll
  obtain ⟨l, c, s, rfl, hCell, hObj⟩ := admits_string' hAdm0
  obtain ⟨c', hCell', hCLive⟩ := live_heap_cell' (l := l) hLive (by simp)
  rw [hCell] at hCell'; cases hCell'
  obtain ⟨p0, hPs, hB0⟩ := hParams
  refine ⟨l, c, s, hArgs, hCell, hCLive, hObj, fun hBound => ?_⟩
  change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
  unfold leafMeaning
  have hLent : allLent q.params q.args = true := by
    simp [allLent, hPs, hArgs, hB0, Spec.Value.loc?]
  have hCont : contents h q.args = some [.leaf (.string s)] := by
    simp [contents, hArgs, content, hCell, hCLive, hObj, isLeaf]
  have hTab : (leafTable q.name).bind (fun f => f [.leaf (.string s)]) =
      some (.tagged s.utf8ByteSize hBound) := by
    rw [hName]
    change some (if h : s.utf8ByteSize ≤ WordSize.bits32.maxTaggedPayload then
        Content.tagged s.utf8ByteSize h else Content.leaf (Spec.HeapObject.natural s.utf8ByteSize)) = _
    rw [dite_eq_left hBound]
  simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType]; rfl

/-- On `d4ee54c35`, `q.typed h = true` supplies the live `String` for `String.length`;
when `s.length ≤ maxTaggedPayload`, `scalarPrimitives.meaning` returns the tagged length. -/
theorem stringLength_typed_meaning {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {w : Nat}
    (hName : q.name = ``String.length)
    (hPriv : q.publicIO = false)
    (hMode : q.resultMode = .owned)
    (hRes : q.result = .tagged)
    (hParams : ∃ p0, q.params = #[p0] ∧ p0.borrow = true)
    (hTyped : q.typed h = true)
    (hLive : LiveArgs h q.args) :
    ∃ (l : Spec.Location) (c : Spec.HeapCell .bits32) (s : String),
      q.args = #[.object (.heap l)] ∧ h[l]? = some c ∧ c.live = true ∧ c.object = .string s ∧
      ∀ (hBound : s.length ≤ WordSize.bits32.maxTaggedPayload),
        scalarPrimitives.meaning q h w = .ok (.object (.tagged s.length hBound)) h w none := by
  unfold Spec.Request.typed at hTyped
  rw [hName, hPriv] at hTyped
  simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes] at hTyped
  obtain ⟨⟨hLen, hAll⟩, _⟩ := hTyped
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
  have hAdm0 : Spec.ArgType.admits h v0 .string = true := by
    change ([Spec.ArgType.string].zip [v0]).all (fun (t, v) => t.admits h v) = true at hAll
    simpa using hAll
  obtain ⟨l, c, s, rfl, hCell, hObj⟩ := admits_string' hAdm0
  obtain ⟨c', hCell', hCLive⟩ := live_heap_cell' (l := l) hLive (by simp)
  rw [hCell] at hCell'; cases hCell'
  obtain ⟨p0, hPs, hB0⟩ := hParams
  refine ⟨l, c, s, hArgs, hCell, hCLive, hObj, fun hBound => ?_⟩
  change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
  unfold leafMeaning
  have hLent : allLent q.params q.args = true := by
    simp [allLent, hPs, hArgs, hB0, Spec.Value.loc?]
  have hCont : contents h q.args = some [.leaf (.string s)] := by
    simp [contents, hArgs, content, hCell, hCLive, hObj, isLeaf]
  have hTab : (leafTable q.name).bind (fun f => f [.leaf (.string s)]) =
      some (.tagged s.length hBound) := by
    rw [hName]
    change some (if h : s.length ≤ WordSize.bits32.maxTaggedPayload then
        Content.tagged s.length h else Content.leaf (Spec.HeapObject.natural s.length)) = _
    rw [dite_eq_left hBound]
  simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType]; rfl

/-! ## Section 2: Multi-helper `Rooted` placement across `ResidentLinker` -/

/-- Step-level multi-helper installation: either probe slots for `n` are untouched,
or the step installs the main helper `f` together with every dependency `d ∈ Deps n`
as `Rooted` helpers in `out.functions`, rewriting probe slots for `n` to `f.name`. -/
def MultiInstalls (F : Name → Function → Prop) (Deps : Name → List Function)
    (n : Name) (s : ResidentLinker.Step) : Prop :=
  ∀ m out, applyStep false s m = .ok out →
    Slots n n m.functions out.functions ∨
    ∃ f, F n f ∧ Rooted out.functions f ∧
      (∀ d ∈ Deps n, Rooted out.functions d) ∧
      Slots n f.name m.functions out.functions

/-- Multi-helper external code stage: records both the main helper `f` and `Rooted`
evidence for every dependency `d ∈ Deps n`. -/
def MultiDeclStage (F : Name → Function → Prop) (Deps : Name → List Function)
    (Ext : Name → Prop) (a : Array Function) (c : Code) : Prop :=
  ∀ n, Ext n →
    c (.declaration n) = [.call (.declaration n)] ∨
    ∃ f, F n f ∧ Rooted a f ∧ (∀ d ∈ Deps n, Rooted a d) ∧
      c (.declaration n) = [.call (.declaration f.name)]

private theorem MultiDeclStage.unchanged {F : Name → Function → Prop}
    {Deps : Name → List Function} {Ext : Name → Prop}
    {a : Array Function} {c : Code}
    (same : ∀ n, c (.declaration n) = [.call (.declaration n)]) :
    MultiDeclStage F Deps Ext a c := fun n _ => .inl (same n)

private theorem MultiDeclStage.trans {F : Name → Function → Prop}
    {Deps : Name → List Function} {Ext : Name → Prop}
    {G : Maker} {D : RuntimeOp → Prop} {k : Nat}
    {a b : Array Function} {c d : Code}
    (one : MultiDeclStage F Deps Ext a c) (two : MultiDeclStage F Deps Ext b d)
    (next : Stage G D k a b d) : MultiDeclStage F Deps Ext b (andThen c d) := by
  intro n ext
  rcases one n ext with same | ⟨f, made, root, deps, call⟩
  · rw [andThen, same, FirTalos.Linker.subst_single, substOne]
    exact two n ext
  · refine .inr ⟨f, made, next.roots _ root, fun dep hDep => next.roots _ (deps dep hDep), ?_⟩
    obtain ⟨g, mem, eq⟩ := root.here
    rw [andThen, call, FirTalos.Linker.subst_single, substOne, ← eq.name, next.calls g mem]

private theorem helper_slots_multi {n : Name} {a b : Array Function}
    (helper : isHelper n = true) (track : Track (fun _ => False) a b) : Slots n n a b := by
  intro i f at_
  obtain ⟨g, there, link⟩ := track i f at_
  refine ⟨g, there, fun cells => ⟨(link.cells cells).cells, ?_⟩⟩
  intro j l block
  exact (link.cells cells).stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨helper, trivial⟩)

private theorem multi_steps_slots {F : Name → Function → Prop} {Deps : Name → List Function}
    {n : Name} (steps : List ResidentLinker.Step)
    (all : ∀ s ∈ steps, isTailCallStep s = false ∧ MultiInstalls F Deps n s)
    {m out : Fir.Wasm.Module} (ok : applySteps false steps m = .ok out) :
    Slots n n m.functions out.functions ∨
      ∃ f, F n f ∧ Rooted out.functions f ∧ (∀ d ∈ Deps n, Rooted out.functions d) ∧
        Slots n f.name m.functions out.functions := by
  induction steps generalizing m with
  | nil =>
    rw [applySteps] at ok
    cases ok
    exact .inl (.refl _ _)
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := bind_ok ok
    have more := fun t mem => all t (List.mem_cons_of_mem s mem)
    rcases (all s (by simp)).2 m a first with same | ⟨f, made, root, deps, slots⟩
    · rcases ih more rest with names | ⟨f, made, root, deps, slots⟩
      · exact .inl (same.trans names)
      · exact .inr ⟨f, made, root, deps, same.trans slots⟩
    · have track := steps_track (W := fun _ => False) xs
        (fun t mem => ⟨(more t mem).1, fun _ h => h.elim⟩) a out rest
      exact .inr ⟨f, made, root.next track.stay track.names,
        fun d hd => (deps d hd).next track.stay track.names,
        slots.trans (helper_slots_multi root.helper track)⟩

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
    {f : Function} (root : Rooted p.functions f) :
    Rooted out.functions f := by
  refine ⟨?_, root.settled, ?_, root.helper, root.real⟩
  · exact plan_new r (fs := [f])
      (fun k mem => by rw [List.mem_singleton.mp mem]; exact root.here)
      (fun k mem => by rw [List.mem_singleton.mp mem]; exact ⟨root.real, root.helper⟩)
      f (by simp)
  · have hCalls : Calls (fun nm => isHelper nm = true ∧ ∃ g ∈ p.functions, g.name = nm) f.body :=
      Calls.and f.body root.settled.calls root.calls
    exact hCalls.imp (fun nm ⟨hH, hIn⟩ => plan_probed_helper r light hH hIn) _

private theorem multi_decl_plan {F : Name → Function → Prop} {Deps : Name → List Function}
    {Ext : Name → Prop} {xs : Array ResidentLinker.Step} {m out p : Fir.Wasm.Module}
    {plan : RewritePlan} (r : PlanResult xs m out p plan)
    (all : ∀ s ∈ xs, isTailCallStep s = false ∧ ∀ n, Ext n → MultiInstalls F Deps n s) :
    MultiDeclStage F Deps Ext out.functions (planCode plan) := by
  have light : ∀ s ∈ xs, isTailCallStep s = false := fun s mem => (all s mem).1
  intro n ext
  rcases r.code (.declaration n) with same | ⟨i, _, target, block⟩
  · exact .inl same
  have slots := multi_steps_slots (F := F) (Deps := Deps) (n := n) xs.toList
    (fun s mem => let h := all s (by simpa using mem); ⟨h.1, h.2 n ext⟩) r.steps
  have get : ∀ t, Slots n t (probeModule m).functions p.functions →
      planCode plan (.declaration n) = [.call (.declaration t)] := by
    intro t rows
    let probe : Function := { name := rewriteProbeName, params := #[], results := #[], locals := #[]
                              body := (planTargets m).toList.zipIdx.map fun (t, i) =>
                                Instruction.block (rewriteProbeLabel i) [.call t] }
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
    exact (Instruction.block.inj (Option.some.inj block)).2.symm
  rcases slots with same | ⟨f, made, root, deps, slots⟩
  · exact .inl (get _ same)
  · exact .inr ⟨f, made, plan_rooted_of_probe r light root,
      fun d hd => plan_rooted_of_probe r light (deps d hd), get _ slots⟩

private theorem numericAvailable_has_internal {m out : Fir.Wasm.Module}
    (ok : applyStep false .numericAvailable m = .ok out) :
    ∀ f ∈ ResidentNumeric.internalFunctions, f ∈ out.functions := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := CompiledAbi.mapError_ok ok
  have : Post (fun out => ∀ f ∈ ResidentNumeric.internalFunctions, f ∈ out.functions)
      (ResidentNumeric.internalizeAvailable m false) := by
    unfold ResidentNumeric.internalizeAvailable
    simp only [Bool.false_eq_true, ite_false]
    repeat' with_reducible first
      | refine Post.pure ?_
      | refine Post.ite (fun _ => ?_) (fun _ => ?_) | exact Post.throwBind
      | refine Post.keep fun _ _ => ?_ | dsimp only
    exact fun f hf => Array.mem_append_left _ (Array.mem_append_right _ hf)
  exact this _ ok'

private theorem numericAvailable_rooted_makeNatural {m out : Fir.Wasm.Module}
    (ok : applyStep false .numericAvailable m = .ok out) :
    Rooted out.functions ResidentNumeric.makeNaturalFunction := by
  have hInt := numericAvailable_has_internal ok
  have hMk : ResidentNumeric.makeNaturalFunction ∈ out.functions :=
    hInt _ (by simp [ResidentNumeric.internalFunctions])
  have hAlloc : ResidentNumeric.allocateOneLimbFunction ∈ out.functions :=
    hInt _ (by simp [ResidentNumeric.internalFunctions])
  have hInv := numericMakeNatural_invariants
  refine ⟨⟨_, hMk, .refl _⟩, hInv.settled, ?_, hInv.helper, hInv.real⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun nm hNm => ?_)
  have hList : declCalls ResidentNumeric.makeNaturalFunction.body =
      [ResidentNumeric.allocateOneLimbName, ResidentNumeric.allocateOneLimbName] := rfl
  rw [hList] at hNm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hNm
  rcases hNm with rfl | rfl <;> exact ⟨ResidentNumeric.allocateOneLimbFunction, hAlloc, rfl⟩

private theorem steps_rooted_makeNatural (steps : List ResidentLinker.Step)
    (light : ∀ s ∈ steps, isTailCallStep s = false)
    (hMem : .numericAvailable ∈ steps)
    {m out : Fir.Wasm.Module} (ok : applySteps false steps m = .ok out) :
    Rooted out.functions ResidentNumeric.makeNaturalFunction := by
  induction steps generalizing m with
  | nil => cases hMem
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := bind_ok ok
    have more := fun t mem => light t (List.mem_cons_of_mem s mem)
    rcases List.mem_cons.mp hMem with rfl | hTail
    · have hRoot := numericAvailable_rooted_makeNatural first
      have track := steps_track (W := fun _ => False) xs
        (fun t mem => ⟨more t mem, fun _ h => h.elim⟩) a out rest
      exact hRoot.next track.stay track.names
    · exact ih more hTail rest

private theorem plan_rooted_makeNatural {xs : Array ResidentLinker.Step}
    {m out p : Fir.Wasm.Module} {plan : RewritePlan}
    (r : PlanResult xs m out p plan)
    (light : ∀ s ∈ xs, isTailCallStep s = false)
    (hMem : .numericAvailable ∈ xs.toList) :
    Rooted out.functions ResidentNumeric.makeNaturalFunction :=
  plan_rooted_of_probe r light
    (steps_rooted_makeNatural xs.toList (fun s mem => light s (by simpa using mem)) hMem r.steps)

private structure MultiJoint (G : Maker) (D : RuntimeOp → Prop)
    (F : Name → Function → Prop) (Deps : Name → List Function)
    (Ext : Name → Prop) (k : Nat) (a b : Array Function) (c : Code) : Prop where
  runtime : Stage G D k a b c
  decl : MultiDeclStage F Deps Ext b c

private theorem MultiJoint.trans {G : Maker} {D : RuntimeOp → Prop}
    {F : Name → Function → Prop} {Deps : Name → List Function} {Ext : Name → Prop} {k : Nat}
    {a b z : Array Function} {c d : Code}
    (x : MultiJoint G D F Deps Ext k a b c) (y : MultiJoint G D F Deps Ext k b z d) :
    MultiJoint G D F Deps Ext k a z (andThen c d) :=
  ⟨x.runtime.trans y.runtime, x.decl.trans y.decl y.runtime⟩

private def MultiBatchStep (I : List ResidentLinker.Step → Fir.Wasm.Module → Prop)
    (G : Maker) (D : RuntimeOp → Prop) (F : Name → Function → Prop)
    (Deps : Name → List Function) (Ext : Name → Prop) (s : ResidentLinker.Step) : Prop :=
  isTailCallStep s = false ∧ KnownUnder I G D s ∧ ∀ n, Ext n → MultiInstalls F Deps n s

private theorem multi_planned_joint {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    {G : Maker} {D : RuntimeOp → Prop} {F : Name → Function → Prop}
    {Deps : Name → List Function} {Ext : Name → Prop}
    (inv : PlanInvariant I) (own : Caches G D) (k : Nat) (steps : List ResidentLinker.Step)
    (all : ∀ s ∈ steps, s ≠ .cacheSets → isTailCallStep s = false → MultiBatchStep I G D F Deps Ext s)
    (pending : Array ResidentLinker.Step)
    (known : ∀ s ∈ pending, MultiBatchStep I G D F Deps Ext s)
    {m out : Fir.Wasm.Module} (ready : I (pending.toList ++ steps) m)
    (ok : applyStepsPlanned k steps pending m = .ok out) :
    ∃ c, MultiJoint G D F Deps Ext k m.functions out.functions c ∧
      (.numericAvailable ∈ pending.toList ++ steps →
        Rooted out.functions ResidentNumeric.makeNaturalFunction) := by
  have batch : ∀ {rest : List ResidentLinker.Step} {xs : Array ResidentLinker.Step}
      {a b : Fir.Wasm.Module}, (∀ s ∈ xs, MultiBatchStep I G D F Deps Ext s) →
      I (xs.toList ++ rest) a → applyPersistentPlan xs a = .ok b →
      ∃ c, MultiJoint G D F Deps Ext k a.functions b.functions c ∧
        (.numericAvailable ∈ xs.toList →
          Rooted b.functions ResidentNumeric.makeNaturalFunction) := by
    intro rest xs a b known ready ok
    rcases persistentPlan xs a b ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
    · refine ⟨keep, ⟨.refl _ _, .unchanged (fun _ => rfl)⟩, fun hMem => ?_⟩
      have hNil : xs.toList = [] := by
        have := Array.isEmpty_iff.mp hEmpty; subst this; rfl
      rw [hNil] at hMem; cases hMem
    · refine ⟨planCode plan,
        ⟨plan_stage_of inv rest (fun s mem => let h := known s mem; ⟨h.1, h.2.1 h.1⟩) ready r k,
         multi_decl_plan r (fun s mem => let h := known s mem; ⟨h.1, h.2.2⟩)⟩,
        fun hMem => plan_rooted_makeNatural r (fun s mem => (known s mem).1) hMem⟩
  induction steps generalizing pending m out with
  | nil =>
    rw [applyStepsPlanned] at ok
    obtain ⟨c, j, hMk⟩ := batch known ready ok
    exact ⟨c, j, fun hMem => hMk (by simpa using hMem)⟩
  | cons s xs ih =>
    have rest := ih fun t mem => all t (List.mem_cons_of_mem s mem)
    have left := fun a first => inv.plan (xs := pending) (out := a)
      (fun t mem => (known t mem).1) ready first
    rw [applyStepsPlanned] at ok
    split at ok
    · next hTail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨c, one, hMk1⟩ := batch known ready first
      obtain ⟨d, two, hMk2⟩ := rest #[] (by simp) (inv.tails k hTail (left a first)) run
      refine ⟨_, (one.trans ⟨tails_stage k a, .unchanged (fun _ => rfl)⟩).trans two, fun hMem => ?_⟩
      simp only [List.mem_append, List.mem_cons] at hMem
      rcases hMem with hPend | rfl | hXs
      · exact two.runtime.roots _ ((tails_stage (G := G) (D := D) k a).roots _ (hMk1 hPend))
      · simp [isTailCallStep] at hTail
      · exact hMk2 (by simpa using hXs)
    next plain =>
    split at ok
    · next materialized =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      obtain ⟨c, one, hMk1⟩ := batch known ready first
      have cache : s = .cacheSets := by
        cases s <;> first | rfl |
          (simp only [requiresMaterializedBodies, Bool.false_eq_true] at materialized; done) |
          (simp only [isTailCallStep, not_true_eq_false] at plain)
      subst cache
      obtain ⟨d, two, decl, _⟩ := cache_stage_marked (own.at a) second k
      obtain ⟨e, three, hMk3⟩ := rest #[] (by simp) (inv.step rfl (left a first) second) run
      refine ⟨_, (one.trans ⟨two, .unchanged decl⟩).trans three, fun hMem => ?_⟩
      simp only [List.mem_append, List.mem_cons] at hMem
      rcases hMem with hPend | hEq | hXs
      · exact three.runtime.roots _ (two.roots _ (hMk1 hPend))
      · cases hEq
      · exact hMk3 (by simpa using hXs)
    · rename_i light
      have hPush : (pending.push s).toList ++ xs = pending.toList ++ s :: xs := by
        simp [List.append_assoc]
      obtain ⟨c, stage, hMk⟩ := rest (pending.push s) (fun t mem => by
        rcases Array.mem_push.mp mem with mem | rfl
        · exact known t mem
        · exact all t (by simp) (by rintro rfl; exact light rfl) (by simpa using plain))
        (hPush.symm ▸ ready) ok
      exact ⟨c, stage, fun hMem => hMk (hPush.symm ▸ hMem)⟩

private theorem same_of_moved_still {ρ : Nat → Nat} {f g : Function}
    (moved : Moved ρ f g) (still : Still f.body) : Same f g :=
  ⟨moved.name, moved.params, moved.results, moved.locals, moved.body.trans (still ρ)⟩

private theorem multi_link_joint_policy {F : Name → Function → Prop}
    {Deps : Name → List Function} {Ext : Name → Prop}
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {source out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (plain : policy.validateEachStep = false)
    (order : AllocatorOrder policy)
    (hasNumeric : .numericAvailable ∈ policy.steps.toList)
    (declFree : ∀ n f, Ext n → F n f → Free f.name)
    (depsInv : ∀ n, Ext n → ∀ dep ∈ Deps n, ReadHelperInvariants dep)
    (multi : ∀ s ∈ policy.steps.toList, s ≠ .cacheSets → isTailCallStep s = false →
      ∀ n, Ext n → MultiInstalls F Deps n s)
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
      (∀ n, Ext n →
        c (.declaration n) = [.call (.declaration n)] ∨
        ∃ f, F n f ∧ c (.declaration n) = [.call (.declaration f.name)] ∧
          ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Moved ρ f g) ∧
          Kept out.functions (Deps n)) ∧
      Kept out.functions [ResidentNumeric.makeNaturalFunction] := by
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
  have hCaches : Caches G D := fun op h set => by
    rw [notCache op h] at set; cases set
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, first, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨l, linked, ok⟩ := bind_ok ok
  obtain ⟨r, last, ok⟩ := bind_ok ok
  cases ok
  have linked : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l := by
    revert linked
    cases ResidentLinker.linkModule { policy with
        publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p with
    | error => intro h; cases h
    | ok => intro h; cases h; rfl
  obtain ⟨s, x, front, steps, ending⟩ := linkModule_runs (by exact plain) linked
  obtain ⟨c, joint, hMkRoot⟩ := multi_planned_joint (allocReady_invariant source) hCaches
    s.functions.size policy.steps.toList
    (fun t mem nc light => ⟨light, core t nc, multi t mem nc light⟩)
    #[] (by simp) (allocReady_start order.before first front) steps
  have hMkX : Rooted x.functions ResidentNumeric.makeNaturalFunction := hMkRoot (by simpa using hasNumeric)
  obtain ⟨ρ, moves, _⟩ := FirTalos.Linker.last_places ending
  have shape := shape_moves joint.runtime.keeps moves
  have back : ∀ {n : Name}, Free n → (∃ g ∈ out.functions, g.name = n) →
      ∃ g ∈ l.functions, g.name = n := by
    intro n free ⟨g, memG, same⟩
    obtain ⟨h, memH, eq⟩ := reserveRange_names last memG
    rcases installBounds_names memH with bad | ⟨k, memK, eq'⟩
    · exact absurd ((same.symm.trans eq.symm).trans bad) free.2.1
    · exact ⟨k, memK, eq'.trans (eq.trans same)⟩
  have forth : ∀ {g : Function}, Free g.name → g ∈ l.functions → g ∈ out.functions :=
    fun free mem => reserveRange_keeps last (installBounds_keeps _ _ mem free) free.1
  have image : ∀ {f : Function}, Free f.name → Rooted x.functions f →
      (∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Moved ρ f g := by
    intro f free rooted there
    obtain ⟨g, mem, same⟩ := rooted.here
    obtain ⟨h, memH, eq⟩ := back free there
    have at_ := moves g mem ⟨h, memH, eq.trans same.name.symm⟩
    exact ⟨_, forth (by show Free g.name; rw [same.name]; exact free) at_,
      same.name, same.params, same.results, same.locals, by dsimp only; rw [same.body]⟩
  have keptOfRoot : ∀ {f : Function}, ReadHelperInvariants f → Rooted x.functions f →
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
  refine ⟨p, s, c, ρ, first, front, fun f mem free => ⟨(shape f mem free.1).1, fun there => ?_⟩,
    non, alloc, fun n inside => ?_, fun f hMem there => ?_⟩
  · obtain ⟨g, at_, placed⟩ := (shape f mem free.1).2 (back free there)
    exact ⟨g, forth (placed.name ▸ free) at_, placed⟩
  · rcases joint.decl n inside with same | ⟨f, made, rooted, deps, call⟩
    · exact .inl same
    · exact .inr ⟨f, made, call, image (declFree _ _ inside made) rooted,
        fun dep hDep there => keptOfRoot (depsInv n inside dep hDep) (deps dep hDep) there⟩
  · rw [List.mem_singleton.mp hMem] at there ⊢
    exact keptOfRoot numericMakeNatural_invariants hMkX there

/-! ## Section 3: Unified 7-external zero-position `String`/`ByteArray` read placement & contract -/

/-- The seven zero-position non-allocating `String` and `ByteArray` read externals. -/
def ZeroPosReadDecl (n : Name) : Prop :=
  n = ``ByteArray.size ∨ n = ``ByteArray.uget ∨
  n = ``String.compare ∨ n = ``String.decEq ∨ n = ``String.decidableLT ∨
  n = ``String.utf8ByteSize ∨ n = ``String.length

/-- The main resident helper emitted for each of the seven zero-position read externals. -/
def ZeroPosReadHelper (n : Name) (f : Fir.Wasm.Function) : Prop :=
  (n = ``ByteArray.size ∧ f = byteArraySizeTrusted) ∨
  (n = ``ByteArray.uget ∧ f = byteArrayUgetTrusted) ∨
  (n = ``String.compare ∧ f = ResidentString.stringCompareFunction) ∨
  (n = ``String.decEq ∧ f = ResidentString.stringDecEqFunction) ∨
  (n = ``String.decidableLT ∧ f = ResidentString.stringDecidableLTFunction) ∨
  (n = ``String.utf8ByteSize ∧ f = ResidentString.utf8ByteSizeFunction) ∨
  (n = ``String.length ∧ f = ResidentString.publicLengthFunction)

/-- The `ResidentString` helper dependencies installed alongside `n` during `.stringOperations*`
(empty for the two zero-dependency trusted `ByteArray` reads). -/
def zeroPosReadStringDeps (n : Name) : List Fir.Wasm.Function :=
  if n == ``ByteArray.size || n == ``ByteArray.uget then []
  else stringReadHelpers n

private theorem checkPrerequisites_has_makeNatural {m : Fir.Wasm.Module}
    (ok : checkPrerequisites m = .ok ()) :
    ∃ g ∈ m.functions, g.name = ResidentNumeric.makeNaturalName := by
  have hFor : ∀ (xs : List Name),
      (ForIn.forIn xs PUnit.unit fun (name : Name) (_ : PUnit) =>
        (if (m.functions.any fun x => x.name == name) = true then
          pure (ForInStep.yield PUnit.unit)
         else do
          throw (ResidentString.LinkError.missingNumericHelper name)
          pure (ForInStep.yield PUnit.unit) :
          Except ResidentString.LinkError (ForInStep PUnit))) = .ok PUnit.unit →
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
  unfold checkPrerequisites at ok
  obtain ⟨u, hLoop, _⟩ := bind_ok ok
  cases u
  have hLoopL : (ForIn.forIn ResidentNumeric.helperNames.toList PUnit.unit fun (name : Name) (_ : PUnit) =>
      (if (m.functions.any fun x => x.name == name) = true then
        pure (ForInStep.yield PUnit.unit)
       else do
        throw (ResidentString.LinkError.missingNumericHelper name)
        pure (ForInStep.yield PUnit.unit) :
        Except ResidentString.LinkError (ForInStep PUnit))) = .ok PUnit.unit := by
    rwa [Array.forIn_toList]
  have hMem : ResidentNumeric.makeNaturalName ∈ ResidentNumeric.helperNames.toList := by decide +kernel
  have hAny := hFor ResidentNumeric.helperNames.toList hLoopL _ hMem
  obtain ⟨i, hLt, hEq⟩ := Array.any_eq_true.mp hAny
  exact ⟨m.functions[i], Array.getElem_mem hLt, eq_of_beq hEq⟩

private theorem Post.checkPrereq {mod : Fir.Wasm.Module}
    {f : Unit → Except ResidentString.LinkError Fir.Wasm.Module}
    {P : Fir.Wasm.Module → Prop}
    (next : (∃ g ∈ mod.functions, g.name = ResidentNumeric.makeNaturalName) → Post P (f ())) :
    Post P (checkPrerequisites mod >>= f) :=
  Post.bind (fun _ => ∃ g ∈ mod.functions, g.name = ResidentNumeric.makeNaturalName)
    (fun _ h => checkPrerequisites_has_makeNatural h) (fun u h => by cases u; exact next h)

private theorem string_selected_has_makeNatural {m out : Fir.Wasm.Module} {ds : Array Name}
    (ok : internalizeSelected m ds false = .ok out) :
    ∃ g ∈ out.functions, g.name = ResidentNumeric.makeNaturalName := by
  have hPost : Post (fun out => ∃ g ∈ out.functions, g.name = ResidentNumeric.makeNaturalName)
      (internalizeSelected m ds false) := by
    unfold internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    repeat' with_reducible first
      | refine Post.pure ?_
      | refine Post.ite (fun _ => ?_) (fun _ => ?_)
      | exact Post.throwBind
      | refine Post.checkPrereq fun hHas => ?_
      | refine Post.keep fun _ _ => ?_
      | dsimp only
    all_goals
      obtain ⟨g, hG, hNm⟩ := hHas
      refine ⟨rewriteFunction ds g,
        Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_map_of_mem hG)), ?_⟩
      simp [rewriteFunction, hNm]
  exact hPost out ok

private theorem string_step_has_makeNatural {s : ResidentLinker.Step}
    (hStep : s = .stringOperations ∨ s = .stringOperationsAvailable)
    {n : Name} (hDecl : StringReadDecl n)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots n n m.functions out.functions ∨
    (Has out.functions (stringReadHelpers n) ∧
     (∃ g ∈ out.functions, g.name = ResidentNumeric.makeNaturalName) ∧
     Slots n (ResidentString.externalName n) m.functions out.functions) := by
  rcases hStep with rfl | rfl
  · rcases stringRead_step_installs (.inl rfl) hDecl ok with hId | ⟨hHas, hSl⟩
    · exact .inl hId
    · unfold applyStep at ok; dsimp only at ok
      exact .inr ⟨hHas, string_selected_has_makeNatural (CompiledAbi.mapError_ok ok), hSl⟩
  · have okInst := ok
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentString.internalizeAvailable at ok'
    dsimp only at ok'
    split at ok'
    · cases ok'; exact .inl (.refl _ _)
    · rcases stringRead_step_installs (.inr rfl) hDecl okInst with hId | ⟨hHas, hSl⟩
      · exact .inl hId
      · exact .inr ⟨hHas, string_selected_has_makeNatural ok', hSl⟩

private theorem stringReadHelper_rooted {out : Fir.Wasm.Module} {n : Name}
    (hDecl : n = ``String.compare ∨ n = ``String.decEq ∨ n = ``String.decidableLT ∨
      n = ``String.utf8ByteSize ∨ n = ``String.length)
    (hHas : Has out.functions (stringReadHelpers n))
    (hMk : ∃ g ∈ out.functions, g.name = ResidentNumeric.makeNaturalName) :
    ∀ f ∈ stringReadHelpers n, Rooted out.functions f := by
  have hSD : StringReadDecl n := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl <;> simp [StringReadDecl]
  have hMemHelper : ∀ d ∈ stringReadHelpers n, ∃ g ∈ out.functions, g.name = d.name := fun d hd => by
    obtain ⟨g, hG, hSame⟩ := hHas d hd
    exact ⟨g, hG, hSame.name⟩
  have hBaseIn : ∀ d ∈ [ResidentString.expectedAllocationFunction, ResidentString.validateFunction,
      ResidentString.byteLengthFunction, ResidentString.countLeadingFunction,
      ResidentString.makeNatural32Function, ResidentString.utf8WidthFunction],
      ∃ g ∈ out.functions, g.name = d.name := by
    intro d hd
    apply hMemHelper
    rcases hDecl with rfl | rfl | rfl | rfl | rfl <;>
      simp [stringReadHelpers, hd]
  have hRootOf : ∀ (f : Function), f ∈ stringReadHelpers n →
      Calls (fun nm => ∃ g ∈ out.functions, g.name = nm) f.body →
      Rooted out.functions f := fun f hf hCalls =>
    have hInv := stringReadHelpers_invariants hSD f hf
    ⟨hHas f hf, hInv.settled, hCalls, hInv.helper, hInv.real⟩
  have hBaseRoot : ∀ f ∈ [ResidentString.expectedAllocationFunction, ResidentString.validateFunction,
      ResidentString.byteLengthFunction, ResidentString.countLeadingFunction,
      ResidentString.makeNatural32Function, ResidentString.utf8WidthFunction],
      f ∈ stringReadHelpers n → Rooted out.functions f := by
    intro f hf hIn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hRootOf _ hIn (calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h))
    · refine hRootOf _ hIn (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
      have hL : declCalls ResidentString.validateFunction.body =
          [ResidentString.expectedAllocationName] := rfl
      rw [hL] at h; cases List.mem_singleton.mp h
      exact hBaseIn ResidentString.expectedAllocationFunction (by simp)
    · exact hRootOf _ hIn (calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h))
    · exact hRootOf _ hIn (calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h))
    · refine hRootOf _ hIn (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
      have hL : declCalls ResidentString.makeNatural32Function.body =
          [ResidentNumeric.makeNaturalName] := rfl
      rw [hL] at h; cases List.mem_singleton.mp h
      exact hMk
    · exact hRootOf _ hIn (calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h))
  have hCmpRoot : ResidentString.stringCompareFunction ∈ stringReadHelpers n →
      Rooted out.functions ResidentString.stringCompareFunction := fun hIn => by
    refine hRootOf _ hIn (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
    have hL : declCalls ResidentString.stringCompareFunction.body =
        [ResidentString.validateName, ResidentString.validateName,
         ResidentString.byteLengthName, ResidentString.byteLengthName] := rfl
    rw [hL] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hBaseIn ResidentString.validateFunction (by simp)
    · exact hBaseIn ResidentString.validateFunction (by simp)
    · exact hBaseIn ResidentString.byteLengthFunction (by simp)
    · exact hBaseIn ResidentString.byteLengthFunction (by simp)
  rcases hDecl with rfl | rfl | rfl | rfl | rfl
  · intro f hf
    have hf' := hf
    simp only [stringReadHelpers, beq_self_eq_true, ↓reduceIte] at hf'
    rcases List.mem_cons.mp hf' with rfl | hb
    · exact hCmpRoot hf
    · exact hBaseRoot f hb hf
  · intro f hf
    have hf' := hf
    simp only [stringReadHelpers, show (``String.decEq == ``String.compare) = false by decide,
      beq_self_eq_true, ↓reduceIte] at hf'
    rcases List.mem_cons.mp hf' with rfl | hf2
    · refine hRootOf _ hf (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
      have hL : declCalls ResidentString.stringDecEqFunction.body =
          [ResidentString.externalName ``String.compare] := rfl
      rw [hL] at h; cases List.mem_singleton.mp h
      exact hMemHelper ResidentString.stringCompareFunction (by simp [stringReadHelpers])
    · rcases List.mem_cons.mp hf2 with rfl | hb
      · exact hCmpRoot hf
      · exact hBaseRoot f hb hf
  · intro f hf
    have hf' := hf
    simp only [stringReadHelpers,
      show (``String.decidableLT == ``String.compare) = false by decide,
      show (``String.decidableLT == ``String.decEq) = false by decide,
      beq_self_eq_true, ↓reduceIte] at hf'
    rcases List.mem_cons.mp hf' with rfl | hf2
    · refine hRootOf _ hf (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
      have hL : declCalls ResidentString.stringDecidableLTFunction.body =
          [ResidentString.externalName ``String.compare] := rfl
      rw [hL] at h; cases List.mem_singleton.mp h
      exact hMemHelper ResidentString.stringCompareFunction (by simp [stringReadHelpers])
    · rcases List.mem_cons.mp hf2 with rfl | hb
      · exact hCmpRoot hf
      · exact hBaseRoot f hb hf
  · intro f hf
    have hf' := hf
    simp only [stringReadHelpers,
      show (``String.utf8ByteSize == ``String.compare) = false by decide,
      show (``String.utf8ByteSize == ``String.decEq) = false by decide,
      show (``String.utf8ByteSize == ``String.decidableLT) = false by decide,
      beq_self_eq_true, ↓reduceIte] at hf'
    rcases List.mem_cons.mp hf' with rfl | hb
    · refine hRootOf _ hf (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
      have hL : declCalls ResidentString.utf8ByteSizeFunction.body =
          [ResidentString.validateName, ResidentString.byteLengthName,
           ResidentNumeric.makeNaturalName] := rfl
      rw [hL] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hBaseIn ResidentString.validateFunction (by simp)
      · exact hBaseIn ResidentString.byteLengthFunction (by simp)
      · exact hMk
    · exact hBaseRoot f hb hf
  · intro f hf
    have hf' := hf
    simp only [stringReadHelpers,
      show (``String.length == ``String.compare) = false by decide,
      show (``String.length == ``String.decEq) = false by decide,
      show (``String.length == ``String.decidableLT) = false by decide,
      show (``String.length == ``String.utf8ByteSize) = false by decide,
      beq_self_eq_true, ↓reduceIte] at hf'
    rcases List.mem_cons.mp hf' with rfl | hf2
    · refine hRootOf _ hf (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
      have hL : declCalls ResidentString.publicLengthFunction.body =
          [ResidentString.externalName `String.Internal.length] := rfl
      rw [hL] at h; cases List.mem_singleton.mp h
      exact hMemHelper ResidentString.lengthFunction (by simp [stringReadHelpers])
    · rcases List.mem_cons.mp hf2 with rfl | hb
      · refine hRootOf _ hf (calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_))
        have hL : declCalls ResidentString.lengthFunction.body =
            [ResidentString.validateName, ResidentString.byteLengthName,
             ResidentString.countLeadingName, ResidentString.makeNatural32Name] := rfl
        rw [hL] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact hBaseIn ResidentString.validateFunction (by simp)
        · exact hBaseIn ResidentString.byteLengthFunction (by simp)
        · exact hBaseIn ResidentString.countLeadingFunction (by simp)
        · exact hBaseIn ResidentString.makeNatural32Function (by simp)
      · exact hBaseRoot f hb hf

/-- Step-level `MultiInstalls` for all seven zero-position `String`/`ByteArray` reads across
every non-cache, non-tail, non-`.byteArraysAvailable` `ResidentLinker.Step`. -/
theorem zeroPosRead_multiInstalls {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoCheckedBA : s ≠ .byteArraysAvailable)
    (hNoTail : isTailCallStep s = false)
    {n : Name} (hDecl : ZeroPosReadDecl n) :
    MultiInstalls ZeroPosReadHelper zeroPosReadStringDeps n s := by
  intro m out ok
  rcases hDecl with rfl | rfl | hStr
  · rcases byteArrayRead_installs hNoCache hNoCheckedBA hNoTail (.inl rfl) m out ok with
      hId | ⟨f, hF, hRoot, _, hSl⟩
    · exact .inl hId
    · rcases hF with ⟨_, rfl⟩ | ⟨hEq, _⟩
      · exact .inr ⟨byteArraySizeTrusted, .inl ⟨rfl, rfl⟩, hRoot,
          fun _ hd => by simp [zeroPosReadStringDeps] at hd, hSl⟩
      · exact absurd hEq (by decide)
  · rcases byteArrayRead_installs hNoCache hNoCheckedBA hNoTail (.inr rfl) m out ok with
      hId | ⟨f, hF, hRoot, _, hSl⟩
    · exact .inl hId
    · rcases hF with ⟨hEq, _⟩ | ⟨_, rfl⟩
      · exact absurd hEq (by decide)
      · exact .inr ⟨byteArrayUgetTrusted, .inr (.inl ⟨rfl, rfl⟩), hRoot,
          fun _ hd => by simp [zeroPosReadStringDeps] at hd, hSl⟩
  · have hSD : StringReadDecl n := by
      rcases hStr with rfl | rfl | rfl | rfl | rfl <;> simp [StringReadDecl]
    by_cases hS1 : s = .stringOperations
    · rcases string_step_has_makeNatural (.inl hS1) hSD ok with hId | ⟨hHas, hMk, hSl⟩
      · exact .inl hId
      · have hAllRoot := stringReadHelper_rooted hStr hHas hMk
        rcases hStr with rfl | rfl | rfl | rfl | rfl
        · exact .inr ⟨ResidentString.stringCompareFunction, .inr (.inr (.inl ⟨rfl, rfl⟩)),
            hAllRoot _ (by simp [stringReadHelpers]),
            fun d hd => hAllRoot d (by simpa [zeroPosReadStringDeps] using hd), hSl⟩
        · exact .inr ⟨ResidentString.stringDecEqFunction, .inr (.inr (.inr (.inl ⟨rfl, rfl⟩))),
            hAllRoot _ (by simp [stringReadHelpers]),
            fun d hd => hAllRoot d (by simpa [zeroPosReadStringDeps] using hd), hSl⟩
        · exact .inr ⟨ResidentString.stringDecidableLTFunction, .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))),
            hAllRoot _ (by simp [stringReadHelpers]),
            fun d hd => hAllRoot d (by simpa [zeroPosReadStringDeps] using hd), hSl⟩
        · exact .inr ⟨ResidentString.utf8ByteSizeFunction, .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))),
            hAllRoot _ (by simp [stringReadHelpers]),
            fun d hd => hAllRoot d (by simpa [zeroPosReadStringDeps] using hd), hSl⟩
        · exact .inr ⟨ResidentString.publicLengthFunction, .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))),
            hAllRoot _ (by simp [stringReadHelpers]),
            fun d hd => hAllRoot d (by simpa [zeroPosReadStringDeps] using hd), hSl⟩
    · by_cases hS2 : s = .stringOperationsAvailable
      · rcases string_step_has_makeNatural (.inr hS2) hSD ok with hId | ⟨hHas, hMk, hSl⟩
        · exact .inl hId
        · have hAllRoot := stringReadHelper_rooted hStr hHas hMk
          rcases hStr with rfl | rfl | rfl | rfl | rfl
          · exact .inr ⟨ResidentString.stringCompareFunction, .inr (.inr (.inl ⟨rfl, rfl⟩)),
              hAllRoot _ (by simp [stringReadHelpers]),
              fun d hd => hAllRoot d (by simpa [zeroPosReadStringDeps] using hd), hSl⟩
          · exact .inr ⟨ResidentString.stringDecEqFunction, .inr (.inr (.inr (.inl ⟨rfl, rfl⟩))),
              hAllRoot _ (by simp [stringReadHelpers]),
              fun d hd => hAllRoot d (by simpa [zeroPosReadStringDeps] using hd), hSl⟩
          · exact .inr ⟨ResidentString.stringDecidableLTFunction, .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))),
              hAllRoot _ (by simp [stringReadHelpers]),
              fun d hd => hAllRoot d (by simpa [zeroPosReadStringDeps] using hd), hSl⟩
          · exact .inr ⟨ResidentString.utf8ByteSizeFunction, .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))),
              hAllRoot _ (by simp [stringReadHelpers]),
              fun d hd => hAllRoot d (by simpa [zeroPosReadStringDeps] using hd), hSl⟩
          · exact .inr ⟨ResidentString.publicLengthFunction, .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))),
              hAllRoot _ (by simp [stringReadHelpers]),
              fun d hd => hAllRoot d (by simpa [zeroPosReadStringDeps] using hd), hSl⟩
      · exact .inl (stringRead_other_step_slots_id hNoCache hNoTail hS1 hS2 hSD ok)

private theorem closedApplicationAvailablePolicy_has_numericAvailable (m : Fir.Wasm.Module)
    (exports : Array Name) :
    .numericAvailable ∈ (ResidentLinker.closedApplicationAvailablePolicy m exports).steps.toList := by
  simp [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.closedApplicationFamilySteps]

private theorem zeroPosReadHelper_invariants {n : Name} {f : Function}
    (hf : ZeroPosReadHelper n f) : ReadHelperInvariants f := by
  rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact byteArraySizeTrusted_invariants
  · exact byteArrayUgetTrusted_invariants
  · exact stringCompare_invariants
  · exact stringDecEq_invariants
  · exact stringDecidableLT_invariants
  · exact stringUtf8ByteSize_invariants
  · exact stringLength_invariants

/-- Combined core runtime, all seven zero-position `String`/`ByteArray` read helpers,
their `ResidentString` helper dependencies, and `ResidentNumeric.makeNaturalFunction`
placement across `closedApplicationAvailablePolicy`. -/
theorem zeroPosRead_link_joint {Ext : Name → Prop}
    (hSub : ∀ n, Ext n → ZeroPosReadDecl n)
    {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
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
      (∀ n, Ext n →
        c (.declaration n) = [.call (.declaration n)] ∨
        ∃ f, ZeroPosReadHelper n f ∧ c (.declaration n) = [.call (.declaration f.name)] ∧
          ((∃ g ∈ art.linked.functions, g.name = f.name) → ∃ g ∈ art.linked.functions, Moved ρ f g) ∧
          Kept art.linked.functions (zeroPosReadStringDeps n)) ∧
      Kept art.linked.functions [ResidentNumeric.makeNaturalFunction] := by
  obtain ⟨d, link⟩ := FirTalos.Linker.compiled_link compiled
  have hNoChecked := closedApplicationAvailablePolicy_no_byteArraysAvailable (prepare art.source)
    (entries.map Fir.Wasm.Symbol.binaryName)
  have hHasNum := closedApplicationAvailablePolicy_has_numericAvailable (prepare art.source)
    (entries.map Fir.Wasm.Symbol.binaryName)
  have hDepsInv : ∀ n, Ext n → ∀ dep ∈ zeroPosReadStringDeps n, ReadHelperInvariants dep := by
    intro n hExt dep hDep
    rcases hSub n hExt with rfl | rfl | hStr
    · simp [zeroPosReadStringDeps] at hDep
    · simp [zeroPosReadStringDeps] at hDep
    · have hSD : StringReadDecl n := by
        rcases hStr with rfl | rfl | rfl | rfl | rfl <;> simp [StringReadDecl]
      apply stringReadHelpers_invariants hSD dep
      rcases hStr with rfl | rfl | rfl | rfl | rfl <;> simpa [zeroPosReadStringDeps] using hDep
  obtain ⟨p, s, c, ρ, install, front, shape, non, alloc, decl, mkKept⟩ :=
    multi_link_joint_policy (F := ZeroPosReadHelper) (Deps := zeroPosReadStringDeps) (Ext := Ext)
      rfl (closed_before_allocator _ _) hHasNum
      (fun _ _ _ hf => (zeroPosReadHelper_invariants hf).free)
      hDepsInv
      (fun t mem nc light n hExt =>
        zeroPosRead_multiInstalls nc (fun hEq => hNoChecked (hEq ▸ mem)) light (hSub n hExt))
      link
  exact ⟨p, s, d, c, ρ, install, front, shape, non, alloc, decl, mkKept⟩

/-- `TypedNonLeaf` holds for every subset of the seven zero-position `String`/`ByteArray`
reads whenever the three `Nat`-returning length reads (`ByteArray.size`, `String.utf8ByteSize`,
`String.length`) declare `.tagged` return types in `mod`. -/
theorem zeroPosRead_typedNonLeaf {mod : Spec.Module} {Ext : Name → Prop}
    (hSub : ∀ n, Ext n → ZeroPosReadDecl n)
    (hTyBASize : Ext ``ByteArray.size →
      ((mod.program.findDecl? ``ByteArray.size).map (·.type)).bind ImpureType.ofExpr? = some .tagged)
    (hTyUtf8 : Ext ``String.utf8ByteSize →
      ((mod.program.findDecl? ``String.utf8ByteSize).map (·.type)).bind ImpureType.ofExpr? = some .tagged)
    (hTyLen : Ext ``String.length →
      ((mod.program.findDecl? ``String.length).map (·.type)).bind ImpureType.ofExpr? = some .tagged) :
    TypedNonLeaf mod Ext := by
  have hTaggedOf : ∀ {name : Name} {d : Spec.Decl} {c : Content},
      mod.program.findDecl? name = some d →
      ((mod.program.findDecl? name).map (·.type)).bind ImpureType.ofExpr? = some .tagged →
      ((ImpureType.ofExpr? d.type).any (hasType c)) = true →
      ∀ o, c ≠ .leaf o := by
    intro name d c found hTy hHas o hEq
    subst hEq
    simp only [found, Option.map_some, Option.bind_some] at hTy
    simp [hTy, hasType, build, Spec.alloc, Spec.Value.matchesType] at hHas
    rcases hHas with h | h <;> cases h
  intro name hExt d found args c hTab hHas o
  rcases hSub name hExt with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hTaggedOf found (hTyBASize hExt) hHas o
  · change (fn3? (fun (b : ByteArray) (i : Word) (_ : Gone) =>
      if h : i.toNat < b.size then some (b.get i.toNat h) else none) args) = some c at hTab
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> try (cases hTab)
    unfold fn3? at hTab
    cases h0 : Leaf.read (α := ByteArray) a0 with
    | none => simp [h0] at hTab
    | some b =>
      cases h1 : Leaf.read (α := Word) a1 with
      | none => simp [h0, h1] at hTab
      | some i =>
        cases h2 : Leaf.read (α := Gone) a2 with
        | none => simp [h0, h1, h2] at hTab
        | some g =>
          simp only [h0, h1, h2, bind, Option.bind, pure, Leaf.give] at hTab
          split at hTab
          · cases hTab
          · cases hTab; intro h; cases h
  · change (fn2 String.compare) args = some c at hTab
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try (cases hTab)
    unfold fn2 fn2? at hTab
    cases h0 : Leaf.read (α := String) a0 with
    | none => simp [h0] at hTab
    | some s0 =>
      cases h1 : Leaf.read (α := String) a1 with
      | none => simp [h0, h1] at hTab
      | some s1 =>
        simp only [h0, h1, bind, Option.bind, pure, Option.some.injEq] at hTab
        rw [← hTab]; cases String.compare s0 s1 <;> intro h <;> cases h
  · change (fn2 fun x y : String => decide (x = y)) args = some c at hTab
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try (cases hTab)
    unfold fn2 fn2? at hTab
    cases h0 : Leaf.read (α := String) a0 with
    | none => simp [h0] at hTab
    | some s0 =>
      cases h1 : Leaf.read (α := String) a1 with
      | none => simp [h0, h1] at hTab
      | some s1 =>
        simp only [h0, h1, bind, Option.bind, pure, Option.some.injEq] at hTab
        rw [← hTab]; cases decide (s0 = s1) <;> intro h <;> cases h
  · change (fn2 fun x y : String => decide (x < y)) args = some c at hTab
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try (cases hTab)
    unfold fn2 fn2? at hTab
    cases h0 : Leaf.read (α := String) a0 with
    | none => simp [h0] at hTab
    | some s0 =>
      cases h1 : Leaf.read (α := String) a1 with
      | none => simp [h0, h1] at hTab
      | some s1 =>
        simp only [h0, h1, bind, Option.bind, pure, Option.some.injEq] at hTab
        rw [← hTab]; cases decide (s0 < s1) <;> intro h <;> cases h
  · exact hTaggedOf found (hTyUtf8 hExt) hHas o
  · exact hTaggedOf found (hTyLen hExt) hHas o

/-- Unified `MixedPlacement` for any subset of the seven zero-position `String`/`ByteArray`
read externals over `liveTarget`. -/
theorem zeroPosRead_mixedPlacement {Ext : Name → Prop} {mod : Spec.Module}
    (hSub : ∀ n, Ext n → ZeroPosReadDecl n)
    {entries : Array Name} {art : BinaryArtifact} {hosted : HostedArtifact}
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (hTyBASize : Ext ``ByteArray.size →
      ((mod.program.findDecl? ``ByteArray.size).map (·.type)).bind ImpureType.ofExpr? = some .tagged)
    (hTyUtf8 : Ext ``String.utf8ByteSize →
      ((mod.program.findDecl? ``String.utf8ByteSize).map (·.type)).bind ImpureType.ofExpr? = some .tagged)
    (hTyLen : Ext ``String.length →
      ((mod.program.findDecl? ``String.length).map (·.type)).bind ImpureType.ofExpr? = some .tagged)
    (hOrd : ∀ n, Ext n → ∀ k, OrdinaryExternalImport hosted k n)
    (absent : ∀ n, Ext n → ∀ f ∈ art.linked.functions, f.name ≠ n)
    (unchanged : Unchanged art entries) :
    MixedPlacement Ext entries art hosted
      (canonicalLiveTarget mod (ClosureTables.ofModule hosted.symbolic) (scalarExternalTarget mod)) := by
  obtain ⟨p, s, d, c, ρ, install, front, shape, non, alloc, decl, mkKept⟩ :=
    zeroPosRead_link_joint hSub compiled
  refine ⟨p, d, s, c, ρ, install, front, shape, unchanged p d install, non, alloc, ?_⟩
  intro n ext k _
  rcases decl n ext with same | ⟨f, made, call, moved, depsKept⟩
  · exact .inl ⟨same, absent n ext⟩
  · refine .inr ⟨f, call, (zeroPosReadHelper_invariants made).still, moved, ?_⟩
    rcases made with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact scalarHelperOperation_live_to_canonicalLive (hOrd _ ext k)
        (@byteArraySize_trusted_operation mod art hosted k (hTyBASize ext)
          (hOrd _ ext k).1 (hOrd _ ext k).2)
    · exact scalarHelperOperation_live_to_canonicalLive (hOrd _ ext k)
        (@byteArrayUget_trusted_operation mod art hosted k
          (hOrd _ ext k).1 (hOrd _ ext k).2)
    · have hKept : Kept art.linked.functions stringCompareDeps := fun dep hMem there =>
        depsKept dep (by
          simp only [zeroPosReadStringDeps, stringReadHelpers, stringCompareDeps,
            show (``String.compare == ``ByteArray.size) = false by decide,
            show (``String.compare == ``ByteArray.uget) = false by decide,
            Bool.or_self, beq_self_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hMem ⊢
          rcases hMem with rfl | rfl | rfl <;> simp) there
      exact @stringCompare_operation mod art hosted k hKept (hOrd _ ext k)
    · have hKept : Kept art.linked.functions stringDecisionDeps := fun dep hMem there =>
        depsKept dep (by
          simp only [zeroPosReadStringDeps, stringReadHelpers, stringDecisionDeps, stringCompareDeps,
            show (``String.decEq == ``ByteArray.size) = false by decide,
            show (``String.decEq == ``ByteArray.uget) = false by decide,
            show (``String.decEq == ``String.compare) = false by decide,
            Bool.or_self, beq_self_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hMem ⊢
          rcases hMem with rfl | rfl | rfl | rfl <;> simp) there
      exact @stringDecEq_operation mod art hosted k hKept (hOrd _ ext k)
    · have hKept : Kept art.linked.functions stringDecisionDeps := fun dep hMem there =>
        depsKept dep (by
          simp only [zeroPosReadStringDeps, stringReadHelpers, stringDecisionDeps, stringCompareDeps,
            show (``String.decidableLT == ``ByteArray.size) = false by decide,
            show (``String.decidableLT == ``ByteArray.uget) = false by decide,
            show (``String.decidableLT == ``String.compare) = false by decide,
            show (``String.decidableLT == ``String.decEq) = false by decide,
            Bool.or_self, beq_self_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hMem ⊢
          rcases hMem with rfl | rfl | rfl | rfl <;> simp) there
      exact @stringDecidableLT_operation mod art hosted k hKept (hOrd _ ext k)
    · have hKept : Kept art.linked.functions stringUtf8ByteSizeDeps := fun dep hMem there => by
        simp only [stringUtf8ByteSizeDeps, stringCompareDeps, List.mem_cons,
          List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl
        · exact mkKept _ (by simp) there
        · exact depsKept _ (by simp [zeroPosReadStringDeps, stringReadHelpers]) there
        · exact depsKept _ (by simp [zeroPosReadStringDeps, stringReadHelpers]) there
        · exact depsKept _ (by simp [zeroPosReadStringDeps, stringReadHelpers]) there
      exact @stringUtf8ByteSize_operation mod art hosted k (hTyUtf8 ext) hKept (hOrd _ ext k)
    · have hKept : Kept art.linked.functions stringLengthDeps := fun dep hMem there => by
        simp only [stringLengthDeps, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact depsKept _ (by simp [zeroPosReadStringDeps, stringReadHelpers]) there
        · exact depsKept _ (by simp [zeroPosReadStringDeps, stringReadHelpers]) there
        · exact depsKept _ (by simp [zeroPosReadStringDeps, stringReadHelpers]) there
        · exact mkKept _ (by simp) there
        · exact depsKept _ (by simp [zeroPosReadStringDeps, stringReadHelpers]) there
        · exact depsKept _ (by simp [zeroPosReadStringDeps, stringReadHelpers]) there
        · exact depsKept _ (by simp [zeroPosReadStringDeps, stringReadHelpers]) there
      exact @stringLength_operation mod art hosted k (hTyLen ext) hKept (hOrd _ ext k)

/-- **Unified end-to-end `MeetsContract binaryModel` for all seven zero-position
non-allocating `String` and `ByteArray` read externals** (`ByteArray.size`, `ByteArray.uget`,
`String.compare`, `String.decEq`, `String.decidableLT`, `String.utf8ByteSize`, `String.length`),
with zero `HelperFacts`, `Installs`, `MixedPlacement`, or `Kept` hypotheses. -/
theorem zeroPosRead_meetsContract {Ext : Name → Prop}
    (hSub : ∀ n, Ext n → ZeroPosReadDecl n)
    {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (regExtern : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr →
      (mod.metaOf f).initClass = .regular)
    (covered : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr → Ext f)
    (hOps : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∧ ∀ a o, op ≠ .dec a true o)
    (hTyBASize : ExternalDecl mod ``ByteArray.size →
      ((mod.program.findDecl? ``ByteArray.size).map (·.type)).bind ImpureType.ofExpr? = some .tagged)
    (hTyUtf8 : ExternalDecl mod ``String.utf8ByteSize →
      ((mod.program.findDecl? ``String.utf8ByteSize).map (·.type)).bind ImpureType.ofExpr? = some .tagged)
    (hTyLen : ExternalDecl mod ``String.length →
      ((mod.program.findDecl? ``String.length).map (·.type)).bind ImpureType.ofExpr? = some .tagged)
    (hOrd : ∀ n, ExternalDecl mod n → ∀ k, OrdinaryExternalImport h.artifact k n)
    (handled : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      TypedScalarHandled mod src entry input)
    (transfer : ScalarWitnessTransfer artifact src) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  have hSubDecl : ∀ n, ExternalDecl mod n → ZeroPosReadDecl n := by
    rintro n ⟨d, found, attr, ext⟩
    exact hSub n (covered n d found attr ext)
  have hNoChecked : NoCheckedImports artifact.artifact.source := fun i mem a o key =>
    (hOps i mem (.dec a true o) key).2 a o rfl
  have imports : ExternalImports (ExternalDecl mod) artifact.artifact.source := by
    intro i mem
    cases hKey : i.key with
    | runtime op =>
      exact .inl ⟨op, rfl, (hOps i mem op hKey).1⟩
    | external n =>
      obtain ⟨d, attr, found, ext, _⟩ := sourceExternal_of_key accepted compiled mem hKey
      exact .inr ⟨n, rfl, d, found, attr, ext⟩
  have hAbsent : ∀ n, ExternalDecl mod n → ∀ f ∈ artifact.artifact.linked.functions, f.name ≠ n := by
    rintro n ⟨d, found, attr, ext⟩
    have hNotFlat : ¬ ExternalNames.Flat n := by
      rcases hSub n (covered n d found attr ext) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro hF; rcases hF with ⟨s, hEq⟩; cases hEq)
    exact ExternalNames.hierarchical_absent (m := mod) compiled
      (ExternalNames.closed_steps _ _) found ext hNotFlat
  have hFresh : ∀ n, ExternalDecl mod n → ∀ f ∈ artifact.artifact.source.functions,
      n ≠ BinaryNames.reference artifact.artifact.source f.name := by
    rintro n ⟨d, found, attr, ext⟩
    exact external_fresh (mod := mod) compiled n d attr found ext
  have hNoPanic : ¬ ExternalDecl mod ResidentPanicReport.panicFunction.name := by
    rintro ⟨d, found, attr, ext⟩
    rcases hSub _ (covered _ d found attr ext) with
      hEq | hEq | hEq | hEq | hEq | hEq | hEq <;> cases hEq
  have hNonLeaf : TypedNonLeaf mod (ExternalDecl mod) :=
    zeroPosRead_typedNonLeaf hSubDecl hTyBASize hTyUtf8 hTyLen
  exact binaryMeetsContract_regular_or_ground_live_typed (Ext := ExternalDecl mod)
    artifact h accepted empty kind privateImports admissible agrees regExtern
    (fun _ d found attr ext => ⟨d, found, attr, ext⟩)
    hNonLeaf imports hNoPanic hFresh
    (zeroPosRead_mixedPlacement hSubDecl compiled hTyBASize hTyUtf8 hTyLen hOrd hAbsent
      (hNoChecked.cold compiled))
    handled transfer

/-! ## Section 4: Closed compiled non-vacuity control (`program-instance`, `retain-control`) -/

private def stringEqParams : Array (LCNF.Param .impure) :=
  #[⟨⟨.num `x 0⟩, `x, LCNF.ImpureType.object, true⟩,
    ⟨⟨.num `x 1⟩, `x, LCNF.ImpureType.object, true⟩]

private def stringEqCall : LCNF.LetValue .impure :=
  .fap ``String.decEq #[.fvar ⟨.num `x 0⟩, .fvar ⟨.num `x 1⟩]

/-- Concrete LeanIR control calling `String.decEq` on two borrowed `String` arguments.
Tagged `program-instance` / `retain-control`. -/
def stringEqProgram : ImpureProgram :=
  ⟨#[{ name := `eqStr, params := stringEqParams, levelParams := [],
       type := LCNF.ImpureType.uint8, inlineAttr? := none,
       value := .code (.let ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, stringEqCall⟩ (.return ⟨`y⟩)) },
     { name := ``String.decEq, params := stringEqParams, levelParams := [],
       type := LCNF.ImpureType.uint8, inlineAttr? := none,
       value := .extern ⟨[]⟩ }]⟩

def stringEqMod : Spec.Module := Spec.Module.ofProgram stringEqProgram fun n =>
  { initClass := .regular, publicIO := n != ``String.decEq }

#guard (Spec.checkTier1Ownership .bits32 stringEqMod `eqStr).isOk
#guard (typedBinaryBackend.compile stringEqMod.program #[`eqStr]).isOk
#guard (FirTalos.hostedBackend.compile stringEqMod.program #[`eqStr]).isOk

/-- Executable Wasm check on the real compiled binary for `stringEqProgram`: allocates
two UTF-8 strings in linear memory and checks `eqStr`. -/
private def runsStringEqControl (s0 s1 : String) (expected : UInt8) : Bool := Id.run do
  let .ok art := typedBinaryBackend.compile stringEqProgram #[`eqStr] | return false
  let .ok d := decodeWasmModule art.bytes | return false
  let some (exp, _) := typedBinaryBackend.lookupExport art `eqStr | return false
  let base := linkedReportFinish art.linked
  let initMem : MemoryState := { memory := Array.replicate base 0, heapCursor := base }
  let .ok (mem1, addr0) := allocateString initMem s0 | return false
  let .ok (mem2, addr1) := allocateString mem1 s1 | return false
  let init : TargetInit := {
    args := #[.word32 addr0, .word32 addr1]
    hostAddrs := [], world := 0
    state := { mem := mem2, caches := [] } }
  let .Success [.i32 y] _ := Wasm.run 50000 d exp (binaryInitialStore d (binarySlots art) init)
    (binaryEntryArgs init) {} | return false
  return y == expected.toUInt32

#guard runsStringEqControl "hello" "hello" 1
#guard runsStringEqControl "hello" "world" 0
#guard runsStringEqControl "" "" 1
#guard runsStringEqControl "café" "café" 1
#guard runsStringEqControl "café" "cafe" 0

/-- Executable frontend check for `stringEqMod`. -/
def stringEqChecks : Bool :=
  (Spec.checkTier1Ownership .bits32 stringEqMod `eqStr).isOk &&
  (match lowerWithTailCalls stringEqMod.program with
   | .ok s => s.initializers.isEmpty && s.imports.all (fun i => i.key == .external ``String.decEq)
   | .error _ => false) &&
  (match FirTalos.hostedBackend.compile stringEqMod.program #[`eqStr] with
   | .ok art => art.symbolic.imports.all fun s =>
       (s.signature.results.size == 1) &&
       (match s.externalTypes? with | some ts => !ts.isPanicCore | none => true)
   | .error _ => false)

#guard stringEqChecks

private theorem stringEqMod_find_eqStr :
    stringEqMod.program.findDecl? `eqStr = some stringEqProgram.decls[0]! := by
  simp [stringEqMod, Spec.Module.ofProgram, Program.findDecl?, stringEqProgram]

private theorem stringEqMod_find_decEq :
    stringEqMod.program.findDecl? ``String.decEq = some stringEqProgram.decls[1]! := by
  simp [stringEqMod, Spec.Module.ofProgram, Program.findDecl?, stringEqProgram]

private theorem stringEqMod_extern_only {f : Name} {d : Spec.Decl} {attr : ExternAttrData}
    (found : stringEqMod.program.findDecl? f = some d) (ext : d.value = .extern attr) :
    f = ``String.decEq ∧ d = stringEqProgram.decls[1]! ∧ attr = ⟨[]⟩ := by
  have mem : d ∈ stringEqProgram.decls := Array.mem_of_find?_eq_some found
  have name : d.name = f := by simpa [Program.findDecl?] using Array.find?_some found
  subst f
  simp [stringEqProgram, Array.mem_def] at mem
  rcases mem with rfl | rfl
  · cases ext
  · cases ext; exact ⟨rfl, rfl, rfl⟩

private theorem stringEqMod_checks_decomp (checked : stringEqChecks = true)
    {art : BinaryArtifact} (compiled : compileBinaryArtifact stringEqMod.program #[`eqStr] = .ok art)
    {h : HostedArtifact} (hComp : FirTalos.hostedBackend.compile stringEqMod.program #[`eqStr] = .ok h) :
    Accepted stringEqMod `eqStr ∧
    art.source.initializers = #[] ∧
    (∀ i ∈ art.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∧ ∀ a o, op ≠ .dec a true o) ∧
    (∀ k, OrdinaryExternalImport h k ``String.decEq) := by
  unfold stringEqChecks at checked
  have hSrc : lowerWithTailCalls stringEqMod.program = .ok art.source :=
    compileBinaryArtifact_source compiled
  rw [hSrc, hComp] at checked
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true] at checked
  obtain ⟨⟨hAcc, hInit, hImps⟩, hOrd⟩ := checked
  refine ⟨?_, hInit, ?_, ?_⟩
  · unfold Accepted
    cases hR : Spec.checkTier1Ownership .bits32 stringEqMod `eqStr with
    | ok _ => rfl
    | error _ => rw [hR] at hAcc; cases hAcc
  · intro i hi op hKey
    obtain ⟨idx, hLt, rfl⟩ := Array.getElem_of_mem hi
    have hExt := eq_of_beq (hImps idx hLt)
    rw [hKey] at hExt
    cases hExt
  · intro k
    refine ⟨fun s hAt _ => ?_, fun s ts hAt _ hTs => ?_⟩
    · obtain ⟨hLt, hEq⟩ := Array.getElem?_eq_some_iff.mp hAt
      have hAll := hOrd k hLt
      rw [hEq] at hAll
      simp only [beq_iff_eq] at hAll
      exact hAll.1
    · obtain ⟨hLt, hEq⟩ := Array.getElem?_eq_some_iff.mp hAt
      have hAll := hOrd k hLt
      rw [hEq] at hAll
      simp only [hTs, Bool.not_eq_true'] at hAll
      exact hAll.2

private theorem ofExpr_object' : ImpureType.ofExpr? LCNF.ImpureType.object = some .object := rfl
private theorem ofExpr_uint8' : ImpureType.ofExpr? LCNF.ImpureType.uint8 = some (.scalar .uint8) := rfl

private theorem stringEqMod_bindParams {v0 v1 : Spec.Value .bits32}
    (hC0 : Spec.checkedValue v0 .object = .ok v0)
    (hC1 : Spec.checkedValue v1 .object = .ok v1) :
    Spec.bindParams [] stringEqParams #[v0, v1] =
      .ok [(⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)] := by
  rw [bind_eq [] (by rfl)]
  change bindList []
    [⟨⟨.num `x 0⟩, `x, LCNF.ImpureType.object, true⟩,
     ⟨⟨.num `x 1⟩, `x, LCNF.ImpureType.object, true⟩]
    [v0, v1] = _
  simp only [bindList, ofExpr_object', Spec.need, hC0, hC1, bind, Except.bind]

private theorem stringEqMod_lookup_x (v0 v1 : Spec.Value .bits32) :
    let env : Spec.Env .bits32 := [(⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)]
    env.lookup ⟨.num `x 0⟩ = some v0 ∧
    env.lookup ⟨.num `x 1⟩ = some v1 := by
  refine ⟨?_, ?_⟩ <;>
    simp [List.lookup,
      show (({ name := .num `x 0 } : FVarId) == { name := .num `x 1 }) = false by decide,
      show (({ name := .num `x 0 } : FVarId) == { name := .num `x 0 }) = true by decide,
      show (({ name := .num `x 1 } : FVarId) == { name := .num `x 1 }) = true by decide]

private theorem atTime_stopped' {m : Spec.Module} {p : Spec.ExclusivityPolicy .bits32}
    {src : Spec.ExternalOracle .bits32} {st : Spec.State .bits32} {n : Nat} {o : Spec.Outcome .bits32}
    (h : Spec.atTime m p src st n = .inl o) :
    ∀ k, Spec.atTime m p src st (k + n) = .inl o := by
  intro k
  induction k with
  | zero => simpa using h
  | succ j ih =>
    rw [show j + 1 + n = (j + n) + 1 by omega, Spec.atTime, ih]

private theorem stringEqMod_atTime_three {src : Spec.ExternalOracle .bits32} {input : SourceInput}
    {v0 v1 : Spec.Value .bits32}
    (hArgs : input.args = #[v0, v1])
    (hC0 : Spec.checkedValue v0 .object = .ok v0)
    (hC1 : Spec.checkedValue v1 .object = .ok v1) :
    let sc : Spec.Scope .bits32 :=
      { env := [(⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)],
        joins := [], result := some (.scalar .uint8) }
    Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start stringEqMod `eqStr input.args input.rt) 0 =
      .inr ⟨.initialize [] `eqStr #[v0, v1], [], input.rt⟩ ∧
    Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start stringEqMod `eqStr input.args input.rt) 1 =
      .inr ⟨.call `eqStr #[v0, v1], [], input.rt⟩ ∧
    Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start stringEqMod `eqStr input.args input.rt) 2 =
      .inr ⟨.code sc (.let ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, stringEqCall⟩ (.return ⟨`y⟩)),
        [], input.rt⟩ ∧
    Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start stringEqMod `eqStr input.args input.rt) 3 =
      .inr ⟨.call ``String.decEq #[v0, v1],
        [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], input.rt⟩ := by
  intro sc
  have h0 : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start stringEqMod `eqStr input.args input.rt) 0 =
      .inr ⟨.initialize [] `eqStr #[v0, v1], [], input.rt⟩ := by
    rw [hArgs]; rfl
  have h1 : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start stringEqMod `eqStr input.args input.rt) 1 =
      .inr ⟨.call `eqStr #[v0, v1], [], input.rt⟩ := by
    rw [show (1 : Nat) = 0 + 1 from rfl, Spec.atTime, h0]; rfl
  have h2 : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start stringEqMod `eqStr input.args input.rt) 2 =
      .inr ⟨.code sc (.let ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, stringEqCall⟩ (.return ⟨`y⟩)),
        [], input.rt⟩ := by
    rw [show (2 : Nat) = 1 + 1 from rfl, Spec.atTime, h1]
    simp only [Spec.step, Spec.advance]
    have hInv : Spec.invoke stringEqMod src ⟨.call `eqStr #[v0, v1], [], input.rt⟩ `eqStr #[v0, v1] =
        .ok ⟨.code sc (.let ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, stringEqCall⟩ (.return ⟨`y⟩)),
          [], input.rt⟩ := by
      unfold Spec.invoke
      rw [stringEqMod_find_eqStr]
      change (do
        let env ← Spec.bindParams [] stringEqParams #[v0, v1]
        let result ← Spec.need (ImpureType.ofExpr? LCNF.ImpureType.uint8)
        Spec.ensure .fir (!#[v0, v1].isEmpty)
        pure (Spec.State.mk (.code { env := env, joins := [], result := some result }
          (.let ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, stringEqCall⟩ (.return ⟨`y⟩))) [] input.rt)) = _
      rw [stringEqMod_bindParams hC0 hC1, ofExpr_uint8']; rfl
    rw [hInv]; rfl
  have h3 : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start stringEqMod `eqStr input.args input.rt) 3 =
      .inr ⟨.call ``String.decEq #[v0, v1],
        [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], input.rt⟩ := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Spec.atTime, h2]
    simp only [Spec.step, Spec.advance, Spec.runCode]
    have hEval : Spec.evalLet stringEqMod (Spec.stickyRcPolicy .bits32)
        ⟨.code sc (.let ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, stringEqCall⟩ (.return ⟨`y⟩)), [], input.rt⟩
        sc ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, stringEqCall⟩ (.return ⟨`y⟩) =
        .ok ⟨.call ``String.decEq #[v0, v1],
          [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], input.rt⟩ := by
      unfold Spec.evalLet
      obtain ⟨hL0, hL1⟩ := stringEqMod_lookup_x v0 v1
      have hMap : #[LCNF.Arg.fvar ⟨.num `x 0⟩, .fvar ⟨.num `x 1⟩].mapM sc.arg =
          .ok #[v0, v1] := by
        rw [Array.mapM_eq_mapM_toList]
        simp [Spec.Scope.arg, Spec.Scope.get, sc, hL0, hL1, Spec.need,
          bind, Except.bind, pure, Except.pure]
      change (do
        let t ← Spec.need (ImpureType.ofExpr? LCNF.ImpureType.uint8)
        let xs ← #[LCNF.Arg.fvar ⟨.num `x 0⟩, .fvar ⟨.num `x 1⟩].mapM sc.arg
        pure (Spec.State.mk (.call ``String.decEq xs)
          [.bind sc ⟨`y⟩ t (.return ⟨`y⟩)] input.rt)) = _
      rw [ofExpr_uint8', hMap]; rfl
    rw [hEval]; rfl
  exact ⟨h0, h1, h2, h3⟩

private theorem stringEqMod_legal_args {art : BinaryArtifact} {abi : HostedAbi}
    {input : SourceInput}
    (hLegal : LegalInput stringEqMod `eqStr (binarySlots art) scalarPrimitives.meaning
      (binaryHeapRel art) HostedAbiMatches abi input) :
    ∃ v0 v1, input.args = #[v0, v1] ∧
      Spec.checkedValue v0 .object = .ok v0 ∧
      Spec.checkedValue v1 .object = .ok v1 ∧
      (∀ l0 c0 s0 l1 c1 s1,
        v0 = .object (.heap l0) → input.rt.heap[l0]? = some c0 → c0.object = .string s0 →
        v1 = .object (.heap l1) → input.rt.heap[l1]? = some c1 → c1.object = .string s1 →
        LiveArgs input.rt.heap #[v0, v1]) := by
  obtain ⟨d, hFound, hInputs⟩ := hLegal.args.params
  rw [stringEqMod_find_eqStr] at hFound; cases hFound
  generalize hEqL : input.args.toList = argList at hInputs
  change Spec.RC.Inputs
    [⟨⟨.num `x 0⟩, `x, LCNF.ImpureType.object, true⟩,
     ⟨⟨.num `x 1⟩, `x, LCNF.ImpureType.object, true⟩] argList at hInputs
  cases hInputs with
  | cons hT0 hH0 hRest1 =>
    cases hRest1 with
    | cons hT1 hH1 hNil =>
      cases hNil with
      | nil =>
        rename_i v0 t0 v1 t1
        have hT0' : t0 = .object := Option.some.inj (hT0.symm.trans ofExpr_object')
        have hT1' : t1 = .object := Option.some.inj (hT1.symm.trans ofExpr_object')
        subst hT0'; subst hT1'
        have hArgs : input.args = #[v0, v1] := Array.toList_inj.mp (by simpa using hEqL)
        have hOwned := hLegal.owned.heap
        refine ⟨v0, v1, hArgs, hH0, hH1, ?_⟩
        intro l0 c0 s0 l1 c1 s1 hV0 hCell0 hObj0 hV1 hCell1 hObj1
        subst hV0; subst hV1
        have hStep : ∀ (r : Spec.Roots) (v : Spec.Value .bits32) (bw : Bool) (l : Spec.Location),
            l ∈ r.borrowed → l ∈ (r.add v bw).borrowed := by
          intro r v bw l hm
          cases hL : v.loc? <;> cases bw <;> simp [Spec.Roots.add, hL, hm]
        have hLive0 : Spec.LiveAt input.rt.heap l0 := by
          apply hOwned.rootsLive l0
          simp only [Spec.start, hArgs, Spec.State.roots, Spec.savedRoots, Spec.Roots.arguments,
            stringEqMod_find_eqStr, stringEqProgram, stringEqParams, List.foldl_nil, List.mem_append]
          have hInB : l0 ∈ (Spec.Roots.add
              (Spec.Roots.add (Spec.locals (a := .bits32) [] input.base)
                (.object (.heap l0) : Spec.Value .bits32) true)
              (.object (.heap l1) : Spec.Value .bits32) true).borrowed :=
            hStep _ _ true l0 (by simp [Spec.Roots.add, Spec.Value.loc?])
          exact .inr (by simpa [Array.foldl, List.foldl] using hInB)
        have hLive1 : Spec.LiveAt input.rt.heap l1 := by
          apply hOwned.rootsLive l1
          simp only [Spec.start, hArgs, Spec.State.roots, Spec.savedRoots, Spec.Roots.arguments,
            stringEqMod_find_eqStr, stringEqProgram, stringEqParams, List.foldl_nil, List.mem_append]
          have hInB : l1 ∈ (Spec.Roots.add
              (Spec.Roots.add (Spec.locals (a := .bits32) [] input.base)
                (.object (.heap l0) : Spec.Value .bits32) true)
              (.object (.heap l1) : Spec.Value .bits32) true).borrowed := by
            simp [Spec.Roots.add, Spec.Value.loc?]
          exact .inr (by simpa [Array.foldl, List.foldl] using hInB)
        have hEqLoc : ∀ k, Spec.Reachable input.rt.heap #[.object (.heap l0), .object (.heap l1)] k →
            k = l0 ∨ k = l1 := by
          intro k hReach
          induction hReach with
          | root hMem hPt =>
            simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl
            · cases hPt; exact .inl rfl
            · cases hPt; exact .inr rfl
          | @field loc cl fld _ _ hAt _ hFld _ ih =>
            rcases ih with rfl | rfl
            · rw [hCell0] at hAt; cases hAt; simp [hObj0, Spec.HeapObject.fields] at hFld
            · rw [hCell1] at hAt; cases hAt; simp [hObj1, Spec.HeapObject.fields] at hFld
        intro k hReach
        rcases hEqLoc k hReach with rfl | rfl
        · exact hLive0
        · exact hLive1

private theorem stringEqMod_call_step {src : Spec.ExternalOracle .bits32}
    {v0 v1 : Spec.Value .bits32} {fr : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (hC0 : Spec.checkedValue v0 .object = .ok v0)
    (hC1 : Spec.checkedValue v1 .object = .ok v1) :
    let q : Spec.Request .bits32 :=
      ⟨``String.decEq, stringEqParams, .scalar .uint8, #[v0, v1], false, ⟨[]⟩, .owned⟩
    Spec.invoke stringEqMod src ⟨.call ``String.decEq #[v0, v1], fr, rt⟩
      ``String.decEq #[v0, v1] =
      (do
        let (rt', v) ← Spec.external src q rt
        pure (Spec.State.mk (.ret v .owned) fr rt')) := by
  intro q
  unfold Spec.invoke
  rw [stringEqMod_find_decEq]
  change (do
    let env ← Spec.bindParams [] stringEqParams #[v0, v1]
    let result ← Spec.need (ImpureType.ofExpr? LCNF.ImpureType.uint8)
    Spec.ensure .fir (!#[v0, v1].isEmpty)
    let args ← stringEqParams.mapM fun (p : Spec.Param) => Spec.need (env.lookup p.fvarId)
    let req := Spec.Request.mk ``String.decEq stringEqParams result args false ⟨[]⟩ .owned
    let (rt', v) ← Spec.external src req rt
    pure (Spec.State.mk (.ret v .owned) fr rt')) = _
  rw [stringEqMod_bindParams hC0 hC1]
  obtain ⟨hL0, hL1⟩ := stringEqMod_lookup_x v0 v1
  have hMap : stringEqParams.mapM
      (fun (p : Spec.Param) =>
        Spec.need (([(⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)] : Spec.Env .bits32).lookup p.fvarId)) =
      .ok #[v0, v1] := by
    rw [Array.mapM_eq_mapM_toList]
    simp [stringEqParams, hL0, hL1, Spec.need, bind, Except.bind, pure, Except.pure]
  rw [ofExpr_uint8']
  change (do
    let args ← stringEqParams.mapM fun (p : Spec.Param) =>
      Spec.need (([(⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)] : Spec.Env .bits32).lookup p.fvarId)
    let req := Spec.Request.mk ``String.decEq stringEqParams (.scalar .uint8) args false ⟨[]⟩ .owned
    let (rt', v) ← Spec.external src req rt
    pure (Spec.State.mk (.ret v .owned) fr rt')) = _
  rw [hMap]
  rfl

private theorem observe_string_cell {h : Spec.Heap .bits32} {l : Spec.Location}
    {c : Spec.HeapCell .bits32} {s : String}
    (hCell : h[l]? = some c) (hLive : c.live = true) (hObj : c.object = .string s) :
    Spec.observe h (.object (.heap l)) = .ok (.string s) := by
  obtain ⟨hLt, _⟩ := Array.getElem?_eq_some_iff.mp hCell
  obtain ⟨m, hSz⟩ : ∃ m, h.size = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  simp [Spec.observe, hSz, Spec.observeAt, Spec.live, Spec.need, Spec.ensure, hCell, hLive, hObj,
    bind, Except.bind, pure, Except.pure]

private theorem stringEqMod_trace_from_decEq {rt : Spec.Runtime .bits32}
    {v0 v1 : Spec.Value .bits32} {sc : Spec.Scope .bits32}
    (hScRes : sc.result = some (.scalar .uint8))
    (hC0 : Spec.checkedValue v0 .object = .ok v0)
    (hC1 : Spec.checkedValue v1 .object = .ok v1)
    (hLive : LiveArgs rt.heap #[v0, v1])
    (hTyped : (Spec.Request.mk ``String.decEq stringEqParams (.scalar .uint8) #[v0, v1]
      false ⟨[]⟩ .owned).typed rt.heap = true) :
    ∃ (byte : UInt8) (rt' : Spec.Runtime .bits32),
      rt'.heap = rt.heap ∧
      (∃ ev : Spec.Event .bits32, rt'.trace = rt.trace.push ev ∧ ev.name = ``String.decEq ∧ ev.report? = none) ∧
      Spec.step stringEqMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        ⟨.call ``String.decEq #[v0, v1], [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], rt⟩ =
        .inr ⟨.ret (.scalar (.uint8 byte)) .owned, [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], rt'⟩ ∧
      Spec.step stringEqMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        ⟨.ret (.scalar (.uint8 byte)) .owned, [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], rt'⟩ =
        .inr ⟨.code { sc with env := (⟨`y⟩, .scalar (.uint8 byte)) :: sc.env } (.return ⟨`y⟩), [], rt'⟩ ∧
      Spec.step stringEqMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        ⟨.code { sc with env := (⟨`y⟩, .scalar (.uint8 byte)) :: sc.env } (.return ⟨`y⟩), [], rt'⟩ =
        .inr ⟨.ret (.scalar (.uint8 byte)) .owned, [], rt'⟩ ∧
      ∃ res, Spec.step stringEqMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        ⟨.ret (.scalar (.uint8 byte)) .owned, [], rt'⟩ = .inl (.terminates rt'.trace rt'.world res) := by
  let q : Spec.Request .bits32 :=
    ⟨``String.decEq, stringEqParams, .scalar .uint8, #[v0, v1], false, ⟨[]⟩, .owned⟩
  obtain ⟨byte, hMean⟩ := stringPair_typed_meaning (q := q) (h := rt.heap) (w := rt.world)
    (.inl rfl) rfl rfl rfl ⟨_, _, rfl, rfl, rfl⟩ hTyped hLive
  have hAdm01 : Spec.ArgType.admits rt.heap v0 .string = true ∧
      Spec.ArgType.admits rt.heap v1 .string = true := by
    unfold Spec.Request.typed at hTyped
    simp only [Spec.argTypes, Spec.provedIndex, Bool.false_or, Bool.and_eq_true] at hTyped
    have hAll := hTyped.1.2
    change ([Spec.ArgType.string, .string].zip [v0, v1]).all
      (fun (t, v) => t.admits rt.heap v) = true at hAll
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
    exact ⟨hAll.1, hAll.2.1⟩
  obtain ⟨l0, c0, s0, rfl, hCell0, hObj0⟩ := admits_string' hAdm01.1
  obtain ⟨l1, c1, s1, rfl, hCell1, hObj1⟩ := admits_string' hAdm01.2
  obtain ⟨c0', hCell0', hLive0⟩ := live_heap_cell' (l := l0) hLive (by simp)
  rw [hCell0] at hCell0'; cases hCell0'
  obtain ⟨c1', hCell1', hLive1⟩ := live_heap_cell' (l := l1) hLive (by simp)
  rw [hCell1] at hCell1'; cases hCell1'
  have hObs0 := observe_string_cell hCell0 hLive0 hObj0
  have hObs1 := observe_string_cell hCell1 hLive1 hObj1
  let obsArgs : Array (Spec.ObservableValue .bits32) := #[.string s0, .string s1]
  have hObsArgs : q.args.mapM (Spec.observe rt.heap) = .ok obsArgs := by
    change #[Spec.Value.object (.heap l0), .object (.heap l1)].mapM (Spec.observe rt.heap) = _
    rw [Array.mapM_eq_mapM_toList]
    simp only [List.mapM_cons, List.mapM_nil, hObs0, hObs1, bind, Except.bind, pure, Except.pure, obsArgs]
    rfl
  have hCkU8 : Spec.checkedValue (.scalar (.uint8 byte) : Spec.Value .bits32) (.scalar .uint8) =
      .ok (.scalar (.uint8 byte)) := rfl
  let ev : Spec.Event .bits32 :=
    ⟨``String.decEq, obsArgs, .scalar (.uint8 byte), rt.world, none⟩
  let rt' : Spec.Runtime .bits32 := { rt with trace := rt.trace.push ev }
  have hExt : Spec.external scalarPrimitives.meaning q rt = .ok (rt', .scalar (.uint8 byte)) := by
    rw [Spec.external_ask hTyped]
    unfold Spec.ask
    have hNotPanic : ¬(Spec.isPanicCore q.name q.attr = true) := by
      change ¬(Spec.isPanicCore ``String.decEq ⟨[]⟩ = true)
      decide
    rw [ite_eq_right hNotPanic, hMean]
    simp only [hCkU8, Spec.ensure, le_refl, decide_true, ↓reduceIte, Bool.not_false, beq_self_eq_true,
      hObsArgs, Spec.observe, Spec.observeAt, q, ev, rt', bind, Except.bind, pure, Except.pure]
  refine ⟨byte, rt', rfl, ⟨ev, rfl, rfl, rfl⟩, ?_, ?_, ?_, .scalar (.uint8 byte), ?_⟩
  · simp only [Spec.step, Spec.advance]
    rw [stringEqMod_call_step hC0 hC1, hExt]
    rfl
  · simp only [Spec.step, Spec.advance, Spec.continueLet, hCkU8]
    rfl
  · simp only [Spec.step, Spec.advance, Spec.runCode, Spec.Scope.get, List.lookup, Spec.need,
      show (({ name := `y } : FVarId) == { name := `y }) = true by decide, hScRes]
    rfl
  · simp [Spec.step, Spec.advance, Spec.observe, Spec.observeAt]

/-- **Closed end-to-end `MeetsContract binaryModel` for the compiled `String.decEq` control**
(`program-instance`, `retain-control`), consuming `zeroPosRead_meetsContract` directly with
ZERO remaining `HelperFacts`, `Installs`, `MixedPlacement`, `Kept`, `ScalarHandled`, or
`ScalarWitnessTransfer` hypotheses. -/
theorem stringEqControl_meetsContract
    (checked : stringEqChecks = true)
    (artifact : CompiledArtifact typedBinaryBackend stringEqMod.program #[`eqStr] `eqStr)
    (h : CompiledArtifact FirTalos.hostedBackend stringEqMod.program #[`eqStr] `eqStr) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget stringEqMod) := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨hAcc, hEmpty, hOps, hOrdEq⟩ := stringEqMod_checks_decomp checked compiled h.compiled
  refine zeroPosRead_meetsContract (Ext := fun n => n = ``String.decEq)
    (fun n hn => .inr (.inr (.inr (.inl hn)))) artifact h hAcc hEmpty (.inl rfl)
    (fun f d found attr ext => by
      obtain ⟨rfl, _, _⟩ := stringEqMod_extern_only found ext; rfl)
    (scalarPrimitives.admissible stringEqMod)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun f d found attr ext => (stringEqMod_extern_only found ext).1)
    hOps
    (fun ⟨d, found, attr, ext⟩ => absurd (stringEqMod_extern_only found ext).1 (by decide))
    (fun ⟨d, found, attr, ext⟩ => absurd (stringEqMod_extern_only found ext).1 (by decide))
    (fun ⟨d, found, attr, ext⟩ => absurd (stringEqMod_extern_only found ext).1 (by decide))
    (fun _ ⟨_, found, _, ext⟩ k => (stringEqMod_extern_only found ext).1 ▸ hOrdEq k)
    ?_ ?_
  · -- TypedScalarHandled for stringEqMod
    intro input legal n st hAt f args hCall q hDisp hTyped
    obtain ⟨v0, v1, hArgs, hC0, hC1, hLiveOf⟩ := stringEqMod_legal_args legal
    obtain ⟨h0, h1, h2, h3⟩ := stringEqMod_atTime_three (src := scalarPrimitives.meaning) hArgs hC0 hC1
    have hExtName : f = ``String.decEq := by
      rcases hDisp with ⟨_, d, hFind, hVal, _⟩
      exact (stringEqMod_extern_only hFind hVal).1
    subst hExtName
    cases n with
    | zero => rw [h0] at hAt; cases hAt; cases hCall
    | succ n =>
      cases n with
      | zero => rw [h1] at hAt; cases hAt; cases hCall
      | succ n =>
        cases n with
        | zero => rw [h2] at hAt; cases hAt; cases hCall
        | succ n =>
          cases n with
          | zero =>
            rw [h3] at hAt; cases hAt; cases hCall
            let q0 : Spec.Request .bits32 :=
              ⟨``String.decEq, stringEqParams, .scalar .uint8, #[v0, v1], false, ⟨[]⟩, .owned⟩
            have hQ : q = q0 := by
              rcases hDisp with ⟨hName, d, hFind, hVal, hPs, hRes, hPub, hMode, env, hBind, hCanon⟩
              have ⟨_, hD, hAttr⟩ := stringEqMod_extern_only hFind hVal
              subst hD
              have hEnv : env = [(⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)] := by
                change Spec.bindParams [] stringEqParams #[v0, v1] = .ok env at hBind
                rw [stringEqMod_bindParams hC0 hC1] at hBind
                exact (Except.ok.inj hBind).symm
              subst hEnv
              obtain ⟨hL0, hL1⟩ := stringEqMod_lookup_x v0 v1
              have hXs : q.args = #[v0, v1] := by
                change stringEqParams.mapM
                  (fun (p : Spec.Param) =>
                    Spec.need (([(⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)] : Spec.Env .bits32).lookup p.fvarId)) =
                  .ok q.args at hCanon
                have hEq : stringEqParams.mapM
                    (fun (p : Spec.Param) =>
                      Spec.need (([(⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)] : Spec.Env .bits32).lookup p.fvarId)) =
                    .ok #[v0, v1] := by
                  rw [Array.mapM_eq_mapM_toList]
                  simp [stringEqParams, hL0, hL1, Spec.need, bind, Except.bind, pure, Except.pure]
                rw [hEq] at hCanon
                exact (Except.ok.inj hCanon).symm
              have hRt : q.result = .scalar .uint8 :=
                Option.some.inj (hRes.symm.trans ofExpr_uint8')
              cases q with
              | mk qn qp qr qa qpub qat qrm =>
                simp only [q0] at hName hPs hRt hXs hPub hMode hAttr ⊢
                subst hName; subst hPs; subst hRt; subst hXs; subst hAttr
                have hPub' : qpub = false := by
                  simpa [stringEqMod, Spec.Module.ofProgram] using hPub.symm
                have hMode' : qrm = .owned := by
                  simpa [stringEqMod, Spec.Module.ofProgram, Spec.resultModeFor] using hMode.symm
                subst hPub'; subst hMode'; rfl
            subst hQ
            have hAdm01 : Spec.ArgType.admits input.rt.heap v0 .string = true ∧
                Spec.ArgType.admits input.rt.heap v1 .string = true := by
              unfold Spec.Request.typed at hTyped
              simp only [q0, Spec.argTypes, Spec.provedIndex, Bool.false_or, Bool.and_eq_true] at hTyped
              have hAll := hTyped.1.2
              change ([Spec.ArgType.string, .string].zip [v0, v1]).all
                (fun (t, v) => t.admits input.rt.heap v) = true at hAll
              simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
              exact ⟨hAll.1, hAll.2.1⟩
            obtain ⟨l0, c0, s0, hV0, hCell0, hObj0⟩ := admits_string' hAdm01.1
            obtain ⟨l1, c1, s1, hV1, hCell1, hObj1⟩ := admits_string' hAdm01.2
            have hLive := hLiveOf l0 c0 s0 l1 c1 s1 hV0 hCell0 hObj0 hV1 hCell1 hObj1
            obtain ⟨b', hMean⟩ := stringPair_typed_meaning (q := q0) (h := input.rt.heap)
              (w := input.rt.world) (.inl rfl) rfl rfl rfl ⟨_, _, rfl, rfl, rfl⟩ hTyped hLive
            exact ⟨rfl, _, _, _, _, hMean⟩
          | succ m =>
            let sc : Spec.Scope .bits32 :=
              { env := [(⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)],
                joins := [], result := some (.scalar .uint8) }
            let q0 : Spec.Request .bits32 :=
              ⟨``String.decEq, stringEqParams, .scalar .uint8, #[v0, v1], false, ⟨[]⟩, .owned⟩
            cases hT0 : q0.typed input.rt.heap with
            | false =>
              have hStep4 : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
                  (Spec.start stringEqMod `eqStr input.args input.rt) 4 = .inl (.goesWrong input.rt.trace) := by
                rw [show (4 : Nat) = 3 + 1 from rfl, Spec.atTime, h3]
                simp only [Spec.step, Spec.advance]
                rw [stringEqMod_call_step hC0 hC1, Spec.external_untyped hT0]
                rfl
              have hStopped := atTime_stopped' hStep4 m
              rw [show m + 1 + 1 + 1 + 1 = m + 4 by omega, hStopped] at hAt; cases hAt
            | true =>
              have hAdm01 : Spec.ArgType.admits input.rt.heap v0 .string = true ∧
                  Spec.ArgType.admits input.rt.heap v1 .string = true := by
                unfold Spec.Request.typed at hT0
                simp only [q0, Spec.argTypes, Spec.provedIndex, Bool.false_or, Bool.and_eq_true] at hT0
                have hAll := hT0.1.2
                change ([Spec.ArgType.string, .string].zip [v0, v1]).all
                  (fun (t, v) => t.admits input.rt.heap v) = true at hAll
                simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
                exact ⟨hAll.1, hAll.2.1⟩
              obtain ⟨l0, c0, s0, hV0, hCell0, hObj0⟩ := admits_string' hAdm01.1
              obtain ⟨l1, c1, s1, hV1, hCell1, hObj1⟩ := admits_string' hAdm01.2
              have hLive := hLiveOf l0 c0 s0 l1 c1 s1 hV0 hCell0 hObj0 hV1 hCell1 hObj1
              obtain ⟨byte, rt', _, _, hS4, hS5, hS6, res, hS7⟩ :=
                stringEqMod_trace_from_decEq (sc := sc) rfl hC0 hC1 hLive hT0
              have h4 : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
                  (Spec.start stringEqMod `eqStr input.args input.rt) 4 =
                  .inr ⟨.ret (.scalar (.uint8 byte)) .owned, [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], rt'⟩ := by
                rw [show (4 : Nat) = 3 + 1 from rfl, Spec.atTime, h3]; exact hS4
              have h5 : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
                  (Spec.start stringEqMod `eqStr input.args input.rt) 5 =
                  .inr ⟨.code { sc with env := (⟨`y⟩, .scalar (.uint8 byte)) :: sc.env } (.return ⟨`y⟩), [], rt'⟩ := by
                rw [show (5 : Nat) = 4 + 1 from rfl, Spec.atTime, h4]; exact hS5
              have h6 : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
                  (Spec.start stringEqMod `eqStr input.args input.rt) 6 =
                  .inr ⟨.ret (.scalar (.uint8 byte)) .owned, [], rt'⟩ := by
                rw [show (6 : Nat) = 5 + 1 from rfl, Spec.atTime, h5]; exact hS6
              have h7 : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
                  (Spec.start stringEqMod `eqStr input.args input.rt) 7 =
                  .inl (.terminates rt'.trace rt'.world res) := by
                rw [show (7 : Nat) = 6 + 1 from rfl, Spec.atTime, h6]; exact hS7
              cases m with
              | zero => rw [h4] at hAt; cases hAt; cases hCall
              | succ m =>
                cases m with
                | zero => rw [h5] at hAt; cases hAt; cases hCall
                | succ m =>
                  cases m with
                  | zero => rw [h6] at hAt; cases hAt; cases hCall
                  | succ k =>
                    have hStopped := atTime_stopped' h7 k
                    rw [show k + 1 + 1 + 1 + 1 + 1 + 1 + 1 = k + 7 by omega, hStopped] at hAt; cases hAt
  · -- ScalarWitnessTransfer for stringEqMod (direct 7-step execution; heap is unchanged!)
    intro input init legal _ _ prims other _ _ small
    obtain ⟨v0, v1, hArgs, hC0, hC1, hLiveOf⟩ := stringEqMod_legal_args legal
    obtain ⟨h0, h1, h2, h3⟩ := stringEqMod_atTime_three (src := scalarPrimitives.meaning) hArgs hC0 hC1
    obtain ⟨_, _, _, h3Other⟩ := stringEqMod_atTime_three (src := other) hArgs hC0 hC1
    let sc : Spec.Scope .bits32 :=
      { env := [(⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)],
        joins := [], result := some (.scalar .uint8) }
    let q0 : Spec.Request .bits32 :=
      ⟨``String.decEq, stringEqParams, .scalar .uint8, #[v0, v1], false, ⟨[]⟩, .owned⟩
    have hTyped : q0.typed input.rt.heap = true := by
      cases hT : q0.typed input.rt.heap with
      | true => rfl
      | false =>
        exfalso
        have hBad : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) other
            (Spec.start stringEqMod `eqStr input.args input.rt) 4 = .inl (.goesWrong input.rt.trace) := by
          rw [show (4 : Nat) = 3 + 1 from rfl, Spec.atTime, h3Other]
          simp only [Spec.step, Spec.advance]
          rw [stringEqMod_call_step hC0 hC1, Spec.external_untyped hT]
          rfl
        exact small.1 4 input.rt.trace hBad
    have hAdm01 : Spec.ArgType.admits input.rt.heap v0 .string = true ∧
        Spec.ArgType.admits input.rt.heap v1 .string = true := by
      unfold Spec.Request.typed at hTyped
      simp only [q0, Spec.argTypes, Spec.provedIndex, Bool.false_or, Bool.and_eq_true] at hTyped
      have hAll := hTyped.1.2
      change ([Spec.ArgType.string, .string].zip [v0, v1]).all
        (fun (t, v) => t.admits input.rt.heap v) = true at hAll
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
      exact ⟨hAll.1, hAll.2.1⟩
    obtain ⟨l0, c0, s0, hV0, hCell0, hObj0⟩ := admits_string' hAdm01.1
    obtain ⟨l1, c1, s1, hV1, hCell1, hObj1⟩ := admits_string' hAdm01.2
    have hLive := hLiveOf l0 c0 s0 l1 c1 s1 hV0 hCell0 hObj0 hV1 hCell1 hObj1
    obtain ⟨byte, rt', hHeapEq, ⟨ev, hTraceEq, hEvName, hEvRep⟩, hS4, hS5, hS6, res, hS7⟩ :=
      stringEqMod_trace_from_decEq (sc := sc) rfl hC0 hC1 hLive hTyped
    have h4 : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        (Spec.start stringEqMod `eqStr input.args input.rt) 4 =
        .inr ⟨.ret (.scalar (.uint8 byte)) .owned, [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], rt'⟩ := by
      rw [show (4 : Nat) = 3 + 1 from rfl, Spec.atTime, h3]; exact hS4
    have h5 : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        (Spec.start stringEqMod `eqStr input.args input.rt) 5 =
        .inr ⟨.code { sc with env := (⟨`y⟩, .scalar (.uint8 byte)) :: sc.env } (.return ⟨`y⟩), [], rt'⟩ := by
      rw [show (5 : Nat) = 4 + 1 from rfl, Spec.atTime, h4]; exact hS5
    have h6 : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        (Spec.start stringEqMod `eqStr input.args input.rt) 6 =
        .inr ⟨.ret (.scalar (.uint8 byte)) .owned, [], rt'⟩ := by
      rw [show (6 : Nat) = 5 + 1 from rfl, Spec.atTime, h5]; exact hS6
    have h7 : Spec.atTime stringEqMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        (Spec.start stringEqMod `eqStr input.args input.rt) 7 =
        .inl (.terminates rt'.trace rt'.world res) := by
      rw [show (7 : Nat) = 6 + 1 from rfl, Spec.atTime, h6]; exact hS7
    have hTerm := atTime_stopped' h7
    have hHeapLe : heapBytes input.rt.heap ≤ floorBytes :=
      small.heap (n := 0) (s := Spec.start stringEqMod `eqStr input.args input.rt) rfl
    have hTr0 : traceBytes input.rt.trace = 0 := by rw [legal.trace]; rfl
    have hRep0 : reportBytes stringEqMod input.rt.trace = 0 := by rw [legal.trace]; rfl
    have hTr1 : traceBytes rt'.trace = 0 := by
      rw [hTraceEq, legal.trace]
      change 0 + reservedBytes ev.name ev.args = 0
      rw [hEvName]
      simp [reservedBytes, slotBytes]
    have hRep1 : reportBytes stringEqMod rt'.trace = 0 := by
      rw [hTraceEq, legal.trace]
      have hNotPub : Spec.isPublic stringEqMod ev = false := by
        unfold Spec.isPublic
        rw [hEvRep, hEvName, stringEqMod_find_decEq]
        decide
      simp [reportBytes, Spec.publicTrace, hNotPub]
    refine ⟨?_, ?_⟩
    · intro n tr hWrong
      have hSplit : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n ≥ 7 := by omega
      rcases hSplit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hGe
      · rw [h0] at hWrong; cases hWrong
      · rw [h1] at hWrong; cases hWrong
      · rw [h2] at hWrong; cases hWrong
      · rw [h3] at hWrong; cases hWrong
      · rw [h4] at hWrong; cases hWrong
      · rw [h5] at hWrong; cases hWrong
      · rw [h6] at hWrong; cases hWrong
      · rw [show n = (n - 7) + 7 by omega, hTerm (n - 7)] at hWrong; cases hWrong
    · intro n s hReach
      have hSplit : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n ≥ 7 := by omega
      rcases hSplit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hGe
      · rw [h0] at hReach; cases hReach
        exact ⟨by simpa [hTr0] using hHeapLe, by simp [floorDepth], by rw [hRep0]; decide⟩
      · rw [h1] at hReach; cases hReach
        exact ⟨by simpa [hTr0] using hHeapLe, by simp [floorDepth], by rw [hRep0]; decide⟩
      · rw [h2] at hReach; cases hReach
        exact ⟨by simpa [hTr0] using hHeapLe, by simp [floorDepth], by rw [hRep0]; decide⟩
      · rw [h3] at hReach; cases hReach
        exact ⟨by simpa [hTr0] using hHeapLe, by simp [floorDepth], by rw [hRep0]; decide⟩
      · rw [h4] at hReach; cases hReach
        exact ⟨by simpa [hHeapEq, hTr1] using hHeapLe, by simp [floorDepth], by rw [hRep1]; decide⟩
      · rw [h5] at hReach; cases hReach
        exact ⟨by simpa [hHeapEq, hTr1] using hHeapLe, by simp [floorDepth], by rw [hRep1]; decide⟩
      · rw [h6] at hReach; cases hReach
        exact ⟨by simpa [hHeapEq, hTr1] using hHeapLe, by simp [floorDepth], by rw [hRep1]; decide⟩
      · rw [show n = (n - 7) + 7 by omega, hTerm (n - 7)] at hReach; cases hReach

end FirTalos.Binary.StringReadContractAll
