import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.ResidentString
import Fir.Wasm.Emit.ResidentByteArray
import FirTalos.Binary.ExternalOperations
import FirTalos.Binary.ExternalLiveGuard
import FirTalos.Binary.ExternalCombined
import FirTalos.Binary.ExternalOracleBridge
import FirTalos.Binary.ReadWriteOpsPlaced
import FirTalos.ResidentArrayReads

/-!
# Resident `String` and `ByteArray` non-allocating read externals

Audit and binary-linking refinement for the non-allocating read-only
operations in `Fir.Compiler.Primitives.stringTable`, emitted by
`Fir.Wasm.Emit.ResidentString` and `Fir.Wasm.Emit.ResidentByteArray`.

## Classification of `stringTable` read-only entries

1. **Zero-dependency trusted `ByteArray` reads (`.byteArraysTrustedAvailable`):**
   - `ByteArray.size` (`sizeFunctionFor .trusted`): non-allocating, no helper calls,
     no scratch memory, no `CanonicalHeaders` needed. Plugs directly into
     `ExternalSlots.Installs`, `ExternalSlots.HelperFacts`, and
     `ScalarHelperOperation` over `liveTarget`.
   - `ByteArray.uget` (`ugetFunctionFor .trusted .trusted ...`): non-allocating,
     no helper calls, no scratch memory, no `CanonicalHeaders` needed. Plugs
     directly into `ExternalSlots.Installs`, `ExternalSlots.HelperFacts`, and
     `ScalarHelperOperation` over `liveTarget`.
2. **Multi-helper `ResidentString` non-allocating reads (`.stringOperations` /
   `.stringOperationsAvailable`) and `ByteArray.get` (`.byteArraysTrustedAvailable`):**
   - `String.compare`, `String.decEq`, `String.decidableLT`: non-allocating byte-wise
     comparison (`String.decEq` and `String.decidableLT` retype through 4-byte scratch
     at address 0 and restore it identically). Require `CanonicalFrom 0` via
     `ResidentString.validateFunction` and `Kept` callee helpers.
   - `String.utf8ByteSize`, `String.length`: conditionally non-allocating — on any
     `.tagged`-returning call admitted by `leafHost`, the result is `≤ 2^31 - 1`, so
     `ResidentNumeric.makeNaturalName` takes the immediate branch without allocating.
   - `String.getUTF8Byte`, `String.decodeChar`, `ByteArray.get`: non-allocating reads
     taking a `Nat` index; immediate indices (`< 2^31`) decode without heap reads.
3. **Blocked by genuine semantic bug (`FIR-BUG-wasm-none-string-pos-multilimb-nat`)
   and/or allocating:**
   - `String.Pos.Raw.isValid`, `String.Pos.Raw.get`: non-allocating in `stringTable`,
     but `ResidentString.rawIsValidFunction` and `rawGetFunction` call the one-limb
     `ResidentNumeric.validateNaturalName` and trap (`unreachable`) on valid multi-limb
     `Nat` positions (`≥ 2^64`).
   - `String.Pos.Raw.next`, `String.Pos.Raw.prev`: allocating for positions `≥ 2^31 - 1`
     (returning heap `Natural` via `makeNatural32Name` / `ResidentBigNumeric`), and also
     affected by `FIR-BUG-wasm-none-string-pos-multilimb-nat`.
   - `String.Pos.Raw.extract`, `ByteArray.emptyWithCapacity`: allocating constructors.
-/

set_option autoImplicit false

namespace FirTalos.Binary.LinkerStringRead

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.Linking FirTalos.Linking.Headroom FirTalos.ResidentArrayReads
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots FirTalos.Binary.HelperStays
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (Code Free Falls flows flowsOne bind_ok regl reglOne)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private checkedCalls trustedCalls
  sizeFunctionFor ugetFunctionFor getFunctionFor functionsFor
  selectedInternalHelperNames
  decodeUSizeOffset decodeProofNaturalIndex
  dataAddress validateByteArrayInput retypeRaw
  sourceParam indexParam proofParam sizeLocal indexLocal rawLocal savedScratchLocal taggedResultLocal
  equalsConst trapWhenTrue trapUnlessTrue u32
  from Fir.Wasm.Emit.ResidentByteArray

open private applyStep isTailCallStep from Fir.Wasm.Emit.ResidentLinker
open private resolveImports resolveImports_cons_external_eq_ok resolveImports_cons_runtime_eq_ok
  from FirTalos.ConcreteResolver

/-! ## Section 1: Canonical live-call oracle & shared external-call infrastructure -/

/-- Live source arguments together with canonical live object headers (`CanonicalFrom 0`),
as established by `BinaryBlocks` and preserved across resident heap transitions. -/
def CanonicalLiveCall (m : Spec.Module) (tables : ClosureTables) (n : Name)
    (args : Array ConcreteValue) (s : MemoryState) : Prop :=
  ∃ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (am : AddrMap),
    n = q.name ∧ q.wellFormed m ∧ LiveArgs h q.args ∧
    MemRel true tables h s am ∧ CanonicalFrom 0 h s am ∧
    TraceRel (SpecValueRel am) args q.args

/-- Target oracle guarded by `CanonicalLiveCall`, analogous to `liveTarget`. -/
noncomputable def canonicalLiveTarget (m : Spec.Module) (tables : ClosureTables)
    (tgt : TargetOracle) : TargetOracle := by
  classical
  exact fun n args s w =>
    if CanonicalLiveCall m tables n args s then tgt n args s w
    else .refuse "no related canonical live arguments"

theorem CanonicalLiveCall.toLiveCall {m : Spec.Module} {tables : ClosureTables}
    {n : Name} {args : Array ConcreteValue} {s : MemoryState}
    (h : CanonicalLiveCall m tables n args s) : LiveCall m tables n args s := by
  obtain ⟨q, hp, am, rfl, wf, live, mem, _, vals⟩ := h
  exact ⟨q, hp, am, rfl, wf, live, mem, vals⟩

theorem call_of_canonicalLive {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {req : ConcreteExternalRequest} {rt : ConcreteRuntimeState}
    {resp : ConcreteExternalResponse}
    (ok : (hostedServices.externals (canonicalLiveTarget m tables tgt)).call req rt = .ok resp) :
    (hostedServices.externals tgt).call req rt = .ok resp := by
  cases panic : req.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using ok
  | false =>
      by_cases pass : CanonicalLiveCall m tables req.name
          (req.args.map ConcreteValue.ofLaneValue) rt.heap
      · simpa only [hostedServices, panic, ExternalOracleReply, canonicalLiveTarget, pass,
          ↓reduceIte] using ok
      · simp [hostedServices, panic, ExternalOracleReply, canonicalLiveTarget, pass] at ok

theorem canonicalLive_cursorGrow {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {Ext : Name → Prop} (grows : ExternalCallCursorGrow Ext (hostedServices.externals tgt)) :
    ExternalCallCursorGrow Ext (hostedServices.externals (canonicalLiveTarget m tables tgt)) := by
  intro req rt resp member ok
  exact grows member (call_of_canonicalLive ok)

theorem canonicalLive_observe_none {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {e : ConcreteExternalEvent} (silent : hostedServices.observe tgt e = none) :
    hostedServices.observe (canonicalLiveTarget m tables tgt) e = none := by
  cases panic : e.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using silent
  | false =>
      by_cases pass : CanonicalLiveCall m tables e.name
          (e.args.map ConcreteValue.ofLaneValue) e.heapBefore
      · simpa only [hostedServices, panic, canonicalLiveTarget, pass, ↓reduceIte] using silent
      · simp [hostedServices, panic, canonicalLiveTarget, pass]

theorem canonicalLive_of_return {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {a a' : Store Host} {op : ExternalOperation} {kind : AbiKind}
    {args vs : List Wasm.Value} {lanes : List LaneValue}
    (pinned : a.host.externals = hostedServices.externals (canonicalLiveTarget m tables tgt))
    (ordinary : op.isPanicCore = false)
    (decoded : decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes)
    (ran : (externalFn op kind).invoke a args = .Return vs a') :
    CanonicalLiveCall m tables op.name (lanes.toArray.map ConcreteValue.ofLaneValue)
      a.host.runtime.heap := by
  by_contra bad
  have refused : a.host.externals.call (concreteExternalRequest op kind lanes.toArray)
      a.host.runtime =
      .error (.source (.externalFailure op.name "no related canonical live arguments")) := by
    rw [pinned]
    simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true,
      ↓reduceIte, ExternalOracleReply, canonicalLiveTarget, bad]
  simp [externalFn, externalStep, decoded, ConcreteExternalImpl.invoke, refused, trap] at ran

/-- `CanonicalFrom 0` transports across `Mirrors start s t` on every live object. -/
theorem canonicalFrom_mirrors {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {start : Nat}
    (view : Mirrors start s t) (rel : HeapRel tables h s am)
    (free : Blocks s.released h s am) (canon : CanonicalFrom 0 h s am) :
    CanonicalFrom 0 h t am where
  cursor := Nat.zero_le _
  header l c a hdr atCell alive map readT := by
    obtain ⟨a', map', _, hdrS, readS, _, _, _⟩ := rel.live l c atCell alive
    cases map.symm.trans map'
    have hLeast := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdrS readS).2.2.2.1
    have hExt := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdrS readS).2.2.2.2.2
    have hBytes : ∀ off, a.value ≤ off → off < a.value + headerBytes →
        t.memory.readByte off = s.memory.readByte off := fun off lo hi =>
      readByte_of_get (view.bytes off (view.own free atCell alive map readS lo (by omega))
        (by omega)) (by omega)
    have hSame := readLiveHeader_of_bytes_eq view.size readS hBytes
    cases hSame.symm.trans readT
    obtain ⟨_, exactS, zeroP⟩ := canon.header l c a hdr atCell alive map readS
    exact ⟨Nat.zero_le _, exactWords_of_bytes_eq exactS hBytes, zeroP⟩

/-! ### Resolving external imports in `resolveHostsIn` -/

private theorem resolveImports_external_at {reuse : Hosting} {index : Nat}
    {imports : List Fir.Wasm.Import} {resolved : List FirTalos.Concrete.ResolvedHost} {k : Nat}
    {srcImp : Fir.Wasm.Import} {name : Name} {rKind : AbiKind}
    (hRes : resolveImports reuse index imports = .ok resolved)
    (hAt : imports[k]? = some srcImp)
    (hKey : srcImp.key = .external name)
    (hResults : srcImp.signature.results = #[rKind]) :
    ∃ (types : ExternalTypes),
      srcImp.externalTypes? = some types ∧
      types.params.size = srcImp.signature.params.size ∧
      let op : ExternalOperation := {
        name
        signature := srcImp.signature
        paramTypes := types.params
        resultType := types.result
        isPanicCore := types.isPanicCore }
      resolved[k]? = some {
        key := .external name
        function := externalFn op rKind } := by
  induction imports generalizing index resolved k with
  | nil => simp at hAt
  | cons hd tl ih =>
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
          subst hAt
          have hStep := resolveImports_cons_external_eq_ok hKey hRes
          obtain ⟨types, resOpt, tail, hTypes, hResArr, hParams, hTail, hEq⟩ := hStep
          rw [hResults] at hResArr
          cases resOpt with
          | none => simp at hResArr
          | some rk =>
              have hRk : rk = rKind := by simpa using hResArr.symm
              subst hRk
              subst hEq
              exact ⟨types, hTypes, hParams, by simp [hKey]⟩
      | succ k' =>
          simp only [List.getElem?_cons_succ] at hAt
          cases hHdKey : hd.key with
          | runtime op =>
              obtain ⟨_, _, _, _, hTail, hEq⟩ := resolveImports_cons_runtime_eq_ok hHdKey hRes
              have hRec := ih hTail hAt
              rw [hEq]
              exact hRec
          | external extName =>
              obtain ⟨_, _, _, _, _, _, hTail, hEq⟩ := resolveImports_cons_external_eq_ok hHdKey hRes
              have hRec := ih hTail hAt
              rw [hEq]
              exact hRec

theorem resolveHostsIn_external_at {reuse : Hosting} {source : Fir.Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {l : Nat} {srcImp : Fir.Wasm.Import} {name : Name}
    {rKind : AbiKind}
    (resolved : resolveHostsIn reuse source = .ok hosts)
    (srcAt : source.imports[l]? = some srcImp)
    (key : srcImp.key = .external name)
    (results : srcImp.signature.results = #[rKind]) :
    ∃ (types : ExternalTypes),
      srcImp.externalTypes? = some types ∧
      types.params.size = srcImp.signature.params.size ∧
      let op : ExternalOperation := {
        name
        signature := srcImp.signature
        paramTypes := types.params
        resultType := types.result
        isPanicCore := types.isPanicCore }
      hosts.env.funcs[l]? = some (externalFn op rKind) := by
  unfold resolveHostsIn at resolved
  cases hVal : Fir.Wasm.validateModule source with
  | error e =>
      simp [hVal, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at resolved
  | ok _ =>
      simp only [hVal, Bind.bind, Except.bind, pure, Except.pure] at resolved
      cases hImp : resolveImports reuse 0 source.imports.toList with
      | error e => simp [hImp] at resolved
      | ok rs =>
          simp only [hImp, Except.ok.injEq] at resolved
          subst resolved
          have hAtList : source.imports.toList[l]? = some srcImp := by
            simpa [Array.getElem?_toList] using srcAt
          obtain ⟨types, hTypes, hParams, hAtR⟩ :=
            resolveImports_external_at hImp hAtList key results
          refine ⟨types, hTypes, hParams, ?_⟩
          simp [FirTalos.Concrete.ResolvedHosts.env, hAtR]

/-! ### Non-exhaustion & silent observation for non-allocating `stringTable` targets -/

private theorem decodePhysicalLane_error_not_runtime {kind : AbiKind} {v : Wasm.Value}
    {f : HostFailure} (h : decodePhysicalLane kind v = .error f) :
    ∀ t, f ≠ .runtime t := by
  unfold decodePhysicalLane at h
  cases hTy : kind.valueType <;> rw [hTy] at h <;> cases v <;> simp at h <;>
    (subst h; intro t hEq; cases hEq)

private theorem decodePhysicalLanes_error_not_runtime {idx : Nat} {ks : List AbiKind}
    {args : List Wasm.Value} {f : HostFailure}
    (h : decodePhysicalLanes idx ks args = .error f) :
    ∀ t, f ≠ .runtime t := by
  induction ks generalizing idx args with
  | nil =>
      cases args with
      | nil => simp [decodePhysicalLanes] at h
      | cons _ _ =>
          simp only [decodePhysicalLanes, Except.error.injEq] at h
          subst h; intro t hEq; cases hEq
  | cons k ks' ih =>
      cases args with
      | nil =>
          simp only [decodePhysicalLanes, Except.error.injEq] at h
          subst h; intro t hEq; cases hEq
      | cons a args' =>
          simp only [decodePhysicalLanes] at h
          cases h0 : decodePhysicalLane k a with
          | error e =>
              rw [h0] at h
              cases e with
              | laneMismatch _ _ =>
                  cases h; intro t hEq; cases hEq
              | _ =>
                  cases h; exact decodePhysicalLane_error_not_runtime h0
          | ok x =>
              rw [h0] at h
              cases hRest : decodePhysicalLanes (idx + 1) ks' args' with
              | error e =>
                  simp only [hRest, Bind.bind, Except.bind] at h
                  cases h; exact ih hRest
              | ok xs => simp [hRest, pure, Except.pure, Bind.bind, Except.bind] at h

/-- When a target oracle never returns `.exhausted` on `name` (for `op.isPanicCore = false`),
a trapping call to `externalFn op rKind` cannot satisfy `HostedExhausted`. -/
theorem externalFn_trap_not_exhausted {tgt : TargetOracle} {op : ExternalOperation}
    {rKind : AbiKind} {a a' : Store Host} {args : List Wasm.Value} {msg : String}
    (pinned : a.host.externals = hostedServices.externals tgt)
    (ordinary : op.isPanicCore = false)
    (noExhaust : ∀ xs s w e, tgt op.name xs s w ≠ .exhausted e)
    (trapped : (externalFn op rKind).invoke a args = .Trap a' msg) :
    ¬ HostedExhausted a' := by
  change externalStep op rKind a args = .Trap a' msg at trapped
  unfold externalStep at trapped
  cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
  | error f =>
      rw [hDec] at trapped
      cases trapped
      intro hEx
      rcases hEx with ⟨_, hFail⟩ | ⟨_, hFail⟩
      · exact decodePhysicalLanes_error_not_runtime hDec _ (Option.some.inj hFail)
      · exact decodePhysicalLanes_error_not_runtime hDec _ (Option.some.inj hFail)
  | ok lanes =>
      rw [hDec] at trapped
      dsimp only at trapped
      cases hInv : a.host.externals.invoke (concreteExternalRequest op rKind lanes.toArray)
          a.host.runtime with
      | ok pair =>
          rw [hInv] at trapped
          cases hEqTy : pair.2.valueType == rKind.valueType with
          | true => simp [hEqTy] at trapped
          | false =>
              simp only [hEqTy, Bool.false_eq_true, ↓reduceIte] at trapped
              cases trapped
              intro hEx
              rcases hEx with ⟨_, hFail⟩ | ⟨_, hFail⟩ <;> cases hFail
      | error err =>
          rw [hInv] at trapped
          cases trapped
          intro hEx
          unfold ConcreteExternalImpl.invoke at hInv
          cases hCall : a.host.externals.call (concreteExternalRequest op rKind lanes.toArray)
              a.host.runtime with
          | error callErr =>
              simp only [hCall, Bind.bind, Except.bind, Except.error.injEq] at hInv
              subst callErr
              rw [pinned] at hCall
              simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true,
                ↓reduceIte, ExternalOracleReply] at hCall
              cases hTgt : tgt op.name (lanes.toArray.map ConcreteValue.ofLaneValue)
                  a.host.runtime.heap a.host.runtime.world with
              | ok x mem' w' ev => rw [hTgt] at hCall; cases hCall
              | refuse r =>
                  rw [hTgt] at hCall
                  cases hCall
                  rcases hEx with ⟨_, hFail⟩ | ⟨_, hFail⟩ <;>
                    simp [ConcreteError.toTrap] at hFail
              | panic msg' =>
                  rw [hTgt] at hCall
                  cases hCall
                  rcases hEx with ⟨_, hFail⟩ | ⟨_, hFail⟩ <;>
                    simp [ConcreteError.toTrap] at hFail
              | exhausted e => exact noExhaust _ _ _ _ hTgt
          | ok resp => simp [hCall, Bind.bind, Except.bind, pure, Except.pure] at hInv

/-- `leafHost mod scalarTable` never exhausts on a name whose `leafTable` entry
never produces `.leaf` (given the module's declared result type). -/
theorem scalarExternalTarget_noExhaust_of_nonLeaf {mod : Spec.Module} {name : Name}
    (nonLeaf : ∀ args c, scalarTable name args = some c →
      ((ImpureType.ofExpr? ((mod.program.findDecl? name).map (·.type) |>.getD default)).any
        (hasType c)) = true → ∀ o, c ≠ .leaf o) :
    ∀ xs s w e, scalarExternalTarget mod name xs s w ≠ .exhausted e := by
  intro xs s w e hEx
  unfold scalarExternalTarget withPublicHost at hEx
  split at hEx
  · cases hEx
  · unfold leafHost at hEx
    cases hDecl : mod.program.findDecl? name with
    | none => simp [hDecl] at hEx
    | some d =>
        simp only [hDecl] at hEx
        split at hEx
        · cases hTbl : (contentsAt s d.params xs).bind (scalarTable name) with
          | none => simp [hTbl] at hEx
          | some c =>
              simp only [hTbl] at hEx
              split at hEx
              · next hCond =>
                  rw [Bool.and_eq_true] at hCond
                  cases hC : c with
                  | erased => simp [hC, answer] at hEx
                  | scalar x => simp [hC, answer] at hEx
                  | tagged n p => simp [hC, answer] at hEx
                  | leaf o =>
                      obtain ⟨args, _, hRun⟩ := Option.bind_eq_some_iff.mp hTbl
                      rw [hC] at hRun hCond
                      have hType : (ImpureType.ofExpr?
                          ((mod.program.findDecl? name).map (·.type) |>.getD default)).any
                          (hasType (.leaf o)) = true := by
                        simpa [hDecl] using hCond.2
                      exact nonLeaf args (.leaf o) hRun hType o rfl
              · cases hEx
        · cases hEx

theorem liveTarget_noExhaust {mod : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {name : Name} (h : ∀ xs s w e, tgt name xs s w ≠ .exhausted e) :
    ∀ xs s w e, liveTarget mod tables tgt name xs s w ≠ .exhausted e := by
  intro xs s w e hEx
  unfold liveTarget at hEx
  split at hEx
  · exact h xs s w e hEx
  · cases hEx

theorem canonicalLiveTarget_noExhaust {mod : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {name : Name} (h : ∀ xs s w e, tgt name xs s w ≠ .exhausted e) :
    ∀ xs s w e, canonicalLiveTarget mod tables tgt name xs s w ≠ .exhausted e := by
  intro xs s w e hEx
  unfold canonicalLiveTarget at hEx
  split at hEx
  · exact h xs s w e hEx
  · cases hEx

private theorem valueType_eq_of_beq {a b : Fir.Wasm.ValueType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem resultMode_eq_of_beq {a b : Spec.ResultMode} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Unpack a returning `externalFn` call over `hostedServices.externals tgt` (non-panic). -/
theorem externalFn_return_decomp {tgt : TargetOracle} {op : ExternalOperation}
    {rKind : AbiKind} {a a' : Store Host} {args vs : List Wasm.Value}
    (pinned : a.host.externals = hostedServices.externals tgt)
    (ordinary : op.isPanicCore = false)
    (ran : (externalFn op rKind).invoke a args = .Return vs a') :
    ∃ (lanes : List LaneValue) (res : ConcreteValue) (mem' : MemoryState)
      (w' : Nat) (ev : Option Observed),
      decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes ∧
      tgt op.name (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev ∧
      res.toLaneValue.valueType = rKind.valueType ∧
      vs = [physicalOfLane res.toLaneValue] ∧
      let req := concreteExternalRequest op rKind lanes.toArray
      let resp : ConcreteExternalResponse := {
        value := res.toLaneValue
        heap := mem'
        world := w' }
      a' = replaceRuntime a (a.host.runtime.applyExternalResponse req resp) := by
  change externalStep op rKind a args = .Return vs a' at ran
  unfold externalStep at ran
  cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
  | error _ => simp [hDec, trap] at ran
  | ok lanes =>
      rw [hDec] at ran
      dsimp only at ran
      unfold ConcreteExternalImpl.invoke at ran
      cases hCall : a.host.externals.call (concreteExternalRequest op rKind lanes.toArray)
          a.host.runtime with
      | error _ => simp [hCall, trap] at ran
      | ok resp =>
          simp only [hCall, Bind.bind, Except.bind, pure, Except.pure] at ran
          split at ran
          · next hTy =>
              cases ran
              rw [pinned] at hCall
              simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true,
                ↓reduceIte, ExternalOracleReply] at hCall
              cases hTgt : tgt op.name (lanes.toArray.map ConcreteValue.ofLaneValue)
                  a.host.runtime.heap a.host.runtime.world with
              | refuse _ => rw [hTgt] at hCall; cases hCall
              | panic _ => rw [hTgt] at hCall; cases hCall
              | exhausted _ => rw [hTgt] at hCall; cases hCall
              | ok res mem' w' ev =>
                  rw [hTgt] at hCall
                  cases hCall
                  exact ⟨lanes, res, mem', w', ev, rfl, hTgt, valueType_eq_of_beq hTy, rfl, rfl⟩
          · simp [trap] at ran

/-- Unpack `scalarExternalTarget mod name xs s w = .ok res mem' w' ev` when `name`
is private (non-publicIO). -/
theorem scalarExternalTarget_ok_decomp {mod : Spec.Module} {name : Name}
    {xs : Array ConcreteValue} {s mem' : MemoryState} {w w' : Nat}
    {res : ConcreteValue} {ev : Option Observed}
    (ok : scalarExternalTarget mod name xs s w = .ok res mem' w' ev) :
    (mod.metaOf name).publicIO = false ∧
    ∃ d args c,
      mod.program.findDecl? name = some d ∧
      allLentAt d.params xs = true ∧
      (mod.metaOf name).resultMode = .owned ∧
      contentsAt s d.params xs = some args ∧
      scalarTable name args = some c ∧
      answerable c = true ∧
      (ImpureType.ofExpr? d.type).any (hasType c) = true ∧
      answer s w c = .ok res mem' w' ev := by
  unfold scalarExternalTarget withPublicHost at ok
  cases hPub : (mod.metaOf name).publicIO with
  | true => simp [hPub] at ok
  | false =>
      simp only [hPub, Bool.false_eq_true, ↓reduceIte] at ok
      unfold leafHost at ok
      cases hDecl : mod.program.findDecl? name with
      | none => simp [hDecl] at ok
      | some d =>
          simp only [hDecl] at ok
          split at ok
          · next hOwn =>
              rw [Bool.and_eq_true] at hOwn
              cases hArgs : contentsAt s d.params xs with
              | none => simp [hArgs] at ok
              | some args =>
                  simp only [hArgs, Option.bind_some] at ok
                  cases hTbl : scalarTable name args with
                  | none => simp [hTbl] at ok
                  | some c =>
                      simp only [hTbl] at ok
                      split at ok
                      · next hCond =>
                          rw [Bool.and_eq_true] at hCond
                          exact ⟨rfl, d, args, c, rfl, hOwn.1, resultMode_eq_of_beq hOwn.2,
                            hArgs, hTbl, hCond.1, hCond.2, ok⟩
                      · cases ok
          · cases ok

/-- `hostedServices.observe` is `none` on any private non-panic event returning `ev = none`
from `scalarExternalTarget`. -/
theorem hostedServices_observe_scalar_none {mod : Spec.Module} {e : ConcreteExternalEvent}
    (ordinary : e.isPanicCore = false)
    {res : ConcreteValue} {mem' : MemoryState} {w' : Nat}
    (ok : scalarExternalTarget mod e.name (e.args.map ConcreteValue.ofLaneValue)
      e.heapBefore e.worldBefore = .ok res mem' w' none) :
    hostedServices.observe (scalarExternalTarget mod) e = none := by
  simp [hostedServices, ordinary, ok]

/-- Read an in-bounds byte from `Wasm.Mem` via `ResidentMemoryRel`. -/
theorem readByte_mem_eq {s : MemoryState} {mem : Wasm.Mem}
    {addr : Nat} {b : UInt8}
    (rel : ResidentMemoryRel s mem)
    (hRead : s.memory.readByte addr = .ok b) :
    addr < mem.pages * wasmPageBytes ∧ mem.bytes addr = b := by
  unfold LinearMemory.readByte at hRead
  cases hAt : s.memory[addr]? with
  | none => rw [hAt] at hRead; cases hRead
  | some v =>
      rw [hAt] at hRead
      cases hRead
      obtain ⟨hLt, hVal⟩ := Array.getElem?_eq_some_iff.mp hAt
      refine ⟨rel.size_eq ▸ hLt, ?_⟩
      rw [rel.byte_eq addr hLt, hVal]

/-- Transport `LiveHeaderMem` + `aux1` + `aux2` + `aux3` + `allocationBytes` from
`readLiveHeader` + `ResidentMemoryRel` (no `ExactWords` needed). -/
structure FullHeaderMem (mem : Wasm.Mem) (a : UInt32) (hdr : Header) : Prop where
  bound : a.toNat + headerBytes ≤ mem.pages * wasmPageBytes
  kind : mem.read32 (a + UInt32.ofNat headerKindOffset) = hdr.kind.code
  refCount : mem.read32 (a + UInt32.ofNat headerRefCountOffset) = hdr.refCount
  allocationBytes : mem.read32 (a + UInt32.ofNat headerAllocationBytesOffset) = hdr.allocationBytes
  aux0 : mem.read32 (a + UInt32.ofNat headerAux0Offset) = hdr.aux0
  aux1 : mem.read32 (a + UInt32.ofNat headerAux1Offset) = hdr.aux1
  aux2 : mem.read32 (a + UInt32.ofNat headerAux2Offset) = hdr.aux2
  aux3 : mem.read32 (a + UInt32.ofNat headerAux3Offset) = hdr.aux3

private theorem bind_ok_mem {α β : Type} {v : Except MemoryError α}
    {k : α → Except MemoryError β} {b : β}
    (h : (v >>= k) = .ok b) : ∃ a, v = .ok a ∧ k a = .ok b := by
  cases v with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem objectKind_ofCode_code {code : UInt32} {k : ObjectKind}
    (h : ObjectKind.ofCode? code = some k) : k.code = code := by
  unfold ObjectKind.ofCode? at h
  repeat (split at h; · (rename_i hEq; cases h; exact (beq_iff_eq.mp hEq).symm))
  cases h

theorem fullHeaderMem_of_readLiveHeader {s : MemoryState} {mem : Wasm.Mem}
    {o : Word32} {hdr : Header}
    (rel : ResidentMemoryRel s mem) (read : s.readLiveHeader o = .ok hdr) :
    FullHeaderMem mem (UInt32.ofNat o.value) hdr := by
  obtain ⟨_, hHdrRead, _, hMin, _, hBound⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts s o hdr read
  unfold Header.read at hHdrRead
  obtain ⟨kindCode, hKindRd, hHdrRead⟩ := bind_ok_mem hHdrRead
  cases hOfCode : ObjectKind.ofCode? kindCode with
  | none => rw [hOfCode] at hHdrRead; cases hHdrRead
  | some k =>
      rw [hOfCode] at hHdrRead
      obtain ⟨_, _, hHdrRead⟩ := bind_ok_mem hHdrRead
      obtain ⟨rc, hRcRd, hHdrRead⟩ := bind_ok_mem hHdrRead
      obtain ⟨allocB, hAllocRd, hHdrRead⟩ := bind_ok_mem hHdrRead
      obtain ⟨a0, hA0Rd, hHdrRead⟩ := bind_ok_mem hHdrRead
      obtain ⟨a1, hA1Rd, hHdrRead⟩ := bind_ok_mem hHdrRead
      obtain ⟨a2, hA2Rd, hHdrRead⟩ := bind_ok_mem hHdrRead
      obtain ⟨a3, hA3Rd, hHdrRead⟩ := bind_ok_mem hHdrRead
      simp only [pure, Except.pure, Except.ok.injEq] at hHdrRead
      subst hdr
      have hWord : (UInt32.ofNat o.value).toNat = o.value :=
        UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using o.isLt)
      have hRd (off : Nat) (w : UInt32) (hOff : off + 4 ≤ headerBytes)
          (hMem : s.memory.readUInt32 (o.value + off) = .ok w) :
          mem.read32 (UInt32.ofNat o.value + UInt32.ofNat off) = w := by
        have hIn : o.value + off + 3 < s.memory.size := by
          unfold headerBytes at hMin hOff; omega
        rw [rel.readUInt32_eq_read32 hIn] at hMem
        rw [← UInt32.ofNat_add]
        exact Except.ok.inj hMem
      exact {
        bound := by rw [hWord, ← rel.size_eq]; unfold headerBytes at hMin ⊢; omega
        kind := by
          rw [hRd headerKindOffset kindCode (by decide) hKindRd]
          exact (objectKind_ofCode_code hOfCode).symm
        refCount := hRd headerRefCountOffset rc (by decide) hRcRd
        allocationBytes := hRd headerAllocationBytesOffset allocB (by decide) hAllocRd
        aux0 := hRd headerAux0Offset a0 (by decide) hA0Rd
        aux1 := hRd headerAux1Offset a1 (by decide) hA1Rd
        aux2 := hRd headerAux2Offset a2 (by decide) hA2Rd
        aux3 := hRd headerAux3Offset a3 (by decide) hA3Rd }

/-- Extract the adapted `Wasm.Program` from `Same helper actual` when `helper.body`
translates to `prog` (independent of `functionTerminal`). -/
theorem adapted_body_of_same {sm : Fir.Wasm.Module} {helper actual : Fir.Wasm.Function}
    {adapted : Wasm.Function} {prog : Wasm.Program}
    (same : Same helper actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hInstr : FirTalos.instructions sm helper [] helper.body = .ok prog) :
    adapted.body = prog ++ FirTalos.functionTerminal sm actual ∧
    adapted.params.length = helper.params.size ∧
    adapted.results.length = helper.results.size ∧
    adapted.locals = helper.locals.toList.map (fun p => FirTalos.abiKind p.2) := by
  have hBodyEq : FirTalos.instructions sm actual [] actual.body = .ok prog := by
    rw [same.body, FirTalos.Linking.adapted_same same helper.body []]
    exact hInstr
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hAdapt hBodyEq
  obtain ⟨hP, hL, hR⟩ := FirTalos.Correctness.function_preserves_signature hAdapt
  have hLocs : actual.locals.toList.map (fun e => FirTalos.abiKind e.2) =
      helper.locals.toList.map (fun e => FirTalos.abiKind e.2) := by
    have h := congrArg (List.map fun x : FVarId × Fir.Wasm.ValueType => FirTalos.valueType x.2)
      same.locals
    simpa [FirTalos.Linker.slots, Function.comp_def, FirTalos.abiKind] using h
  refine ⟨hBody, ?_, ?_, ?_⟩
  · rw [hP, same.params]; simp
  · rw [hR, same.results]; simp
  · simpa [Function.comp_def] using hL.trans hLocs

/-! ## Section 2: Trusted zero-dependency `ByteArray` reads (`ByteArray.size`, `ByteArray.uget`) -/

/-- The trusted `ByteArray.size` helper emitted by `.byteArraysTrustedAvailable`. -/
def byteArraySizeTrusted : Fir.Wasm.Function := (functionsFor trustedCalls)[16]!

/-- The trusted `ByteArray.uget` helper emitted by `.byteArraysTrustedAvailable`. -/
def byteArrayUgetTrusted : Fir.Wasm.Function := (functionsFor trustedCalls)[8]!

private def byteArrayUgetTrustedProgram : Wasm.Program := [
  .localGet 1,
  .extendUI32,
  .wrapI64,
  .localSet 4,
  .localGet 0,
  .const (UInt32.ofNat headerBytes),
  .add,
  .localGet 4,
  .add,
  .load8U 0,
  .ret]

private theorem byteArrayUgetTrusted_body_adapted {sm : Fir.Wasm.Module} :
    FirTalos.instructions sm byteArrayUgetTrusted [] byteArrayUgetTrusted.body =
      .ok byteArrayUgetTrustedProgram := by
  have hSrc : FirTalos.findFVar?
      [(sourceParam, AbiKind.object), (indexParam, AbiKind.usize), (proofParam, AbiKind.erased),
        (sizeLocal, AbiKind.uint32), (indexLocal, AbiKind.uint32)]
      sourceParam = some 0 := by decide
  have hIdxP : FirTalos.findFVar?
      [(sourceParam, AbiKind.object), (indexParam, AbiKind.usize), (proofParam, AbiKind.erased),
        (sizeLocal, AbiKind.uint32), (indexLocal, AbiKind.uint32)]
      indexParam = some 1 := by decide
  have hIdxL : FirTalos.findFVar?
      [(sourceParam, AbiKind.object), (indexParam, AbiKind.usize), (proofParam, AbiKind.erased),
        (sizeLocal, AbiKind.uint32), (indexLocal, AbiKind.uint32)]
      indexLocal = some 4 := by decide
  simp [byteArrayUgetTrusted, functionsFor, ugetFunctionFor, trustedCalls, validateByteArrayInput,
    decodeUSizeOffset, dataAddress, u32, byteArrayUgetTrustedProgram,
    FirTalos.instructions, FirTalos.instruction, hSrc, hIdxP, hIdxL,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem u64_ofNat_toNat (x : UInt32) : UInt64.ofNat x.toNat = x.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp [UInt32.toNat_toUInt64]

private theorem u32_ofNat_u64_wrap (x : UInt32) :
    UInt32.ofNat ((UInt64.ofNat x.toNat).toNat % 2 ^ 32) = x := by
  apply UInt32.toNat_inj.mp
  have hLt : x.toNat < 2 ^ 32 := x.toNat_lt
  simp only [UInt32.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_trans hLt (by decide : 2 ^ 32 < 2 ^ 64)),
    Nat.mod_eq_of_lt hLt]

/-- `byteArrayUgetTrusted` returns the `i`-th byte of any live `ByteArray` when
`i.toNat < b.size`, without modifying memory. -/
theorem byteArrayUget_trusted_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function} {fnIdx : Nat}
    {s : MemoryState} {b : Store Unit} {addr : Word32} {idx : UInt32}
    {byteVal : UInt8} {erasedVal : Wasm.Value} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel s b.mem)
    (same : Same byteArrayUgetTrusted actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (notImport : n.imports[fnIdx]? = none)
    (found : n.funcs[fnIdx - n.imports.length]? = some adapted)
    (hNoWrap : addr.value + headerBytes + idx.toNat < UInt32.size)
    (hByte : s.memory.readByte (addr.value + headerBytes + idx.toNat) = .ok byteVal) :
    TerminatesWith {} n fnIdx b (erasedVal :: .i32 idx :: .i32 (UInt32.ofNat addr.value) :: tail)
      (fun final values => final = b ∧
        values = .i32 (UInt32.ofNat byteVal.toNat) :: tail) := by
  obtain ⟨hBody, hParams, hResults, hLocals⟩ :=
    adapted_body_of_same same hAdapt byteArrayUgetTrusted_body_adapted
  have hParams3 : adapted.params.length = 3 := by
    rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by
    rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0] := by
    rw [hLocals]; rfl
  obtain ⟨hInMem, hMemByte⟩ := readByte_mem_eq memRel hByte
  have hAddrVal : (UInt32.ofNat addr.value).toNat = addr.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using addr.isLt)
  have hSum : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + idx).toNat =
      addr.value + headerBytes + idx.toNat := by
    have h1 : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes).toNat =
        addr.value + headerBytes := by
      rw [UInt32.toNat_add, hAddrVal,
        show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
      exact Nat.mod_eq_of_lt (by unfold UInt32.size at hNoWrap; omega)
    rw [UInt32.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by unfold UInt32.size at hNoWrap; omega)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams3, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, byteArrayUgetTrustedProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show (1 : Nat) < 3 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Wasm.wp_extendUI32_cons,
    Wasm.wp_wrapI64_cons, u32_ofNat_u64_wrap, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    show ¬ ((4 : Nat) < 3) by decide, show (4 : Nat) < 3 + 2 by decide,
    show (4 : Nat) - 3 = 1 by decide, List.set_cons_succ, List.set_cons_zero,
    show (0 : Nat) < 3 by decide, Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_load8U_cons]
  have hAddrComm : UInt32.ofNat headerBytes + UInt32.ofNat addr.value =
      UInt32.ofNat addr.value + UInt32.ofNat headerBytes := UInt32.add_comm _ _
  have hIdxComm : idx + (UInt32.ofNat addr.value + UInt32.ofNat headerBytes) =
      UInt32.ofNat addr.value + UInt32.ofNat headerBytes + idx := UInt32.add_comm _ _
  rw [hAddrComm, hIdxComm]
  have hNotOob : ¬ (b.mem.pages * 65536 <
      (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + idx).toNat + (0 : UInt32).toNat + 1) := by
    rw [hSum]; unfold wasmPageBytes at hInMem; simp; omega
  rw [ite_eq_right hNotOob]
  simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hResults1,
    Wasm.Function.numParams, hParams3, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, true_and]
  have hByteEq : b.mem.read8 (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + idx + 0) =
      byteVal := by
    unfold Wasm.Mem.read8
    simp only [UInt32.add_zero, hSum, hMemByte]
  rw [hByteEq]
  simp only [List.singleton_append, List.cons.injEq, Value.i32.injEq, and_true]
  apply UInt32.toNat_inj.mp
  simp [UInt8.toNat_toUInt32]

/-! ### `ScalarHelperOperation` for trusted `ByteArray.size` and `ByteArray.uget` -/

private theorem scalarTable_byteArraySize_nonLeaf {mod : Spec.Module}
    (hTy : ((mod.program.findDecl? ``ByteArray.size).map (·.type)).bind ImpureType.ofExpr? =
      some .tagged) :
    ∀ args c, scalarTable ``ByteArray.size args = some c →
      ((ImpureType.ofExpr? ((mod.program.findDecl? ``ByteArray.size).map (·.type) |>.getD default)).any
        (hasType c)) = true → ∀ o, c ≠ .leaf o := by
  intro args c _ hHas o hLeaf
  subst hLeaf
  cases hDecl : mod.program.findDecl? ``ByteArray.size with
  | none => simp [hDecl] at hTy
  | some d =>
      simp only [hDecl, Option.map_some, Option.bind_some] at hTy
      simp only [hDecl, Option.map_some, Option.getD_some, hTy, Option.any_some,
        hasType, build, Spec.alloc, Spec.Value.matchesType] at hHas
      cases hHas

private theorem scalarTable_byteArrayUget_nonLeaf :
    ∀ args c, scalarTable ``ByteArray.uget args = some c → ∀ o, c ≠ .leaf o := by
  intro args c hTbl o
  change (fn3? fun (b : ByteArray) (i : Word) (_ : Gone) =>
    if h : i.toNat < b.size then some (b.get i.toNat h) else none) args = some c at hTbl
  match args with
  | [x, y, z] =>
      unfold fn3? at hTbl
      cases hx : (Leaf.read x : Option ByteArray) with
      | none => simp [hx] at hTbl
      | some b =>
          cases hy : (Leaf.read y : Option Word) with
          | none => simp [hx, hy] at hTbl
          | some i =>
              cases hz : (Leaf.read z : Option Gone) with
              | none => simp [hx, hy, hz] at hTbl
              | some g =>
                  simp only [hx, hy, hz, Bind.bind, Option.bind] at hTbl
                  by_cases hLt : i.toNat < b.size
                  · simp only [hLt, ↓reduceDIte, Pure.pure, Option.some.injEq] at hTbl
                    rw [← hTbl]; intro h; cases h
                  · simp [hLt] at hTbl
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hTbl

private theorem decodePhysicalLane_word32 {kind : AbiKind} {v : Wasm.Value}
    {w : Word32}
    (h : decodePhysicalLane kind v = .ok (.word32 w)) :
    v = .i32 (UInt32.ofNat w.value) := by
  unfold decodePhysicalLane at h
  cases hTy : kind.valueType <;> rw [hTy] at h
  · cases v with
    | i32 bits =>
        simp only [Except.ok.injEq, LaneValue.word32.injEq] at h
        subst h
        simp [Word32.ofUInt32]
    | _ => simp at h
  all_goals
    cases v <;> simp at h

private theorem terminatesWith_mono {α : Type} {env : Wasm.HostEnv α} {m : Wasm.Module}
    {idx : Nat} {st : Wasm.Store α} {args : List Wasm.Value}
    {P Q : Wasm.Store α → List Wasm.Value → Prop}
    (h : TerminatesWith env m idx st args P)
    (hImp : ∀ s vs, P s vs → Q s vs) :
    TerminatesWith env m idx st args Q := by
  obtain ⟨N, hRun⟩ := h
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨vs, st', hEq, hP⟩ := hRun fuel hle
  exact ⟨vs, st', hEq, hImp st' vs hP⟩

private theorem decodePhysicalLanes_singleton {idx : Nat} {ks : List AbiKind}
    {args : List Wasm.Value} {l0 : LaneValue}
    (h : decodePhysicalLanes idx ks args = .ok [l0]) :
    ∃ k0 a0, ks = [k0] ∧ args = [a0] ∧ decodePhysicalLane k0 a0 = .ok l0 := by
  cases ks with
  | nil => cases args <;> simp [decodePhysicalLanes] at h
  | cons k0 ks' =>
      cases args with
      | nil => simp [decodePhysicalLanes] at h
      | cons a0 args' =>
          simp only [decodePhysicalLanes] at h
          cases h0 : decodePhysicalLane k0 a0 with
          | error e =>
              rw [h0] at h
              cases e <;> cases h
          | ok x0 =>
              rw [h0] at h
              cases hRest : decodePhysicalLanes (idx + 1) ks' args' with
              | error e => rw [hRest] at h; cases h
              | ok xs =>
                  rw [hRest] at h
                  simp only [pure, Except.pure] at h
                  have h' := List.cons.inj (Except.ok.inj h)
                  obtain ⟨rfl, rfl⟩ := h'
                  cases ks' with
                  | nil =>
                      cases args' with
                      | nil => exact ⟨k0, a0, rfl, rfl, h0⟩
                      | cons _ _ => simp [decodePhysicalLanes] at hRest
                  | cons k1 ks'' =>
                      cases args' with
                      | nil => simp [decodePhysicalLanes] at hRest
                      | cons a1 args'' =>
                          simp only [decodePhysicalLanes] at hRest
                          cases h1 : decodePhysicalLane k1 a1 with
                          | error e => rw [h1] at hRest; cases e <;> cases hRest
                          | ok _ =>
                              rw [h1] at hRest
                              cases hRest2 : decodePhysicalLanes (idx + 1 + 1) ks'' args'' <;>
                                (rw [hRest2] at hRest; cases hRest)

private theorem decodePhysicalLanes_pair {idx : Nat} {ks : List AbiKind}
    {args : List Wasm.Value} {l0 l1 : LaneValue}
    (h : decodePhysicalLanes idx ks args = .ok [l0, l1]) :
    ∃ k0 k1 a0 a1, ks = [k0, k1] ∧ args = [a0, a1] ∧
      decodePhysicalLane k0 a0 = .ok l0 ∧
      decodePhysicalLane k1 a1 = .ok l1 := by
  cases ks with
  | nil => cases args <;> simp [decodePhysicalLanes] at h
  | cons k0 ks' =>
      cases args with
      | nil => simp [decodePhysicalLanes] at h
      | cons a0 args' =>
          simp only [decodePhysicalLanes] at h
          cases h0 : decodePhysicalLane k0 a0 with
          | error e => rw [h0] at h; cases e <;> cases h
          | ok x0 =>
              rw [h0] at h
              cases hRest : decodePhysicalLanes (idx + 1) ks' args' with
              | error e => rw [hRest] at h; cases h
              | ok xs =>
                  rw [hRest] at h
                  simp only [pure, Except.pure] at h
                  have h' := List.cons.inj (Except.ok.inj h)
                  obtain ⟨rfl, rfl⟩ := h'
                  obtain ⟨k1, a1, rfl, rfl, h1⟩ := decodePhysicalLanes_singleton hRest
                  exact ⟨k0, k1, a0, a1, rfl, rfl, h0, h1⟩

private theorem decodePhysicalLanes_triple {idx : Nat} {ks : List AbiKind}
    {args : List Wasm.Value} {l0 l1 l2 : LaneValue}
    (h : decodePhysicalLanes idx ks args = .ok [l0, l1, l2]) :
    ∃ k0 k1 k2 a0 a1 a2, ks = [k0, k1, k2] ∧ args = [a0, a1, a2] ∧
      decodePhysicalLane k0 a0 = .ok l0 ∧
      decodePhysicalLane k1 a1 = .ok l1 ∧
      decodePhysicalLane k2 a2 = .ok l2 := by
  cases ks with
  | nil => cases args <;> simp [decodePhysicalLanes] at h
  | cons k0 ks' =>
      cases args with
      | nil => simp [decodePhysicalLanes] at h
      | cons a0 args' =>
          simp only [decodePhysicalLanes] at h
          cases h0 : decodePhysicalLane k0 a0 with
          | error e => rw [h0] at h; cases e <;> cases h
          | ok x0 =>
              rw [h0] at h
              cases hRest : decodePhysicalLanes (idx + 1) ks' args' with
              | error e => rw [hRest] at h; cases h
              | ok xs =>
                  rw [hRest] at h
                  simp only [pure, Except.pure] at h
                  have h' := List.cons.inj (Except.ok.inj h)
                  obtain ⟨rfl, rfl⟩ := h'
                  obtain ⟨k1, k2, a1, a2, rfl, rfl, h1, h2⟩ := decodePhysicalLanes_pair hRest
                  exact ⟨k0, k1, k2, a0, a1, a2, rfl, rfl, h0, h1, h2⟩

private theorem adapted_import_results_length {hosted : HostedArtifact} {l : Nat}
    {srcImp : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    (srcAt : hosted.symbolic.imports[l]? = some srcImp)
    (impAt : hosted.adapted.wasmModule.imports[l]? = some imp) :
    imp.results.length = srcImp.signature.results.size := by
  obtain ⟨srcImp', srcAt', _, _, hRes⟩ :=
    FirTalos.Linking.import_of_adapted_at impAt
  cases srcAt.symm.trans srcAt'
  simpa using hRes

private theorem laneValue_of_word32 {lv : LaneValue} {addr : Word32}
    (h : ConcreteValue.ofLaneValue lv = .word32 addr) : lv = .word32 addr := by
  cases lv with
  | word32 w => exact congrArg LaneValue.word32 (ConcreteValue.word32.inj h)
  | word64 _ => cases h
  | float32Bits _ => cases h
  | float64Bits _ => cases h

private theorem byteArray_from_liveCall_arg {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {lv : LaneValue} {v : Spec.Value .bits32} {b : ByteArray}
    (rel : HeapRel tables h s am)
    (alive : LiveValue h v)
    (valRel : SpecValueRel am (ConcreteValue.ofLaneValue lv) v)
    (hContent : content h v = some (.leaf (.byteArray b))) :
    ∃ addr loc cell hdr,
      lv = .word32 addr ∧
      v = .object (.heap loc) ∧
      am loc = some addr ∧
      addr.classify = .heap ∧
      h[loc]? = some cell ∧
      cell.live = true ∧
      cell.object = .byteArray b ∧
      s.readLiveHeader addr = .ok hdr ∧
      addr.value + hdr.allocationBytes.toNat ≤ s.heapCursor ∧
      SpecRcRel hdr cell ∧
      ObjectRel tables s am addr hdr cell := by
  cases v with
  | erased => simp [content] at hContent
  | scalar _ => simp [content] at hContent
  | object ref =>
      cases ref with
      | tagged _ _ => simp [content] at hContent
      | heap loc =>
          generalize hCv : ConcreteValue.ofLaneValue lv = cv at valRel
          cases valRel with
          | heap _ addr map isHeap =>
              have hLv : lv = .word32 addr := laneValue_of_word32 hCv
              obtain ⟨cell, cellAt, isLive⟩ := alive loc rfl
              simp only [content, cellAt] at hContent
              have hObj : cell.object = .byteArray b := by
                cases hO : cell.object <;> simp [hO, isLeaf] at hContent
                exact congrArg _ hContent.2
              obtain ⟨addr', map', _, hdr, readHdr, ext, rcRel, objRel⟩ :=
                rel.live loc cell cellAt isLive
              cases map.symm.trans map'
              exact ⟨addr, loc, cell, hdr, hLv, rfl, map, isHeap, cellAt, isLive, hObj,
                readHdr, ext, rcRel, objRel⟩

private theorem usize_from_liveCall_arg {h : Spec.Heap .bits32} {am : AddrMap} {lv : LaneValue}
    {v : Spec.Value .bits32} {w : Word}
    (valRel : SpecValueRel am (ConcreteValue.ofLaneValue lv) v)
    (hContent : content h v = some (.scalar (.usize w))) :
    lv = .word32 (Word32.ofUInt32 (UInt32.ofBitVec w)) := by
  cases v with
  | erased => simp [content] at hContent
  | object ref =>
      cases ref with
      | tagged _ _ => simp [content] at hContent
      | heap loc =>
          simp only [content] at hContent
          cases hAt : h[loc]? with
          | none => simp [hAt] at hContent
          | some c =>
              simp only [hAt] at hContent
              by_cases hCL : c.live = true ∧ isLeaf c.object = true
              · simp [hCL] at hContent
              · simp [hCL] at hContent
  | scalar sv =>
      simp only [content, Option.some.injEq, Content.scalar.injEq] at hContent
      subst hContent
      generalize hCv : ConcreteValue.ofLaneValue lv = cv at valRel
      cases valRel with
      | usize _ => exact laneValue_of_word32 hCv

private theorem list_mapM_eq_singleton {α β : Type} {f : α → Option β} {xs : List α} {y : β}
    (h : xs.mapM f = some [y]) : ∃ x, xs = [x] ∧ f x = some y := by
  cases xs with
  | nil => simp at h
  | cons x xs' =>
      simp only [List.mapM_cons, Bind.bind, Option.bind] at h
      cases hx : f x with
      | none => simp [hx] at h
      | some v =>
          rw [hx] at h
          cases hRest : xs'.mapM f with
          | none => simp [hRest] at h
          | some ys =>
              rw [hRest] at h
              simp only [Pure.pure, Option.some.injEq, List.cons.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              cases xs' with
              | nil => exact ⟨x, rfl, hx⟩
              | cons z zs =>
                  simp only [List.mapM_cons, Bind.bind, Option.bind] at hRest
                  cases hz : f z with
                  | none => simp [hz] at hRest
                  | some vz =>
                      rw [hz] at hRest
                      cases hZ : zs.mapM f <;> simp [hZ, Pure.pure] at hRest

private theorem list_mapM_eq_pair {α β : Type} {f : α → Option β} {xs : List α} {y0 y1 : β}
    (h : xs.mapM f = some [y0, y1]) :
    ∃ x0 x1, xs = [x0, x1] ∧ f x0 = some y0 ∧ f x1 = some y1 := by
  cases xs with
  | nil => simp at h
  | cons x0 xs' =>
      simp only [List.mapM_cons, Bind.bind, Option.bind] at h
      cases hx0 : f x0 with
      | none => simp [hx0] at h
      | some v0 =>
          rw [hx0] at h
          cases hRest : xs'.mapM f with
          | none => simp [hRest] at h
          | some ys =>
              rw [hRest] at h
              simp only [Pure.pure, Option.some.injEq, List.cons.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨x1, rfl, hx1⟩ := list_mapM_eq_singleton hRest
              exact ⟨x0, x1, rfl, hx0, hx1⟩

private theorem list_mapM_eq_triple {α β : Type} {f : α → Option β} {xs : List α} {y0 y1 y2 : β}
    (h : xs.mapM f = some [y0, y1, y2]) :
    ∃ x0 x1 x2, xs = [x0, x1, x2] ∧ f x0 = some y0 ∧ f x1 = some y1 ∧ f x2 = some y2 := by
  cases xs with
  | nil => simp at h
  | cons x0 xs' =>
      simp only [List.mapM_cons, Bind.bind, Option.bind] at h
      cases hx0 : f x0 with
      | none => simp [hx0] at h
      | some v0 =>
          rw [hx0] at h
          cases hRest : xs'.mapM f with
          | none => simp [hRest] at h
          | some ys =>
              rw [hRest] at h
              simp only [Pure.pure, Option.some.injEq, List.cons.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨x1, x2, rfl, hx1, hx2⟩ := list_mapM_eq_pair hRest
              exact ⟨x0, x1, x2, rfl, hx0, hx1, hx2⟩

/-- **Binary `ScalarHelperOperation` for `ByteArray.uget` (trusted):**
Plugs directly into `ExternalOperations.ScalarHelperOperation` and `liveTarget`
with ZERO `CanonicalHeaders` requirement and ZERO scratch-memory usage. -/
theorem byteArrayUget_trusted_operation {mod : Spec.Module}
    {art : BinaryArtifact} {hosted : HostedArtifact} {l : Nat}
    (hResultOne : ∀ s, hosted.symbolic.imports[l]? = some s →
      s.key = .external ``ByteArray.uget → s.signature.results.size = 1)
    (hNotPanic : ∀ s ts, hosted.symbolic.imports[l]? = some s →
      s.key = .external ``ByteArray.uget → s.externalTypes? = some ts →
      ts.isPanicCore = false) :
    ScalarHelperOperation art hosted
      (liveTarget mod (ClosureTables.ofModule hosted.symbolic) (scalarExternalTarget mod))
      ``ByteArray.uget l byteArrayUgetTrusted := by
  intro rows decoded hosts d _ resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g _ R ends store V view full z
  have hResSz := hResultOne srcImp srcAt key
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
    name := ``ByteArray.uget
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hOrd : op.isPanicCore = false := hNotPanic srcImp types srcAt key hTypes
  have hClosed : (translated art.linked rows).imports = [] := by
    simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) :=
    translated_emitted d
  have hImpResLen : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, hResEq]; rfl
  refine operation_helper hClosed hEmitted hFunc impAt hHostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    refine .inl ?_
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, hResTy, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hOrd ran
    have hLive : LiveCall mod (ClosureTables.ofModule hosted.symbolic) ``ByteArray.uget
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap :=
      live_of_return (store.pinned rel) hOrd hDec ran
    have hScalar : scalarExternalTarget mod ``ByteArray.uget
        (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev := by
      dsimp only [op] at hTgt
      simpa only [liveTarget, hLive, ↓reduceIte] using hTgt
    obtain ⟨_, dDecl, cArgs, cRes, hFindD, _, _, hContentsAt, hTbl, _, _, hAns⟩ :=
      scalarExternalTarget_ok_decomp hScalar
    obtain ⟨q, hSpec, am, hQName, hWf, hLiveArgs, hMemRel, hVals⟩ := hLive
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases hFindD.symm.trans hFindWf
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
    rw [← hParamsWf] at hContentsAt
    rw [hSameArgs.1] at hContentsAt
    change (fn3? fun (b : ByteArray) (idx : Word) (_ : Gone) =>
      if h : idx.toNat < b.size then some (b.get idx.toNat h) else none) cArgs = some cRes at hTbl
    match cArgs with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hTbl
    | [c0, c1, c2] =>
        unfold fn3? at hTbl
        cases hR0 : (Leaf.read c0 : Option ByteArray) with
        | none => simp [hR0] at hTbl
        | some ba =>
            cases hR1 : (Leaf.read c1 : Option Word) with
            | none => simp [hR0, hR1] at hTbl
            | some idxW =>
                cases hR2 : (Leaf.read c2 : Option Gone) with
                | none => simp [hR0, hR1, hR2] at hTbl
                | some _ =>
                    simp only [hR0, hR1, hR2, Bind.bind, Option.bind] at hTbl
                    by_cases hLt : idxW.toNat < ba.size
                    · simp only [hLt, ↓reduceDIte, Pure.pure, Option.some.injEq] at hTbl
                      have hC0 : c0 = .leaf (.byteArray ba) := by
                        cases c0 with
                        | leaf o =>
                            cases o <;> simp [Leaf.read] at hR0
                            subst hR0; rfl
                        | _ => simp [Leaf.read] at hR0
                      have hC1 : c1 = .scalar (.usize idxW) := by
                        cases c1 with
                        | scalar sv =>
                            cases sv <;> simp [Leaf.read] at hR1
                            exact congrArg (fun x => Content.scalar (.usize x)) (Option.some.inj hR1)
                        | _ => simp [Leaf.read] at hR1
                      subst hC0 hC1
                      have hCRes : cRes = .scalar (.uint8 (ba.get idxW.toNat hLt)) := by
                        rw [← hTbl]; rfl
                      rw [hCRes] at hAns
                      simp only [answer, lane, TargetReply.ok.injEq] at hAns
                      obtain ⟨rfl, rfl, rfl, rfl⟩ := hAns
                      obtain ⟨v0, v1, v2, hQList, hContent0, hContent1, _⟩ := list_mapM_eq_triple
                        (by simpa [contents] using hContentsAt)
                      have hQArr : q.args = #[v0, v1, v2] :=
                        Array.toList_inj.mp (by simpa using hQList)
                      have hLanesLen : lanes.length = 3 := by
                        have h := hVals.1
                        rw [hQArr] at h
                        simpa using h
                      obtain ⟨l0, l1, l2, rfl⟩ : ∃ l0 l1 l2, lanes = [l0, l1, l2] := by
                        match lanes with
                        | [l0, l1, l2] => exact ⟨l0, l1, l2, rfl⟩
                        | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLanesLen
                      obtain ⟨k0, k1, k2, a0, a1, a2, _, hArgsEq, hDec0, hDec1, _⟩ :=
                        decodePhysicalLanes_triple hDec
                      subst hArgsEq
                      have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) v0 := by
                        have h := hVals.2 0 (by simp) (by rw [hQArr]; simp)
                        simpa [hQArr] using h
                      have hVal1 : SpecValueRel am (ConcreteValue.ofLaneValue l1) v1 := by
                        have h := hVals.2 1 (by simp) (by rw [hQArr]; simp)
                        simpa [hQArr] using h
                      have hAlive0 : LiveValue hSpec v0 :=
                        LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                      obtain ⟨t, hMemT, hMirr⟩ := store.mirror rel
                      have hHeapT := hMirr.heapRel hMemRel.1 hMemRel.2.blocks
                      obtain ⟨addr, loc, cell, hdr, rfl, _, _, _, _, _, hObj, hReadT, hExtT, _, hObjRel⟩ :=
                        byteArray_from_liveCall_arg hHeapT hAlive0 hVal0 hContent0
                      have hL1 : l1 = .word32 (Word32.ofUInt32 (UInt32.ofBitVec idxW)) :=
                        usize_from_liveCall_arg hVal1 hContent1
                      subst hL1
                      have hA0 : a0 = .i32 (UInt32.ofNat addr.value) :=
                        decodePhysicalLane_word32 hDec0
                      have hA1 : a1 = .i32 (UInt32.ofBitVec idxW) := by
                        have h := decodePhysicalLane_word32 hDec1
                        simpa [Word32.ofUInt32] using h
                      subst hA0 hA1
                      simp only [ObjectRel, hObj] at hObjRel
                      obtain ⟨_, _, hSzEq, hCapLe, _, hAllocLe, hBytesRel⟩ := hObjRel
                      have hIdxNat : (UInt32.ofBitVec idxW).toNat = idxW.toNat := rfl
                      have hByteAt : ba.data.toList[idxW.toNat]? = some (ba.get idxW.toNat hLt) := by
                        have hLtList : idxW.toNat < ba.data.toList.length := hLt
                        rw [List.getElem?_eq_getElem hLtList]
                        rfl
                      have hReadByte : t.memory.readByte
                          (addr.value + headerBytes + (UInt32.ofBitVec idxW).toNat) =
                          .ok (ba.get idxW.toNat hLt) := by
                        rw [hIdxNat]
                        exact hBytesRel idxW.toNat (ba.get idxW.toNat hLt) hByteAt
                      have hNoWrap : addr.value + headerBytes + (UInt32.ofBitVec idxW).toNat <
                          UInt32.size := by
                        have hCur : t.heapCursor ≤ t.memory.size := hHeapT.frontier.cursorInBounds
                        have hSzLe : t.memory.size ≤ UInt32.size := hMemT.size_le
                        rw [hIdxNat]
                        omega
                      have hRuns := byteArrayUget_trusted_runs (erasedVal := a2) (tail := tail)
                        hMemT same hAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
                        hNoWrap hReadByte
                      have hPostRel : R a' b := by
                        rw [hA']
                        refine store.response rel rfl rfl ?_
                        refine live_observe_none ?_
                        exact hostedServices_observe_scalar_none hOrd hScalar
                      refine terminatesWith_mono hRuns ?_
                      rintro final values ⟨rfl, rfl⟩
                      refine ⟨?_, hPostRel⟩
                      simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero,
                        List.cons_append, List.nil_append, ConcreteValue.toLaneValue,
                        physicalOfLane, Word32.ofUInt8]
                    · simp [hLt] at hTbl
  · intro a a' b args tail msg rel trapped ended
    have hNoEx := liveTarget_noExhaust (mod := mod)
      (tables := ClosureTables.ofModule hosted.symbolic)
      (scalarExternalTarget_noExhaust_of_nonLeaf (mod := mod) (name := ``ByteArray.uget)
        (fun args c hTbl _ o => scalarTable_byteArrayUget_nonLeaf args c hTbl o))
    exact absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) hOrd hNoEx trapped)

/-! ## Section 3: Shared String / Natural Helper Runners & Non-Allocating Reads -/

/-- A function with no local declarations is uniquely determined by `Same`. -/
theorem eq_of_same_noLocals {f g : Fir.Wasm.Function} (same : Same f g)
    (hNoLoc : f.locals = #[]) : g = f := by
  have hLoc : g.locals = #[] := by
    have hS := same.locals
    rw [hNoLoc] at hS
    cases hG : g.locals.toList with
    | nil => exact Array.toList_inj.mp hG
    | cons _ _ => simp [FirTalos.Linker.slots, hG] at hS
  cases f; cases g
  simp only at same hNoLoc hLoc
  subst hNoLoc hLoc
  obtain ⟨rfl, rfl, rfl, _, rfl⟩ := same
  rfl

/-- Look up an installed callee in `translated art.linked rows` from `Kept` + `callIndex?`. -/
theorem kept_func_at {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {fs : List Fir.Wasm.Function} {f : Fir.Wasm.Function} {idx : Nat}
    (d : Decoded art.linked art.bytes rows decoded)
    (kept : Kept art.linked.functions fs)
    (hf : f ∈ fs)
    (hCall : FirTalos.callIndex? art.linked (.declaration f.name) = some idx) :
    ∃ actual adapted,
      Same f actual ∧
      FirTalos.function art.linked actual = .ok adapted ∧
      (translated art.linked rows).funcs[idx]? = some adapted := by
  obtain ⟨k, adapted, atIdx, mem, nameEq, adapt, func⟩ := decoded_func_of_callIndex d hCall
  obtain ⟨g, memG, sameG⟩ := kept f hf ⟨k, mem, nameEq⟩
  obtain ⟨_, atIdx', sameG'⟩ :=
    HelperAt.of_mem_callIndex d.valid d.closed memG sameG hCall
  cases Option.some.inj (atIdx.symm.trans atIdx')
  exact ⟨k, adapted, sameG', adapt, func⟩

/-- Extract `FirTalos.callIndex? sm (.declaration name)` from a successful adaptation of a body
containing `.call (.declaration name)` (helper for chaining through `Kept`). -/
private theorem callIndex_of_instruction_call {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : List (Option FVarId)} {name : Name} {ins : Wasm.Instruction}
    (h : FirTalos.instruction sm f labels (.call (.declaration name)) = .ok ins) :
    ∃ idx, FirTalos.callIndex? sm (.declaration name) = some idx ∧ ins = .call idx := by
  simp only [FirTalos.instruction] at h
  cases hC : FirTalos.callIndex? sm (.declaration name) with
  | none => simp [hC] at h
  | some idx =>
      rw [hC] at h
      exact ⟨idx, rfl, (Except.ok.inj h).symm⟩

/-- `0 < b.mem.pages` follows from any live header read in `ResidentMemoryRel`. -/
theorem zero_lt_pages_of_readLiveHeader {s : MemoryState} {mem : Wasm.Mem} {addr : Word32}
    {hdr : Header} (memRel : ResidentMemoryRel s mem)
    (hRead : s.readLiveHeader addr = .ok hdr) : 0 < mem.pages := by
  have hBnd := (fullHeaderMem_of_readLiveHeader memRel hRead).bound
  unfold headerBytes wasmPageBytes at hBnd
  omega

/-- Generic `Wasm.wp` rule for the `retypeRaw` scratch-word sequence:
saves word 0, stores `val` at word 0, reloads it, restores word 0, returns `[.i32 val]`
with `b` completely unchanged. -/
theorem wp_retypeRaw_ret {m : Wasm.Module} {env : Wasm.HostEnv Unit}
    {Q : Wasm.Assertion Unit} {b : Store Unit} {locals : Wasm.Locals}
    {rawIdx savedIdx resIdx : Nat} {val : UInt32} {rest : Wasm.Program}
    (hPages : 0 < b.mem.pages)
    (hRaw : locals.params.length ≤ rawIdx ∧ rawIdx < locals.params.length + locals.locals.length)
    (hSaved : locals.params.length ≤ savedIdx ∧ savedIdx < locals.params.length + locals.locals.length)
    (hRes : locals.params.length ≤ resIdx ∧ resIdx < locals.params.length + locals.locals.length)
    (hRS : rawIdx ≠ savedIdx)
    (hResS : resIdx ≠ savedIdx)
    (hDone : Q (.Return b [.i32 val])) :
    Wasm.wp m
      ([.localSet rawIdx, .const 0, .load32 0, .localSet savedIdx,
        .const 0, .localGet rawIdx, .store32 0,
        .const 0, .load32 0, .localSet resIdx,
        .const 0, .localGet savedIdx, .store32 0,
        .localGet resIdx, .ret] ++ rest)
      Q b { locals with values := [.i32 val] } env := by
  have hOob : ¬ (b.mem.pages * 65536 < (0 : UInt32).toNat + (0 : UInt32).toNat + 4) := by
    simp; omega
  have hZeroPages : (b.mem.write32 0 val).pages = b.mem.pages := rfl
  have hOob1 : ¬ ((b.mem.write32 0 val).pages * 65536 < (0 : UInt32).toNat + (0 : UInt32).toNat + 4) := by
    rw [hZeroPages]; simp; omega
  have hReadSelf : (b.mem.write32 0 val).read32 0 = val :=
    FirTalos.Concrete.ResidentMemoryRel.read32_write32_self b.mem 0 val
  have hRestore : (b.mem.write32 0 val).write32 0 (b.mem.read32 0) = b.mem :=
    FirTalos.Concrete.ResidentMemoryRel.write32_restore b.mem 0 val
  have hSetRaw' : ({ locals with values := [] } : Wasm.Locals).set? rawIdx (.i32 val) =
      some { locals with
        locals := locals.locals.set (rawIdx - locals.params.length) (.i32 val),
        values := [] } := by
    unfold Wasm.Locals.set?
    simp only [Nat.not_lt.mpr hRaw.1, ↓reduceIte, hRaw.2]
  have hLen1 : (locals.locals.set (rawIdx - locals.params.length) (.i32 val)).length =
      locals.locals.length := List.length_set
  have hSetSaved : ({ locals with
        locals := locals.locals.set (rawIdx - locals.params.length) (.i32 val),
        values := [] } : Wasm.Locals).set? savedIdx (.i32 (b.mem.read32 0)) =
      some { locals with
        locals := (locals.locals.set (rawIdx - locals.params.length) (.i32 val)).set
          (savedIdx - locals.params.length) (.i32 (b.mem.read32 0)),
        values := [] } := by
    unfold Wasm.Locals.set?
    simp only [hLen1, Nat.not_lt.mpr hSaved.1, ↓reduceIte, hSaved.2]
  have hLen2 : ((locals.locals.set (rawIdx - locals.params.length) (.i32 val)).set
      (savedIdx - locals.params.length) (.i32 (b.mem.read32 0))).length =
      locals.locals.length := by simp [List.length_set]
  have hGetRaw : ({ locals with
        locals := (locals.locals.set (rawIdx - locals.params.length) (.i32 val)).set
          (savedIdx - locals.params.length) (.i32 (b.mem.read32 0)),
        values := [.i32 0] } : Wasm.Locals).get rawIdx = some (.i32 val) := by
    unfold Wasm.Locals.get
    simp only [Nat.not_lt.mpr hRaw.1, ↓reduceIte, List.length_set, hRaw.2]
    have hNe : savedIdx - locals.params.length ≠ rawIdx - locals.params.length := by omega
    rw [List.getElem?_set_ne hNe, List.getElem?_set_self (by omega)]
  have hSetRes : ({ locals with
        locals := (locals.locals.set (rawIdx - locals.params.length) (.i32 val)).set
          (savedIdx - locals.params.length) (.i32 (b.mem.read32 0)),
        values := [] } : Wasm.Locals).set? resIdx (.i32 val) =
      some { locals with
        locals := ((locals.locals.set (rawIdx - locals.params.length) (.i32 val)).set
          (savedIdx - locals.params.length) (.i32 (b.mem.read32 0))).set
          (resIdx - locals.params.length) (.i32 val),
        values := [] } := by
    unfold Wasm.Locals.set?
    simp only [hLen2, Nat.not_lt.mpr hRes.1, ↓reduceIte, hRes.2]
  have hGetRes : ({ locals with
        locals := ((locals.locals.set (rawIdx - locals.params.length) (.i32 val)).set
          (savedIdx - locals.params.length) (.i32 (b.mem.read32 0))).set
          (resIdx - locals.params.length) (.i32 val),
        values := [] } : Wasm.Locals).get resIdx = some (.i32 val) := by
    unfold Wasm.Locals.get
    simp only [Nat.not_lt.mpr hRes.1, ↓reduceIte, List.length_set, hRes.2]
    rw [List.getElem?_set_self (by simp [List.length_set]; omega)]
  have hGetSaved :
      ({ locals with
        locals := ((locals.locals.set (rawIdx - locals.params.length) (.i32 val)).set
          (savedIdx - locals.params.length) (.i32 (b.mem.read32 0))).set
          (resIdx - locals.params.length) (.i32 val),
        values := [.i32 0] } : Wasm.Locals).get savedIdx =
      some (.i32 (b.mem.read32 0)) := by
    unfold Wasm.Locals.get
    simp only [Nat.not_lt.mpr hSaved.1, ↓reduceIte, List.length_set, hSaved.2]
    have hNe : resIdx - locals.params.length ≠ savedIdx - locals.params.length := by omega
    rw [List.getElem?_set_ne hNe, List.getElem?_set_self (by simp [List.length_set]; omega)]
  simp only [List.cons_append, Wasm.wp_localSet_cons]
  have hSetRaw_step : ({ locals with values := [.i32 val] } : Wasm.Locals).set? rawIdx (.i32 val) =
      some { locals with
        locals := locals.locals.set (rawIdx - locals.params.length) (.i32 val),
        values := [.i32 val] } := by
    unfold Wasm.Locals.set?
    simp only [Nat.not_lt.mpr hRaw.1, ↓reduceIte, hRaw.2]
  rw [hSetRaw_step]
  simp only [Wasm.wp_const_cons, Wasm.wp_load32_cons]
  rw [ite_eq_right hOob]
  simp only [UInt32.add_zero, Wasm.wp_localSet_cons]
  have hSetSaved_step : ({ locals with
        locals := locals.locals.set (rawIdx - locals.params.length) (.i32 val),
        values := [.i32 (b.mem.read32 0)] } : Wasm.Locals).set? savedIdx (.i32 (b.mem.read32 0)) =
      some { locals with
        locals := (locals.locals.set (rawIdx - locals.params.length) (.i32 val)).set
          (savedIdx - locals.params.length) (.i32 (b.mem.read32 0)),
        values := [.i32 (b.mem.read32 0)] } := by
    unfold Wasm.Locals.set?
    simp only [hLen1, Nat.not_lt.mpr hSaved.1, ↓reduceIte, hSaved.2]
  rw [hSetSaved_step]
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons]
  rw [hGetRaw]
  simp only [Wasm.wp_store32_cons]
  rw [ite_eq_right hOob]
  simp only [UInt32.add_zero, Wasm.wp_const_cons, Wasm.wp_load32_cons]
  rw [ite_eq_right hOob1, hReadSelf]
  simp only [Wasm.wp_localSet_cons]
  have hSetRes_step : ({ locals with
        locals := (locals.locals.set (rawIdx - locals.params.length) (.i32 val)).set
          (savedIdx - locals.params.length) (.i32 (b.mem.read32 0)),
        values := [.i32 val] } : Wasm.Locals).set? resIdx (.i32 val) =
      some { locals with
        locals := ((locals.locals.set (rawIdx - locals.params.length) (.i32 val)).set
          (savedIdx - locals.params.length) (.i32 (b.mem.read32 0))).set
          (resIdx - locals.params.length) (.i32 val),
        values := [.i32 val] } := by
    unfold Wasm.Locals.set?
    simp only [hLen2, Nat.not_lt.mpr hRes.1, ↓reduceIte, hRes.2]
  rw [hSetRes_step]
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons]
  rw [hGetSaved]
  simp only [Wasm.wp_store32_cons]
  rw [ite_eq_right hOob1, UInt32.add_zero, hRestore]
  change Wasm.wp m (.localGet resIdx :: .ret :: rest) Q b _ env
  simp only [Wasm.wp_localGet_cons]
  rw [hGetRes]
  simp only [Wasm.wp_ret_cons]
  exact hDone

/-! ### String & Canonical 1-Limb Natural Extraction from Live Calls -/

/-- Extract a live `String` object from a `LiveCall` argument. -/
private theorem string_from_liveCall_arg {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {lv : LaneValue} {v : Spec.Value .bits32} {str : String}
    (rel : HeapRel tables h s am)
    (alive : LiveValue h v)
    (valRel : SpecValueRel am (ConcreteValue.ofLaneValue lv) v)
    (hContent : content h v = some (.leaf (.string str))) :
    ∃ addr loc cell hdr,
      lv = .word32 addr ∧
      v = .object (.heap loc) ∧
      am loc = some addr ∧
      addr.classify = .heap ∧
      h[loc]? = some cell ∧
      cell.live = true ∧
      cell.object = .string str ∧
      s.readLiveHeader addr = .ok hdr ∧
      addr.value + hdr.allocationBytes.toNat ≤ s.heapCursor ∧
      SpecRcRel hdr cell ∧
      ObjectRel tables s am addr hdr cell := by
  cases v with
  | erased => simp [content] at hContent
  | scalar _ => simp [content] at hContent
  | object ref =>
      cases ref with
      | tagged _ _ => simp [content] at hContent
      | heap loc =>
          generalize hCv : ConcreteValue.ofLaneValue lv = cv at valRel
          cases valRel with
          | heap _ addr map isHeap =>
              have hLv : lv = .word32 addr := laneValue_of_word32 hCv
              obtain ⟨cell, cellAt, isLive⟩ := alive loc rfl
              simp only [content, cellAt] at hContent
              have hObj : cell.object = .string str := by
                cases hO : cell.object <;> simp [hO, isLeaf] at hContent
                exact congrArg _ hContent.2
              obtain ⟨addr', map', _, hdr, readHdr, ext, rcRel, objRel⟩ :=
                rel.live loc cell cellAt isLive
              cases map.symm.trans map'
              exact ⟨addr, loc, cell, hdr, hLv, rfl, map, isHeap, cellAt, isLive, hObj,
                readHdr, ext, rcRel, objRel⟩

/-- Every live one-limb heap `Natural` (`n < 2^64`) in `h` has canonical 1-limb FIR layout.
Vacuously true whenever all live `Nat` arguments are immediate (`≤ maxImmediatePayload`). -/
def CanonicalOneLimbNaturals (h : Spec.Heap .bits32) (s : MemoryState) (am : AddrMap) : Prop :=
  ∀ l c a hdr n, h[l]? = some c → c.live = true → c.object = .natural n →
    n < 2 ^ 64 → am l = some a → s.readLiveHeader a = .ok hdr →
    maxImmediatePayload < n ∧ hdr.aux1 = 1 ∧ hdr.aux3 = 0 ∧
      hdr.allocationBytes.toNat = headerBytes + naturalLimbBytes

/-- `CanonicalOneLimbNaturals` transports across `Mirrors`. -/
theorem canonicalOneLimbNaturals_mirrors {tables : ClosureTables} {start : Nat}
    {h : Spec.Heap .bits32} {s t : MemoryState} {am : AddrMap}
    (mirr : Mirrors start s t) (rel : HeapRel tables h s am)
    (free : Blocks s.released h s am) (canon : CanonicalOneLimbNaturals h s am) :
    CanonicalOneLimbNaturals h t am := by
  intro l c a hdr n atC liveC objC hLt mapA readT
  obtain ⟨a', map', _, hdrS, readS, _, _, _⟩ := rel.live l c atC liveC
  cases mapA.symm.trans map'
  have hLeast := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdrS readS).2.2.2.1
  have hExt := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdrS readS).2.2.2.2.2
  have hBytes : ∀ off, a.value ≤ off → off < a.value + headerBytes →
      t.memory.readByte off = s.memory.readByte off := fun off lo hi =>
    readByte_of_get (mirr.bytes off (mirr.own free atC liveC mapA readS lo (by omega))
      (by omega)) (by omega)
  have hSame := readLiveHeader_of_bytes_eq mirr.size readS hBytes
  cases hSame.symm.trans readT
  exact canon l c a hdr n atC liveC objC hLt mapA readS

/-- Live call with `CanonicalFrom 0` AND `CanonicalOneLimbNaturals` (needed by `Nat`-indexed
read externals `ByteArray.get`, `String.getUTF8Byte`, `String.decodeChar` to cover both
immediate `< 2^31` and 1-limb heap `2^31 ≤ i < 2^32` indices uniformly). -/
def CanonicalNatLiveCall (mod : Spec.Module) (tables : ClosureTables)
    (name : Name) (args : Array ConcreteValue) (s : MemoryState) : Prop :=
  ∃ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (am : AddrMap),
    name = q.name ∧ q.wellFormed mod ∧ LiveArgs h q.args ∧
    MemRel true tables h s am ∧ CanonicalFrom 0 h s am ∧
    CanonicalOneLimbNaturals h s am ∧
    TraceRel (SpecValueRel am) args q.args

/-- Target oracle guarded by `CanonicalNatLiveCall`. -/
noncomputable def canonicalNatLiveTarget (mod : Spec.Module) (tables : ClosureTables)
    (base : TargetOracle) : TargetOracle :=
  fun name args s w =>
    letI := Classical.propDecidable (CanonicalNatLiveCall mod tables name args s)
    if CanonicalNatLiveCall mod tables name args s then base name args s w
    else .refuse "unexpected external call"

theorem canonicalNatLiveTarget_noExhaust {mod : Spec.Module} {tables : ClosureTables}
    {base : TargetOracle} {name : Name}
    (noExhaust : ∀ xs s w e, base name xs s w ≠ .exhausted e) :
    ∀ xs s w e, canonicalNatLiveTarget mod tables base name xs s w ≠ .exhausted e := by
  intro xs s w e h
  unfold canonicalNatLiveTarget at h
  by_cases hLive : CanonicalNatLiveCall mod tables name xs s
  · simp only [hLive, ↓reduceIte] at h
    exact noExhaust xs s w e h
  · simp only [hLive, ↓reduceIte] at h
    cases h

theorem canonicalNatLive_observe_none {mod : Spec.Module} {tables : ClosureTables}
    {base : TargetOracle} {e : ConcreteExternalEvent}
    (hBase : hostedServices.observe base e = none) :
    hostedServices.observe (canonicalNatLiveTarget mod tables base) e = none := by
  cases panic : e.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using hBase
  | false =>
      by_cases hLive : CanonicalNatLiveCall mod tables e.name
          (e.args.map ConcreteValue.ofLaneValue) e.heapBefore
      · simpa only [hostedServices, panic, canonicalNatLiveTarget, hLive, ↓reduceIte] using hBase
      · simp [hostedServices, panic, canonicalNatLiveTarget, hLive]

/-- Extract a `Nat` argument (`n < 2^32`) from a `LiveCall`: either immediate tagged
(`n ≤ maxImmediatePayload`, odd word `2*n + 1`) or a live 1-limb heap `.natural n`. -/
private inductive LiveNat32 (tables : ClosureTables) (h : Spec.Heap .bits32)
    (s : MemoryState) (am : AddrMap) (lv : LaneValue) (n : Nat) : Prop where
  | immediate (hSmall : n ≤ maxImmediatePayload)
      (hLv : lv = .word32 (Word32.encodeImmediate n hSmall))
  | heap1 (addr : Word32) (loc : Spec.Location) (cell : Spec.HeapCell .bits32) (hdr : Header)
      (hLv : lv = .word32 addr)
      (hMap : am loc = some addr)
      (hHeap : addr.classify = .heap)
      (hCell : h[loc]? = some cell)
      (hLive : cell.live = true)
      (hObj : cell.object = .natural n)
      (hRead : s.readLiveHeader addr = .ok hdr)
      (hExt : addr.value + hdr.allocationBytes.toNat ≤ s.heapCursor)
      (hRc : SpecRcRel hdr cell)
      (hObjRel : ObjectRel tables s am addr hdr cell)

private theorem nat_from_liveCall_arg {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {lv : LaneValue} {v : Spec.Value .bits32}
    {c : Content} {n : Nat}
    (rel : HeapRel tables h s am)
    (alive : LiveValue h v)
    (valRel : SpecValueRel am (ConcreteValue.ofLaneValue lv) v)
    (hContent : content h v = some c)
    (hReadNat : (Leaf.read c : Option Nat) = some n) :
    LiveNat32 tables h s am lv n := by
  cases v with
  | erased =>
      simp only [content, Option.some.injEq] at hContent
      subst hContent; simp [Leaf.read] at hReadNat
  | scalar _ =>
      simp only [content, Option.some.injEq] at hContent
      subst hContent; simp [Leaf.read] at hReadNat
  | object ref =>
      cases ref with
      | tagged k hK =>
          simp only [content, Option.some.injEq] at hContent
          subst hContent
          simp only [Leaf.read, Option.some.injEq] at hReadNat
          subst hReadNat
          generalize hCv : ConcreteValue.ofLaneValue lv = cv at valRel
          cases valRel with
          | tagged _ _ =>
              exact .immediate hK (laneValue_of_word32 hCv)
      | heap loc =>
          generalize hCv : ConcreteValue.ofLaneValue lv = cv at valRel
          cases valRel with
          | heap _ addr map isHeap =>
              have hLv : lv = .word32 addr := laneValue_of_word32 hCv
              obtain ⟨cell, cellAt, isLive⟩ := alive loc rfl
              simp only [content, cellAt] at hContent
              have hObj : cell.object = .natural n := by
                cases hO : cell.object <;> simp [hO, isLeaf] at hContent
                all_goals (obtain ⟨_, rfl⟩ := hContent; simp [Leaf.read] at hReadNat)
                subst hReadNat; rfl
              obtain ⟨addr', map', _, hdr, readHdr, ext, rcRel, objRel⟩ :=
                rel.live loc cell cellAt isLive
              cases map.symm.trans map'
              exact .heap1 addr loc cell hdr hLv map isHeap cellAt isLive hObj
                readHdr ext rcRel objRel

/-! ### `ResidentNumeric` 1-Limb & Immediate Natural Helper Runners -/

open private requireCommonOneLimb requireHeapAddress naturalHeapValidation
  requireOrdinaryOrPersistent oneLimbPayloadLow oneLimbPayloadHigh
  trapWhenTrue trapUnlessTrue equalsConst load32 u32
  from Fir.Wasm.Emit.ResidentNumeric

/-- On any `LiveNat32` with `n < 2^32` (immediate or canonical 1-limb heap),
`ResidentNumeric.validateNaturalFunction`, `naturalHighFunction`, and `naturalLowFunction`
all terminate cleanly, returning `[]`, `[.i32 0]`, and `[.i32 (UInt32.ofNat n)]`
respectively without modifying memory. -/
theorem naturalCalls_of_liveNat32 {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {tables : ClosureTables} {h : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap}
    {b : Store Unit} {lv : LaneValue} {val : Nat} {check high low : Nat}
    {ac ah al : Fir.Wasm.Function} {tc th tl : Wasm.Function}
    (memRel : ResidentMemoryRel s b.mem)
    (canon : CanonicalFrom 0 h s am)
    (canonNat : CanonicalOneLimbNaturals h s am)
    (hBase : ∀ l c a hdr, h[l]? = some c → c.live = true → am l = some a →
      s.readLiveHeader a = .ok hdr → heapBase ≤ a.value)
    (hNat : LiveNat32 tables h s am lv val)
    (hLt32 : val < UInt32.size)
    (sameC : Same ResidentNumeric.validateNaturalFunction ac)
    (sameH : Same ResidentNumeric.naturalHighFunction ah)
    (sameL : Same ResidentNumeric.naturalLowFunction al)
    (hAdaptC : FirTalos.function sm ac = .ok tc)
    (hAdaptH : FirTalos.function sm ah = .ok th)
    (hAdaptL : FirTalos.function sm al = .ok tl)
    (noCheck : nMod.imports[check]? = none)
    (noHigh : nMod.imports[high]? = none)
    (noLow : nMod.imports[low]? = none)
    (atCheck : nMod.funcs[check - nMod.imports.length]? = some tc)
    (atHigh : nMod.funcs[high - nMod.imports.length]? = some th)
    (atLow : nMod.funcs[low - nMod.imports.length]? = some tl) :
    ∃ w : Word32, lv = .word32 w ∧
      FirTalos.ResidentArrayReads.NaturalCalls {} nMod check high low b
        (UInt32.ofNat w.value) (UInt32.ofNat val) := by
  have hEqC := eq_of_same_noLocals sameC rfl
  have hEqH := eq_of_same_noLocals sameH rfl
  have hEqL := eq_of_same_noLocals sameL rfl
  subst hEqC hEqH hEqL
  cases hNat with
  | immediate hSmall hLv =>
      refine ⟨Word32.encodeImmediate val hSmall, hLv, ?_⟩
      have hOdd := Word32.encodeImmediate_and_one val hSmall
      have hCalls := FirTalos.ResidentArrayReads.naturalCalls (env := {}) (st := b)
        hOdd hAdaptC hAdaptH hAdaptL noCheck noHigh noLow atCheck atHigh atLow
      have hShr := Word32.encodeImmediate_shr_one val hSmall
      simpa only [hShr] using hCalls
  | heap1 addr loc cell hdr hLv hMap hHeap hCell hLive hObj hRead hExt hRc hObjRel =>
      refine ⟨addr, hLv, ?_⟩
      have hLt64 : val < 2 ^ 64 := Nat.lt_trans hLt32 (by decide)
      obtain ⟨hBig, hAux1, hAux3, hAllocEq⟩ :=
        canonNat loc cell addr hdr val hCell hLive hObj hLt64 hMap hRead
      obtain ⟨_, hExact, hPersZero⟩ := canon.header loc cell addr hdr hCell hLive hMap hRead
      have hGeBase : heapBase ≤ addr.value := hBase loc cell addr hdr hCell hLive hMap hRead
      have hHdr := fullHeaderMem_of_readLiveHeader memRel hRead
      have hAddrVal : (UInt32.ofNat addr.value).toNat = addr.value :=
        UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using addr.isLt)
      have hAligned : addr.value % 8 = 0 := by
        unfold Word32.classify at hHeap
        split at hHeap
        · cases hHeap
        · split at hHeap
          · cases hHeap
          · split at hHeap
            · next hMod => simpa [target] using hMod
            · cases hHeap
      have hEven : (UInt32.ofNat addr.value &&& (1 : UInt32)) = 0 := by
        apply UInt32.toNat_inj.mp
        simp only [UInt32.toNat_and, hAddrVal, UInt32.reduceToNat]
        have : addr.value &&& 1 = addr.value % 2 := Nat.and_one_is_mod addr.value
        rw [this]; omega
      have hAlignMask : (UInt32.ofNat addr.value &&& (7 : UInt32)) = 0 := by
        apply UInt32.toNat_inj.mp
        simp only [UInt32.toNat_and, hAddrVal, UInt32.reduceToNat]
        have : addr.value &&& 7 = addr.value % 8 := by
          simpa using Nat.and_two_pow_sub_one_eq_mod addr.value 3
        rw [this]; exact hAligned
      -- Extract the 1-limb payload low/high 32-bit words from `readNaturalLimbs`.
      simp only [ObjectRel, hObj, hAux1] at hObjRel
      obtain ⟨hKind, hAux0, hAllocGe, hLimbs⟩ := hObjRel
      have hLimbRead : ∃ w64 : UInt64,
          s.memory.readUInt64 (addr.value + headerBytes) = .ok w64 ∧ w64.toNat = val := by
        simp only [readNaturalLimbs, UInt32.reduceToNat, Nat.mul_zero, Nat.add_zero] at hLimbs
        cases hR64 : s.memory.readUInt64 (addr.value + headerBytes) with
        | error e => simp [hR64, Bind.bind, Except.bind] at hLimbs
        | ok w64 =>
            simp only [hR64, Bind.bind, Except.bind, pure, Except.pure] at hLimbs
            have hEq := Except.ok.inj hLimbs
            exact ⟨w64, rfl, by omega⟩
      obtain ⟨w64, hR64, hW64Val⟩ := hLimbRead
      have hPayloadBnd : addr.value + headerBytes + 8 ≤ b.mem.pages * wasmPageBytes := by
        have hSz := (MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr hRead).2.2.2.2.2
        rw [← memRel.size_eq]
        unfold naturalLimbBytes at hAllocEq
        omega
      -- Low word at `addr + 32`, high word at `addr + 36`
      have hWords : s.memory.readUInt32 (addr.value + headerBytes) = .ok (UInt32.ofNat val) ∧
          s.memory.readUInt32 (addr.value + headerBytes + 4) = .ok 0 := by
        unfold LinearMemory.readUInt64 at hR64
        cases hLo : s.memory.readUInt32 (addr.value + headerBytes) with
        | error e => rw [hLo] at hR64; cases hR64
        | ok lo =>
            rw [hLo] at hR64
            cases hHi : s.memory.readUInt32 (addr.value + headerBytes + 4) with
            | error e => rw [hHi] at hR64; cases hR64
            | ok hi =>
                rw [hHi] at hR64
                simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hR64
                have hLoEq : lo = w64.toUInt32 := by
                  rw [← hR64]; exact (LinearMemory.assembledUInt64_toUInt32 lo hi).symm
                have hHiEq : hi = (w64 >>> (32 : UInt64)).toUInt32 := by
                  rw [← hR64]; exact (LinearMemory.assembledUInt64_shiftRight_toUInt32 lo hi).symm
                constructor
                · rw [hLoEq]
                  congr 1
                  apply UInt32.toNat_inj.mp
                  simp [UInt64.toNat_toUInt32, hW64Val]
                · rw [hHiEq]
                  congr 1
                  apply UInt32.toNat_inj.mp
                  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.reduceToNat,
                    Nat.reduceMod, hW64Val, UInt32.reduceToNat]
                  rw [Nat.shiftRight_eq_div_pow]
                  unfold UInt32.size at hLt32
                  have : val / 2 ^ 32 = 0 := Nat.div_eq_of_lt hLt32
                  omega
      have hReadLow : b.mem.read32 (UInt32.ofNat addr.value + UInt32.ofNat headerBytes) =
          UInt32.ofNat val := by
        have hEq := FirTalos.Concrete.ResidentMemoryRel.readUInt32_eq_read32 memRel
          (address := addr.value + headerBytes)
          (by rw [memRel.size_eq]; omega)
        rw [hWords.1] at hEq
        have hW : UInt32.ofNat (addr.value + headerBytes) =
            UInt32.ofNat addr.value + UInt32.ofNat headerBytes := by
          apply UInt32.toNat_inj.mp
          have hSz := memRel.size_le
          rw [memRel.size_eq] at hSz
          have hLt32Addr : addr.value + headerBytes < 2 ^ 32 := by
            unfold wasmPageBytes headerBytes at hPayloadBnd
            unfold wasmPageBytes UInt32.size at hSz
            unfold headerBytes; omega
          simp [UInt32.toNat_add, hAddrVal]
        rw [← hW]
        exact (Except.ok.inj hEq).symm
      have hReadHigh : b.mem.read32 (UInt32.ofNat addr.value + UInt32.ofNat (headerBytes + 4)) =
          0 := by
        have hEq := FirTalos.Concrete.ResidentMemoryRel.readUInt32_eq_read32 memRel
          (address := addr.value + headerBytes + 4)
          (by rw [memRel.size_eq]; omega)
        rw [hWords.2] at hEq
        have hW : UInt32.ofNat (addr.value + headerBytes + 4) =
            UInt32.ofNat addr.value + UInt32.ofNat (headerBytes + 4) := by
          apply UInt32.toNat_inj.mp
          have hSz := memRel.size_le
          rw [memRel.size_eq] at hSz
          have hLt32Addr : addr.value + headerBytes + 4 < 2 ^ 32 := by
            unfold wasmPageBytes headerBytes at hPayloadBnd
            unfold wasmPageBytes UInt32.size at hSz
            unfold headerBytes; omega
          simp [UInt32.toNat_add, hAddrVal, Nat.add_assoc]
        rw [← hW]
        exact (Except.ok.inj hEq).symm
      -- Exact header flags word from `CanonicalFrom 0`
      have hFlagsWord : b.mem.read32 (UInt32.ofNat addr.value + UInt32.ofNat headerFlagsOffset) =
          if hdr.persistent then liveFlag + persistentFlag else liveFlag := by
        have hLiveFlag : hdr.live = true :=
          (MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr hRead).2.2.1
        have hW1 : hdr.words[1]? = some hdr.flags := by simp [Header.words]
        have hEx1 := hExact.wordAt 1 hdr.flags hW1
        have hEq := FirTalos.Concrete.ResidentMemoryRel.readUInt32_eq_read32 memRel
          (address := addr.value + 4)
          (by rw [memRel.size_eq]; have hB := hHdr.bound; unfold headerBytes at hB; omega)
        rw [hEx1] at hEq
        have hAdd : UInt32.ofNat (addr.value + 4) =
            UInt32.ofNat addr.value + UInt32.ofNat headerFlagsOffset := by
          apply UInt32.toNat_inj.mp
          simp [UInt32.toNat_add, hAddrVal, headerFlagsOffset]
        rw [← hAdd, ← Except.ok.inj hEq]
        unfold Header.flags
        cases hP : hdr.persistent <;> simp [hLiveFlag, liveFlag, persistentFlag]
      have hRcNonzero : hdr.persistent = false → hdr.refCount ≠ 0 := by
        intro hNotP hZ
        obtain ⟨hP, hF, hCases⟩ := hRc
        rcases hCases with ⟨hCP, _⟩ | ⟨_, hCF⟩ | ⟨_, _, hGe, _, hEq⟩
        · rw [hCP] at hP; rw [hNotP] at hP; cases hP
        · have hF0 : hdr.isFrozen = false := by unfold Header.isFrozen; rw [hZ]; decide
          rw [hF0, hCF] at hF; cases hF
        · rw [hZ] at hEq
          have : (0 : UInt32).toNat = 0 := rfl
          omega
      -- Now prove the three fields of `NaturalCalls`
      have hBnd := hHdr.bound
      have hNoOobHdr : ∀ off : Nat, off + 4 ≤ headerBytes →
          ¬ (b.mem.pages * 65536 < (UInt32.ofNat addr.value).toNat + (UInt32.ofNat off).toNat + 4) := by
        intro off hOff
        have hOffLt : off < UInt32.size := by
          unfold headerBytes at hOff; unfold UInt32.size; omega
        rw [hAddrVal, UInt32.toNat_ofNat_of_lt' hOffLt]
        unfold wasmPageBytes at hBnd; omega
      have hNoOobLo : ¬ (b.mem.pages * 65536 <
          (UInt32.ofNat addr.value).toNat + (UInt32.ofNat headerBytes).toNat + 4) := by
        rw [hAddrVal, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
        unfold wasmPageBytes at hPayloadBnd; omega
      have hNoOobHi : ¬ (b.mem.pages * 65536 <
          (UInt32.ofNat addr.value).toNat + (UInt32.ofNat (headerBytes + 4)).toNat + 4) := by
        rw [hAddrVal, show (UInt32.ofNat (headerBytes + 4)).toNat = headerBytes + 4 by decide]
        unfold wasmPageBytes at hPayloadBnd; omega
      have hEvenComm : (1 : UInt32) &&& UInt32.ofNat addr.value = 0 := by
        rw [UInt32.and_comm]; exact hEven
      have hAlignComm : (7 : UInt32) &&& UInt32.ofNat addr.value = 0 := by
        rw [UInt32.and_comm]; exact hAlignMask
      constructor
      · -- `check` (`validateNaturalFunction`)
        intro tail
        obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature hAdaptC
        obtain ⟨body, bodyOk, bodyEq⟩ := FirTalos.Correctness.function_preserves_body hAdaptC
        have hParams1 : tc.params.length = 1 := by rw [paramsEq]; rfl
        have hLocNil : tc.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
        have hRes0 : tc.results.length = 0 := by rw [resultsEq]; rfl
        have hBodyEq : body =
            [.localGet 0, .const 1, .and, .iff 0 0 [.ret]
              [.localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
               .localGet 0, .const 7, .and, .iff 0 0 [.unreachable] [],
               .localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .and,
                 .const 0, .eq, .iff 0 0 [.unreachable] [],
               .localGet 0, .load32 (UInt32.ofNat headerAllocationBytesOffset),
                 .const (UInt32.ofNat (headerBytes + naturalLimbBytes)), .eq,
                 .const 0, .eq, .iff 0 0 [.unreachable] [],
               .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .const 1, .eq,
                 .const 0, .eq, .iff 0 0 [.unreachable] [],
               .localGet 0, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
               .localGet 0, .load32 (UInt32.ofNat headerKindOffset),
                 .const ObjectKind.natural.code, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
               .localGet 0, .load32 (UInt32.ofNat headerAux0Offset),
                 .const bigNaturalMarker, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
               .localGet 0, .load32 (UInt32.ofNat headerFlagsOffset),
                 .const (liveFlag + persistentFlag), .eq,
                 .iff 0 0
                   [.localGet 0, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] []]
                   [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset),
                     .const liveFlag, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
                    .localGet 0, .load32 (UInt32.ofNat headerRefCountOffset),
                     .const 0, .eq, .iff 0 0 [.unreachable] []],
               .localGet 0, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq,
                 .iff 0 0
                   [.localGet 0, .load32 (UInt32.ofNat headerBytes),
                     .const 2147483648, .ltU, .iff 0 0 [.unreachable] []]
                   [],
               .ret]] := by
          have hBodyRaw : ResidentNumeric.validateNaturalFunction.body =
              [.localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
               .i32Const .uint32 1, .i32And,
               .ifElse [.ret]
                [.localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Const .uint32 (UInt32.ofNat heapBase), .i32LtU, .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Const .uint32 7, .i32And, .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerFlagsOffset),
                  .i32Const .uint32 liveFlag, .i32And, .i32Const .uint32 0, .i32Eq,
                  .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerAllocationBytesOffset),
                  .i32Const .uint32 (UInt32.ofNat (headerBytes + naturalLimbBytes)), .i32Eq,
                  .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerAux1Offset),
                  .i32Const .uint32 1, .i32Eq, .i32Const .uint32 0, .i32Eq,
                  .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerAux3Offset), .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerKindOffset),
                  .i32Const .uint32 ObjectKind.natural.code, .i32Eq,
                  .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerAux0Offset),
                  .i32Const .uint32 bigNaturalMarker, .i32Eq,
                  .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerFlagsOffset),
                  .i32Const .uint32 (liveFlag + persistentFlag), .i32Eq,
                  .ifElse
                    [.localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                      .i32Load .uint32 (UInt32.ofNat headerRefCountOffset),
                      .ifElse [.unreachable] []]
                    [.localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                      .i32Load .uint32 (UInt32.ofNat headerFlagsOffset),
                      .i32Const .uint32 liveFlag, .i32Eq, .i32Const .uint32 0, .i32Eq,
                      .ifElse [.unreachable] [],
                     .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                      .i32Load .uint32 (UInt32.ofNat headerRefCountOffset),
                      .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] []],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat (headerBytes + 4)),
                  .i32Const .uint32 0, .i32Eq,
                  .ifElse
                    [.localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                      .i32Load .uint32 (UInt32.ofNat headerBytes),
                      .i32Const .uint32 2147483648, .i32LtU, .ifElse [.unreachable] []]
                    [],
                 .ret]] := rfl
          have hP0 : FirTalos.findFVar?
              (ResidentNumeric.validateNaturalFunction.params.toList ++
                ResidentNumeric.validateNaturalFunction.locals.toList)
              ResidentNumeric.validateNaturalFunction.params[0]!.1 = some 0 := by decide
          have hEval : FirTalos.instructions sm ResidentNumeric.validateNaturalFunction []
              ResidentNumeric.validateNaturalFunction.body =
              .ok [.localGet 0, .const 1, .and, .iff 0 0 [.ret]
                [.localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
                 .localGet 0, .const 7, .and, .iff 0 0 [.unreachable] [],
                 .localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .and,
                   .const 0, .eq, .iff 0 0 [.unreachable] [],
                 .localGet 0, .load32 (UInt32.ofNat headerAllocationBytesOffset),
                   .const (UInt32.ofNat (headerBytes + naturalLimbBytes)), .eq,
                   .const 0, .eq, .iff 0 0 [.unreachable] [],
                 .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .const 1, .eq,
                   .const 0, .eq, .iff 0 0 [.unreachable] [],
                 .localGet 0, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
                 .localGet 0, .load32 (UInt32.ofNat headerKindOffset),
                   .const ObjectKind.natural.code, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
                 .localGet 0, .load32 (UInt32.ofNat headerAux0Offset),
                   .const bigNaturalMarker, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
                 .localGet 0, .load32 (UInt32.ofNat headerFlagsOffset),
                   .const (liveFlag + persistentFlag), .eq,
                   .iff 0 0
                     [.localGet 0, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] []]
                     [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset),
                       .const liveFlag, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
                      .localGet 0, .load32 (UInt32.ofNat headerRefCountOffset),
                       .const 0, .eq, .iff 0 0 [.unreachable] []],
                 .localGet 0, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq,
                   .iff 0 0
                     [.localGet 0, .load32 (UInt32.ofNat headerBytes),
                       .const 2147483648, .ltU, .iff 0 0 [.unreachable] []]
                     [],
                 .ret]] := by
            rw [hBodyRaw]
            have hSub : ∀ (p q : List Fir.Wasm.Instruction) (p' q' : Wasm.Program) (lbls : List (Option FVarId)),
                FirTalos.instructions sm ResidentNumeric.validateNaturalFunction lbls p = .ok p' →
                FirTalos.instructions sm ResidentNumeric.validateNaturalFunction lbls q = .ok q' →
                FirTalos.instructions sm ResidentNumeric.validateNaturalFunction lbls (p ++ q) = .ok (p' ++ q') :=
              fun p q _ _ lbls hp hq => FirTalos.ResidentArrayReads.instructions_append hp hq
            have hElse1 : FirTalos.instructions sm ResidentNumeric.validateNaturalFunction [none]
                [.localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Const .uint32 (UInt32.ofNat heapBase), .i32LtU, .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Const .uint32 7, .i32And, .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerFlagsOffset),
                  .i32Const .uint32 liveFlag, .i32And, .i32Const .uint32 0, .i32Eq,
                  .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerAllocationBytesOffset),
                  .i32Const .uint32 (UInt32.ofNat (headerBytes + naturalLimbBytes)), .i32Eq,
                  .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] []] =
                .ok [.localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
                     .localGet 0, .const 7, .and, .iff 0 0 [.unreachable] [],
                     .localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .and,
                       .const 0, .eq, .iff 0 0 [.unreachable] [],
                     .localGet 0, .load32 (UInt32.ofNat headerAllocationBytesOffset),
                       .const (UInt32.ofNat (headerBytes + naturalLimbBytes)), .eq,
                       .const 0, .eq, .iff 0 0 [.unreachable] []] := by
              simp only [FirTalos.instructions, FirTalos.instruction, hP0,
                Bind.bind, Except.bind, pure, Except.pure]
            have hElse2 : FirTalos.instructions sm ResidentNumeric.validateNaturalFunction [none]
                [.localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerAux1Offset),
                  .i32Const .uint32 1, .i32Eq, .i32Const .uint32 0, .i32Eq,
                  .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerAux3Offset), .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerKindOffset),
                  .i32Const .uint32 ObjectKind.natural.code, .i32Eq,
                  .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerAux0Offset),
                  .i32Const .uint32 bigNaturalMarker, .i32Eq,
                  .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] []] =
                .ok [.localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .const 1, .eq,
                       .const 0, .eq, .iff 0 0 [.unreachable] [],
                     .localGet 0, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
                     .localGet 0, .load32 (UInt32.ofNat headerKindOffset),
                       .const ObjectKind.natural.code, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
                     .localGet 0, .load32 (UInt32.ofNat headerAux0Offset),
                       .const bigNaturalMarker, .eq, .const 0, .eq, .iff 0 0 [.unreachable] []] := by
              simp only [FirTalos.instructions, FirTalos.instruction, hP0,
                Bind.bind, Except.bind, pure, Except.pure]
            have hElse3 : FirTalos.instructions sm ResidentNumeric.validateNaturalFunction [none]
                [.localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat headerFlagsOffset),
                  .i32Const .uint32 (liveFlag + persistentFlag), .i32Eq,
                  .ifElse
                    [.localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                      .i32Load .uint32 (UInt32.ofNat headerRefCountOffset),
                      .ifElse [.unreachable] []]
                    [.localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                      .i32Load .uint32 (UInt32.ofNat headerFlagsOffset),
                      .i32Const .uint32 liveFlag, .i32Eq, .i32Const .uint32 0, .i32Eq,
                      .ifElse [.unreachable] [],
                     .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                      .i32Load .uint32 (UInt32.ofNat headerRefCountOffset),
                      .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] []],
                 .localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                  .i32Load .uint32 (UInt32.ofNat (headerBytes + 4)),
                  .i32Const .uint32 0, .i32Eq,
                  .ifElse
                    [.localGet ResidentNumeric.validateNaturalFunction.params[0]!.1,
                      .i32Load .uint32 (UInt32.ofNat headerBytes),
                      .i32Const .uint32 2147483648, .i32LtU, .ifElse [.unreachable] []]
                    [],
                 .ret] =
                .ok [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset),
                       .const (liveFlag + persistentFlag), .eq,
                       .iff 0 0
                         [.localGet 0, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] []]
                         [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset),
                           .const liveFlag, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
                          .localGet 0, .load32 (UInt32.ofNat headerRefCountOffset),
                           .const 0, .eq, .iff 0 0 [.unreachable] []],
                     .localGet 0, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq,
                       .iff 0 0
                         [.localGet 0, .load32 (UInt32.ofNat headerBytes),
                           .const 2147483648, .ltU, .iff 0 0 [.unreachable] []]
                         [],
                     .ret] := by
              simp only [FirTalos.instructions, FirTalos.instruction, hP0,
                Bind.bind, Except.bind, pure, Except.pure]
            have hElseAll := hSub _ _ _ _ [none] hElse1 (hSub _ _ _ _ [none] hElse2 hElse3)
            simp only [List.cons_append, List.nil_append] at hElseAll
            simp only [FirTalos.instructions, FirTalos.instruction, hP0, hElseAll,
              Bind.bind, Except.bind, pure, Except.pure]
          exact Except.ok.inj (bodyOk.symm.trans hEval)
        subst hBodyEq
        apply FirTalos.Correctness.terminatesWith_of_wp_body_at noCheck atCheck
        rw [bodyEq]
        simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocNil,
          List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero,
          Wasm.wp_const_cons, Wasm.wp_and_cons, hEvenComm]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        have hNotLtBase : ¬ (UInt32.ofNat addr.value < UInt32.ofNat heapBase) := by
          rw [UInt32.lt_iff_toNat_lt, hAddrVal,
            show (UInt32.ofNat heapBase).toNat = heapBase by decide]
          omega
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero,
          Wasm.wp_const_cons, Wasm.wp_ltU_cons, hNotLtBase]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, hAlignComm]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
        rw [ite_eq_right (hNoOobHdr headerFlagsOffset (by decide)), hFlagsWord]
        have hLiveAnd : liveFlag &&& (if hdr.persistent then liveFlag + persistentFlag else liveFlag) =
            liveFlag := by
          cases hdr.persistent <;> decide
        simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, hLiveAnd, Wasm.wp_eq_cons,
          show ¬ (liveFlag = 0) by decide, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
        rw [ite_eq_right (hNoOobHdr headerAllocationBytesOffset (by decide)), hHdr.allocationBytes]
        have hAllocU : hdr.allocationBytes = UInt32.ofNat (headerBytes + naturalLimbBytes) := by
          apply UInt32.toNat_inj.mp; rw [hAllocEq]; decide
        simp only [hAllocU, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
          show ¬ ((1 : UInt32) = 0) by decide]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
        rw [ite_eq_right (hNoOobHdr headerAux1Offset (by decide)), hHdr.aux1, hAux1]
        simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
          show ¬ ((1 : UInt32) = 0) by decide]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
        rw [ite_eq_right (hNoOobHdr headerAux3Offset (by decide)), hHdr.aux3, hAux3]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
        rw [ite_eq_right (hNoOobHdr headerKindOffset (by decide)), hHdr.kind, hKind]
        simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
          show ¬ ((1 : UInt32) = 0) by decide]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
        rw [ite_eq_right (hNoOobHdr headerAux0Offset (by decide)), hHdr.aux0, hAux0]
        simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
          show ¬ ((1 : UInt32) = 0) by decide]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
        rw [ite_eq_right (hNoOobHdr headerFlagsOffset (by decide)), hFlagsWord]
        -- Finish after persistent/ordinary check
        have hTailChecks : ∀ (Q : Wasm.Assertion Unit) (ls : Wasm.Locals),
            ls = ⟨[.i32 (UInt32.ofNat addr.value)], [], []⟩ →
            Q (.Return b []) →
            Wasm.wp nMod
              [.localGet 0, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq,
                .iff 0 0 [.localGet 0, .load32 (UInt32.ofNat headerBytes), .const 2147483648, .ltU,
                  .iff 0 0 [.unreachable] []] [],
                .ret] Q b ls {} := by
          rintro Q _ rfl hQ
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,
            List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero,
            Wasm.wp_load32_cons]
          rw [ite_eq_right hNoOobHi, hReadHigh]
          simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
            Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
          rw [ite_eq_right hNoOobLo, hReadLow]
          have hNotSmall : ¬ (UInt32.ofNat val < (2147483648 : UInt32)) := by
            rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLt32,
              show (2147483648 : UInt32).toNat = 2147483648 by decide]
            have hMax : maxImmediatePayload = 2147483647 := rfl
            omega
          simp only [Wasm.wp_const_cons, Wasm.wp_ltU_cons, hNotSmall, ↓reduceIte]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
          simp [Wasm.wp_nil, Wasm.wp_ret_cons, hQ]
        cases hPers : hdr.persistent with
        | true =>
            simp only [↓reduceIte, Wasm.wp_const_cons, Wasm.wp_eq_cons]
            apply Wasm.wp_iff_cons rfl
            rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
            rw [Wasm.wp_localGet_cons]
            simp only [Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ↓reduceIte,
              List.getElem?_cons_zero]
            rw [Wasm.wp_load32_cons]
            dsimp only
            rw [ite_eq_right (hNoOobHdr headerRefCountOffset (by decide)),
              hHdr.refCount, hPersZero hPers]
            apply Wasm.wp_iff_cons rfl
            rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0)), Wasm.wp_nil]
            dsimp only
            rw [Wasm.wp_nil]
            simp only [List.take_zero, List.drop_zero, List.nil_append]
            refine hTailChecks _ _ rfl ?_
            simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams1, hRes0]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Wasm.wp_const_cons, Wasm.wp_eq_cons,
              show ¬ (liveFlag = liveFlag + persistentFlag) by decide]
            apply Wasm.wp_iff_cons rfl
            rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
            rw [Wasm.wp_localGet_cons]
            simp only [Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ↓reduceIte,
              List.getElem?_cons_zero]
            rw [Wasm.wp_load32_cons]
            dsimp only
            rw [ite_eq_right (hNoOobHdr headerFlagsOffset (by decide)), hFlagsWord, hPers]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Wasm.wp_const_cons, Wasm.wp_eq_cons]
            simp only [↓reduceIte]
            rw [Wasm.wp_const_cons, Wasm.wp_eq_cons]
            dsimp only
            rw [ite_eq_right (by decide : ¬ ((1 : UInt32) = 0))]
            apply Wasm.wp_iff_cons rfl
            rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0)), Wasm.wp_nil]
            simp only [List.take_zero, List.drop_zero, List.nil_append]
            rw [Wasm.wp_localGet_cons]
            simp only [Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ↓reduceIte,
              List.getElem?_cons_zero]
            rw [Wasm.wp_load32_cons]
            dsimp only
            rw [ite_eq_right (hNoOobHdr headerRefCountOffset (by decide)), hHdr.refCount]
            rw [Wasm.wp_const_cons, Wasm.wp_eq_cons]
            dsimp only
            rw [ite_eq_right (hRcNonzero hPers)]
            apply Wasm.wp_iff_cons rfl
            rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0)), Wasm.wp_nil]
            dsimp only
            rw [Wasm.wp_nil]
            refine hTailChecks _ _ rfl ?_
            simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams1, hRes0]
      · -- `high` (`naturalHighFunction`)
        intro tail
        obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature hAdaptH
        obtain ⟨body, bodyOk, bodyEq⟩ := FirTalos.Correctness.function_preserves_body hAdaptH
        have hParams1 : th.params.length = 1 := by rw [paramsEq]; rfl
        have hLocNil : th.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
        have hRes1 : th.results.length = 1 := by rw [resultsEq]; rfl
        have hBodyEq : body =
            [.localGet 0, .const 1, .and, .iff 0 0 [.const 0, .ret]
              [.localGet 0, .load32 (UInt32.ofNat (headerBytes + 4)), .ret]] := by
          have hEval : FirTalos.instructions sm ResidentNumeric.naturalHighFunction []
              ResidentNumeric.naturalHighFunction.body =
              (.ok [.localGet 0, .const 1, .and, .iff 0 0 [.const 0, .ret]
                [.localGet 0, .load32 (UInt32.ofNat (headerBytes + 4)), .ret]] :
                Except _ Wasm.Program) := by
            simp only [ResidentNumeric.naturalHighFunction, oneLimbPayloadHigh,
              load32, List.cons_append, List.nil_append,
              FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?,
              Bind.bind, Except.bind, pure, Except.pure]
            rfl
          exact Except.ok.inj (bodyOk.symm.trans hEval)
        subst hBodyEq
        apply FirTalos.Correctness.terminatesWith_of_wp_body_at noHigh atHigh
        rw [bodyEq]
        simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocNil,
          List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero,
          Wasm.wp_const_cons, Wasm.wp_and_cons, hEvenComm]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
        rw [ite_eq_right hNoOobHi, hReadHigh]
        simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
          Wasm.Function.numParams, hParams1, hRes1]
      · -- `low` (`naturalLowFunction`)
        intro tail
        obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature hAdaptL
        obtain ⟨body, bodyOk, bodyEq⟩ := FirTalos.Correctness.function_preserves_body hAdaptL
        have hParams1 : tl.params.length = 1 := by rw [paramsEq]; rfl
        have hLocNil : tl.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
        have hRes1 : tl.results.length = 1 := by rw [resultsEq]; rfl
        have hBodyEq : body =
            [.localGet 0, .const 1, .and, .iff 0 0 [.localGet 0, .const 1, .shrU, .ret]
              [.localGet 0, .load32 (UInt32.ofNat headerBytes), .ret]] := by
          have hEval : FirTalos.instructions sm ResidentNumeric.naturalLowFunction []
              ResidentNumeric.naturalLowFunction.body =
              (.ok [.localGet 0, .const 1, .and, .iff 0 0 [.localGet 0, .const 1, .shrU, .ret]
                [.localGet 0, .load32 (UInt32.ofNat headerBytes), .ret]] :
                Except _ Wasm.Program) := by
            simp only [ResidentNumeric.naturalLowFunction, oneLimbPayloadLow,
              load32, List.cons_append, List.nil_append,
              FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?,
              Bind.bind, Except.bind, pure, Except.pure]
            rfl
          exact Except.ok.inj (bodyOk.symm.trans hEval)
        subst hBodyEq
        apply FirTalos.Correctness.terminatesWith_of_wp_body_at noLow atLow
        rw [bodyEq]
        simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocNil,
          List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero,
          Wasm.wp_const_cons, Wasm.wp_and_cons, hEvenComm]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
        rw [ite_eq_right hNoOobLo, hReadLow]
        simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
          Wasm.Function.numParams, hParams1, hRes1]

/-! ### `ResidentByteArray.decodeNatural32Function` and Trusted `ByteArray.get` -/

/-- The trusted `ByteArray.get` helper emitted by `ResidentByteArray.internalizeAvailableTrusted`. -/
def byteArrayGetTrusted : Fir.Wasm.Function :=
  (functionsFor trustedCalls)[7]!

theorem byteArrayGetTrusted_name :
    byteArrayGetTrusted.name = ResidentByteArray.externalName ``ByteArray.get := rfl

theorem decodeNatural32_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx check high low : Nat} {b : Store Unit} {word res : UInt32}
    {tail : List Wasm.Value}
    (same : Same ResidentByteArray.decodeNatural32Function actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hCheck : FirTalos.callIndex? sm (.declaration ResidentNumeric.validateNaturalName) = some check)
    (hHigh : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some high)
    (hLow : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some low)
    (hCalls : FirTalos.ResidentArrayReads.NaturalCalls {} nMod check high low b word res)
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b (.i32 word :: tail)
      (fun final values => final = b ∧ values = .i32 res :: tail) := by
  have hEq := eq_of_same_noLocals same rfl
  subst hEq
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature hAdapt
  obtain ⟨body, bodyOk, bodyEq⟩ := FirTalos.Correctness.function_preserves_body hAdapt
  have hParams1 : adapted.params.length = 1 := by rw [paramsEq]; rfl
  have hLocNil : adapted.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hRes1 : adapted.results.length = 1 := by rw [resultsEq]; rfl
  have hBodyEq : body =
      [.localGet 0, .call check, .localGet 0, .call high, .const 0, .eq,
       .iff 0 0 [] [.unreachable], .localGet 0, .call low, .ret] := by
    have hEval : FirTalos.instructions sm ResidentByteArray.decodeNatural32Function []
        ResidentByteArray.decodeNatural32Function.body =
        .ok [.localGet 0, .call check, .localGet 0, .call high, .const 0, .eq,
             .iff 0 0 [] [.unreachable], .localGet 0, .call low, .ret] := by
      simp [ResidentByteArray.decodeNatural32Function, FirTalos.instructions,
        FirTalos.instruction, FirTalos.findFVar?, hCheck, hHigh, hLow,
        Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (bodyOk.symm.trans hEval)
  subst hBodyEq
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [bodyEq]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocNil,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hCalls.check [])
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hCalls.high [])
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hCalls.low [])
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, hParams1, hRes1]

/-- `byteArrayGetTrusted` returns the `idx`-th byte of a live `ByteArray` when `decodeNatural32`
decodes `word` to `idx`, without modifying memory. -/
theorem byteArrayGet_trusted_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function} {fnIdx decIdx : Nat}
    {s : MemoryState} {b : Store Unit} {addr : Word32} {word idx : UInt32}
    {byteVal : UInt8} {erasedVal : Wasm.Value} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel s b.mem)
    (same : Same byteArrayGetTrusted actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hDecIdx : FirTalos.callIndex? sm (.declaration ResidentByteArray.decodeNatural32Name) =
      some decIdx)
    (hDecRuns : ∀ st, TerminatesWith {} nMod decIdx b (.i32 word :: st)
      (fun final values => final = b ∧ values = .i32 idx :: st))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted)
    (hNoWrap : addr.value + headerBytes + idx.toNat < UInt32.size)
    (hByte : s.memory.readByte (addr.value + headerBytes + idx.toNat) = .ok byteVal) :
    TerminatesWith {} nMod fnIdx b (erasedVal :: .i32 word :: .i32 (UInt32.ofNat addr.value) :: tail)
      (fun final values => final = b ∧ values = .i32 (UInt32.ofNat byteVal.toNat) :: tail) := by
  have hBodySpec : FirTalos.instructions sm byteArrayGetTrusted [] byteArrayGetTrusted.body =
      .ok [.localGet 1, .call decIdx, .localSet 4,
           .localGet 0, .const (UInt32.ofNat headerBytes), .add, .localGet 4, .add,
           .load8U 0, .ret] := by
    have hSrc : FirTalos.findFVar?
        [(sourceParam, AbiKind.object), (indexParam, AbiKind.tobject), (proofParam, AbiKind.erased),
          (sizeLocal, AbiKind.uint32), (indexLocal, AbiKind.uint32)]
        sourceParam = some 0 := by decide
    have hIdxP : FirTalos.findFVar?
        [(sourceParam, AbiKind.object), (indexParam, AbiKind.tobject), (proofParam, AbiKind.erased),
          (sizeLocal, AbiKind.uint32), (indexLocal, AbiKind.uint32)]
        indexParam = some 1 := by decide
    have hIdxL : FirTalos.findFVar?
        [(sourceParam, AbiKind.object), (indexParam, AbiKind.tobject), (proofParam, AbiKind.erased),
          (sizeLocal, AbiKind.uint32), (indexLocal, AbiKind.uint32)]
        indexLocal = some 4 := by decide
    simp [byteArrayGetTrusted, functionsFor, trustedCalls,
      getFunctionFor, validateByteArrayInput,
      decodeProofNaturalIndex, dataAddress,
      FirTalos.instructions, FirTalos.instruction,
      hSrc, hIdxP, hIdxL, hDecIdx, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨hBody, hParams, hResults, hLocals⟩ :=
    adapted_body_of_same same hAdapt hBodySpec
  have hParams3 : adapted.params.length = 3 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0] := by rw [hLocals]; rfl
  obtain ⟨hInMem, hMemByte⟩ := readByte_mem_eq memRel hByte
  have hAddrVal : (UInt32.ofNat addr.value).toNat = addr.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using addr.isLt)
  have hSum : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + idx).toNat =
      addr.value + headerBytes + idx.toNat := by
    have h1 : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes).toNat =
        addr.value + headerBytes := by
      rw [UInt32.toNat_add, hAddrVal,
        show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
      exact Nat.mod_eq_of_lt (by unfold UInt32.size at hNoWrap; omega)
    rw [UInt32.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by unfold UInt32.size at hNoWrap; omega)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams3, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show (1 : Nat) < 3 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hDecRuns [])
  rintro b' _ ⟨hBEq, rfl⟩
  rw [hBEq]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ ((4 : Nat) < 3) by decide, show (4 : Nat) < 3 + 2 by decide, ↓reduceIte,
    show (4 : Nat) - 3 = 1 by decide, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_localGet_cons, Wasm.Locals.get, show (0 : Nat) < 3 by decide,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_load8U_cons]
  have hAddrComm : UInt32.ofNat headerBytes + UInt32.ofNat addr.value =
      UInt32.ofNat addr.value + UInt32.ofNat headerBytes := UInt32.add_comm _ _
  have hIdxComm : idx + (UInt32.ofNat addr.value + UInt32.ofNat headerBytes) =
      UInt32.ofNat addr.value + UInt32.ofNat headerBytes + idx := UInt32.add_comm _ _
  rw [hAddrComm, hIdxComm]
  have hNotOob : ¬ (b.mem.pages * 65536 <
      (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + idx).toNat + (0 : UInt32).toNat + 1) := by
    rw [hSum]; unfold wasmPageBytes at hInMem; simp; omega
  rw [ite_eq_right hNotOob]
  simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hResults1,
    Wasm.Function.numParams, hParams3, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, true_and]
  have hByteEq : b.mem.read8 (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + idx + 0) =
      byteVal := by
    unfold Wasm.Mem.read8
    simp only [UInt32.add_zero, hSum, hMemByte]
  rw [hByteEq]
  simp only [List.singleton_append, List.cons.injEq, Value.i32.injEq, and_true]
  apply UInt32.toNat_inj.mp
  simp [UInt8.toNat_toUInt32]

/-- Callees required by `byteArrayGetTrusted`. -/
def byteArrayGetDeps : List Fir.Wasm.Function := [
  ResidentByteArray.decodeNatural32Function,
  ResidentNumeric.validateNaturalFunction,
  ResidentNumeric.naturalHighFunction,
  ResidentNumeric.naturalLowFunction]

private theorem scalarTable_byteArrayGet_nonLeaf :
    ∀ args c, scalarTable ``ByteArray.get args = some c → ∀ o, c ≠ .leaf o := by
  intro args c hTbl o
  change (fn3? fun (b : ByteArray) (i : Nat) (_ : Gone) =>
    if h : i < b.size then some (b.get i h) else none) args = some c at hTbl
  match args with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hTbl
  | [c0, c1, c2] =>
      unfold fn3? at hTbl
      cases h0 : (Leaf.read c0 : Option ByteArray) with
      | none => simp [h0] at hTbl
      | some b =>
          cases h1 : (Leaf.read c1 : Option Nat) with
          | none => simp [h0, h1] at hTbl
          | some i =>
              cases h2 : (Leaf.read c2 : Option Gone) with
              | none => simp [h0, h1, h2] at hTbl
              | some _ =>
                  simp only [h0, h1, h2, Bind.bind, Option.bind] at hTbl
                  by_cases hLt : i < b.size
                  · simp only [hLt, ↓reduceDIte, Pure.pure, Option.some.injEq] at hTbl
                    rw [← hTbl]; intro hEq; cases hEq
                  · simp [hLt] at hTbl

/-- Extract callee index from `FirTalos.function sm actual = .ok adapted` when `Same` matches
a function whose body starts with `.localGet p :: .call (.declaration callee) :: _`. -/
private theorem callIndex_of_adapted_second {sm : Fir.Wasm.Module}
    {f actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {p : FVarId} {callee : Name} {rest : List Fir.Wasm.Instruction}
    (same : Same f actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hBody : f.body = .localGet p :: .call (.declaration callee) :: rest) :
    ∃ idx, FirTalos.callIndex? sm (.declaration callee) = some idx := by
  obtain ⟨_, bodyOk, _⟩ := FirTalos.Correctness.function_preserves_body hAdapt
  rw [same.body, hBody] at bodyOk
  simp only [FirTalos.instructions, Bind.bind, Except.bind] at bodyOk
  cases h0 : FirTalos.instruction sm actual [] (.localGet p) with
  | error e => rw [h0] at bodyOk; cases bodyOk
  | ok _ =>
      rw [h0] at bodyOk
      simp only at bodyOk
      cases h1 : FirTalos.instruction sm actual [] (.call (.declaration callee)) with
      | error e => rw [h1] at bodyOk; cases bodyOk
      | ok ins => exact let ⟨idx, hIdx, _⟩ := callIndex_of_instruction_call h1; ⟨idx, hIdx⟩

/-- Extract all three `ResidentNumeric` call indices from `FirTalos.function sm decodeNatural32Function`. -/
private theorem decodeNatural32_callIndices {sm : Fir.Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    (same : Same ResidentByteArray.decodeNatural32Function actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted) :
    ∃ check high low,
      FirTalos.callIndex? sm (.declaration ResidentNumeric.validateNaturalName) = some check ∧
      FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some high ∧
      FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some low := by
  have hEq := eq_of_same_noLocals same rfl
  subst hEq
  obtain ⟨_, bodyOk, _⟩ := FirTalos.Correctness.function_preserves_body hAdapt
  simp only [ResidentByteArray.decodeNatural32Function, FirTalos.instructions,
    FirTalos.instruction, Bind.bind, Except.bind] at bodyOk
  have hBeqSelf : ∀ x : Name, x.beq x = true := fun x => beq_self_eq_true x
  cases hC : FirTalos.callIndex? sm (.declaration ResidentNumeric.validateNaturalName) with
  | none =>
      simp [hC, FirTalos.findFVar?, BEq.beq, hBeqSelf, throw, throwThe,
        MonadExceptOf.throw, pure, Except.pure] at bodyOk
  | some check =>
      cases hH : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) with
      | none =>
          simp [hC, hH, FirTalos.findFVar?, BEq.beq, hBeqSelf, throw, throwThe,
            MonadExceptOf.throw, pure, Except.pure] at bodyOk
      | some high =>
          cases hL : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) with
          | none =>
              simp [hC, hH, hL, FirTalos.findFVar?, BEq.beq, hBeqSelf, throw, throwThe,
                MonadExceptOf.throw, pure, Except.pure] at bodyOk
          | some low => exact ⟨check, high, low, rfl, rfl, rfl⟩

/-- Compact hypothesis bundling that import slot `l` of `hosted.symbolic` is a single-result,
non-panic external declaration for `name`. -/
def OrdinaryExternalImport (hosted : HostedArtifact) (l : Nat) (name : Name) : Prop :=
  (∀ s, hosted.symbolic.imports[l]? = some s → s.key = .external name →
    s.signature.results.size = 1) ∧
  (∀ s ts, hosted.symbolic.imports[l]? = some s → s.key = .external name →
    s.externalTypes? = some ts → ts.isPanicCore = false)

/-- Polymorphic `ScalarHelperOperation` for trusted `ByteArray.get` over
`canonicalNatLiveTarget` (covers both immediate `< 2^31` and 1-limb heap `2^31 ≤ i < 2^32`
indices uniformly, with zero extra `callIndex?` hypotheses beyond `Kept`). -/
theorem byteArrayGet_trusted_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (kept : Kept art.linked.functions byteArrayGetDeps)
    (hExt : OrdinaryExternalImport hosted l ``ByteArray.get) :
    ScalarHelperOperation art hosted
      (canonicalNatLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``ByteArray.get l byteArrayGetTrusted := by
  intro rows decoded hosts d _ resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g hStart R ends store V view full z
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
    name := ``ByteArray.get
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hOrd : op.isPanicCore = false := hExt.2 srcImp types srcAt key hTypes
  have hClosed : (translated art.linked rows).imports = [] := by
    simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) :=
    translated_emitted d
  have hImpResLen : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, hResEq]; rfl
  -- Extract `decodeNatural32` and the three `ResidentNumeric` helpers from `Kept`
  obtain ⟨decIdx, hDecIdx⟩ := callIndex_of_adapted_second same hAdapt
    (f := byteArrayGetTrusted) (p := indexParam)
    (callee := ResidentByteArray.decodeNatural32Name)
    (rest := byteArrayGetTrusted.body.drop 2) (by
      simp [byteArrayGetTrusted, functionsFor,
        trustedCalls, getFunctionFor,
        validateByteArrayInput, decodeProofNaturalIndex,
        dataAddress])
  obtain ⟨acDec, adDec, sameDec, hAdaptDec, hFuncDec⟩ :=
    kept_func_at (f := ResidentByteArray.decodeNatural32Function) d kept
      (by simp [byteArrayGetDeps]) hDecIdx
  obtain ⟨checkIdx, highIdx, lowIdx, hCheckIdx, hHighIdx, hLowIdx⟩ :=
    decodeNatural32_callIndices sameDec hAdaptDec
  obtain ⟨acC, adC, sameC, hAdaptC, hFuncC⟩ :=
    kept_func_at (f := ResidentNumeric.validateNaturalFunction) d kept
      (by simp [byteArrayGetDeps]) hCheckIdx
  obtain ⟨acH, adH, sameH, hAdaptH, hFuncH⟩ :=
    kept_func_at (f := ResidentNumeric.naturalHighFunction) d kept
      (by simp [byteArrayGetDeps]) hHighIdx
  obtain ⟨acL, adL, sameL, hAdaptL, hFuncL⟩ :=
    kept_func_at (f := ResidentNumeric.naturalLowFunction) d kept
      (by simp [byteArrayGetDeps]) hLowIdx
  refine operation_helper hClosed hEmitted hFunc impAt hHostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    refine .inl ?_
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, hResTy, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hOrd ran
    have hLive : CanonicalNatLiveCall mod (ClosureTables.ofModule hosted.symbolic) ``ByteArray.get
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
      by_contra hNot
      dsimp only [op] at hTgt
      simp only [canonicalNatLiveTarget, hNot, ↓reduceIte] at hTgt
      cases hTgt
    have hScalar : scalarExternalTarget mod ``ByteArray.get
        (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev := by
      dsimp only [op] at hTgt
      simpa only [canonicalNatLiveTarget, hLive, ↓reduceIte] using hTgt
    obtain ⟨_, dDecl, cArgs, cRes, hFindD, _, _, hContentsAt, hTbl, _, _, hAns⟩ :=
      scalarExternalTarget_ok_decomp hScalar
    obtain ⟨q, hSpec, am, hQName, hWf, hLiveArgs, hMemRel, hCanon, hCanonNat, hVals⟩ := hLive
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases hFindD.symm.trans hFindWf
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
    rw [← hParamsWf] at hContentsAt
    rw [hSameArgs.1] at hContentsAt
    change (fn3? fun (b : ByteArray) (idx : Nat) (_ : Gone) =>
      if h : idx < b.size then some (b.get idx h) else none) cArgs = some cRes at hTbl
    match cArgs with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hTbl
    | [c0, c1, c2] =>
        unfold fn3? at hTbl
        cases hR0 : (Leaf.read c0 : Option ByteArray) with
        | none => simp [hR0] at hTbl
        | some ba =>
            cases hR1 : (Leaf.read c1 : Option Nat) with
            | none => simp [hR0, hR1] at hTbl
            | some idxN =>
                cases hR2 : (Leaf.read c2 : Option Gone) with
                | none => simp [hR0, hR1, hR2] at hTbl
                | some _ =>
                    simp only [hR0, hR1, hR2, Bind.bind, Option.bind] at hTbl
                    by_cases hLt : idxN < ba.size
                    · simp only [hLt, ↓reduceDIte, Pure.pure, Option.some.injEq] at hTbl
                      have hC0 : c0 = .leaf (.byteArray ba) := by
                        cases c0 with
                        | leaf o =>
                            cases o <;> simp [Leaf.read] at hR0
                            subst hR0; rfl
                        | _ => simp [Leaf.read] at hR0
                      subst hC0
                      have hCRes : cRes = .scalar (.uint8 (ba.get idxN hLt)) := by
                        rw [← hTbl]; rfl
                      rw [hCRes] at hAns
                      simp only [answer, lane, TargetReply.ok.injEq] at hAns
                      obtain ⟨rfl, rfl, rfl, rfl⟩ := hAns
                      obtain ⟨v0, v1, v2, hQList, hContent0, hContent1, _⟩ := list_mapM_eq_triple
                        (by simpa [contents] using hContentsAt)
                      have hQArr : q.args = #[v0, v1, v2] :=
                        Array.toList_inj.mp (by simpa using hQList)
                      have hLanesLen : lanes.length = 3 := by
                        have h := hVals.1
                        rw [hQArr] at h
                        simpa using h
                      obtain ⟨l0, l1, l2, rfl⟩ : ∃ l0 l1 l2, lanes = [l0, l1, l2] := by
                        match lanes with
                        | [l0, l1, l2] => exact ⟨l0, l1, l2, rfl⟩
                        | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLanesLen
                      obtain ⟨k0, k1, k2, a0, a1, a2, _, hArgsEq, hDec0, hDec1, _⟩ :=
                        decodePhysicalLanes_triple hDec
                      subst hArgsEq
                      have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) v0 := by
                        have h := hVals.2 0 (by simp) (by rw [hQArr]; simp)
                        simpa [hQArr] using h
                      have hVal1 : SpecValueRel am (ConcreteValue.ofLaneValue l1) v1 := by
                        have h := hVals.2 1 (by simp) (by rw [hQArr]; simp)
                        simpa [hQArr] using h
                      have hAlive0 : LiveValue hSpec v0 :=
                        LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                      have hAlive1 : LiveValue hSpec v1 :=
                        LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                      obtain ⟨t, hMemT, hMirr⟩ := store.mirror rel
                      have hHeapT := hMirr.heapRel hMemRel.1 hMemRel.2.blocks
                      have hCanonT := canonicalFrom_mirrors hMirr hMemRel.1 hMemRel.2.blocks hCanon
                      have hCanonNatT :=
                        canonicalOneLimbNaturals_mirrors hMirr hMemRel.1 hMemRel.2.blocks hCanonNat
                      have hBaseT : ∀ loc c w hdr, hSpec[loc]? = some c → c.live = true →
                          am loc = some w → t.readLiveHeader w = .ok hdr → heapBase ≤ w.value := by
                        intro loc c w hdr atC liveC mapW _
                        obtain ⟨w', map', _, hdrS, readS, extS, _, _⟩ :=
                          hMemRel.1.live loc c atC liveC
                        cases mapW.symm.trans map'
                        have hAbove := hMirr.above readS
                        have hFin : heapBase ≤ linkedReportFinish art.linked := by
                          show heapBase ≤ linkedReportFinish art.linked
                          rw [hStart.finish]; decide
                        omega
                      obtain ⟨addr, loc, cell, hdr, rfl, _, _, _, _, _, hObj, hReadT, hExtT, _, hObjRel⟩ :=
                        byteArray_from_liveCall_arg hHeapT hAlive0 hVal0 hContent0
                      have hNat1 := nat_from_liveCall_arg hHeapT hAlive1 hVal1 hContent1 hR1
                      simp only [ObjectRel, hObj] at hObjRel
                      obtain ⟨_, _, hSzEq, hCapLe, _, hAllocLe, hBytesRel⟩ := hObjRel
                      have hCur : t.heapCursor ≤ t.memory.size := hHeapT.frontier.cursorInBounds
                      have hSzLe : t.memory.size ≤ UInt32.size := hMemT.size_le
                      have hIdxLt32 : idxN < UInt32.size := by omega
                      obtain ⟨w1, hL1Eq, hNatCalls⟩ := naturalCalls_of_liveNat32 hMemT hCanonT hCanonNatT
                        hBaseT hNat1 hIdxLt32 sameC sameH sameL hAdaptC hAdaptH hAdaptL
                        (by rw [hClosed]; rfl) (by rw [hClosed]; rfl) (by rw [hClosed]; rfl)
                        (by rw [hClosed]; exact hFuncC) (by rw [hClosed]; exact hFuncH)
                        (by rw [hClosed]; exact hFuncL)
                      subst hL1Eq
                      have hA0 : a0 = .i32 (UInt32.ofNat addr.value) :=
                        decodePhysicalLane_word32 hDec0
                      have hA1 : a1 = .i32 (UInt32.ofNat w1.value) :=
                        decodePhysicalLane_word32 hDec1
                      subst hA0 hA1
                      have hDecRuns : ∀ st, TerminatesWith {} (translated art.linked rows) decIdx b
                          (.i32 (UInt32.ofNat w1.value) :: st)
                          (fun final values => final = b ∧ values = .i32 (UInt32.ofNat idxN) :: st) :=
                        fun st => decodeNatural32_runs sameDec hAdaptDec hCheckIdx hHighIdx hLowIdx
                          hNatCalls (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncDec)
                      have hIdxToNat : (UInt32.ofNat idxN).toNat = idxN :=
                        UInt32.toNat_ofNat_of_lt' hIdxLt32
                      have hByteAt : ba.data.toList[idxN]? = some (ba.get idxN hLt) := by
                        have hLtList : idxN < ba.data.toList.length := hLt
                        rw [List.getElem?_eq_getElem hLtList]
                        rfl
                      have hReadByte : t.memory.readByte
                          (addr.value + headerBytes + (UInt32.ofNat idxN).toNat) =
                          .ok (ba.get idxN hLt) := by
                        rw [hIdxToNat]
                        exact hBytesRel idxN (ba.get idxN hLt) hByteAt
                      have hNoWrap : addr.value + headerBytes + (UInt32.ofNat idxN).toNat <
                          UInt32.size := by rw [hIdxToNat]; omega
                      have hRuns := byteArrayGet_trusted_runs (erasedVal := a2) (tail := tail)
                        hMemT same hAdapt hDecIdx hDecRuns
                        (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc) hNoWrap hReadByte
                      have hPostRel : R a' b := by
                        rw [hA']
                        refine store.response rel rfl rfl ?_
                        refine canonicalNatLive_observe_none ?_
                        exact hostedServices_observe_scalar_none hOrd hScalar
                      refine terminatesWith_mono hRuns ?_
                      rintro final values ⟨rfl, rfl⟩
                      refine ⟨?_, hPostRel⟩
                      simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero,
                        List.cons_append, List.nil_append, ConcreteValue.toLaneValue,
                        physicalOfLane, Word32.ofUInt8]
                    · simp [hLt] at hTbl
  · intro a a' b args tail msg rel trapped ended
    have hNoEx := canonicalNatLiveTarget_noExhaust (mod := mod)
      (tables := ClosureTables.ofModule hosted.symbolic)
      (scalarExternalTarget_noExhaust_of_nonLeaf (mod := mod) (name := ``ByteArray.get)
        (fun args c hTbl _ o => scalarTable_byteArrayGet_nonLeaf args c hTbl o))
    exact absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) hOrd hNoEx trapped)

/-! ## Section 3B: `ResidentString` Internal Helper Runners & Core Read Externals -/

/-! ### Pure Lean facts for UTF-8 byte comparison and leading-byte counting -/

private def ordCode : Ordering → UInt32
  | .lt => 0
  | .eq => 1
  | .gt => 2

private theorem ordCode_eq_one_iff (o : Ordering) : (ordCode o = 1) ↔ o = .eq := by
  cases o <;> simp [ordCode]

private theorem ordCode_eq_zero_iff (o : Ordering) : (ordCode o = 0) ↔ o = .lt := by
  cases o <;> simp [ordCode]

private theorem list_compare_cons (x y : UInt8) (xs ys : List UInt8) :
    compare (x :: xs) (y :: ys) = (compareOfLessAndEq x y).then (compare xs ys) := by
  simp only [compare, Ord.compare, List.compareLex, Ordering.then]
  cases compareOfLessAndEq x y <;> rfl

private theorem list_compare_drop_eq (xs ys : List UInt8) :
    ∀ k, k ≤ xs.length → k ≤ ys.length →
      (∀ j, j < k → xs[j]? = ys[j]?) →
      compare xs ys = compare (xs.drop k) (ys.drop k) := by
  intro k
  induction k generalizing xs ys with
  | zero => intro _ _ _; simp
  | succ k ih =>
      intro hLx hLy hPre
      cases xs with
      | nil => simp at hLx
      | cons x xs' =>
          cases ys with
          | nil => simp at hLy
          | cons y ys' =>
              have h0 : x = y := Option.some.inj (by simpa using hPre 0 (Nat.zero_lt_succ k))
              subst h0
              have hEqCmp : compare (x :: xs') (x :: ys') = compare xs' ys' := by
                rw [list_compare_cons]
                have hRefl : compareOfLessAndEq x x = .eq := by simp [compareOfLessAndEq]
                rw [hRefl]; rfl
              rw [hEqCmp, List.drop_succ_cons, List.drop_succ_cons]
              exact ih xs' ys' (by simpa using hLx) (by simpa using hLy) (fun j hj => by
                simpa using hPre (j + 1) (Nat.succ_lt_succ hj))

private theorem list_compare_at_end_eq {xs ys : List UInt8}
    (hLen : xs.length = ys.length) (hPre : ∀ j, j < xs.length → xs[j]? = ys[j]?) :
    compare xs ys = .eq := by
  rw [list_compare_drop_eq xs ys xs.length (Nat.le_refl _) (by omega) hPre]
  have h1 : xs.drop xs.length = [] := List.drop_eq_nil_of_le (Nat.le_refl _)
  have h2 : ys.drop xs.length = [] := List.drop_eq_nil_of_le (by omega)
  rw [h1, h2]; rfl

private theorem list_compare_at_end_lt {xs ys : List UInt8}
    (hLt : xs.length < ys.length) (hPre : ∀ j, j < xs.length → xs[j]? = ys[j]?) :
    compare xs ys = .lt := by
  rw [list_compare_drop_eq xs ys xs.length (Nat.le_refl _) (by omega) hPre]
  have h1 : xs.drop xs.length = [] := List.drop_eq_nil_of_le (Nat.le_refl _)
  have h2 : ys.drop xs.length = ys[xs.length] :: ys.drop (xs.length + 1) :=
    List.drop_eq_getElem_cons hLt
  rw [h1, h2]; rfl

private theorem list_compare_at_end_gt {xs ys : List UInt8}
    (hGt : ys.length < xs.length) (hPre : ∀ j, j < ys.length → xs[j]? = ys[j]?) :
    compare xs ys = .gt := by
  rw [list_compare_drop_eq xs ys ys.length (by omega) (Nat.le_refl _) hPre]
  have h1 : xs.drop ys.length = xs[ys.length] :: xs.drop (ys.length + 1) :=
    List.drop_eq_getElem_cons hGt
  have h2 : ys.drop ys.length = [] := List.drop_eq_nil_of_le (Nat.le_refl _)
  rw [h1, h2]; rfl

private theorem list_compare_at_diff {xs ys : List UInt8} {k : Nat}
    (hLx : k < xs.length) (hLy : k < ys.length)
    (hPre : ∀ j, j < k → xs[j]? = ys[j]?)
    (hDiff : xs[k] ≠ ys[k]) :
    compare xs ys = if xs[k] < ys[k] then .lt else .gt := by
  rw [list_compare_drop_eq xs ys k (by omega) (by omega) hPre]
  rw [List.drop_eq_getElem_cons hLx, List.drop_eq_getElem_cons hLy, list_compare_cons]
  unfold compareOfLessAndEq
  by_cases hLt : xs[k] < ys[k]
  · simp [hLt]
  · simp [hLt, hDiff]

private theorem string_compare_eq_list_compare (s₁ s₂ : String) :
    String.compare s₁ s₂ = compare (stringUtf8Bytes s₁) (stringUtf8Bytes s₂) :=
  Array.compare_eq_compare_toList (a₁ := s₁.toByteArray.data) (a₂ := s₂.toByteArray.data)

private theorem list_compare_eq_iff (xs ys : List UInt8) :
    compare xs ys = .eq ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp
      | cons y ys' =>
          constructor
          · intro h; cases h
          · intro h; cases h
  | cons x xs' ih =>
      cases ys with
      | nil =>
          constructor
          · intro h; cases h
          · intro h; cases h
      | cons y ys' =>
          rw [list_compare_cons]
          unfold compareOfLessAndEq
          by_cases hLt : x < y
          · have hNe : x ≠ y := by intro hE; subst hE; exact Nat.lt_irrefl _ hLt
            simp [hLt, hNe]
          · by_cases hEq : x = y
            · subst hEq; simp [hLt, ih]
            · simp [hLt, hEq]

private theorem list_compare_lt_iff (xs ys : List UInt8) :
    compare xs ys = .lt ↔ xs < ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil =>
          constructor
          · intro h; cases h
          · intro h; cases h
      | cons y ys' =>
          constructor
          · intro _; exact List.Lex.nil
          · intro _; rfl
  | cons x xs' ih =>
      cases ys with
      | nil =>
          constructor
          · intro h; cases h
          · intro h; cases h
      | cons y ys' =>
          rw [list_compare_cons]
          change (compareOfLessAndEq x y).then (compare xs' ys') = .lt ↔
            List.Lex (· < ·) (x :: xs') (y :: ys')
          unfold compareOfLessAndEq
          by_cases hLt : x < y
          · simp only [hLt, ↓reduceIte, Ordering.then, true_iff]
            exact List.Lex.rel hLt
          · by_cases hEq : x = y
            · subst hEq
              simp only [hLt, ↓reduceIte, Ordering.then]
              rw [ih]
              constructor
              · intro h; exact List.Lex.cons h
              · intro h; cases h with
                | rel hL => exact (hLt hL).elim
                | cons hT => exact hT
            · simp only [hLt, hEq, ↓reduceIte, Ordering.then, reduceCtorEq, false_iff]
              intro h; cases h with
              | rel hL => exact hLt hL
              | cons _ => exact hEq rfl

private theorem string_decEq_eq_compare (s₁ s₂ : String) :
    decide (s₁ = s₂) = (String.compare s₁ s₂ == .eq) := by
  rw [string_compare_eq_list_compare]
  cases h : compare (stringUtf8Bytes s₁) (stringUtf8Bytes s₂) == .eq
  · simp only [beq_eq_false_iff_ne] at h
    have hNe : s₁ ≠ s₂ := by
      intro hEq; subst hEq
      exact h ((list_compare_eq_iff _ _).mpr rfl)
    simp [hNe]
  · simp only [beq_iff_eq] at h
    have hListEq := (list_compare_eq_iff _ _).mp h
    have hBaEq : s₁.toByteArray = s₂.toByteArray := by
      cases h1 : s₁.toByteArray with
      | mk d1 =>
          cases h2 : s₂.toByteArray with
          | mk d2 =>
              congr 1
              apply Array.toList_inj.mp
              simpa [stringUtf8Bytes, String.toUTF8, h1, h2] using hListEq
    have hEq := String.toByteArray_inj.mp hBaEq
    simp [hEq]

private theorem string_decLT_eq_compare (s₁ s₂ : String) :
    decide (s₁ < s₂) = (String.compare s₁ s₂ == .lt) := by
  rw [string_compare_eq_list_compare]
  have hIff : s₁ < s₂ ↔ compare (stringUtf8Bytes s₁) (stringUtf8Bytes s₂) = .lt := by
    rw [list_compare_lt_iff]
    change s₁.toByteArray.data < s₂.toByteArray.data ↔
      s₁.toByteArray.data.toList < s₂.toByteArray.data.toList
    rfl
  by_cases hCmp : compare (stringUtf8Bytes s₁) (stringUtf8Bytes s₂) = .lt
  · have hLt : s₁ < s₂ := hIff.mpr hCmp
    simp [hLt, hCmp]
  · have hNLt : ¬ (s₁ < s₂) := fun h => hCmp (hIff.mp h)
    simp [hNLt, hCmp]

private theorem uint8_cont_and_192 :
    ∀ b : UInt8, 128 ≤ b.toNat → b.toNat < 192 → ((b &&& (192 : UInt8)) == 128) = true := by
  decide

private theorem uint8_leadHi_and_192 :
    ∀ b : UInt8, 192 ≤ b.toNat → ((b &&& (192 : UInt8)) == 128) = false := by
  decide

private theorem uint8_leadLo_and_192 :
    ∀ b : UInt8, b.toNat ≤ 127 → ((b &&& (192 : UInt8)) == 128) = false := by
  decide

private theorem utf8EncodeChar_countLeading (c : Char) :
    (String.utf8EncodeChar c).countP (fun b => (b &&& 192) != 128) = 1 := by
  unfold String.utf8EncodeChar
  have hCont : ∀ k, k < 64 → ((UInt8.ofNat (k + 128) &&& (192 : UInt8)) == 128) = true := by
    intro k hk
    exact uint8_cont_and_192 (UInt8.ofNat (k + 128))
      (by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k + 128 < 256)]; omega)
      (by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k + 128 < 256)]; omega)
  have hLeadHi : ∀ k, 192 ≤ k → k < 256 → ((UInt8.ofNat k &&& (192 : UInt8)) == 128) = false := by
    intro k hGe hLt
    exact uint8_leadHi_and_192 (UInt8.ofNat k)
      (by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hLt]; omega)
  have hLeadLo : ∀ k, k ≤ 127 → ((UInt8.ofNat k &&& (192 : UInt8)) == 128) = false := by
    intro k hLe
    exact uint8_leadLo_and_192 (UInt8.ofNat k)
      (by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 256)]; omega)
  dsimp only
  split
  · next h1 =>
      simp only [List.countP_cons, List.countP_nil, bne, hLeadLo _ h1, Bool.not_false, ↓reduceIte]
  · split
    · next h2 =>
        have hB0 : 192 ≤ c.val.toNat / 64 % 32 + 192 ∧ c.val.toNat / 64 % 32 + 192 < 256 := by
          have := Nat.mod_lt (c.val.toNat / 64) (by decide : 0 < 32); omega
        simp only [List.countP_cons, List.countP_nil, bne,
          hLeadHi _ hB0.1 hB0.2,
          hCont _ (Nat.mod_lt _ (by decide)),
          Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    · split
      · next h3 =>
          have hB0 : 192 ≤ c.val.toNat / 4096 % 16 + 224 ∧ c.val.toNat / 4096 % 16 + 224 < 256 := by
            have := Nat.mod_lt (c.val.toNat / 4096) (by decide : 0 < 16); omega
          simp only [List.countP_cons, List.countP_nil, bne,
            hLeadHi _ hB0.1 hB0.2,
            hCont _ (Nat.mod_lt _ (by decide)),
            Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      · have hB0 : 192 ≤ c.val.toNat / 262144 % 8 + 240 ∧ c.val.toNat / 262144 % 8 + 240 < 256 := by
          have := Nat.mod_lt (c.val.toNat / 262144) (by decide : 0 < 8); omega
        simp only [List.countP_cons, List.countP_nil, bne,
          hLeadHi _ hB0.1 hB0.2,
          hCont _ (Nat.mod_lt _ (by decide)),
          Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]

/-- The number of UTF-8 leading bytes `(b &&& 192) != 128` in `stringUtf8Bytes s` equals `s.length`. -/
theorem utf8_countLeading_eq_length (s : String) :
    (stringUtf8Bytes s).countP (fun b => (b &&& 192) != 128) = s.length := by
  have hBytes : stringUtf8Bytes s = s.toList.flatMap String.utf8EncodeChar := by
    have hEq := congrArg (fun x : String => x.toByteArray.data.toList) (String.ofList_toList (s := s))
    rw [String.toByteArray_ofList] at hEq
    simpa [stringUtf8Bytes, String.toUTF8, List.utf8Encode] using hEq.symm
  rw [hBytes, String.length]
  induction s.toList with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.flatMap_cons, List.countP_append, utf8EncodeChar_countLeading, ih,
        List.length_cons]
      omega

/-! ### `ResidentString` internal helper runners -/

/-- `ResidentString.expectedAllocationFunction` computes `align8 (headerBytes + n)` without
modifying memory whenever `n + headerBytes + 7 < 2^32`. -/
theorem expectedAllocation_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function} {fnIdx : Nat}
    {b : Store Unit} {n : UInt32} {tail : List Wasm.Value}
    (same : Same ResidentString.expectedAllocationFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted)
    (hNoWrap : n.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size) :
    TerminatesWith {} nMod fnIdx b (.i32 n :: tail)
      (fun final values => final = b ∧
        values = .i32 (UInt32.ofNat (align8 (headerBytes + n.toNat))) :: tail) := by
  have hSpec : FirTalos.instructions sm ResidentString.expectedAllocationFunction []
      ResidentString.expectedAllocationFunction.body =
      .ok [.localGet 0, .const (UInt32.ofNat (headerBytes + target.heapAlignment - 1)), .add,
           .localSet 1, .localGet 1, .localGet 0, .ltU, .iff 0 0 [.unreachable] [],
           .localGet 1, .const 3, .shrU, .localSet 2,
           .localGet 2, .localGet 2, .add, .localSet 1,
           .localGet 1, .localGet 1, .add, .localSet 1,
           .localGet 1, .localGet 1, .add, .ret] := by
    have hBodyRaw : ResidentString.expectedAllocationFunction.body =
        [.localGet ResidentString.expectedAllocationFunction.params[0]!.1,
         .i32Const .uint32 (UInt32.ofNat (headerBytes + target.heapAlignment - 1)), .i32Add,
         .localSet ResidentString.expectedAllocationFunction.locals[0]!.1,
         .localGet ResidentString.expectedAllocationFunction.locals[0]!.1,
         .localGet ResidentString.expectedAllocationFunction.params[0]!.1, .i32LtU,
         .ifElse [.unreachable] [],
         .localGet ResidentString.expectedAllocationFunction.locals[0]!.1,
         .i32Const .uint32 3, .i32ShrU,
         .localSet ResidentString.expectedAllocationFunction.locals[1]!.1,
         .localGet ResidentString.expectedAllocationFunction.locals[1]!.1,
         .localGet ResidentString.expectedAllocationFunction.locals[1]!.1, .i32Add,
         .localSet ResidentString.expectedAllocationFunction.locals[0]!.1,
         .localGet ResidentString.expectedAllocationFunction.locals[0]!.1,
         .localGet ResidentString.expectedAllocationFunction.locals[0]!.1, .i32Add,
         .localSet ResidentString.expectedAllocationFunction.locals[0]!.1,
         .localGet ResidentString.expectedAllocationFunction.locals[0]!.1,
         .localGet ResidentString.expectedAllocationFunction.locals[0]!.1, .i32Add, .ret] := rfl
    have hP0 : FirTalos.findFVar?
        (ResidentString.expectedAllocationFunction.params.toList ++
          ResidentString.expectedAllocationFunction.locals.toList)
        ResidentString.expectedAllocationFunction.params[0]!.1 = some 0 := by decide
    have hL0 : FirTalos.findFVar?
        (ResidentString.expectedAllocationFunction.params.toList ++
          ResidentString.expectedAllocationFunction.locals.toList)
        ResidentString.expectedAllocationFunction.locals[0]!.1 = some 1 := by decide
    have hL1 : FirTalos.findFVar?
        (ResidentString.expectedAllocationFunction.params.toList ++
          ResidentString.expectedAllocationFunction.locals.toList)
        ResidentString.expectedAllocationFunction.locals[1]!.1 = some 2 := by decide
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL0, hL1,
      Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hSpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0] := by rw [hLocals]; rfl
  have hAddNat : (UInt32.ofNat (headerBytes + target.heapAlignment - 1) + n).toNat =
      n.toNat + 39 := by
    have h39 : headerBytes + target.heapAlignment - 1 = 39 := by decide
    rw [h39] at hNoWrap ⊢
    rw [UInt32.toNat_add, show (UInt32.ofNat 39).toNat = 39 by decide]
    have hLt : 39 + n.toNat < 2 ^ 32 := by unfold UInt32.size at hNoWrap; omega
    rw [Nat.mod_eq_of_lt hLt]; omega
  have hNotLt : ¬ (UInt32.ofNat (headerBytes + target.heapAlignment - 1) + n < n) := by
    rw [UInt32.lt_iff_toNat_lt, hAddNat]; omega
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.set?, show ¬ ((1 : Nat) < 1) by decide, show (1 : Nat) < 3 by decide,
    Nat.sub_self, List.set_cons_zero, Wasm.wp_ltU_cons]
  rw [ite_eq_right hNotLt]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd,
    show ¬ ((1 : Nat) < 1) by decide, show (1 : Nat) < 3 by decide, ↓reduceIte,
    Nat.sub_self, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?,
    show ¬ ((2 : Nat) < 1) by decide, show (2 : Nat) < 3 by decide,
    show (2 : Nat) - 1 = 1 by decide, List.set_cons_succ, List.set_cons_zero,
    List.getElem?_cons_succ, Wasm.wp_add_cons, Wasm.wp_ret_cons,
    FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams1, hResults1,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.singleton_append, List.cons.injEq, Value.i32.injEq, true_and, and_true]
  apply UInt32.toNat_inj.mp
  set x := UInt32.ofNat (headerBytes + target.heapAlignment - 1) + n
  have hx : x.toNat = n.toNat + 39 := hAddNat
  have hShr : (x >>> ((3 : UInt32) % 32)).toNat = (n.toNat + 39) / 8 := by
    rw [UInt32.toNat_shiftRight, show (UInt32.toNat ((3 : UInt32) % 32) % 32) = 3 by decide, hx,
      Nat.shiftRight_eq_div_pow]
  have hBound : align8 (headerBytes + n.toNat) < 2 ^ 32 := by
    unfold align8; unfold headerBytes at hNoWrap ⊢; unfold UInt32.size at hNoWrap
    have hAlign : target.heapAlignment = 8 := rfl
    omega
  have hMul8 : 8 * ((n.toNat + 39) / 8) = align8 (headerBytes + n.toNat) := by
    unfold align8 headerBytes; omega
  simp only [UInt32.toNat_add, hShr, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hBound]
  have h2 : (n.toNat + 39) / 8 + (n.toNat + 39) / 8 < 2 ^ 32 := by omega
  have h4 : 2 * ((n.toNat + 39) / 8) + 2 * ((n.toNat + 39) / 8) < 2 ^ 32 := by omega
  have h8 : 4 * ((n.toNat + 39) / 8) + 4 * ((n.toNat + 39) / 8) < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h2]
  have hEq2 : (n.toNat + 39) / 8 + (n.toNat + 39) / 8 = 2 * ((n.toNat + 39) / 8) := by omega
  rw [hEq2, Nat.mod_eq_of_lt h4]
  have hEq4 : 2 * ((n.toNat + 39) / 8) + 2 * ((n.toNat + 39) / 8) = 4 * ((n.toNat + 39) / 8) := by omega
  rw [hEq4, Nat.mod_eq_of_lt h8]
  omega

/-- `ResidentString.byteLengthFunction` loads `hdr.aux1` without modifying memory. -/
theorem stringByteLength_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function} {fnIdx : Nat}
    {s : MemoryState} {b : Store Unit} {addr : Word32} {hdr : Header}
    {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel s b.mem)
    (same : Same ResidentString.byteLengthFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted)
    (hRead : s.readLiveHeader addr = .ok hdr) :
    TerminatesWith {} nMod fnIdx b (.i32 (UInt32.ofNat addr.value) :: tail)
      (fun final values => final = b ∧ values = .i32 hdr.aux1 :: tail) := by
  have hEq := eq_of_same_noLocals same rfl
  subst hEq
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature hAdapt
  obtain ⟨body, bodyOk, bodyEq⟩ := FirTalos.Correctness.function_preserves_body hAdapt
  have hParams1 : adapted.params.length = 1 := by rw [paramsEq]; rfl
  have hLocNil : adapted.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hRes1 : adapted.results.length = 1 := by rw [resultsEq]; rfl
  have hBodyEq : body = [.localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .ret] := by
    have hBodyRaw : ResidentString.byteLengthFunction.body =
        [.localGet ResidentString.byteLengthFunction.params[0]!.1,
         .i32Load .uint32 (UInt32.ofNat headerAux1Offset), .ret] := rfl
    have hP0 : FirTalos.findFVar?
        (ResidentString.byteLengthFunction.params.toList ++
          ResidentString.byteLengthFunction.locals.toList)
        ResidentString.byteLengthFunction.params[0]!.1 = some 0 := by decide
    have hEval : FirTalos.instructions sm ResidentString.byteLengthFunction []
        ResidentString.byteLengthFunction.body =
        .ok [.localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .ret] := by
      rw [hBodyRaw]
      simp only [FirTalos.instructions, FirTalos.instruction, hP0,
        Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (bodyOk.symm.trans hEval)
  subst hBodyEq
  have hHdr := fullHeaderMem_of_readLiveHeader memRel hRead
  have hBnd := hHdr.bound
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [bodyEq]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocNil,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero,
    Wasm.wp_load32_cons]
  rw [ite_eq_right (by
    rw [show (UInt32.ofNat headerAux1Offset).toNat = 20 by decide]
    unfold headerBytes wasmPageBytes at hBnd; omega), hHdr.aux1]
  simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, hParams1, hRes1]

/-- `ResidentString.validateFunction` succeeds with unchanged memory on any live `String`
satisfying `CanonicalFrom 0` and `heapBase ≤ addr.value`. -/
theorem stringValidate_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {tables : ClosureTables} {h : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function} {fnIdx expIdx : Nat}
    {b : Store Unit} {addr : Word32} {loc : Spec.Location} {cell : Spec.HeapCell .bits32}
    {hdr : Header} {str : String} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel s b.mem)
    (canon : CanonicalFrom 0 h s am)
    (hGeBase : heapBase ≤ addr.value)
    (hCell : h[loc]? = some cell) (hLive : cell.live = true)
    (hObj : cell.object = .string str) (hMap : am loc = some addr)
    (hRead : s.readLiveHeader addr = .ok hdr)
    (hRc : SpecRcRel hdr cell)
    (hObjRel : ObjectRel tables s am addr hdr cell)
    (same : Same ResidentString.validateFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hExpIdx : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) =
      some expIdx)
    (hExpRuns : ∀ (n : UInt32) st, n.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size →
      TerminatesWith {} nMod expIdx b (.i32 n :: st)
        (fun final values => final = b ∧
          values = .i32 (UInt32.ofNat (align8 (headerBytes + n.toNat))) :: st))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b (.i32 (UInt32.ofNat addr.value) :: tail)
      (fun final values => final = b ∧ values = tail) := by
  have hBodySpec : FirTalos.instructions sm ResidentString.validateFunction []
      ResidentString.validateFunction.body =
      .ok [.localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
           .localGet 0, .const 7, .and, .iff 0 0 [.unreachable] [],
           .localGet 0, .load32 (UInt32.ofNat headerKindOffset),
             .const ObjectKind.string.code, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
           .localGet 0, .load32 (UInt32.ofNat headerAux0Offset),
             .const stringUtf8Marker, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
           .localGet 0, .load32 (UInt32.ofNat headerAux2Offset), .iff 0 0 [.unreachable] [],
           .localGet 0, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
           .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 1,
           .localGet 0, .load32 (UInt32.ofNat headerAllocationBytesOffset),
             .localGet 1, .call expIdx, .ltU, .iff 0 0 [.unreachable] [],
           .localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .eq,
           .iff 0 0
             [.localGet 0, .load32 (UInt32.ofNat headerRefCountOffset),
               .const 0, .eq, .const 0, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [], .ret]
             [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset),
               .const (liveFlag + persistentFlag), .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
              .localGet 0, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] [],
              .ret]] := by
    have hBodyRaw : ResidentString.validateFunction.body =
        [.localGet ResidentString.validateFunction.params[0]!.1,
          .i32Const .uint32 (UInt32.ofNat heapBase), .i32LtU, .ifElse [.unreachable] [],
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Const .uint32 7, .i32And, .ifElse [.unreachable] [],
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerKindOffset),
          .i32Const .uint32 ObjectKind.string.code, .i32Eq, .i32Const .uint32 0, .i32Eq,
          .ifElse [.unreachable] [],
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerAux0Offset),
          .i32Const .uint32 stringUtf8Marker, .i32Eq, .i32Const .uint32 0, .i32Eq,
          .ifElse [.unreachable] [],
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerAux2Offset), .ifElse [.unreachable] [],
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerAux3Offset), .ifElse [.unreachable] [],
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerAux1Offset),
          .localSet ResidentString.validateFunction.locals[0]!.1,
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerAllocationBytesOffset),
          .localGet ResidentString.validateFunction.locals[0]!.1,
          .call (.declaration ResidentString.expectedAllocationName), .i32LtU,
          .ifElse [.unreachable] [],
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerFlagsOffset),
          .i32Const .uint32 liveFlag, .i32Eq,
         .ifElse
           [.localGet ResidentString.validateFunction.params[0]!.1,
             .i32Load .uint32 (UInt32.ofNat headerRefCountOffset),
             .i32Const .uint32 0, .i32Eq, .i32Const .uint32 0, .i32Eq,
             .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [], .ret]
           [.localGet ResidentString.validateFunction.params[0]!.1,
             .i32Load .uint32 (UInt32.ofNat headerFlagsOffset),
             .i32Const .uint32 (liveFlag + persistentFlag), .i32Eq,
             .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
            .localGet ResidentString.validateFunction.params[0]!.1,
             .i32Load .uint32 (UInt32.ofNat headerRefCountOffset), .ifElse [.unreachable] [],
            .ret]] := rfl
    rw [hBodyRaw]
    have hP0 : FirTalos.findFVar?
        (ResidentString.validateFunction.params.toList ++ ResidentString.validateFunction.locals.toList)
        ResidentString.validateFunction.params[0]!.1 = some 0 := by decide
    have hL0 : FirTalos.findFVar?
        (ResidentString.validateFunction.params.toList ++ ResidentString.validateFunction.locals.toList)
        ResidentString.validateFunction.locals[0]!.1 = some 1 := by decide
    have hPart1 : FirTalos.instructions sm ResidentString.validateFunction []
        [.localGet ResidentString.validateFunction.params[0]!.1,
          .i32Const .uint32 (UInt32.ofNat heapBase), .i32LtU, .ifElse [.unreachable] [],
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Const .uint32 7, .i32And, .ifElse [.unreachable] [],
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerKindOffset),
          .i32Const .uint32 ObjectKind.string.code, .i32Eq, .i32Const .uint32 0, .i32Eq,
          .ifElse [.unreachable] [],
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerAux0Offset),
          .i32Const .uint32 stringUtf8Marker, .i32Eq, .i32Const .uint32 0, .i32Eq,
          .ifElse [.unreachable] []] =
        .ok [.localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
             .localGet 0, .const 7, .and, .iff 0 0 [.unreachable] [],
             .localGet 0, .load32 (UInt32.ofNat headerKindOffset),
               .const ObjectKind.string.code, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
             .localGet 0, .load32 (UInt32.ofNat headerAux0Offset),
               .const stringUtf8Marker, .eq, .const 0, .eq, .iff 0 0 [.unreachable] []] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hP0,
        Bind.bind, Except.bind, pure, Except.pure]
    have hPart2 : FirTalos.instructions sm ResidentString.validateFunction []
        [.localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerAux2Offset), .ifElse [.unreachable] [],
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerAux3Offset), .ifElse [.unreachable] [],
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerAux1Offset),
          .localSet ResidentString.validateFunction.locals[0]!.1,
         .localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerAllocationBytesOffset),
          .localGet ResidentString.validateFunction.locals[0]!.1,
          .call (.declaration ResidentString.expectedAllocationName), .i32LtU,
          .ifElse [.unreachable] []] =
        .ok [.localGet 0, .load32 (UInt32.ofNat headerAux2Offset), .iff 0 0 [.unreachable] [],
             .localGet 0, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
             .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 1,
             .localGet 0, .load32 (UInt32.ofNat headerAllocationBytesOffset),
               .localGet 1, .call expIdx, .ltU, .iff 0 0 [.unreachable] []] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL0, hExpIdx,
        Bind.bind, Except.bind, pure, Except.pure]
    have hPart3 : FirTalos.instructions sm ResidentString.validateFunction []
        [.localGet ResidentString.validateFunction.params[0]!.1,
          .i32Load .uint32 (UInt32.ofNat headerFlagsOffset),
          .i32Const .uint32 liveFlag, .i32Eq,
         .ifElse
           [.localGet ResidentString.validateFunction.params[0]!.1,
             .i32Load .uint32 (UInt32.ofNat headerRefCountOffset),
             .i32Const .uint32 0, .i32Eq, .i32Const .uint32 0, .i32Eq,
             .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [], .ret]
           [.localGet ResidentString.validateFunction.params[0]!.1,
             .i32Load .uint32 (UInt32.ofNat headerFlagsOffset),
             .i32Const .uint32 (liveFlag + persistentFlag), .i32Eq,
             .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
            .localGet ResidentString.validateFunction.params[0]!.1,
             .i32Load .uint32 (UInt32.ofNat headerRefCountOffset), .ifElse [.unreachable] [],
            .ret]] =
        .ok [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .eq,
             .iff 0 0
               [.localGet 0, .load32 (UInt32.ofNat headerRefCountOffset),
                 .const 0, .eq, .const 0, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [], .ret]
               [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset),
                 .const (liveFlag + persistentFlag), .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
                .localGet 0, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] [],
                .ret]] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hP0,
        Bind.bind, Except.bind, pure, Except.pure]
    have hAll := FirTalos.ResidentArrayReads.instructions_append hPart1
      (FirTalos.ResidentArrayReads.instructions_append hPart2 hPart3)
    simpa only [List.cons_append, List.nil_append] using hAll
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hResults0 : adapted.results.length = 0 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [hLocals]; rfl
  obtain ⟨hHeap, _, hLiveFlag, hAllocMin, hAllocAlign, hAllocMem⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr hRead
  obtain ⟨_, hExact, hPersZero⟩ := canon.header loc cell addr hdr hCell hLive hMap hRead
  simp only [ObjectRel, hObj] at hObjRel
  obtain ⟨hKind, hAux0, hAux1, hAux2, hAux3, hAllocGe, _⟩ := hObjRel
  have hHdr := fullHeaderMem_of_readLiveHeader memRel hRead
  have hBnd := hHdr.bound
  have hAddrVal : (UInt32.ofNat addr.value).toNat = addr.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using addr.isLt)
  have hNoOobHdr : ∀ off : Nat, off + 4 ≤ headerBytes →
      ¬ (b.mem.pages * 65536 < (UInt32.ofNat addr.value).toNat + (UInt32.ofNat off).toNat + 4) := by
    intro off hOff
    have hOffLt : off < UInt32.size := by unfold headerBytes at hOff; unfold UInt32.size; omega
    rw [hAddrVal, UInt32.toNat_ofNat_of_lt' hOffLt]
    unfold wasmPageBytes at hBnd; omega
  have hNotLtBase : ¬ (UInt32.ofNat addr.value < UInt32.ofNat heapBase) := by
    rw [UInt32.lt_iff_toNat_lt, hAddrVal, show (UInt32.ofNat heapBase).toNat = heapBase by decide]
    omega
  have hAligned : addr.value % 8 = 0 := by
    unfold Word32.classify at hHeap
    split at hHeap
    · cases hHeap
    · split at hHeap
      · cases hHeap
      · split at hHeap
        · next hMod => simpa [target] using hMod
        · cases hHeap
  have hAlignComm : (7 : UInt32) &&& UInt32.ofNat addr.value = 0 := by
    rw [UInt32.and_comm]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_and, hAddrVal, UInt32.reduceToNat]
    have : addr.value &&& 7 = addr.value % 8 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod addr.value 3
    rw [this]; exact hAligned
  have hFlagsWord : b.mem.read32 (UInt32.ofNat addr.value + UInt32.ofNat headerFlagsOffset) =
      if hdr.persistent then liveFlag + persistentFlag else liveFlag := by
    have hW1 : hdr.words[1]? = some hdr.flags := by simp [Header.words]
    have hEx1 := hExact.wordAt 1 hdr.flags hW1
    have hEq := FirTalos.Concrete.ResidentMemoryRel.readUInt32_eq_read32 memRel
      (address := addr.value + 4)
      (by rw [memRel.size_eq]; unfold headerBytes at hBnd; omega)
    rw [hEx1] at hEq
    have hAdd : UInt32.ofNat (addr.value + 4) =
        UInt32.ofNat addr.value + UInt32.ofNat headerFlagsOffset := by
      apply UInt32.toNat_inj.mp
      simp [UInt32.toNat_add, hAddrVal, headerFlagsOffset]
    rw [← hAdd, ← Except.ok.inj hEq]
    unfold Header.flags
    cases hP : hdr.persistent <;> simp [hLiveFlag, liveFlag, persistentFlag]
  have hRcNonzero : hdr.persistent = false → hdr.refCount ≠ 0 := by
    intro hNotP hZ
    obtain ⟨hP, hF, hCases⟩ := hRc
    rcases hCases with ⟨hCP, _⟩ | ⟨_, hCF⟩ | ⟨_, _, hGe, _, hEq⟩
    · rw [hCP] at hP; rw [hNotP] at hP; cases hP
    · have hF0 : hdr.isFrozen = false := by unfold Header.isFrozen; rw [hZ]; decide
      rw [hF0, hCF] at hF; cases hF
    · rw [hZ] at hEq
      have : (0 : UInt32).toNat = 0 := rfl
      omega
  have hNoWrapExp : hdr.aux1.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size := by
    have hSzLe : s.memory.size ≤ UInt32.size := memRel.size_le
    have hBasePos : 7 < heapBase := by decide
    have h39 : headerBytes + target.heapAlignment - 1 = headerBytes + 7 := by decide
    rw [h39, hAux1]
    omega
  have hAlignLe : align8 (headerBytes + hdr.aux1.toNat) ≤ hdr.allocationBytes.toNat := by
    have hAlign8 : target.heapAlignment = 8 := by decide
    rw [hAlign8] at hAllocAlign
    rw [hAux1]
    unfold align8
    omega
  have hNotLtAlloc : ¬ (hdr.allocationBytes < UInt32.ofNat (align8 (headerBytes + hdr.aux1.toNat))) := by
    rw [UInt32.lt_iff_toNat_lt]
    have hLt32 : align8 (headerBytes + hdr.aux1.toNat) < UInt32.size := by
      have hSzLe : s.memory.size ≤ UInt32.size := memRel.size_le
      have hBasePos : 0 < heapBase := by decide
      omega
    rw [UInt32.toNat_ofNat_of_lt' hLt32]
    omega
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_ltU_cons, hNotLtBase]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, hAlignComm]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right (hNoOobHdr headerKindOffset (by decide)), hHdr.kind, hKind]
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
    show ¬ ((1 : UInt32) = 0) by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right (hNoOobHdr headerAux0Offset (by decide)), hHdr.aux0, hAux0]
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte,
    show ¬ ((1 : UInt32) = 0) by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right (hNoOobHdr headerAux2Offset (by decide)), hHdr.aux2, hAux2]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right (hNoOobHdr headerAux3Offset (by decide)), hHdr.aux3, hAux3]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right (hNoOobHdr headerAux1Offset (by decide)), hHdr.aux1]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton,
    show ¬ ((1 : Nat) < 1) by decide, show (1 : Nat) < 1 + 1 by decide, ↓reduceIte,
    Nat.sub_self, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Nat.zero_lt_one, List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right (hNoOobHdr headerAllocationBytesOffset (by decide)), hHdr.allocationBytes]
  apply Wasm.wp_call_tw (hExpRuns hdr.aux1 [.i32 hdr.allocationBytes] hNoWrapExp)
  rintro b' _ ⟨hBEq, rfl⟩
  rw [hBEq]
  simp only [Wasm.wp_ltU_cons]
  rw [ite_eq_right hNotLtAlloc]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right (hNoOobHdr headerFlagsOffset (by decide)), hFlagsWord]
  cases hPers : hdr.persistent with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
        Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
      rw [ite_eq_right (hNoOobHdr headerRefCountOffset (by decide)), hHdr.refCount]
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons,
        show ¬ (hdr.refCount = 0) from hRcNonzero hPers, ↓reduceIte,
        show ¬ ((1 : UInt32) = 0) by decide]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
      simp [Wasm.wp_nil, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
        Wasm.Function.numParams, hParams1, hResults0]
  | true =>
      simp only [↓reduceIte, Wasm.wp_const_cons, Wasm.wp_eq_cons,
        show ¬ (liveFlag + persistentFlag = liveFlag) by decide]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
        Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
      rw [ite_eq_right (hNoOobHdr headerFlagsOffset (by decide)), hFlagsWord, hPers]
      simp only [↓reduceIte, Wasm.wp_const_cons, Wasm.wp_eq_cons,
        show ¬ ((1 : UInt32) = 0) by decide]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
        ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_load32_cons]
      rw [ite_eq_right (hNoOobHdr headerRefCountOffset (by decide)), hHdr.refCount,
        hPersZero hPers]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
      simp [Wasm.wp_nil, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
        Wasm.Function.numParams, hParams1, hResults0]

/-- `ResidentString.countLeadingFunction` counts bytes with `(b &&& 192) != 128` in a live
byte slice of length `bytes.length`, without modifying memory. -/
theorem stringCountLeading_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function} {fnIdx : Nat}
    {s : MemoryState} {b : Store Unit} {base : Nat} {bytes : List UInt8}
    {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel s b.mem)
    (same : Same ResidentString.countLeadingFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted)
    (hLenLt : bytes.length < UInt32.size)
    (hNoWrap : base + bytes.length ≤ UInt32.size)
    (hBytes : BytesRel s base bytes) :
    TerminatesWith {} nMod fnIdx b
      (.i32 (UInt32.ofNat bytes.length) :: .i32 (UInt32.ofNat base) :: tail)
      (fun final values => final = b ∧
        values = .i32 (UInt32.ofNat (bytes.countP (fun x => (x &&& 192) != 128))) :: tail) := by
  have hBodySpec : FirTalos.instructions sm ResidentString.countLeadingFunction []
      ResidentString.countLeadingFunction.body =
      .ok [.const 0, .localSet 4,
           .loop 0 0
             [.localGet 1, .const 0, .eq, .iff 0 0 [.localGet 4, .ret] [],
              .localGet 0, .load8U 0, .localSet 2,
              .localGet 2, .const 192, .and, .const 128, .eq,
              .iff 0 0 [.const 0, .localSet 3] [.const 1, .localSet 3],
              .localGet 4, .localGet 3, .add, .localSet 4,
              .localGet 0, .const 1, .add, .localSet 0,
              .localGet 1, .const 1, .sub, .localSet 1,
              .br 0]] := by
    have hBodyRaw : ResidentString.countLeadingFunction.body =
        [.i32Const .uint32 0, .localSet ResidentString.countLeadingFunction.locals[2]!.1,
         .loop ⟨`countLeadingLoop⟩
           [.localGet ResidentString.countLeadingFunction.params[1]!.1,
            .i32Const .uint32 0, .i32Eq,
            .ifElse [.localGet ResidentString.countLeadingFunction.locals[2]!.1, .ret] [],
            .localGet ResidentString.countLeadingFunction.params[0]!.1,
            .i32Load8U .uint32 0, .localSet ResidentString.countLeadingFunction.locals[0]!.1,
            .localGet ResidentString.countLeadingFunction.locals[0]!.1,
            .i32Const .uint32 192, .i32And, .i32Const .uint32 128, .i32Eq,
            .ifElse
              [.i32Const .uint32 0, .localSet ResidentString.countLeadingFunction.locals[1]!.1]
              [.i32Const .uint32 1, .localSet ResidentString.countLeadingFunction.locals[1]!.1],
            .localGet ResidentString.countLeadingFunction.locals[2]!.1,
            .localGet ResidentString.countLeadingFunction.locals[1]!.1, .i32Add,
            .localSet ResidentString.countLeadingFunction.locals[2]!.1,
            .localGet ResidentString.countLeadingFunction.params[0]!.1,
            .i32Const .uint32 1, .i32Add,
            .localSet ResidentString.countLeadingFunction.params[0]!.1,
            .localGet ResidentString.countLeadingFunction.params[1]!.1,
            .i32Const .uint32 1, .i32Sub,
            .localSet ResidentString.countLeadingFunction.params[1]!.1,
            .br ⟨`countLeadingLoop⟩]] := rfl
    have hP0 : FirTalos.findFVar?
        (ResidentString.countLeadingFunction.params.toList ++
          ResidentString.countLeadingFunction.locals.toList)
        ResidentString.countLeadingFunction.params[0]!.1 = some 0 := by decide
    have hP1 : FirTalos.findFVar?
        (ResidentString.countLeadingFunction.params.toList ++
          ResidentString.countLeadingFunction.locals.toList)
        ResidentString.countLeadingFunction.params[1]!.1 = some 1 := by decide
    have hL0 : FirTalos.findFVar?
        (ResidentString.countLeadingFunction.params.toList ++
          ResidentString.countLeadingFunction.locals.toList)
        ResidentString.countLeadingFunction.locals[0]!.1 = some 2 := by decide
    have hL1 : FirTalos.findFVar?
        (ResidentString.countLeadingFunction.params.toList ++
          ResidentString.countLeadingFunction.locals.toList)
        ResidentString.countLeadingFunction.locals[1]!.1 = some 3 := by decide
    have hL2 : FirTalos.findFVar?
        (ResidentString.countLeadingFunction.params.toList ++
          ResidentString.countLeadingFunction.locals.toList)
        ResidentString.countLeadingFunction.locals[2]!.1 = some 4 := by decide
    have hLbl : FirTalos.findLabel? [some ⟨`countLeadingLoop⟩] ⟨`countLeadingLoop⟩ = some 0 := by
      decide
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hP1, hL0, hL1, hL2, hLbl,
      Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams2 : adapted.params.length = 2 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams2, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_const_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ ((4 : Nat) < 2) by decide, show (4 : Nat) < 2 + 3 by decide, ↓reduceIte,
    show (4 : Nat) - 2 = 2 by decide, List.set_cons_succ, List.set_cons_zero]
  let Inv : Store Unit → Wasm.Locals → Prop := fun st ls =>
    st = b ∧ ∃ k bLoc incLoc, k ≤ bytes.length ∧
      ls = ⟨[.i32 (UInt32.ofNat (base + k)), .i32 (UInt32.ofNat (bytes.length - k))],
            [.i32 bLoc, .i32 incLoc,
             .i32 (UInt32.ofNat ((bytes.take k).countP (fun x => (x &&& 192) != 128)))],
            []⟩
  let μ : Store Unit → Wasm.Locals → Nat := fun _ ls =>
    match (ls.params[1]? : Option Wasm.Value) with
    | some (Wasm.Value.i32 rem) => rem.toNat
    | _ => 0
  apply Wasm.wp_loop_cons (Inv := Inv) (μ := μ)
  · exact ⟨rfl, 0, 0, 0, Nat.zero_le _, by simp⟩
  · rintro st ls ⟨hStEq, k, bLoc, incLoc, hLe, rfl⟩
    subst st
    have hRemLt : bytes.length - k < UInt32.size := by omega
    have hAccLe : (bytes.take k).countP (fun x => (x &&& 192) != 128) ≤ k :=
      Nat.le_trans List.countP_le_length (by simp [hLe])
    have hAccLt : (bytes.take k).countP (fun x => (x &&& 192) != 128) < UInt32.size := by omega
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show (1 : Nat) < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    by_cases hDone : k = bytes.length
    · subst hDone
      simp only [Nat.sub_self, show (UInt32.ofNat 0 = (0 : UInt32)) from rfl, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ ((4 : Nat) < 2) by decide, show (4 : Nat) < 2 + 3 by decide, ↓reduceIte,
        show (4 : Nat) - 2 = 2 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_ret_cons, List.take_length]
      simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams2, hResults1]
    · have hLt : k < bytes.length := by omega
      have hRemNe : UInt32.ofNat (bytes.length - k) ≠ 0 := by
        intro hZ
        have hN := congrArg UInt32.toNat hZ
        rw [UInt32.toNat_ofNat_of_lt' hRemLt] at hN
        have : (0 : UInt32).toNat = 0 := rfl
        omega
      simp only [hRemNe, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
      have hPtrLt : base + k < UInt32.size := by omega
      have hByteAt : bytes[k]? = some bytes[k] := List.getElem?_eq_getElem hLt
      obtain ⟨hInMem, hMemByte⟩ := readByte_mem_eq memRel (hBytes k bytes[k] hByteAt)
      have hNotOob : ¬ (b.mem.pages * 65536 < (UInt32.ofNat (base + k)).toNat + (0 : UInt32).toNat + 1) := by
        rw [UInt32.toNat_ofNat_of_lt' hPtrLt]; unfold wasmPageBytes at hInMem; simp; omega
      have hRead8 : b.mem.read8 (UInt32.ofNat (base + k) + 0) = bytes[k] := by
        unfold Wasm.Mem.read8
        simp only [UInt32.add_zero, UInt32.toNat_ofNat_of_lt' hPtrLt, hMemByte]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show (0 : Nat) < 2 by decide, ↓reduceIte, List.getElem?_cons_zero,
        Wasm.wp_load8U_cons]
      rw [ite_eq_right hNotOob, hRead8]
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
        show ¬ ((2 : Nat) < 2) by decide, show (2 : Nat) < 2 + 3 by decide, ↓reduceIte,
        Nat.sub_self, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons]
      have hContEq : ((192 : UInt32) &&& bytes[k].toUInt32 = 128) ↔
          ((bytes[k] &&& (192 : UInt8)) == 128) = true := by
        rw [beq_iff_eq, UInt32.and_comm]
        constructor
        · intro hE
          apply UInt8.toNat_inj.mp
          have hN := congrArg UInt32.toNat hE
          simp only [UInt32.toNat_and, UInt8.toNat_toUInt32, UInt32.reduceToNat] at hN
          simpa [UInt8.toNat_and] using hN
        · intro hE
          apply UInt32.toNat_inj.mp
          have hN := congrArg UInt8.toNat hE
          simp only [UInt8.toNat_and, UInt8.reduceToNat] at hN
          simpa [UInt32.toNat_and, UInt8.toNat_toUInt32] using hN
      have hTakeSucc : (bytes.take (k + 1)).countP (fun x => (x &&& 192) != 128) =
          (bytes.take k).countP (fun x => (x &&& 192) != 128) +
            if (bytes[k] &&& 192) == 128 then 0 else 1 := by
        rw [List.take_succ_eq_append_getElem hLt, List.countP_append]
        simp only [List.countP_cons, List.countP_nil, bne]
        cases (bytes[k] &&& 192) == 128 <;> simp
      have hPtrSucc : (1 : UInt32) + UInt32.ofNat (base + k) = UInt32.ofNat (base + (k + 1)) := by
        rw [show (1 : UInt32) = UInt32.ofNat 1 from rfl, ← UInt32.ofNat_add]
        congr 1; omega
      have hRemPred : UInt32.ofNat (bytes.length - k) - 1 = UInt32.ofNat (bytes.length - (k + 1)) := by
        apply UInt32.toNat_inj.mp
        have hLe1 : (1 : UInt32) ≤ UInt32.ofNat (bytes.length - k) := by
          rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hRemLt]
          have : (1 : UInt32).toNat = 1 := rfl; omega
        rw [UInt32.toNat_sub_of_le _ _ hLe1,
          UInt32.toNat_ofNat_of_lt' hRemLt,
          UInt32.toNat_ofNat_of_lt' (by omega : bytes.length - (k + 1) < UInt32.size)]
        have : (1 : UInt32).toNat = 1 := rfl; omega
      have hMeas : bytes.length - (k + 1) < bytes.length - k := by omega
      have hBranch : ∀ (Q : Wasm.Assertion Unit) (inc : UInt32),
          inc = (if (bytes[k] &&& 192) == 128 then 0 else 1) →
          Q (.Break 0 b
            ⟨[.i32 (UInt32.ofNat (base + (k + 1))), .i32 (UInt32.ofNat (bytes.length - (k + 1)))],
             [.i32 bytes[k].toUInt32, .i32 inc,
              .i32 (UInt32.ofNat ((bytes.take (k + 1)).countP (fun x => (x &&& 192) != 128)))], []⟩) →
          Wasm.wp nMod
            [.localGet 4, .localGet 3, .add, .localSet 4,
             .localGet 0, .const 1, .add, .localSet 0,
             .localGet 1, .const 1, .sub, .localSet 1, .br 0] Q b
            ⟨[.i32 (UInt32.ofNat (base + k)), .i32 (UInt32.ofNat (bytes.length - k))],
             [.i32 bytes[k].toUInt32, .i32 inc,
              .i32 (UInt32.ofNat ((bytes.take k).countP (fun x => (x &&& 192) != 128)))], []⟩ {} := by
        intro Q inc hInc hQ
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          Nat.reduceAdd, show ¬ ((4 : Nat) < 2) by decide, show (4 : Nat) < 5 by decide,
          show ¬ ((3 : Nat) < 2) by decide, show (3 : Nat) < 5 by decide,
          show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide, ↓reduceIte,
          show (4 : Nat) - 2 = 2 by decide, show (3 : Nat) - 2 = 1 by decide,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Wasm.wp_add_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?, List.set_cons_succ, List.set_cons_zero,
          Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_br_cons, hPtrSucc, hRemPred]
        have hAccNext : inc + UInt32.ofNat ((bytes.take k).countP (fun x => (x &&& 192) != 128)) =
            UInt32.ofNat ((bytes.take (k + 1)).countP (fun x => (x &&& 192) != 128)) := by
          rw [hInc, hTakeSucc]
          have hAccSuccLt : (bytes.take k).countP (fun x => (x &&& 192) != 128) + 1 < UInt32.size := by
            omega
          apply UInt32.toNat_inj.mp
          cases (bytes[k] &&& 192) == 128
          · simp only [Bool.false_eq_true, ↓reduceIte, UInt32.toNat_add, UInt32.reduceToNat,
              UInt32.toNat_ofNat_of_lt' hAccLt,
              UInt32.toNat_ofNat_of_lt' hAccSuccLt]
            have hModLt : 1 + (bytes.take k).countP (fun x => (x &&& 192) != 128) < 2 ^ 32 := by
              unfold UInt32.size at hAccSuccLt; omega
            rw [Nat.mod_eq_of_lt hModLt]; omega
          · simp [UInt32.toNat_ofNat_of_lt' hAccLt]
        rw [hAccNext]
        exact hQ
      by_cases hIsCont : (192 : UInt32) &&& bytes[k].toUInt32 = 128
      · rw [ite_eq_left hIsCont]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          List.length_cons, List.length_nil, Nat.reduceAdd, show ¬ ((3 : Nat) < 2) by decide,
          show (3 : Nat) < 5 by decide, ↓reduceIte, show (3 : Nat) - 2 = 1 by decide,
          List.set_cons_succ, List.set_cons_zero, Wasm.wp_nil, List.take_zero, List.drop_zero,
          List.nil_append]
        refine hBranch _ 0 (by rw [hContEq.mp hIsCont]; rfl) ?_
        refine ⟨⟨rfl, k + 1, bytes[k].toUInt32, 0, by omega, rfl⟩, ?_⟩
        simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
          UInt32.toNat_ofNat_of_lt' hRemLt,
          UInt32.toNat_ofNat_of_lt' (by omega : bytes.length - (k + 1) < UInt32.size)]
        exact hMeas
      · rw [ite_eq_right hIsCont]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          List.length_cons, List.length_nil, Nat.reduceAdd, show ¬ ((3 : Nat) < 2) by decide,
          show (3 : Nat) < 5 by decide, ↓reduceIte, show (3 : Nat) - 2 = 1 by decide,
          List.set_cons_succ, List.set_cons_zero, Wasm.wp_nil, List.take_zero, List.drop_zero,
          List.nil_append]
        have hNotCont : ((bytes[k] &&& 192) == 128) = false :=
          Bool.eq_false_iff.mpr (fun ht => hIsCont (hContEq.mpr ht))
        refine hBranch _ 1 (by rw [hNotCont]; rfl) ?_
        refine ⟨⟨rfl, k + 1, bytes[k].toUInt32, 1, by omega, rfl⟩, ?_⟩
        simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
          UInt32.toNat_ofNat_of_lt' hRemLt,
          UInt32.toNat_ofNat_of_lt' (by omega : bytes.length - (k + 1) < UInt32.size)]
        exact hMeas

/-- `ResidentString.makeNatural32Function` on an immediate payload (`val.toNat < 2^31`)
returns the tagged immediate `2 * val + 1` without allocating or modifying memory. -/
theorem stringMakeNatural32_immediate_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function} {fnIdx mkIdx : Nat}
    {b : Store Unit} {val : UInt32} {tail : List Wasm.Value}
    (hPages : 0 < b.mem.pages)
    (same : Same ResidentString.makeNatural32Function actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hMkIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some mkIdx)
    (hMkRuns : ∀ st, TerminatesWith {} nMod mkIdx b (.i32 0 :: .i32 val :: st)
      (fun final values => final = b ∧ values = .i32 (UInt32.ofNat (2 * val.toNat + 1)) :: st))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b (.i32 val :: tail)
      (fun final values => final = b ∧ values = .i32 (UInt32.ofNat (2 * val.toNat + 1)) :: tail) := by
  have hBodySpec : FirTalos.instructions sm ResidentString.makeNatural32Function []
      ResidentString.makeNatural32Function.body =
      .ok [.localGet 0, .const 0, .call mkIdx,
           .localSet 1, .const 0, .load32 0, .localSet 2,
           .const 0, .localGet 1, .store32 0,
           .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 2, .store32 0,
           .localGet 3, .ret] := by
    have hBodyRaw : ResidentString.makeNatural32Function.body =
        [.localGet ResidentString.makeNatural32Function.params[0]!.1,
         .i32Const .uint32 0,
         .call (.declaration ResidentNumeric.makeNaturalName),
         .localSet ResidentString.makeNatural32Function.locals[0]!.1,
         .i32Const .uint32 0, .i32Load .uint32 0,
         .localSet ResidentString.makeNatural32Function.locals[1]!.1,
         .i32Const .uint32 0, .localGet ResidentString.makeNatural32Function.locals[0]!.1,
         .i32Store .uint32 0,
         .i32Const .uint32 0, .i32Load .tobject 0,
         .localSet ResidentString.makeNatural32Function.locals[2]!.1,
         .i32Const .uint32 0, .localGet ResidentString.makeNatural32Function.locals[1]!.1,
         .i32Store .uint32 0,
         .localGet ResidentString.makeNatural32Function.locals[2]!.1, .ret] := rfl
    rw [hBodyRaw]
    have hP0 : FirTalos.findFVar?
        (ResidentString.makeNatural32Function.params.toList ++ ResidentString.makeNatural32Function.locals.toList)
        ResidentString.makeNatural32Function.params[0]!.1 = some 0 := by decide
    have hL0 : FirTalos.findFVar?
        (ResidentString.makeNatural32Function.params.toList ++ ResidentString.makeNatural32Function.locals.toList)
        ResidentString.makeNatural32Function.locals[0]!.1 = some 1 := by decide
    have hL1 : FirTalos.findFVar?
        (ResidentString.makeNatural32Function.params.toList ++ ResidentString.makeNatural32Function.locals.toList)
        ResidentString.makeNatural32Function.locals[1]!.1 = some 2 := by decide
    have hL2 : FirTalos.findFVar?
        (ResidentString.makeNatural32Function.params.toList ++ ResidentString.makeNatural32Function.locals.toList)
        ResidentString.makeNatural32Function.locals[2]!.1 = some 3 := by decide
    simp [FirTalos.instructions, FirTalos.instruction, hP0, hL0, hL1, hL2, hMkIdx,
      Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero,
    Wasm.wp_const_cons]
  apply Wasm.wp_call_tw (hMkRuns [])
  rintro b' _ ⟨hBEq, rfl⟩
  rw [hBEq]
  exact wp_retypeRaw_ret (locals := ⟨[.i32 val], [.i32 0, .i32 0, .i32 0], []⟩)
    (rawIdx := 1) (savedIdx := 2) (resIdx := 3) (val := UInt32.ofNat (2 * val.toNat + 1))
    (rest := functionTerminal sm actual) hPages
    (by simp) (by simp) (by simp) (by decide) (by decide)
    (by simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams1, hResults1])

/-- Wrapper connecting `ResidentNat.terminatesWith_makeNaturalImmediate_of_adapted` to `Same`. -/
theorem makeNaturalImmediate_of_same {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function} {mkIdx : Nat}
    {b : Store Unit} {val : UInt32} {tail : List Wasm.Value}
    (same : Same ResidentNumeric.makeNaturalFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (notImport : nMod.imports[mkIdx]? = none)
    (found : nMod.funcs[mkIdx - nMod.imports.length]? = some adapted)
    (hSmall : val.toNat ≤ maxImmediatePayload) :
    TerminatesWith {} nMod mkIdx b (.i32 0 :: .i32 val :: tail)
      (fun final values => final = b ∧ values = .i32 (UInt32.ofNat (2 * val.toNat + 1)) :: tail) := by
  have hEq := eq_of_same_noLocals same rfl
  subst hEq
  have hRuns := FirTalos.Concrete.ResidentNat.terminatesWith_makeNaturalImmediate_of_adapted
    (env := {}) (store := b) (payload := val.toNat) (tail := tail)
    hAdapt hSmall notImport found
  have hVal : UInt32.ofNat val.toNat = val := UInt32.ofNat_toNat
  have hEnc : (Word32.encodeImmediate val.toNat hSmall).value = 2 * val.toNat + 1 := by
    simp [Word32.encodeImmediate]; omega
  simpa only [List.cons_append, List.nil_append, hVal, hEnc] using hRuns

/-- UTF-8 byte-width helper matching `ResidentString.utf8WidthFunction`. -/
def utf8LeadingWidth (b : UInt32) : UInt32 :=
  if b < 128 then 1
  else if b < 192 then 1
  else if b < 224 then 2
  else if b < 240 then 3
  else if b < 248 then 4
  else 1

/-- `ResidentString.utf8WidthFunction` returns `utf8LeadingWidth byte0` without touching memory. -/
theorem stringUtf8Width_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function} {fnIdx : Nat}
    {b : Store Unit} {byte0 : UInt32} {tail : List Wasm.Value}
    (same : Same ResidentString.utf8WidthFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b (.i32 byte0 :: tail)
      (fun final values => final = b ∧ values = .i32 (utf8LeadingWidth byte0) :: tail) := by
  have hEq := eq_of_same_noLocals same rfl
  subst hEq
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature hAdapt
  obtain ⟨body, bodyOk, bodyEq⟩ := FirTalos.Correctness.function_preserves_body hAdapt
  have hParams1 : adapted.params.length = 1 := by rw [paramsEq]; rfl
  have hLocNil : adapted.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hRes1 : adapted.results.length = 1 := by rw [resultsEq]; rfl
  have hBodyEq : body =
      [.localGet 0, .const 128, .ltU, .iff 0 0 [.const 1, .ret]
        [.localGet 0, .const 192, .ltU, .iff 0 0 [.const 1, .ret]
          [.localGet 0, .const 224, .ltU, .iff 0 0 [.const 2, .ret]
            [.localGet 0, .const 240, .ltU, .iff 0 0 [.const 3, .ret]
              [.localGet 0, .const 248, .ltU, .iff 0 0 [.const 4, .ret]
                [.const 1, .ret]]]]]] := by
    have hBodyRaw : ResidentString.utf8WidthFunction.body =
        [.localGet ResidentString.utf8WidthFunction.params[0]!.1, .i32Const .uint32 128, .i32LtU,
         .ifElse [.i32Const .uint32 1, .ret]
          [.localGet ResidentString.utf8WidthFunction.params[0]!.1, .i32Const .uint32 192, .i32LtU,
           .ifElse [.i32Const .uint32 1, .ret]
            [.localGet ResidentString.utf8WidthFunction.params[0]!.1, .i32Const .uint32 224, .i32LtU,
             .ifElse [.i32Const .uint32 2, .ret]
              [.localGet ResidentString.utf8WidthFunction.params[0]!.1, .i32Const .uint32 240, .i32LtU,
               .ifElse [.i32Const .uint32 3, .ret]
                [.localGet ResidentString.utf8WidthFunction.params[0]!.1, .i32Const .uint32 248, .i32LtU,
                 .ifElse [.i32Const .uint32 4, .ret]
                  [.i32Const .uint32 1, .ret]]]]]] := rfl
    have hP0 : FirTalos.findFVar?
        (ResidentString.utf8WidthFunction.params.toList ++
          ResidentString.utf8WidthFunction.locals.toList)
        ResidentString.utf8WidthFunction.params[0]!.1 = some 0 := by decide
    have hEval : FirTalos.instructions sm ResidentString.utf8WidthFunction []
        ResidentString.utf8WidthFunction.body =
        .ok [.localGet 0, .const 128, .ltU, .iff 0 0 [.const 1, .ret]
              [.localGet 0, .const 192, .ltU, .iff 0 0 [.const 1, .ret]
                [.localGet 0, .const 224, .ltU, .iff 0 0 [.const 2, .ret]
                  [.localGet 0, .const 240, .ltU, .iff 0 0 [.const 3, .ret]
                    [.localGet 0, .const 248, .ltU, .iff 0 0 [.const 4, .ret]
                      [.const 1, .ret]]]]]] := by
      rw [hBodyRaw]
      simp only [FirTalos.instructions, FirTalos.instruction, hP0,
        Bind.bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (bodyOk.symm.trans hEval)
  subst hBodyEq
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [bodyEq]
  unfold utf8LeadingWidth
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocNil,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_ltU_cons]
  by_cases h1 : byte0 < 128
  · simp only [h1, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp [Wasm.wp_const_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
      Wasm.Function.numParams, hParams1, hRes1]
  · simp only [h1, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
    by_cases h2 : byte0 < 192
    · simp only [h2, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp [Wasm.wp_const_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
        Wasm.Function.numParams, hParams1, hRes1]
    · simp only [h2, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
        ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
      by_cases h3 : byte0 < 224
      · simp only [h3, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp [Wasm.wp_const_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
          Wasm.Function.numParams, hParams1, hRes1]
      · simp only [h3, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
        by_cases h4 : byte0 < 240
        · simp only [h4, ↓reduceIte]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          simp [Wasm.wp_const_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
            Wasm.Function.numParams, hParams1, hRes1]
        · simp only [h4, ↓reduceIte]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
            ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
          by_cases h5 : byte0 < 248
          · simp only [h5, ↓reduceIte]
            apply Wasm.wp_iff_cons rfl
            rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
            simp [Wasm.wp_const_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
              Wasm.Function.numParams, hParams1, hRes1]
          · simp only [h5, ↓reduceIte]
            apply Wasm.wp_iff_cons rfl
            rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
            simp [Wasm.wp_const_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
              Wasm.Function.numParams, hParams1, hRes1]

/-! ### Generic callee-index extraction from `Same` + `FirTalos.function` -/

mutual
/-- Structural check whether a symbolic instruction contains `.call (.declaration callee)`. -/
def containsDeclCallOne (callee : Name) : Fir.Wasm.Instruction → Bool
  | .call (.declaration n) => n == callee
  | .block _ b => containsDeclCall callee b
  | .loop _ b => containsDeclCall callee b
  | .ifElse a b => containsDeclCall callee a || containsDeclCall callee b
  | _ => false

/-- Structural check whether a symbolic instruction list contains `.call (.declaration callee)`. -/
def containsDeclCall (callee : Name) : List Fir.Wasm.Instruction → Bool
  | [] => false
  | i :: rest => containsDeclCallOne callee i || containsDeclCall callee rest
end

private theorem callIndex_of_instructions_contains {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {callee : Name} :
    ∀ {p : List Fir.Wasm.Instruction} {labels : List (Option FVarId)} {q : Wasm.Program},
      FirTalos.instructions sm f labels p = .ok q →
      containsDeclCall callee p = true →
      ∃ idx, FirTalos.callIndex? sm (.declaration callee) = some idx
  | [], _, _, _, hIn => by simp [containsDeclCall] at hIn
  | i :: rest, labels, q, hOk, hIn => by
      simp only [FirTalos.instructions, Bind.bind, Except.bind] at hOk
      cases hOne : FirTalos.instruction sm f labels i with
      | error e => rw [hOne] at hOk; cases hOk
      | ok i' =>
          rw [hOne] at hOk
          cases hRest : FirTalos.instructions sm f labels rest with
          | error e => rw [hRest] at hOk; cases hOk
          | ok q' =>
              simp only [containsDeclCall, Bool.or_eq_true] at hIn
              rcases hIn with hInI | hInR
              · cases i with
                | call target =>
                    cases target with
                    | runtime _ => simp [containsDeclCallOne] at hInI
                    | declaration n =>
                        simp only [containsDeclCallOne, beq_iff_eq] at hInI
                        subst hInI
                        exact let ⟨idx, hIdx, _⟩ := callIndex_of_instruction_call hOne; ⟨idx, hIdx⟩
                | block lbl body =>
                    simp only [containsDeclCallOne] at hInI
                    simp only [FirTalos.instruction, Bind.bind, Except.bind] at hOne
                    cases hB : FirTalos.instructions sm f (some lbl :: labels) body with
                    | error e => rw [hB] at hOne; cases hOne
                    | ok b' => exact callIndex_of_instructions_contains hB hInI
                | loop lbl body =>
                    simp only [containsDeclCallOne] at hInI
                    simp only [FirTalos.instruction, Bind.bind, Except.bind] at hOne
                    cases hB : FirTalos.instructions sm f (some lbl :: labels) body with
                    | error e => rw [hB] at hOne; cases hOne
                    | ok b' => exact callIndex_of_instructions_contains hB hInI
                | ifElse a b =>
                    simp only [containsDeclCallOne, Bool.or_eq_true] at hInI
                    simp only [FirTalos.instruction, Bind.bind, Except.bind] at hOne
                    cases hA : FirTalos.instructions sm f (none :: labels) a with
                    | error e => rw [hA] at hOne; cases hOne
                    | ok a' =>
                        rw [hA] at hOne
                        cases hB : FirTalos.instructions sm f (none :: labels) b with
                        | error e => rw [hB] at hOne; cases hOne
                        | ok b' =>
                            rcases hInI with hInA | hInB
                            · exact callIndex_of_instructions_contains hA hInA
                            · exact callIndex_of_instructions_contains hB hInB
                | _ => simp [containsDeclCallOne] at hInI
              · exact callIndex_of_instructions_contains hRest hInR
termination_by p => sizeOf p

theorem callIndex_of_same_contains {sm : Fir.Wasm.Module} {f actual : Fir.Wasm.Function}
    {adapted : Wasm.Function} {callee : Name}
    (same : Same f actual) (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hIn : containsDeclCall callee f.body = true) :
    ∃ idx, FirTalos.callIndex? sm (.declaration callee) = some idx := by
  obtain ⟨_, bodyOk, _⟩ := FirTalos.Correctness.function_preserves_body hAdapt
  rw [same.body] at bodyOk
  exact callIndex_of_instructions_contains bodyOk hIn

/-! ### `String.compare` (`ResidentString.stringCompareFunction`) -/

/-- `ResidentString.stringCompareFunction` executes `String.compare s₁ s₂` returning
`0` (`.lt`), `1` (`.eq`), or `2` (`.gt`) without modifying memory. -/
theorem stringCompare_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx valIdx lenIdx : Nat}
    {s : MemoryState} {b : Store Unit}
    {lAddr rAddr : Word32} {lHdr rHdr : Header} {s₁ s₂ : String}
    {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel s b.mem)
    (same : Same ResidentString.stringCompareFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hValIdx : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenIdx : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hValL : ∀ st, TerminatesWith {} nMod valIdx b (.i32 (UInt32.ofNat lAddr.value) :: st)
      (fun final values => final = b ∧ values = st))
    (hValR : ∀ st, TerminatesWith {} nMod valIdx b (.i32 (UInt32.ofNat rAddr.value) :: st)
      (fun final values => final = b ∧ values = st))
    (hLenL : ∀ st, TerminatesWith {} nMod lenIdx b (.i32 (UInt32.ofNat lAddr.value) :: st)
      (fun final values => final = b ∧ values = .i32 lHdr.aux1 :: st))
    (hLenR : ∀ st, TerminatesWith {} nMod lenIdx b (.i32 (UInt32.ofNat rAddr.value) :: st)
      (fun final values => final = b ∧ values = .i32 rHdr.aux1 :: st))
    (hLAux1 : lHdr.aux1.toNat = (stringUtf8Bytes s₁).length)
    (hRAux1 : rHdr.aux1.toNat = (stringUtf8Bytes s₂).length)
    (hLNoWrap : lAddr.value + headerBytes + (stringUtf8Bytes s₁).length ≤ UInt32.size)
    (hRNoWrap : rAddr.value + headerBytes + (stringUtf8Bytes s₂).length ≤ UInt32.size)
    (hLBytes : BytesRel s (lAddr.value + headerBytes) (stringUtf8Bytes s₁))
    (hRBytes : BytesRel s (rAddr.value + headerBytes) (stringUtf8Bytes s₂))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b
      (.i32 (UInt32.ofNat rAddr.value) :: .i32 (UInt32.ofNat lAddr.value) :: tail)
      (fun final values => final = b ∧ values = .i32 (ordCode (String.compare s₁ s₂)) :: tail) := by
  have hBodySpec : FirTalos.instructions sm ResidentString.stringCompareFunction []
      ResidentString.stringCompareFunction.body =
      .ok [.localGet 0, .call valIdx, .localGet 1, .call valIdx,
           .localGet 0, .call lenIdx, .localSet 2,
           .localGet 1, .call lenIdx, .localSet 3,
           .const 0, .localSet 4,
           .loop 0 0
             [.localGet 4, .localGet 2, .eq,
              .iff 0 0
                [.localGet 4, .localGet 3, .eq,
                 .iff 0 0 [.const 1, .ret] [.const 0, .ret]] [],
              .localGet 4, .localGet 3, .eq,
              .iff 0 0 [.const 2, .ret] [],
              .localGet 0, .localGet 4, .add, .load8U (UInt32.ofNat headerBytes),
              .localGet 1, .localGet 4, .add, .load8U (UInt32.ofNat headerBytes),
              .eq,
              .iff 0 0 []
                [.localGet 0, .localGet 4, .add, .load8U (UInt32.ofNat headerBytes),
                 .localGet 1, .localGet 4, .add, .load8U (UInt32.ofNat headerBytes),
                 .ltU,
                 .iff 0 0 [.const 0, .ret] [.const 2, .ret]],
              .localGet 4, .const 1, .add, .localSet 4,
              .br 0]] := by
    have hBodyRaw : ResidentString.stringCompareFunction.body =
        [.localGet ResidentString.stringCompareFunction.params[0]!.1,
         .call (.declaration ResidentString.validateName),
         .localGet ResidentString.stringCompareFunction.params[1]!.1,
         .call (.declaration ResidentString.validateName),
         .localGet ResidentString.stringCompareFunction.params[0]!.1,
         .call (.declaration ResidentString.byteLengthName),
         .localSet ResidentString.stringCompareFunction.locals[0]!.1,
         .localGet ResidentString.stringCompareFunction.params[1]!.1,
         .call (.declaration ResidentString.byteLengthName),
         .localSet ResidentString.stringCompareFunction.locals[1]!.1,
         .i32Const .uint32 0,
         .localSet ResidentString.stringCompareFunction.locals[2]!.1,
         .loop ⟨`stringCompareLoop⟩
           [.localGet ResidentString.stringCompareFunction.locals[2]!.1,
            .localGet ResidentString.stringCompareFunction.locals[0]!.1, .i32Eq,
            .ifElse
              [.localGet ResidentString.stringCompareFunction.locals[2]!.1,
               .localGet ResidentString.stringCompareFunction.locals[1]!.1, .i32Eq,
               .ifElse [.i32Const .uint8 1, .ret] [.i32Const .uint8 0, .ret]] [],
            .localGet ResidentString.stringCompareFunction.locals[2]!.1,
            .localGet ResidentString.stringCompareFunction.locals[1]!.1, .i32Eq,
            .ifElse [.i32Const .uint8 2, .ret] [],
            .localGet ResidentString.stringCompareFunction.params[0]!.1,
            .localGet ResidentString.stringCompareFunction.locals[2]!.1, .i32Add,
            .i32Load8U .uint32 (UInt32.ofNat headerBytes),
            .localGet ResidentString.stringCompareFunction.params[1]!.1,
            .localGet ResidentString.stringCompareFunction.locals[2]!.1, .i32Add,
            .i32Load8U .uint32 (UInt32.ofNat headerBytes), .i32Eq,
            .ifElse []
              [.localGet ResidentString.stringCompareFunction.params[0]!.1,
               .localGet ResidentString.stringCompareFunction.locals[2]!.1, .i32Add,
               .i32Load8U .uint32 (UInt32.ofNat headerBytes),
               .localGet ResidentString.stringCompareFunction.params[1]!.1,
               .localGet ResidentString.stringCompareFunction.locals[2]!.1, .i32Add,
               .i32Load8U .uint32 (UInt32.ofNat headerBytes), .i32LtU,
               .ifElse [.i32Const .uint8 0, .ret] [.i32Const .uint8 2, .ret]],
            .localGet ResidentString.stringCompareFunction.locals[2]!.1,
            .i32Const .uint32 1, .i32Add,
            .localSet ResidentString.stringCompareFunction.locals[2]!.1,
            .br ⟨`stringCompareLoop⟩]] := rfl
    have hP0 : FirTalos.findFVar?
        (ResidentString.stringCompareFunction.params.toList ++
          ResidentString.stringCompareFunction.locals.toList)
        ResidentString.stringCompareFunction.params[0]!.1 = some 0 := by decide
    have hP1 : FirTalos.findFVar?
        (ResidentString.stringCompareFunction.params.toList ++
          ResidentString.stringCompareFunction.locals.toList)
        ResidentString.stringCompareFunction.params[1]!.1 = some 1 := by decide
    have hL0 : FirTalos.findFVar?
        (ResidentString.stringCompareFunction.params.toList ++
          ResidentString.stringCompareFunction.locals.toList)
        ResidentString.stringCompareFunction.locals[0]!.1 = some 2 := by decide
    have hL1 : FirTalos.findFVar?
        (ResidentString.stringCompareFunction.params.toList ++
          ResidentString.stringCompareFunction.locals.toList)
        ResidentString.stringCompareFunction.locals[1]!.1 = some 3 := by decide
    have hL2 : FirTalos.findFVar?
        (ResidentString.stringCompareFunction.params.toList ++
          ResidentString.stringCompareFunction.locals.toList)
        ResidentString.stringCompareFunction.locals[2]!.1 = some 4 := by decide
    have hLbl : FirTalos.findLabel? [some ⟨`stringCompareLoop⟩] ⟨`stringCompareLoop⟩ = some 0 := by
      decide
    rw [hBodyRaw]
    have hLoop1 : FirTalos.instructions sm ResidentString.stringCompareFunction [some ⟨`stringCompareLoop⟩]
        [.localGet ResidentString.stringCompareFunction.locals[2]!.1,
         .localGet ResidentString.stringCompareFunction.locals[0]!.1, .i32Eq,
         .ifElse
           [.localGet ResidentString.stringCompareFunction.locals[2]!.1,
            .localGet ResidentString.stringCompareFunction.locals[1]!.1, .i32Eq,
            .ifElse [.i32Const .uint8 1, .ret] [.i32Const .uint8 0, .ret]] [],
         .localGet ResidentString.stringCompareFunction.locals[2]!.1,
         .localGet ResidentString.stringCompareFunction.locals[1]!.1, .i32Eq,
         .ifElse [.i32Const .uint8 2, .ret] []] =
        .ok [.localGet 4, .localGet 2, .eq,
             .iff 0 0
               [.localGet 4, .localGet 3, .eq,
                .iff 0 0 [.const 1, .ret] [.const 0, .ret]] [],
             .localGet 4, .localGet 3, .eq,
             .iff 0 0 [.const 2, .ret] []] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hL0, hL1, hL2,
        Bind.bind, Except.bind, pure, Except.pure]
    have hLoop2 : FirTalos.instructions sm ResidentString.stringCompareFunction [some ⟨`stringCompareLoop⟩]
        [.localGet ResidentString.stringCompareFunction.params[0]!.1,
         .localGet ResidentString.stringCompareFunction.locals[2]!.1, .i32Add,
         .i32Load8U .uint32 (UInt32.ofNat headerBytes),
         .localGet ResidentString.stringCompareFunction.params[1]!.1,
         .localGet ResidentString.stringCompareFunction.locals[2]!.1, .i32Add,
         .i32Load8U .uint32 (UInt32.ofNat headerBytes), .i32Eq,
         .ifElse []
           [.localGet ResidentString.stringCompareFunction.params[0]!.1,
            .localGet ResidentString.stringCompareFunction.locals[2]!.1, .i32Add,
            .i32Load8U .uint32 (UInt32.ofNat headerBytes),
            .localGet ResidentString.stringCompareFunction.params[1]!.1,
            .localGet ResidentString.stringCompareFunction.locals[2]!.1, .i32Add,
            .i32Load8U .uint32 (UInt32.ofNat headerBytes), .i32LtU,
            .ifElse [.i32Const .uint8 0, .ret] [.i32Const .uint8 2, .ret]],
         .localGet ResidentString.stringCompareFunction.locals[2]!.1,
         .i32Const .uint32 1, .i32Add,
         .localSet ResidentString.stringCompareFunction.locals[2]!.1,
         .br ⟨`stringCompareLoop⟩] =
        .ok [.localGet 0, .localGet 4, .add, .load8U (UInt32.ofNat headerBytes),
             .localGet 1, .localGet 4, .add, .load8U (UInt32.ofNat headerBytes), .eq,
             .iff 0 0 []
               [.localGet 0, .localGet 4, .add, .load8U (UInt32.ofNat headerBytes),
                .localGet 1, .localGet 4, .add, .load8U (UInt32.ofNat headerBytes), .ltU,
                .iff 0 0 [.const 0, .ret] [.const 2, .ret]],
             .localGet 4, .const 1, .add, .localSet 4,
             .br 0] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hP0, hP1, hL2, hLbl,
        Bind.bind, Except.bind, pure, Except.pure]
    have hLoopAll := FirTalos.ResidentArrayReads.instructions_append hLoop1 hLoop2
    simp only [List.cons_append, List.nil_append] at hLoopAll
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hP1, hL0, hL1, hL2,
      hValIdx, hLenIdx, hLoopAll, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams2 : adapted.params.length = 2 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  have hLAddrVal : (UInt32.ofNat lAddr.value).toNat = lAddr.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using lAddr.isLt)
  have hRAddrVal : (UInt32.ofNat rAddr.value).toNat = rAddr.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using rAddr.isLt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams2, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, show (0 : Nat) < 2 by decide, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hValL [])
  rintro b1 _ ⟨hB1, rfl⟩; rw [hB1]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, show (1 : Nat) < 2 by decide, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hValR [])
  rintro b2 _ ⟨hB2, rfl⟩; rw [hB2]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, show (0 : Nat) < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hLenL [])
  rintro b3 _ ⟨hB3, rfl⟩; rw [hB3]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((2 : Nat) < 2) by decide, show (2 : Nat) < 5 by decide, ↓reduceIte,
    Nat.sub_self, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
    show (1 : Nat) < 2 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hLenR [])
  rintro b4 _ ⟨hB4, rfl⟩; rw [hB4]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((3 : Nat) < 2) by decide, show (3 : Nat) < 5 by decide, ↓reduceIte,
    show (3 : Nat) - 2 = 1 by decide, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_localSet_cons,
    show ¬ ((4 : Nat) < 2) by decide, show (4 : Nat) < 5 by decide,
    show (4 : Nat) - 2 = 2 by decide]
  set xs := stringUtf8Bytes s₁ with hXsDef
  set ys := stringUtf8Bytes s₂ with hYsDef
  have hXsLenLt : xs.length < UInt32.size := by
    have : headerBytes = 32 := rfl; omega
  have hYsLenLt : ys.length < UInt32.size := by
    have : headerBytes = 32 := rfl; omega
  let Inv : Store Unit → Wasm.Locals → Prop := fun st ls =>
    st = b ∧ ∃ k, k ≤ xs.length ∧ k ≤ ys.length ∧
      (∀ j, j < k → xs[j]? = ys[j]?) ∧
      ls = ⟨[.i32 (UInt32.ofNat lAddr.value), .i32 (UInt32.ofNat rAddr.value)],
            [.i32 lHdr.aux1, .i32 rHdr.aux1, .i32 (UInt32.ofNat k)], []⟩
  let μ : Store Unit → Wasm.Locals → Nat := fun _ ls =>
    match (ls.locals[2]? : Option Wasm.Value) with
    | some (Wasm.Value.i32 idx) => xs.length - idx.toNat
    | _ => 0
  apply Wasm.wp_loop_cons (Inv := Inv) (μ := μ)
  · exact ⟨rfl, 0, Nat.zero_le _, Nat.zero_le _, fun _ h => (Nat.not_lt_zero _ h).elim, rfl⟩
  · rintro st ls ⟨hSt, k, hKL, hKR, hPre, rfl⟩
    subst st
    have hKLt32 : k < UInt32.size := by omega
    have hKVal : (UInt32.ofNat k).toNat = k := UInt32.toNat_ofNat_of_lt' hKLt32
    have hEqL : (UInt32.ofNat k = lHdr.aux1) ↔ k = xs.length := by
      constructor
      · intro hE; have := congrArg UInt32.toNat hE; rw [hKVal, hLAux1] at this; exact this
      · intro hE; apply UInt32.toNat_inj.mp; rw [hKVal, hLAux1]; exact hE
    have hEqR : (UInt32.ofNat k = rHdr.aux1) ↔ k = ys.length := by
      constructor
      · intro hE; have := congrArg UInt32.toNat hE; rw [hKVal, hRAux1] at this; exact this
      · intro hE; apply UInt32.toNat_inj.mp; rw [hKVal, hRAux1]; exact hE
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, show ¬ ((4 : Nat) < 2) by decide, show (4 : Nat) < 5 by decide,
      show ¬ ((2 : Nat) < 2) by decide, show (2 : Nat) < 5 by decide, ↓reduceIte,
      show (4 : Nat) - 2 = 2 by decide, Nat.sub_self, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Wasm.wp_eq_cons]
    by_cases hEndL : k = xs.length
    · rw [ite_eq_left (hEqL.mpr hEndL)]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.reduceAdd, show ¬ ((4 : Nat) < 2) by decide, show (4 : Nat) < 5 by decide,
        show ¬ ((3 : Nat) < 2) by decide, show (3 : Nat) < 5 by decide, ↓reduceIte,
        show (4 : Nat) - 2 = 2 by decide, show (3 : Nat) - 2 = 1 by decide,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Wasm.wp_eq_cons]
      by_cases hEndR : k = ys.length
      · rw [ite_eq_left (hEqR.mpr hEndR)]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        have hCmp : String.compare s₁ s₂ = .eq := by
          rw [string_compare_eq_list_compare]
          exact list_compare_at_end_eq (by rw [← hXsDef, ← hYsDef]; omega) (by rw [← hEndL]; exact hPre)
        simp [Wasm.wp_const_cons, Wasm.wp_ret_cons, hCmp, ordCode,
          FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams2, hResults1]
      · rw [ite_eq_right (fun h => hEndR (hEqR.mp h))]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        have hCmp : String.compare s₁ s₂ = .lt := by
          rw [string_compare_eq_list_compare]
          exact list_compare_at_end_lt (by rw [← hXsDef, ← hYsDef]; omega) (by rw [← hEndL]; exact hPre)
        simp [Wasm.wp_const_cons, Wasm.wp_ret_cons, hCmp, ordCode,
          FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams2, hResults1]
    · rw [ite_eq_right (fun h => hEndL (hEqL.mp h))]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd,
        show ¬ ((4 : Nat) < 2) by decide, show (4 : Nat) < 5 by decide,
        show ¬ ((3 : Nat) < 2) by decide, show (3 : Nat) < 5 by decide, ↓reduceIte,
        show (4 : Nat) - 2 = 2 by decide, show (3 : Nat) - 2 = 1 by decide,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Wasm.wp_eq_cons]
      by_cases hEndR : k = ys.length
      · rw [ite_eq_left (hEqR.mpr hEndR)]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        have hCmp : String.compare s₁ s₂ = .gt := by
          rw [string_compare_eq_list_compare]
          exact list_compare_at_end_gt (by rw [← hXsDef, ← hYsDef]; omega) (by rw [← hEndR]; exact hPre)
        simp [Wasm.wp_const_cons, Wasm.wp_ret_cons, hCmp, ordCode,
          FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams2, hResults1]
      · rw [ite_eq_right (fun h => hEndR (hEqR.mp h))]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
        have hLtL : k < xs.length := by omega
        have hLtR : k < ys.length := by omega
        obtain ⟨hLInMem, hLMemByte⟩ := readByte_mem_eq memRel (hLBytes k xs[k] (List.getElem?_eq_getElem hLtL))
        obtain ⟨hRInMem, hRMemByte⟩ := readByte_mem_eq memRel (hRBytes k ys[k] (List.getElem?_eq_getElem hLtR))
        have hLSum : (UInt32.ofNat k + UInt32.ofNat lAddr.value).toNat = lAddr.value + k := by
          rw [UInt32.toNat_add, hKVal, hLAddrVal]
          rw [Nat.mod_eq_of_lt (by unfold UInt32.size at hLNoWrap; omega)]; omega
        have hRSum : (UInt32.ofNat k + UInt32.ofNat rAddr.value).toNat = rAddr.value + k := by
          rw [UInt32.toNat_add, hKVal, hRAddrVal]
          rw [Nat.mod_eq_of_lt (by unfold UInt32.size at hRNoWrap; omega)]; omega
        have hLFull : (UInt32.ofNat k + UInt32.ofNat lAddr.value + UInt32.ofNat headerBytes).toNat =
            lAddr.value + headerBytes + k := by
          rw [UInt32.toNat_add, hLSum, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
          rw [Nat.mod_eq_of_lt (by unfold UInt32.size at hLNoWrap; omega)]; omega
        have hRFull : (UInt32.ofNat k + UInt32.ofNat rAddr.value + UInt32.ofNat headerBytes).toNat =
            rAddr.value + headerBytes + k := by
          rw [UInt32.toNat_add, hRSum, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
          rw [Nat.mod_eq_of_lt (by unfold UInt32.size at hRNoWrap; omega)]; omega
        have hLNotOob : ¬ (b.mem.pages * 65536 <
            (UInt32.ofNat k + UInt32.ofNat lAddr.value).toNat + (UInt32.ofNat headerBytes).toNat + 1) := by
          rw [hLSum, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
          unfold wasmPageBytes at hLInMem; omega
        have hRNotOob : ¬ (b.mem.pages * 65536 <
            (UInt32.ofNat k + UInt32.ofNat rAddr.value).toNat + (UInt32.ofNat headerBytes).toNat + 1) := by
          rw [hRSum, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
          unfold wasmPageBytes at hRInMem; omega
        have hLRead8 : b.mem.read8 (UInt32.ofNat k + UInt32.ofNat lAddr.value + UInt32.ofNat headerBytes) =
            xs[k] := by unfold Wasm.Mem.read8; rw [hLFull, hLMemByte]
        have hRRead8 : b.mem.read8 (UInt32.ofNat k + UInt32.ofNat rAddr.value + UInt32.ofNat headerBytes) =
            ys[k] := by unfold Wasm.Mem.read8; rw [hRFull, hRMemByte]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd,
          show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide,
          show ¬ ((4 : Nat) < 2) by decide, show (4 : Nat) < 5 by decide, ↓reduceIte,
          show (4 : Nat) - 2 = 2 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Wasm.wp_add_cons, Wasm.wp_load8U_cons]
        rw [ite_eq_right hLNotOob, hLRead8, ite_eq_right hRNotOob, hRRead8]
        simp only [Wasm.wp_eq_cons]
        by_cases hByteEq : xs[k] = ys[k]
        · have hU32Eq : xs[k].toUInt32 = ys[k].toUInt32 := by rw [hByteEq]
          rw [ite_eq_left hU32Eq]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd,
            show ¬ ((4 : Nat) < 2) by decide, show (4 : Nat) < 5 by decide, ↓reduceIte,
            show (4 : Nat) - 2 = 2 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
            List.set_cons_succ, List.set_cons_zero, Wasm.wp_br_cons]
          have hKSucc : (1 : UInt32) + UInt32.ofNat k = UInt32.ofNat (k + 1) := by
            apply UInt32.toNat_inj.mp
            have hK1Lt : k + 1 < UInt32.size := by have : headerBytes = 32 := rfl; omega
            rw [UInt32.toNat_add, hKVal, UInt32.toNat_ofNat_of_lt' hK1Lt]
            simp only [UInt32.reduceToNat]
            rw [Nat.mod_eq_of_lt (by unfold UInt32.size at hK1Lt; omega)]; omega
          rw [hKSucc]
          refine ⟨⟨rfl, k + 1, by omega, by omega, fun j hj => ?_, rfl⟩, ?_⟩
          · by_cases hjK : j < k
            · exact hPre j hjK
            · have hjEq : j = k := by omega
              subst hjEq
              rw [List.getElem?_eq_getElem hLtL, List.getElem?_eq_getElem hLtR, hByteEq]
          · simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
              hKVal, UInt32.toNat_ofNat_of_lt' (by have : headerBytes = 32 := rfl; omega : k + 1 < UInt32.size)]
            omega
        · have hU32Ne : xs[k].toUInt32 ≠ ys[k].toUInt32 := by
            intro hE
            apply hByteEq
            apply UInt8.toNat_inj.mp
            have := congrArg UInt32.toNat hE
            simpa [UInt8.toNat_toUInt32] using this
          rw [ite_eq_right hU32Ne]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            Nat.reduceAdd, show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide,
            show ¬ ((4 : Nat) < 2) by decide, show (4 : Nat) < 5 by decide, ↓reduceIte,
            show (4 : Nat) - 2 = 2 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Wasm.wp_add_cons, Wasm.wp_load8U_cons]
          rw [ite_eq_right hLNotOob, hLRead8, ite_eq_right hRNotOob, hRRead8]
          simp only [Wasm.wp_ltU_cons]
          have hCmp := list_compare_at_diff hLtL hLtR hPre hByteEq
          have hLtIff : (xs[k].toUInt32 < ys[k].toUInt32) ↔ xs[k] < ys[k] := by
            rw [UInt32.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt,
              UInt8.toNat_toUInt32, UInt8.toNat_toUInt32]
          by_cases hByteLt : xs[k] < ys[k]
          · rw [ite_eq_left (hLtIff.mpr hByteLt)]
            apply Wasm.wp_iff_cons rfl
            rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
            have hStrCmp : String.compare s₁ s₂ = .lt := by
              rw [string_compare_eq_list_compare, hCmp]; simp [hByteLt]
            simp [Wasm.wp_const_cons, Wasm.wp_ret_cons, hStrCmp, ordCode,
              FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams2, hResults1]
          · rw [ite_eq_right (fun h => hByteLt (hLtIff.mp h))]
            apply Wasm.wp_iff_cons rfl
            rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
            have hStrCmp : String.compare s₁ s₂ = .gt := by
              rw [string_compare_eq_list_compare, hCmp]; simp [hByteLt]
            simp [Wasm.wp_const_cons, Wasm.wp_ret_cons, hStrCmp, ordCode,
              FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams2, hResults1]

/-- Callees required by `ResidentString.stringCompareFunction`. -/
def stringCompareDeps : List Fir.Wasm.Function := [
  ResidentString.expectedAllocationFunction,
  ResidentString.validateFunction,
  ResidentString.byteLengthFunction]

private theorem scalarTable_stringCompare_nonLeaf :
    ∀ args c, scalarTable ``String.compare args = some c → ∀ o, c ≠ .leaf o := by
  intro args c hTbl o
  change (fn2 String.compare) args = some c at hTbl
  match args with
  | [c0, c1] =>
      unfold fn2 fn2? at hTbl
      cases h0 : (Leaf.read c0 : Option String) with
      | none => simp [h0] at hTbl
      | some s1 =>
          cases h1 : (Leaf.read c1 : Option String) with
          | none => simp [h0, h1] at hTbl
          | some s2 =>
              simp only [h0, h1, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTbl
              rw [← hTbl]; cases String.compare s1 s2 <;> intro hE <;> cases hE
  | [] | [_] | _ :: _ :: _ :: _ => cases hTbl

/-- **Binary `ScalarHelperOperation` for `String.compare`:**
Plugs directly into `ScalarHelperOperation` over `canonicalLiveTarget`, taking only `Kept`
for its 3 internal callees. -/
theorem stringCompare_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (kept : Kept art.linked.functions stringCompareDeps)
    (hExt : OrdinaryExternalImport hosted l ``String.compare) :
    ScalarHelperOperation art hosted
      (canonicalLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``String.compare l ResidentString.stringCompareFunction := by
  intro rows decoded hosts d _ resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g hStart R ends store V view full z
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
    name := ``String.compare
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hOrd : op.isPanicCore = false := hExt.2 srcImp types srcAt key hTypes
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  have hImpResLen : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, hResEq]; rfl
  obtain ⟨valIdx, hValIdx⟩ := callIndex_of_same_contains (callee := ResidentString.validateName) same hAdapt (by decide)
  obtain ⟨lenIdx, hLenIdx⟩ := callIndex_of_same_contains (callee := ResidentString.byteLengthName) same hAdapt (by decide)
  obtain ⟨acVal, adVal, sameVal, hAdaptVal, hFuncVal⟩ :=
    kept_func_at (f := ResidentString.validateFunction) d kept (by simp [stringCompareDeps]) hValIdx
  obtain ⟨acLen, adLen, sameLen, hAdaptLen, hFuncLen⟩ :=
    kept_func_at (f := ResidentString.byteLengthFunction) d kept (by simp [stringCompareDeps]) hLenIdx
  obtain ⟨expIdx, hExpIdx⟩ := callIndex_of_same_contains (callee := ResidentString.expectedAllocationName) sameVal hAdaptVal (by decide)
  obtain ⟨acExp, adExp, sameExp, hAdaptExp, hFuncExp⟩ :=
    kept_func_at (f := ResidentString.expectedAllocationFunction) d kept
      (by simp [stringCompareDeps]) hExpIdx
  refine operation_helper hClosed hEmitted hFunc impAt hHostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    refine .inl ?_
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, hResTy, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hOrd ran
    have hLive := canonicalLive_of_return (store.pinned rel) hOrd hDec ran
    have hScalar : scalarExternalTarget mod ``String.compare
        (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev := by
      dsimp only [op] at hTgt
      rw [canonicalLiveTarget, ite_eq_left hLive] at hTgt
      exact hTgt
    obtain ⟨_, dDecl, cArgs, cRes, hFindD, _, _, hContentsAt, hTbl, _, _, hAns⟩ :=
      scalarExternalTarget_ok_decomp hScalar
    obtain ⟨q, hSpec, am, hQName, hWf, hLiveArgs, hMemRel, hCanon, hVals⟩ := hLive
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases hFindD.symm.trans hFindWf
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
    rw [← hParamsWf] at hContentsAt
    rw [hSameArgs.1] at hContentsAt
    change (fn2 String.compare) cArgs = some cRes at hTbl
    match cArgs with
    | [] | [_] | _ :: _ :: _ :: _ => cases hTbl
    | [c0, c1] =>
        unfold fn2 fn2? at hTbl
        cases hR0 : (Leaf.read c0 : Option String) with
        | none => simp [hR0] at hTbl
        | some s₁ =>
            cases hR1 : (Leaf.read c1 : Option String) with
            | none => simp [hR0, hR1] at hTbl
            | some s₂ =>
                simp only [hR0, hR1, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTbl
                have hC0 : c0 = .leaf (.string s₁) := by
                  cases c0 with
                  | leaf o => cases o <;> simp [Leaf.read] at hR0; subst hR0; rfl
                  | _ => simp [Leaf.read] at hR0
                have hC1 : c1 = .leaf (.string s₂) := by
                  cases c1 with
                  | leaf o => cases o <;> simp [Leaf.read] at hR1; subst hR1; rfl
                  | _ => simp [Leaf.read] at hR1
                subst hC0 hC1
                have hCRes : cRes = Leaf.give (String.compare s₁ s₂) := hTbl.symm
                rw [hCRes] at hAns
                have hAnsRes : res = .word32 (Word32.ofUInt8 (UInt8.ofNat (ordCode (String.compare s₁ s₂)).toNat)) ∧
                    mem' = a.host.runtime.heap ∧ w' = a.host.runtime.world ∧ ev = none := by
                  cases hCmp : String.compare s₁ s₂ <;>
                    (simp only [hCmp, Leaf.give, answer, lane, ordCode, TargetReply.ok.injEq] at hAns ⊢;
                     obtain ⟨rfl, rfl, rfl, rfl⟩ := hAns; refine ⟨rfl, rfl, rfl, rfl⟩)
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hAnsRes
                obtain ⟨v0, v1, hQList, hContent0, hContent1⟩ := list_mapM_eq_pair
                  (by simpa [contents] using hContentsAt)
                have hQArr : q.args = #[v0, v1] := Array.toList_inj.mp (by simpa using hQList)
                have hLanesLen : lanes.length = 2 := by
                  have h := hVals.1; rw [hQArr] at h; simpa using h
                obtain ⟨l0, l1, rfl⟩ : ∃ l0 l1, lanes = [l0, l1] := by
                  match lanes with
                  | [l0, l1] => exact ⟨l0, l1, rfl⟩
                  | [] | [_] | _ :: _ :: _ :: _ => simp at hLanesLen
                obtain ⟨k0, k1, a0, a1, _, hArgsEq, hDec0, hDec1⟩ := decodePhysicalLanes_pair hDec
                subst hArgsEq
                have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) v0 := by
                  have h := hVals.2 0 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
                have hVal1 : SpecValueRel am (ConcreteValue.ofLaneValue l1) v1 := by
                  have h := hVals.2 1 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
                have hAlive0 : LiveValue hSpec v0 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                have hAlive1 : LiveValue hSpec v1 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                obtain ⟨t, hMemT, hMirr⟩ := store.mirror rel
                have hHeapT := hMirr.heapRel hMemRel.1 hMemRel.2.blocks
                have hCanonT := canonicalFrom_mirrors hMirr hMemRel.1 hMemRel.2.blocks hCanon
                have hFin : heapBase ≤ linkedReportFinish art.linked := by
                  show heapBase ≤ linkedReportFinish art.linked; rw [hStart.finish]; decide
                obtain ⟨lAddr, lLoc, lCell, lHdr, rfl, _, lMap, _, lAt, lLive, lObj, lReadT, lExtT, lRc, lObjRel⟩ :=
                  string_from_liveCall_arg hHeapT hAlive0 hVal0 hContent0
                obtain ⟨rAddr, rLoc, rCell, rHdr, rfl, _, rMap, _, rAt, rLive, rObj, rReadT, rExtT, rRc, rObjRel⟩ :=
                  string_from_liveCall_arg hHeapT hAlive1 hVal1 hContent1
                have hLGeBase : heapBase ≤ lAddr.value := by
                  obtain ⟨a', m', _, hdrS, readS, _, _, _⟩ := hMemRel.1.live lLoc lCell lAt lLive
                  cases lMap.symm.trans m'
                  have := hMirr.above readS; omega
                have hRGeBase : heapBase ≤ rAddr.value := by
                  obtain ⟨a', m', _, hdrS, readS, _, _, _⟩ := hMemRel.1.live rLoc rCell rAt rLive
                  cases rMap.symm.trans m'
                  have := hMirr.above readS; omega
                have hA0 : a0 = .i32 (UInt32.ofNat lAddr.value) := decodePhysicalLane_word32 hDec0
                have hA1 : a1 = .i32 (UInt32.ofNat rAddr.value) := decodePhysicalLane_word32 hDec1
                subst hA0 hA1
                have hExpRuns : ∀ (n : UInt32) st, n.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size →
                    TerminatesWith {} (translated art.linked rows) expIdx b (.i32 n :: st)
                      (fun final values => final = b ∧
                        values = .i32 (UInt32.ofNat (align8 (headerBytes + n.toNat))) :: st) :=
                  fun n st hNW => expectedAllocation_runs sameExp hAdaptExp
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncExp) hNW
                have hValL : ∀ st, TerminatesWith {} (translated art.linked rows) valIdx b
                    (.i32 (UInt32.ofNat lAddr.value) :: st)
                    (fun final values => final = b ∧ values = st) :=
                  fun st => stringValidate_runs hMemT hCanonT hLGeBase lAt lLive lObj lMap lReadT
                    lRc lObjRel sameVal hAdaptVal hExpIdx hExpRuns
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
                have hValR : ∀ st, TerminatesWith {} (translated art.linked rows) valIdx b
                    (.i32 (UInt32.ofNat rAddr.value) :: st)
                    (fun final values => final = b ∧ values = st) :=
                  fun st => stringValidate_runs hMemT hCanonT hRGeBase rAt rLive rObj rMap rReadT
                    rRc rObjRel sameVal hAdaptVal hExpIdx hExpRuns
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
                have hLenL : ∀ st, TerminatesWith {} (translated art.linked rows) lenIdx b
                    (.i32 (UInt32.ofNat lAddr.value) :: st)
                    (fun final values => final = b ∧ values = .i32 lHdr.aux1 :: st) :=
                  fun st => stringByteLength_runs hMemT sameLen hAdaptLen
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) lReadT
                have hLenR : ∀ st, TerminatesWith {} (translated art.linked rows) lenIdx b
                    (.i32 (UInt32.ofNat rAddr.value) :: st)
                    (fun final values => final = b ∧ values = .i32 rHdr.aux1 :: st) :=
                  fun st => stringByteLength_runs hMemT sameLen hAdaptLen
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) rReadT
                simp only [ObjectRel, lObj] at lObjRel
                simp only [ObjectRel, rObj] at rObjRel
                have hCur := hHeapT.frontier.cursorInBounds
                have hSzLe := hMemT.size_le
                have hRuns := stringCompare_runs (tail := tail) hMemT same hAdapt hValIdx hLenIdx
                  hValL hValR hLenL hLenR lObjRel.2.2.1 rObjRel.2.2.1
                  (by have := lObjRel.2.2.2.2.2.1; omega)
                  (by have := rObjRel.2.2.2.2.2.1; omega)
                  lObjRel.2.2.2.2.2.2 rObjRel.2.2.2.2.2.2
                  (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
                have hPostRel : R a' b := by
                  rw [hA']
                  refine store.response rel rfl rfl ?_
                  refine canonicalLive_observe_none ?_
                  exact hostedServices_observe_scalar_none hOrd hScalar
                refine terminatesWith_mono hRuns ?_
                rintro final values ⟨rfl, rfl⟩
                refine ⟨?_, hPostRel⟩
                simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero,
                  List.cons_append, List.nil_append, ConcreteValue.toLaneValue,
                  physicalOfLane, Word32.ofUInt8]
                cases String.compare s₁ s₂ <;> rfl
  · intro a a' b args tail msg rel trapped ended
    have hNoEx := canonicalLiveTarget_noExhaust (mod := mod)
      (tables := ClosureTables.ofModule hosted.symbolic)
      (scalarExternalTarget_noExhaust_of_nonLeaf (mod := mod) (name := ``String.compare)
        (fun args c hTbl _ o => scalarTable_stringCompare_nonLeaf args c hTbl o))
    exact absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) hOrd hNoEx trapped)

/-! ### `String.decEq` and `String.decidableLT` -/

/-- Shared runner for `ResidentString.stringDecEqFunction` (`expected = 1`) and
`ResidentString.stringDecidableLTFunction` (`expected = 0`), restoring scratch word 0 identically. -/
private theorem stringDecision_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {f actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx cmpIdx : Nat} {b : Store Unit} {lAddr rAddr : Word32}
    {expected : UInt32} {cmpRes : Ordering} {tail : List Wasm.Value}
    (hPages : 0 < b.mem.pages)
    (hBodySpec : FirTalos.instructions sm f [] f.body =
      .ok [.localGet 0, .localGet 1, .call cmpIdx, .localSet 2,
           .localGet 2, .const expected, .eq,
           .localSet 5, .const 0, .load32 0, .localSet 4,
           .const 0, .localGet 5, .store32 0,
           .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 4, .store32 0,
           .localGet 3, .ret])
    (hPSize : f.params.size = 2)
    (hRSize : f.results.size = 1)
    (hLocMap : (f.locals.toList.map (fun p => FirTalos.abiKind p.2)).map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0])
    (same : Same f actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hCmpRuns : ∀ st, TerminatesWith {} nMod cmpIdx b
      (.i32 (UInt32.ofNat rAddr.value) :: .i32 (UInt32.ofNat lAddr.value) :: st)
      (fun final values => final = b ∧ values = .i32 (ordCode cmpRes) :: st))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b
      (.i32 (UInt32.ofNat rAddr.value) :: .i32 (UInt32.ofNat lAddr.value) :: tail)
      (fun final values => final = b ∧
        values = .i32 (if ordCode cmpRes = expected then 1 else 0) :: tail) := by
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams2 : adapted.params.length = 2 := by rw [hParams, hPSize]
  have hResults1 : adapted.results.length = 1 := by rw [hResults, hRSize]
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [hLocals, hLocMap]
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams2, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, show (0 : Nat) < 2 by decide,
    show (1 : Nat) < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hCmpRuns [])
  rintro b' _ ⟨hBEq, rfl⟩
  rw [hBEq]
  rw [Wasm.wp_localSet_cons]
  simp only [Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((2 : Nat) < 2) by decide, show (2 : Nat) < 6 by decide, ↓reduceIte,
    Nat.sub_self, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  refine wp_retypeRaw_ret
    (locals := ⟨[.i32 (UInt32.ofNat lAddr.value), .i32 (UInt32.ofNat rAddr.value)],
                [.i32 (ordCode cmpRes), .i32 0, .i32 0, .i32 0], []⟩)
    (rawIdx := 5) (savedIdx := 4) (resIdx := 3)
    (val := if ordCode cmpRes = expected then 1 else 0)
    (rest := functionTerminal sm actual) hPages
    (by simp) (by simp) (by simp) (by decide) (by decide) ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams2, hResults1]

/-- Callees required by `String.decEq` and `String.decidableLT`. -/
def stringDecisionDeps : List Fir.Wasm.Function :=
  ResidentString.stringCompareFunction :: stringCompareDeps

private theorem stringDecEq_body_adapted {sm : Fir.Wasm.Module} {cmpIdx : Nat}
    (hCmpIdx : FirTalos.callIndex? sm (.declaration (ResidentString.externalName ``String.compare)) =
      some cmpIdx) :
    FirTalos.instructions sm ResidentString.stringDecEqFunction []
      ResidentString.stringDecEqFunction.body =
      .ok [.localGet 0, .localGet 1, .call cmpIdx, .localSet 2,
           .localGet 2, .const 1, .eq,
           .localSet 5, .const 0, .load32 0, .localSet 4,
           .const 0, .localGet 5, .store32 0,
           .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 4, .store32 0,
           .localGet 3, .ret] := by
  have hBodyRaw : ResidentString.stringDecEqFunction.body =
      [.localGet ResidentString.stringDecEqFunction.params[0]!.1,
       .localGet ResidentString.stringDecEqFunction.params[1]!.1,
       .call (.declaration (ResidentString.externalName ``String.compare)),
       .localSet ResidentString.stringDecEqFunction.locals[0]!.1,
       .localGet ResidentString.stringDecEqFunction.locals[0]!.1,
       .i32Const .uint8 1, .i32Eq,
       .localSet ResidentString.stringDecEqFunction.locals[3]!.1,
       .i32Const .uint32 0, .i32Load .uint32 0,
       .localSet ResidentString.stringDecEqFunction.locals[2]!.1,
       .i32Const .uint32 0, .localGet ResidentString.stringDecEqFunction.locals[3]!.1,
       .i32Store .uint32 0,
       .i32Const .uint32 0, .i32Load .uint8 0,
       .localSet ResidentString.stringDecEqFunction.locals[1]!.1,
       .i32Const .uint32 0, .localGet ResidentString.stringDecEqFunction.locals[2]!.1,
       .i32Store .uint32 0,
       .localGet ResidentString.stringDecEqFunction.locals[1]!.1, .ret] := rfl
  have hP0 : FirTalos.findFVar? (ResidentString.stringDecEqFunction.params.toList ++ ResidentString.stringDecEqFunction.locals.toList) ResidentString.stringDecEqFunction.params[0]!.1 = some 0 := by decide
  have hP1 : FirTalos.findFVar? (ResidentString.stringDecEqFunction.params.toList ++ ResidentString.stringDecEqFunction.locals.toList) ResidentString.stringDecEqFunction.params[1]!.1 = some 1 := by decide
  have hL0 : FirTalos.findFVar? (ResidentString.stringDecEqFunction.params.toList ++ ResidentString.stringDecEqFunction.locals.toList) ResidentString.stringDecEqFunction.locals[0]!.1 = some 2 := by decide
  have hL1 : FirTalos.findFVar? (ResidentString.stringDecEqFunction.params.toList ++ ResidentString.stringDecEqFunction.locals.toList) ResidentString.stringDecEqFunction.locals[1]!.1 = some 3 := by decide
  have hL2 : FirTalos.findFVar? (ResidentString.stringDecEqFunction.params.toList ++ ResidentString.stringDecEqFunction.locals.toList) ResidentString.stringDecEqFunction.locals[2]!.1 = some 4 := by decide
  have hL3 : FirTalos.findFVar? (ResidentString.stringDecEqFunction.params.toList ++ ResidentString.stringDecEqFunction.locals.toList) ResidentString.stringDecEqFunction.locals[3]!.1 = some 5 := by decide
  rw [hBodyRaw]
  simp only [FirTalos.instructions, FirTalos.instruction, hP0, hP1, hL0, hL1, hL2, hL3, hCmpIdx,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem stringDecidableLT_body_adapted {sm : Fir.Wasm.Module} {cmpIdx : Nat}
    (hCmpIdx : FirTalos.callIndex? sm (.declaration (ResidentString.externalName ``String.compare)) =
      some cmpIdx) :
    FirTalos.instructions sm ResidentString.stringDecidableLTFunction []
      ResidentString.stringDecidableLTFunction.body =
      .ok [.localGet 0, .localGet 1, .call cmpIdx, .localSet 2,
           .localGet 2, .const 0, .eq,
           .localSet 5, .const 0, .load32 0, .localSet 4,
           .const 0, .localGet 5, .store32 0,
           .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 4, .store32 0,
           .localGet 3, .ret] := by
  have hBodyRaw : ResidentString.stringDecidableLTFunction.body =
      [.localGet ResidentString.stringDecidableLTFunction.params[0]!.1,
       .localGet ResidentString.stringDecidableLTFunction.params[1]!.1,
       .call (.declaration (ResidentString.externalName ``String.compare)),
       .localSet ResidentString.stringDecidableLTFunction.locals[0]!.1,
       .localGet ResidentString.stringDecidableLTFunction.locals[0]!.1,
       .i32Const .uint8 0, .i32Eq,
       .localSet ResidentString.stringDecidableLTFunction.locals[3]!.1,
       .i32Const .uint32 0, .i32Load .uint32 0,
       .localSet ResidentString.stringDecidableLTFunction.locals[2]!.1,
       .i32Const .uint32 0, .localGet ResidentString.stringDecidableLTFunction.locals[3]!.1,
       .i32Store .uint32 0,
       .i32Const .uint32 0, .i32Load .uint8 0,
       .localSet ResidentString.stringDecidableLTFunction.locals[1]!.1,
       .i32Const .uint32 0, .localGet ResidentString.stringDecidableLTFunction.locals[2]!.1,
       .i32Store .uint32 0,
       .localGet ResidentString.stringDecidableLTFunction.locals[1]!.1, .ret] := rfl
  have hP0 : FirTalos.findFVar? (ResidentString.stringDecidableLTFunction.params.toList ++ ResidentString.stringDecidableLTFunction.locals.toList) ResidentString.stringDecidableLTFunction.params[0]!.1 = some 0 := by decide
  have hP1 : FirTalos.findFVar? (ResidentString.stringDecidableLTFunction.params.toList ++ ResidentString.stringDecidableLTFunction.locals.toList) ResidentString.stringDecidableLTFunction.params[1]!.1 = some 1 := by decide
  have hL0 : FirTalos.findFVar? (ResidentString.stringDecidableLTFunction.params.toList ++ ResidentString.stringDecidableLTFunction.locals.toList) ResidentString.stringDecidableLTFunction.locals[0]!.1 = some 2 := by decide
  have hL1 : FirTalos.findFVar? (ResidentString.stringDecidableLTFunction.params.toList ++ ResidentString.stringDecidableLTFunction.locals.toList) ResidentString.stringDecidableLTFunction.locals[1]!.1 = some 3 := by decide
  have hL2 : FirTalos.findFVar? (ResidentString.stringDecidableLTFunction.params.toList ++ ResidentString.stringDecidableLTFunction.locals.toList) ResidentString.stringDecidableLTFunction.locals[2]!.1 = some 4 := by decide
  have hL3 : FirTalos.findFVar? (ResidentString.stringDecidableLTFunction.params.toList ++ ResidentString.stringDecidableLTFunction.locals.toList) ResidentString.stringDecidableLTFunction.locals[3]!.1 = some 5 := by decide
  rw [hBodyRaw]
  simp only [FirTalos.instructions, FirTalos.instruction, hP0, hP1, hL0, hL1, hL2, hL3, hCmpIdx,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem scalarTable_fn2_bool_nonLeaf {name : Name} {p : String → String → Bool}
    (hDef : ∀ args, scalarTable name args = fn2 p args) :
    ∀ args c, scalarTable name args = some c → ∀ o, c ≠ .leaf o := by
  intro args c hTbl o
  rw [hDef] at hTbl
  match args with
  | [c0, c1] =>
      unfold fn2 fn2? at hTbl
      cases h0 : (Leaf.read c0 : Option String) with
      | none => simp [h0] at hTbl
      | some s1 =>
          cases h1 : (Leaf.read c1 : Option String) with
          | none => simp [h0, h1] at hTbl
          | some s2 =>
              simp only [h0, h1, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTbl
              rw [← hTbl]; cases p s1 s2 <;> intro hE <;> cases hE
  | [] | [_] | _ :: _ :: _ :: _ => cases hTbl

/-- **Binary `ScalarHelperOperation` for `String.decEq`:**
Calls `fir_ext_String_compare`, tests `== 1`, restores 4-byte scratch at address 0 identically. -/
theorem stringDecEq_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (kept : Kept art.linked.functions stringDecisionDeps)
    (hExt : OrdinaryExternalImport hosted l ``String.decEq) :
    ScalarHelperOperation art hosted
      (canonicalLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``String.decEq l ResidentString.stringDecEqFunction := by
  intro rows decoded hosts d _ resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g hStart R ends store V view full z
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
    name := ``String.decEq
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hOrd : op.isPanicCore = false := hExt.2 srcImp types srcAt key hTypes
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  have hImpResLen : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, hResEq]; rfl
  have hCmpIn : containsDeclCall (ResidentString.externalName ``String.compare)
      ResidentString.stringDecEqFunction.body = true := by
    change containsDeclCall (ResidentString.externalName ``String.compare)
      [.localGet ResidentString.stringDecEqFunction.params[0]!.1,
       .localGet ResidentString.stringDecEqFunction.params[1]!.1,
       .call (.declaration (ResidentString.externalName ``String.compare)),
       .localSet ResidentString.stringDecEqFunction.locals[0]!.1,
       .localGet ResidentString.stringDecEqFunction.locals[0]!.1,
       .i32Const .uint8 1, .i32Eq,
       .localSet ResidentString.stringDecEqFunction.locals[3]!.1,
       .i32Const .uint32 0, .i32Load .uint32 0,
       .localSet ResidentString.stringDecEqFunction.locals[2]!.1,
       .i32Const .uint32 0, .localGet ResidentString.stringDecEqFunction.locals[3]!.1,
       .i32Store .uint32 0, .i32Const .uint32 0, .i32Load .uint8 0,
       .localSet ResidentString.stringDecEqFunction.locals[1]!.1,
       .i32Const .uint32 0, .localGet ResidentString.stringDecEqFunction.locals[2]!.1,
       .i32Store .uint32 0, .localGet ResidentString.stringDecEqFunction.locals[1]!.1, .ret] = true
    simp [containsDeclCall, containsDeclCallOne]
  obtain ⟨cmpIdx, hCmpIdx⟩ := callIndex_of_same_contains (callee := ResidentString.externalName ``String.compare) same hAdapt hCmpIn
  obtain ⟨acCmp, adCmp, sameCmp, hAdaptCmp, hFuncCmp⟩ :=
    kept_func_at (f := ResidentString.stringCompareFunction) d kept
      (by simp [stringDecisionDeps]) hCmpIdx
  obtain ⟨valIdx, hValIdx⟩ := callIndex_of_same_contains (callee := ResidentString.validateName) sameCmp hAdaptCmp (by decide)
  obtain ⟨lenIdx, hLenIdx⟩ := callIndex_of_same_contains (callee := ResidentString.byteLengthName) sameCmp hAdaptCmp (by decide)
  obtain ⟨acVal, adVal, sameVal, hAdaptVal, hFuncVal⟩ :=
    kept_func_at (f := ResidentString.validateFunction) d kept
      (by simp [stringDecisionDeps, stringCompareDeps]) hValIdx
  obtain ⟨acLen, adLen, sameLen, hAdaptLen, hFuncLen⟩ :=
    kept_func_at (f := ResidentString.byteLengthFunction) d kept
      (by simp [stringDecisionDeps, stringCompareDeps]) hLenIdx
  obtain ⟨expIdx, hExpIdx⟩ := callIndex_of_same_contains (callee := ResidentString.expectedAllocationName) sameVal hAdaptVal (by decide)
  obtain ⟨acExp, adExp, sameExp, hAdaptExp, hFuncExp⟩ :=
    kept_func_at (f := ResidentString.expectedAllocationFunction) d kept
      (by simp [stringDecisionDeps, stringCompareDeps]) hExpIdx
  refine operation_helper hClosed hEmitted hFunc impAt hHostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    refine .inl ?_
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, hResTy, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hOrd ran
    have hLive := canonicalLive_of_return (store.pinned rel) hOrd hDec ran
    have hScalar : scalarExternalTarget mod ``String.decEq
        (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev := by
      dsimp only [op] at hTgt
      rw [canonicalLiveTarget, ite_eq_left hLive] at hTgt
      exact hTgt
    obtain ⟨_, dDecl, cArgs, cRes, hFindD, _, _, hContentsAt, hTbl, _, _, hAns⟩ :=
      scalarExternalTarget_ok_decomp hScalar
    obtain ⟨q, hSpec, am, hQName, hWf, hLiveArgs, hMemRel, hCanon, hVals⟩ := hLive
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases hFindD.symm.trans hFindWf
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
    rw [← hParamsWf] at hContentsAt
    rw [hSameArgs.1] at hContentsAt
    change (fn2 fun x y : String => decide (x = y)) cArgs = some cRes at hTbl
    match cArgs with
    | [] | [_] | _ :: _ :: _ :: _ => cases hTbl
    | [c0, c1] =>
        unfold fn2 fn2? at hTbl
        cases hR0 : (Leaf.read c0 : Option String) with
        | none => simp [hR0] at hTbl
        | some s₁ =>
            cases hR1 : (Leaf.read c1 : Option String) with
            | none => simp [hR0, hR1] at hTbl
            | some s₂ =>
                simp only [hR0, hR1, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTbl
                have hC0 : c0 = .leaf (.string s₁) := by
                  cases c0 with
                  | leaf o => cases o <;> simp [Leaf.read] at hR0; subst hR0; rfl
                  | _ => simp [Leaf.read] at hR0
                have hC1 : c1 = .leaf (.string s₂) := by
                  cases c1 with
                  | leaf o => cases o <;> simp [Leaf.read] at hR1; subst hR1; rfl
                  | _ => simp [Leaf.read] at hR1
                subst hC0 hC1
                have hCRes : cRes = Leaf.give (decide (s₁ = s₂)) := hTbl.symm
                rw [hCRes] at hAns
                have hAnsRes : res = .word32 (Word32.ofUInt8 (if decide (s₁ = s₂) then 1 else 0)) ∧
                    mem' = a.host.runtime.heap ∧ w' = a.host.runtime.world ∧ ev = none := by
                  cases hD : decide (s₁ = s₂) <;>
                    (simp only [hD, Leaf.give, answer, lane, TargetReply.ok.injEq] at hAns ⊢;
                     obtain ⟨rfl, rfl, rfl, rfl⟩ := hAns; refine ⟨rfl, rfl, rfl, rfl⟩)
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hAnsRes
                obtain ⟨v0, v1, hQList, hContent0, hContent1⟩ := list_mapM_eq_pair
                  (by simpa [contents] using hContentsAt)
                have hQArr : q.args = #[v0, v1] := Array.toList_inj.mp (by simpa using hQList)
                have hLanesLen : lanes.length = 2 := by
                  have h := hVals.1; rw [hQArr] at h; simpa using h
                obtain ⟨l0, l1, rfl⟩ : ∃ l0 l1, lanes = [l0, l1] := by
                  match lanes with
                  | [l0, l1] => exact ⟨l0, l1, rfl⟩
                  | [] | [_] | _ :: _ :: _ :: _ => simp at hLanesLen
                obtain ⟨k0, k1, a0, a1, _, hArgsEq, hDec0, hDec1⟩ := decodePhysicalLanes_pair hDec
                subst hArgsEq
                have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) v0 := by
                  have h := hVals.2 0 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
                have hVal1 : SpecValueRel am (ConcreteValue.ofLaneValue l1) v1 := by
                  have h := hVals.2 1 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
                have hAlive0 : LiveValue hSpec v0 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                have hAlive1 : LiveValue hSpec v1 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                obtain ⟨t, hMemT, hMirr⟩ := store.mirror rel
                have hHeapT := hMirr.heapRel hMemRel.1 hMemRel.2.blocks
                have hCanonT := canonicalFrom_mirrors hMirr hMemRel.1 hMemRel.2.blocks hCanon
                have hFin : heapBase ≤ linkedReportFinish art.linked := by
                  show heapBase ≤ linkedReportFinish art.linked; rw [hStart.finish]; decide
                obtain ⟨lAddr, lLoc, lCell, lHdr, rfl, _, lMap, _, lAt, lLive, lObj, lReadT, lExtT, lRc, lObjRel⟩ :=
                  string_from_liveCall_arg hHeapT hAlive0 hVal0 hContent0
                obtain ⟨rAddr, rLoc, rCell, rHdr, rfl, _, rMap, _, rAt, rLive, rObj, rReadT, rExtT, rRc, rObjRel⟩ :=
                  string_from_liveCall_arg hHeapT hAlive1 hVal1 hContent1
                have hLGeBase : heapBase ≤ lAddr.value := by
                  obtain ⟨a', m', _, hdrS, readS, _, _, _⟩ := hMemRel.1.live lLoc lCell lAt lLive
                  cases lMap.symm.trans m'; have := hMirr.above readS; omega
                have hRGeBase : heapBase ≤ rAddr.value := by
                  obtain ⟨a', m', _, hdrS, readS, _, _, _⟩ := hMemRel.1.live rLoc rCell rAt rLive
                  cases rMap.symm.trans m'; have := hMirr.above readS; omega
                have hA0 : a0 = .i32 (UInt32.ofNat lAddr.value) := decodePhysicalLane_word32 hDec0
                have hA1 : a1 = .i32 (UInt32.ofNat rAddr.value) := decodePhysicalLane_word32 hDec1
                subst hA0 hA1
                have hExpRuns : ∀ (n : UInt32) st, n.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size →
                    TerminatesWith {} (translated art.linked rows) expIdx b (.i32 n :: st)
                      (fun final values => final = b ∧
                        values = .i32 (UInt32.ofNat (align8 (headerBytes + n.toNat))) :: st) :=
                  fun n st hNW => expectedAllocation_runs sameExp hAdaptExp
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncExp) hNW
                have hValL : ∀ st, TerminatesWith {} (translated art.linked rows) valIdx b
                    (.i32 (UInt32.ofNat lAddr.value) :: st)
                    (fun final values => final = b ∧ values = st) :=
                  fun st => stringValidate_runs hMemT hCanonT hLGeBase lAt lLive lObj lMap lReadT
                    lRc lObjRel sameVal hAdaptVal hExpIdx hExpRuns
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
                have hValR : ∀ st, TerminatesWith {} (translated art.linked rows) valIdx b
                    (.i32 (UInt32.ofNat rAddr.value) :: st)
                    (fun final values => final = b ∧ values = st) :=
                  fun st => stringValidate_runs hMemT hCanonT hRGeBase rAt rLive rObj rMap rReadT
                    rRc rObjRel sameVal hAdaptVal hExpIdx hExpRuns
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
                have hLenL : ∀ st, TerminatesWith {} (translated art.linked rows) lenIdx b
                    (.i32 (UInt32.ofNat lAddr.value) :: st)
                    (fun final values => final = b ∧ values = .i32 lHdr.aux1 :: st) :=
                  fun st => stringByteLength_runs hMemT sameLen hAdaptLen
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) lReadT
                have hLenR : ∀ st, TerminatesWith {} (translated art.linked rows) lenIdx b
                    (.i32 (UInt32.ofNat rAddr.value) :: st)
                    (fun final values => final = b ∧ values = .i32 rHdr.aux1 :: st) :=
                  fun st => stringByteLength_runs hMemT sameLen hAdaptLen
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) rReadT
                simp only [ObjectRel, lObj] at lObjRel
                simp only [ObjectRel, rObj] at rObjRel
                have hCur := hHeapT.frontier.cursorInBounds
                have hSzLe := hMemT.size_le
                have hCmpRuns : ∀ st, TerminatesWith {} (translated art.linked rows) cmpIdx b
                    (.i32 (UInt32.ofNat rAddr.value) :: .i32 (UInt32.ofNat lAddr.value) :: st)
                    (fun final values => final = b ∧
                      values = .i32 (ordCode (String.compare s₁ s₂)) :: st) :=
                  fun st => stringCompare_runs hMemT sameCmp hAdaptCmp hValIdx hLenIdx
                    hValL hValR hLenL hLenR lObjRel.2.2.1 rObjRel.2.2.1
                    (by have := lObjRel.2.2.2.2.2.1; omega)
                    (by have := rObjRel.2.2.2.2.2.1; omega)
                    lObjRel.2.2.2.2.2.2 rObjRel.2.2.2.2.2.2
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncCmp)
                have hPages := zero_lt_pages_of_readLiveHeader hMemT lReadT
                have hRuns := stringDecision_runs (tail := tail) hPages
                  (stringDecEq_body_adapted hCmpIdx) rfl rfl rfl same hAdapt hCmpRuns
                  (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
                have hPostRel : R a' b := by
                  rw [hA']
                  refine store.response rel rfl rfl ?_
                  refine canonicalLive_observe_none ?_
                  exact hostedServices_observe_scalar_none hOrd hScalar
                refine terminatesWith_mono hRuns ?_
                rintro final values ⟨rfl, rfl⟩
                refine ⟨?_, hPostRel⟩
                simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero,
                  List.cons_append, List.nil_append, ConcreteValue.toLaneValue,
                  physicalOfLane, Word32.ofUInt8, string_decEq_eq_compare]
                cases String.compare s₁ s₂ <;> rfl
  · intro a a' b args tail msg rel trapped ended
    have hNoEx := canonicalLiveTarget_noExhaust (mod := mod)
      (tables := ClosureTables.ofModule hosted.symbolic)
      (scalarExternalTarget_noExhaust_of_nonLeaf (mod := mod) (name := ``String.decEq)
        (fun args c hTbl _ o =>
          scalarTable_fn2_bool_nonLeaf (name := ``String.decEq) (p := fun x y => decide (x = y))
            (fun _ => rfl) args c hTbl o))
    exact absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) hOrd hNoEx trapped)

/-- **Binary `ScalarHelperOperation` for `String.decidableLT`:**
Calls `fir_ext_String_compare`, tests `== 0`, restores 4-byte scratch at address 0 identically. -/
theorem stringDecidableLT_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (kept : Kept art.linked.functions stringDecisionDeps)
    (hExt : OrdinaryExternalImport hosted l ``String.decidableLT) :
    ScalarHelperOperation art hosted
      (canonicalLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``String.decidableLT l ResidentString.stringDecidableLTFunction := by
  intro rows decoded hosts d _ resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g hStart R ends store V view full z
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
    name := ``String.decidableLT
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hOrd : op.isPanicCore = false := hExt.2 srcImp types srcAt key hTypes
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  have hImpResLen : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, hResEq]; rfl
  have hCmpIn : containsDeclCall (ResidentString.externalName ``String.compare)
      ResidentString.stringDecidableLTFunction.body = true := by
    change containsDeclCall (ResidentString.externalName ``String.compare)
      [.localGet ResidentString.stringDecidableLTFunction.params[0]!.1,
       .localGet ResidentString.stringDecidableLTFunction.params[1]!.1,
       .call (.declaration (ResidentString.externalName ``String.compare)),
       .localSet ResidentString.stringDecidableLTFunction.locals[0]!.1,
       .localGet ResidentString.stringDecidableLTFunction.locals[0]!.1,
       .i32Const .uint8 0, .i32Eq,
       .localSet ResidentString.stringDecidableLTFunction.locals[3]!.1,
       .i32Const .uint32 0, .i32Load .uint32 0,
       .localSet ResidentString.stringDecidableLTFunction.locals[2]!.1,
       .i32Const .uint32 0, .localGet ResidentString.stringDecidableLTFunction.locals[3]!.1,
       .i32Store .uint32 0, .i32Const .uint32 0, .i32Load .uint8 0,
       .localSet ResidentString.stringDecidableLTFunction.locals[1]!.1,
       .i32Const .uint32 0, .localGet ResidentString.stringDecidableLTFunction.locals[2]!.1,
       .i32Store .uint32 0, .localGet ResidentString.stringDecidableLTFunction.locals[1]!.1, .ret] = true
    simp [containsDeclCall, containsDeclCallOne]
  obtain ⟨cmpIdx, hCmpIdx⟩ := callIndex_of_same_contains (callee := ResidentString.externalName ``String.compare) same hAdapt hCmpIn
  obtain ⟨acCmp, adCmp, sameCmp, hAdaptCmp, hFuncCmp⟩ :=
    kept_func_at (f := ResidentString.stringCompareFunction) d kept
      (by simp [stringDecisionDeps]) hCmpIdx
  obtain ⟨valIdx, hValIdx⟩ := callIndex_of_same_contains (callee := ResidentString.validateName) sameCmp hAdaptCmp (by decide)
  obtain ⟨lenIdx, hLenIdx⟩ := callIndex_of_same_contains (callee := ResidentString.byteLengthName) sameCmp hAdaptCmp (by decide)
  obtain ⟨acVal, adVal, sameVal, hAdaptVal, hFuncVal⟩ :=
    kept_func_at (f := ResidentString.validateFunction) d kept
      (by simp [stringDecisionDeps, stringCompareDeps]) hValIdx
  obtain ⟨acLen, adLen, sameLen, hAdaptLen, hFuncLen⟩ :=
    kept_func_at (f := ResidentString.byteLengthFunction) d kept
      (by simp [stringDecisionDeps, stringCompareDeps]) hLenIdx
  obtain ⟨expIdx, hExpIdx⟩ := callIndex_of_same_contains (callee := ResidentString.expectedAllocationName) sameVal hAdaptVal (by decide)
  obtain ⟨acExp, adExp, sameExp, hAdaptExp, hFuncExp⟩ :=
    kept_func_at (f := ResidentString.expectedAllocationFunction) d kept
      (by simp [stringDecisionDeps, stringCompareDeps]) hExpIdx
  refine operation_helper hClosed hEmitted hFunc impAt hHostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    refine .inl ?_
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, hResTy, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hOrd ran
    have hLive := canonicalLive_of_return (store.pinned rel) hOrd hDec ran
    have hScalar : scalarExternalTarget mod ``String.decidableLT
        (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev := by
      dsimp only [op] at hTgt
      rw [canonicalLiveTarget, ite_eq_left hLive] at hTgt
      exact hTgt
    obtain ⟨_, dDecl, cArgs, cRes, hFindD, _, _, hContentsAt, hTbl, _, _, hAns⟩ :=
      scalarExternalTarget_ok_decomp hScalar
    obtain ⟨q, hSpec, am, hQName, hWf, hLiveArgs, hMemRel, hCanon, hVals⟩ := hLive
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases hFindD.symm.trans hFindWf
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
    rw [← hParamsWf] at hContentsAt
    rw [hSameArgs.1] at hContentsAt
    change (fn2 fun x y : String => decide (x < y)) cArgs = some cRes at hTbl
    match cArgs with
    | [] | [_] | _ :: _ :: _ :: _ => cases hTbl
    | [c0, c1] =>
        unfold fn2 fn2? at hTbl
        cases hR0 : (Leaf.read c0 : Option String) with
        | none => simp [hR0] at hTbl
        | some s₁ =>
            cases hR1 : (Leaf.read c1 : Option String) with
            | none => simp [hR0, hR1] at hTbl
            | some s₂ =>
                simp only [hR0, hR1, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTbl
                have hC0 : c0 = .leaf (.string s₁) := by
                  cases c0 with
                  | leaf o => cases o <;> simp [Leaf.read] at hR0; subst hR0; rfl
                  | _ => simp [Leaf.read] at hR0
                have hC1 : c1 = .leaf (.string s₂) := by
                  cases c1 with
                  | leaf o => cases o <;> simp [Leaf.read] at hR1; subst hR1; rfl
                  | _ => simp [Leaf.read] at hR1
                subst hC0 hC1
                have hCRes : cRes = Leaf.give (decide (s₁ < s₂)) := hTbl.symm
                rw [hCRes] at hAns
                have hAnsRes : res = .word32 (Word32.ofUInt8 (if decide (s₁ < s₂) then 1 else 0)) ∧
                    mem' = a.host.runtime.heap ∧ w' = a.host.runtime.world ∧ ev = none := by
                  cases hD : decide (s₁ < s₂) <;>
                    (simp only [hD, Leaf.give, answer, lane, TargetReply.ok.injEq] at hAns ⊢;
                     obtain ⟨rfl, rfl, rfl, rfl⟩ := hAns; refine ⟨rfl, rfl, rfl, rfl⟩)
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hAnsRes
                obtain ⟨v0, v1, hQList, hContent0, hContent1⟩ := list_mapM_eq_pair
                  (by simpa [contents] using hContentsAt)
                have hQArr : q.args = #[v0, v1] := Array.toList_inj.mp (by simpa using hQList)
                have hLanesLen : lanes.length = 2 := by
                  have h := hVals.1; rw [hQArr] at h; simpa using h
                obtain ⟨l0, l1, rfl⟩ : ∃ l0 l1, lanes = [l0, l1] := by
                  match lanes with
                  | [l0, l1] => exact ⟨l0, l1, rfl⟩
                  | [] | [_] | _ :: _ :: _ :: _ => simp at hLanesLen
                obtain ⟨k0, k1, a0, a1, _, hArgsEq, hDec0, hDec1⟩ := decodePhysicalLanes_pair hDec
                subst hArgsEq
                have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) v0 := by
                  have h := hVals.2 0 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
                have hVal1 : SpecValueRel am (ConcreteValue.ofLaneValue l1) v1 := by
                  have h := hVals.2 1 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
                have hAlive0 : LiveValue hSpec v0 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                have hAlive1 : LiveValue hSpec v1 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                obtain ⟨t, hMemT, hMirr⟩ := store.mirror rel
                have hHeapT := hMirr.heapRel hMemRel.1 hMemRel.2.blocks
                have hCanonT := canonicalFrom_mirrors hMirr hMemRel.1 hMemRel.2.blocks hCanon
                have hFin : heapBase ≤ linkedReportFinish art.linked := by
                  show heapBase ≤ linkedReportFinish art.linked; rw [hStart.finish]; decide
                obtain ⟨lAddr, lLoc, lCell, lHdr, rfl, _, lMap, _, lAt, lLive, lObj, lReadT, lExtT, lRc, lObjRel⟩ :=
                  string_from_liveCall_arg hHeapT hAlive0 hVal0 hContent0
                obtain ⟨rAddr, rLoc, rCell, rHdr, rfl, _, rMap, _, rAt, rLive, rObj, rReadT, rExtT, rRc, rObjRel⟩ :=
                  string_from_liveCall_arg hHeapT hAlive1 hVal1 hContent1
                have hLGeBase : heapBase ≤ lAddr.value := by
                  obtain ⟨a', m', _, hdrS, readS, _, _, _⟩ := hMemRel.1.live lLoc lCell lAt lLive
                  cases lMap.symm.trans m'; have := hMirr.above readS; omega
                have hRGeBase : heapBase ≤ rAddr.value := by
                  obtain ⟨a', m', _, hdrS, readS, _, _, _⟩ := hMemRel.1.live rLoc rCell rAt rLive
                  cases rMap.symm.trans m'; have := hMirr.above readS; omega
                have hA0 : a0 = .i32 (UInt32.ofNat lAddr.value) := decodePhysicalLane_word32 hDec0
                have hA1 : a1 = .i32 (UInt32.ofNat rAddr.value) := decodePhysicalLane_word32 hDec1
                subst hA0 hA1
                have hExpRuns : ∀ (n : UInt32) st, n.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size →
                    TerminatesWith {} (translated art.linked rows) expIdx b (.i32 n :: st)
                      (fun final values => final = b ∧
                        values = .i32 (UInt32.ofNat (align8 (headerBytes + n.toNat))) :: st) :=
                  fun n st hNW => expectedAllocation_runs sameExp hAdaptExp
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncExp) hNW
                have hValL : ∀ st, TerminatesWith {} (translated art.linked rows) valIdx b
                    (.i32 (UInt32.ofNat lAddr.value) :: st)
                    (fun final values => final = b ∧ values = st) :=
                  fun st => stringValidate_runs hMemT hCanonT hLGeBase lAt lLive lObj lMap lReadT
                    lRc lObjRel sameVal hAdaptVal hExpIdx hExpRuns
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
                have hValR : ∀ st, TerminatesWith {} (translated art.linked rows) valIdx b
                    (.i32 (UInt32.ofNat rAddr.value) :: st)
                    (fun final values => final = b ∧ values = st) :=
                  fun st => stringValidate_runs hMemT hCanonT hRGeBase rAt rLive rObj rMap rReadT
                    rRc rObjRel sameVal hAdaptVal hExpIdx hExpRuns
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
                have hLenL : ∀ st, TerminatesWith {} (translated art.linked rows) lenIdx b
                    (.i32 (UInt32.ofNat lAddr.value) :: st)
                    (fun final values => final = b ∧ values = .i32 lHdr.aux1 :: st) :=
                  fun st => stringByteLength_runs hMemT sameLen hAdaptLen
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) lReadT
                have hLenR : ∀ st, TerminatesWith {} (translated art.linked rows) lenIdx b
                    (.i32 (UInt32.ofNat rAddr.value) :: st)
                    (fun final values => final = b ∧ values = .i32 rHdr.aux1 :: st) :=
                  fun st => stringByteLength_runs hMemT sameLen hAdaptLen
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) rReadT
                simp only [ObjectRel, lObj] at lObjRel
                simp only [ObjectRel, rObj] at rObjRel
                have hCur := hHeapT.frontier.cursorInBounds
                have hSzLe := hMemT.size_le
                have hCmpRuns : ∀ st, TerminatesWith {} (translated art.linked rows) cmpIdx b
                    (.i32 (UInt32.ofNat rAddr.value) :: .i32 (UInt32.ofNat lAddr.value) :: st)
                    (fun final values => final = b ∧
                      values = .i32 (ordCode (String.compare s₁ s₂)) :: st) :=
                  fun st => stringCompare_runs hMemT sameCmp hAdaptCmp hValIdx hLenIdx
                    hValL hValR hLenL hLenR lObjRel.2.2.1 rObjRel.2.2.1
                    (by have := lObjRel.2.2.2.2.2.1; omega)
                    (by have := rObjRel.2.2.2.2.2.1; omega)
                    lObjRel.2.2.2.2.2.2 rObjRel.2.2.2.2.2.2
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncCmp)
                have hPages := zero_lt_pages_of_readLiveHeader hMemT lReadT
                have hRuns := stringDecision_runs (tail := tail) hPages
                  (stringDecidableLT_body_adapted hCmpIdx) rfl rfl rfl same hAdapt hCmpRuns
                  (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
                have hPostRel : R a' b := by
                  rw [hA']
                  refine store.response rel rfl rfl ?_
                  refine canonicalLive_observe_none ?_
                  exact hostedServices_observe_scalar_none hOrd hScalar
                refine terminatesWith_mono hRuns ?_
                rintro final values ⟨rfl, rfl⟩
                refine ⟨?_, hPostRel⟩
                simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero,
                  List.cons_append, List.nil_append, ConcreteValue.toLaneValue,
                  physicalOfLane, Word32.ofUInt8, string_decLT_eq_compare]
                cases String.compare s₁ s₂ <;> rfl
  · intro a a' b args tail msg rel trapped ended
    have hNoEx := canonicalLiveTarget_noExhaust (mod := mod)
      (tables := ClosureTables.ofModule hosted.symbolic)
      (scalarExternalTarget_noExhaust_of_nonLeaf (mod := mod) (name := ``String.decidableLT)
        (fun args c hTbl _ o =>
          scalarTable_fn2_bool_nonLeaf (name := ``String.decidableLT) (p := fun x y => decide (x < y))
            (fun _ => rfl) args c hTbl o))
    exact absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) hOrd hNoEx trapped)

/-! ### `String.utf8ByteSize` and `String.length` (conditionally non-allocating on `.tagged`) -/

/-- `ResidentString.utf8ByteSizeFunction` on a live `String` whose UTF-8 byte size fits
in a tagged immediate (`≤ maxImmediatePayload`) takes the immediate branch of `makeNatural`,
never allocates, and restores scratch word 0 identically. -/
theorem stringUtf8ByteSize_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx valIdx lenIdx mkIdx : Nat} {b : Store Unit}
    {addr : Word32} {len : UInt32} {tail : List Wasm.Value}
    (hPages : 0 < b.mem.pages)
    (same : Same ResidentString.utf8ByteSizeFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hValIdx : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenIdx : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hMkIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some mkIdx)
    (hValRuns : ∀ st, TerminatesWith {} nMod valIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = st))
    (hLenRuns : ∀ st, TerminatesWith {} nMod lenIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = .i32 len :: st))
    (hMkRuns : ∀ st, TerminatesWith {} nMod mkIdx b (.i32 0 :: .i32 len :: st)
      (fun final values => final = b ∧ values = .i32 (UInt32.ofNat (2 * len.toNat + 1)) :: st))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b (.i32 (UInt32.ofNat addr.value) :: tail)
      (fun final values => final = b ∧
        values = .i32 (UInt32.ofNat (2 * len.toNat + 1)) :: tail) := by
  have hBodySpec : FirTalos.instructions sm ResidentString.utf8ByteSizeFunction []
      ResidentString.utf8ByteSizeFunction.body =
      .ok [.localGet 0, .call valIdx, .localGet 0, .call lenIdx, .localSet 1,
           .localGet 1, .const 0, .call mkIdx,
           .localSet 2, .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 2, .store32 0,
           .const 0, .load32 0, .localSet 4,
           .const 0, .localGet 3, .store32 0,
           .localGet 4, .ret] := by
    have hBodyRaw : ResidentString.utf8ByteSizeFunction.body =
        [.localGet ResidentString.utf8ByteSizeFunction.params[0]!.1,
         .call (.declaration ResidentString.validateName),
         .localGet ResidentString.utf8ByteSizeFunction.params[0]!.1,
         .call (.declaration ResidentString.byteLengthName),
         .localSet ResidentString.utf8ByteSizeFunction.locals[0]!.1,
         .localGet ResidentString.utf8ByteSizeFunction.locals[0]!.1,
         .i32Const .uint32 0,
         .call (.declaration ResidentNumeric.makeNaturalName),
         .localSet ResidentString.utf8ByteSizeFunction.locals[1]!.1,
         .i32Const .uint32 0, .i32Load .uint32 0,
         .localSet ResidentString.utf8ByteSizeFunction.locals[2]!.1,
         .i32Const .uint32 0, .localGet ResidentString.utf8ByteSizeFunction.locals[1]!.1,
         .i32Store .uint32 0,
         .i32Const .uint32 0, .i32Load .tagged 0,
         .localSet ResidentString.utf8ByteSizeFunction.locals[3]!.1,
         .i32Const .uint32 0, .localGet ResidentString.utf8ByteSizeFunction.locals[2]!.1,
         .i32Store .uint32 0,
         .localGet ResidentString.utf8ByteSizeFunction.locals[3]!.1, .ret] := rfl
    have hP0 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.params[0]!.1 = some 0 := by decide
    have hL0 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.locals[0]!.1 = some 1 := by decide
    have hL1 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.locals[1]!.1 = some 2 := by decide
    have hL2 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.locals[2]!.1 = some 3 := by decide
    have hL3 : FirTalos.findFVar? (ResidentString.utf8ByteSizeFunction.params.toList ++ ResidentString.utf8ByteSizeFunction.locals.toList) ResidentString.utf8ByteSizeFunction.locals[3]!.1 = some 4 := by decide
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL0, hL1, hL2, hL3,
      hValIdx, hLenIdx, hMkIdx, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hValRuns [])
  rintro b1 _ ⟨hB1, rfl⟩; rw [hB1]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hLenRuns [])
  rintro b2 _ ⟨hB2, rfl⟩; rw [hB2]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((1 : Nat) < 1) by decide, show (1 : Nat) < 5 by decide, ↓reduceIte,
    Nat.sub_self, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.getElem?_cons_zero, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw (hMkRuns [])
  rintro b3 _ ⟨hB3, rfl⟩; rw [hB3]
  exact wp_retypeRaw_ret
    (locals := ⟨[.i32 (UInt32.ofNat addr.value)], [.i32 len, .i32 0, .i32 0, .i32 0], []⟩)
    (rawIdx := 2) (savedIdx := 3) (resIdx := 4)
    (val := UInt32.ofNat (2 * len.toNat + 1)) (rest := functionTerminal sm actual)
    hPages (by simp) (by simp) (by simp) (by decide) (by decide)
    (by simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams1, hResults1])

/-- Callees required by `String.utf8ByteSize`. -/
def stringUtf8ByteSizeDeps : List Fir.Wasm.Function :=
  ResidentNumeric.makeNaturalFunction :: stringCompareDeps

private theorem scalarTable_tagged_nonLeaf {mod : Spec.Module} {name : Name}
    (hTy : ((mod.program.findDecl? name).map (·.type)).bind ImpureType.ofExpr? = some .tagged) :
    ∀ args c, scalarTable name args = some c →
      ((ImpureType.ofExpr? ((mod.program.findDecl? name).map (·.type) |>.getD default)).any
        (hasType c)) = true → ∀ o, c ≠ .leaf o := by
  intro args c _ hHas o hLeaf
  subst hLeaf
  cases hDecl : mod.program.findDecl? name with
  | none => simp [hDecl] at hTy
  | some d =>
      simp only [hDecl, Option.map_some, Option.bind_some] at hTy
      simp only [hDecl, Option.map_some, Option.getD_some, hTy, Option.any_some,
        hasType, build, Spec.alloc, Spec.Value.matchesType] at hHas
      cases hHas

/-- **Binary `ScalarHelperOperation` for `String.utf8ByteSize` (`.tagged`-returning):**
Takes the immediate non-allocating branch of `makeNatural`, preserves memory identically. -/
theorem stringUtf8ByteSize_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (hDeclTy : ((mod.program.findDecl? ``String.utf8ByteSize).map (·.type)).bind ImpureType.ofExpr? =
      some .tagged)
    (kept : Kept art.linked.functions stringUtf8ByteSizeDeps)
    (hExt : OrdinaryExternalImport hosted l ``String.utf8ByteSize) :
    ScalarHelperOperation art hosted
      (canonicalLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``String.utf8ByteSize l ResidentString.utf8ByteSizeFunction := by
  intro rows decoded hosts d _ resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g hStart R ends store V view full z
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
    name := ``String.utf8ByteSize
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hOrd : op.isPanicCore = false := hExt.2 srcImp types srcAt key hTypes
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  have hImpResLen : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, hResEq]; rfl
  obtain ⟨valIdx, hValIdx⟩ := callIndex_of_same_contains (callee := ResidentString.validateName) same hAdapt (by decide)
  obtain ⟨lenIdx, hLenIdx⟩ := callIndex_of_same_contains (callee := ResidentString.byteLengthName) same hAdapt (by decide)
  obtain ⟨mkIdx, hMkIdx⟩ := callIndex_of_same_contains (callee := ResidentNumeric.makeNaturalName) same hAdapt (by decide)
  obtain ⟨acVal, adVal, sameVal, hAdaptVal, hFuncVal⟩ :=
    kept_func_at (f := ResidentString.validateFunction) d kept
      (by simp [stringUtf8ByteSizeDeps, stringCompareDeps]) hValIdx
  obtain ⟨acLen, adLen, sameLen, hAdaptLen, hFuncLen⟩ :=
    kept_func_at (f := ResidentString.byteLengthFunction) d kept
      (by simp [stringUtf8ByteSizeDeps, stringCompareDeps]) hLenIdx
  obtain ⟨acMk, adMk, sameMk, hAdaptMk, hFuncMk⟩ :=
    kept_func_at (f := ResidentNumeric.makeNaturalFunction) d kept
      (by simp [stringUtf8ByteSizeDeps]) hMkIdx
  obtain ⟨expIdx, hExpIdx⟩ := callIndex_of_same_contains (callee := ResidentString.expectedAllocationName) sameVal hAdaptVal (by decide)
  obtain ⟨acExp, adExp, sameExp, hAdaptExp, hFuncExp⟩ :=
    kept_func_at (f := ResidentString.expectedAllocationFunction) d kept
      (by simp [stringUtf8ByteSizeDeps, stringCompareDeps]) hExpIdx
  refine operation_helper hClosed hEmitted hFunc impAt hHostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    refine .inl ?_
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, hResTy, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hOrd ran
    have hLive := canonicalLive_of_return (store.pinned rel) hOrd hDec ran
    have hScalar : scalarExternalTarget mod ``String.utf8ByteSize
        (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev := by
      dsimp only [op] at hTgt
      rw [canonicalLiveTarget, ite_eq_left hLive] at hTgt
      exact hTgt
    obtain ⟨_, dDecl, cArgs, cRes, hFindD, _, _, hContentsAt, hTbl, _, hHasTy, hAns⟩ :=
      scalarExternalTarget_ok_decomp hScalar
    obtain ⟨q, hSpec, am, hQName, hWf, hLiveArgs, hMemRel, hCanon, hVals⟩ := hLive
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases hFindD.symm.trans hFindWf
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
    rw [← hParamsWf] at hContentsAt
    rw [hSameArgs.1] at hContentsAt
    change (fn1 String.utf8ByteSize) cArgs = some cRes at hTbl
    match cArgs with
    | [] | _ :: _ :: _ => cases hTbl
    | [c0] =>
        unfold fn1 fn1? at hTbl
        cases hR0 : (Leaf.read c0 : Option String) with
        | none => simp [hR0] at hTbl
        | some str =>
            simp only [hR0, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTbl
            have hC0 : c0 = .leaf (.string str) := by
              cases c0 with
              | leaf o => cases o <;> simp [Leaf.read] at hR0; subst hR0; rfl
              | _ => simp [Leaf.read] at hR0
            subst hC0
            have hDTy : ImpureType.ofExpr? dDecl.type = some .tagged := by
              simpa [hFindD] using hDeclTy
            have hSmall : str.utf8ByteSize ≤ maxImmediatePayload := by
              by_contra hBig
              have hCRes : cRes = .leaf (.natural str.utf8ByteSize) := by
                rw [← hTbl]; exact dite_eq_right hBig
              rw [hCRes, hDTy] at hHasTy
              simp only [Option.any_some, hasType, build, Spec.alloc,
                Spec.Value.matchesType] at hHasTy
              cases hHasTy
            have hSmallT : str.utf8ByteSize ≤ WordSize.bits32.maxTaggedPayload := hSmall
            have hCRes : cRes = .tagged str.utf8ByteSize hSmallT := by
              rw [← hTbl]; exact dite_eq_left hSmallT
            rw [hCRes] at hAns
            simp only [answer, TargetReply.ok.injEq] at hAns
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hAns
            obtain ⟨v0, hQList, hContent0⟩ := list_mapM_eq_singleton
              (by simpa [contents] using hContentsAt)
            have hQArr : q.args = #[v0] := Array.toList_inj.mp (by simpa using hQList)
            have hLanesLen : lanes.length = 1 := by
              have h := hVals.1; rw [hQArr] at h; simpa using h
            obtain ⟨l0, rfl⟩ : ∃ l0, lanes = [l0] := by
              match lanes with
              | [l0] => exact ⟨l0, rfl⟩
              | [] | _ :: _ :: _ => simp at hLanesLen
            obtain ⟨k0, a0, _, hArgsEq, hDec0⟩ := decodePhysicalLanes_singleton hDec
            subst hArgsEq
            have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) v0 := by
              have h := hVals.2 0 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
            have hAlive0 : LiveValue hSpec v0 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
            obtain ⟨t, hMemT, hMirr⟩ := store.mirror rel
            have hHeapT := hMirr.heapRel hMemRel.1 hMemRel.2.blocks
            have hCanonT := canonicalFrom_mirrors hMirr hMemRel.1 hMemRel.2.blocks hCanon
            have hFin : heapBase ≤ linkedReportFinish art.linked := by
              show heapBase ≤ linkedReportFinish art.linked; rw [hStart.finish]; decide
            obtain ⟨addr, loc, cell, hdr, rfl, _, map, _, atC, liveC, objC, readT, _, rcC, objRel⟩ :=
              string_from_liveCall_arg hHeapT hAlive0 hVal0 hContent0
            have hGeBase : heapBase ≤ addr.value := by
              obtain ⟨a', m', _, hdrS, readS, _, _, _⟩ := hMemRel.1.live loc cell atC liveC
              cases map.symm.trans m'; have := hMirr.above readS; omega
            have hA0 : a0 = .i32 (UInt32.ofNat addr.value) := decodePhysicalLane_word32 hDec0
            subst hA0
            have hExpRuns : ∀ (n : UInt32) st, n.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size →
                TerminatesWith {} (translated art.linked rows) expIdx b (.i32 n :: st)
                  (fun final values => final = b ∧
                    values = .i32 (UInt32.ofNat (align8 (headerBytes + n.toNat))) :: st) :=
              fun n st hNW => expectedAllocation_runs sameExp hAdaptExp
                (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncExp) hNW
            have hValRuns : ∀ st, TerminatesWith {} (translated art.linked rows) valIdx b
                (.i32 (UInt32.ofNat addr.value) :: st)
                (fun final values => final = b ∧ values = st) :=
              fun st => stringValidate_runs hMemT hCanonT hGeBase atC liveC objC map readT
                rcC objRel sameVal hAdaptVal hExpIdx hExpRuns
                (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
            have hLenRuns : ∀ st, TerminatesWith {} (translated art.linked rows) lenIdx b
                (.i32 (UInt32.ofNat addr.value) :: st)
                (fun final values => final = b ∧ values = .i32 hdr.aux1 :: st) :=
              fun st => stringByteLength_runs hMemT sameLen hAdaptLen
                (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) readT
            simp only [ObjectRel, objC] at objRel
            have hAux1 : hdr.aux1.toNat = str.utf8ByteSize := objRel.2.2.1
            have hMkRuns : ∀ st, TerminatesWith {} (translated art.linked rows) mkIdx b
                (.i32 0 :: .i32 hdr.aux1 :: st)
                (fun final values => final = b ∧
                  values = .i32 (UInt32.ofNat (2 * hdr.aux1.toNat + 1)) :: st) :=
              fun st => makeNaturalImmediate_of_same sameMk hAdaptMk
                (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncMk) (by rw [hAux1]; exact hSmall)
            have hPages := zero_lt_pages_of_readLiveHeader hMemT readT
            have hRuns := stringUtf8ByteSize_runs (tail := tail) hPages same hAdapt
              hValIdx hLenIdx hMkIdx hValRuns hLenRuns hMkRuns
              (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
            have hPostRel : R a' b := by
              rw [hA']
              refine store.response rel rfl rfl ?_
              refine canonicalLive_observe_none ?_
              exact hostedServices_observe_scalar_none hOrd hScalar
            refine terminatesWith_mono hRuns ?_
            rintro final values ⟨rfl, rfl⟩
            refine ⟨?_, hPostRel⟩
            simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
              List.nil_append, ConcreteValue.toLaneValue, physicalOfLane, Word32.encodeImmediate,
              hAux1, Nat.mul_comm 2 str.utf8ByteSize]
  · intro a a' b args tail msg rel trapped ended
    have hNoEx := canonicalLiveTarget_noExhaust (mod := mod)
      (tables := ClosureTables.ofModule hosted.symbolic)
      (scalarExternalTarget_noExhaust_of_nonLeaf (mod := mod) (name := ``String.utf8ByteSize)
        (scalarTable_tagged_nonLeaf hDeclTy))
    exact absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) hOrd hNoEx trapped)

/-- `byteArraySizeTrusted` parameterized over any `makeNatural` outcome `(bOut, res)`
with `0 < bOut.mem.pages` (covers both immediate `< 2^31` and 1-limb allocated `≥ 2^31`). -/
theorem byteArraySize_trusted_runs_any {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx mkIdx : Nat} {s : MemoryState} {b bOut : Store Unit}
    {addr : Word32} {hdr : Header} {res : UInt32} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel s b.mem)
    (hPagesOut : 0 < bOut.mem.pages)
    (same : Same byteArraySizeTrusted actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hMkIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some mkIdx)
    (hRead : s.readLiveHeader addr = .ok hdr)
    (hMkRuns : ∀ st, TerminatesWith {} nMod mkIdx b (.i32 0 :: .i32 hdr.aux1 :: st)
      (fun final values => final = bOut ∧ values = .i32 res :: st))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b (.i32 (UInt32.ofNat addr.value) :: tail)
      (fun final values => final = bOut ∧ values = .i32 res :: tail) := by
  have hBodySpec : FirTalos.instructions sm byteArraySizeTrusted [] byteArraySizeTrusted.body =
      .ok [.localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .localSet 1,
           .localGet 1, .const 0, .call mkIdx,
           .localSet 2, .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 2, .store32 0,
           .const 0, .load32 0, .localSet 4,
           .const 0, .localGet 3, .store32 0,
           .localGet 4, .ret] := by
    have hSrc : FirTalos.findFVar? (byteArraySizeTrusted.params.toList ++ byteArraySizeTrusted.locals.toList) sourceParam = some 0 := by decide
    have hSz : FirTalos.findFVar? (byteArraySizeTrusted.params.toList ++ byteArraySizeTrusted.locals.toList) sizeLocal = some 1 := by decide
    have hRaw : FirTalos.findFVar? (byteArraySizeTrusted.params.toList ++ byteArraySizeTrusted.locals.toList) rawLocal = some 2 := by decide
    have hSav : FirTalos.findFVar? (byteArraySizeTrusted.params.toList ++ byteArraySizeTrusted.locals.toList) savedScratchLocal = some 3 := by decide
    have hTag : FirTalos.findFVar? (byteArraySizeTrusted.params.toList ++ byteArraySizeTrusted.locals.toList) taggedResultLocal = some 4 := by decide
    have hBodyRaw : byteArraySizeTrusted.body =
        [.localGet sourceParam, .i32Load .uint32 (UInt32.ofNat headerAux1Offset), .localSet sizeLocal,
         .localGet sizeLocal, .i32Const .uint32 0, .call (.declaration ResidentNumeric.makeNaturalName),
         .localSet rawLocal, .i32Const .uint32 0, .i32Load .uint32 0, .localSet savedScratchLocal,
         .i32Const .uint32 0, .localGet rawLocal, .i32Store .uint32 0,
         .i32Const .uint32 0, .i32Load .tagged 0, .localSet taggedResultLocal,
         .i32Const .uint32 0, .localGet savedScratchLocal, .i32Store .uint32 0,
         .localGet taggedResultLocal, .ret] := rfl
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hSrc, hSz, hRaw, hSav, hTag,
      hMkIdx, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  have hHdr := fullHeaderMem_of_readLiveHeader memRel hRead
  have hBnd := hHdr.bound
  have hAux1Off : (UInt32.ofNat headerAux1Offset).toNat = 20 := rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte,
    List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right (by rw [hAux1Off]; unfold headerBytes wasmPageBytes at hBnd; omega), hHdr.aux1]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((1 : Nat) < 1) by decide, show (1 : Nat) < 5 by decide, ↓reduceIte,
    Nat.sub_self, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.getElem?_cons_zero, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw (hMkRuns [])
  rintro b1 _ ⟨hB1, rfl⟩; rw [hB1]
  exact wp_retypeRaw_ret
    (locals := ⟨[.i32 (UInt32.ofNat addr.value)], [.i32 hdr.aux1, .i32 0, .i32 0, .i32 0], []⟩)
    (rawIdx := 2) (savedIdx := 3) (resIdx := 4)
    (val := res) (rest := functionTerminal sm actual)
    hPagesOut (by simp) (by simp) (by simp) (by decide) (by decide)
    (by simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams1, hResults1])

/-- **Binary `ScalarHelperOperation` for `ByteArray.size` (trusted, `.tagged`-returning):**
delegates to `ResidentNumeric.makeNaturalFunction` on the immediate `< 2^31` branch,
restoring scratch word 0 identically. -/
theorem byteArraySize_trusted_operation {mod : Spec.Module}
    {art : BinaryArtifact} {hosted : HostedArtifact} {l : Nat}
    (hDeclTy : ((mod.program.findDecl? ``ByteArray.size).map (·.type)).bind ImpureType.ofExpr? =
      some .tagged)
    (kept : Kept art.linked.functions [ResidentNumeric.makeNaturalFunction])
    (hResultOne : ∀ s, hosted.symbolic.imports[l]? = some s →
      s.key = .external ``ByteArray.size → s.signature.results.size = 1)
    (hNotPanic : ∀ s ts, hosted.symbolic.imports[l]? = some s →
      s.key = .external ``ByteArray.size → s.externalTypes? = some ts →
      ts.isPanicCore = false) :
    ScalarHelperOperation art hosted
      (liveTarget mod (ClosureTables.ofModule hosted.symbolic) (scalarExternalTarget mod))
      ``ByteArray.size l byteArraySizeTrusted := by
  intro rows decoded hosts d _ resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g _ R ends store V view full z
  have hResSz := hResultOne srcImp srcAt key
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
    name := ``ByteArray.size
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hOrd : op.isPanicCore = false := hNotPanic srcImp types srcAt key hTypes
  have hClosed : (translated art.linked rows).imports = [] := by
    simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) :=
    translated_emitted d
  have hImpResLen : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, hResEq]; rfl
  obtain ⟨mkIdx, hMkIdx⟩ :=
    callIndex_of_same_contains (callee := ResidentNumeric.makeNaturalName) same hAdapt (by decide)
  obtain ⟨acMk, adMk, sameMk, hAdaptMk, hFuncMk⟩ :=
    kept_func_at (f := ResidentNumeric.makeNaturalFunction) d kept (by simp) hMkIdx
  refine operation_helper hClosed hEmitted hFunc impAt hHostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    refine .inl ?_
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, hResTy, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hOrd ran
    have hLive : LiveCall mod (ClosureTables.ofModule hosted.symbolic) ``ByteArray.size
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap :=
      live_of_return (store.pinned rel) hOrd hDec ran
    have hScalar : scalarExternalTarget mod ``ByteArray.size
        (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev := by
      dsimp only [op] at hTgt
      simpa only [liveTarget, hLive, ↓reduceIte] using hTgt
    obtain ⟨_, dDecl, cArgs, cRes, hFindD, _, _, hContentsAt, hTbl, _, hHasTy, hAns⟩ :=
      scalarExternalTarget_ok_decomp hScalar
    obtain ⟨q, hSpec, am, hQName, hWf, hLiveArgs, hMemRel, hVals⟩ := hLive
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases hFindD.symm.trans hFindWf
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
    rw [← hParamsWf] at hContentsAt
    rw [hSameArgs.1] at hContentsAt
    change (fn1 ByteArray.size) cArgs = some cRes at hTbl
    cases cArgs with
    | nil => cases hTbl
    | cons c0 cs =>
        cases cs with
        | cons _ _ => cases hTbl
        | nil =>
            unfold fn1 fn1? at hTbl
            cases hRead0 : (Leaf.read c0 : Option ByteArray) with
            | none => simp [hRead0] at hTbl
            | some ba =>
                simp only [hRead0, Pure.pure] at hTbl
                have hTblEq : Leaf.give ba.size = cRes := Option.some.inj hTbl
                have hC0 : c0 = .leaf (.byteArray ba) := by
                  cases c0 with
                  | leaf o =>
                      cases o <;> simp [Leaf.read] at hRead0
                      subst hRead0; rfl
                  | _ => simp [Leaf.read] at hRead0
                subst hC0
                have hDTy : ImpureType.ofExpr? dDecl.type = some .tagged := by
                  simpa [hFindD] using hDeclTy
                have hSmall : ba.size ≤ maxImmediatePayload := by
                  by_contra hBig
                  have hCRes : cRes = .leaf (.natural ba.size) := by
                    rw [← hTblEq]; simp [Leaf.give, hBig]
                  rw [hCRes, hDTy] at hHasTy
                  simp only [Option.any_some, hasType, build, Spec.alloc,
                    Spec.Value.matchesType] at hHasTy
                  cases hHasTy
                have hCRes : cRes = .tagged ba.size hSmall := by
                  rw [← hTblEq]; simp [Leaf.give, hSmall]
                rw [hCRes] at hAns
                simp only [answer, TargetReply.ok.injEq] at hAns
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hAns
                obtain ⟨v0, hQList, hContent0⟩ := list_mapM_eq_singleton
                  (by simpa [contents] using hContentsAt)
                have hQArr : q.args = #[v0] := Array.toList_inj.mp (by simpa using hQList)
                have hLanesLen : lanes.length = 1 := by
                  have h := hVals.1
                  rw [hQArr] at h
                  simpa using h
                obtain ⟨l0, rfl⟩ : ∃ l0, lanes = [l0] := by
                  cases lanes with
                  | nil => simp at hLanesLen
                  | cons l0 tl =>
                      cases tl with
                      | nil => exact ⟨l0, rfl⟩
                      | cons _ _ => simp at hLanesLen
                obtain ⟨k0, a0, _, hArgsEq, hDec0⟩ := decodePhysicalLanes_singleton hDec
                subst hArgsEq
                have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) v0 := by
                  have h := hVals.2 0 (by simp) (by rw [hQArr]; simp)
                  simpa [hQArr] using h
                have hAlive0 : LiveValue hSpec v0 :=
                  LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                obtain ⟨t, hMemT, hMirr⟩ := store.mirror rel
                have hHeapT := hMirr.heapRel hMemRel.1 hMemRel.2.blocks
                obtain ⟨addr, loc, cell, hdr, rfl, _, _, _, _, _, hObj, hReadT, _, _, hObjRel⟩ :=
                  byteArray_from_liveCall_arg hHeapT hAlive0 hVal0 hContent0
                have hA0 : a0 = .i32 (UInt32.ofNat addr.value) :=
                  decodePhysicalLane_word32 hDec0
                subst hA0
                simp only [ObjectRel, hObj] at hObjRel
                have hAux1 : hdr.aux1.toNat = ba.size := hObjRel.2.2.1
                have hMkRuns : ∀ st, TerminatesWith {} (translated art.linked rows) mkIdx b
                    (.i32 0 :: .i32 hdr.aux1 :: st)
                    (fun final values => final = b ∧
                      values = .i32 (UInt32.ofNat (2 * hdr.aux1.toNat + 1)) :: st) :=
                  fun st => makeNaturalImmediate_of_same sameMk hAdaptMk
                    (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncMk)
                    (by rw [hAux1]; exact hSmall)
                have hPages := zero_lt_pages_of_readLiveHeader hMemT hReadT
                have hRuns := byteArraySize_trusted_runs_any (tail := tail) hMemT hPages same hAdapt
                  hMkIdx hReadT hMkRuns (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
                have hPostRel : R a' b := by
                  rw [hA']
                  refine store.response rel rfl rfl ?_
                  refine live_observe_none ?_
                  exact hostedServices_observe_scalar_none hOrd hScalar
                refine terminatesWith_mono hRuns ?_
                rintro final values ⟨rfl, rfl⟩
                refine ⟨?_, hPostRel⟩
                simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
                  List.nil_append, ConcreteValue.toLaneValue, physicalOfLane, Word32.encodeImmediate,
                  hAux1, Nat.mul_comm 2 ba.size]
  · intro a a' b args tail msg rel trapped ended
    have hNoEx := liveTarget_noExhaust (mod := mod)
      (tables := ClosureTables.ofModule hosted.symbolic)
      (scalarExternalTarget_noExhaust_of_nonLeaf (scalarTable_byteArraySize_nonLeaf hDeclTy))
    exact absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) hOrd hNoEx trapped)

/-- `ResidentString.lengthFunction` (`String.Internal.length`) on a live `String` whose
Unicode code-point length fits in a tagged immediate (`≤ maxImmediatePayload`). -/
theorem stringInternalLength_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx valIdx lenIdx cntIdx mk32Idx : Nat} {b : Store Unit}
    {addr : Word32} {byteLen charLen : UInt32} {tail : List Wasm.Value}
    (same : Same ResidentString.lengthFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hValIdx : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hLenIdx : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hCntIdx : FirTalos.callIndex? sm (.declaration ResidentString.countLeadingName) = some cntIdx)
    (hMk32Idx : FirTalos.callIndex? sm (.declaration ResidentString.makeNatural32Name) = some mk32Idx)
    (hValRuns : ∀ st, TerminatesWith {} nMod valIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = st))
    (hLenRuns : ∀ st, TerminatesWith {} nMod lenIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = .i32 byteLen :: st))
    (hCntRuns : ∀ st, TerminatesWith {} nMod cntIdx b
      (.i32 byteLen :: .i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = .i32 charLen :: st))
    (hMk32Runs : ∀ st, TerminatesWith {} nMod mk32Idx b (.i32 charLen :: st)
      (fun final values => final = b ∧ values = .i32 (UInt32.ofNat (2 * charLen.toNat + 1)) :: st))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b (.i32 (UInt32.ofNat addr.value) :: tail)
      (fun final values => final = b ∧
        values = .i32 (UInt32.ofNat (2 * charLen.toNat + 1)) :: tail) := by
  have hBodySpec : FirTalos.instructions sm ResidentString.lengthFunction []
      ResidentString.lengthFunction.body =
      .ok [.localGet 0, .call valIdx, .localGet 0, .call lenIdx, .localSet 4,
           .localGet 0, .const (UInt32.ofNat headerBytes), .add,
           .localGet 4, .call cntIdx, .call mk32Idx, .ret] := by
    have hBodyRaw : ResidentString.lengthFunction.body =
        [.localGet ResidentString.lengthFunction.params[0]!.1,
         .call (.declaration ResidentString.validateName),
         .localGet ResidentString.lengthFunction.params[0]!.1,
         .call (.declaration ResidentString.byteLengthName),
         .localSet ResidentString.lengthFunction.locals[3]!.1,
         .localGet ResidentString.lengthFunction.params[0]!.1,
         .i32Const .uint32 (UInt32.ofNat headerBytes), .i32Add,
         .localGet ResidentString.lengthFunction.locals[3]!.1,
         .call (.declaration ResidentString.countLeadingName),
         .call (.declaration ResidentString.makeNatural32Name), .ret] := rfl
    have hP0 : FirTalos.findFVar? (ResidentString.lengthFunction.params.toList ++ ResidentString.lengthFunction.locals.toList) ResidentString.lengthFunction.params[0]!.1 = some 0 := by decide
    have hL3 : FirTalos.findFVar? (ResidentString.lengthFunction.params.toList ++ ResidentString.lengthFunction.locals.toList) ResidentString.lengthFunction.locals[3]!.1 = some 4 := by decide
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL3,
      hValIdx, hLenIdx, hCntIdx, hMk32Idx, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hValRuns [])
  rintro b1 _ ⟨hB1, rfl⟩; rw [hB1]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hLenRuns [])
  rintro b2 _ ⟨hB2, rfl⟩; rw [hB2]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((4 : Nat) < 1) by decide, show (4 : Nat) < 5 by decide, ↓reduceIte,
    show (4 : Nat) - 1 = 3 by decide, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Nat.zero_lt_one, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_add_cons]
  apply Wasm.wp_call_tw (hCntRuns [])
  rintro b3 _ ⟨hB3, rfl⟩; rw [hB3]
  apply Wasm.wp_call_tw (hMk32Runs [])
  rintro b4 _ ⟨hB4, rfl⟩; rw [hB4]
  simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
    hParams1, hResults1]

/-- `ResidentString.publicLengthFunction` delegates to `lengthFunction` and retypes through
scratch word 0 (restoring it identically). -/
theorem stringLength_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx intLenIdx : Nat} {b : Store Unit} {addr : Word32} {res : UInt32}
    {tail : List Wasm.Value}
    (hPages : 0 < b.mem.pages)
    (same : Same ResidentString.publicLengthFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hIntIdx : FirTalos.callIndex? sm
      (.declaration (ResidentString.externalName `String.Internal.length)) = some intLenIdx)
    (hIntRuns : ∀ st, TerminatesWith {} nMod intLenIdx b (.i32 (UInt32.ofNat addr.value) :: st)
      (fun final values => final = b ∧ values = .i32 res :: st))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b (.i32 (UInt32.ofNat addr.value) :: tail)
      (fun final values => final = b ∧ values = .i32 res :: tail) := by
  have hBodySpec : FirTalos.instructions sm ResidentString.publicLengthFunction []
      ResidentString.publicLengthFunction.body =
      .ok [.localGet 0, .call intLenIdx,
           .localSet 1, .const 0, .load32 0, .localSet 2,
           .const 0, .localGet 1, .store32 0,
           .const 0, .load32 0, .localSet 3,
           .const 0, .localGet 2, .store32 0,
           .localGet 3, .ret] := by
    have hBodyRaw : ResidentString.publicLengthFunction.body =
        [.localGet ResidentString.publicLengthFunction.params[0]!.1,
         .call (.declaration (ResidentString.externalName `String.Internal.length)),
         .localSet ResidentString.publicLengthFunction.locals[0]!.1,
         .i32Const .uint32 0, .i32Load .uint32 0,
         .localSet ResidentString.publicLengthFunction.locals[1]!.1,
         .i32Const .uint32 0, .localGet ResidentString.publicLengthFunction.locals[0]!.1,
         .i32Store .tobject 0,
         .i32Const .uint32 0, .i32Load .tagged 0,
         .localSet ResidentString.publicLengthFunction.locals[2]!.1,
         .i32Const .uint32 0, .localGet ResidentString.publicLengthFunction.locals[1]!.1,
         .i32Store .uint32 0,
         .localGet ResidentString.publicLengthFunction.locals[2]!.1, .ret] := rfl
    have hP0 : FirTalos.findFVar? (ResidentString.publicLengthFunction.params.toList ++ ResidentString.publicLengthFunction.locals.toList) ResidentString.publicLengthFunction.params[0]!.1 = some 0 := by decide
    have hL0 : FirTalos.findFVar? (ResidentString.publicLengthFunction.params.toList ++ ResidentString.publicLengthFunction.locals.toList) ResidentString.publicLengthFunction.locals[0]!.1 = some 1 := by decide
    have hL1 : FirTalos.findFVar? (ResidentString.publicLengthFunction.params.toList ++ ResidentString.publicLengthFunction.locals.toList) ResidentString.publicLengthFunction.locals[1]!.1 = some 2 := by decide
    have hL2 : FirTalos.findFVar? (ResidentString.publicLengthFunction.params.toList ++ ResidentString.publicLengthFunction.locals.toList) ResidentString.publicLengthFunction.locals[2]!.1 = some 3 := by decide
    rw [hBodyRaw]
    simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL0, hL1, hL2, hIntIdx,
      Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams1 : adapted.params.length = 1 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams1, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_one, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hIntRuns [])
  rintro b' _ ⟨hBEq, rfl⟩; rw [hBEq]
  exact wp_retypeRaw_ret
    (locals := ⟨[.i32 (UInt32.ofNat addr.value)], [.i32 0, .i32 0, .i32 0], []⟩)
    (rawIdx := 1) (savedIdx := 2) (resIdx := 3)
    (val := res) (rest := functionTerminal sm actual)
    hPages (by simp) (by simp) (by simp) (by decide) (by decide)
    (by simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams1, hResults1])

/-- Callees required by `String.length` (`ResidentString.publicLengthFunction`). -/
def stringLengthDeps : List Fir.Wasm.Function := [
  ResidentString.lengthFunction,
  ResidentString.countLeadingFunction,
  ResidentString.makeNatural32Function,
  ResidentNumeric.makeNaturalFunction,
  ResidentString.expectedAllocationFunction,
  ResidentString.validateFunction,
  ResidentString.byteLengthFunction]

/-- **Binary `ScalarHelperOperation` for `String.length` (`.tagged`-returning):**
Counts UTF-8 leading bytes `(b &&& 192) != 128` (= `s.length`), takes the immediate
non-allocating branch of `makeNatural`, and restores scratch word 0 identically. -/
theorem stringLength_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (hDeclTy : ((mod.program.findDecl? ``String.length).map (·.type)).bind ImpureType.ofExpr? =
      some .tagged)
    (kept : Kept art.linked.functions stringLengthDeps)
    (hExt : OrdinaryExternalImport hosted l ``String.length) :
    ScalarHelperOperation art hosted
      (canonicalLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``String.length l ResidentString.publicLengthFunction := by
  intro rows decoded hosts d _ resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g hStart R ends store V view full z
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
    name := ``String.length
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hOrd : op.isPanicCore = false := hExt.2 srcImp types srcAt key hTypes
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  have hImpResLen : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, hResEq]; rfl
  have hIntIn : containsDeclCall (ResidentString.externalName `String.Internal.length)
      ResidentString.publicLengthFunction.body = true := by
    change containsDeclCall (ResidentString.externalName `String.Internal.length)
      [.localGet ResidentString.publicLengthFunction.params[0]!.1,
       .call (.declaration (ResidentString.externalName `String.Internal.length)),
       .localSet ResidentString.publicLengthFunction.locals[0]!.1,
       .i32Const .uint32 0, .i32Load .uint32 0,
       .localSet ResidentString.publicLengthFunction.locals[1]!.1,
       .i32Const .uint32 0, .localGet ResidentString.publicLengthFunction.locals[0]!.1,
       .i32Store .tobject 0, .i32Const .uint32 0, .i32Load .tagged 0,
       .localSet ResidentString.publicLengthFunction.locals[2]!.1,
       .i32Const .uint32 0, .localGet ResidentString.publicLengthFunction.locals[1]!.1,
       .i32Store .uint32 0, .localGet ResidentString.publicLengthFunction.locals[2]!.1, .ret] = true
    simp [containsDeclCall, containsDeclCallOne]
  obtain ⟨intLenIdx, hIntLenIdx⟩ := callIndex_of_same_contains (callee := ResidentString.externalName `String.Internal.length) same hAdapt hIntIn
  obtain ⟨acInt, adInt, sameInt, hAdaptInt, hFuncInt⟩ :=
    kept_func_at (f := ResidentString.lengthFunction) d kept (by simp [stringLengthDeps]) hIntLenIdx
  obtain ⟨valIdx, hValIdx⟩ := callIndex_of_same_contains (callee := ResidentString.validateName) sameInt hAdaptInt (by decide)
  obtain ⟨lenIdx, hLenIdx⟩ := callIndex_of_same_contains (callee := ResidentString.byteLengthName) sameInt hAdaptInt (by decide)
  obtain ⟨cntIdx, hCntIdx⟩ := callIndex_of_same_contains (callee := ResidentString.countLeadingName) sameInt hAdaptInt (by decide)
  obtain ⟨mk32Idx, hMk32Idx⟩ := callIndex_of_same_contains (callee := ResidentString.makeNatural32Name) sameInt hAdaptInt (by decide)
  obtain ⟨acVal, adVal, sameVal, hAdaptVal, hFuncVal⟩ :=
    kept_func_at (f := ResidentString.validateFunction) d kept (by simp [stringLengthDeps]) hValIdx
  obtain ⟨acLen, adLen, sameLen, hAdaptLen, hFuncLen⟩ :=
    kept_func_at (f := ResidentString.byteLengthFunction) d kept (by simp [stringLengthDeps]) hLenIdx
  obtain ⟨acCnt, adCnt, sameCnt, hAdaptCnt, hFuncCnt⟩ :=
    kept_func_at (f := ResidentString.countLeadingFunction) d kept (by simp [stringLengthDeps]) hCntIdx
  obtain ⟨acMk32, adMk32, sameMk32, hAdaptMk32, hFuncMk32⟩ :=
    kept_func_at (f := ResidentString.makeNatural32Function) d kept (by simp [stringLengthDeps]) hMk32Idx
  obtain ⟨expIdx, hExpIdx⟩ := callIndex_of_same_contains (callee := ResidentString.expectedAllocationName) sameVal hAdaptVal (by decide)
  obtain ⟨acExp, adExp, sameExp, hAdaptExp, hFuncExp⟩ :=
    kept_func_at (f := ResidentString.expectedAllocationFunction) d kept (by simp [stringLengthDeps]) hExpIdx
  obtain ⟨mkIdx, hMkIdx⟩ := callIndex_of_same_contains (callee := ResidentNumeric.makeNaturalName) sameMk32 hAdaptMk32 (by decide)
  obtain ⟨acMk, adMk, sameMk, hAdaptMk, hFuncMk⟩ :=
    kept_func_at (f := ResidentNumeric.makeNaturalFunction) d kept (by simp [stringLengthDeps]) hMkIdx
  refine operation_helper hClosed hEmitted hFunc impAt hHostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    refine .inl ?_
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, hResTy, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hOrd ran
    have hLive := canonicalLive_of_return (store.pinned rel) hOrd hDec ran
    have hScalar : scalarExternalTarget mod ``String.length
        (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev := by
      dsimp only [op] at hTgt
      rw [canonicalLiveTarget, ite_eq_left hLive] at hTgt
      exact hTgt
    obtain ⟨_, dDecl, cArgs, cRes, hFindD, _, _, hContentsAt, hTbl, _, hHasTy, hAns⟩ :=
      scalarExternalTarget_ok_decomp hScalar
    obtain ⟨q, hSpec, am, hQName, hWf, hLiveArgs, hMemRel, hCanon, hVals⟩ := hLive
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases hFindD.symm.trans hFindWf
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
    rw [← hParamsWf] at hContentsAt
    rw [hSameArgs.1] at hContentsAt
    change (fn1 String.length) cArgs = some cRes at hTbl
    match cArgs with
    | [] | _ :: _ :: _ => cases hTbl
    | [c0] =>
        unfold fn1 fn1? at hTbl
        cases hR0 : (Leaf.read c0 : Option String) with
        | none => simp [hR0] at hTbl
        | some str =>
            simp only [hR0, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTbl
            have hC0 : c0 = .leaf (.string str) := by
              cases c0 with
              | leaf o => cases o <;> simp [Leaf.read] at hR0; subst hR0; rfl
              | _ => simp [Leaf.read] at hR0
            subst hC0
            have hDTy : ImpureType.ofExpr? dDecl.type = some .tagged := by
              simpa [hFindD] using hDeclTy
            have hSmall : str.length ≤ maxImmediatePayload := by
              by_contra hBig
              have hCRes : cRes = .leaf (.natural str.length) := by
                rw [← hTbl]; exact dite_eq_right hBig
              rw [hCRes, hDTy] at hHasTy
              simp only [Option.any_some, hasType, build, Spec.alloc,
                Spec.Value.matchesType] at hHasTy
              cases hHasTy
            have hSmallT : str.length ≤ WordSize.bits32.maxTaggedPayload := hSmall
            have hCRes : cRes = .tagged str.length hSmallT := by
              rw [← hTbl]; exact dite_eq_left hSmallT
            rw [hCRes] at hAns
            simp only [answer, TargetReply.ok.injEq] at hAns
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hAns
            obtain ⟨v0, hQList, hContent0⟩ := list_mapM_eq_singleton
              (by simpa [contents] using hContentsAt)
            have hQArr : q.args = #[v0] := Array.toList_inj.mp (by simpa using hQList)
            have hLanesLen : lanes.length = 1 := by
              have h := hVals.1; rw [hQArr] at h; simpa using h
            obtain ⟨l0, rfl⟩ : ∃ l0, lanes = [l0] := by
              match lanes with
              | [l0] => exact ⟨l0, rfl⟩
              | [] | _ :: _ :: _ => simp at hLanesLen
            obtain ⟨k0, a0, _, hArgsEq, hDec0⟩ := decodePhysicalLanes_singleton hDec
            subst hArgsEq
            have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) v0 := by
              have h := hVals.2 0 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
            have hAlive0 : LiveValue hSpec v0 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
            obtain ⟨t, hMemT, hMirr⟩ := store.mirror rel
            have hHeapT := hMirr.heapRel hMemRel.1 hMemRel.2.blocks
            have hCanonT := canonicalFrom_mirrors hMirr hMemRel.1 hMemRel.2.blocks hCanon
            have hFin : heapBase ≤ linkedReportFinish art.linked := by
              show heapBase ≤ linkedReportFinish art.linked; rw [hStart.finish]; decide
            obtain ⟨addr, loc, cell, hdr, rfl, _, map, _, atC, liveC, objC, readT, extT, rcC, objRel⟩ :=
              string_from_liveCall_arg hHeapT hAlive0 hVal0 hContent0
            have hGeBase : heapBase ≤ addr.value := by
              obtain ⟨a', m', _, hdrS, readS, _, _, _⟩ := hMemRel.1.live loc cell atC liveC
              cases map.symm.trans m'; have := hMirr.above readS; omega
            have hA0 : a0 = .i32 (UInt32.ofNat addr.value) := decodePhysicalLane_word32 hDec0
            subst hA0
            have hExpRuns : ∀ (n : UInt32) st, n.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size →
                TerminatesWith {} (translated art.linked rows) expIdx b (.i32 n :: st)
                  (fun final values => final = b ∧
                    values = .i32 (UInt32.ofNat (align8 (headerBytes + n.toNat))) :: st) :=
              fun n st hNW => expectedAllocation_runs sameExp hAdaptExp
                (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncExp) hNW
            have hValRuns : ∀ st, TerminatesWith {} (translated art.linked rows) valIdx b
                (.i32 (UInt32.ofNat addr.value) :: st)
                (fun final values => final = b ∧ values = st) :=
              fun st => stringValidate_runs hMemT hCanonT hGeBase atC liveC objC map readT
                rcC objRel sameVal hAdaptVal hExpIdx hExpRuns
                (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
            have hLenRuns : ∀ st, TerminatesWith {} (translated art.linked rows) lenIdx b
                (.i32 (UInt32.ofNat addr.value) :: st)
                (fun final values => final = b ∧ values = .i32 hdr.aux1 :: st) :=
              fun st => stringByteLength_runs hMemT sameLen hAdaptLen
                (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) readT
            simp only [ObjectRel, objC] at objRel
            have hAux1 : hdr.aux1.toNat = (stringUtf8Bytes str).length := objRel.2.2.1
            have hCur := hHeapT.frontier.cursorInBounds
            have hSzLe := hMemT.size_le
            have hNoWrap : addr.value + headerBytes + (stringUtf8Bytes str).length ≤ UInt32.size := by
              have := objRel.2.2.2.2.2.1; omega
            have hLenLt : (stringUtf8Bytes str).length < UInt32.size := by
              have : headerBytes = 32 := rfl; omega
            have hAddrPlusHdr : UInt32.ofNat headerBytes + UInt32.ofNat addr.value =
                UInt32.ofNat (addr.value + headerBytes) := by
              rw [← UInt32.ofNat_add, Nat.add_comm]
            have hAux1Eq : hdr.aux1 = UInt32.ofNat (stringUtf8Bytes str).length := by
              apply UInt32.toNat_inj.mp
              rw [hAux1, UInt32.toNat_ofNat_of_lt' hLenLt]
            have hCharLenLt : str.length < UInt32.size := by
              have hMax : maxImmediatePayload = 2147483647 := rfl
              unfold UInt32.size; omega
            have hCntRuns : ∀ st, TerminatesWith {} (translated art.linked rows) cntIdx b
                (.i32 hdr.aux1 :: .i32 (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) :: st)
                (fun final values => final = b ∧ values = .i32 (UInt32.ofNat str.length) :: st) := by
              intro st
              rw [hAux1Eq, hAddrPlusHdr]
              have hC := stringCountLeading_runs (tail := st) hMemT sameCnt hAdaptCnt
                (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncCnt) hLenLt hNoWrap objRel.2.2.2.2.2.2
              simpa only [utf8_countLeading_eq_length] using hC
            have hCharVal : (UInt32.ofNat str.length).toNat = str.length :=
              UInt32.toNat_ofNat_of_lt' hCharLenLt
            have hPages := zero_lt_pages_of_readLiveHeader hMemT readT
            have hMkRuns : ∀ st, TerminatesWith {} (translated art.linked rows) mkIdx b
                (.i32 0 :: .i32 (UInt32.ofNat str.length) :: st)
                (fun final values => final = b ∧
                  values = .i32 (UInt32.ofNat (2 * (UInt32.ofNat str.length).toNat + 1)) :: st) :=
              fun st => makeNaturalImmediate_of_same sameMk hAdaptMk
                (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncMk) (by rw [hCharVal]; exact hSmall)
            have hMk32Runs : ∀ st, TerminatesWith {} (translated art.linked rows) mk32Idx b
                (.i32 (UInt32.ofNat str.length) :: st)
                (fun final values => final = b ∧
                  values = .i32 (UInt32.ofNat (2 * (UInt32.ofNat str.length).toNat + 1)) :: st) :=
              fun st => stringMakeNatural32_immediate_runs hPages sameMk32 hAdaptMk32 hMkIdx hMkRuns
                (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncMk32)
            have hIntRuns : ∀ st, TerminatesWith {} (translated art.linked rows) intLenIdx b
                (.i32 (UInt32.ofNat addr.value) :: st)
                (fun final values => final = b ∧
                  values = .i32 (UInt32.ofNat (2 * (UInt32.ofNat str.length).toNat + 1)) :: st) :=
              fun st => stringInternalLength_runs sameInt hAdaptInt hValIdx hLenIdx hCntIdx hMk32Idx
                hValRuns hLenRuns hCntRuns hMk32Runs
                (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncInt)
            have hRuns := stringLength_runs (tail := tail) hPages same hAdapt hIntLenIdx hIntRuns
              (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
            have hPostRel : R a' b := by
              rw [hA']
              refine store.response rel rfl rfl ?_
              refine canonicalLive_observe_none ?_
              exact hostedServices_observe_scalar_none hOrd hScalar
            refine terminatesWith_mono hRuns ?_
            rintro final values ⟨rfl, rfl⟩
            refine ⟨?_, hPostRel⟩
            simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero, List.cons_append,
              List.nil_append, ConcreteValue.toLaneValue, physicalOfLane, Word32.encodeImmediate,
              hCharVal, Nat.mul_comm 2 str.length]
  · intro a a' b args tail msg rel trapped ended
    have hNoEx := canonicalLiveTarget_noExhaust (mod := mod)
      (tables := ClosureTables.ofModule hosted.symbolic)
      (scalarExternalTarget_noExhaust_of_nonLeaf (mod := mod) (name := ``String.length)
        (scalarTable_tagged_nonLeaf hDeclTy))
    exact absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) hOrd hNoEx trapped)

/-! ## Section 3C: `String.getUTF8Byte` and `String.decodeChar` -/

/-! ### Pure Lean bridges for UTF-8 byte indexing and `ByteArray.utf8DecodeChar?` -/

private theorem string_toByteArray_toList (s : String) :
    s.toByteArray.data.toList = stringUtf8Bytes s := rfl

private theorem string_toByteArray_size (s : String) :
    s.toByteArray.size = (stringUtf8Bytes s).length := by
  have h := congrArg List.length (string_toByteArray_toList s)
  rw [← h]
  rfl

private theorem string_toByteArray_getElem (s : String) {i : Nat} (hi : i < s.toByteArray.size) :
    s.toByteArray[i] = (stringUtf8Bytes s)[i]'(by rw [← string_toByteArray_size]; exact hi) := by
  have hList := string_toByteArray_toList s
  change s.toByteArray.data[i] = _
  simp only [← hList, Array.getElem_toList]

/-- Six repeated doublings on `UInt32` (`scaleDecodedCodePointBy64`). -/
def scale64 (x : UInt32) : UInt32 :=
  let x1 := x + x
  let x2 := x1 + x1
  let x3 := x2 + x2
  let x4 := x3 + x3
  let x5 := x4 + x4
  x5 + x5

private theorem nat_shiftLeft_six_or_eq_add {a c : Nat} (hc : c < 64) :
    (a <<< 6) ||| c = a * 64 + c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < 6
  · have hNotGe : ¬ (6 ≤ i) := by omega
    simp only [decide_eq_false hNotGe, Bool.false_and, Bool.false_or]
    have hPow : 2 ^ i ∣ 64 := by
      have hSub : 64 = 2 ^ i * 2 ^ (6 - i) := by
        rw [← Nat.pow_add, show i + (6 - i) = 6 by omega]
      exact ⟨2 ^ (6 - i), hSub⟩
    obtain ⟨q, hq⟩ := hPow
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hMul : a * 64 + c = c + 2 ^ i * (a * q) := by
      rw [hq]; ring
    rw [hMul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have hEven : (c / 2 ^ i + a * q) % 2 = c / 2 ^ i % 2 := by
      have h2q : 2 ∣ q := by
        have hSub : 2 ^ i * 2 ^ (6 - i) = 64 := by
          rw [← Nat.pow_add, show i + (6 - i) = 6 by omega]
        have hEqQ : 2 ^ (6 - i) = q :=
          Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) (hSub.trans hq)
        rw [← hEqQ]
        exact ⟨2 ^ (6 - i - 1), by
          have hS : 6 - i = (6 - i - 1) + 1 := by omega
          conv_lhs => rw [hS]
          rw [Nat.pow_succ, Nat.mul_comm]⟩
      obtain ⟨k, rfl⟩ := h2q
      have : a * (2 * k) = 2 * (a * k) := by ring
      rw [this]; omega
    simp [hEven]
  · have hGe : 6 ≤ i := by omega
    have hCLt : c < 2 ^ i := by
      have h64Le : 64 ≤ 2 ^ i := by
        calc 64 = 2 ^ 6 := rfl
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hGe
      omega
    have hCTest : c.testBit i = false := Nat.testBit_lt_two_pow hCLt
    simp only [decide_eq_true hGe, Bool.true_and, hCTest, Bool.or_false]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hPowEq : 2 ^ i = 64 * 2 ^ (i - 6) := by
      rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add, show 6 + (i - 6) = i by omega]
    rw [hPowEq, ← Nat.div_div_eq_div_mul, Nat.mul_comm a 64,
      Nat.mul_add_div (by omega : 0 < 64), Nat.div_eq_of_lt hc, Nat.add_zero]

private theorem scale64_toNat {x : UInt32} (hx : x.toNat < 2 ^ 26) :
    (scale64 x).toNat = x.toNat * 64 := by
  unfold scale64
  simp only [UInt32.toNat_add]
  have h1 : x.toNat + x.toNat < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h1]
  have h2 : x.toNat + x.toNat + (x.toNat + x.toNat) < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h2]
  have h3 : (x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat)) < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h3]
  have h4 : ((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat))) +
      ((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat))) < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h4]
  have h5 : (((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat))) +
      ((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat)))) +
      (((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat))) +
      ((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat)))) < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h5]
  have h6 : ((((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat))) +
      ((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat)))) +
      (((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat))) +
      ((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat))))) +
      ((((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat))) +
      ((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat)))) +
      (((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat))) +
      ((x.toNat + x.toNat + (x.toNat + x.toNat)) +
      (x.toNat + x.toNat + (x.toNat + x.toNat))))) < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h6]; omega

private theorem uint8_and_toUInt32 (b m : UInt8) :
    (b &&& m).toUInt32 = (b.toUInt32 &&& m.toUInt32) := by
  apply UInt32.toNat_inj.mp
  simp only [UInt8.toNat_toUInt32, UInt8.toNat_and, UInt32.toNat_and]

private theorem scale64_add_cont {x : UInt32} (hx : x.toNat < 2 ^ 26) (b : UInt8) :
    scale64 x + (b.toUInt32 &&& (63 : UInt32)) = (x <<< 6) ||| (b &&& 63).toUInt32 := by
  have hMaskLt : (b &&& 63).toNat < 64 := by
    rw [UInt8.toNat_and, show (63 : UInt8).toNat = 63 from rfl]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have hB : (b.toUInt32 &&& (63 : UInt32)) = (b &&& 63).toUInt32 := (uint8_and_toUInt32 b 63).symm
  rw [hB]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, scale64_toNat hx, UInt8.toNat_toUInt32,
    Nat.mod_eq_of_lt (by omega : x.toNat * 64 + (b &&& 63).toNat < 2 ^ 32),
    UInt32.toNat_or, UInt32.toNat_shiftLeft, show (6 : UInt32).toNat % 32 = 6 by decide,
    UInt8.toNat_toUInt32,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : x.toNat <<< 6 < 2 ^ 32)]
  exact (nat_shiftLeft_six_or_eq_add hMaskLt).symm

private theorem scale64_add_cont_toNat {x : UInt32} (hx : x.toNat < 2 ^ 26) (b : UInt8) :
    (scale64 x + (b.toUInt32 &&& (63 : UInt32))).toNat = x.toNat * 64 + (b &&& 63).toNat := by
  have hMaskLt : (b &&& 63).toNat < 64 := by
    rw [UInt8.toNat_and, show (63 : UInt8).toNat = 63 from rfl]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  rw [show (b.toUInt32 &&& (63 : UInt32)) = (b &&& 63).toUInt32 from (uint8_and_toUInt32 b 63).symm,
    UInt32.toNat_add, scale64_toNat hx, UInt8.toNat_toUInt32,
    Nat.mod_eq_of_lt (by omega : x.toNat * 64 + (b &&& 63).toNat < 2 ^ 32)]

private theorem uint32_shl6_shl6 {x : UInt32} (hx : x.toNat < 2 ^ 20) :
    (x <<< 6) <<< 6 = x <<< 12 := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_shiftLeft, show (6 : UInt32).toNat % 32 = 6 by decide,
    show (12 : UInt32).toNat % 32 = 12 by decide, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem uint32_shl12_shl6 {x : UInt32} (hx : x.toNat < 2 ^ 14) :
    (x <<< 12) <<< 6 = x <<< 18 := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_shiftLeft, show (6 : UInt32).toNat % 32 = 6 by decide,
    show (12 : UInt32).toNat % 32 = 12 by decide, show (18 : UInt32).toNat % 32 = 18 by decide,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem uint32_or_shl6 (a b : UInt32) :
    (a ||| b) <<< 6 = (a <<< 6) ||| (b <<< 6) := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt32.toNat_shiftLeft, UInt32.toNat_or, show (6 : UInt32).toNat % 32 = 6 by decide]
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 32
  · simp only [decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft]
    by_cases h6 : 6 ≤ i
    · simp only [decide_eq_true h6, Bool.true_and, Nat.testBit_or]
    · simp [decide_eq_false h6]
  · simp [decide_eq_false hi]

private theorem assemble2_eq_scale64 (b0 b1 : UInt8) :
    scale64 (b0.toUInt32 &&& (31 : UInt32)) + (b1.toUInt32 &&& (63 : UInt32)) =
      ByteArray.utf8DecodeChar?.assemble₂Unchecked b0 b1 := by
  have h0 : (b0.toUInt32 &&& (31 : UInt32)) = (b0 &&& 31).toUInt32 := (uint8_and_toUInt32 b0 31).symm
  have h0Lt : (b0 &&& 31).toUInt32.toNat < 2 ^ 26 := by
    rw [UInt8.toNat_toUInt32, UInt8.toNat_and, show (31 : UInt8).toNat = 31 from rfl]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  rw [h0, scale64_add_cont h0Lt b1]
  rfl

private theorem assemble3_eq_scale64 (b0 b1 b2 : UInt8) :
    scale64 (scale64 (b0.toUInt32 &&& (15 : UInt32)) + (b1.toUInt32 &&& (63 : UInt32))) +
      (b2.toUInt32 &&& (63 : UInt32)) =
      ByteArray.utf8DecodeChar?.assemble₃Unchecked b0 b1 b2 := by
  have h0 : (b0.toUInt32 &&& (15 : UInt32)) = (b0 &&& 15).toUInt32 := (uint8_and_toUInt32 b0 15).symm
  have h0Lt : (b0 &&& 15).toUInt32.toNat < 2 ^ 20 := by
    rw [UInt8.toNat_toUInt32, UInt8.toNat_and, show (15 : UInt8).toNat = 15 from rfl]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have h1Lt : (scale64 (b0 &&& 15).toUInt32 + (b1.toUInt32 &&& (63 : UInt32))).toNat < 2 ^ 26 := by
    rw [scale64_add_cont_toNat (by omega) b1]
    have hMask : (b1 &&& 63).toNat < 64 := by
      rw [UInt8.toNat_and, show (63 : UInt8).toNat = 63 from rfl]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    omega
  rw [h0, scale64_add_cont h1Lt b2, scale64_add_cont (by omega) b1,
    uint32_or_shl6, uint32_shl6_shl6 h0Lt]
  rfl

private theorem assemble4_eq_scale64 (b0 b1 b2 b3 : UInt8) :
    scale64 (scale64 (scale64 (b0.toUInt32 &&& (7 : UInt32)) + (b1.toUInt32 &&& (63 : UInt32))) +
      (b2.toUInt32 &&& (63 : UInt32))) + (b3.toUInt32 &&& (63 : UInt32)) =
      ByteArray.utf8DecodeChar?.assemble₄Unchecked b0 b1 b2 b3 := by
  have h0 : (b0.toUInt32 &&& (7 : UInt32)) = (b0 &&& 7).toUInt32 := (uint8_and_toUInt32 b0 7).symm
  have h0Lt : (b0 &&& 7).toUInt32.toNat < 2 ^ 14 := by
    rw [UInt8.toNat_toUInt32, UInt8.toNat_and, show (7 : UInt8).toNat = 7 from rfl]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have hMask1 : (b1 &&& 63).toNat < 64 := by
    rw [UInt8.toNat_and, show (63 : UInt8).toNat = 63 from rfl]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have hMask2 : (b2 &&& 63).toNat < 64 := by
    rw [UInt8.toNat_and, show (63 : UInt8).toNat = 63 from rfl]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have h1Lt : (scale64 (b0 &&& 7).toUInt32 + (b1.toUInt32 &&& (63 : UInt32))).toNat < 2 ^ 20 := by
    rw [scale64_add_cont_toNat (by omega) b1]; omega
  have h2Lt : (scale64 (scale64 (b0 &&& 7).toUInt32 + (b1.toUInt32 &&& (63 : UInt32))) +
      (b2.toUInt32 &&& (63 : UInt32))).toNat < 2 ^ 26 := by
    rw [scale64_add_cont_toNat (by omega) b2]; omega
  rw [h0, scale64_add_cont h2Lt b3, scale64_add_cont (by omega) b2, scale64_add_cont (by omega) b1,
    uint32_or_shl6, uint32_or_shl6, uint32_or_shl6,
    uint32_shl6_shl6 (x := (b0 &&& 7).toUInt32) (by omega),
    uint32_shl12_shl6 h0Lt,
    uint32_shl6_shl6 (x := (b1 &&& 63).toUInt32) (by rw [UInt8.toNat_toUInt32]; omega)]
  rfl

private theorem parseFirstByte_done_width (b : UInt8)
    (h : ByteArray.utf8DecodeChar?.parseFirstByte b = .done) :
    utf8LeadingWidth b.toUInt32 = 1 := by
  have hAll : ∀ (hi lo : Fin 16),
      (match ByteArray.utf8DecodeChar?.parseFirstByte (UInt8.ofNat (16 * hi.val + lo.val)) with
       | .done => utf8LeadingWidth (UInt8.ofNat (16 * hi.val + lo.val)).toUInt32 == 1
       | _ => true) = true := by decide
  have hApp := hAll ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩ ⟨b.toNat % 16, Nat.mod_lt _ (by decide)⟩
  have hEq : UInt8.ofNat (16 * (b.toNat / 16) + b.toNat % 16) = b := by
    rw [show 16 * (b.toNat / 16) + b.toNat % 16 = b.toNat by omega]; exact UInt8.ofNat_toNat
  dsimp only at hApp
  rw [hEq, h] at hApp
  exact beq_iff_eq.mp hApp

private theorem parseFirstByte_oneMore_width (b : UInt8)
    (h : ByteArray.utf8DecodeChar?.parseFirstByte b = .oneMore) :
    utf8LeadingWidth b.toUInt32 = 2 := by
  have hAll : ∀ (hi lo : Fin 16),
      (match ByteArray.utf8DecodeChar?.parseFirstByte (UInt8.ofNat (16 * hi.val + lo.val)) with
       | .oneMore => utf8LeadingWidth (UInt8.ofNat (16 * hi.val + lo.val)).toUInt32 == 2
       | _ => true) = true := by decide
  have hApp := hAll ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩ ⟨b.toNat % 16, Nat.mod_lt _ (by decide)⟩
  have hEq : UInt8.ofNat (16 * (b.toNat / 16) + b.toNat % 16) = b := by
    rw [show 16 * (b.toNat / 16) + b.toNat % 16 = b.toNat by omega]; exact UInt8.ofNat_toNat
  dsimp only at hApp
  rw [hEq, h] at hApp
  exact beq_iff_eq.mp hApp

private theorem parseFirstByte_twoMore_width (b : UInt8)
    (h : ByteArray.utf8DecodeChar?.parseFirstByte b = .twoMore) :
    utf8LeadingWidth b.toUInt32 = 3 := by
  have hAll : ∀ (hi lo : Fin 16),
      (match ByteArray.utf8DecodeChar?.parseFirstByte (UInt8.ofNat (16 * hi.val + lo.val)) with
       | .twoMore => utf8LeadingWidth (UInt8.ofNat (16 * hi.val + lo.val)).toUInt32 == 3
       | _ => true) = true := by decide
  have hApp := hAll ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩ ⟨b.toNat % 16, Nat.mod_lt _ (by decide)⟩
  have hEq : UInt8.ofNat (16 * (b.toNat / 16) + b.toNat % 16) = b := by
    rw [show 16 * (b.toNat / 16) + b.toNat % 16 = b.toNat by omega]; exact UInt8.ofNat_toNat
  dsimp only at hApp
  rw [hEq, h] at hApp
  exact beq_iff_eq.mp hApp

private theorem parseFirstByte_threeMore_width (b : UInt8)
    (h : ByteArray.utf8DecodeChar?.parseFirstByte b = .threeMore) :
    utf8LeadingWidth b.toUInt32 = 4 := by
  have hAll : ∀ (hi lo : Fin 16),
      (match ByteArray.utf8DecodeChar?.parseFirstByte (UInt8.ofNat (16 * hi.val + lo.val)) with
       | .threeMore => utf8LeadingWidth (UInt8.ofNat (16 * hi.val + lo.val)).toUInt32 == 4
       | _ => true) = true := by decide
  have hApp := hAll ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩ ⟨b.toNat % 16, Nat.mod_lt _ (by decide)⟩
  have hEq : UInt8.ofNat (16 * (b.toNat / 16) + b.toNat % 16) = b := by
    rw [show 16 * (b.toNat / 16) + b.toNat % 16 = b.toNat by omega]; exact UInt8.ofNat_toNat
  dsimp only at hApp
  rw [hEq, h] at hApp
  exact beq_iff_eq.mp hApp

/-! ### `String.getUTF8Byte` (`ResidentString.getUTF8ByteFunction`) -/

/-- `ResidentString.getUTF8ByteFunction` returns the `i`-th UTF-8 byte of `str`
without modifying memory (handling both immediate and 1-limb heap `Nat` positions). -/
theorem stringGetUTF8Byte_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx valIdx natValIdx natLowIdx natHighIdx lenIdx : Nat}
    {s : MemoryState} {b : Store Unit}
    {strAddr : Word32} {strHdr : Header} {str : String}
    {posWord : UInt32} {erasedVal : Wasm.Value} {idx : Nat} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel s b.mem)
    (hPages : 0 < b.mem.pages)
    (same : Same ResidentString.getUTF8ByteFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hValIdx : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hNatValIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.validateNaturalName) = some natValIdx)
    (hNatLowIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some natLowIdx)
    (hNatHighIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some natHighIdx)
    (hLenIdx : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hValRuns : ∀ st, TerminatesWith {} nMod valIdx b (.i32 (UInt32.ofNat strAddr.value) :: st)
      (fun final values => final = b ∧ values = st))
    (hNatValRuns : ∀ st, TerminatesWith {} nMod natValIdx b (.i32 posWord :: st)
      (fun final values => final = b ∧ values = st))
    (hNatLowRuns : ∀ st, TerminatesWith {} nMod natLowIdx b (.i32 posWord :: st)
      (fun final values => final = b ∧ values = .i32 (UInt32.ofNat idx) :: st))
    (hNatHighRuns : ∀ st, TerminatesWith {} nMod natHighIdx b (.i32 posWord :: st)
      (fun final values => final = b ∧ values = .i32 0 :: st))
    (hLenRuns : ∀ st, TerminatesWith {} nMod lenIdx b (.i32 (UInt32.ofNat strAddr.value) :: st)
      (fun final values => final = b ∧ values = .i32 strHdr.aux1 :: st))
    (hAux1 : strHdr.aux1.toNat = (stringUtf8Bytes str).length)
    (hNoWrap : strAddr.value + headerBytes + (stringUtf8Bytes str).length ≤ UInt32.size)
    (hIdxLt : idx < (stringUtf8Bytes str).length)
    (hBytes : BytesRel s (strAddr.value + headerBytes) (stringUtf8Bytes str))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b
      (erasedVal :: .i32 posWord :: .i32 (UInt32.ofNat strAddr.value) :: tail)
      (fun final values => final = b ∧
        values = .i32 ((stringUtf8Bytes str)[idx]'hIdxLt).toUInt32 :: tail) := by
  have hBodySpec : FirTalos.instructions sm ResidentString.getUTF8ByteFunction []
      ResidentString.getUTF8ByteFunction.body =
      .ok [.localGet 0, .call valIdx,
           .localGet 1, .call natValIdx,
           .localGet 1, .call natLowIdx, .localSet 4,
           .localGet 1, .call natHighIdx, .localSet 5,
           .localGet 5, .eqz, .const 0, .eq, .iff 0 0 [.unreachable] [],
           .localGet 0, .call lenIdx, .localSet 3,
           .localGet 4, .localGet 3, .ltU, .const 0, .eq, .iff 0 0 [.unreachable] [],
           .localGet 0, .localGet 4, .add, .load8U (UInt32.ofNat headerBytes),
           .localSet 6, .const 0, .load32 0, .localSet 7,
           .const 0, .localGet 6, .store32 0,
           .const 0, .load32 0, .localSet 8,
           .const 0, .localGet 7, .store32 0,
           .localGet 8, .ret] := by
    have hBodyRaw : ResidentString.getUTF8ByteFunction.body =
        [.localGet ResidentString.getUTF8ByteFunction.params[0]!.1,
         .call (.declaration ResidentString.validateName),
         .localGet ResidentString.getUTF8ByteFunction.params[1]!.1,
         .call (.declaration ResidentNumeric.validateNaturalName),
         .localGet ResidentString.getUTF8ByteFunction.params[1]!.1,
         .call (.declaration ResidentNumeric.naturalLowName),
         .localSet ResidentString.getUTF8ByteFunction.locals[1]!.1,
         .localGet ResidentString.getUTF8ByteFunction.params[1]!.1,
         .call (.declaration ResidentNumeric.naturalHighName),
         .localSet ResidentString.getUTF8ByteFunction.locals[2]!.1,
         .localGet ResidentString.getUTF8ByteFunction.locals[2]!.1, .i32Eqz,
         .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
         .localGet ResidentString.getUTF8ByteFunction.params[0]!.1,
         .call (.declaration ResidentString.byteLengthName),
         .localSet ResidentString.getUTF8ByteFunction.locals[0]!.1,
         .localGet ResidentString.getUTF8ByteFunction.locals[1]!.1,
         .localGet ResidentString.getUTF8ByteFunction.locals[0]!.1, .i32LtU,
         .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
         .localGet ResidentString.getUTF8ByteFunction.params[0]!.1,
         .localGet ResidentString.getUTF8ByteFunction.locals[1]!.1, .i32Add,
         .i32Load8U .uint32 (UInt32.ofNat headerBytes),
         .localSet ResidentString.getUTF8ByteFunction.locals[3]!.1,
         .i32Const .uint32 0, .i32Load .uint32 0,
         .localSet ResidentString.getUTF8ByteFunction.locals[4]!.1,
         .i32Const .uint32 0, .localGet ResidentString.getUTF8ByteFunction.locals[3]!.1,
         .i32Store .uint32 0, .i32Const .uint32 0, .i32Load .uint8 0,
         .localSet ResidentString.getUTF8ByteFunction.locals[5]!.1,
         .i32Const .uint32 0, .localGet ResidentString.getUTF8ByteFunction.locals[4]!.1,
         .i32Store .uint32 0, .localGet ResidentString.getUTF8ByteFunction.locals[5]!.1, .ret] := rfl
    have hP0 : FirTalos.findFVar?
        (ResidentString.getUTF8ByteFunction.params.toList ++
          ResidentString.getUTF8ByteFunction.locals.toList)
        ResidentString.getUTF8ByteFunction.params[0]!.1 = some 0 := by decide
    have hP1 : FirTalos.findFVar?
        (ResidentString.getUTF8ByteFunction.params.toList ++
          ResidentString.getUTF8ByteFunction.locals.toList)
        ResidentString.getUTF8ByteFunction.params[1]!.1 = some 1 := by decide
    have hL0 : FirTalos.findFVar?
        (ResidentString.getUTF8ByteFunction.params.toList ++
          ResidentString.getUTF8ByteFunction.locals.toList)
        ResidentString.getUTF8ByteFunction.locals[0]!.1 = some 3 := by decide
    have hL1 : FirTalos.findFVar?
        (ResidentString.getUTF8ByteFunction.params.toList ++
          ResidentString.getUTF8ByteFunction.locals.toList)
        ResidentString.getUTF8ByteFunction.locals[1]!.1 = some 4 := by decide
    have hL2 : FirTalos.findFVar?
        (ResidentString.getUTF8ByteFunction.params.toList ++
          ResidentString.getUTF8ByteFunction.locals.toList)
        ResidentString.getUTF8ByteFunction.locals[2]!.1 = some 5 := by decide
    have hL3 : FirTalos.findFVar?
        (ResidentString.getUTF8ByteFunction.params.toList ++
          ResidentString.getUTF8ByteFunction.locals.toList)
        ResidentString.getUTF8ByteFunction.locals[3]!.1 = some 6 := by decide
    have hL4 : FirTalos.findFVar?
        (ResidentString.getUTF8ByteFunction.params.toList ++
          ResidentString.getUTF8ByteFunction.locals.toList)
        ResidentString.getUTF8ByteFunction.locals[4]!.1 = some 7 := by decide
    have hL5 : FirTalos.findFVar?
        (ResidentString.getUTF8ByteFunction.params.toList ++
          ResidentString.getUTF8ByteFunction.locals.toList)
        ResidentString.getUTF8ByteFunction.locals[5]!.1 = some 8 := by decide
    rw [hBodyRaw]
    have hC1 : FirTalos.instructions sm ResidentString.getUTF8ByteFunction []
        [.localGet ResidentString.getUTF8ByteFunction.params[0]!.1,
         .call (.declaration ResidentString.validateName),
         .localGet ResidentString.getUTF8ByteFunction.params[1]!.1,
         .call (.declaration ResidentNumeric.validateNaturalName),
         .localGet ResidentString.getUTF8ByteFunction.params[1]!.1,
         .call (.declaration ResidentNumeric.naturalLowName),
         .localSet ResidentString.getUTF8ByteFunction.locals[1]!.1,
         .localGet ResidentString.getUTF8ByteFunction.params[1]!.1,
         .call (.declaration ResidentNumeric.naturalHighName),
         .localSet ResidentString.getUTF8ByteFunction.locals[2]!.1,
         .localGet ResidentString.getUTF8ByteFunction.locals[2]!.1, .i32Eqz,
         .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] []] =
        .ok [.localGet 0, .call valIdx, .localGet 1, .call natValIdx,
             .localGet 1, .call natLowIdx, .localSet 4,
             .localGet 1, .call natHighIdx, .localSet 5,
             .localGet 5, .eqz, .const 0, .eq, .iff 0 0 [.unreachable] []] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hP0, hP1, hL1, hL2,
        hValIdx, hNatValIdx, hNatLowIdx, hNatHighIdx, Bind.bind, Except.bind, pure, Except.pure]
    have hC2 : FirTalos.instructions sm ResidentString.getUTF8ByteFunction []
        [.localGet ResidentString.getUTF8ByteFunction.params[0]!.1,
         .call (.declaration ResidentString.byteLengthName),
         .localSet ResidentString.getUTF8ByteFunction.locals[0]!.1,
         .localGet ResidentString.getUTF8ByteFunction.locals[1]!.1,
         .localGet ResidentString.getUTF8ByteFunction.locals[0]!.1, .i32LtU,
         .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
         .localGet ResidentString.getUTF8ByteFunction.params[0]!.1,
         .localGet ResidentString.getUTF8ByteFunction.locals[1]!.1, .i32Add,
         .i32Load8U .uint32 (UInt32.ofNat headerBytes)] =
        .ok [.localGet 0, .call lenIdx, .localSet 3,
             .localGet 4, .localGet 3, .ltU, .const 0, .eq, .iff 0 0 [.unreachable] [],
             .localGet 0, .localGet 4, .add, .load8U (UInt32.ofNat headerBytes)] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hP0, hL0, hL1, hLenIdx,
        Bind.bind, Except.bind, pure, Except.pure]
    have hC3 : FirTalos.instructions sm ResidentString.getUTF8ByteFunction []
        [.localSet ResidentString.getUTF8ByteFunction.locals[3]!.1,
         .i32Const .uint32 0, .i32Load .uint32 0,
         .localSet ResidentString.getUTF8ByteFunction.locals[4]!.1,
         .i32Const .uint32 0, .localGet ResidentString.getUTF8ByteFunction.locals[3]!.1,
         .i32Store .uint32 0, .i32Const .uint32 0, .i32Load .uint8 0,
         .localSet ResidentString.getUTF8ByteFunction.locals[5]!.1,
         .i32Const .uint32 0, .localGet ResidentString.getUTF8ByteFunction.locals[4]!.1,
         .i32Store .uint32 0, .localGet ResidentString.getUTF8ByteFunction.locals[5]!.1, .ret] =
        .ok [.localSet 6, .const 0, .load32 0, .localSet 7,
             .const 0, .localGet 6, .store32 0,
             .const 0, .load32 0, .localSet 8,
             .const 0, .localGet 7, .store32 0,
             .localGet 8, .ret] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hL3, hL4, hL5,
        Bind.bind, Except.bind, pure, Except.pure]
    have hAll := FirTalos.ResidentArrayReads.instructions_append hC1
      (FirTalos.ResidentArrayReads.instructions_append hC2 hC3)
    simpa only [List.cons_append, List.nil_append] using hAll
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams3 : adapted.params.length = 3 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by rw [hLocals]; rfl
  have hIdxLt32 : idx < UInt32.size := by have : headerBytes = 32 := rfl; omega
  have hIdxVal : (UInt32.ofNat idx).toNat = idx := UInt32.toNat_ofNat_of_lt' hIdxLt32
  have hAddrVal : (UInt32.ofNat strAddr.value).toNat = strAddr.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using strAddr.isLt)
  have hLtU : UInt32.ofNat idx < strHdr.aux1 := by
    rw [UInt32.lt_iff_toNat_lt, hIdxVal, hAux1]; exact hIdxLt
  obtain ⟨hInMem, hMemByte⟩ := readByte_mem_eq memRel
    (hBytes idx ((stringUtf8Bytes str)[idx]'hIdxLt) (List.getElem?_eq_getElem hIdxLt))
  have hSum : (UInt32.ofNat idx + UInt32.ofNat strAddr.value).toNat = strAddr.value + idx := by
    rw [UInt32.toNat_add, hIdxVal, hAddrVal,
      Nat.mod_eq_of_lt (by unfold UInt32.size at hNoWrap; omega)]; omega
  have hFull : (UInt32.ofNat idx + UInt32.ofNat strAddr.value + UInt32.ofNat headerBytes).toNat =
      strAddr.value + headerBytes + idx := by
    rw [UInt32.toNat_add, hSum, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide,
      Nat.mod_eq_of_lt (by unfold UInt32.size at hNoWrap; omega)]; omega
  have hNotOob : ¬ (b.mem.pages * 65536 <
      (UInt32.ofNat idx + UInt32.ofNat strAddr.value).toNat + (UInt32.ofNat headerBytes).toNat + 1) := by
    rw [hSum, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
    unfold wasmPageBytes at hInMem; omega
  have hRead8 : b.mem.read8 (UInt32.ofNat idx + UInt32.ofNat strAddr.value + UInt32.ofNat headerBytes) =
      (stringUtf8Bytes str)[idx]'hIdxLt := by
    unfold Wasm.Mem.read8; rw [hFull, hMemByte]
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams3, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, show (0 : Nat) < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hValRuns [])
  rintro b1 _ ⟨hB1, rfl⟩; rw [hB1]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, show (1 : Nat) < 3 by decide, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hNatValRuns [])
  rintro b2 _ ⟨hB2, rfl⟩; rw [hB2]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, show (1 : Nat) < 3 by decide, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hNatLowRuns [])
  rintro b3 _ ⟨hB3, rfl⟩; rw [hB3]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((4 : Nat) < 3) by decide, show (4 : Nat) < 9 by decide, ↓reduceIte,
    show (4 : Nat) - 3 = 1 by decide, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_localGet_cons, Wasm.Locals.get, show (1 : Nat) < 3 by decide,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hNatHighRuns [])
  rintro b4 _ ⟨hB4, rfl⟩; rw [hB4]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((5 : Nat) < 3) by decide, show (5 : Nat) < 9 by decide, ↓reduceIte,
    show (5 : Nat) - 3 = 2 by decide, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_eqz_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    show ¬ ((1 : UInt32) = 0) by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd,
    show (0 : Nat) < 3 by decide, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hLenRuns [])
  rintro b5 _ ⟨hB5, rfl⟩; rw [hB5]
  rw [Wasm.wp_localSet_cons]
  simp only [Wasm.Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd,
    show ¬ ((3 : Nat) < 3) by decide, show (3 : Nat) < 9 by decide, ↓reduceIte,
    Nat.sub_self, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
    show ¬ ((4 : Nat) < 3) by decide, show (4 : Nat) < 9 by decide,
    show (4 : Nat) - 3 = 1 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_ltU_cons, hLtU, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    show ¬ ((1 : UInt32) = 0) by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd,
    show (0 : Nat) < 3 by decide, show ¬ ((4 : Nat) < 3) by decide, show (4 : Nat) < 9 by decide,
    ↓reduceIte, show (4 : Nat) - 3 = 1 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_add_cons, Wasm.wp_load8U_cons]
  rw [ite_eq_right hNotOob, hRead8]
  refine wp_retypeRaw_ret
    (locals := ⟨[.i32 (UInt32.ofNat strAddr.value), .i32 posWord, erasedVal],
                [.i32 strHdr.aux1, .i32 (UInt32.ofNat idx), .i32 0, .i32 0, .i32 0, .i32 0], []⟩)
    (rawIdx := 6) (savedIdx := 7) (resIdx := 8)
    (val := ((stringUtf8Bytes str)[idx]'hIdxLt).toUInt32)
    (rest := functionTerminal sm actual) hPages
    (by simp) (by simp) (by simp) (by decide) (by decide) ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams3, hResults1]

/-- Callees required by `String.getUTF8Byte`. -/
def stringGetUTF8ByteDeps : List Fir.Wasm.Function :=
  [ResidentString.validateFunction, ResidentString.expectedAllocationFunction,
   ResidentString.byteLengthFunction, ResidentNumeric.validateNaturalFunction,
   ResidentNumeric.naturalLowFunction, ResidentNumeric.naturalHighFunction]

private theorem scalarTable_stringGetUTF8Byte_nonLeaf :
    ∀ args c, scalarTable ``String.getUTF8Byte args = some c → ∀ o, c ≠ .leaf o := by
  intro args c hTbl o
  change (fn3? fun (s : String) (p : String.Pos.Raw) (_ : Gone) =>
    if h : p < s.rawEndPos then some (s.getUTF8Byte p h) else none) args = some c at hTbl
  match args with
  | [c0, c1, c2] =>
      unfold fn3? at hTbl
      cases h0 : (Leaf.read c0 : Option String) with
      | none => simp [h0] at hTbl
      | some s =>
          cases h1 : (Leaf.read c1 : Option String.Pos.Raw) with
          | none => simp [h0, h1] at hTbl
          | some p =>
              cases h2 : (Leaf.read c2 : Option Gone) with
              | none => simp [h0, h1, h2] at hTbl
              | some _ =>
                  simp only [h0, h1, h2, Bind.bind, Option.bind] at hTbl
                  by_cases hLt : p < s.rawEndPos
                  · simp only [hLt, ↓reduceDIte, Pure.pure, Option.some.injEq] at hTbl
                    rw [← hTbl]; intro hE; cases hE
                  · simp [hLt] at hTbl
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hTbl

/-- **Binary `ScalarHelperOperation` for `String.getUTF8Byte`:**
Handles both immediate (`< 2^31`) and 1-limb heap (`2^31 ≤ i < 2^32`) UTF-8 byte positions
over `canonicalNatLiveTarget`, restoring scratch word 0 identically. -/
theorem stringGetUTF8Byte_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (kept : Kept art.linked.functions stringGetUTF8ByteDeps)
    (hExt : OrdinaryExternalImport hosted l ``String.getUTF8Byte) :
    ScalarHelperOperation art hosted
      (canonicalNatLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``String.getUTF8Byte l ResidentString.getUTF8ByteFunction := by
  intro rows decoded hosts d _ resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g hStart R ends store V view full z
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
    name := ``String.getUTF8Byte
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hOrd : op.isPanicCore = false := hExt.2 srcImp types srcAt key hTypes
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  have hImpResLen : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, hResEq]; rfl
  obtain ⟨valIdx, hValIdx⟩ := callIndex_of_same_contains (callee := ResidentString.validateName) same hAdapt (by decide)
  obtain ⟨natValIdx, hNatValIdx⟩ := callIndex_of_same_contains (callee := ResidentNumeric.validateNaturalName) same hAdapt (by decide)
  obtain ⟨natLowIdx, hNatLowIdx⟩ := callIndex_of_same_contains (callee := ResidentNumeric.naturalLowName) same hAdapt (by decide)
  obtain ⟨natHighIdx, hNatHighIdx⟩ := callIndex_of_same_contains (callee := ResidentNumeric.naturalHighName) same hAdapt (by decide)
  obtain ⟨lenIdx, hLenIdx⟩ := callIndex_of_same_contains (callee := ResidentString.byteLengthName) same hAdapt (by decide)
  obtain ⟨acVal, adVal, sameVal, hAdaptVal, hFuncVal⟩ :=
    kept_func_at (f := ResidentString.validateFunction) d kept (by simp [stringGetUTF8ByteDeps]) hValIdx
  obtain ⟨acLen, adLen, sameLen, hAdaptLen, hFuncLen⟩ :=
    kept_func_at (f := ResidentString.byteLengthFunction) d kept (by simp [stringGetUTF8ByteDeps]) hLenIdx
  obtain ⟨acC, adC, sameC, hAdaptC, hFuncC⟩ :=
    kept_func_at (f := ResidentNumeric.validateNaturalFunction) d kept (by simp [stringGetUTF8ByteDeps]) hNatValIdx
  obtain ⟨acL, adL, sameL, hAdaptL, hFuncL⟩ :=
    kept_func_at (f := ResidentNumeric.naturalLowFunction) d kept (by simp [stringGetUTF8ByteDeps]) hNatLowIdx
  obtain ⟨acH, adH, sameH, hAdaptH, hFuncH⟩ :=
    kept_func_at (f := ResidentNumeric.naturalHighFunction) d kept (by simp [stringGetUTF8ByteDeps]) hNatHighIdx
  obtain ⟨expIdx, hExpIdx⟩ := callIndex_of_same_contains (callee := ResidentString.expectedAllocationName) sameVal hAdaptVal (by decide)
  obtain ⟨acExp, adExp, sameExp, hAdaptExp, hFuncExp⟩ :=
    kept_func_at (f := ResidentString.expectedAllocationFunction) d kept (by simp [stringGetUTF8ByteDeps]) hExpIdx
  refine operation_helper hClosed hEmitted hFunc impAt hHostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    refine .inl ?_
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, hResTy, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hOrd ran
    have hLive : CanonicalNatLiveCall mod (ClosureTables.ofModule hosted.symbolic) ``String.getUTF8Byte
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
      by_contra hNot
      dsimp only [op] at hTgt
      simp only [canonicalNatLiveTarget, hNot, ↓reduceIte] at hTgt
      cases hTgt
    have hScalar : scalarExternalTarget mod ``String.getUTF8Byte
        (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev := by
      dsimp only [op] at hTgt
      rw [canonicalNatLiveTarget, ite_eq_left hLive] at hTgt
      exact hTgt
    obtain ⟨_, dDecl, cArgs, cRes, hFindD, _, _, hContentsAt, hTbl, _, _, hAns⟩ :=
      scalarExternalTarget_ok_decomp hScalar
    obtain ⟨q, hSpec, am, hQName, hWf, hLiveArgs, hMemRel, hCanon, hCanonNat, hVals⟩ := hLive
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases hFindD.symm.trans hFindWf
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
    rw [← hParamsWf] at hContentsAt
    rw [hSameArgs.1] at hContentsAt
    change (fn3? fun (s : String) (p : String.Pos.Raw) (_ : Gone) =>
      if h : p < s.rawEndPos then some (s.getUTF8Byte p h) else none) cArgs = some cRes at hTbl
    match cArgs with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hTbl
    | [c0, c1, c2] =>
        unfold fn3? at hTbl
        cases hR0 : (Leaf.read c0 : Option String) with
        | none => simp [hR0] at hTbl
        | some str =>
            cases hR1 : (Leaf.read c1 : Option String.Pos.Raw) with
            | none => simp [hR0, hR1] at hTbl
            | some pos =>
                cases hR2 : (Leaf.read c2 : Option Gone) with
                | none => simp [hR0, hR1, hR2] at hTbl
                | some _ =>
                    simp only [hR0, hR1, hR2, Bind.bind, Option.bind] at hTbl
                    by_cases hLtPos : pos < str.rawEndPos
                    · simp only [hLtPos, ↓reduceDIte, Pure.pure, Option.some.injEq] at hTbl
                      have hC0 : c0 = .leaf (.string str) := by
                        cases c0 with
                        | leaf o => cases o <;> simp [Leaf.read] at hR0; subst hR0; rfl
                        | _ => simp [Leaf.read] at hR0
                      subst hC0
                      have hNatRead : (Leaf.read c1 : Option Nat) = some pos.byteIdx := by
                        change Option.map String.Pos.Raw.mk (Leaf.read c1 : Option Nat) = some pos at hR1
                        cases hN : (Leaf.read c1 : Option Nat) with
                        | none => simp [hN] at hR1
                        | some n =>
                            simp only [hN, Option.map_some, Option.some.injEq] at hR1
                            rw [← hR1]
                      have hCRes : cRes = .scalar (.uint8 (str.getUTF8Byte pos hLtPos)) := by
                        rw [← hTbl]; rfl
                      rw [hCRes] at hAns
                      simp only [answer, lane, TargetReply.ok.injEq] at hAns
                      obtain ⟨rfl, rfl, rfl, rfl⟩ := hAns
                      obtain ⟨v0, v1, v2, hQList, hContent0, hContent1, _⟩ := list_mapM_eq_triple
                        (by simpa [contents] using hContentsAt)
                      have hQArr : q.args = #[v0, v1, v2] :=
                        Array.toList_inj.mp (by simpa using hQList)
                      have hLanesLen : lanes.length = 3 := by
                        have h := hVals.1; rw [hQArr] at h; simpa using h
                      obtain ⟨l0, l1, l2, rfl⟩ : ∃ l0 l1 l2, lanes = [l0, l1, l2] := by
                        match lanes with
                        | [l0, l1, l2] => exact ⟨l0, l1, l2, rfl⟩
                        | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLanesLen
                      obtain ⟨k0, k1, k2, a0, a1, a2, _, hArgsEq, hDec0, hDec1, hDec2⟩ :=
                        decodePhysicalLanes_triple hDec
                      subst hArgsEq
                      have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) v0 := by
                        have h := hVals.2 0 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
                      have hVal1 : SpecValueRel am (ConcreteValue.ofLaneValue l1) v1 := by
                        have h := hVals.2 1 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
                      have hAlive0 : LiveValue hSpec v0 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                      have hAlive1 : LiveValue hSpec v1 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                      obtain ⟨t, hMemT, hMirr⟩ := store.mirror rel
                      have hHeapT := hMirr.heapRel hMemRel.1 hMemRel.2.blocks
                      have hCanonT := canonicalFrom_mirrors hMirr hMemRel.1 hMemRel.2.blocks hCanon
                      have hCanonNatT := canonicalOneLimbNaturals_mirrors hMirr hMemRel.1 hMemRel.2.blocks hCanonNat
                      have hFin : heapBase ≤ linkedReportFinish art.linked := by
                        show heapBase ≤ linkedReportFinish art.linked; rw [hStart.finish]; decide
                      obtain ⟨addr, loc, cell, hdr, rfl, _, map, _, atC, liveC, objC, readT, extT, rcC, objRel⟩ :=
                        string_from_liveCall_arg hHeapT hAlive0 hVal0 hContent0
                      have hGeBase : heapBase ≤ addr.value := by
                        obtain ⟨a', m', _, hdrS, readS, _, _, _⟩ := hMemRel.1.live loc cell atC liveC
                        cases map.symm.trans m'; have := hMirr.above readS; omega
                      have hA0 : a0 = .i32 (UInt32.ofNat addr.value) := decodePhysicalLane_word32 hDec0
                      subst hA0
                      have hObjRel := objRel
                      simp only [ObjectRel, objC] at objRel
                      have hAux1 : hdr.aux1.toNat = (stringUtf8Bytes str).length := objRel.2.2.1
                      have hCur := hHeapT.frontier.cursorInBounds
                      have hSzLe := hMemT.size_le
                      have hNoWrap : addr.value + headerBytes + (stringUtf8Bytes str).length ≤ UInt32.size := by
                        have := objRel.2.2.2.2.2.1; omega
                      have hIdxLt : pos.byteIdx < (stringUtf8Bytes str).length := by
                        have hLtBA : pos.byteIdx < str.toByteArray.size := hLtPos
                        rwa [string_toByteArray_size] at hLtBA
                      have hIdxLt32 : pos.byteIdx < UInt32.size := by
                        have : headerBytes = 32 := rfl; omega
                      have hBaseT : ∀ loc cell a' hdr', hSpec[loc]? = some cell → cell.live = true →
                          am loc = some a' → t.readLiveHeader a' = .ok hdr' → heapBase ≤ a'.value := by
                        intro loc' cell' a' _ hAt' hLive' hMap' _
                        obtain ⟨a'', m'', _, hdrS, readS, _, _, _⟩ := hMemRel.1.live loc' cell' hAt' hLive'
                        cases hMap'.symm.trans m''
                        have := hMirr.above readS; omega
                      have hNat1 := nat_from_liveCall_arg hHeapT hAlive1 hVal1 hContent1 hNatRead
                      obtain ⟨posW, hL1, hNatCalls⟩ :=
                        naturalCalls_of_liveNat32 hMemT hCanonT hCanonNatT hBaseT hNat1 hIdxLt32
                          sameC sameH sameL hAdaptC hAdaptH hAdaptL
                          (by rw [hClosed]; rfl) (by rw [hClosed]; rfl) (by rw [hClosed]; rfl)
                          (by rw [hClosed]; exact hFuncC) (by rw [hClosed]; exact hFuncH)
                          (by rw [hClosed]; exact hFuncL)
                      subst hL1
                      have hA1 : a1 = .i32 (UInt32.ofNat posW.value) := decodePhysicalLane_word32 hDec1
                      subst hA1
                      have hNatValRuns := hNatCalls.check
                      have hNatHighRuns := hNatCalls.high
                      have hNatLowRuns := hNatCalls.low
                      have hExpRuns : ∀ (n : UInt32) st, n.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size →
                          TerminatesWith {} (translated art.linked rows) expIdx b (.i32 n :: st)
                            (fun final values => final = b ∧
                              values = .i32 (UInt32.ofNat (align8 (headerBytes + n.toNat))) :: st) :=
                        fun n st hNW => expectedAllocation_runs sameExp hAdaptExp
                          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncExp) hNW
                      have hValRuns : ∀ st, TerminatesWith {} (translated art.linked rows) valIdx b
                          (.i32 (UInt32.ofNat addr.value) :: st)
                          (fun final values => final = b ∧ values = st) :=
                        fun st => stringValidate_runs hMemT hCanonT hGeBase atC liveC objC map readT
                          rcC hObjRel sameVal hAdaptVal hExpIdx hExpRuns
                          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
                      have hLenRuns : ∀ st, TerminatesWith {} (translated art.linked rows) lenIdx b
                          (.i32 (UInt32.ofNat addr.value) :: st)
                          (fun final values => final = b ∧ values = .i32 hdr.aux1 :: st) :=
                        fun st => stringByteLength_runs hMemT sameLen hAdaptLen
                          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) readT
                      have hPages := zero_lt_pages_of_readLiveHeader hMemT readT
                      have hRuns := stringGetUTF8Byte_runs (tail := tail) (erasedVal := a2)
                        hMemT hPages same hAdapt hValIdx hNatValIdx hNatLowIdx hNatHighIdx hLenIdx
                        hValRuns hNatValRuns hNatLowRuns hNatHighRuns hLenRuns
                        hAux1 hNoWrap hIdxLt objRel.2.2.2.2.2.2
                        (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
                      have hByteEq : str.getUTF8Byte pos hLtPos = (stringUtf8Bytes str)[pos.byteIdx]'hIdxLt := by
                        exact string_toByteArray_getElem str hLtPos
                      have hPostRel : R a' b := by
                        rw [hA']
                        refine store.response rel rfl rfl ?_
                        refine canonicalNatLive_observe_none ?_
                        exact hostedServices_observe_scalar_none hOrd hScalar
                      refine terminatesWith_mono hRuns ?_
                      rintro final values ⟨rfl, rfl⟩
                      refine ⟨?_, hPostRel⟩
                      simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero,
                        List.cons_append, List.nil_append, ConcreteValue.toLaneValue,
                        physicalOfLane, Word32.ofUInt8, hByteEq]
                      congr 2
                      apply UInt32.toNat_inj.mp
                      rw [UInt8.toNat_toUInt32,
                        UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (UInt8.toNat_lt _) (by decide))]
                    · simp [hLtPos] at hTbl
  · intro a a' b args tail msg rel trapped ended
    have hNoEx := canonicalNatLiveTarget_noExhaust (mod := mod)
      (tables := ClosureTables.ofModule hosted.symbolic)
      (scalarExternalTarget_noExhaust_of_nonLeaf (mod := mod) (name := ``String.getUTF8Byte)
        (fun args c hTbl _ o => scalarTable_stringGetUTF8Byte_nonLeaf args c hTbl o))
    exact absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) hOrd hNoEx trapped)

/-! ### `String.decodeChar` (`ResidentString.decodeCharFunction`) -/

/-- Execute `loadDecodeByte offset targetLocal` in `ResidentString.decodeCharFunction`. -/
private theorem wp_loadDecodeByte {nMod : Wasm.Module} {env : Wasm.HostEnv Unit}
    {Q : Wasm.Assertion Unit} {s : MemoryState} {b : Store Unit}
    {strAddr : Word32} {strHdr : Header} {str : String}
    {posWord : UInt32} {erasedVal : Wasm.Value} {idx off : Nat} {targetIdx : Nat}
    {rest : Wasm.Program} {locs : List Wasm.Value}
    (memRel : ResidentMemoryRel s b.mem)
    (hLocsLen : locs.length = 10)
    (hLoc0 : locs[0]? = some (.i32 strHdr.aux1))
    (hLoc1 : locs[1]? = some (.i32 (UInt32.ofNat idx)))
    (hTarget : 3 ≤ targetIdx ∧ targetIdx < 13)
    (hAux1 : strHdr.aux1.toNat = (stringUtf8Bytes str).length)
    (hNoWrap : strAddr.value + headerBytes + (stringUtf8Bytes str).length ≤ UInt32.size)
    (hLt : idx + off < (stringUtf8Bytes str).length)
    (_hOffLt : off < UInt32.size)
    (hBytes : BytesRel s (strAddr.value + headerBytes) (stringUtf8Bytes str))
    (hDone : Wasm.wp nMod rest Q b
      ⟨[.i32 (UInt32.ofNat strAddr.value), .i32 posWord, erasedVal],
       (locs.set 3 (.i32 (UInt32.ofNat (idx + off)))).set (targetIdx - 3)
         (.i32 ((stringUtf8Bytes str)[idx + off]'hLt).toUInt32), []⟩ env) :
    Wasm.wp nMod
      ([.localGet 4, .const (UInt32.ofNat off), .add, .localSet 6,
        .localGet 6, .localGet 3, .ltU, .const 0, .eq, .iff 0 0 [.unreachable] [],
        .localGet 0, .localGet 6, .add, .load8U (UInt32.ofNat headerBytes),
        .localSet targetIdx] ++ rest)
      Q b
      ⟨[.i32 (UInt32.ofNat strAddr.value), .i32 posWord, erasedVal], locs, []⟩ env := by
  have hAddrVal : (UInt32.ofNat strAddr.value).toNat = strAddr.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using strAddr.isLt)
  have hSumLt32 : idx + off < UInt32.size := by have : headerBytes = 32 := rfl; omega
  have hSumU : UInt32.ofNat off + UInt32.ofNat idx = UInt32.ofNat (idx + off) := by
    rw [← UInt32.ofNat_add, Nat.add_comm]
  have hSumVal : (UInt32.ofNat (idx + off)).toNat = idx + off :=
    UInt32.toNat_ofNat_of_lt' hSumLt32
  have hLtU : UInt32.ofNat (idx + off) < strHdr.aux1 := by
    rw [UInt32.lt_iff_toNat_lt, hSumVal, hAux1]; exact hLt
  obtain ⟨hInMem, hMemByte⟩ := readByte_mem_eq memRel
    (hBytes (idx + off) ((stringUtf8Bytes str)[idx + off]'hLt) (List.getElem?_eq_getElem hLt))
  have hPtrSum : (UInt32.ofNat (idx + off) + UInt32.ofNat strAddr.value).toNat =
      strAddr.value + (idx + off) := by
    rw [UInt32.toNat_add, hSumVal, hAddrVal,
      Nat.mod_eq_of_lt (by unfold UInt32.size at hNoWrap; omega)]; omega
  have hPtrFull : (UInt32.ofNat (idx + off) + UInt32.ofNat strAddr.value + UInt32.ofNat headerBytes).toNat =
      strAddr.value + headerBytes + (idx + off) := by
    rw [UInt32.toNat_add, hPtrSum, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide,
      Nat.mod_eq_of_lt (by unfold UInt32.size at hNoWrap; omega)]; omega
  have hNotOob : ¬ (b.mem.pages * 65536 <
      (UInt32.ofNat (idx + off) + UInt32.ofNat strAddr.value).toNat + (UInt32.ofNat headerBytes).toNat + 1) := by
    rw [hPtrSum, show (UInt32.ofNat headerBytes).toNat = headerBytes by decide]
    unfold wasmPageBytes at hInMem; omega
  have hRead8 : b.mem.read8
      (UInt32.ofNat (idx + off) + UInt32.ofNat strAddr.value + UInt32.ofNat headerBytes) =
      (stringUtf8Bytes str)[idx + off]'hLt := by
    unfold Wasm.Mem.read8; rw [hPtrFull, hMemByte]
  simp only [List.cons_append]
  rw [Wasm.wp_localGet_cons]
  have hGet4 : (⟨[.i32 (UInt32.ofNat strAddr.value), .i32 posWord, erasedVal], locs, []⟩ : Wasm.Locals).get 4 =
      some (.i32 (UInt32.ofNat idx)) := by
    unfold Wasm.Locals.get
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hLocsLen,
      show ¬ ((4 : Nat) < 3) by decide, show (4 : Nat) < 13 by decide, ↓reduceIte,
      show (4 : Nat) - 3 = 1 by decide, hLoc1]
  rw [hGet4]
  simp only [Wasm.wp_const_cons, Wasm.wp_add_cons, hSumU]
  rw [Wasm.wp_localSet_cons]
  dsimp only
  have hSet6 : (⟨[.i32 (UInt32.ofNat strAddr.value), .i32 posWord, erasedVal], locs,
      [.i32 (UInt32.ofNat (idx + off))]⟩ : Wasm.Locals).set? 6 (.i32 (UInt32.ofNat (idx + off))) =
      some ⟨[.i32 (UInt32.ofNat strAddr.value), .i32 posWord, erasedVal],
        locs.set 3 (.i32 (UInt32.ofNat (idx + off))), [.i32 (UInt32.ofNat (idx + off))]⟩ := by
    unfold Wasm.Locals.set?; simp [hLocsLen]
  rw [hSet6]
  dsimp only
  have hGet6 : (⟨[.i32 (UInt32.ofNat strAddr.value), .i32 posWord, erasedVal],
      locs.set 3 (.i32 (UInt32.ofNat (idx + off))), []⟩ : Wasm.Locals).get 6 =
      some (.i32 (UInt32.ofNat (idx + off))) := by
    unfold Wasm.Locals.get
    have hL : (locs.set 3 (.i32 (UInt32.ofNat (idx + off)))).length = 10 := by simp [hLocsLen]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hL,
      show ¬ ((6 : Nat) < 3) by decide, show (6 : Nat) < 13 by decide, ↓reduceIte,
      show (6 : Nat) - 3 = 3 by decide, List.getElem?_set_self (by omega : 3 < locs.length)]
  have hGet3 : (⟨[.i32 (UInt32.ofNat strAddr.value), .i32 posWord, erasedVal],
      locs.set 3 (.i32 (UInt32.ofNat (idx + off))),
      [.i32 (UInt32.ofNat (idx + off))]⟩ : Wasm.Locals).get 3 =
      some (.i32 strHdr.aux1) := by
    unfold Wasm.Locals.get
    have hL : (locs.set 3 (.i32 (UInt32.ofNat (idx + off)))).length = 10 := by simp [hLocsLen]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hL,
      show ¬ ((3 : Nat) < 3) by decide, show (3 : Nat) < 13 by decide, ↓reduceIte,
      Nat.sub_self, List.getElem?_set_ne (by decide : 3 ≠ 0), hLoc0]
  rw [Wasm.wp_localGet_cons, hGet6]; dsimp only
  rw [Wasm.wp_localGet_cons, hGet3]
  simp only [Wasm.wp_ltU_cons, hLtU, ↓reduceIte, Wasm.wp_const_cons, Wasm.wp_eq_cons,
    show ¬ ((1 : UInt32) = 0) by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
  have hGet0 : (⟨[.i32 (UInt32.ofNat strAddr.value), .i32 posWord, erasedVal],
      locs.set 3 (.i32 (UInt32.ofNat (idx + off))), []⟩ : Wasm.Locals).get 0 =
      some (.i32 (UInt32.ofNat strAddr.value)) := by
    unfold Wasm.Locals.get; simp
  have hGet6' : (⟨[.i32 (UInt32.ofNat strAddr.value), .i32 posWord, erasedVal],
      locs.set 3 (.i32 (UInt32.ofNat (idx + off))),
      [.i32 (UInt32.ofNat strAddr.value)]⟩ : Wasm.Locals).get 6 =
      some (.i32 (UInt32.ofNat (idx + off))) := by
    unfold Wasm.Locals.get
    have hL : (locs.set 3 (.i32 (UInt32.ofNat (idx + off)))).length = 10 := by simp [hLocsLen]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hL,
      show ¬ ((6 : Nat) < 3) by decide, show (6 : Nat) < 13 by decide, ↓reduceIte,
      show (6 : Nat) - 3 = 3 by decide, List.getElem?_set_self (by omega : 3 < locs.length)]
  rw [Wasm.wp_localGet_cons, hGet0]; dsimp only
  rw [Wasm.wp_localGet_cons, hGet6']
  simp only [Wasm.wp_add_cons, Wasm.wp_load8U_cons]
  rw [ite_eq_right hNotOob, hRead8]
  rw [Wasm.wp_localSet_cons]
  dsimp only
  have hSetT : (⟨[.i32 (UInt32.ofNat strAddr.value), .i32 posWord, erasedVal],
      locs.set 3 (.i32 (UInt32.ofNat (idx + off))),
      [.i32 ((stringUtf8Bytes str)[idx + off]'hLt).toUInt32]⟩ : Wasm.Locals).set? targetIdx
        (.i32 ((stringUtf8Bytes str)[idx + off]'hLt).toUInt32) =
      some ⟨[.i32 (UInt32.ofNat strAddr.value), .i32 posWord, erasedVal],
        (locs.set 3 (.i32 (UInt32.ofNat (idx + off)))).set (targetIdx - 3)
          (.i32 ((stringUtf8Bytes str)[idx + off]'hLt).toUInt32),
        [.i32 ((stringUtf8Bytes str)[idx + off]'hLt).toUInt32]⟩ := by
    unfold Wasm.Locals.set?
    simp [Nat.not_lt.mpr hTarget.1, show targetIdx < 3 + locs.length by omega]
  rw [hSetT]
  dsimp only
  exact hDone

/-- Execute `appendContinuationByte byteIdx` (`scaleDecodedCodePointBy64` + `(byte &&& 63)`). -/
private theorem wp_appendContinuationByte {nMod : Wasm.Module} {env : Wasm.HostEnv Unit}
    {Q : Wasm.Assertion Unit} {b : Store Unit}
    {params locs : List Wasm.Value} {cp byteVal : UInt32} {byteIdx : Nat}
    {rest : Wasm.Program}
    (hParamsLen : params.length = 3)
    (hLocsLen : locs.length = 10)
    (hByte : 3 ≤ byteIdx ∧ byteIdx < 12)
    (hGetByte : locs[byteIdx - 3]? = some (.i32 byteVal))
    (hGetCp : locs[9]? = some (.i32 cp))
    (hDone : Wasm.wp nMod rest Q b
      ⟨params, locs.set 9 (.i32 ((63 &&& byteVal) + scale64 cp)), []⟩ env) :
    Wasm.wp nMod
      ([.localGet 12, .localGet 12, .add, .localSet 12,
        .localGet 12, .localGet 12, .add, .localSet 12,
        .localGet 12, .localGet 12, .add, .localSet 12,
        .localGet 12, .localGet 12, .add, .localSet 12,
        .localGet 12, .localGet 12, .add, .localSet 12,
        .localGet 12, .localGet 12, .add, .localSet 12,
        .localGet 12, .localGet byteIdx, .const 63, .and, .add, .localSet 12] ++ rest)
      Q b ⟨params, locs, []⟩ env := by
  have hDouble : ∀ (l : List Wasm.Value) (v : UInt32) (p : Wasm.Program),
      l.length = 10 → l[9]? = some (.i32 v) →
      Wasm.wp nMod p Q b ⟨params, l.set 9 (.i32 (v + v)), []⟩ env →
      Wasm.wp nMod (.localGet 12 :: .localGet 12 :: .add :: .localSet 12 :: p)
        Q b ⟨params, l, []⟩ env := by
    intro l v p hL hV hNext
    rw [Wasm.wp_localGet_cons]
    have hG1 : (⟨params, l, []⟩ : Wasm.Locals).get 12 = some (.i32 v) := by
      unfold Wasm.Locals.get
      simp only [hParamsLen, hL, show ¬ ((12 : Nat) < 3) by decide,
        show (12 : Nat) < 3 + 10 by decide, ↓reduceIte, show (12 : Nat) - 3 = 9 by decide, hV]
    rw [hG1]
    dsimp only
    rw [Wasm.wp_localGet_cons]
    have hG2 : (⟨params, l, [.i32 v]⟩ : Wasm.Locals).get 12 = some (.i32 v) := by
      unfold Wasm.Locals.get
      simp only [hParamsLen, hL, show ¬ ((12 : Nat) < 3) by decide,
        show (12 : Nat) < 3 + 10 by decide, ↓reduceIte, show (12 : Nat) - 3 = 9 by decide, hV]
    rw [hG2]
    dsimp only
    rw [Wasm.wp_add_cons]; dsimp only
    rw [Wasm.wp_localSet_cons]
    dsimp only
    have hS : (⟨params, l, [.i32 (v + v)]⟩ : Wasm.Locals).set? 12 (.i32 (v + v)) =
        some ⟨params, l.set 9 (.i32 (v + v)), [.i32 (v + v)]⟩ := by
      unfold Wasm.Locals.set?; simp [hParamsLen, hL]
    rw [hS]
    dsimp only
    exact hNext
  simp only [List.cons_append]
  have hLenSet : ∀ (l : List Wasm.Value) (v : Wasm.Value), l.length = 10 → (l.set 9 v).length = 10 := by
    intro l v hL; simp [hL]
  have hAtSet : ∀ (l : List Wasm.Value) (v : Wasm.Value), l.length = 10 → (l.set 9 v)[9]? = some v := by
    intro l v hL; exact List.getElem?_set_self (by omega)
  apply hDouble locs cp _ hLocsLen hGetCp
  apply hDouble _ (cp + cp) _ (hLenSet _ _ hLocsLen) (hAtSet _ _ hLocsLen)
  apply hDouble _ _ _ (hLenSet _ _ (hLenSet _ _ hLocsLen)) (hAtSet _ _ (hLenSet _ _ hLocsLen))
  apply hDouble _ _ _ (hLenSet _ _ (hLenSet _ _ (hLenSet _ _ hLocsLen))) (hAtSet _ _ (hLenSet _ _ (hLenSet _ _ hLocsLen)))
  apply hDouble _ _ _ (hLenSet _ _ (hLenSet _ _ (hLenSet _ _ (hLenSet _ _ hLocsLen)))) (hAtSet _ _ (hLenSet _ _ (hLenSet _ _ (hLenSet _ _ hLocsLen))))
  apply hDouble _ _ _ (hLenSet _ _ (hLenSet _ _ (hLenSet _ _ (hLenSet _ _ (hLenSet _ _ hLocsLen))))) (hAtSet _ _ (hLenSet _ _ (hLenSet _ _ (hLenSet _ _ (hLenSet _ _ hLocsLen)))))
  simp only [List.set_set]
  change Wasm.wp nMod _ Q b ⟨params, locs.set 9 (.i32 (scale64 cp)), []⟩ env
  rw [Wasm.wp_localGet_cons]
  have hGCp : (⟨params, locs.set 9 (.i32 (scale64 cp)), []⟩ : Wasm.Locals).get 12 =
      some (.i32 (scale64 cp)) := by
    unfold Wasm.Locals.get
    simp only [hParamsLen, hLenSet _ _ hLocsLen, show ¬ ((12 : Nat) < 3) by decide,
      show (12 : Nat) < 3 + 10 by decide, ↓reduceIte, show (12 : Nat) - 3 = 9 by decide,
      hAtSet _ _ hLocsLen]
  rw [hGCp]
  dsimp only
  rw [Wasm.wp_localGet_cons]
  have hGB : (⟨params, locs.set 9 (.i32 (scale64 cp)), [.i32 (scale64 cp)]⟩ : Wasm.Locals).get byteIdx =
      some (.i32 byteVal) := by
    unfold Wasm.Locals.get
    have hNe : 9 ≠ byteIdx - 3 := by omega
    simp only [hParamsLen, hLenSet _ _ hLocsLen, Nat.not_lt.mpr hByte.1,
      show byteIdx < 3 + 10 by omega, ↓reduceIte, List.getElem?_set_ne hNe, hGetByte]
  rw [hGB]
  simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_add_cons]
  rw [Wasm.wp_localSet_cons]
  dsimp only
  have hSFinal : (⟨params, locs.set 9 (.i32 (scale64 cp)),
      [.i32 ((63 &&& byteVal) + scale64 cp)]⟩ : Wasm.Locals).set? 12
        (.i32 ((63 &&& byteVal) + scale64 cp)) =
      some ⟨params, locs.set 9 (.i32 ((63 &&& byteVal) + scale64 cp)),
        [.i32 ((63 &&& byteVal) + scale64 cp)]⟩ := by
    unfold Wasm.Locals.set?; simp [hParamsLen, hLenSet _ _ hLocsLen, List.set_set]
  rw [hSFinal]
  dsimp only
  exact hDone

private theorem utf8DecodeChar?_cases {ba : ByteArray} {i : Nat} (hi : i < ba.size) :
    (ByteArray.utf8DecodeChar?.parseFirstByte ba[i] = .invalid →
      ba.utf8DecodeChar? i = none) ∧
    (∀ h : ByteArray.utf8DecodeChar?.parseFirstByte ba[i] = .done,
      ba.utf8DecodeChar? i = ByteArray.utf8DecodeChar?.assemble₁ ba[i] h) ∧
    (ByteArray.utf8DecodeChar?.parseFirstByte ba[i] = .oneMore →
      ba.utf8DecodeChar? i =
        if h₁ : i + 1 < ba.size then ByteArray.utf8DecodeChar?.assemble₂ ba[i] ba[i + 1] else none) ∧
    (ByteArray.utf8DecodeChar?.parseFirstByte ba[i] = .twoMore →
      ba.utf8DecodeChar? i =
        if h₁ : i + 2 < ba.size then ByteArray.utf8DecodeChar?.assemble₃ ba[i] ba[i + 1] ba[i + 2] else none) ∧
    (ByteArray.utf8DecodeChar?.parseFirstByte ba[i] = .threeMore →
      ba.utf8DecodeChar? i =
        if h₁ : i + 3 < ba.size then ByteArray.utf8DecodeChar?.assemble₄ ba[i] ba[i + 1] ba[i + 2] ba[i + 3] else none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; unfold ByteArray.utf8DecodeChar?; rw [dite_eq_left hi]; split <;> simp_all
  · intro h; unfold ByteArray.utf8DecodeChar?; rw [dite_eq_left hi]; split <;> simp_all
  · intro h; unfold ByteArray.utf8DecodeChar?; rw [dite_eq_left hi]; split <;> simp_all
  · intro h; unfold ByteArray.utf8DecodeChar?; rw [dite_eq_left hi]; split <;> simp_all
  · intro h; unfold ByteArray.utf8DecodeChar?; rw [dite_eq_left hi]; split <;> simp_all

private theorem option_get_congr {α : Type} {o1 o2 : Option α}
    (h1 : o1.isSome = true) (h2 : o2.isSome = true) (hEq : o1 = o2) :
    o1.get h1 = o2.get h2 := by
  subst hEq; rfl

private theorem assemble2_get_val {b0 b1 : UInt8}
    (h : (ByteArray.utf8DecodeChar?.assemble₂ b0 b1).isSome = true) :
    ((ByteArray.utf8DecodeChar?.assemble₂ b0 b1).get h).val =
      ByteArray.utf8DecodeChar?.assemble₂Unchecked b0 b1 := by
  unfold ByteArray.utf8DecodeChar?.assemble₂ at h ⊢
  split
  · simp_all
  · dsimp only at h ⊢
    split
    · simp_all
    · rfl

private theorem assemble3_get_val {b0 b1 b2 : UInt8}
    (h : (ByteArray.utf8DecodeChar?.assemble₃ b0 b1 b2).isSome = true) :
    ((ByteArray.utf8DecodeChar?.assemble₃ b0 b1 b2).get h).val =
      ByteArray.utf8DecodeChar?.assemble₃Unchecked b0 b1 b2 := by
  unfold ByteArray.utf8DecodeChar?.assemble₃ at h ⊢
  split
  · simp_all
  · dsimp only at h ⊢
    split
    · simp_all
    · split
      · simp_all
      · rfl

private theorem assemble4_get_val {b0 b1 b2 b3 : UInt8}
    (h : (ByteArray.utf8DecodeChar?.assemble₄ b0 b1 b2 b3).isSome = true) :
    ((ByteArray.utf8DecodeChar?.assemble₄ b0 b1 b2 b3).get h).val =
      ByteArray.utf8DecodeChar?.assemble₄Unchecked b0 b1 b2 b3 := by
  unfold ByteArray.utf8DecodeChar?.assemble₄ at h ⊢
  split
  · simp_all
  · dsimp only at h ⊢
    split
    · simp_all
    · split
      · simp_all
      · rfl

/-- `ResidentString.decodeCharFunction` returns `(str.decodeChar idx h).val`
without modifying memory (handling 1-, 2-, 3-, and 4-byte UTF-8 sequences and both
immediate and 1-limb heap `Nat` positions). -/
theorem stringDecodeChar_runs {sm : Fir.Wasm.Module} {nMod : Wasm.Module}
    {actual : Fir.Wasm.Function} {adapted : Wasm.Function}
    {fnIdx valIdx natValIdx natLowIdx natHighIdx lenIdx widthIdx : Nat}
    {s : MemoryState} {b : Store Unit}
    {strAddr : Word32} {strHdr : Header} {str : String}
    {posWord : UInt32} {erasedVal : Wasm.Value} {idx : Nat}
    (hDecOk : (str.toByteArray.utf8DecodeChar? idx).isSome = true)
    {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel s b.mem)
    (same : Same ResidentString.decodeCharFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok adapted)
    (hValIdx : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valIdx)
    (hNatValIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.validateNaturalName) = some natValIdx)
    (hNatLowIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some natLowIdx)
    (hNatHighIdx : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some natHighIdx)
    (hLenIdx : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hWidthIdx : FirTalos.callIndex? sm (.declaration ResidentString.utf8WidthName) = some widthIdx)
    (hValRuns : ∀ st, TerminatesWith {} nMod valIdx b (.i32 (UInt32.ofNat strAddr.value) :: st)
      (fun final values => final = b ∧ values = st))
    (hNatValRuns : ∀ st, TerminatesWith {} nMod natValIdx b (.i32 posWord :: st)
      (fun final values => final = b ∧ values = st))
    (hNatLowRuns : ∀ st, TerminatesWith {} nMod natLowIdx b (.i32 posWord :: st)
      (fun final values => final = b ∧ values = .i32 (UInt32.ofNat idx) :: st))
    (hNatHighRuns : ∀ st, TerminatesWith {} nMod natHighIdx b (.i32 posWord :: st)
      (fun final values => final = b ∧ values = .i32 0 :: st))
    (hLenRuns : ∀ st, TerminatesWith {} nMod lenIdx b (.i32 (UInt32.ofNat strAddr.value) :: st)
      (fun final values => final = b ∧ values = .i32 strHdr.aux1 :: st))
    (hWidthRuns : ∀ (byte0 : UInt32) st, TerminatesWith {} nMod widthIdx b (.i32 byte0 :: st)
      (fun final values => final = b ∧ values = .i32 (utf8LeadingWidth byte0) :: st))
    (hAux1 : strHdr.aux1.toNat = (stringUtf8Bytes str).length)
    (hNoWrap : strAddr.value + headerBytes + (stringUtf8Bytes str).length ≤ UInt32.size)
    (hBytes : BytesRel s (strAddr.value + headerBytes) (stringUtf8Bytes str))
    (notImport : nMod.imports[fnIdx]? = none)
    (found : nMod.funcs[fnIdx - nMod.imports.length]? = some adapted) :
    TerminatesWith {} nMod fnIdx b
      (erasedVal :: .i32 posWord :: .i32 (UInt32.ofNat strAddr.value) :: tail)
      (fun final values => final = b ∧
        values = .i32 (str.decodeChar idx hDecOk).val :: tail) := by
  let loadByteCode (off target : Nat) : Wasm.Program :=
    [.localGet 4, .const (UInt32.ofNat off), .add, .localSet 6,
     .localGet 6, .localGet 3, .ltU, .const 0, .eq, .iff 0 0 [.unreachable] [],
     .localGet 0, .localGet 6, .add, .load8U (UInt32.ofNat headerBytes),
     .localSet target]
  let appendContCode (byteIdx : Nat) : Wasm.Program :=
    [.localGet 12, .localGet 12, .add, .localSet 12,
     .localGet 12, .localGet 12, .add, .localSet 12,
     .localGet 12, .localGet 12, .add, .localSet 12,
     .localGet 12, .localGet 12, .add, .localSet 12,
     .localGet 12, .localGet 12, .add, .localSet 12,
     .localGet 12, .localGet 12, .add, .localSet 12,
     .localGet 12, .localGet byteIdx, .const 63, .and, .add, .localSet 12]
  let dec2Code : Wasm.Program :=
    [.localGet 8, .const 31, .and, .localSet 12] ++
      loadByteCode 1 9 ++ appendContCode 9 ++ [.localGet 12, .ret]
  let dec3Code : Wasm.Program :=
    [.localGet 8, .const 15, .and, .localSet 12] ++
      loadByteCode 1 9 ++ appendContCode 9 ++
      loadByteCode 2 10 ++ appendContCode 10 ++ [.localGet 12, .ret]
  let dec4Code : Wasm.Program :=
    [.localGet 8, .const 7, .and, .localSet 12] ++
      loadByteCode 1 9 ++ appendContCode 9 ++
      loadByteCode 2 10 ++ appendContCode 10 ++
      loadByteCode 3 11 ++ appendContCode 11 ++ [.localGet 12, .ret]
  have hBodySpec : FirTalos.instructions sm ResidentString.decodeCharFunction []
      ResidentString.decodeCharFunction.body =
      .ok ([.localGet 0, .call valIdx,
            .localGet 1, .call natValIdx,
            .localGet 1, .call natLowIdx, .localSet 4,
            .localGet 1, .call natHighIdx, .localSet 5,
            .localGet 5, .const 0, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
            .localGet 0, .call lenIdx, .localSet 3] ++
           loadByteCode 0 8 ++
           [.localGet 8, .call widthIdx, .localSet 7,
            .localGet 7, .const 1, .eq,
            .iff 0 0 [.localGet 8, .ret]
              [.localGet 7, .const 2, .eq,
               .iff 0 0 dec2Code
                 [.localGet 7, .const 3, .eq,
                  .iff 0 0 dec3Code
                    [.localGet 7, .const 4, .eq,
                     .iff 0 0 dec4Code [.unreachable]]]]]) := by
    let p0 := ResidentString.decodeCharFunction.params[0]!.1
    let p1 := ResidentString.decodeCharFunction.params[1]!.1
    let l0 := ResidentString.decodeCharFunction.locals[0]!.1
    let l1 := ResidentString.decodeCharFunction.locals[1]!.1
    let l2 := ResidentString.decodeCharFunction.locals[2]!.1
    let l3 := ResidentString.decodeCharFunction.locals[3]!.1
    let l4 := ResidentString.decodeCharFunction.locals[4]!.1
    let l5 := ResidentString.decodeCharFunction.locals[5]!.1
    let l6 := ResidentString.decodeCharFunction.locals[6]!.1
    let l7 := ResidentString.decodeCharFunction.locals[7]!.1
    let l8 := ResidentString.decodeCharFunction.locals[8]!.1
    let l9 := ResidentString.decodeCharFunction.locals[9]!.1
    have hP0 : FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
        ResidentString.decodeCharFunction.locals.toList) p0 = some 0 := by decide
    have hP1 : FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
        ResidentString.decodeCharFunction.locals.toList) p1 = some 1 := by decide
    have hL0 : FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
        ResidentString.decodeCharFunction.locals.toList) l0 = some 3 := by decide
    have hL1 : FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
        ResidentString.decodeCharFunction.locals.toList) l1 = some 4 := by decide
    have hL2 : FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
        ResidentString.decodeCharFunction.locals.toList) l2 = some 5 := by decide
    have hL3 : FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
        ResidentString.decodeCharFunction.locals.toList) l3 = some 6 := by decide
    have hL4 : FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
        ResidentString.decodeCharFunction.locals.toList) l4 = some 7 := by decide
    have hL5 : FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
        ResidentString.decodeCharFunction.locals.toList) l5 = some 8 := by decide
    have hL6 : FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
        ResidentString.decodeCharFunction.locals.toList) l6 = some 9 := by decide
    have hL7 : FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
        ResidentString.decodeCharFunction.locals.toList) l7 = some 10 := by decide
    have hL8 : FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
        ResidentString.decodeCharFunction.locals.toList) l8 = some 11 := by decide
    have hL9 : FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
        ResidentString.decodeCharFunction.locals.toList) l9 = some 12 := by decide
    let symLoad (off : UInt32) (tgt : FVarId) : List Fir.Wasm.Instruction :=
      [.localGet l1, .i32Const .uint32 off, .i32Add, .localSet l3,
       .localGet l3, .localGet l0, .i32LtU, .i32Const .uint32 0, .i32Eq,
       .ifElse [.unreachable] [],
       .localGet p0, .localGet l3, .i32Add, .i32Load8U .uint32 (UInt32.ofNat headerBytes),
       .localSet tgt]
    let symCont (byte : FVarId) : List Fir.Wasm.Instruction :=
      [.localGet l9, .localGet l9, .i32Add, .localSet l9,
       .localGet l9, .localGet l9, .i32Add, .localSet l9,
       .localGet l9, .localGet l9, .i32Add, .localSet l9,
       .localGet l9, .localGet l9, .i32Add, .localSet l9,
       .localGet l9, .localGet l9, .i32Add, .localSet l9,
       .localGet l9, .localGet l9, .i32Add, .localSet l9,
       .localGet l9, .localGet byte, .i32Const .uint32 63, .i32And, .i32Add, .localSet l9]
    have hSymLoad : ∀ (labels : List (Option FVarId)) (off : Nat) (tgt : FVarId) (tIdx : Nat),
        FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
          ResidentString.decodeCharFunction.locals.toList) tgt = some tIdx →
        FirTalos.instructions sm ResidentString.decodeCharFunction labels
          (symLoad (UInt32.ofNat off) tgt) = .ok (loadByteCode off tIdx) := by
      intro labels off tgt tIdx hTgt
      simp only [symLoad, loadByteCode, FirTalos.instructions, FirTalos.instruction,
        hP0, hL0, hL1, hL3, hTgt, Bind.bind, Except.bind, pure, Except.pure]
    have hSymCont : ∀ (labels : List (Option FVarId)) (byte : FVarId) (bIdx : Nat),
        FirTalos.findFVar? (ResidentString.decodeCharFunction.params.toList ++
          ResidentString.decodeCharFunction.locals.toList) byte = some bIdx →
        FirTalos.instructions sm ResidentString.decodeCharFunction labels (symCont byte) =
          .ok (appendContCode bIdx) := by
      intro labels byte bIdx hB
      have hHalf : FirTalos.instructions sm ResidentString.decodeCharFunction labels
          [.localGet l9, .localGet l9, .i32Add, .localSet l9,
           .localGet l9, .localGet l9, .i32Add, .localSet l9,
           .localGet l9, .localGet l9, .i32Add, .localSet l9] =
          .ok [.localGet 12, .localGet 12, .add, .localSet 12,
               .localGet 12, .localGet 12, .add, .localSet 12,
               .localGet 12, .localGet 12, .add, .localSet 12] := by
        simp only [FirTalos.instructions, FirTalos.instruction, hL9,
          Bind.bind, Except.bind, pure, Except.pure]
      have hTail : FirTalos.instructions sm ResidentString.decodeCharFunction labels
          [.localGet l9, .localGet byte, .i32Const .uint32 63, .i32And, .i32Add, .localSet l9] =
          .ok [.localGet 12, .localGet bIdx, .const 63, .and, .add, .localSet 12] := by
        simp only [FirTalos.instructions, FirTalos.instruction, hL9, hB,
          Bind.bind, Except.bind, pure, Except.pure]
      have hAll := FirTalos.ResidentArrayReads.instructions_append hHalf
        (FirTalos.ResidentArrayReads.instructions_append hHalf hTail)
      simpa only [symCont, appendContCode, List.cons_append, List.nil_append] using hAll
    let symDec2 : List Fir.Wasm.Instruction :=
      [.localGet l5, .i32Const .uint32 31, .i32And, .localSet l9] ++
        symLoad 1 l6 ++ symCont l6 ++ [.localGet l9, .ret]
    let symDec3 : List Fir.Wasm.Instruction :=
      [.localGet l5, .i32Const .uint32 15, .i32And, .localSet l9] ++
        symLoad 1 l6 ++ symCont l6 ++ symLoad 2 l7 ++ symCont l7 ++ [.localGet l9, .ret]
    let symDec4 : List Fir.Wasm.Instruction :=
      [.localGet l5, .i32Const .uint32 7, .i32And, .localSet l9] ++
        symLoad 1 l6 ++ symCont l6 ++ symLoad 2 l7 ++ symCont l7 ++ symLoad 3 l8 ++ symCont l8 ++
        [.localGet l9, .ret]
    have hBodyRaw : ResidentString.decodeCharFunction.body =
        ([.localGet p0, .call (.declaration ResidentString.validateName),
          .localGet p1, .call (.declaration ResidentNumeric.validateNaturalName),
          .localGet p1, .call (.declaration ResidentNumeric.naturalLowName), .localSet l1,
          .localGet p1, .call (.declaration ResidentNumeric.naturalHighName), .localSet l2,
          .localGet l2, .i32Const .uint32 0, .i32Eq, .i32Const .uint32 0, .i32Eq,
          .ifElse [.unreachable] [],
          .localGet p0, .call (.declaration ResidentString.byteLengthName), .localSet l0] ++
         symLoad 0 l5 ++
         [.localGet l5, .call (.declaration ResidentString.utf8WidthName), .localSet l4,
          .localGet l4, .i32Const .uint32 1, .i32Eq,
          .ifElse [.localGet l5, .ret]
            [.localGet l4, .i32Const .uint32 2, .i32Eq,
             .ifElse symDec2
               [.localGet l4, .i32Const .uint32 3, .i32Eq,
                .ifElse symDec3
                  [.localGet l4, .i32Const .uint32 4, .i32Eq,
                   .ifElse symDec4 [.unreachable]]]]]) := rfl
    have hD2 : FirTalos.instructions sm ResidentString.decodeCharFunction [none, none] symDec2 =
        .ok dec2Code := by
      have hHead : FirTalos.instructions sm ResidentString.decodeCharFunction [none, none]
          [.localGet l5, .i32Const .uint32 31, .i32And, .localSet l9] =
          .ok [.localGet 8, .const 31, .and, .localSet 12] := by
        simp only [FirTalos.instructions, FirTalos.instruction, hL5, hL9,
          Bind.bind, Except.bind, pure, Except.pure]
      have hRet : FirTalos.instructions sm ResidentString.decodeCharFunction [none, none]
          [.localGet l9, .ret] = .ok [.localGet 12, .ret] := by
        simp only [FirTalos.instructions, FirTalos.instruction, hL9,
          Bind.bind, Except.bind, pure, Except.pure]
      exact FirTalos.ResidentArrayReads.instructions_append
        (FirTalos.ResidentArrayReads.instructions_append
          (FirTalos.ResidentArrayReads.instructions_append hHead (hSymLoad _ 1 l6 9 hL6))
          (hSymCont _ l6 9 hL6)) hRet
    have hD3 : FirTalos.instructions sm ResidentString.decodeCharFunction [none, none, none] symDec3 =
        .ok dec3Code := by
      have hHead : FirTalos.instructions sm ResidentString.decodeCharFunction [none, none, none]
          [.localGet l5, .i32Const .uint32 15, .i32And, .localSet l9] =
          .ok [.localGet 8, .const 15, .and, .localSet 12] := by
        simp only [FirTalos.instructions, FirTalos.instruction, hL5, hL9,
          Bind.bind, Except.bind, pure, Except.pure]
      have hRet : FirTalos.instructions sm ResidentString.decodeCharFunction [none, none, none]
          [.localGet l9, .ret] = .ok [.localGet 12, .ret] := by
        simp only [FirTalos.instructions, FirTalos.instruction, hL9,
          Bind.bind, Except.bind, pure, Except.pure]
      exact FirTalos.ResidentArrayReads.instructions_append
        (FirTalos.ResidentArrayReads.instructions_append
          (FirTalos.ResidentArrayReads.instructions_append
            (FirTalos.ResidentArrayReads.instructions_append
              (FirTalos.ResidentArrayReads.instructions_append hHead (hSymLoad _ 1 l6 9 hL6))
              (hSymCont _ l6 9 hL6))
            (hSymLoad _ 2 l7 10 hL7))
          (hSymCont _ l7 10 hL7)) hRet
    have hD4 : FirTalos.instructions sm ResidentString.decodeCharFunction [none, none, none, none] symDec4 =
        .ok dec4Code := by
      have hHead : FirTalos.instructions sm ResidentString.decodeCharFunction [none, none, none, none]
          [.localGet l5, .i32Const .uint32 7, .i32And, .localSet l9] =
          .ok [.localGet 8, .const 7, .and, .localSet 12] := by
        simp only [FirTalos.instructions, FirTalos.instruction, hL5, hL9,
          Bind.bind, Except.bind, pure, Except.pure]
      have hRet : FirTalos.instructions sm ResidentString.decodeCharFunction [none, none, none, none]
          [.localGet l9, .ret] = .ok [.localGet 12, .ret] := by
        simp only [FirTalos.instructions, FirTalos.instruction, hL9,
          Bind.bind, Except.bind, pure, Except.pure]
      exact FirTalos.ResidentArrayReads.instructions_append
        (FirTalos.ResidentArrayReads.instructions_append
          (FirTalos.ResidentArrayReads.instructions_append
            (FirTalos.ResidentArrayReads.instructions_append
              (FirTalos.ResidentArrayReads.instructions_append
                (FirTalos.ResidentArrayReads.instructions_append
                  (FirTalos.ResidentArrayReads.instructions_append hHead (hSymLoad _ 1 l6 9 hL6))
                  (hSymCont _ l6 9 hL6))
                (hSymLoad _ 2 l7 10 hL7))
              (hSymCont _ l7 10 hL7))
            (hSymLoad _ 3 l8 11 hL8))
          (hSymCont _ l8 11 hL8)) hRet
    have hPre : FirTalos.instructions sm ResidentString.decodeCharFunction []
        [.localGet p0, .call (.declaration ResidentString.validateName),
         .localGet p1, .call (.declaration ResidentNumeric.validateNaturalName),
         .localGet p1, .call (.declaration ResidentNumeric.naturalLowName), .localSet l1,
         .localGet p1, .call (.declaration ResidentNumeric.naturalHighName), .localSet l2,
         .localGet l2, .i32Const .uint32 0, .i32Eq, .i32Const .uint32 0, .i32Eq,
         .ifElse [.unreachable] [],
         .localGet p0, .call (.declaration ResidentString.byteLengthName), .localSet l0] =
        .ok [.localGet 0, .call valIdx, .localGet 1, .call natValIdx,
             .localGet 1, .call natLowIdx, .localSet 4,
             .localGet 1, .call natHighIdx, .localSet 5,
             .localGet 5, .const 0, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
             .localGet 0, .call lenIdx, .localSet 3] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hP0, hP1, hL0, hL1, hL2,
        hValIdx, hNatValIdx, hNatLowIdx, hNatHighIdx, hLenIdx,
        Bind.bind, Except.bind, pure, Except.pure]
    have hPost : FirTalos.instructions sm ResidentString.decodeCharFunction []
        [.localGet l5, .call (.declaration ResidentString.utf8WidthName), .localSet l4,
         .localGet l4, .i32Const .uint32 1, .i32Eq,
         .ifElse [.localGet l5, .ret]
           [.localGet l4, .i32Const .uint32 2, .i32Eq,
            .ifElse symDec2
              [.localGet l4, .i32Const .uint32 3, .i32Eq,
               .ifElse symDec3
                 [.localGet l4, .i32Const .uint32 4, .i32Eq,
                  .ifElse symDec4 [.unreachable]]]]] =
        .ok [.localGet 8, .call widthIdx, .localSet 7,
             .localGet 7, .const 1, .eq,
             .iff 0 0 [.localGet 8, .ret]
               [.localGet 7, .const 2, .eq,
                .iff 0 0 dec2Code
                  [.localGet 7, .const 3, .eq,
                   .iff 0 0 dec3Code
                     [.localGet 7, .const 4, .eq,
                      .iff 0 0 dec4Code [.unreachable]]]]] := by
      simp only [FirTalos.instructions, FirTalos.instruction, hL4, hL5, hWidthIdx,
        hD2, hD3, hD4, Bind.bind, Except.bind, pure, Except.pure]
    rw [hBodyRaw]
    exact FirTalos.ResidentArrayReads.instructions_append
      (FirTalos.ResidentArrayReads.instructions_append hPre (hSymLoad _ 0 l5 8 hL5)) hPost
  obtain ⟨hBody, hParams, hResults, hLocals⟩ := adapted_body_of_same same hAdapt hBodySpec
  have hParams3 : adapted.params.length = 3 := by rw [hParams]; rfl
  have hResults1 : adapted.results.length = 1 := by rw [hResults]; rfl
  have hLocZero : adapted.locals.map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [hLocals]; rfl
  have hIdxLtBA : idx < str.toByteArray.size := by
    by_contra hGe
    have hGe' : ¬ idx < str.utf8ByteSize := hGe
    simp [ByteArray.utf8DecodeChar?, hGe'] at hDecOk
  have hIdxLt : idx < (stringUtf8Bytes str).length := by
    rwa [← string_toByteArray_size]
  have hB0Eq : str.toByteArray[idx] = (stringUtf8Bytes str)[idx]'hIdxLt :=
    string_toByteArray_getElem str hIdxLtBA
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams3, Wasm.Function.toLocals, hLocZero,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_assoc, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, Nat.reduceAdd, show (0 : Nat) < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hValRuns [])
  rintro b1 _ ⟨hB1, rfl⟩; rw [hB1]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, show (1 : Nat) < 3 by decide, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hNatValRuns [])
  rintro b2 _ ⟨hB2, rfl⟩; rw [hB2]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, show (1 : Nat) < 3 by decide, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hNatLowRuns [])
  rintro b3 _ ⟨hB3, rfl⟩; rw [hB3]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((4 : Nat) < 3) by decide, show (4 : Nat) < 13 by decide, ↓reduceIte,
    show (4 : Nat) - 3 = 1 by decide, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_localGet_cons, Wasm.Locals.get, show (1 : Nat) < 3 by decide,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hNatHighRuns [])
  rintro b4 _ ⟨hB4, rfl⟩; rw [hB4]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    Nat.reduceAdd, show ¬ ((5 : Nat) < 3) by decide, show (5 : Nat) < 13 by decide, ↓reduceIte,
    show (5 : Nat) - 3 = 2 by decide, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, show ¬ ((1 : UInt32) = 0) by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd,
    show (0 : Nat) < 3 by decide, ↓reduceIte, List.getElem?_cons_zero]
  apply Wasm.wp_call_tw (hLenRuns [])
  rintro b5 _ ⟨hB5, rfl⟩; rw [hB5]
  rw [Wasm.wp_localSet_cons]
  simp only [Wasm.Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd,
    show ¬ ((3 : Nat) < 3) by decide, show (3 : Nat) < 13 by decide, ↓reduceIte,
    Nat.sub_self, List.set_cons_zero]
  refine wp_loadDecodeByte (off := 0) (targetIdx := 8) memRel (by simp) rfl rfl (by omega)
    hAux1 hNoWrap (by omega) (by decide) hBytes ?_
  simp only [List.set_cons_succ, List.set_cons_zero, Nat.add_zero]
  rw [Wasm.wp_localGet_cons]
  simp only [Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd,
    show ¬ ((8 : Nat) < 3) by decide, show (8 : Nat) < 13 by decide, ↓reduceIte,
    show (8 : Nat) - 3 = 5 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero]
  set b0 := (stringUtf8Bytes str)[idx]'hIdxLt
  apply Wasm.wp_call_tw (hWidthRuns b0.toUInt32 [])
  rintro b6 _ ⟨hB6, rfl⟩; rw [hB6]
  rw [Wasm.wp_localSet_cons]
  simp only [Wasm.Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd,
    show ¬ ((7 : Nat) < 3) by decide, show (7 : Nat) < 13 by decide, ↓reduceIte,
    show (7 : Nat) - 3 = 4 by decide, List.set_cons_succ, List.set_cons_zero,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  have hCases := utf8DecodeChar?_cases hIdxLtBA
  have hB0Eq' : str.toByteArray[idx]'hIdxLtBA = b0 := hB0Eq
  cases hFirst : ByteArray.utf8DecodeChar?.parseFirstByte b0 with
  | invalid =>
      exfalso
      have hDecNone : str.toByteArray.utf8DecodeChar? idx = none :=
        hCases.1 ((congrArg ByteArray.utf8DecodeChar?.parseFirstByte hB0Eq').trans hFirst)
      rw [hDecNone] at hDecOk; cases hDecOk
  | done =>
      have hW1 : utf8LeadingWidth b0.toUInt32 = 1 := parseFirstByte_done_width b0 hFirst
      have hValEq : (str.decodeChar idx hDecOk).val = b0.toUInt32 := by
        have hFirstBA : ByteArray.utf8DecodeChar?.parseFirstByte (str.toByteArray[idx]'hIdxLtBA) = .done :=
          (congrArg ByteArray.utf8DecodeChar?.parseFirstByte hB0Eq').trans hFirst
        have hEq := hCases.2.1 hFirstBA
        unfold String.decodeChar ByteArray.utf8DecodeChar
        have hSome : (ByteArray.utf8DecodeChar?.assemble₁ (str.toByteArray[idx]'hIdxLtBA) hFirstBA).isSome = true :=
          hEq ▸ hDecOk
        rw [option_get_congr hDecOk hSome hEq]
        simp only [ByteArray.utf8DecodeChar?.assemble₁, Option.get_some]
        exact congrArg UInt8.toUInt32 hB0Eq'
      simp only [hW1, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.reduceAdd, show ¬ ((8 : Nat) < 3) by decide, show (8 : Nat) < 13 by decide,
        show (8 : Nat) - 3 = 5 by decide, Wasm.wp_ret_cons, hValEq,
        FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams3, hResults1]
  | oneMore =>
      have hW2 : utf8LeadingWidth b0.toUInt32 = 2 := parseFirstByte_oneMore_width b0 hFirst
      have hCaseEq := hCases.2.2.1 ((congrArg ByteArray.utf8DecodeChar?.parseFirstByte hB0Eq').trans hFirst)
      have hLt1BA : idx + 1 < str.toByteArray.size := by
        by_contra hGe
        rw [dite_eq_right hGe] at hCaseEq
        rw [hCaseEq] at hDecOk; cases hDecOk
      have hLt1 : idx + 1 < (stringUtf8Bytes str).length := by rwa [← string_toByteArray_size]
      have hB1Eq : str.toByteArray[idx + 1]'hLt1BA = (stringUtf8Bytes str)[idx + 1]'hLt1 :=
        string_toByteArray_getElem str hLt1BA
      set b1 := (stringUtf8Bytes str)[idx + 1]'hLt1
      have hValEq : (str.decodeChar idx hDecOk).val =
          ByteArray.utf8DecodeChar?.assemble₂Unchecked b0 b1 := by
        have hEq : str.toByteArray.utf8DecodeChar? idx =
            ByteArray.utf8DecodeChar?.assemble₂ b0 b1 := by
          rw [hCaseEq, dite_eq_left hLt1BA]
          exact congrArg₂ ByteArray.utf8DecodeChar?.assemble₂ hB0Eq' hB1Eq
        unfold String.decodeChar ByteArray.utf8DecodeChar
        have hSome : (ByteArray.utf8DecodeChar?.assemble₂ b0 b1).isSome = true := hEq ▸ hDecOk
        rw [option_get_congr hDecOk hSome hEq]
        exact assemble2_get_val hSome
      simp only [hW2, show ¬ ((2 : UInt32) = 1) by decide, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.reduceAdd, show ¬ ((7 : Nat) < 3) by decide, show (7 : Nat) < 13 by decide, ↓reduceIte,
        show (7 : Nat) - 3 = 4 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [dec2Code, List.cons_append, List.append_assoc, Wasm.wp_localGet_cons,
        Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd,
        show ¬ ((8 : Nat) < 3) by decide, show (8 : Nat) < 13 by decide, ↓reduceIte,
        show (8 : Nat) - 3 = 5 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_const_cons, Wasm.wp_and_cons]
      rw [Wasm.wp_localSet_cons]
      simp only [Wasm.Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd,
        show ¬ ((12 : Nat) < 3) by decide, show (12 : Nat) < 13 by decide, ↓reduceIte,
        show (12 : Nat) - 3 = 9 by decide, List.set_cons_succ, List.set_cons_zero]
      refine wp_loadDecodeByte (off := 1) (targetIdx := 9) memRel (by simp) rfl rfl (by omega)
        hAux1 hNoWrap hLt1 (by decide) hBytes ?_
      simp only [List.set_cons_succ, List.set_cons_zero]
      refine wp_appendContinuationByte (byteIdx := 9) (by simp) (by simp) (by omega) rfl rfl ?_
      simp only [List.set_cons_succ, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd,
        show ¬ ((12 : Nat) < 3) by decide, show (12 : Nat) < 13 by decide, ↓reduceIte,
        show (12 : Nat) - 3 = 9 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_ret_cons]
      have hResEq : ((63 &&& b1.toUInt32) + scale64 (31 &&& b0.toUInt32)) =
          (str.decodeChar idx hDecOk).val := by
        rw [UInt32.add_comm, UInt32.and_comm 63, UInt32.and_comm 31, assemble2_eq_scale64, hValEq]
      rw [hResEq]
      simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams3, hResults1]
  | twoMore =>
      have hW3 : utf8LeadingWidth b0.toUInt32 = 3 := parseFirstByte_twoMore_width b0 hFirst
      have hCaseEq := hCases.2.2.2.1 ((congrArg ByteArray.utf8DecodeChar?.parseFirstByte hB0Eq').trans hFirst)
      have hLt2BA : idx + 2 < str.toByteArray.size := by
        by_contra hGe
        rw [dite_eq_right hGe] at hCaseEq
        rw [hCaseEq] at hDecOk; cases hDecOk
      have hLt1BA : idx + 1 < str.toByteArray.size := by omega
      have hLt1 : idx + 1 < (stringUtf8Bytes str).length := by rwa [← string_toByteArray_size]
      have hLt2 : idx + 2 < (stringUtf8Bytes str).length := by rwa [← string_toByteArray_size]
      have hB1Eq : str.toByteArray[idx + 1]'hLt1BA = (stringUtf8Bytes str)[idx + 1]'hLt1 :=
        string_toByteArray_getElem str hLt1BA
      have hB2Eq : str.toByteArray[idx + 2]'hLt2BA = (stringUtf8Bytes str)[idx + 2]'hLt2 :=
        string_toByteArray_getElem str hLt2BA
      set b1 := (stringUtf8Bytes str)[idx + 1]'hLt1
      set b2 := (stringUtf8Bytes str)[idx + 2]'hLt2
      have hValEq : (str.decodeChar idx hDecOk).val =
          ByteArray.utf8DecodeChar?.assemble₃Unchecked b0 b1 b2 := by
        have hEq : str.toByteArray.utf8DecodeChar? idx =
            ByteArray.utf8DecodeChar?.assemble₃ b0 b1 b2 := by
          rw [hCaseEq, dite_eq_left hLt2BA]
          exact congrArg (fun x => ByteArray.utf8DecodeChar?.assemble₃ x _ _) hB0Eq' |>.trans
            (congrArg (fun x => ByteArray.utf8DecodeChar?.assemble₃ b0 x _) hB1Eq |>.trans
              (congrArg (ByteArray.utf8DecodeChar?.assemble₃ b0 b1) hB2Eq))
        unfold String.decodeChar ByteArray.utf8DecodeChar
        have hSome : (ByteArray.utf8DecodeChar?.assemble₃ b0 b1 b2).isSome = true := hEq ▸ hDecOk
        rw [option_get_congr hDecOk hSome hEq]
        exact assemble3_get_val hSome
      simp only [hW3, show ¬ ((3 : UInt32) = 1) by decide, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.reduceAdd, show ¬ ((7 : Nat) < 3) by decide, show (7 : Nat) < 13 by decide, ↓reduceIte,
        show (7 : Nat) - 3 = 4 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_const_cons, Wasm.wp_eq_cons, show ¬ ((3 : UInt32) = 2) by decide]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.reduceAdd, show ¬ ((7 : Nat) < 3) by decide, show (7 : Nat) < 13 by decide, ↓reduceIte,
        show (7 : Nat) - 3 = 4 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [dec3Code, List.cons_append, List.append_assoc, Wasm.wp_localGet_cons,
        Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd,
        show ¬ ((8 : Nat) < 3) by decide, show (8 : Nat) < 13 by decide, ↓reduceIte,
        show (8 : Nat) - 3 = 5 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_const_cons, Wasm.wp_and_cons]
      rw [Wasm.wp_localSet_cons]
      simp only [Wasm.Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd,
        show ¬ ((12 : Nat) < 3) by decide, show (12 : Nat) < 13 by decide, ↓reduceIte,
        show (12 : Nat) - 3 = 9 by decide, List.set_cons_succ, List.set_cons_zero]
      refine wp_loadDecodeByte (off := 1) (targetIdx := 9) memRel (by simp) rfl rfl (by omega)
        hAux1 hNoWrap hLt1 (by decide) hBytes ?_
      simp only [List.set_cons_succ, List.set_cons_zero]
      refine wp_appendContinuationByte (byteIdx := 9) (by simp) (by simp) (by omega) rfl rfl ?_
      simp only [List.set_cons_succ, List.set_cons_zero]
      refine wp_loadDecodeByte (off := 2) (targetIdx := 10) memRel (by simp) rfl rfl (by omega)
        hAux1 hNoWrap hLt2 (by decide) hBytes ?_
      simp only [List.set_cons_succ, List.set_cons_zero]
      refine wp_appendContinuationByte (byteIdx := 10) (by simp) (by simp) (by omega) rfl rfl ?_
      simp only [List.set_cons_succ, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd,
        show ¬ ((12 : Nat) < 3) by decide, show (12 : Nat) < 13 by decide, ↓reduceIte,
        show (12 : Nat) - 3 = 9 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_ret_cons]
      have hResEq : ((63 &&& b2.toUInt32) +
          scale64 ((63 &&& b1.toUInt32) + scale64 (15 &&& b0.toUInt32))) =
          (str.decodeChar idx hDecOk).val := by
        rw [UInt32.add_comm (63 &&& b2.toUInt32), UInt32.add_comm (63 &&& b1.toUInt32),
          UInt32.and_comm 63, UInt32.and_comm 63, UInt32.and_comm 15, assemble3_eq_scale64, hValEq]
      rw [hResEq]
      simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams3, hResults1]
  | threeMore =>
      have hW4 : utf8LeadingWidth b0.toUInt32 = 4 := parseFirstByte_threeMore_width b0 hFirst
      have hCaseEq := hCases.2.2.2.2 ((congrArg ByteArray.utf8DecodeChar?.parseFirstByte hB0Eq').trans hFirst)
      have hLt3BA : idx + 3 < str.toByteArray.size := by
        by_contra hGe
        rw [dite_eq_right hGe] at hCaseEq
        rw [hCaseEq] at hDecOk; cases hDecOk
      have hLt1BA : idx + 1 < str.toByteArray.size := by omega
      have hLt2BA : idx + 2 < str.toByteArray.size := by omega
      have hLt1 : idx + 1 < (stringUtf8Bytes str).length := by rwa [← string_toByteArray_size]
      have hLt2 : idx + 2 < (stringUtf8Bytes str).length := by rwa [← string_toByteArray_size]
      have hLt3 : idx + 3 < (stringUtf8Bytes str).length := by rwa [← string_toByteArray_size]
      have hB1Eq : str.toByteArray[idx + 1]'hLt1BA = (stringUtf8Bytes str)[idx + 1]'hLt1 :=
        string_toByteArray_getElem str hLt1BA
      have hB2Eq : str.toByteArray[idx + 2]'hLt2BA = (stringUtf8Bytes str)[idx + 2]'hLt2 :=
        string_toByteArray_getElem str hLt2BA
      have hB3Eq : str.toByteArray[idx + 3]'hLt3BA = (stringUtf8Bytes str)[idx + 3]'hLt3 :=
        string_toByteArray_getElem str hLt3BA
      set b1 := (stringUtf8Bytes str)[idx + 1]'hLt1
      set b2 := (stringUtf8Bytes str)[idx + 2]'hLt2
      set b3 := (stringUtf8Bytes str)[idx + 3]'hLt3
      have hValEq : (str.decodeChar idx hDecOk).val =
          ByteArray.utf8DecodeChar?.assemble₄Unchecked b0 b1 b2 b3 := by
        have hEq : str.toByteArray.utf8DecodeChar? idx =
            ByteArray.utf8DecodeChar?.assemble₄ b0 b1 b2 b3 := by
          rw [hCaseEq, dite_eq_left hLt3BA]
          exact congrArg (fun x => ByteArray.utf8DecodeChar?.assemble₄ x _ _ _) hB0Eq' |>.trans
            (congrArg (fun x => ByteArray.utf8DecodeChar?.assemble₄ b0 x _ _) hB1Eq |>.trans
              (congrArg (fun x => ByteArray.utf8DecodeChar?.assemble₄ b0 b1 x _) hB2Eq |>.trans
                (congrArg (ByteArray.utf8DecodeChar?.assemble₄ b0 b1 b2) hB3Eq)))
        unfold String.decodeChar ByteArray.utf8DecodeChar
        have hSome : (ByteArray.utf8DecodeChar?.assemble₄ b0 b1 b2 b3).isSome = true := hEq ▸ hDecOk
        rw [option_get_congr hDecOk hSome hEq]
        exact assemble4_get_val hSome
      simp only [hW4, show ¬ ((4 : UInt32) = 1) by decide, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.reduceAdd, show ¬ ((7 : Nat) < 3) by decide, show (7 : Nat) < 13 by decide, ↓reduceIte,
        show (7 : Nat) - 3 = 4 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_const_cons, Wasm.wp_eq_cons, show ¬ ((4 : UInt32) = 2) by decide]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.reduceAdd, show ¬ ((7 : Nat) < 3) by decide, show (7 : Nat) < 13 by decide, ↓reduceIte,
        show (7 : Nat) - 3 = 4 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_const_cons, Wasm.wp_eq_cons, show ¬ ((4 : UInt32) = 3) by decide]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ ((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        Nat.reduceAdd, show ¬ ((7 : Nat) < 3) by decide, show (7 : Nat) < 13 by decide, ↓reduceIte,
        show (7 : Nat) - 3 = 4 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [dec4Code, List.cons_append, List.append_assoc, Wasm.wp_localGet_cons,
        Wasm.Locals.get, List.length_cons, List.length_nil, Nat.reduceAdd,
        show ¬ ((8 : Nat) < 3) by decide, show (8 : Nat) < 13 by decide, ↓reduceIte,
        show (8 : Nat) - 3 = 5 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_const_cons, Wasm.wp_and_cons]
      rw [Wasm.wp_localSet_cons]
      simp only [Wasm.Locals.set?, List.length_cons, List.length_nil, Nat.reduceAdd,
        show ¬ ((12 : Nat) < 3) by decide, show (12 : Nat) < 13 by decide, ↓reduceIte,
        show (12 : Nat) - 3 = 9 by decide, List.set_cons_succ, List.set_cons_zero]
      refine wp_loadDecodeByte (off := 1) (targetIdx := 9) memRel (by simp) rfl rfl (by omega)
        hAux1 hNoWrap hLt1 (by decide) hBytes ?_
      simp only [List.set_cons_succ, List.set_cons_zero]
      refine wp_appendContinuationByte (byteIdx := 9) (by simp) (by simp) (by omega) rfl rfl ?_
      simp only [List.set_cons_succ, List.set_cons_zero]
      refine wp_loadDecodeByte (off := 2) (targetIdx := 10) memRel (by simp) rfl rfl (by omega)
        hAux1 hNoWrap hLt2 (by decide) hBytes ?_
      simp only [List.set_cons_succ, List.set_cons_zero]
      refine wp_appendContinuationByte (byteIdx := 10) (by simp) (by simp) (by omega) rfl rfl ?_
      simp only [List.set_cons_succ, List.set_cons_zero]
      refine wp_loadDecodeByte (off := 3) (targetIdx := 11) memRel (by simp) rfl rfl (by omega)
        hAux1 hNoWrap hLt3 (by decide) hBytes ?_
      simp only [List.set_cons_succ, List.set_cons_zero]
      refine wp_appendContinuationByte (byteIdx := 11) (by simp) (by simp) (by omega) rfl rfl ?_
      simp only [List.set_cons_succ, List.set_cons_zero, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, Nat.reduceAdd,
        show ¬ ((12 : Nat) < 3) by decide, show (12 : Nat) < 13 by decide, ↓reduceIte,
        show (12 : Nat) - 3 = 9 by decide, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_ret_cons]
      have hResEq : ((63 &&& b3.toUInt32) +
          scale64 ((63 &&& b2.toUInt32) +
            scale64 ((63 &&& b1.toUInt32) + scale64 (7 &&& b0.toUInt32)))) =
          (str.decodeChar idx hDecOk).val := by
        rw [UInt32.add_comm (63 &&& b3.toUInt32), UInt32.add_comm (63 &&& b2.toUInt32),
          UInt32.add_comm (63 &&& b1.toUInt32),
          UInt32.and_comm 63, UInt32.and_comm 63, UInt32.and_comm 63, UInt32.and_comm 7,
          assemble4_eq_scale64, hValEq]
      rw [hResEq]
      simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hParams3, hResults1]

/-- Callees required by `String.decodeChar`. -/
def stringDecodeCharDeps : List Fir.Wasm.Function :=
  ResidentString.utf8WidthFunction :: stringGetUTF8ByteDeps

private theorem scalarTable_stringDecodeChar_nonLeaf :
    ∀ args c, scalarTable ``String.decodeChar args = some c → ∀ o, c ≠ .leaf o := by
  intro args c hTbl o
  change (fn3? fun (s : String) (idx : Nat) (_ : Gone) =>
    if h : (s.toByteArray.utf8DecodeChar? idx).isSome = true then some (s.decodeChar idx h) else none)
    args = some c at hTbl
  match args with
  | [c0, c1, c2] =>
      unfold fn3? at hTbl
      cases h0 : (Leaf.read c0 : Option String) with
      | none => simp [h0] at hTbl
      | some s =>
          cases h1 : (Leaf.read c1 : Option Nat) with
          | none => simp [h0, h1] at hTbl
          | some idx =>
              cases h2 : (Leaf.read c2 : Option Gone) with
              | none => simp [h0, h1, h2] at hTbl
              | some _ =>
                  simp only [h0, h1, h2, Bind.bind, Option.bind] at hTbl
                  by_cases hOk : (s.toByteArray.utf8DecodeChar? idx).isSome = true
                  · simp only [hOk, ↓reduceDIte, Pure.pure, Option.some.injEq] at hTbl
                    rw [← hTbl]; intro hE; cases hE
                  · simp [hOk] at hTbl
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hTbl

/-- **Binary `ScalarHelperOperation` for `String.decodeChar`:**
Handles all 1-, 2-, 3-, and 4-byte UTF-8 sequences and both immediate and 1-limb heap `Nat`
indices over `canonicalNatLiveTarget`, with zero memory modifications. -/
theorem stringDecodeChar_operation {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (kept : Kept art.linked.functions stringDecodeCharDeps)
    (hExt : OrdinaryExternalImport hosted l ``String.decodeChar) :
    ScalarHelperOperation art hosted
      (canonicalNatLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``String.decodeChar l ResidentString.decodeCharFunction := by
  intro rows decoded hosts d _ resolved imp srcImp srcAt impAt key i actual adapted
    same hAdapt hFunc g hStart R ends store V view full z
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
    name := ``String.decodeChar
    signature := srcImp.signature
    paramTypes := types.params
    resultType := types.result
    isPanicCore := types.isPanicCore }
  have hOrd : op.isPanicCore = false := hExt.2 srcImp types srcAt key hTypes
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hEmitted : Emitted (translated art.linked rows) := translated_emitted d
  have hImpResLen : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, hResEq]; rfl
  obtain ⟨valIdx, hValIdx⟩ := callIndex_of_same_contains (callee := ResidentString.validateName) same hAdapt (by decide)
  obtain ⟨natValIdx, hNatValIdx⟩ := callIndex_of_same_contains (callee := ResidentNumeric.validateNaturalName) same hAdapt (by decide)
  obtain ⟨natLowIdx, hNatLowIdx⟩ := callIndex_of_same_contains (callee := ResidentNumeric.naturalLowName) same hAdapt (by decide)
  obtain ⟨natHighIdx, hNatHighIdx⟩ := callIndex_of_same_contains (callee := ResidentNumeric.naturalHighName) same hAdapt (by decide)
  obtain ⟨lenIdx, hLenIdx⟩ := callIndex_of_same_contains (callee := ResidentString.byteLengthName) same hAdapt (by decide)
  obtain ⟨widthIdx, hWidthIdx⟩ := callIndex_of_same_contains (callee := ResidentString.utf8WidthName) same hAdapt (by decide)
  obtain ⟨acVal, adVal, sameVal, hAdaptVal, hFuncVal⟩ :=
    kept_func_at (f := ResidentString.validateFunction) d kept
      (by simp [stringDecodeCharDeps, stringGetUTF8ByteDeps]) hValIdx
  obtain ⟨acLen, adLen, sameLen, hAdaptLen, hFuncLen⟩ :=
    kept_func_at (f := ResidentString.byteLengthFunction) d kept
      (by simp [stringDecodeCharDeps, stringGetUTF8ByteDeps]) hLenIdx
  obtain ⟨acW, adW, sameW, hAdaptW, hFuncW⟩ :=
    kept_func_at (f := ResidentString.utf8WidthFunction) d kept
      (by simp [stringDecodeCharDeps]) hWidthIdx
  obtain ⟨acC, adC, sameC, hAdaptC, hFuncC⟩ :=
    kept_func_at (f := ResidentNumeric.validateNaturalFunction) d kept
      (by simp [stringDecodeCharDeps, stringGetUTF8ByteDeps]) hNatValIdx
  obtain ⟨acL, adL, sameL, hAdaptL, hFuncL⟩ :=
    kept_func_at (f := ResidentNumeric.naturalLowFunction) d kept
      (by simp [stringDecodeCharDeps, stringGetUTF8ByteDeps]) hNatLowIdx
  obtain ⟨acH, adH, sameH, hAdaptH, hFuncH⟩ :=
    kept_func_at (f := ResidentNumeric.naturalHighFunction) d kept
      (by simp [stringDecodeCharDeps, stringGetUTF8ByteDeps]) hNatHighIdx
  obtain ⟨expIdx, hExpIdx⟩ := callIndex_of_same_contains (callee := ResidentString.expectedAllocationName) sameVal hAdaptVal (by decide)
  obtain ⟨acExp, adExp, sameExp, hAdaptExp, hFuncExp⟩ :=
    kept_func_at (f := ResidentString.expectedAllocationFunction) d kept
      (by simp [stringDecodeCharDeps, stringGetUTF8ByteDeps]) hExpIdx
  refine operation_helper hClosed hEmitted hFunc impAt hHostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    refine .inl ?_
    obtain ⟨lanes, res, mem', w', ev, hDec, hTgt, hResTy, hVs, hA'⟩ :=
      externalFn_return_decomp (store.pinned rel) hOrd ran
    have hLive : CanonicalNatLiveCall mod (ClosureTables.ofModule hosted.symbolic) ``String.decodeChar
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
      by_contra hNot
      dsimp only [op] at hTgt
      simp only [canonicalNatLiveTarget, hNot, ↓reduceIte] at hTgt
      cases hTgt
    have hScalar : scalarExternalTarget mod ``String.decodeChar
        (lanes.toArray.map ConcreteValue.ofLaneValue)
        a.host.runtime.heap a.host.runtime.world = .ok res mem' w' ev := by
      dsimp only [op] at hTgt
      rw [canonicalNatLiveTarget, ite_eq_left hLive] at hTgt
      exact hTgt
    obtain ⟨_, dDecl, cArgs, cRes, hFindD, _, _, hContentsAt, hTbl, _, _, hAns⟩ :=
      scalarExternalTarget_ok_decomp hScalar
    obtain ⟨q, hSpec, am, hQName, hWf, hLiveArgs, hMemRel, hCanon, hCanonNat, hVals⟩ := hLive
    obtain ⟨_, dWf, hFindWf, _, hParamsWf, _, _, _, _, hBind⟩ := hWf
    rw [← hQName] at hFindWf
    cases hFindD.symm.trans hFindWf
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLiveArgs mem) hBind hVals
    rw [← hParamsWf] at hContentsAt
    rw [hSameArgs.1] at hContentsAt
    change (fn3? fun (s : String) (idx : Nat) (_ : Gone) =>
      if h : (s.toByteArray.utf8DecodeChar? idx).isSome = true then some (s.decodeChar idx h) else none)
      cArgs = some cRes at hTbl
    match cArgs with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hTbl
    | [c0, c1, c2] =>
        unfold fn3? at hTbl
        cases hR0 : (Leaf.read c0 : Option String) with
        | none => simp [hR0] at hTbl
        | some str =>
            cases hR1 : (Leaf.read c1 : Option Nat) with
            | none => simp [hR0, hR1] at hTbl
            | some idx =>
                cases hR2 : (Leaf.read c2 : Option Gone) with
                | none => simp [hR0, hR1, hR2] at hTbl
                | some _ =>
                    simp only [hR0, hR1, hR2, Bind.bind, Option.bind] at hTbl
                    by_cases hDecOk : (str.toByteArray.utf8DecodeChar? idx).isSome = true
                    · simp only [hDecOk, ↓reduceDIte, Pure.pure, Option.some.injEq] at hTbl
                      have hC0 : c0 = .leaf (.string str) := by
                        cases c0 with
                        | leaf o => cases o <;> simp [Leaf.read] at hR0; subst hR0; rfl
                        | _ => simp [Leaf.read] at hR0
                      subst hC0
                      have hCRes : cRes = .scalar (.uint32 (str.decodeChar idx hDecOk).val) := by
                        rw [← hTbl]; rfl
                      rw [hCRes] at hAns
                      simp only [answer, lane, TargetReply.ok.injEq] at hAns
                      obtain ⟨rfl, rfl, rfl, rfl⟩ := hAns
                      obtain ⟨v0, v1, v2, hQList, hContent0, hContent1, _⟩ := list_mapM_eq_triple
                        (by simpa [contents] using hContentsAt)
                      have hQArr : q.args = #[v0, v1, v2] :=
                        Array.toList_inj.mp (by simpa using hQList)
                      have hLanesLen : lanes.length = 3 := by
                        have h := hVals.1; rw [hQArr] at h; simpa using h
                      obtain ⟨l0, l1, l2, rfl⟩ : ∃ l0 l1 l2, lanes = [l0, l1, l2] := by
                        match lanes with
                        | [l0, l1, l2] => exact ⟨l0, l1, l2, rfl⟩
                        | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLanesLen
                      obtain ⟨k0, k1, k2, a0, a1, a2, _, hArgsEq, hDec0, hDec1, hDec2⟩ :=
                        decodePhysicalLanes_triple hDec
                      subst hArgsEq
                      have hVal0 : SpecValueRel am (ConcreteValue.ofLaneValue l0) v0 := by
                        have h := hVals.2 0 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
                      have hVal1 : SpecValueRel am (ConcreteValue.ofLaneValue l1) v1 := by
                        have h := hVals.2 1 (by simp) (by rw [hQArr]; simp); simpa [hQArr] using h
                      have hAlive0 : LiveValue hSpec v0 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                      have hAlive1 : LiveValue hSpec v1 := LiveArgs.value hLiveArgs (by rw [hQArr]; simp)
                      obtain ⟨t, hMemT, hMirr⟩ := store.mirror rel
                      have hHeapT := hMirr.heapRel hMemRel.1 hMemRel.2.blocks
                      have hCanonT := canonicalFrom_mirrors hMirr hMemRel.1 hMemRel.2.blocks hCanon
                      have hCanonNatT := canonicalOneLimbNaturals_mirrors hMirr hMemRel.1 hMemRel.2.blocks hCanonNat
                      have hFin : heapBase ≤ linkedReportFinish art.linked := by
                        show heapBase ≤ linkedReportFinish art.linked; rw [hStart.finish]; decide
                      obtain ⟨addr, loc, cell, hdr, rfl, _, map, _, atC, liveC, objC, readT, extT, rcC, objRel⟩ :=
                        string_from_liveCall_arg hHeapT hAlive0 hVal0 hContent0
                      have hGeBase : heapBase ≤ addr.value := by
                        obtain ⟨a', m', _, hdrS, readS, _, _, _⟩ := hMemRel.1.live loc cell atC liveC
                        cases map.symm.trans m'; have := hMirr.above readS; omega
                      have hA0 : a0 = .i32 (UInt32.ofNat addr.value) := decodePhysicalLane_word32 hDec0
                      subst hA0
                      have hObjRel := objRel
                      simp only [ObjectRel, objC] at objRel
                      have hAux1 : hdr.aux1.toNat = (stringUtf8Bytes str).length := objRel.2.2.1
                      have hCur := hHeapT.frontier.cursorInBounds
                      have hSzLe := hMemT.size_le
                      have hNoWrap : addr.value + headerBytes + (stringUtf8Bytes str).length ≤ UInt32.size := by
                        have := objRel.2.2.2.2.2.1; omega
                      have hIdxLtBA : idx < str.toByteArray.size := by
                        by_contra hGe
                        have hGe' : ¬ idx < str.utf8ByteSize := hGe
                        simp [ByteArray.utf8DecodeChar?, hGe'] at hDecOk
                      have hIdxLt : idx < (stringUtf8Bytes str).length := by
                        rwa [← string_toByteArray_size]
                      have hIdxLt32 : idx < UInt32.size := by
                        have : headerBytes = 32 := rfl; omega
                      have hBaseT : ∀ loc cell a' hdr', hSpec[loc]? = some cell → cell.live = true →
                          am loc = some a' → t.readLiveHeader a' = .ok hdr' → heapBase ≤ a'.value := by
                        intro loc' cell' a' _ hAt' hLive' hMap' _
                        obtain ⟨a'', m'', _, hdrS, readS, _, _, _⟩ := hMemRel.1.live loc' cell' hAt' hLive'
                        cases hMap'.symm.trans m''
                        have := hMirr.above readS; omega
                      have hNat1 := nat_from_liveCall_arg hHeapT hAlive1 hVal1 hContent1 hR1
                      obtain ⟨posW, hL1, hNatCalls⟩ :=
                        naturalCalls_of_liveNat32 hMemT hCanonT hCanonNatT hBaseT hNat1 hIdxLt32
                          sameC sameH sameL hAdaptC hAdaptH hAdaptL
                          (by rw [hClosed]; rfl) (by rw [hClosed]; rfl) (by rw [hClosed]; rfl)
                          (by rw [hClosed]; exact hFuncC) (by rw [hClosed]; exact hFuncH)
                          (by rw [hClosed]; exact hFuncL)
                      subst hL1
                      have hA1 : a1 = .i32 (UInt32.ofNat posW.value) := decodePhysicalLane_word32 hDec1
                      subst hA1
                      have hNatValRuns := hNatCalls.check
                      have hNatHighRuns := hNatCalls.high
                      have hNatLowRuns := hNatCalls.low
                      have hExpRuns : ∀ (n : UInt32) st, n.toNat + (headerBytes + target.heapAlignment - 1) < UInt32.size →
                          TerminatesWith {} (translated art.linked rows) expIdx b (.i32 n :: st)
                            (fun final values => final = b ∧
                              values = .i32 (UInt32.ofNat (align8 (headerBytes + n.toNat))) :: st) :=
                        fun n st hNW => expectedAllocation_runs sameExp hAdaptExp
                          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncExp) hNW
                      have hValRuns : ∀ st, TerminatesWith {} (translated art.linked rows) valIdx b
                          (.i32 (UInt32.ofNat addr.value) :: st)
                          (fun final values => final = b ∧ values = st) :=
                        fun st => stringValidate_runs hMemT hCanonT hGeBase atC liveC objC map readT
                          rcC hObjRel sameVal hAdaptVal hExpIdx hExpRuns
                          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncVal)
                      have hLenRuns : ∀ st, TerminatesWith {} (translated art.linked rows) lenIdx b
                          (.i32 (UInt32.ofNat addr.value) :: st)
                          (fun final values => final = b ∧ values = .i32 hdr.aux1 :: st) :=
                        fun st => stringByteLength_runs hMemT sameLen hAdaptLen
                          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncLen) readT
                      have hWidthRuns : ∀ (byte0 : UInt32) st,
                          TerminatesWith {} (translated art.linked rows) widthIdx b (.i32 byte0 :: st)
                            (fun final values => final = b ∧ values = .i32 (utf8LeadingWidth byte0) :: st) :=
                        fun byte0 st => stringUtf8Width_runs sameW hAdaptW
                          (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFuncW)
                      have hRuns := stringDecodeChar_runs (tail := tail) (erasedVal := a2) hDecOk
                        hMemT same hAdapt hValIdx hNatValIdx hNatLowIdx hNatHighIdx hLenIdx hWidthIdx
                        hValRuns hNatValRuns hNatLowRuns hNatHighRuns hLenRuns hWidthRuns
                        hAux1 hNoWrap objRel.2.2.2.2.2.2
                        (by rw [hClosed]; rfl) (by rw [hClosed]; exact hFunc)
                      have hPostRel : R a' b := by
                        rw [hA']
                        refine store.response rel rfl rfl ?_
                        refine canonicalNatLive_observe_none ?_
                        exact hostedServices_observe_scalar_none hOrd hScalar
                      refine terminatesWith_mono hRuns ?_
                      rintro final values ⟨rfl, rfl⟩
                      refine ⟨?_, hPostRel⟩
                      simp only [hVs, hImpResLen, List.take_succ_cons, List.take_zero,
                        List.cons_append, List.nil_append, ConcreteValue.toLaneValue,
                        physicalOfLane, Word32.ofUInt32]
                      have hOfNatVal : UInt32.ofNat (str.decodeChar idx hDecOk).val.toNat =
                          (str.decodeChar idx hDecOk).val := UInt32.ofNat_toNat
                      rw [hOfNatVal]
                    · simp [hDecOk] at hTbl
  · intro a a' b args tail msg rel trapped ended
    have hNoEx := canonicalNatLiveTarget_noExhaust (mod := mod)
      (tables := ClosureTables.ofModule hosted.symbolic)
      (scalarExternalTarget_noExhaust_of_nonLeaf (mod := mod) (name := ``String.decodeChar)
        (fun args c hTbl _ o => scalarTable_stringDecodeChar_nonLeaf args c hTbl o))
    exact absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) hOrd hNoEx trapped)

/-! ## Section 4: Helper structural invariants, `ResidentLinker` shipping, and placement -/

section StructuralHelpers

open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

/-! ### 4A. Decidable checkers for `Still` and `Calls`, and `externalName` helper/free proofs -/

mutual
private def isStillInst : Fir.Wasm.Instruction → Bool
  | .globalGet _ _ => false
  | .globalSet _ _ => false
  | .block _ body => isStillList body
  | .loop _ body => isStillList body
  | .ifElse a b => isStillList a && isStillList b
  | _ => true

private def isStillList : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: is => isStillInst i && isStillList is
end

mutual
private theorem still_of_isStillInst (i : Fir.Wasm.Instruction) (h : isStillInst i = true) :
    ∀ ρ, reglOne ρ i = i := by
  cases i with
  | globalGet _ _ => simp [isStillInst] at h
  | globalSet _ _ => simp [isStillInst] at h
  | block l b =>
      simp only [isStillInst] at h
      intro ρ; rw [reglOne, still_of_isStillList b h ρ]
  | loop l b =>
      simp only [isStillInst] at h
      intro ρ; rw [reglOne, still_of_isStillList b h ρ]
  | ifElse a b =>
      simp only [isStillInst, Bool.and_eq_true] at h
      intro ρ; rw [reglOne, still_of_isStillList a h.1 ρ, still_of_isStillList b h.2 ρ]
  | _ => intro ρ; rw [reglOne] <;> simp

private theorem still_of_isStillList (p : List Fir.Wasm.Instruction) (h : isStillList p = true) :
    Still p := by
  cases p with
  | nil => exact Still.nil
  | cons i is =>
      simp only [isStillList, Bool.and_eq_true] at h
      exact Still.cons (still_of_isStillInst i h.1) (still_of_isStillList is h.2)
end

mutual
private def hasRuntimeCallOne : Fir.Wasm.Instruction → Bool
  | .call (.runtime _) => true
  | .block _ b => hasRuntimeCall b
  | .loop _ b => hasRuntimeCall b
  | .ifElse a b => hasRuntimeCall a || hasRuntimeCall b
  | _ => false

private def hasRuntimeCall : List Fir.Wasm.Instruction → Bool
  | [] => false
  | i :: is => hasRuntimeCallOne i || hasRuntimeCall is
end

mutual
private def declCallsOne : Fir.Wasm.Instruction → List Name
  | .call (.declaration n) => [n]
  | .block _ b => declCalls b
  | .loop _ b => declCalls b
  | .ifElse a b => declCalls a ++ declCalls b
  | _ => []

private def declCalls : List Fir.Wasm.Instruction → List Name
  | [] => []
  | i :: is => declCallsOne i ++ declCalls is
end

mutual
private theorem callsOne_of_declCalls {P : Name → Prop} (i : Fir.Wasm.Instruction)
    (hNoRt : hasRuntimeCallOne i = false) (hAll : ∀ n ∈ declCallsOne i, P n) :
    CallsOne P i := by
  cases i with
  | call t =>
      cases t with
      | declaration n =>
          rw [CallsOne]
          exact hAll n (by simp [declCallsOne])
      | runtime op =>
          simp [hasRuntimeCallOne] at hNoRt
  | block l b =>
      rw [CallsOne]
      exact calls_of_declCalls b (by simpa [hasRuntimeCallOne] using hNoRt)
        (fun n hn => hAll n (by simpa [declCallsOne] using hn))
  | loop l b =>
      rw [CallsOne]
      exact calls_of_declCalls b (by simpa [hasRuntimeCallOne] using hNoRt)
        (fun n hn => hAll n (by simpa [declCallsOne] using hn))
  | ifElse a b =>
      rw [CallsOne]
      simp only [hasRuntimeCallOne, Bool.or_eq_false_iff] at hNoRt
      exact ⟨calls_of_declCalls a hNoRt.1 (fun n hn => hAll n (by simp [declCallsOne, hn])),
             calls_of_declCalls b hNoRt.2 (fun n hn => hAll n (by simp [declCallsOne, hn]))⟩
  | _ => rw [CallsOne] <;> simp

private theorem calls_of_declCalls {P : Name → Prop} (p : List Fir.Wasm.Instruction)
    (hNoRt : hasRuntimeCall p = false) (hAll : ∀ n ∈ declCalls p, P n) :
    Calls P p := by
  cases p with
  | nil => rw [Calls]; trivial
  | cons i is =>
      rw [Calls]
      simp only [hasRuntimeCall, Bool.or_eq_false_iff] at hNoRt
      exact ⟨callsOne_of_declCalls i hNoRt.1 (fun n hn => hAll n (by simp [declCalls, hn])),
             calls_of_declCalls is hNoRt.2 (fun n hn => hAll n (by simp [declCalls, hn]))⟩
end

private theorem replace_dot_head (s : String) (c : Char)
    (hHead : s.toList[0]? = some c) (hNe : c ≠ '.') :
    (s.replace "." "_").toList[0]? = some c := by
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  have : String.Slice.Pattern.Model.LawfulToForwardSearcherModel ".".toSlice :=
    String.Slice.Pattern.Model.ForwardSliceSearcher.lawfulToForwardSearcherModel (by decide)
  have hValid : String.Slice.Pattern.Model.IsValidSearchFrom ".".toSlice s.toSlice.startPos
      (String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice).toList :=
    String.Slice.Pattern.Model.LawfulToForwardSearcherModel.isValidSearchFrom_toList
      (pat := ".".toSlice) s.toSlice
  have hFoldPrefix : ∀ (f : String → String.Slice.Pattern.SearchStep s.toSlice → String),
      (∀ acc st, acc.toList[0]? = some c → (f acc st).toList[0]? = some c) →
      ∀ (steps : List (String.Slice.Pattern.SearchStep s.toSlice)) (acc : String),
        acc.toList[0]? = some c → (steps.foldl f acc).toList[0]? = some c := by
    intro f hf steps
    induction steps with
    | nil => intro acc h; exact h
    | cons st rest ih => intro acc h; exact ih (f acc st) (hf acc st h)
  generalize hStartEq : s.toSlice.startPos = startP at hValid
  generalize (String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice).toList = steps at hValid ⊢
  cases hValid with
  | endPos =>
    exfalso
    have hPos : s.toSlice.startPos.offset = s.toSlice.endPos.offset :=
      congrArg String.Slice.Pos.offset hStartEq
    have hSz : s.utf8ByteSize = 0 := by
      have h1 : s.toSlice.utf8ByteSize = 0 := by
        simpa [String.Slice.startPos, String.Slice.endPos] using hPos.symm
      simpa using h1
    have hS : s = "" := String.utf8ByteSize_eq_zero_iff.mp hSz
    simp [hS] at hHead
  | matched hMatch _ =>
    exfalso
    subst hStartEq
    obtain ⟨t₁, t₂, hSp, _⟩ :=
      String.Slice.Pattern.Model.ForwardSliceSearcher.isLongestMatchAt_iff_splits.mp hMatch
    have hT1 : t₁ = "" := by
      have := hSp.offset_eq_rawEndPos
      simpa [String.Slice.startPos] using this.symm
    have hEq : s = "." ++ t₂ := by
      have hC := hSp.eq_append
      simp [hT1] at hC
      exact hC
    rw [hEq, String.toList_append] at hHead
    simp at hHead
    exact hNe hHead.symm
  | @mismatched rest _ endP hLt _ _ =>
    subst hStartEq
    rw [List.foldl_cons]
    refine hFoldPrefix _ ?_ rest _ ?_
    · intro acc st h
      have hLen : 0 < acc.toList.length := (List.getElem?_eq_some_iff.mp h).1
      cases st with
      | matched _ _ =>
        change (acc ++ "_").toList[0]? = some c
        rw [String.toList_append, List.getElem?_append_left hLen, h]
      | rejected start stop =>
        change (acc ++ (s.toSlice.slice! start stop).copy).toList[0]? = some c
        rw [String.toList_append, List.getElem?_append_left hLen, h]
    · have hSp := endP.splits
      have hCopy : (s.toSlice.slice! s.toSlice.startPos endP).copy = (s.toSlice.sliceTo endP).copy := by
        simp [String.Slice.slice!]; rfl
      change ("" ++ (s.toSlice.slice! s.toSlice.startPos endP).copy).toList[0]? = some c
      rw [hCopy, String.empty_append]
      have hT1Ne : (s.toSlice.sliceTo endP).copy ≠ "" := by
        intro hEmpty
        have hOff : endP.offset = s.toSlice.startPos.offset := by
          rw [hSp.offset_eq_rawEndPos, hEmpty]; rfl
        have hLtOff : s.toSlice.startPos.offset < endP.offset := hLt
        rw [hOff] at hLtOff
        exact Nat.lt_irrefl _ hLtOff
      have hT1Len : 0 < (s.toSlice.sliceTo endP).copy.toList.length := by
        cases hL : (s.toSlice.sliceTo endP).copy.toList with
        | nil => exact absurd (String.toList_eq_nil_iff.mp hL) hT1Ne
        | cons _ _ => simp
      have hS : s = (s.toSlice.sliceTo endP).copy ++ (s.toSlice.sliceFrom endP).copy := by simp
      rw [hS, String.toList_append, List.getElem?_append_left hT1Len] at hHead
      exact hHead

section NameHead
open private Lean.Name.needsNoEscape Lean.Name.toStringWithSep.maybeEscape from Init.Data.ToString.Name

private theorem maybeEscape_id_eq (s : String) (hPos : 0 < s.utf8ByteSize)
    (hFirst : Lean.isIdFirst s.front = true)
    (hRest : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (b : Bool) :
    Lean.Name.toStringWithSep.maybeEscape b s false = s := by
  have hSub : (s.toRawSubstring.drop 1).all Lean.isIdRest = true := by
    unfold Substring.Raw.all
    rw [String.Slice.all_bool_eq]
    exact hRest
  unfold Lean.Name.toStringWithSep.maybeEscape
  cases b
  · rfl
  · simp only [↓reduceIte, Lean.Name.escapePart, hPos, ↓reduceDIte, Bool.not_false,
      Lean.Name.needsNoEscape, hFirst, hSub, Bool.and_self, Bool.or_true, Option.getD_some]

private theorem toStringWithSep_head_str {p : Lean.Name} {s : String} {b : Bool} {c : Char}
    (hp : p ≠ .anonymous)
    (hHead : (Lean.Name.toStringWithSep "." b p (fun _ => false)).toList[0]? = some c) :
    (Lean.Name.toStringWithSep "." b (.str p s) (fun _ => false)).toList[0]? = some c := by
  have hStep : Lean.Name.toStringWithSep "." b (.str p s) (fun _ => false) =
      Lean.Name.toStringWithSep "." b p (fun _ => false) ++ "." ++
      Lean.Name.toStringWithSep.maybeEscape b s false := by
    cases p with
    | anonymous => exact absurd rfl hp
    | str _ _ => simp [Lean.Name.toStringWithSep]
    | num _ _ => simp [Lean.Name.toStringWithSep]
  rw [hStep, String.toList_append, String.toList_append]
  have hLen : 0 < (Lean.Name.toStringWithSep "." b p (fun _ => false)).toList.length :=
    (List.getElem?_eq_some_iff.mp hHead).1
  rw [List.getElem?_append_left (by simp), List.getElem?_append_left hLen, hHead]

private theorem name_toString_head_two (s1 s2 : String) (c : Char)
    (hPos : 0 < s1.utf8ByteSize)
    (hFirst : Lean.isIdFirst s1.front = true)
    (hRest : ((s1.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hHead : s1.toList[0]? = some c) :
    (Lean.Name.str (Lean.Name.str .anonymous s1) s2).toString.toList[0]? = some c := by
  unfold Lean.Name.toString Lean.Name.toStringWithToken
  apply toStringWithSep_head_str (by simp)
  have hBase : ∀ b, Lean.Name.toStringWithSep "." b (.str .anonymous s1) (fun _ => false) = s1 :=
    maybeEscape_id_eq s1 hPos hFirst hRest
  rw [hBase]
  exact hHead

private theorem name_toString_head_three (s1 s2 s3 : String) (c : Char)
    (hPos : 0 < s1.utf8ByteSize)
    (hFirst : Lean.isIdFirst s1.front = true)
    (hRest : ((s1.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hHead : s1.toList[0]? = some c) :
    (Lean.Name.str (Lean.Name.str (Lean.Name.str .anonymous s1) s2) s3).toString.toList[0]? = some c := by
  unfold Lean.Name.toString Lean.Name.toStringWithToken
  apply toStringWithSep_head_str (by simp)
  apply toStringWithSep_head_str (by simp)
  have hBase : ∀ b, Lean.Name.toStringWithSep "." b (.str .anonymous s1) (fun _ => false) = s1 :=
    maybeEscape_id_eq s1 hPos hFirst hRest
  rw [hBase]
  exact hHead

private theorem name_head_String (s : String) :
    (Lean.Name.str (Lean.Name.str .anonymous "String") s).toString.toList[0]? = some 'S' :=
  name_toString_head_two "String" s 'S' (by decide) (by decide) (by decide +kernel) (by decide)

private theorem name_head_String_three (s2 s3 : String) :
    (Lean.Name.str (Lean.Name.str (Lean.Name.str .anonymous "String") s2) s3).toString.toList[0]? = some 'S' :=
  name_toString_head_three "String" s2 s3 'S' (by decide) (by decide) (by decide +kernel) (by decide)

private theorem name_head_ByteArray (s : String) :
    (Lean.Name.str (Lean.Name.str .anonymous "ByteArray") s).toString.toList[0]? = some 'B' :=
  name_toString_head_two "ByteArray" s 'B' (by decide) (by decide) (by decide +kernel) (by decide)

private theorem name_head_Nat (s : String) :
    (Lean.Name.str (Lean.Name.str .anonymous "Nat") s).toString.toList[0]? = some 'N' :=
  name_toString_head_two "Nat" s 'N' (by decide) (by decide) (by decide +kernel) (by decide)

private theorem name_head_Int (s : String) :
    (Lean.Name.str (Lean.Name.str .anonymous "Int") s).toString.toList[0]? = some 'I' :=
  name_toString_head_two "Int" s 'I' (by decide) (by decide) (by decide +kernel) (by decide)

private theorem name_head_Array (s : String) :
    (Lean.Name.str (Lean.Name.str .anonymous "Array") s).toString.toList[0]? = some 'A' :=
  name_toString_head_two "Array" s 'A' (by decide) (by decide) (by decide +kernel) (by decide)

end NameHead

private theorem extName_char8 (d : Name) (c : Char)
    (hHead : d.toString.toList[0]? = some c) (hNe : c ≠ '.') :
    ("fir_ext_" ++ d.toString.replace "." "_").toList[8]? = some c := by
  rw [String.toList_append, List.getElem?_append_right (by decide)]
  exact replace_dot_head d.toString c hHead hNe

private theorem boundsFunctions_names_list :
    (ResidentArray.boundsFunctions none).toList.map (·.name) =
      [ResidentArray.externalName `Array.get!InternalBorrowed,
       ResidentArray.externalName `Array.get!Internal,
       ResidentArray.externalName `Array.set!,
       ResidentArray.externalName `Array.get!InternalBorrowed,
       ResidentArray.externalName `Array.get!Internal,
       ResidentArray.externalName `Array.set!] := rfl

private theorem extName_isHelper_and_free (d : Name) (c : Char)
    (hHead : d.toString.toList[0]? = some c)
    (hNotDot : c ≠ '.') (hNotN : c ≠ 'N') (hNotI : c ≠ 'I') (hNotA : c ≠ 'A') :
    isHelper (ResidentNumeric.externalName d) = true ∧ Free (ResidentNumeric.externalName d) := by
  have h8 : ("fir_ext_" ++ d.toString.replace "." "_").toList[8]? = some c :=
    extName_char8 d c hHead hNotDot
  have hNumList : ResidentNumeric.externalDeclarations.toList =
      [`Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub, `Int.add,
       `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg, `Int.decEq, `Int.decLe] := rfl
  have hNumHead : ∀ x ∈ ResidentNumeric.externalDeclarations,
      x.toString.toList[0]? = some 'N' ∨ x.toString.toList[0]? = some 'I' := by
    intro x hx
    have hx' : x ∈ ResidentNumeric.externalDeclarations.toList := Array.mem_toList_iff.mpr hx
    rw [hNumList] at hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (name_head_Int _)
    · exact .inr (name_head_Int _)
    · exact .inr (name_head_Int _)
    · exact .inr (name_head_Int _)
    · exact .inl (name_head_Nat _)
    · exact .inl (name_head_Nat _)
    · exact .inl (name_head_Nat _)
    · exact .inr (name_head_Int _)
    · exact .inl (name_head_Nat _)
    · exact .inl (name_head_Nat _)
    · exact .inr (name_head_Int _)
    · exact .inr (name_head_Int _)
    · exact .inr (name_head_Int _)
    · exact .inr (name_head_Int _)
  have hArrList := boundsFunctions_names_list
  have hPrefix : "fir_".toList.isPrefixOf ("fir_ext_" ++ d.toString.replace "." "_").toList = true := by
    rw [String.toList_append]; simp [List.isPrefixOf]
  have hNotNum : !(ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).contains
      (ResidentNumeric.externalName d) = true := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hMem
    have hEx := Array.contains_iff_exists_mem_beq.mp hMem
    obtain ⟨y, hy, hEq⟩ := hEx
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hy
    have hEqN := eq_of_beq hEq
    unfold ResidentNumeric.externalName Name.mkSimple at hEqN
    injection hEqN with _ hStr
    have h8' : ("fir_ext_" ++ x.toString.replace "." "_").toList[8]? = some c := by
      change (toString "fir_ext_" ++ toString (x.toString.replace "." "_")).toList[8]? = some c
      rw [← hStr]; exact h8
    rcases hNumHead x hx with hN | hI
    · have := extName_char8 x 'N' hN (by decide)
      rw [h8'] at this; exact hNotN (Option.some.inj this)
    · have := extName_char8 x 'I' hI (by decide)
      rw [h8'] at this; exact hNotI (Option.some.inj this)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold isHelper ResidentNumeric.externalName Name.mkSimple
    rw [Bool.and_eq_true]
    exact ⟨hPrefix, hNotNum⟩
  · intro hEq
    unfold ResidentNumeric.externalName ResidentAllocator.rewindName Name.mkSimple at hEq
    injection hEq with _ hStr
    have h4 : ("fir_ext_" ++ d.toString.replace "." "_").toList[4]? = some 'e' := by
      rw [String.toList_append]; rfl
    have h4' : ("fir_ext_" ++ d.toString.replace "." "_").toList[4]? = some 'h' := by
      change (toString "fir_ext_" ++ toString (d.toString.replace "." "_")).toList[4]? = some 'h'
      rw [hStr]; rfl
    rw [h4] at h4'; cases h4'
  · intro hEq
    unfold ResidentNumeric.externalName ResidentPanicReport.appendBoundsName Name.mkSimple at hEq
    injection hEq with _ hStr
    have h4 : ("fir_ext_" ++ d.toString.replace "." "_").toList[4]? = some 'e' := by
      rw [String.toList_append]; rfl
    have h4' : ("fir_ext_" ++ d.toString.replace "." "_").toList[4]? = some 'p' := by
      change (toString "fir_ext_" ++ toString (d.toString.replace "." "_")).toList[4]? = some 'p'
      rw [hStr]; rfl
    rw [h4] at h4'; cases h4'
  · intro f hf hEq
    have hInMap : f.name ∈ ResidentArray.boundsFunctions.toList.map (·.name) :=
      List.mem_map_of_mem (Array.mem_toList_iff.mpr hf)
    rw [hArrList] at hInMap
    have hExA : ∃ x, f.name = ResidentArray.externalName x ∧ x.toString.toList[0]? = some 'A' := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hInMap
      rcases hInMap with h | h | h | h | h | h <;> exact ⟨_, h, name_head_Array _⟩
    obtain ⟨x, hFx, hA⟩ := hExA
    rw [hFx] at hEq
    unfold ResidentArray.externalName ResidentNumeric.externalName Name.mkSimple at hEq
    injection hEq with _ hStr
    have h8' : ("fir_ext_" ++ x.toString.replace "." "_").toList[8]? = some c := by
      change (toString "fir_ext_" ++ toString (x.toString.replace "." "_")).toList[8]? = some c
      rw [hStr]; exact h8
    have := extName_char8 x 'A' hA (by decide)
    rw [h8'] at this; exact hNotA (Option.some.inj this)

private theorem simpleFir_isHelper_and_free (s : String) (c : Char)
    (hPref : "fir_".toList.isPrefixOf s.toList = true)
    (h4 : s.toList[4]? = some c) (hNeE : c ≠ 'e') (hNeH : c ≠ 'h') (hNeP : c ≠ 'p') :
    isHelper (Name.mkSimple s) = true ∧ Free (Name.mkSimple s) := by
  have hNumChar4 : ((ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).all fun n =>
      match n with | .str .anonymous t => t.toList[4]? == some 'e' | _ => false) = true := by
    decide +kernel
  have hArrChar4 : (ResidentArray.boundsFunctions.all fun f =>
      match f.name with | .str .anonymous t => t.toList[4]? == some 'e' | _ => false) = true := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold isHelper
    rw [Bool.and_eq_true]
    refine ⟨hPref, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hMem
    have hAll := Array.all_eq_true_iff_forall_mem.mp hNumChar4 (.str .anonymous s) (by simpa using hMem)
    dsimp only at hAll
    have hE := beq_iff_eq.mp hAll
    rw [h4] at hE; exact hNeE (Option.some.inj hE)
  · intro hEq
    unfold ResidentAllocator.rewindName Name.mkSimple at hEq
    injection hEq with _ hStr
    have hH : s.toList[4]? = some 'h' := by rw [hStr]; rfl
    rw [h4] at hH; exact hNeH (Option.some.inj hH)
  · intro hEq
    unfold ResidentPanicReport.appendBoundsName Name.mkSimple at hEq
    injection hEq with _ hStr
    have hP : s.toList[4]? = some 'p' := by rw [hStr]; rfl
    rw [h4] at hP; exact hNeP (Option.some.inj hP)
  · intro f hf hEq
    have hAll := Array.all_eq_true_iff_forall_mem.mp hArrChar4 f hf
    rw [hEq] at hAll
    dsimp only [Name.mkSimple] at hAll
    have hE := beq_iff_eq.mp hAll
    rw [h4] at hE; exact hNeE (Option.some.inj hE)

private theorem byteArrayExtName_facts (d : Name) (hB : d.toString.toList[0]? = some 'B') :
    isHelper (ResidentByteArray.externalName d) = true ∧ Free (ResidentByteArray.externalName d) :=
  extName_isHelper_and_free d 'B' hB (by decide) (by decide) (by decide) (by decide)

private theorem stringExtName_facts (d : Name) (hS : d.toString.toList[0]? = some 'S') :
    isHelper (ResidentString.externalName d) = true ∧ Free (ResidentString.externalName d) :=
  extName_isHelper_and_free d 'S' hS (by decide) (by decide) (by decide) (by decide)

private theorem allocOneLimb_isHelper : isHelper ResidentNumeric.allocateOneLimbName = true :=
  (simpleFir_isHelper_and_free "fir_numeric_allocate_one_limb" 'n' (by decide) (by decide)
    (by decide) (by decide) (by decide)).1

private theorem numericValidate_facts :
    isHelper ResidentNumeric.validateNaturalName = true ∧ Free ResidentNumeric.validateNaturalName :=
  simpleFir_isHelper_and_free "fir_numeric_validate_natural" 'n' (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem numericLow_facts :
    isHelper ResidentNumeric.naturalLowName = true ∧ Free ResidentNumeric.naturalLowName :=
  simpleFir_isHelper_and_free "fir_numeric_natural_low" 'n' (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem numericHigh_facts :
    isHelper ResidentNumeric.naturalHighName = true ∧ Free ResidentNumeric.naturalHighName :=
  simpleFir_isHelper_and_free "fir_numeric_natural_high" 'n' (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem numericMakeNatural_facts :
    isHelper ResidentNumeric.makeNaturalName = true ∧ Free ResidentNumeric.makeNaturalName :=
  simpleFir_isHelper_and_free "fir_numeric_make_natural" 'n' (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem byteArrayDecodeNat32_facts :
    isHelper ResidentByteArray.decodeNatural32Name = true ∧ Free ResidentByteArray.decodeNatural32Name :=
  simpleFir_isHelper_and_free "fir_byte_array_decode_natural32" 'b' (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem stringExpectedAlloc_facts :
    isHelper ResidentString.expectedAllocationName = true ∧ Free ResidentString.expectedAllocationName :=
  simpleFir_isHelper_and_free "fir_string_expected_allocation" 's' (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem stringValidate_facts :
    isHelper ResidentString.validateName = true ∧ Free ResidentString.validateName :=
  simpleFir_isHelper_and_free "fir_string_validate" 's' (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem stringByteLength_facts :
    isHelper ResidentString.byteLengthName = true ∧ Free ResidentString.byteLengthName :=
  simpleFir_isHelper_and_free "fir_string_byte_length" 's' (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem stringCountLeading_facts :
    isHelper ResidentString.countLeadingName = true ∧ Free ResidentString.countLeadingName :=
  simpleFir_isHelper_and_free "fir_string_count_leading_bytes" 's' (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem stringMakeNat32_facts :
    isHelper ResidentString.makeNatural32Name = true ∧ Free ResidentString.makeNatural32Name :=
  simpleFir_isHelper_and_free "fir_string_make_natural32" 's' (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem stringUtf8Width_facts :
    isHelper ResidentString.utf8WidthName = true ∧ Free ResidentString.utf8WidthName :=
  simpleFir_isHelper_and_free "fir_string_utf8_width" 's' (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Helper package bundling the structural invariants needed by `ResidentLinker`
preservation, dead-code pruning (`Kept`), and panic-report linking (`Free`). -/
structure ReadHelperInvariants (f : Fir.Wasm.Function) : Prop where
  still : Still f.body
  settled : Settled f
  helper : isHelper f.name = true
  free : Free f.name
  real : f.body ≠ []

theorem byteArrayUgetTrusted_calls_empty : Calls (fun _ => False) byteArrayUgetTrusted.body :=
  calls_of_declCalls byteArrayUgetTrusted.body (by decide +kernel) (fun _ h => by cases h)

theorem byteArraySizeTrusted_invariants : ReadHelperInvariants byteArraySizeTrusted := by
  have hf := byteArrayExtName_facts ``ByteArray.size (name_head_ByteArray _)
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls byteArraySizeTrusted.body = [ResidentNumeric.makeNaturalName] := rfl
  rw [hList, List.mem_singleton] at hn
  subst hn
  exact numericMakeNatural_facts.1

theorem byteArrayUgetTrusted_invariants : ReadHelperInvariants byteArrayUgetTrusted := by
  have hf := byteArrayExtName_facts ``ByteArray.uget (name_head_ByteArray _)
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hf.2.1, Calls.imp (fun _ h => h.elim) _ byteArrayUgetTrusted_calls_empty, by decide⟩,
    hf.1, hf.2, by decide⟩

theorem byteArrayDecodeNat32_invariants : ReadHelperInvariants ResidentByteArray.decodeNatural32Function := by
  have hf := byteArrayDecodeNat32_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls ResidentByteArray.decodeNatural32Function.body =
      [ResidentNumeric.validateNaturalName, ResidentNumeric.naturalHighName, ResidentNumeric.naturalLowName] := rfl
  rw [hList] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact numericValidate_facts.1
  · exact numericHigh_facts.1
  · exact numericLow_facts.1

theorem byteArrayGetTrusted_invariants : ReadHelperInvariants byteArrayGetTrusted := by
  have hf := byteArrayExtName_facts ``ByteArray.get (name_head_ByteArray _)
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls byteArrayGetTrusted.body = [ResidentByteArray.decodeNatural32Name] := rfl
  rw [hList, List.mem_singleton] at hn
  subst hn
  exact byteArrayDecodeNat32_facts.1

theorem numericValidate_invariants : ReadHelperInvariants ResidentNumeric.validateNaturalFunction := by
  have hf := numericValidate_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  exact calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

theorem numericLow_invariants : ReadHelperInvariants ResidentNumeric.naturalLowFunction := by
  have hf := numericLow_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  exact calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

theorem numericHigh_invariants : ReadHelperInvariants ResidentNumeric.naturalHighFunction := by
  have hf := numericHigh_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  exact calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

theorem numericMakeNatural_invariants : ReadHelperInvariants ResidentNumeric.makeNaturalFunction := by
  have hf := numericMakeNatural_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls ResidentNumeric.makeNaturalFunction.body =
      [ResidentNumeric.allocateOneLimbName, ResidentNumeric.allocateOneLimbName] := rfl
  rw [hList] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl <;> exact allocOneLimb_isHelper

theorem stringExpectedAlloc_invariants : ReadHelperInvariants ResidentString.expectedAllocationFunction := by
  have hf := stringExpectedAlloc_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  exact calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

theorem stringValidate_invariants : ReadHelperInvariants ResidentString.validateFunction := by
  have hf := stringValidate_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls ResidentString.validateFunction.body = [ResidentString.expectedAllocationName] := rfl
  rw [hList, List.mem_singleton] at hn
  subst hn
  exact stringExpectedAlloc_facts.1

theorem stringByteLength_invariants : ReadHelperInvariants ResidentString.byteLengthFunction := by
  have hf := stringByteLength_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  exact calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

theorem stringCountLeading_invariants : ReadHelperInvariants ResidentString.countLeadingFunction := by
  have hf := stringCountLeading_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  exact calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

theorem stringMakeNat32_invariants : ReadHelperInvariants ResidentString.makeNatural32Function := by
  have hf := stringMakeNat32_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls ResidentString.makeNatural32Function.body = [ResidentNumeric.makeNaturalName] := rfl
  rw [hList, List.mem_singleton] at hn
  subst hn
  exact numericMakeNatural_facts.1

theorem stringUtf8Width_invariants : ReadHelperInvariants ResidentString.utf8WidthFunction := by
  have hf := stringUtf8Width_facts
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  exact calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

theorem stringCompare_invariants : ReadHelperInvariants ResidentString.stringCompareFunction := by
  have hf := stringExtName_facts ``String.compare (name_head_String _)
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls ResidentString.stringCompareFunction.body =
      [ResidentString.validateName, ResidentString.validateName,
       ResidentString.byteLengthName, ResidentString.byteLengthName] := rfl
  rw [hList] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact stringValidate_facts.1
  · exact stringValidate_facts.1
  · exact stringByteLength_facts.1
  · exact stringByteLength_facts.1

theorem stringDecEq_invariants : ReadHelperInvariants ResidentString.stringDecEqFunction := by
  have hf := stringExtName_facts ``String.decEq (name_head_String _)
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls ResidentString.stringDecEqFunction.body =
      [ResidentString.externalName ``String.compare] := rfl
  rw [hList, List.mem_singleton] at hn
  subst hn
  exact (stringExtName_facts ``String.compare (name_head_String _)).1

theorem stringDecidableLT_invariants : ReadHelperInvariants ResidentString.stringDecidableLTFunction := by
  have hf := stringExtName_facts ``String.decidableLT (name_head_String _)
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls ResidentString.stringDecidableLTFunction.body =
      [ResidentString.externalName ``String.compare] := rfl
  rw [hList, List.mem_singleton] at hn
  subst hn
  exact (stringExtName_facts ``String.compare (name_head_String _)).1

theorem stringUtf8ByteSize_invariants : ReadHelperInvariants ResidentString.utf8ByteSizeFunction := by
  have hf := stringExtName_facts ``String.utf8ByteSize (name_head_String _)
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls ResidentString.utf8ByteSizeFunction.body =
      [ResidentString.validateName, ResidentString.byteLengthName, ResidentNumeric.makeNaturalName] := rfl
  rw [hList] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact stringValidate_facts.1
  · exact stringByteLength_facts.1
  · exact numericMakeNatural_facts.1

theorem stringInternalLength_invariants : ReadHelperInvariants ResidentString.lengthFunction := by
  have hf := stringExtName_facts `String.Internal.length (name_head_String_three _ _)
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls ResidentString.lengthFunction.body =
      [ResidentString.validateName, ResidentString.byteLengthName,
       ResidentString.countLeadingName, ResidentString.makeNatural32Name] := rfl
  rw [hList] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact stringValidate_facts.1
  · exact stringByteLength_facts.1
  · exact stringCountLeading_facts.1
  · exact stringMakeNat32_facts.1

theorem stringLength_invariants : ReadHelperInvariants ResidentString.publicLengthFunction := by
  have hf := stringExtName_facts ``String.length (name_head_String _)
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls ResidentString.publicLengthFunction.body =
      [ResidentString.externalName `String.Internal.length] := rfl
  rw [hList, List.mem_singleton] at hn
  subst hn
  exact (stringExtName_facts `String.Internal.length (name_head_String_three _ _)).1

theorem stringGetUTF8Byte_invariants : ReadHelperInvariants ResidentString.getUTF8ByteFunction := by
  have hf := stringExtName_facts ``String.getUTF8Byte (name_head_String _)
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, by decide⟩, hf.1, hf.2, by decide⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls ResidentString.getUTF8ByteFunction.body =
      [ResidentString.validateName, ResidentNumeric.validateNaturalName,
       ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName,
       ResidentString.byteLengthName] := rfl
  rw [hList] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact stringValidate_facts.1
  · exact numericValidate_facts.1
  · exact numericLow_facts.1
  · exact numericHigh_facts.1
  · exact stringByteLength_facts.1

set_option maxRecDepth 2048 in
theorem stringDecodeChar_invariants : ReadHelperInvariants ResidentString.decodeCharFunction := by
  have hf := stringExtName_facts ``String.decodeChar (name_head_String _)
  have hNeNil : ResidentString.decodeCharFunction.body ≠ [] := by
    intro h
    have hL : ResidentString.decodeCharFunction.body.head? = none := by rw [h]; rfl
    change some _ = none at hL
    cases hL
  refine ⟨still_of_isStillList _ (by decide +kernel), ⟨hf.2.1, ?_, rfl⟩, hf.1, hf.2, hNeNil⟩
  refine calls_of_declCalls _ (by decide +kernel) (fun n hn => ?_)
  have hList : declCalls ResidentString.decodeCharFunction.body =
      [ResidentString.validateName, ResidentNumeric.validateNaturalName,
       ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName,
       ResidentString.byteLengthName, ResidentString.utf8WidthName] := rfl
  rw [hList] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact stringValidate_facts.1
  · exact numericValidate_facts.1
  · exact numericLow_facts.1
  · exact numericHigh_facts.1
  · exact stringByteLength_facts.1
  · exact stringUtf8Width_facts.1

/-- Every helper in `fs` satisfies `ReadHelperInvariants` and is preserved as `Kept` across
`ResidentDeadCode.pruneToExports` (no globals to renumber). -/
theorem kept_of_prune_still {m out : Fir.Wasm.Module} {exports : Array Name}
    {fs : List Fir.Wasm.Function}
    (has : Has m.functions fs) (hStill : ∀ f ∈ fs, Still f.body)
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok out) :
    Kept out.functions fs := by
  obtain ⟨live, names, at_, old, new, pruned⟩ := FirTalos.Linker.prune_shape ok
  generalize FirTalos.Linker.place names at_ old new _ = ρ at pruned
  intro f mem ⟨h, there, hName⟩
  obtain ⟨k, inK, sameK⟩ := has f mem
  have thereList : h ∈ out.functions.toList := by simpa using there
  rw [pruned.functions] at thereList
  obtain ⟨h', mem', rfl⟩ := List.mem_map.mp thereList
  have alive := (List.mem_filter.mp mem').2
  refine ⟨{ k with body := regl ρ k.body }, ?_, sameK.name, sameK.params, sameK.results, sameK.locals, ?_⟩
  · have hInOut : { k with body := regl ρ k.body } ∈ out.functions.toList := by
      rw [pruned.functions]
      refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨by simpa using inK, ?_⟩, rfl⟩
      rw [sameK.name, ← hName]; exact alive
    simpa using hInOut
  · rw [sameK.body, hStill f mem ρ]

/-- `ResidentPanicReport.installBounds` and `reserveRange` preserve `Kept` for every helper
list whose names are `Free`. -/
theorem kept_of_panic_report {l out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    {fs : List Fir.Wasm.Function}
    (kept : Kept l.functions fs) (hFree : ∀ f ∈ fs, Free f.name)
    (last : ResidentPanicReport.reserveRange d
      (ResidentPanicReport.installBounds d l) = .ok out) :
    Kept out.functions fs := by
  intro f mem ⟨h, atH, hName⟩
  have free := hFree f mem
  have there : ∃ h ∈ l.functions, h.name = f.name := by
    obtain ⟨k, memK, eqK⟩ := FirTalos.Linker.reserveRange_names last atH
    rcases FirTalos.Linker.installBounds_names memK with bad | ⟨k', memK', eqK'⟩
    · exact absurd ((hName.symm.trans eqK.symm).trans bad) free.2.1
    · exact ⟨k', memK', eqK'.trans (eqK.trans hName)⟩
  obtain ⟨k, atK, sameK⟩ := kept f mem there
  have freeK : Free k.name := sameK.name ▸ free
  exact ⟨k, FirTalos.Linker.reserveRange_keeps last
    (FirTalos.Linker.installBounds_keeps _ _ atK freeK) freeK.1, sameK⟩

/-! ### 4B. `ByteArrayReadHelper` (`ExternalSlots.HelperFacts` and `ExternalSlots.Installs`) -/

/-- The zero-dependency trusted `ByteArray` read helpers (`ByteArray.size` and `ByteArray.uget`),
plugging directly into `ExternalSlots.Installs` and `ExternalSlots.HelperFacts`. -/
def ByteArrayReadHelper (n : Name) (f : Fir.Wasm.Function) : Prop :=
  (n = ``ByteArray.size ∧ f = byteArraySizeTrusted) ∨
  (n = ``ByteArray.uget ∧ f = byteArrayUgetTrusted)

/-- Direct `ExternalSlots.HelperFacts` record for `ByteArray.size` and `ByteArray.uget`
over `liveTarget` (ready for `ExternalSlots.mixed_cache_placement` / `warm_word_placement`). -/
theorem byteArrayRead_helperFacts {mod : Spec.Module} {art : BinaryArtifact} {hosted : HostedArtifact}
    (hDeclSize : ((mod.program.findDecl? ``ByteArray.size).map (·.type)).bind ImpureType.ofExpr? =
      some .tagged)
    (hMkKept : Kept art.linked.functions [ResidentNumeric.makeNaturalFunction])
    (hOrdSize : ∀ k, OrdinaryExternalImport hosted k ``ByteArray.size)
    (hOrdUget : ∀ k, OrdinaryExternalImport hosted k ``ByteArray.uget) :
    HelperFacts ByteArrayReadHelper (fun n => n = ``ByteArray.size ∨ n = ``ByteArray.uget)
      art hosted (liveTarget mod (ClosureTables.ofModule hosted.symbolic) (scalarExternalTarget mod)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n f _ hf
    rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact byteArraySizeTrusted_invariants.free
    · exact byteArrayUgetTrusted_invariants.free
  · intro n f _ hf
    rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact byteArraySizeTrusted_invariants.still
    · exact byteArrayUgetTrusted_invariants.still
  · intro n f _ hf k _
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact byteArraySize_trusted_operation hDeclSize hMkKept (hOrdSize k).1 (hOrdSize k).2
    · exact byteArrayUget_trusted_operation (hOrdUget k).1 (hOrdUget k).2

end StructuralHelpers

/-! ### 4C. `Slots` preservation across non-owning `ResidentLinker.Step` values and installation -/

section SlotLinking
set_option linter.unusedTactic false

private theorem slot_of_rewriter {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction} (w : Rewriter φ) {n t : Name}
    (hCall : φ (.call (.declaration n)) = .call (.declaration t)) (f : Fir.Wasm.Function) :
    Slot n t f { f with body := f.body.map φ } := by
  intro cells
  refine ⟨⟨cells.name, ?_⟩, ?_⟩
  · intro i mem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, b, rfl⟩ := cells.blocks j hj
    exact ⟨l, b.map φ, w.block l b⟩
  · intro j l hAt
    rw [List.getElem?_map, hAt]
    simp only [Option.map_some, w.block, List.map_cons, List.map_nil, hCall]

private theorem slot_of_rewriterMany {ψ : List Fir.Wasm.Instruction → List Fir.Wasm.Instruction}
    {φ : Fir.Wasm.Instruction → List Fir.Wasm.Instruction} (w : RewriterMany ψ φ) {n t : Name}
    (hCall : φ (.call (.declaration n)) = [.call (.declaration t)]) (f : Fir.Wasm.Function) :
    Slot n t f { f with body := ψ f.body } := by
  intro cells
  have hShape : ψ f.body = f.body.map fun i => (φ i).headD i := by
    rw [w.list]
    have key : ∀ p : List Fir.Wasm.Instruction, (∀ i ∈ p, ∃ l b, i = .block l b) →
        p.flatMap φ = p.map fun i => (φ i).headD i := by
      intro p
      induction p with
      | nil => intro _; rfl
      | cons i p ih =>
        intro all
        obtain ⟨l, b, rfl⟩ := all i (by simp)
        rw [List.flatMap_cons, List.map_cons, ih fun j mem => all j (by simp [mem]), w.block]; rfl
    exact key _ cells.blocks
  refine ⟨⟨cells.name, ?_⟩, ?_⟩
  · rw [hShape]
    intro i mem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, b, rfl⟩ := cells.blocks j hj
    exact ⟨l, ψ b, by simp [w.block]⟩
  · intro j l hAt
    rw [hShape, List.getElem?_map, hAt]
    simp only [Option.map_some, w.block, w.list, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hCall, List.headD_cons]

private theorem slots_append {n t : Name} {a b : Array Fir.Wasm.Function} (c : Array Fir.Wasm.Function)
    (h : Slots n t a b) : Slots n t a (b ++ c) := by
  intro i f hAt
  obtain ⟨g, hG, hSlot⟩ := h i f hAt
  exact ⟨g, by rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hG).1]; exact hG, hSlot⟩

private theorem slots_push {n t : Name} {a b : Array Fir.Wasm.Function} (c : Fir.Wasm.Function)
    (h : Slots n t a b) : Slots n t a (b.push c) := by
  rw [Array.push_eq_append]; exact slots_append _ h

private theorem slots_map {n t : Name} {a : Array Fir.Wasm.Function}
    {φ : Fir.Wasm.Function → Fir.Wasm.Function} (h : ∀ f, Slot n t f (φ f)) :
    Slots n t a (a.map φ) :=
  fun i f hAt => ⟨φ f, by rw [Array.getElem?_map, hAt]; rfl, h f⟩

private theorem slots_mapM {ε : Type} {n t : Name} {a b : Array Fir.Wasm.Function}
    {φ : Fir.Wasm.Function → Except ε Fir.Wasm.Function}
    (h : ∀ f g, φ f = .ok g → Slot n t f g) (ok : a.mapM φ = .ok b) : Slots n t a b := by
  intro i f hAt
  have key : ∀ (xs ys : List Fir.Wasm.Function), xs.mapM φ = .ok ys →
      ∀ (i : Nat) f, xs[i]? = some f → ∃ g, ys[i]? = some g ∧ φ f = .ok g := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ hA; simp at hA
    | cons x xs ih =>
      intro ys ok i f hA
      rw [List.mapM_cons] at ok
      obtain ⟨y, hy, ok⟩ := bind_ok ok
      obtain ⟨zs, hz, ok⟩ := bind_ok ok
      cases ok
      cases i with
      | zero => cases hA; exact ⟨y, rfl, hy⟩
      | succ i => exact ih zs hz i f hA
  obtain ⟨g, hG, hEq⟩ := key _ _ (FirTalos.Binary.CompiledAbi.mapM_at ok) i f (by simpa using hAt)
  exact ⟨g, by simpa using hG, h f g hEq⟩

private theorem slots_foldlM {ε α : Type} {n : Name}
    {φ : Array Fir.Wasm.Function → α → Except ε (Array Fir.Wasm.Function)}
    (each : ∀ a x b, φ a x = .ok b → Slots n n a b)
    {xs : Array α} {a b : Array Fir.Wasm.Function} (ok : xs.foldlM φ a = .ok b) :
    Slots n n a b := by
  rw [← Array.foldlM_toList] at ok
  revert a
  induction xs.toList with
  | nil => intro a ok; cases ok; exact .refl _ _
  | cons x xs ih =>
    intro a ok
    rw [List.foldlM_cons] at ok
    obtain ⟨c, first, ok⟩ := bind_ok ok
    exact (each _ _ _ first).trans (ih ok)

private theorem slots_forInOf {ε α σ : Type} {n : Name} (π : σ → Array Fir.Wasm.Function)
    {φ : α → σ → Except ε (ForInStep σ)}
    (each : ∀ x a r, φ x a = .ok r → Slots n n (π a) (π r.value))
    {xs : Array α} {a b : σ} (ok : forIn xs a φ = .ok b) : Slots n n (π a) (π b) := by
  rw [← Array.toArray_toList (xs := xs)] at ok
  simp only [List.forIn_toArray] at ok
  revert a
  induction xs.toList with
  | nil => intro a ok; cases ok; exact .refl _ _
  | cons x xs ih =>
    intro a ok
    rw [List.forIn_cons] at ok
    obtain ⟨r, first, ok⟩ := bind_ok ok
    have one := each _ _ _ first
    cases r with
    | done c => cases ok; exact one
    | yield c => exact one.trans (ih ok)

private theorem slots_forIn {ε α : Type} {n : Name}
    {φ : α → Array Fir.Wasm.Function → Except ε (ForInStep (Array Fir.Wasm.Function))}
    (each : ∀ x a r, φ x a = .ok r → Slots n n a r.value)
    {xs : Array α} {a b : Array Fir.Wasm.Function} (ok : forIn xs a φ = .ok b) :
    Slots n n a b :=
  slots_forInOf id each ok

section CallSiteSlots
open private rewriteInstructions rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentCallSite

private theorem callSite_slot_one {n : Name} {r : Array ResidentCallSite.Rewrite}
    (hAway : ∀ x ∈ r, x.target ≠ .declaration n) {f g : Fir.Wasm.Function}
    (hFg : rewriteFunction r f = .ok g) : Slot n n f g := by
  unfold rewriteFunction at hFg
  obtain ⟨x, first, hFg⟩ := bind_ok hFg
  cases hFg
  have s1 : Slot n n f (ResidentCallSite.refineFunctionLocals r f) := by
    have k := HelperStays.refine_same r f
    intro cells
    exact ⟨⟨by rw [k.name]; exact cells.name, by rw [k.body]; exact cells.blocks⟩,
      fun j l h => by rw [k.body]; exact h⟩
  have s2 : Slot n n (ResidentCallSite.refineFunctionLocals r f) x := by
    have k := FirTalos.Linker.reserveLocals_keeps first
    have hb : x.body = (ResidentCallSite.refineFunctionLocals r f).body := by
      rw [k.body, FirTalos.Linker.subst_keep]
    intro cells
    exact ⟨⟨by rw [k.name]; exact cells.name, by rw [hb]; exact cells.blocks⟩,
      fun j l h => by rw [hb]; exact h⟩
  have s3 : Slot n n x { x with body := rewriteInstructions r x.body } := by
    refine slot_of_rewriterMany (φ := rewriteInstruction r) ?_ ?_ x
    · constructor
      · intros; rw [rewriteInstructions]
      · intros; rw [rewriteInstruction]
      · intros; rw [rewriteInstruction]
      · intros; rw [rewriteInstruction]
      · intro i a b d e; cases i <;> first
          | (exact absurd rfl (a _)) | (exact absurd rfl (b _ _))
          | (exact absurd rfl (d _ _)) | (exact absurd rfl (e _ _))
          | (rw [rewriteInstruction] <;> simp)
    · rw [rewriteInstruction]
      have hNone : r.find? (·.target == .declaration n) = none := by
        rw [Array.find?_eq_none]
        exact fun y hy e => hAway y hy (beq_iff_eq.mp e)
      rw [hNone]
  exact (s1.trans s2).trans s3

private theorem callSite_slots_id {n : Name} {r : Array ResidentCallSite.Rewrite}
    (hAway : ∀ x ∈ r, x.target ≠ .declaration n) {m : Fir.Wasm.Module} {b : Array Fir.Wasm.Function}
    (ok : ResidentCallSite.rewriteModuleFunctions r m = .ok b) : Slots n n m.functions b := by
  unfold ResidentCallSite.rewriteModuleFunctions at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  exact slots_mapM (fun _ _ hFg => callSite_slot_one hAway hFg) ok

end CallSiteSlots

private theorem not_contains_of_not_mem {ds : Array Name} {n : Name} (h : n ∉ ds.toList) :
    ds.contains n = false := by
  rw [Bool.eq_false_iff]
  intro hc
  exact h (Array.mem_toList_iff.mpr (Array.mem_of_contains_eq_true hc))

private theorem not_contains_filter {ds : Array Name} {p : Name → Bool} {n : Name}
    (h : n ∉ ds.toList) : (ds.filter p).contains n = false := by
  apply not_contains_of_not_mem
  intro hm
  exact h (Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hm)).1)

/-- Declaration names outside every non-String, non-ByteArray external linker family
(all two-component `ByteArray.*` and `String.*` read declarations satisfy this). -/
def OutsideOtherFamilies (n : Name) : Prop :=
  (∀ s, n ≠ .str .anonymous s) ∧
  n ≠ ResidentNatMod.declaration ∧
  n ≠ ResidentPlatform.declaration ∧
  n ≠ ResidentName.declaration ∧
  n ≠ ResidentNatShift.declaration ∧
  n ≠ ResidentNatShift.log2Declaration ∧
  n ∉ ResidentScalarBox.externalDeclarations.toList ∧
  n ∉ ResidentNumeric.externalDeclarations.toList ∧
  n ∉ ResidentNatArithmetic.externalDeclarations.toList ∧
  n ∉ ResidentFixedWidth.externalDeclarations.toList ∧
  n ∉ ResidentHash.externalDeclarations.toList ∧
  n ∉ ResidentFallback.externalDeclarations.toList ∧
  n ∉ ResidentFloat.externalDeclarations.toList ∧
  n ∉ ResidentArray.externalDeclarations.toList ∧
  n ∉ ResidentArray.availableExternalDeclarations.toList ∧
  n ∉ ResidentUSize.externalDeclarations.toList ∧
  (∀ x ∈ ResidentRuntime.callSiteRewrites.toList, x.target ≠ .declaration n) ∧
  (∀ x ∈ ResidentNatArithmetic.callSiteRewrites.toList, x.target ≠ .declaration n) ∧
  (∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n) ∧
  (∀ x ∈ ResidentNatShift.callSiteRewrites.toList, x.target ≠ .declaration n) ∧
  (∀ x ∈ ResidentUSize.callSiteRewrites.toList, x.target ≠ .declaration n)

private theorem outsideOtherFamilies_of_check {n : Name}
    (hNonFlat : ∀ s, n ≠ .str .anonymous s)
    (hCheck :
      n != ResidentNatMod.declaration &&
      n != ResidentPlatform.declaration &&
      n != ResidentName.declaration &&
      n != ResidentNatShift.declaration &&
      n != ResidentNatShift.log2Declaration &&
      !ResidentScalarBox.externalDeclarations.contains n &&
      !ResidentNumeric.externalDeclarations.contains n &&
      !ResidentNatArithmetic.externalDeclarations.contains n &&
      !ResidentFixedWidth.externalDeclarations.contains n &&
      !ResidentHash.externalDeclarations.contains n &&
      !ResidentFallback.externalDeclarations.contains n &&
      !ResidentFloat.externalDeclarations.contains n &&
      !ResidentArray.externalDeclarations.contains n &&
      !ResidentArray.availableExternalDeclarations.contains n &&
      !ResidentUSize.externalDeclarations.contains n &&
      (ResidentRuntime.callSiteRewrites.all fun x => x.target != .declaration n) &&
      (ResidentNatArithmetic.callSiteRewrites.all fun x => x.target != .declaration n) &&
      (ResidentArray.trustedCallSiteRewrites.all fun x => x.target != .declaration n) &&
      (ResidentNatShift.callSiteRewrites.all fun x => x.target != .declaration n) &&
      (ResidentUSize.callSiteRewrites.all fun x => x.target != .declaration n) = true) :
    OutsideOtherFamilies n := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩
  have ofNotCont : ∀ {a : Array Name}, a.contains n = false → n ∉ a.toList := by
    intro a hC hM
    have := Array.contains_iff_exists_mem_beq.mpr ⟨n, Array.mem_toList_iff.mp hM, beq_self_eq_true n⟩
    rw [hC] at this; cases this
  have ofAll : ∀ {a : Array ResidentCallSite.Rewrite},
      (a.all fun x => x.target != .declaration n) = true →
      ∀ x ∈ a.toList, x.target ≠ .declaration n := by
    intro a hA x hx
    exact bne_iff_ne.mp (Array.all_eq_true_iff_forall_mem.mp hA x (Array.mem_toList_iff.mp hx))
  exact ⟨hNonFlat, h1, h2, h3, h4, h5, ofNotCont h6, ofNotCont h7, ofNotCont h8, ofNotCont h9,
    ofNotCont h10, ofNotCont h11, ofNotCont h12, ofNotCont h13, ofNotCont h14, ofNotCont h15,
    ofAll h16, ofAll h17, ofAll h18, ofAll h19, ofAll h20⟩

section BigNumSlots
open private internalCallSiteRewrites rewriteInstruction rewriteFunction replacementNames
  from Fir.Wasm.Emit.ResidentBigNumeric

private theorem bigNumeric_slots_id {n : Name} (hNonFlat : ∀ s, n ≠ .str .anonymous s)
    (m : Fir.Wasm.Module) :
    Post (fun out => Slots n n m.functions out.functions) (ResidentBigNumeric.internalize m false) := by
  have hAway : ∀ x ∈ internalCallSiteRewrites, x.target ≠ .declaration n := by
    intro x hx hEq
    have hFlat : ∃ d, x.target = .declaration (ResidentNumeric.externalName d) := by
      simp only [internalCallSiteRewrites, Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨d, hD⟩ := hFlat
    rw [hEq] at hD
    cases hD
    exact hNonFlat _ rfl
  have hRepl : replacementNames.get? n = none := by
    unfold replacementNames
    rw [← Array.foldl_toList]
    have key : ∀ (xs : List Name) (a : Std.HashMap Name Name), a.get? n = none →
        (xs.foldl (fun names d => names.insert (ResidentNumeric.externalName d)
          (ResidentBigNumeric.externalName d)) a).get? n = none := by
      intro xs
      induction xs with
      | nil => intro a h; exact h
      | cons x xs ih =>
        intro a h
        refine ih _ ?_
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        have hNe : ResidentNumeric.externalName x ≠ n := fun hEq => hNonFlat _ hEq.symm
        simpa [hNe] using h
    exact key _ _ (by simp)
  have hRew : ∀ f, Slot n n f (rewriteFunction f) := fun f =>
    slot_of_rewriter (φ := rewriteInstruction replacementNames)
      (by
        constructor
        · intros; rw [rewriteInstruction]
        · intros; rw [rewriteInstruction]
        · intros; rw [rewriteInstruction]
        · intro i a b c d; cases i <;> first
            | (exact absurd rfl (a _)) | (exact absurd rfl (b _ _))
            | (exact absurd rfl (c _ _)) | (exact absurd rfl (d _ _))
            | (rw [rewriteInstruction] <;> simp))
      (by rw [rewriteInstruction, hRepl]) f
  unfold ResidentBigNumeric.internalize
  simp only [Bool.false_eq_true, ite_false]
  repeat' with_reducible first
    | exact Post.throw
    | exact Post.error
    | refine Post.pure ?_
    | refine Post.ok ?_
    | refine Post.ite (fun _ => ?_) (fun _ => ?_)
    | exact Post.throwBind
    | refine Post.pureBind ?_
    | refine Post.keep fun _ _ => ?_
    | split
    | dsimp only
  all_goals
    repeat' first
      | refine slots_append _ ?_
      | refine slots_push _ ?_
      | split
    all_goals
      exact (Post.mapError (P := fun b => Slots n n m.functions b)
        (fun _ => callSite_slots_id hAway) _ (by assumption)).trans (slots_map hRew)

end BigNumSlots

section ScalarBoxSlots
open private installBinding rewriteInstruction from Fir.Wasm.Emit.ResidentScalarBox

private theorem scalarBox_slots_id {n : Name}
    (hNotBox : n ∉ ResidentScalarBox.externalDeclarations.toList)
    (m : Fir.Wasm.Module) (ops : Array RuntimeOp) :
    Post (fun out => Slots n n m.functions out.functions)
      (ResidentScalarBox.internalizeOperations m ops false) := by
  have hInst : ∀ a x b, installBinding a x = .ok b → Slots n n a b := by
    intro a x b ok
    have : Post (fun b => Slots n n a b) (installBinding a x) := by
      unfold installBinding
      repeat' with_reducible first
        | exact Post.throw | exact Post.error | refine Post.pure ?_ | refine Post.ok ?_
        | refine Post.ite (fun _ => ?_) (fun _ => ?_) | exact Post.throwBind
        | refine Post.pureBind ?_ | refine Post.keep fun _ _ => ?_ | split | dsimp only
      all_goals repeat' first | exact Slots.refl _ _ | refine slots_append _ ?_ | refine slots_push _ ?_
    exact this _ ok
  unfold ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ite_false]
  repeat' with_reducible first
    | exact Post.throw | exact Post.error | refine Post.pure ?_ | refine Post.ok ?_
    | refine Post.ite (fun _ => ?_) (fun _ => ?_) | exact Post.throwBind
    | refine Post.pureBind ?_ | refine Post.keep fun _ _ => ?_ | split | dsimp only
  all_goals
    repeat' first | exact Slots.refl _ _ | refine slots_append _ ?_ | refine slots_push _ ?_ | split
    all_goals
      refine Slots.trans (slots_map fun f => slot_of_rewriter ?_ ?_ f) (slots_foldlM hInst (by assumption))
      · constructor
        · intros; rw [rewriteInstruction]
        · intros; rw [rewriteInstruction]
        · intros; rw [rewriteInstruction]
        · intro i a b c d; cases i <;> first
            | (exact absurd rfl (a _)) | (exact absurd rfl (b _ _))
            | (exact absurd rfl (c _ _)) | (exact absurd rfl (d _ _))
            | (rw [rewriteInstruction] <;> simp)
      · rw [rewriteInstruction, not_contains_of_not_mem hNotBox]; rfl

end ScalarBoxSlots

private def slotTarget (ds : Array Name) (ext : Name → Name) (n : Name) : Name :=
  if ds.contains n then ext n else n

section ByteArraySelSlots
open private internalizeSelected rewriteInstruction from Fir.Wasm.Emit.ResidentByteArray

private theorem byteArray_selected_slots {n : Name} (m : Fir.Wasm.Module) (ds : Array Name)
    (c : _) :
    Post (fun out =>
      if ds.contains n then Slots n (ResidentByteArray.externalName n) m.functions out.functions
      else Slots n n m.functions out.functions)
      (internalizeSelected m ds c false) := by
  have hCore : Post (fun out => Slots n (slotTarget ds ResidentByteArray.externalName n) m.functions out.functions)
      (internalizeSelected m ds c false) := by
    unfold internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    repeat' with_reducible first
      | exact Post.throw | exact Post.error | refine Post.pure ?_ | refine Post.ok ?_
      | refine Post.ite (fun _ => ?_) (fun _ => ?_) | exact Post.throwBind
      | refine Post.pureBind ?_ | refine Post.keep fun _ _ => ?_ | split | dsimp only
    all_goals
      refine slots_append _ (slots_map fun f => slot_of_rewriter ?_ ?_ f)
      · constructor
        · intros; rw [rewriteInstruction]
        · intros; rw [rewriteInstruction]
        · intros; rw [rewriteInstruction]
        · intro i a b c d; cases i <;> first
            | (exact absurd rfl (a _)) | (exact absurd rfl (b _ _))
            | (exact absurd rfl (c _ _)) | (exact absurd rfl (d _ _))
            | (rw [rewriteInstruction] <;> simp)
      · unfold slotTarget; cases hC : ds.contains n <;> rw [rewriteInstruction, hC] <;> rfl
  intro out ok
  have h := hCore out ok
  unfold slotTarget at h
  split at h <;> simp_all

private theorem byteArray_selected_has {m out : Fir.Wasm.Module} {ds : Array Name} {c : _}
    {f : Fir.Wasm.Function}
    (ok : internalizeSelected m ds c false = .ok out)
    (hInFor : f ∈ functionsFor c)
    (hSel : (selectedInternalHelperNames ds c ++ ds.map ResidentByteArray.externalName).contains f.name = true) :
    f ∈ out.functions := by
  have : Post (fun out => f ∈ out.functions) (internalizeSelected m ds c false) := by
    unfold internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    repeat' with_reducible first
      | exact Post.throw | exact Post.error | refine Post.pure ?_ | refine Post.ok ?_
      | refine Post.ite (fun _ => ?_) (fun _ => ?_) | exact Post.throwBind
      | refine Post.pureBind ?_ | refine Post.keep fun _ _ => ?_ | split | dsimp only
    all_goals
      exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hInFor, hSel⟩)
  exact this _ ok

end ByteArraySelSlots

section IncSlots
open private rewriteInstruction from Fir.Wasm.Emit.ResidentReferenceCount

private theorem inc_slots_id {n : Name} (m : Fir.Wasm.Module) :
    Post (fun out => Slots n n m.functions out.functions) (ResidentReferenceCount.internalizeIncrements m false) := by
  unfold ResidentReferenceCount.internalizeIncrements
  simp only [Bool.false_eq_true, ite_false]
  repeat' with_reducible first
    | exact Post.throw | exact Post.error | refine Post.pure ?_ | refine Post.ok ?_
    | refine Post.ite (fun _ => ?_) (fun _ => ?_) | exact Post.throwBind
    | refine Post.pureBind ?_ | refine Post.keep fun _ _ => ?_ | split | dsimp only
  all_goals
    refine (slots_push _ (Slots.refl _ _)).trans ((slots_map fun f => slot_of_rewriter ?_ ?_ f).trans
      (slots_forIn (fun x a r ok => ?_) (by assumption)))
    · constructor
      · intros; rw [rewriteInstruction]
      · intros; rw [rewriteInstruction]
      · intros; rw [rewriteInstruction]
      · intro i a b c d; cases i <;> first
          | (exact absurd rfl (a _)) | (exact absurd rfl (b _ _))
          | (exact absurd rfl (c _ _)) | (exact absurd rfl (d _ _))
          | (rw [rewriteInstruction] <;> simp)
    · rw [rewriteInstruction] <;> simp
    · revert r
      change Post (fun r : ForInStep (Array Fir.Wasm.Function) => Slots n n a r.value) _
      repeat' with_reducible first
        | exact Post.throw | exact Post.error | refine Post.pure ?_ | refine Post.ok ?_
        | refine Post.ite (fun _ => ?_) (fun _ => ?_) | exact Post.throwBind
        | refine Post.pureBind ?_ | refine Post.keep fun _ _ => ?_ | split | dsimp only
      all_goals repeat' first | exact Slots.refl _ _ | refine slots_append _ ?_ | refine slots_push _ ?_

end IncSlots

section StrSelSlots
open private internalizeSelected rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentString

private theorem string_selected_slots {n : Name}
    (hNotBox : n ∉ ResidentScalarBox.externalDeclarations.toList)
    (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out =>
      if ds.contains n then Slots n (ResidentString.externalName n) m.functions out.functions
      else Slots n n m.functions out.functions)
      (internalizeSelected m ds false) := by
  have hRew : ∀ (a : Array Fir.Wasm.Function) (extra1 extra2 : Array Fir.Wasm.Function),
      Slots n (slotTarget ds ResidentString.externalName n) a
        (a.map (rewriteFunction ds) ++ extra1 ++ extra2) := by
    intro a extra1 extra2
    refine slots_append _ (slots_append _ (slots_map fun f => ?_))
    exact slot_of_rewriter (φ := rewriteInstruction ds)
      (by
        constructor
        · intros; rw [rewriteInstruction]
        · intros; rw [rewriteInstruction]
        · intros; rw [rewriteInstruction]
        · intro i a b c d; cases i <;> first
            | (exact absurd rfl (a _)) | (exact absurd rfl (b _ _))
            | (exact absurd rfl (c _ _)) | (exact absurd rfl (d _ _))
            | (rw [rewriteInstruction] <;> simp))
      (by unfold slotTarget; cases hC : ds.contains n <;> rw [rewriteInstruction, hC] <;> rfl) f
  have hCore : Post (fun out => Slots n (slotTarget ds ResidentString.externalName n) m.functions out.functions)
      (internalizeSelected m ds false) := by
    unfold internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    generalize ResidentString.internalFunctions = intFns
    generalize ResidentString.externalFunctions = extFns
    repeat' with_reducible first
      | exact Post.throw | exact Post.error | refine Post.pure ?_ | refine Post.ok ?_
      | refine Post.ite (fun _ => ?_) (fun _ => ?_) | exact Post.throwBind
      | refine Post.pureBind ?_ | refine Post.keep fun _ _ => ?_ | split | dsimp only
    all_goals
      first
      | exact hRew _ _ _
      | exact ((Post.mapError (inc_slots_id (n := n) _) _ (by assumption)).trans
          (Post.mapError (scalarBox_slots_id hNotBox _ _) _ (by assumption))).trans (hRew _ _ _)
      | exact (Post.mapError (inc_slots_id (n := n) _) _ (by assumption)).trans (hRew _ _ _)
      | exact (Post.mapError (scalarBox_slots_id hNotBox _ _) _ (by assumption)).trans (hRew _ _ _)
  intro out ok
  have h := hCore out ok
  unfold slotTarget at h
  split at h <;> simp_all

end StrSelSlots

local macro "slot_post" : tactic => `(tactic| repeat' with_reducible first
  | exact Post.throw | exact Post.error | refine Post.pure ?_ | refine Post.ok ?_
  | refine Post.ite (fun _ => ?_) (fun _ => ?_) | exact Post.throwBind
  | refine Post.pureBind ?_ | refine Post.keep fun _ _ => ?_ | split | dsimp only)

local macro "slot_added" : tactic => `(tactic| repeat' first
  | exact Slots.refl _ _ | refine slots_append _ ?_ | refine slots_push _ ?_ | split)

local macro "slot_rewriter" f:ident : tactic => `(tactic| (
  constructor
  · intros; rw [$f:ident]
  · intros; rw [$f:ident]
  · intros; rw [$f:ident]
  · intro i a b c d; cases i <;> first
      | (exact absurd rfl (a _)) | (exact absurd rfl (b _ _))
      | (exact absurd rfl (c _ _)) | (exact absurd rfl (d _ _))
      | (rw [$f:ident] <;> simp)))

section RuntimeSlots
open private
  internalizeOperation internalizeOperationWithCallSiteRewrites internalizeOperationUnchecked
  internalizeOperationsUnchecked validateOutput installClosureApplicationGlobals
  rewriteRuntimeInstruction rewriteRuntimeInstructionBatch
  from Fir.Wasm.Emit.ResidentRuntime

private theorem rtOut_slots {n : Name} {a : Array Fir.Wasm.Function} (x : Fir.Wasm.Module)
    (h : Slots n n a x.functions) : Post (fun y => Slots n n a y.functions) (validateOutput false x) := by
  unfold validateOutput; simp only [Bool.false_eq_true, ite_false]; exact .pure h

private theorem rtOp_slots {n : Name} (op : RuntimeOp) (nm : Name) (fn : Fir.Wasm.Function) (x : Fir.Wasm.Module) :
    Post (fun y => Slots n n x.functions y.functions) (internalizeOperationUnchecked op nm fn x) := by
  unfold internalizeOperationUnchecked
  slot_post
  all_goals
    slot_added
    all_goals
      refine slots_map fun f => slot_of_rewriter ?_ (by simp [rewriteRuntimeInstruction]) f
      slot_rewriter rewriteRuntimeInstruction

private theorem rtBatch_slots {n : Name} (bs : _) (x : Fir.Wasm.Module) :
    Post (fun y => Slots n n x.functions y.functions) (internalizeOperationsUnchecked bs x) := by
  unfold internalizeOperationsUnchecked
  refine Post.ite (fun _ => .pure (.refl _ _)) (fun _ => ?_)
  slot_post
  all_goals
    refine (slots_map fun f => slot_of_rewriter (φ := rewriteRuntimeInstructionBatch _)
        (by slot_rewriter rewriteRuntimeInstructionBatch)
        (by simp [rewriteRuntimeInstructionBatch]; rfl) f).trans
      (slots_forInOf Prod.fst (fun _ _ r ok => ?_) (by assumption))
    revert r
    change Post (fun r : ForInStep _ => Slots n n _ _) _
    slot_post
    all_goals first | exact Slots.refl _ _ | exact slots_push _ (Slots.refl _ _)

private theorem getTag_slots_id {n : Name}
    (hRtCS : ∀ x ∈ ResidentRuntime.callSiteRewrites.toList, x.target ≠ .declaration n) (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentRuntime.internalizeGetTag m false) := by
  unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
  slot_post
  rename_i first _ e
  have kept := rtOp_slots (n := n) .getTag _ _ _ _ e
  exact rtOut_slots _ ((Post.mapError (P := fun b => Slots n n m.functions b)
    (fun _ => callSite_slots_id fun y hy => hRtCS y (Array.mem_toList_iff.mpr hy))
    _ (by assumption)).trans kept)

private theorem isShared_slots_id {n : Name} (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentRuntime.internalizeIsShared m false) := by
  unfold ResidentRuntime.internalizeIsShared internalizeOperation
  slot_post
  exact rtOut_slots _ (rtOp_slots .isShared _ _ _ _ ‹_›)

private theorem getObjTagNat_slots_id {n : Name} (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentRuntime.internalizeGetObjTagNat m false) := by
  unfold ResidentRuntime.internalizeGetObjTagNat
  slot_post
  all_goals first | exact rtOut_slots _ (slots_push _ (Slots.refl _ _)) | exact Slots.refl _ _

private theorem readProj_slots_id {n : Name} (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentRuntime.internalizeReadProjections m false) := by
  unfold ResidentRuntime.internalizeReadProjections
  slot_post
  exact rtOut_slots _ (rtBatch_slots _ _ _ ‹_›)

private theorem closureProj_slots_id {n : Name} (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentRuntime.internalizeClosureProjections m false) := by
  unfold ResidentRuntime.internalizeClosureProjections
  have same : ∀ (c : Bool) g, (if c then installClosureApplicationGlobals m else (m, g)).1.functions = m.functions := by
    intro c g; cases c <;> rfl
  slot_post
  all_goals
    have kept := rtBatch_slots (n := n) _ _ _ ‹_›
    rw [same] at kept
    exact rtOut_slots _ kept

private theorem closureMatch_slots_id {n : Name} (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentRuntime.internalizeClosureMatches m false) := by
  unfold ResidentRuntime.internalizeClosureMatches
  slot_post
  all_goals first
    | exact Slots.refl _ _
    | (rename_i e
       have kept := rtBatch_slots (n := n) _ _ _ e
       first | exact rtOut_slots _ kept | exact rtOut_slots _ ((slots_push _ (Slots.refl _ _)).trans kept))

end RuntimeSlots

section AllocSlots
private theorem allocator_slots_id {n : Name} (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentAllocator.install m false) := by
  unfold ResidentAllocator.install; simp only [Bool.false_eq_true, ite_false]
  slot_post
  all_goals slot_added
end AllocSlots

section CtorSlots
open private installBinding rewriteInstruction from Fir.Wasm.Emit.ResidentConstructor
private theorem constructors_slots_id {n : Name} (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentConstructor.internalizeConstructors m false) := by
  have hInst : ∀ a b c, installBinding a b = .ok c → Slots n n a c := by
    intro a b c ok'
    have : Post (fun c => Slots n n a c) (installBinding a b) := by
      unfold installBinding; slot_post; all_goals slot_added
    exact this _ ok'
  unfold ResidentConstructor.internalizeConstructors; simp only [Bool.false_eq_true, ite_false]
  slot_post
  all_goals
    exact (slots_map fun f => slot_of_rewriter (φ := rewriteInstruction _)
        (by slot_rewriter rewriteInstruction)
        (by simp [rewriteInstruction]) f).trans (slots_foldlM hInst (by assumption))
end CtorSlots

section LitSlots
open private installBinding internalizeMatching rewriteInstruction from Fir.Wasm.Emit.ResidentLiteral
private theorem literals_slots_id {n : Name} (p : RuntimeOp → Bool) (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (internalizeMatching p m false) := by
  have hInst : ∀ a b c, installBinding a b = .ok c → Slots n n a c := by
    intro a b c ok'
    have : Post (fun c => Slots n n a c) (installBinding a b) := by
      unfold installBinding; slot_post; all_goals slot_added
    exact this _ ok'
  unfold internalizeMatching; simp only [Bool.false_eq_true, ite_false]
  slot_post
  all_goals
    exact (slots_map fun f => slot_of_rewriter (φ := rewriteInstruction _)
        (by slot_rewriter rewriteInstruction)
        (by simp [rewriteInstruction]) f).trans (slots_foldlM hInst (by assumption))
end LitSlots

section PartialAppSlots
open private rewriteInstructions rewriteInstruction from Fir.Wasm.Emit.ResidentClosureAllocation
private theorem partialApps_slots_id {n : Name} (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentClosureAllocation.internalizePartialApplications m false) := by
  have hRew : ∀ bs, RewriterMany (rewriteInstructions bs) (rewriteInstruction bs) := by
    intro bs
    constructor
    · intros; rw [rewriteInstructions]
    · intros; rw [rewriteInstruction]
    · intros; rw [rewriteInstruction]
    · intros; rw [rewriteInstruction]
    · intro i a b c d; cases i <;> first
        | (exact absurd rfl (a _)) | (exact absurd rfl (b _ _))
        | (exact absurd rfl (c _ _)) | (exact absurd rfl (d _ _))
        | (rw [rewriteInstruction] <;> simp)
  unfold ResidentClosureAllocation.internalizePartialApplications; simp only [Bool.false_eq_true, ite_false]
  slot_post
  all_goals
    slot_added
    all_goals
      exact slots_map fun f => slot_of_rewriterMany (hRew _) (by simp [rewriteInstruction]) f
end PartialAppSlots

section MutSlots
open private internalizeBindings rewriteInstruction from Fir.Wasm.Emit.ResidentMutation
private theorem mutBindings_slots_id {n : Name} (bs : _) (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (internalizeBindings bs m) := by
  unfold internalizeBindings
  slot_post
  all_goals
    refine (slots_map fun f => slot_of_rewriter (φ := rewriteInstruction _)
        (by slot_rewriter rewriteInstruction)
        (by simp [rewriteInstruction]) f).trans (slots_forIn (fun _ a r ok' => ?_) (by assumption))
    revert r
    change Post (fun r : ForInStep (Array Fir.Wasm.Function) => Slots n n a r.value) _
    slot_post
    all_goals slot_added
private theorem setters_slots_id {n : Name} (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentMutation.internalizeSetters m false) := by
  unfold ResidentMutation.internalizeSetters; simp only [Bool.false_eq_true, ite_false]
  slot_post; all_goals exact mutBindings_slots_id _ _ _ ‹_›
private theorem tagSetters_slots_id {n : Name} (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentMutation.internalizeTagSetters m false) := by
  unfold ResidentMutation.internalizeTagSetters; simp only [Bool.false_eq_true, ite_false]
  slot_post; all_goals exact mutBindings_slots_id _ _ _ ‹_›
end MutSlots

section RelSlots
open private rewriteInstruction specializeCheckedDecrementInstructions from Fir.Wasm.Emit.ResidentRelease
private theorem releases_slots_id {n : Name} (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentRelease.internalizeReleases m false) := by
  have hSpec : ∀ f, Slot n n f (ResidentRelease.specializeCheckedDecrementFunction f) := by
    intro f cells
    unfold ResidentRelease.specializeCheckedDecrementFunction
    dsimp only
    have hB := HelperStays.specialize_blocks (f.params.toList ++ f.locals.toList) f.body cells.blocks
    refine ⟨⟨cells.name, ?_⟩, ?_⟩
    · intro i hi
      rw [hB] at hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      obtain ⟨l, b, rfl⟩ := cells.blocks j hj
      exact ⟨l, _, rfl⟩
    · intro j l hAt
      rw [hB, List.getElem?_map, hAt]
      simp [specializeCheckedDecrementInstructions]
  unfold ResidentRelease.internalizeReleases; simp only [Bool.false_eq_true, ite_false]
  slot_post
  all_goals
    slot_added
    all_goals
      exact (slots_map hSpec).trans (slots_map fun f => slot_of_rewriter (φ := rewriteInstruction _)
        (by slot_rewriter rewriteInstruction)
        (by simp [rewriteInstruction]) f)
end RelSlots

section NumSlots
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNumeric
private theorem numericStrict_slots_id {n : Name} (hNum : n ∉ ResidentNumeric.externalDeclarations.toList)
    (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentNumeric.internalize m false) := by
  unfold ResidentNumeric.internalize; simp only [Bool.false_eq_true, ite_false]
  generalize ResidentNumeric.internalFunctions = numInt
  generalize ResidentNumeric.externalFunctions = numExt
  slot_post
  all_goals
    slot_added
    all_goals
      exact slots_map fun f => slot_of_rewriter (φ := rewriteInstruction _)
        (by slot_rewriter rewriteInstruction)
        (by rw [rewriteInstruction, not_contains_filter hNum]; rfl) f
private theorem numericAvailable_slots_id {n : Name} (hNum : n ∉ ResidentNumeric.externalDeclarations.toList)
    (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentNumeric.internalizeAvailable m false) := by
  unfold ResidentNumeric.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  generalize ResidentNumeric.internalFunctions = numInt
  generalize ResidentNumeric.externalFunctions = numExt
  slot_post
  all_goals
    slot_added
    all_goals
      exact slots_map fun f => slot_of_rewriter (φ := rewriteInstruction _)
        (by slot_rewriter rewriteInstruction)
        (by rw [rewriteInstruction, not_contains_filter hNum]; rfl) f
end NumSlots

section ArithSlots
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatArithmetic
private theorem natArith_slots_id {n : Name}
    (hArith : n ∉ ResidentNatArithmetic.externalDeclarations.toList)
    (hArithCS : ∀ x ∈ ResidentNatArithmetic.callSiteRewrites.toList, x.target ≠ .declaration n)
    (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentNatArithmetic.internalizeAvailable m false) := by
  unfold ResidentNatArithmetic.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  generalize ResidentNatArithmetic.internalFunctions = arithInt
  generalize ResidentNatArithmetic.externalFunctions = arithExt
  generalize ResidentNatArithmetic.mulFunction = arithMul
  generalize ResidentNatArithmetic.powFunction = arithPow
  slot_post
  all_goals
    slot_added
    all_goals
      exact (Post.mapError (P := fun b => Slots n n m.functions b)
        (fun _ => callSite_slots_id fun y hy => hArithCS y (Array.mem_toList_iff.mpr (Array.mem_filter.mp hy).1))
        _ (by assumption)).trans
        (slots_map fun f => slot_of_rewriter (φ := rewriteInstruction _) (by slot_rewriter rewriteInstruction)
          (by rw [rewriteInstruction, not_contains_filter hArith]; rfl) f)
end ArithSlots

section FWSlots
open private internalizeSelected rewriteInstruction from Fir.Wasm.Emit.ResidentFixedWidth
private theorem fixedWidth_slots_id {n : Name} (hFW : n ∉ ResidentFixedWidth.externalDeclarations.toList)
    (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentFixedWidth.internalizeAvailable m false) := by
  have sel : ∀ (x : Fir.Wasm.Module) (ds : Array Name), n ∉ ds.toList →
      Post (fun y => Slots n n x.functions y.functions) (internalizeSelected x ds false) := by
    intro x ds hNot
    unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
    generalize ResidentFixedWidth.functions = fwFns
    slot_post
    all_goals
      slot_added
      all_goals
        exact slots_map fun f => slot_of_rewriter (φ := rewriteInstruction _)
          (by slot_rewriter rewriteInstruction)
          (by rw [rewriteInstruction, not_contains_of_not_mem hNot]; rfl) f
  unfold ResidentFixedWidth.internalizeAvailable
  slot_post
  all_goals first
    | exact Slots.refl _ _
    | exact sel _ _ (fun hm => hFW (Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hm)).1))
end FWSlots

section EnsureSlots
private theorem ensure_slots_id {n : Name} (x : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun y => Slots n n x.functions y.functions) (ResidentString.ensureHelpers x ds) := by
  unfold ResidentString.ensureHelpers
  generalize ResidentString.internalFunctions = strInt
  generalize ResidentString.externalFunctions = strExt
  slot_post
  all_goals slot_added
end EnsureSlots

section HashSlots
open private rewriteInstruction from Fir.Wasm.Emit.ResidentHash
private theorem hash_slots_id {n : Name} (hHash : n ∉ ResidentHash.externalDeclarations.toList)
    (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentHash.internalizeAvailable m false) := by
  have hMap : ∀ (a : Array Fir.Wasm.Function) (ds : Array Name),
      ds.contains n = false → Slots n n a (a.map fun f => { f with body := f.body.map (rewriteInstruction ds) }) := by
    intro a ds hC
    exact slots_map fun f => slot_of_rewriter (φ := rewriteInstruction ds) (by slot_rewriter rewriteInstruction)
      (by rw [rewriteInstruction, hC]; rfl) f
  unfold ResidentHash.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  slot_post
  all_goals
    slot_added
    all_goals first
      | exact hMap _ _ (not_contains_filter hHash)
      | exact (Post.mapError (ensure_slots_id _ _) _ (by assumption)).trans (hMap _ _ (not_contains_filter hHash))
end HashSlots

section NameSlots
open private rewriteInstruction from Fir.Wasm.Emit.ResidentName
private theorem name_slots_id {n : Name} (hName : n ≠ ResidentName.declaration) (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentName.internalizeAvailable m false) := by
  unfold ResidentName.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  slot_post
  all_goals
    slot_added
    all_goals
      exact (Post.mapError (ensure_slots_id _ _) _ (by assumption)).trans
        (slots_map fun f => slot_of_rewriter (φ := rewriteInstruction) (by slot_rewriter rewriteInstruction)
          (by rw [rewriteInstruction, ite_eq_right (fun e => hName (beq_iff_eq.mp e))]) f)
end NameSlots

section FallbackSlots
open private internalizeSelected rewriteInstruction from Fir.Wasm.Emit.ResidentFallback
private theorem fallSel_slots_id {n : Name} (x : Fir.Wasm.Module) (ds : Array Name) (hNot : n ∉ ds.toList) :
    Post (fun y => Slots n n x.functions y.functions) (internalizeSelected x ds false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  slot_post
  all_goals
    slot_added
    all_goals
      exact slots_map fun f => slot_of_rewriter (φ := rewriteInstruction _)
        (by slot_rewriter rewriteInstruction)
        (by rw [rewriteInstruction, not_contains_of_not_mem hNot]; rfl) f
private theorem fallbacks_slots_id {n : Name} (hFall : n ∉ ResidentFallback.externalDeclarations.toList)
    (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentFallback.internalize m false) := by
  unfold ResidentFallback.internalize; slot_post
  all_goals first | exact Slots.refl _ _ | exact fallSel_slots_id _ _ hFall
private theorem fallbacksAvailable_slots_id {n : Name} (hFall : n ∉ ResidentFallback.externalDeclarations.toList)
    (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentFallback.internalizeAvailable m false) := by
  unfold ResidentFallback.internalizeAvailable; slot_post
  all_goals first
    | exact Slots.refl _ _
    | exact fallSel_slots_id _ _ (fun hm => hFall (Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hm)).1))
end FallbackSlots

section FloatSlots
open private internalizeRuntimeOne internalizeRuntime rewriteRuntimeInstruction rewriteExternalInstruction
  from Fir.Wasm.Emit.ResidentFloat
private theorem floatRt_slots_id {n : Name} (x : Fir.Wasm.Module) :
    Post (fun y => Slots n n x.functions y.functions) (internalizeRuntime x) := by
  have hOne : ∀ (y : Fir.Wasm.Module) (op : RuntimeOp),
      Post (fun z => Slots n n y.functions z.functions) (internalizeRuntimeOne y op) := by
    intro y op
    unfold internalizeRuntimeOne; slot_post
    all_goals
      slot_added
      all_goals
        exact slots_map fun f => slot_of_rewriter (φ := rewriteRuntimeInstruction _ _)
          (by slot_rewriter rewriteRuntimeInstruction)
          (by simp [rewriteRuntimeInstruction]) f
  have hFold : ∀ (xs : List RuntimeOp) (a b : Fir.Wasm.Module),
      xs.foldlM internalizeRuntimeOne a = .ok b → Slots n n a.functions b.functions := by
    intro xs
    induction xs with
    | nil => intro a b ok'; cases ok'; exact .refl _ _
    | cons op rest ih =>
      intro a b ok'; rw [List.foldlM_cons] at ok'
      obtain ⟨c, first, ok'⟩ := bind_ok ok'
      exact (hOne a op c first).trans (ih c b ok')
  unfold internalizeRuntime; intro y ok'; dsimp only at ok'
  rw [← Array.foldlM_toList] at ok'
  exact hFold _ x y ok'
private theorem floatStrict_slots_id {n : Name} (hFloat : n ∉ ResidentFloat.externalDeclarations.toList)
    (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentFloat.internalize m false) := by
  unfold ResidentFloat.internalize; simp only [Bool.false_eq_true, ite_false]
  generalize ResidentFloat.externalFunctions = fltExt
  slot_post
  all_goals
    slot_added
    all_goals
      exact (floatRt_slots_id _ _ (by assumption)).trans
        (slots_map fun f => slot_of_rewriter (φ := rewriteExternalInstruction _)
          (by slot_rewriter rewriteExternalInstruction)
          (by rw [rewriteExternalInstruction, not_contains_of_not_mem hFloat]; rfl) f)
private theorem floatAvailable_slots_id {n : Name} (hFloat : n ∉ ResidentFloat.externalDeclarations.toList)
    (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentFloat.internalizeAvailable m false) := by
  unfold ResidentFloat.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  generalize ResidentFloat.externalFunctions = fltExt
  slot_post
  all_goals
    slot_added
    all_goals
      exact (floatRt_slots_id _ _ (by assumption)).trans
        (slots_map fun f => slot_of_rewriter (φ := rewriteExternalInstruction _)
          (by slot_rewriter rewriteExternalInstruction)
          (by rw [rewriteExternalInstruction, not_contains_filter hFloat]; rfl) f)
end FloatSlots

section ArraySlots
open private internalizeSelected rewriteInstruction functionsFor from Fir.Wasm.Emit.ResidentArray
private theorem arrSel_slots_id {n : Name}
    (hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n)
    (x : Fir.Wasm.Module) (ds : Array Name) (c : _) (hNot : n ∉ ds.toList) :
    Post (fun y => Slots n n x.functions y.functions) (internalizeSelected x ds c false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  generalize functionsFor c = arrFns
  slot_post
  all_goals
    slot_added
    all_goals
      have hCS : ∀ (r : Array ResidentCallSite.Rewrite),
          (∀ y ∈ r, y.target ≠ .declaration n) →
          ∀ {b}, ResidentCallSite.rewriteModuleFunctions r x = .ok b → Slots n n x.functions b :=
        fun r hA _ ok' => callSite_slots_id hA ok'
      refine (Post.mapError (P := fun b => Slots n n x.functions b) (fun _ => hCS _ ?_) _ (by assumption)).trans
        (slots_map fun f => slot_of_rewriter (φ := rewriteInstruction _) (by slot_rewriter rewriteInstruction)
          (by rw [rewriteInstruction, not_contains_of_not_mem hNot]; rfl) f)
      intro y hy
      split at hy
      · exact hArrCS y (Array.mem_toList_iff.mpr (Array.mem_filter.mp hy).1)
      · cases Array.mem_toList_iff.mpr hy
private theorem arraysStrict_slots_id {n : Name} (hArr : n ∉ ResidentArray.externalDeclarations.toList)
    (hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n) (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentArray.internalize m false) := by
  unfold ResidentArray.internalize; slot_post; all_goals exact arrSel_slots_id hArrCS _ _ _ hArr
private theorem arraysTrustedStrict_slots_id {n : Name} (hArr : n ∉ ResidentArray.externalDeclarations.toList)
    (hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n) (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentArray.internalizeTrusted m false) := by
  unfold ResidentArray.internalizeTrusted; slot_post; all_goals exact arrSel_slots_id hArrCS _ _ _ hArr
private theorem arraysAvailable_slots_id {n : Name} (hArrAv : n ∉ ResidentArray.availableExternalDeclarations.toList)
    (hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n) (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentArray.internalizeAvailable m false) := by
  unfold ResidentArray.internalizeAvailable; slot_post
  all_goals first
    | exact Slots.refl _ _
    | exact arrSel_slots_id hArrCS _ _ _ (fun hm => hArrAv (Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hm)).1))
private theorem arraysTrustedAvailable_slots_id {n : Name} (hArrAv : n ∉ ResidentArray.availableExternalDeclarations.toList)
    (hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n) (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentArray.internalizeAvailableTrusted m false) := by
  unfold ResidentArray.internalizeAvailableTrusted; slot_post
  all_goals first
    | exact Slots.refl _ _
    | exact arrSel_slots_id hArrCS _ _ _ (fun hm => hArrAv (Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hm)).1))
end ArraySlots

section NatModSlots
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatMod
private theorem natModStrict_slots_id {n : Name} (hMod : n ≠ ResidentNatMod.declaration) (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentNatMod.internalize m false) := by
  unfold ResidentNatMod.internalize; simp only [Bool.false_eq_true, ite_false]
  slot_post
  all_goals
    slot_added
    all_goals
      exact slots_map fun f => slot_of_rewriter (φ := rewriteInstruction)
        (by slot_rewriter rewriteInstruction)
        (by rw [rewriteInstruction, ite_eq_right (fun e => hMod (beq_iff_eq.mp e))]) f
private theorem natModAvailable_slots_id {n : Name} (hMod : n ≠ ResidentNatMod.declaration) (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentNatMod.internalizeAvailable m false) := by
  unfold ResidentNatMod.internalizeAvailable ResidentNatMod.internalize; simp only [Bool.false_eq_true, ite_false]
  slot_post
  all_goals
    slot_added
    all_goals
      exact slots_map fun f => slot_of_rewriter (φ := rewriteInstruction)
        (by slot_rewriter rewriteInstruction)
        (by rw [rewriteInstruction, ite_eq_right (fun e => hMod (beq_iff_eq.mp e))]) f
end NatModSlots

section NatShiftSlots
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatShift
private theorem natShift_slots_id {n : Name} (hShiftR : n ≠ ResidentNatShift.declaration)
    (hLog2 : n ≠ ResidentNatShift.log2Declaration)
    (hShiftCS : ∀ x ∈ ResidentNatShift.callSiteRewrites.toList, x.target ≠ .declaration n)
    (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentNatShift.internalizeAvailable m false) := by
  unfold ResidentNatShift.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  slot_post
  all_goals
    slot_added
    all_goals
      refine (Post.mapError (P := fun b => Slots n n m.functions b) (fun _ => callSite_slots_id ?_) _ (by assumption)).trans
        (slots_map fun f => slot_of_rewriter (φ := rewriteInstruction _ _) (by slot_rewriter rewriteInstruction) ?_ f)
      · intro y hy
        by_cases hS : (m.imports.any fun x => x.declaration? == some ResidentNatShift.declaration) = true
        · simp only [hS, ↓reduceIte] at hy
          exact hShiftCS y (Array.mem_toList_iff.mpr hy)
        · simp only [hS] at hy
          cases Array.mem_toList_iff.mpr hy
      · rw [rewriteInstruction,
          ite_eq_right (fun e => hShiftR (beq_iff_eq.mp (Bool.and_eq_true_iff.mp e).2)),
          ite_eq_right (fun e => hLog2 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp e).2))]
end NatShiftSlots

section PlatformSlots
open private rewriteInstruction from Fir.Wasm.Emit.ResidentPlatform
private theorem platform_slots_id {n : Name} (hPlat : n ≠ ResidentPlatform.declaration) (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentPlatform.internalizeAvailable m false) := by
  unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize; simp only [Bool.false_eq_true, ite_false]
  slot_post
  all_goals
    slot_added
    all_goals
      exact slots_map fun f => slot_of_rewriter (φ := rewriteInstruction)
        (by slot_rewriter rewriteInstruction)
        (by rw [rewriteInstruction, ite_eq_right (fun e => hPlat (beq_iff_eq.mp e))]) f
end PlatformSlots

section USizeSlots
open private rewriteInstruction from Fir.Wasm.Emit.ResidentUSize
private theorem usize_slots_id {n : Name} (hUSize : n ∉ ResidentUSize.externalDeclarations.toList)
    (hUSizeCS : ∀ x ∈ ResidentUSize.callSiteRewrites.toList, x.target ≠ .declaration n)
    (m : Fir.Wasm.Module) :
    Post (fun y => Slots n n m.functions y.functions) (ResidentUSize.internalizeAvailable m false) := by
  unfold ResidentUSize.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  slot_post
  all_goals
    slot_added
    all_goals
      exact (Post.mapError (P := fun b => Slots n n m.functions b)
        (fun _ => callSite_slots_id fun y hy => hUSizeCS y (Array.mem_toList_iff.mpr (Array.mem_filter.mp hy).1))
        _ (by assumption)).trans
        (slots_map fun f => slot_of_rewriter (φ := rewriteInstruction _) (by slot_rewriter rewriteInstruction)
          (by rw [rewriteInstruction, not_contains_filter hUSize]; rfl) f)
end USizeSlots

/-- Every non-String, non-ByteArray, non-cache, non-tail `ResidentLinker.Step` preserves
probe slots `Slots n n` for any `n` satisfying `OutsideOtherFamilies n`. -/
theorem other_step_slots_id {n : Name} (hOut : OutsideOtherFamilies n)
    {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoTail : isTailCallStep s = false)
    (hNoStr1 : s ≠ .stringOperations)
    (hNoStr2 : s ≠ .stringOperationsAvailable)
    (hNoBA1 : s ≠ .byteArraysAvailable)
    (hNoBA2 : s ≠ .byteArraysTrustedAvailable)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots n n m.functions out.functions := by
  rcases hOut with ⟨hNonFlat, hMod, hPlat, hName, hShiftR, hLog2, hBox, hNum, hArith, hFW,
    hHash, hFall, hFloat, hArr, hArrAv, hUSize, hRtCS, hArithCS, hArrCS, hShiftCS, hUSizeCS⟩
  have hPost : Post (fun y => Slots n n m.functions y.functions) (applyStep false s m) := by
    cases s
    case cacheSets => exact absurd rfl hNoCache
    case directSelfTailCallsRequired => simp [isTailCallStep] at hNoTail
    case directSelfTailCallsAvailable => simp [isTailCallStep] at hNoTail
    case stringOperations => exact absurd rfl hNoStr1
    case stringOperationsAvailable => exact absurd rfl hNoStr2
    case byteArraysAvailable => exact absurd rfl hNoBA1
    case byteArraysTrustedAvailable => exact absurd rfl hNoBA2
    case getTag => unfold applyStep; dsimp only; exact HelperExports.transform_post (getTag_slots_id hRtCS m)
    case isShared => unfold applyStep; dsimp only; exact HelperExports.transform_post (isShared_slots_id m)
    case getObjTagNatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (getObjTagNat_slots_id m)
    case readProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (readProj_slots_id m)
    case closureProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureProj_slots_id m)
    case closureMatches => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureMatch_slots_id m)
    case allocator => unfold applyStep; dsimp only; exact HelperExports.transform_post (allocator_slots_id m)
    case constructors => unfold applyStep; dsimp only; exact HelperExports.transform_post (constructors_slots_id m)
    case immediateNaturals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
    case stringLiterals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
    case partialApplications => unfold applyStep; dsimp only; exact HelperExports.transform_post (partialApps_slots_id m)
    case setters => unfold applyStep; dsimp only; exact HelperExports.transform_post (setters_slots_id m)
    case tagSetters => unfold applyStep; dsimp only; exact HelperExports.transform_post (tagSetters_slots_id m)
    case increments => unfold applyStep; dsimp only; exact HelperExports.transform_post (inc_slots_id m)
    case releases => unfold applyStep; dsimp only; exact HelperExports.transform_post (releases_slots_id m)
    case scalarBoxesAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (scalarBox_slots_id hBox m _)
    case numericStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericStrict_slots_id hNum m)
    case numericAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericAvailable_slots_id hNum m)
    case bigNumeric => unfold applyStep; dsimp only; exact HelperExports.transform_post (bigNumeric_slots_id hNonFlat m)
    case natArithmeticAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natArith_slots_id hArith hArithCS m)
    case fixedWidthAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fixedWidth_slots_id hFW m)
    case hashAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (hash_slots_id hHash m)
    case nameAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (name_slots_id hName m)
    case fallbacks => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacks_slots_id hFall m)
    case fallbacksAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacksAvailable_slots_id hFall m)
    case floatStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatStrict_slots_id hFloat m)
    case floatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatAvailable_slots_id hFloat m)
    case arraysStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysStrict_slots_id hArr hArrCS m)
    case arraysTrustedStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedStrict_slots_id hArr hArrCS m)
    case arraysAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysAvailable_slots_id hArrAv hArrCS m)
    case arraysTrustedAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedAvailable_slots_id hArrAv hArrCS m)
    case natModStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModStrict_slots_id hMod m)
    case natModAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModAvailable_slots_id hMod m)
    case natShiftAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natShift_slots_id hShiftR hLog2 hShiftCS m)
    case platformAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (platform_slots_id hPlat m)
    case usizeAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (usize_slots_id hUSize hUSizeCS m)
  exact hPost out ok

open private internalizeSelected from Fir.Wasm.Emit.ResidentByteArray in
/-- Direct `ExternalSlots.Installs` theorem for `ByteArray.uget`
across every `ResidentLinker.Step` with `s ≠ .cacheSets`, `s ≠ .byteArraysAvailable`,
and `isTailCallStep s = false`. -/
theorem byteArrayRead_installs {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoCheckedBA : s ≠ .byteArraysAvailable)
    (hNoTail : isTailCallStep s = false)
    {n : Name} (hDecl : n = ``ByteArray.uget) :
    Installs ByteArrayReadHelper n s := by
  subst hDecl
  have hOut : OutsideOtherFamilies ``ByteArray.uget :=
    outsideOtherFamilies_of_check (fun _ h => by cases h) (by decide +kernel)
  have hNotStr : ``ByteArray.uget ∉ ResidentString.externalDeclarations.toList ∧
      ``ByteArray.uget ∉ ResidentString.availableExternalDeclarations.toList := by
    have hCheck : (!ResidentString.externalDeclarations.contains ``ByteArray.uget &&
        !ResidentString.availableExternalDeclarations.contains ``ByteArray.uget) = true := by
      decide +kernel
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCheck
    refine ⟨?_, ?_⟩
    · intro hm
      have hYes := Array.contains_iff_exists_mem_beq.mpr ⟨``ByteArray.uget, Array.mem_toList_iff.mp hm, beq_self_eq_true _⟩
      rw [hYes] at hCheck; cases hCheck.1
    · intro hm
      have hYes := Array.contains_iff_exists_mem_beq.mpr ⟨``ByteArray.uget, Array.mem_toList_iff.mp hm, beq_self_eq_true _⟩
      rw [hYes] at hCheck; cases hCheck.2
  intro m out ok
  by_cases hStr1 : s = .stringOperations
  · subst hStr1
    left
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentString.internalize at ok'
    have hSl := string_selected_slots hOut.2.2.2.2.2.2.1 m ResidentString.externalDeclarations out ok'
    rwa [not_contains_of_not_mem hNotStr.1] at hSl
  by_cases hStr2 : s = .stringOperationsAvailable
  · subst hStr2
    left
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentString.internalizeAvailable at ok'
    dsimp only at ok'
    split at ok'
    · cases ok'; exact .refl _ _
    · have hSl := string_selected_slots hOut.2.2.2.2.2.2.1 m _ out ok'
      rwa [not_contains_filter hNotStr.2] at hSl
  by_cases hBA : s = .byteArraysTrustedAvailable
  · subst hBA
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentByteArray.internalizeAvailableTrusted at ok'
    dsimp only at ok'
    split at ok'
    · cases ok'; exact .inl (.refl _ _)
    · set ds := ResidentByteArray.externalDeclarations.filter
        (fun d => m.imports.any (·.declaration? == some d))
      have hStep : ∃ mid, Slots ``ByteArray.uget ``ByteArray.uget m.functions mid.functions ∧
          internalizeSelected mid ds trustedCalls false = .ok out := by
        split at ok'
        · obtain ⟨mid, hPure, hSelOk⟩ := bind_ok ok'
          cases hPure
          exact ⟨m, .refl _ _, hSelOk⟩
        · obtain ⟨mid, hMid, hSelOk⟩ := bind_ok ok'
          exact ⟨mid, scalarBox_slots_id hOut.2.2.2.2.2.2.1 m #[.unbox .uint8] mid
            (CompiledAbi.mapError_ok hMid), hSelOk⟩
      obtain ⟨mid, hMidSlots, hSelOk⟩ := hStep
      have hSl := byteArray_selected_slots (n := ``ByteArray.uget) mid ds trustedCalls out hSelOk
      cases hC : ds.contains ``ByteArray.uget
      · rw [hC] at hSl
        exact .inl (hMidSlots.trans hSl)
      · rw [hC] at hSl
        right
        have hMemDs : ``ByteArray.uget ∈ ds := Array.mem_of_contains_eq_true hC
        have hInExt : ResidentByteArray.externalName ``ByteArray.uget ∈ ds.map ResidentByteArray.externalName :=
          Array.mem_map_of_mem hMemDs
        have hSelName : (selectedInternalHelperNames ds trustedCalls ++
            ds.map ResidentByteArray.externalName).contains (ResidentByteArray.externalName ``ByteArray.uget) = true :=
          Array.contains_iff_exists_mem_beq.mpr ⟨_, Array.mem_append_right _ hInExt, beq_self_eq_true _⟩
        have hInFor : byteArrayUgetTrusted ∈ functionsFor trustedCalls := by
          simp [byteArrayUgetTrusted, functionsFor, trustedCalls]
        have hMemOut : byteArrayUgetTrusted ∈ out.functions :=
          byteArray_selected_has hSelOk hInFor hSelName
        have hInv := byteArrayUgetTrusted_invariants
        refine ⟨byteArrayUgetTrusted, .inr ⟨rfl, rfl⟩,
          ⟨⟨_, hMemOut, .refl _⟩, hInv.settled,
           Calls.imp (fun _ h => h.elim) _ byteArrayUgetTrusted_calls_empty, hInv.helper, hInv.real⟩,
          byteArrayUgetTrusted_calls_empty, hMidSlots.trans hSl⟩
  · exact .inl (other_step_slots_id hOut hNoCache hNoTail hStr1 hStr2 hNoCheckedBA hBA ok)

open private internalizeSelected from Fir.Wasm.Emit.ResidentByteArray in
/-- Step-level installation theorem for `ByteArray.size` across every non-cache, non-tail,
non-`.byteArraysAvailable` step: whenever `.byteArraysTrustedAvailable` installs
`byteArraySizeTrusted`, `internalizeSelected` guarantees `ResidentNumeric.makeNaturalName`
is already present in `out.functions`, making `byteArraySizeTrusted` unconditionally `Rooted`. -/
theorem byteArraySize_step_installs {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoCheckedBA : s ≠ .byteArraysAvailable)
    (hNoTail : isTailCallStep s = false)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots ``ByteArray.size ``ByteArray.size m.functions out.functions ∨
    (Rooted out.functions byteArraySizeTrusted ∧
     Slots ``ByteArray.size byteArraySizeTrusted.name m.functions out.functions) := by
  have hOut : OutsideOtherFamilies ``ByteArray.size :=
    outsideOtherFamilies_of_check (fun _ h => by cases h) (by decide +kernel)
  have hNotStr : ``ByteArray.size ∉ ResidentString.externalDeclarations.toList ∧
      ``ByteArray.size ∉ ResidentString.availableExternalDeclarations.toList := by
    have hCheck : (!ResidentString.externalDeclarations.contains ``ByteArray.size &&
        !ResidentString.availableExternalDeclarations.contains ``ByteArray.size) = true := by
      decide +kernel
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCheck
    refine ⟨?_, ?_⟩
    · intro hm
      have hYes := Array.contains_iff_exists_mem_beq.mpr ⟨``ByteArray.size, Array.mem_toList_iff.mp hm, beq_self_eq_true _⟩
      rw [hYes] at hCheck; cases hCheck.1
    · intro hm
      have hYes := Array.contains_iff_exists_mem_beq.mpr ⟨``ByteArray.size, Array.mem_toList_iff.mp hm, beq_self_eq_true _⟩
      rw [hYes] at hCheck; cases hCheck.2
  by_cases hStr1 : s = .stringOperations
  · subst hStr1
    left
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentString.internalize at ok'
    have hSl := string_selected_slots hOut.2.2.2.2.2.2.1 m ResidentString.externalDeclarations out ok'
    rwa [not_contains_of_not_mem hNotStr.1] at hSl
  by_cases hStr2 : s = .stringOperationsAvailable
  · subst hStr2
    left
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentString.internalizeAvailable at ok'
    dsimp only at ok'
    split at ok'
    · cases ok'; exact .refl _ _
    · have hSl := string_selected_slots hOut.2.2.2.2.2.2.1 m _ out ok'
      rwa [not_contains_filter hNotStr.2] at hSl
  by_cases hBA : s = .byteArraysTrustedAvailable
  · subst hBA
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentByteArray.internalizeAvailableTrusted at ok'
    dsimp only at ok'
    split at ok'
    · cases ok'; exact .inl (.refl _ _)
    · set ds := ResidentByteArray.externalDeclarations.filter
        (fun d => m.imports.any (·.declaration? == some d))
      have hStep : ∃ mid, Slots ``ByteArray.size ``ByteArray.size m.functions mid.functions ∧
          internalizeSelected mid ds trustedCalls false = .ok out := by
        split at ok'
        · obtain ⟨mid, hPure, hSelOk⟩ := bind_ok ok'
          cases hPure
          exact ⟨m, .refl _ _, hSelOk⟩
        · obtain ⟨mid, hMid, hSelOk⟩ := bind_ok ok'
          exact ⟨mid, scalarBox_slots_id hOut.2.2.2.2.2.2.1 m #[.unbox .uint8] mid
            (CompiledAbi.mapError_ok hMid), hSelOk⟩
      obtain ⟨mid, hMidSlots, hSelOk⟩ := hStep
      have hSl := byteArray_selected_slots (n := ``ByteArray.size) mid ds trustedCalls out hSelOk
      cases hC : ds.contains ``ByteArray.size
      · rw [hC] at hSl
        exact .inl (hMidSlots.trans hSl)
      · rw [hC] at hSl
        right
        have hMemDs : ``ByteArray.size ∈ ds := Array.mem_of_contains_eq_true hC
        have hInExt : ResidentByteArray.externalName ``ByteArray.size ∈ ds.map ResidentByteArray.externalName :=
          Array.mem_map_of_mem hMemDs
        have hSelName : (selectedInternalHelperNames ds trustedCalls ++
            ds.map ResidentByteArray.externalName).contains (ResidentByteArray.externalName ``ByteArray.size) = true :=
          Array.contains_iff_exists_mem_beq.mpr ⟨_, Array.mem_append_right _ hInExt, beq_self_eq_true _⟩
        have hInFor : byteArraySizeTrusted ∈ functionsFor trustedCalls := by
          simp [byteArraySizeTrusted, functionsFor, trustedCalls]
        have hMemOut : byteArraySizeTrusted ∈ out.functions :=
          byteArray_selected_has hSelOk hInFor hSelName
        have hMkOut : ∃ g ∈ out.functions, g.name = ResidentNumeric.makeNaturalName := by
          have hP : Post (fun o => ∃ g ∈ o.functions, g.name = ResidentNumeric.makeNaturalName)
              (internalizeSelected mid ds trustedCalls false) := by
            unfold internalizeSelected
            simp only [Bool.false_eq_true, hC, Bool.not_true, Bool.false_or, ↓reduceIte]
            repeat' with_reducible first
              | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
              | exact Post.throwBind | refine Post.keep fun _ _ => ?_ | dsimp only
            all_goals
              have hAny : mid.functions.any (·.name == ResidentNumeric.makeNaturalName) = true := by
                assumption
              obtain ⟨idx, hLt, hAt⟩ := Array.any_eq_true.mp hAny
              exact ⟨_, Array.mem_append_left _ (Array.mem_map_of_mem (Array.getElem_mem hLt)),
                eq_of_beq hAt⟩
          exact hP out hSelOk
        have hInv := byteArraySizeTrusted_invariants
        refine ⟨⟨⟨_, hMemOut, .refl _⟩, hInv.settled, ?_, hInv.helper, hInv.real⟩, hMidSlots.trans hSl⟩
        refine calls_of_declCalls _ (by decide +kernel) (fun nm h => ?_)
        have hList : declCalls byteArraySizeTrusted.body = [ResidentNumeric.makeNaturalName] := rfl
        rw [hList, List.mem_singleton] at h; subst h; exact hMkOut
  · exact .inl (other_step_slots_id hOut hNoCache hNoTail hStr1 hStr2 hNoCheckedBA hBA ok)

/-- The standard `closedApplicationAvailablePolicy` never includes `.byteArraysAvailable`,
so every step in it satisfies the hypothesis of `byteArrayRead_installs`. -/
theorem closedApplicationAvailablePolicy_no_byteArraysAvailable (m : Fir.Wasm.Module)
    (exports : Array Name) :
    .byteArraysAvailable ∉ (ResidentLinker.closedApplicationAvailablePolicy m exports).steps.toList := by
  unfold ResidentLinker.closedApplicationAvailablePolicy ResidentLinker.availableCommonSteps
  intro hMem
  rw [Array.toList_append, List.mem_append] at hMem
  rcases hMem with hCommon | hFam
  · have hIn := (Array.mem_filter.mp (Array.mem_toList_iff.mp hCommon)).1
    have hNot : !ResidentLinker.commonSteps.contains ResidentLinker.Step.byteArraysAvailable = true := by
      decide +kernel
    have hYes := Array.contains_iff_exists_mem_beq.mpr
      ⟨ResidentLinker.Step.byteArraysAvailable, hIn,
        show (ResidentLinker.Step.byteArraysAvailable == ResidentLinker.Step.byteArraysAvailable) = true by decide⟩
    rw [hYes] at hNot; cases hNot
  · have hNot : !ResidentLinker.closedApplicationFamilySteps.contains
        ResidentLinker.Step.byteArraysAvailable = true := by decide +kernel
    have hYes := Array.contains_iff_exists_mem_beq.mpr
      ⟨ResidentLinker.Step.byteArraysAvailable, Array.mem_toList_iff.mp hFam,
        show (ResidentLinker.Step.byteArraysAvailable == ResidentLinker.Step.byteArraysAvailable) = true by decide⟩
    rw [hYes] at hNot; cases hNot

open private internalizeSelected from Fir.Wasm.Emit.ResidentByteArray in
/-- `ResidentByteArray.internalizeAvailableTrusted` (`.byteArraysTrustedAvailable`) installs
`byteArrayGetTrusted` and `ResidentByteArray.decodeNatural32Function` and rewrites probe slots
for `ByteArray.get` whenever `ByteArray.get` is imported (leaving probe slots untouched otherwise). -/
theorem byteArrayGet_step_installs {m out : Fir.Wasm.Module}
    (ok : applyStep false .byteArraysTrustedAvailable m = .ok out) :
    Slots ``ByteArray.get ``ByteArray.get m.functions out.functions ∨
    (Has out.functions [byteArrayGetTrusted, ResidentByteArray.decodeNatural32Function] ∧
     Slots ``ByteArray.get (ResidentByteArray.externalName ``ByteArray.get) m.functions out.functions) := by
  have hOut : OutsideOtherFamilies ``ByteArray.get :=
    outsideOtherFamilies_of_check (fun _ h => by cases h) (by decide +kernel)
  unfold applyStep at ok; dsimp only at ok
  have ok' := CompiledAbi.mapError_ok ok
  unfold ResidentByteArray.internalizeAvailableTrusted at ok'
  dsimp only at ok'
  split at ok'
  · cases ok'; exact .inl (.refl _ _)
  · set ds := ResidentByteArray.externalDeclarations.filter
      (fun d => m.imports.any (·.declaration? == some d))
    have hStep : ∃ mid, Slots ``ByteArray.get ``ByteArray.get m.functions mid.functions ∧
        internalizeSelected mid ds trustedCalls false = .ok out := by
      split at ok'
      · obtain ⟨mid, hPure, hSelOk⟩ := bind_ok ok'
        cases hPure
        exact ⟨m, .refl _ _, hSelOk⟩
      · obtain ⟨mid, hMid, hSelOk⟩ := bind_ok ok'
        exact ⟨mid, scalarBox_slots_id hOut.2.2.2.2.2.2.1 m #[.unbox .uint8] mid
          (CompiledAbi.mapError_ok hMid), hSelOk⟩
    obtain ⟨mid, hMidSlots, hSelOk⟩ := hStep
    have hSl := byteArray_selected_slots (n := ``ByteArray.get) mid ds trustedCalls out hSelOk
    cases hC : ds.contains ``ByteArray.get
    · rw [hC] at hSl
      exact .inl (hMidSlots.trans hSl)
    · rw [hC] at hSl
      right
      have hMemDs : ``ByteArray.get ∈ ds := Array.mem_of_contains_eq_true hC
      have hInExt : ResidentByteArray.externalName ``ByteArray.get ∈ ds.map ResidentByteArray.externalName :=
        Array.mem_map_of_mem hMemDs
      have hSelGet : (selectedInternalHelperNames ds trustedCalls ++
          ds.map ResidentByteArray.externalName).contains byteArrayGetTrusted.name = true :=
        Array.contains_iff_exists_mem_beq.mpr ⟨_, Array.mem_append_right _ hInExt, beq_self_eq_true _⟩
      have hDecInInt : ResidentByteArray.decodeNatural32Name ∈ selectedInternalHelperNames ds trustedCalls := by
        have hOr : (ds.contains `ByteArray.copySlice || ds.contains `ByteArray.get) = true := by
          rw [hC, Bool.or_true]
        have hStep1 : ∀ (a : Array Name) (c : Bool) (x y : Name),
            ResidentByteArray.decodeNatural32Name ∈ a →
            ResidentByteArray.decodeNatural32Name ∈ (if c then (a.push x).push y else a) := by
          intro a c x y ha
          cases c
          · exact ha
          · exact Array.mem_push_of_mem _ (Array.mem_push_of_mem _ ha)
        unfold selectedInternalHelperNames
        dsimp only
        simp only [hOr, ↓reduceIte]
        exact hStep1 _ _ _ _ (Array.mem_push_self ..)
      have hSelDec : (selectedInternalHelperNames ds trustedCalls ++
          ds.map ResidentByteArray.externalName).contains
            ResidentByteArray.decodeNatural32Function.name = true :=
        Array.contains_iff_exists_mem_beq.mpr ⟨_, Array.mem_append_left _ hDecInInt, beq_self_eq_true _⟩
      have hGetInFor : byteArrayGetTrusted ∈ functionsFor trustedCalls := by
        simp [byteArrayGetTrusted, functionsFor, trustedCalls]
      have hDecInFor : ResidentByteArray.decodeNatural32Function ∈ functionsFor trustedCalls := by
        simp [functionsFor, trustedCalls]
      have hGetOut : byteArrayGetTrusted ∈ out.functions :=
        byteArray_selected_has hSelOk hGetInFor hSelGet
      have hDecOut : ResidentByteArray.decodeNatural32Function ∈ out.functions :=
        byteArray_selected_has hSelOk hDecInFor hSelDec
      refine ⟨?_, hMidSlots.trans hSl⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨_, hGetOut, .refl _⟩
      · exact ⟨_, hDecOut, .refl _⟩

/-- The seven proved non-allocating `String` read externals. -/
def StringReadDecl (n : Name) : Prop :=
  n = ``String.compare ∨ n = ``String.decEq ∨ n = ``String.decidableLT ∨
  n = ``String.utf8ByteSize ∨ n = ``String.length ∨
  n = ``String.getUTF8Byte ∨ n = ``String.decodeChar

/-- The `ResidentString` helper list required for each proved `String` read external
(all internal helpers in `ResidentString.internalFunctions`, plus the external helper
and any external `ResidentString` callee it invokes). -/
def stringReadHelpers (n : Name) : List Fir.Wasm.Function :=
  let base := [ResidentString.expectedAllocationFunction, ResidentString.validateFunction,
    ResidentString.byteLengthFunction, ResidentString.countLeadingFunction,
    ResidentString.makeNatural32Function, ResidentString.utf8WidthFunction]
  if n == ``String.compare then ResidentString.stringCompareFunction :: base
  else if n == ``String.decEq then ResidentString.stringDecEqFunction :: ResidentString.stringCompareFunction :: base
  else if n == ``String.decidableLT then ResidentString.stringDecidableLTFunction :: ResidentString.stringCompareFunction :: base
  else if n == ``String.utf8ByteSize then ResidentString.utf8ByteSizeFunction :: base
  else if n == ``String.length then ResidentString.publicLengthFunction :: ResidentString.lengthFunction :: base
  else if n == ``String.getUTF8Byte then ResidentString.getUTF8ByteFunction :: base
  else if n == ``String.decodeChar then ResidentString.decodeCharFunction :: base
  else base

theorem stringReadHelpers_invariants {n : Name} (hDecl : StringReadDecl n) :
    ∀ f ∈ stringReadHelpers n, ReadHelperInvariants f := by
  have hBase : ∀ f ∈ [ResidentString.expectedAllocationFunction, ResidentString.validateFunction,
      ResidentString.byteLengthFunction, ResidentString.countLeadingFunction,
      ResidentString.makeNatural32Function, ResidentString.utf8WidthFunction],
      ReadHelperInvariants f := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact stringExpectedAlloc_invariants
    · exact stringValidate_invariants
    · exact stringByteLength_invariants
    · exact stringCountLeading_invariants
    · exact stringMakeNat32_invariants
    · exact stringUtf8Width_invariants
  rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (intro f hf; simp only [stringReadHelpers, beq_self_eq_true, ↓reduceIte,
      show (``String.decEq == ``String.compare) = false by decide,
      show (``String.decidableLT == ``String.compare) = false by decide,
      show (``String.decidableLT == ``String.decEq) = false by decide,
      show (``String.utf8ByteSize == ``String.compare) = false by decide,
      show (``String.utf8ByteSize == ``String.decEq) = false by decide,
      show (``String.utf8ByteSize == ``String.decidableLT) = false by decide,
      show (``String.length == ``String.compare) = false by decide,
      show (``String.length == ``String.decEq) = false by decide,
      show (``String.length == ``String.decidableLT) = false by decide,
      show (``String.length == ``String.utf8ByteSize) = false by decide,
      show (``String.getUTF8Byte == ``String.compare) = false by decide,
      show (``String.getUTF8Byte == ``String.decEq) = false by decide,
      show (``String.getUTF8Byte == ``String.decidableLT) = false by decide,
      show (``String.getUTF8Byte == ``String.utf8ByteSize) = false by decide,
      show (``String.getUTF8Byte == ``String.length) = false by decide,
      show (``String.decodeChar == ``String.compare) = false by decide,
      show (``String.decodeChar == ``String.decEq) = false by decide,
      show (``String.decodeChar == ``String.decidableLT) = false by decide,
      show (``String.decodeChar == ``String.utf8ByteSize) = false by decide,
      show (``String.decodeChar == ``String.length) = false by decide,
      show (``String.decodeChar == ``String.getUTF8Byte) = false by decide] at hf)
  · rcases List.mem_cons.mp hf with rfl | hb; exact stringCompare_invariants; exact hBase f hb
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact stringDecEq_invariants
    · rcases List.mem_cons.mp hf with rfl | hb; exact stringCompare_invariants; exact hBase f hb
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact stringDecidableLT_invariants
    · rcases List.mem_cons.mp hf with rfl | hb; exact stringCompare_invariants; exact hBase f hb
  · rcases List.mem_cons.mp hf with rfl | hb; exact stringUtf8ByteSize_invariants; exact hBase f hb
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact stringLength_invariants
    · rcases List.mem_cons.mp hf with rfl | hb; exact stringInternalLength_invariants; exact hBase f hb
  · rcases List.mem_cons.mp hf with rfl | hb; exact stringGetUTF8Byte_invariants; exact hBase f hb
  · rcases List.mem_cons.mp hf with rfl | hb; exact stringDecodeChar_invariants; exact hBase f hb

section StringReadStep
open private internalizeSelected implementationHelperNames from Fir.Wasm.Emit.ResidentString

private theorem mem_addUnique_left {a : Array Name} {x y : Name} (hx : x ∈ a) :
    x ∈ Fir.Wasm.addUnique a y := by
  unfold Fir.Wasm.addUnique
  split
  · exact hx
  · exact Array.mem_push_of_mem _ hx

private theorem mem_addUnique_self (a : Array Name) (y : Name) :
    y ∈ Fir.Wasm.addUnique a y := by
  unfold Fir.Wasm.addUnique
  split
  · rename_i hC; exact Array.mem_of_contains_eq_true hC
  · exact Array.mem_push_self ..

private theorem mem_implHelper_of_mem {ds : Array Name} {d : Name} (hd : d ∈ ds) :
    ResidentString.externalName d ∈ implementationHelperNames ds := by
  unfold implementationHelperNames
  have h0 : ResidentString.externalName d ∈ ds.map ResidentString.externalName :=
    Array.mem_map_of_mem hd
  have hStep : ∀ (c : Bool) (a : Array Name) (y : Name),
      ResidentString.externalName d ∈ a →
      ResidentString.externalName d ∈ (if c then Fir.Wasm.addUnique a y else a) := by
    intro c a y ha; split; exact mem_addUnique_left ha; exact ha
  exact hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ h0))))))

private theorem mem_implHelper_compare {ds : Array Name}
    (hC : (ds.contains `String.decEq || ds.contains `String.decidableLT) = true) :
    ResidentString.externalName `String.compare ∈ implementationHelperNames ds := by
  unfold implementationHelperNames
  have hStep : ∀ (c : Bool) (a : Array Name) (y : Name),
      ResidentString.externalName `String.compare ∈ a →
      ResidentString.externalName `String.compare ∈ (if c then Fir.Wasm.addUnique a y else a) := by
    intro c a y ha; split; exact mem_addUnique_left ha; exact ha
  refine hStep _ _ _ (hStep _ _ _ (hStep _ _ _ ?_))
  simp only [hC, ↓reduceIte]
  exact mem_addUnique_self _ _

private theorem mem_implHelper_internalLength {ds : Array Name} (hC : ds.contains `String.length = true) :
    ResidentString.externalName `String.Internal.length ∈ implementationHelperNames ds := by
  unfold implementationHelperNames
  have hStep : ∀ (c : Bool) (a : Array Name) (y : Name),
      ResidentString.externalName `String.Internal.length ∈ a →
      ResidentString.externalName `String.Internal.length ∈ (if c then Fir.Wasm.addUnique a y else a) := by
    intro c a y ha; split; exact mem_addUnique_left ha; exact ha
  refine hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ ?_)))
  simp only [hC, ↓reduceIte]
  exact mem_addUnique_self _ _

private theorem string_selected_has {m out : Fir.Wasm.Module} {ds : Array Name}
    (ok : internalizeSelected m ds false = .ok out) :
    (∀ f ∈ ResidentString.internalFunctions, f ∈ out.functions) ∧
    (∀ f ∈ ResidentString.externalFunctions,
      (implementationHelperNames ds).contains f.name = true → f ∈ out.functions) := by
  have : Post (fun out =>
      (∀ f ∈ ResidentString.internalFunctions, f ∈ out.functions) ∧
      (∀ f ∈ ResidentString.externalFunctions,
        (implementationHelperNames ds).contains f.name = true → f ∈ out.functions))
      (internalizeSelected m ds false) := by
    unfold internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    repeat' with_reducible first
      | exact Post.throw | exact Post.error | refine Post.pure ?_ | refine Post.ok ?_
      | refine Post.ite (fun _ => ?_) (fun _ => ?_) | exact Post.throwBind
      | refine Post.pureBind ?_ | refine Post.keep fun _ _ => ?_ | split | dsimp only
    all_goals
      exact ⟨fun f hf => Array.mem_append_left _ (Array.mem_append_right _ hf),
             fun f hf hc => Array.mem_append_right _ (Array.mem_filter.mpr ⟨hf, hc⟩)⟩
  exact this _ ok

/-- `ResidentString.internalize` (`.stringOperations`) and `ResidentString.internalizeAvailable`
(`.stringOperationsAvailable`) either leave probe slots for `n` unchanged (when `n` is not selected)
or install every helper in `stringReadHelpers n` and rewrite probe slots to
`ResidentString.externalName n`. -/
theorem stringRead_step_installs {s : ResidentLinker.Step}
    (hStep : s = .stringOperations ∨ s = .stringOperationsAvailable)
    {n : Name} (hDecl : StringReadDecl n)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots n n m.functions out.functions ∨
    (Has out.functions (stringReadHelpers n) ∧
     Slots n (ResidentString.externalName n) m.functions out.functions) := by
  have hNotBox : n ∉ ResidentScalarBox.externalDeclarations.toList := by
    have hC : !ResidentScalarBox.externalDeclarations.contains n = true := by
      rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    intro hm
    have hYes := Array.contains_iff_exists_mem_beq.mpr ⟨n, Array.mem_toList_iff.mp hm, beq_self_eq_true n⟩
    rw [hYes] at hC; cases hC
  have handleSelected : ∀ (ds : Array Name), internalizeSelected m ds false = .ok out →
      Slots n n m.functions out.functions ∨
      (Has out.functions (stringReadHelpers n) ∧
       Slots n (ResidentString.externalName n) m.functions out.functions) := by
    intro ds okSel
    have hSl := string_selected_slots (n := n) hNotBox m ds out okSel
    cases hC : ds.contains n
    · rw [hC] at hSl; exact .inl hSl
    · rw [hC] at hSl
      right
      refine ⟨?_, hSl⟩
      obtain ⟨hInt, hExt⟩ := string_selected_has okSel
      have hBase : ∀ f ∈ [ResidentString.expectedAllocationFunction, ResidentString.validateFunction,
          ResidentString.byteLengthFunction, ResidentString.countLeadingFunction,
          ResidentString.makeNatural32Function, ResidentString.utf8WidthFunction],
          ∃ g ∈ out.functions, Same f g := by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨_, hInt _ (by simp [ResidentString.internalFunctions]), .refl _⟩
      have hMemDs : n ∈ ds := Array.mem_of_contains_eq_true hC
      have hOwn : (implementationHelperNames ds).contains (ResidentString.externalName n) = true :=
        Array.contains_iff_exists_mem_beq.mpr ⟨_, mem_implHelper_of_mem hMemDs, beq_self_eq_true _⟩
      rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro f hf; simp only [stringReadHelpers, beq_self_eq_true, ↓reduceIte,
          show (``String.decEq == ``String.compare) = false by decide,
          show (``String.decidableLT == ``String.compare) = false by decide,
          show (``String.decidableLT == ``String.decEq) = false by decide,
          show (``String.utf8ByteSize == ``String.compare) = false by decide,
          show (``String.utf8ByteSize == ``String.decEq) = false by decide,
          show (``String.utf8ByteSize == ``String.decidableLT) = false by decide,
          show (``String.length == ``String.compare) = false by decide,
          show (``String.length == ``String.decEq) = false by decide,
          show (``String.length == ``String.decidableLT) = false by decide,
          show (``String.length == ``String.utf8ByteSize) = false by decide,
          show (``String.getUTF8Byte == ``String.compare) = false by decide,
          show (``String.getUTF8Byte == ``String.decEq) = false by decide,
          show (``String.getUTF8Byte == ``String.decidableLT) = false by decide,
          show (``String.getUTF8Byte == ``String.utf8ByteSize) = false by decide,
          show (``String.getUTF8Byte == ``String.length) = false by decide,
          show (``String.decodeChar == ``String.compare) = false by decide,
          show (``String.decodeChar == ``String.decEq) = false by decide,
          show (``String.decodeChar == ``String.decidableLT) = false by decide,
          show (``String.decodeChar == ``String.utf8ByteSize) = false by decide,
          show (``String.decodeChar == ``String.length) = false by decide,
          show (``String.decodeChar == ``String.getUTF8Byte) = false by decide] at hf)
      · rcases List.mem_cons.mp hf with rfl | hb
        · exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) hOwn, .refl _⟩
        · exact hBase f hb
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) hOwn, .refl _⟩
        · rcases List.mem_cons.mp hf with rfl | hb
          · have hCmp : (implementationHelperNames ds).contains (ResidentString.externalName `String.compare) = true :=
              Array.contains_iff_exists_mem_beq.mpr
                ⟨_, mem_implHelper_compare (by rw [hC]; rfl), beq_self_eq_true _⟩
            exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) hCmp, .refl _⟩
          · exact hBase f hb
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) hOwn, .refl _⟩
        · rcases List.mem_cons.mp hf with rfl | hb
          · have hCmp : (implementationHelperNames ds).contains (ResidentString.externalName `String.compare) = true :=
              Array.contains_iff_exists_mem_beq.mpr
                ⟨_, mem_implHelper_compare (by rw [hC, Bool.or_true]), beq_self_eq_true _⟩
            exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) hCmp, .refl _⟩
          · exact hBase f hb
      · rcases List.mem_cons.mp hf with rfl | hb
        · exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) hOwn, .refl _⟩
        · exact hBase f hb
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) hOwn, .refl _⟩
        · rcases List.mem_cons.mp hf with rfl | hb
          · have hIntLen : (implementationHelperNames ds).contains (ResidentString.externalName `String.Internal.length) = true :=
              Array.contains_iff_exists_mem_beq.mpr
                ⟨_, mem_implHelper_internalLength hC, beq_self_eq_true _⟩
            exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) hIntLen, .refl _⟩
          · exact hBase f hb
      · rcases List.mem_cons.mp hf with rfl | hb
        · exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) hOwn, .refl _⟩
        · exact hBase f hb
      · rcases List.mem_cons.mp hf with rfl | hb
        · exact ⟨_, hExt _ (by simp [ResidentString.externalFunctions]) hOwn, .refl _⟩
        · exact hBase f hb
  rcases hStep with rfl | rfl
  · unfold applyStep at ok; dsimp only at ok
    exact handleSelected _ (CompiledAbi.mapError_ok ok)
  · unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentString.internalizeAvailable at ok'
    dsimp only at ok'
    split at ok'
    · cases ok'; exact .inl (.refl _ _)
    · exact handleSelected _ ok'

end StringReadStep

open private internalizeSelected from Fir.Wasm.Emit.ResidentByteArray in
/-- Every non-String, non-cache, non-tail `ResidentLinker.Step` (including both
`ByteArray` steps!) preserves probe slots `Slots n n` for every proved `String` read external. -/
theorem stringRead_other_step_slots_id {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoTail : isTailCallStep s = false)
    (hNoStr1 : s ≠ .stringOperations)
    (hNoStr2 : s ≠ .stringOperationsAvailable)
    {n : Name} (hDecl : StringReadDecl n)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots n n m.functions out.functions := by
  have hOut : OutsideOtherFamilies n := by
    rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact outsideOtherFamilies_of_check (fun _ h => by cases h) (by decide +kernel)
  have hNotBA : n ∉ ResidentByteArray.externalDeclarations.toList := by
    have hC : !ResidentByteArray.externalDeclarations.contains n = true := by
      rcases hDecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    intro hm
    have hYes := Array.contains_iff_exists_mem_beq.mpr ⟨n, Array.mem_toList_iff.mp hm, beq_self_eq_true n⟩
    rw [hYes] at hC; cases hC
  by_cases hBA1 : s = .byteArraysAvailable
  · subst hBA1
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentByteArray.internalizeAvailable at ok'
    dsimp only at ok'
    split at ok'
    · cases ok'; exact .refl _ _
    · set ds := ResidentByteArray.externalDeclarations.filter
        (fun d => m.imports.any (·.declaration? == some d))
      have hStep : ∃ mid, Slots n n m.functions mid.functions ∧
          internalizeSelected mid ds checkedCalls false = .ok out := by
        split at ok'
        · obtain ⟨mid, hPure, hSelOk⟩ := bind_ok ok'
          cases hPure
          exact ⟨m, .refl _ _, hSelOk⟩
        · obtain ⟨mid, hMid, hSelOk⟩ := bind_ok ok'
          exact ⟨mid, scalarBox_slots_id hOut.2.2.2.2.2.2.1 m #[.unbox .uint8] mid
            (CompiledAbi.mapError_ok hMid), hSelOk⟩
      obtain ⟨mid, hMidSlots, hSelOk⟩ := hStep
      have hSl := byteArray_selected_slots (n := n) mid ds checkedCalls out hSelOk
      rw [not_contains_filter hNotBA] at hSl
      exact hMidSlots.trans hSl
  by_cases hBA2 : s = .byteArraysTrustedAvailable
  · subst hBA2
    unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentByteArray.internalizeAvailableTrusted at ok'
    dsimp only at ok'
    split at ok'
    · cases ok'; exact .refl _ _
    · set ds := ResidentByteArray.externalDeclarations.filter
        (fun d => m.imports.any (·.declaration? == some d))
      have hStep : ∃ mid, Slots n n m.functions mid.functions ∧
          internalizeSelected mid ds trustedCalls false = .ok out := by
        split at ok'
        · obtain ⟨mid, hPure, hSelOk⟩ := bind_ok ok'
          cases hPure
          exact ⟨m, .refl _ _, hSelOk⟩
        · obtain ⟨mid, hMid, hSelOk⟩ := bind_ok ok'
          exact ⟨mid, scalarBox_slots_id hOut.2.2.2.2.2.2.1 m #[.unbox .uint8] mid
            (CompiledAbi.mapError_ok hMid), hSelOk⟩
      obtain ⟨mid, hMidSlots, hSelOk⟩ := hStep
      have hSl := byteArray_selected_slots (n := n) mid ds trustedCalls out hSelOk
      rw [not_contains_filter hNotBA] at hSl
      exact hMidSlots.trans hSl
  · exact other_step_slots_id hOut hNoCache hNoTail hNoStr1 hNoStr2 hBA1 hBA2 ok

open private applySteps from Fir.Wasm.Emit.ResidentLinker in
/-- Any list of installed read helpers (satisfying `ReadHelperInvariants`) stays intact (`Has`)
across ANY sequence of `ResidentLinker.Step` values via `HelperStays.steps`. -/
theorem readHelpers_stay_steps {fs : List Fir.Wasm.Function}
    (hInv : ∀ f ∈ fs, ReadHelperInvariants f)
    {xs : List ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (has : Has m.functions fs)
    (ok : applySteps false xs m = .ok out) :
    Has out.functions fs := by
  intro f mem
  obtain ⟨g, atG, sameG⟩ := has f mem
  obtain ⟨h, atH, sameH⟩ := HelperStays.steps xs m out ok g atG (sameG.settled (hInv f mem).settled)
  exact ⟨h, atH, sameG.trans sameH⟩

end SlotLinking

end FirTalos.Binary.LinkerStringRead
