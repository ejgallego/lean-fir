import FirTalos.Binary.LinkerStringRead
import FirTalos.Binary.ExternalContract
import FirTalos.Binary.ExternalCheckedPass
import FirTalos.Binary.ExternalNameFinish
import FirTalos.Binary.ExternalWordContract
import Fir.Compiler.ContractProbes

/-!
# End-to-End `MeetsContract binaryModel` for Non-Allocating `String`/`ByteArray` Reads

This module connects `FirTalos.Binary.LinkerStringRead` directly to the end-to-end
`MeetsContract binaryModel` binary contract on `d4ee54c35`:

1. **Typed-request dispatch (`TypedScalarHandled`)**: exploits `Spec.Request.typed`
   (introduced in `phase2/typed-values-3`) so untyped or out-of-range private calls
   step to `Spec.Fault.invalid` before invoking the oracle, while well-typed calls
   for `ByteArray.{uget, size, get}` and `String.{getUTF8Byte, decEq, decidableLT,
   compare}` directly yield their `scalarPrimitives.meaning` results.
2. **Live-target factored binary contract (`binaryMeetsContract_regular_or_ground_live`)**:
   factors the hosted simulation and headroom proof through `liveTarget` while
   concluding `MeetsContract binaryModel` for the public `scalarExternalTarget mod`.
3. **General `ByteArrayReadHelper` placement & contract (`byteArrayRead_mixedPlacement`,
   `byteArrayRead_meetsContract`)**: uses `ExternalSlots.link_joint` + `planned_joint`
   together with `LinkerStringRead.byteArrayRead_installs`,
   `LinkerStringRead.closedApplicationAvailablePolicy_no_byteArraysAvailable`, and
   `LinkerStringRead.byteArrayRead_helperFacts` to discharge `MixedPlacement` and prove
   universally quantified `MeetsContract binaryModel` for regular/simple-ground modules
   importing `{ByteArray.size, ByteArray.uget}` (zero `HelperFacts`/`Installs` hypotheses).
4. **Closed compiled non-vacuity control (`ugetControl_meetsContract`, tagged
   `program-instance` / `retain-control`)**: compiles a real LeanIR program calling
   `ByteArray.uget` to `.wasm` bytes via `typedBinaryBackend`, checks concrete execution
   on a 4-byte `ByteArray`, and proves unconditional `MeetsContract binaryModel` with
   zero remaining hypotheses.
-/

set_option autoImplicit false

namespace FirTalos.Binary.StringReadContract

open Lean Lean.Compiler Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Linking FirTalos.Linking.Headroom
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.WasmBinaryDecoder FirTalos.Binary.LinkerStringRead
open FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open private isTailCallStep from Fir.Wasm.Emit.ResidentLinker
open private Guarded KnownUnder.guarded KnownRecycled.underReady alloc_disjoint from FirTalos.Binary.AllocOpsPlaced
open private lowerWithTailCalls_empty_storage from FirTalos.Binary.BinaryScalarContract
open private bind_eq bindList from Fir.LeanIR.Spec.OwnershipParams
open private compiled_code_entry from FirTalos.HostedVoidEntry
open private NoFail noFail_need noFail_ensure noFail_checkedValue noFail_arrayMapM
  from FirTalos.HostedBalancedRC
open private noFail_bindParams from FirTalos.HostedResetReuseExec
open private noFail_observe from FirTalos.HostedGeneralExternalCall

/-! ## Section 1: Typed-request dispatch (`TypedScalarHandled`) and `Request.typed` bridges -/

/-- Like `ScalarHandled`, but conditioned on `q.typed st.rt.heap = true`.
Untyped requests step immediately to `Spec.Fault.invalid` in `Spec.external`
before consulting the oracle. -/
def TypedScalarHandled (m : Spec.Module) (src : Spec.ExternalOracle .bits32)
    (entry : Name) (input : SourceInput) : Prop :=
  ∀ n st, Spec.atTime m (Spec.stickyRcPolicy .bits32) src
    (Spec.start m entry input.args input.rt) n = .inr st →
    ∀ f args, st.control = .call f args →
      ∀ q, Spec.Dispatched m f args q → q.typed st.rt.heap = true →
        Spec.isPanicCore q.name q.attr = false ∧
        ∃ v h w r, scalarPrimitives.meaning q st.rt.heap st.rt.world = .ok v h w r

private def Checked {α : Type} (p : α → Prop) (x : Spec.Exec α) : Prop :=
  x = .error .invalid ∨ ∃ y, x = .ok y ∧ p y

private theorem proceed {α β : Type} {x : Spec.Exec α} {k : α → Spec.Exec β} {p : β → Prop}
    (ok : NoFail x) (next : ∀ a, x = .ok a → Checked p (k a)) :
    Checked p (x >>= k) := by
  cases x with
  | ok a => exact next a rfl
  | error e =>
    cases e with
    | invalid => exact .inl rfl
    | failure err => exact (ok err rfl).elim

private theorem typed_onReply {m : Spec.Module} {src : Spec.ExternalOracle .bits32}
    {q : Spec.Request .bits32} {rt : Spec.Runtime .bits32}
    (priv : PrivateScalarImports m)
    (agrees : Interprets m scalarPrimitives src)
    (wf : q.wellFormed m)
    (typed : q.typed rt.heap = true)
    (handled : ∃ v h w r, scalarPrimitives.meaning q rt.heap rt.world = .ok v h w r) :
    Checked (fun out => out.1.world = rt.world ∧
      Spec.publicTrace m out.1.trace = Spec.publicTrace m rt.trace) (Spec.external src q rt) := by
  have hidden := privateScalarImports_request_private priv wf
  obtain ⟨v, h, w, r, reply⟩ := handled
  have source := (agrees q rt.heap rt.world wf hidden).trans reply
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := leafMeaning_ok
    (run := scalarTable q.name) (q := q) (h := rt.heap) (w := rt.world) reply
  obtain ⟨ordinary, d, found, actual, _⟩ := wf
  rw [Spec.external_ask typed]
  unfold Spec.ask
  rw [ite_eq_right (by simp [ordinary]), source]
  change Checked _ (do
    let x ← Spec.checkedValue v q.result
    Spec.ensure .fir (decide (rt.heap.size ≤ h.size))
    if !q.publicIO then Spec.ensure .fir (rt.world == rt.world)
    let event := Spec.Event.mk q.name (← q.args.mapM (Spec.observe rt.heap))
      (← Spec.observe h x) rt.world none
    return ({rt with heap := h, world := rt.world, trace := rt.trace.push event}, x))
  refine proceed (noFail_checkedValue _ _) ?_
  intro x _
  refine proceed (noFail_ensure _ _) ?_
  intro _ _
  simp only [hidden, Bool.not_false, ↓reduceIte]
  refine proceed (noFail_ensure _ _) ?_
  intro _ _
  refine proceed (noFail_arrayMapM (noFail_observe _) _) ?_
  intro xs _
  refine proceed (noFail_observe _ _) ?_
  intro y _
  refine .inr ⟨_, rfl, rfl, ?_⟩
  simp [Spec.publicTrace, Spec.isPublic, found, actual, ordinary,
    priv _ _ found _ actual]

/-- Every `TypedScalarHandled` module yields `PrivatePureScalarCallsFrom`: untyped
private requests fault as `.invalid`, and typed requests return quietly without
changing world or public trace. -/
theorem TypedScalarHandled.callsFrom {m : Spec.Module} {src : Spec.ExternalOracle .bits32}
    {entry : Name} {input : SourceInput}
    (handled : TypedScalarHandled m src entry input)
    (priv : PrivateScalarImports m) (agrees : Interprets m scalarPrimitives src)
    (accepted : Accepted m entry)
    (regExtern : ∀ f d, m.program.findDecl? f = some d → ∀ attr, d.value = .extern attr →
      (m.metaOf f).initClass = .regular) :
    ClosedSource.PrivatePureScalarCallsFrom m (Spec.stickyRcPolicy .bits32) src entry input := by
  intro n st atState f args call d attr found value _
  unfold Spec.invoke
  rw [found]
  have get (k : Spec.Decl → Spec.Exec (Spec.State .bits32)) :
      (Spec.need (some d) >>= k) = k d := rfl
  rw [get]
  refine proceed noFail_bindParams ?_
  intro env bound
  refine proceed (noFail_need _) ?_
  intro result typeAt
  have regular := regExtern f d found attr value
  simp only [regular, value]
  refine proceed (noFail_ensure _ _) ?_
  intro _ _
  refine proceed (noFail_arrayMapM (fun _ => noFail_need _) _) ?_
  intro xs canon
  let q : Spec.Request .bits32 :=
    ⟨f, d.params, result, xs, (m.metaOf f).publicIO, attr, (m.metaOf f).resultMode⟩
  have dispatch : Spec.Dispatched m f args q :=
    ⟨rfl, d, found, value, rfl, Spec.need_ok typeAt, rfl, rfl, env, bound, canon⟩
  cases hT : q.typed st.rt.heap with
  | false =>
      have hInv : Spec.external src q st.rt = .error .invalid :=
        Spec.external_untyped hT
      dsimp only [q] at hInv
      rw [hInv]
      exact .inl rfl
  | true =>
      obtain ⟨ordinary, success⟩ := handled n st atState f args call q dispatch hT
      have wf := dispatched_wellFormed_of_accepted accepted dispatch ordinary
      rcases typed_onReply (rt := st.rt) priv agrees wf hT success with invalid | ⟨⟨rt, v⟩, ok, world, trace⟩
      · dsimp only [q] at invalid
        rw [invalid]
        exact .inl rfl
      · dsimp only [q] at ok
        rw [ok]
        exact .inr ⟨_, rfl, ⟨_, _, rfl⟩, world, trace, rfl⟩

/-! ### Direct `Request.typed` → `scalarPrimitives.meaning` lemmas for `String` / `ByteArray` reads -/

private theorem live_heap_cell {h : Spec.Heap .bits32} {vs : Array (Spec.Value .bits32)}
    (live : LiveArgs h vs) {l : Spec.Location} (hMem : Spec.Value.object (.heap l) ∈ vs) :
    ∃ c, h[l]? = some c ∧ c.live = true :=
  live l (.root hMem rfl)

private theorem mem_array_head {α : Type} (a : α) (xs : List α) : a ∈ (a :: xs).toArray :=
  Array.mem_def.mpr (by change a ∈ a :: xs; exact .head _)

private theorem mem_array_second {α : Type} (a b : α) (xs : List α) : b ∈ (a :: b :: xs).toArray :=
  Array.mem_def.mpr (by change b ∈ a :: b :: xs; exact .tail _ (.head _))

private theorem admits_byteArray {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (hAdm : Spec.ArgType.admits h v .bytes = true) :
    ∃ l c b, v = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .byteArray b := by
  cases v with
  | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm
  | object r =>
      cases r with
      | tagged _ _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm
      | heap l =>
          simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm
          cases hC : h[l]? with
          | none => rw [hC] at hAdm; cases hAdm
          | some c =>
              rw [hC] at hAdm
              cases hO : c.object with
              | byteArray b => exact ⟨l, c, b, rfl, hC, hO⟩
              | _ => simp_all

private theorem admits_string {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (hAdm : Spec.ArgType.admits h v .string = true) :
    ∃ l c s, v = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .string s := by
  cases v with
  | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm
  | object r =>
      cases r with
      | tagged _ _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm
      | heap l =>
          simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm
          cases hC : h[l]? with
          | none => rw [hC] at hAdm; cases hAdm
          | some c =>
              rw [hC] at hAdm
              cases hO : c.object with
              | string s => exact ⟨l, c, s, rfl, hC, hO⟩
              | _ => simp_all

private theorem admits_nat {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (hAdm : Spec.ArgType.admits h v .nat = true) :
    (∃ (n : Nat) (hb : n ≤ WordSize.bits32.maxTaggedPayload), v = .object (.tagged n hb)) ∨
    (∃ l c n, v = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .natural n) := by
  cases v with
  | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm
  | object r =>
      cases r with
      | tagged n hb => exact .inl ⟨n, hb, rfl⟩
      | heap l =>
          simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm
          cases hC : h[l]? with
          | none => rw [hC] at hAdm; cases hAdm
          | some c =>
              rw [hC] at hAdm
              cases hO : c.object with
              | natural n => exact .inr ⟨l, c, n, rfl, hC, hO⟩
              | _ => simp_all

/-- On `d4ee54c35`, `q.typed h = true` directly supplies both the live `ByteArray`
object and the erased-proof index bound `i.toNat < b.size` for `ByteArray.uget`. -/
private theorem fn3?_apply {α β γ δ : Type} [Leaf α] [Leaf β] [Leaf γ] [Leaf δ]
    (f : α → β → γ → Option δ) (x y z : Content)
    (a : α) (b : β) (c : γ) (d : δ)
    (hx : Leaf.read x = some a) (hy : Leaf.read y = some b) (hz : Leaf.read z = some c)
    (hf : f a b c = some d) :
    fn3? f [x, y, z] = some (Leaf.give d) := by
  simp [fn3?, hx, hy, hz, hf]

theorem byteArrayUget_typed_meaning {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {w : Nat}
    (hName : q.name = ``ByteArray.uget)
    (hPriv : q.publicIO = false)
    (hMode : q.resultMode = .owned)
    (hRes : q.result = .scalar .uint8)
    (hParams : ∃ p0 p1 p2, q.params = #[p0, p1, p2] ∧ p0.borrow = true)
    (hArg1 : ∀ v, q.args[1]? = some v → ∃ i : BitVec 32, v = .scalar (.usize i))
    (hArg2 : ∀ v, q.args[2]? = some v → v = .erased)
    (hTyped : q.typed h = true)
    (hLive : LiveArgs h q.args) :
    ∃ (b : ByteArray) (i : BitVec 32) (hLt : i.toNat < b.size),
      scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 (b.get i.toNat hLt))) h w none := by
  unfold Spec.Request.typed at hTyped
  rw [hName, hPriv] at hTyped
  simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes, Spec.provedIndex, beq_self_eq_true,
    Bool.or_true, Bool.true_or, Bool.not_true, Bool.false_or] at hTyped
  obtain ⟨⟨hLen, hAll⟩, hRange⟩ := hTyped
  have hSz : q.args.size = 3 := by
    have : 3 = q.args.size := by simpa using hLen
    omega
  obtain ⟨v0, v1, v2, hArgs⟩ : ∃ v0 v1 v2, q.args = #[v0, v1, v2] := by
    cases hL : q.args.toList with
    | nil => simp [Array.size_eq_length_toList, hL] at hSz
    | cons a l1 =>
      cases l1 with
      | nil => simp [Array.size_eq_length_toList, hL] at hSz
      | cons b l2 =>
        cases l2 with
        | nil => simp [Array.size_eq_length_toList, hL] at hSz
        | cons c l3 =>
          cases l3 with
          | nil => exact ⟨a, b, c, Array.toList_inj.mp (by simpa using hL)⟩
          | cons _ _ => simp [Array.size_eq_length_toList, hL] at hSz
  rw [hArgs] at hAll hRange hLive hArg1 hArg2
  have hAdm0 : Spec.ArgType.admits h v0 .bytes = true := by
    change ([Spec.ArgType.bytes, .any, .any].zip [v0, v1, v2]).all
      (fun (t, v) => t.admits h v) = true at hAll
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
    exact hAll.1
  obtain ⟨l, c, b, rfl, hCell, hObj⟩ := admits_byteArray hAdm0
  obtain ⟨c', hCell', hCLive⟩ := live_heap_cell hLive (mem_array_head _ _)
  rw [hCell] at hCell'; cases hCell'
  cases c with
  | mk obj rc pers frz live =>
    simp only at hObj hCLive
    subst hObj; subst hCLive
    obtain ⟨i, rfl⟩ := hArg1 v1 (by simp)
    have hv2 : v2 = .erased := hArg2 v2 (by simp)
    subst hv2
    change Spec.inRange h [.object (.heap l), .scalar (.usize i), .erased] = true at hRange
    simp only [Spec.inRange, Spec.lengthOf, Spec.indexOf, hCell,
      decide_eq_true_eq] at hRange
    obtain ⟨p0, p1, p2, hPs, hB0⟩ := hParams
    refine ⟨b, i, hRange, ?_⟩
    change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
    unfold leafMeaning
    have hLent : allLent q.params q.args = true := by
      simp [allLent, hPs, hArgs, hB0, Spec.Value.loc?]
    have hCont : contents h q.args =
        some [.leaf (.byteArray b), .scalar (.usize i), .erased] := by
      simp [contents, hArgs, content, hCell, isLeaf]
    have hTab : (leafTable q.name).bind (fun f => f [.leaf (.byteArray b), .scalar (.usize i), .erased]) =
        some (.scalar (.uint8 (b.get i.toNat hRange))) := by
      rw [hName]
      exact fn3?_apply _ _ _ _ b i .mk (b.get i.toNat hRange) rfl rfl rfl (by
        split
        · rfl
        · contradiction)
    simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType,
      Spec.ScalarValue.type]; rfl

/-- On `d4ee54c35`, `q.typed h = true` supplies the live `ByteArray` for `ByteArray.size`;
when `b.size ≤ maxTaggedPayload`, `scalarPrimitives.meaning` returns the tagged immediate size. -/
theorem byteArraySize_typed_meaning {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {w : Nat}
    (hName : q.name = ``ByteArray.size)
    (hPriv : q.publicIO = false)
    (hMode : q.resultMode = .owned)
    (hRes : q.result = .tagged)
    (hParams : ∃ p0, q.params = #[p0] ∧ p0.borrow = true)
    (hTyped : q.typed h = true)
    (hLive : LiveArgs h q.args) :
    ∃ (l : Spec.Location) (c : Spec.HeapCell .bits32) (b : ByteArray),
      q.args = #[.object (.heap l)] ∧ h[l]? = some c ∧ c.live = true ∧ c.object = .byteArray b ∧
      ∀ (hBound : b.size ≤ WordSize.bits32.maxTaggedPayload),
        scalarPrimitives.meaning q h w = .ok (.object (.tagged b.size hBound)) h w none := by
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
  have hAdm0 : Spec.ArgType.admits h v0 .bytes = true := by
    change ([Spec.ArgType.bytes].zip [v0]).all (fun (t, v) => t.admits h v) = true at hAll
    simpa using hAll
  obtain ⟨l, c, b, rfl, hCell, hObj⟩ := admits_byteArray hAdm0
  obtain ⟨c', hCell', hCLive⟩ := live_heap_cell hLive (mem_array_head _ _)
  rw [hCell] at hCell'; cases hCell'
  obtain ⟨p0, hPs, hB0⟩ := hParams
  refine ⟨l, c, b, hArgs, hCell, hCLive, hObj, fun hBound => ?_⟩
  change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
  unfold leafMeaning
  have hLent : allLent q.params q.args = true := by
    simp [allLent, hPs, hArgs, hB0, Spec.Value.loc?]
  have hCont : contents h q.args = some [.leaf (.byteArray b)] := by
    simp [contents, hArgs, content, hCell, hCLive, hObj, isLeaf]
  have hTab : (leafTable q.name).bind (fun f => f [.leaf (.byteArray b)]) =
      some (.tagged b.size hBound) := by
    rw [hName]
    change some (if h : b.size ≤ WordSize.bits32.maxTaggedPayload then
        Content.tagged b.size h else Content.leaf (Spec.HeapObject.natural b.size)) = _
    rw [dite_eq_left hBound]
  simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType]; rfl

/-- On `d4ee54c35`, `q.typed h = true` directly supplies the live `ByteArray`, `Nat` index,
and erased-proof bound `i < b.size` for `ByteArray.get`. -/
theorem byteArrayGet_typed_meaning {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {w : Nat}
    (hName : q.name = ``ByteArray.get)
    (hPriv : q.publicIO = false)
    (hMode : q.resultMode = .owned)
    (hRes : q.result = .scalar .uint8)
    (hParams : ∃ p0 p1 p2, q.params = #[p0, p1, p2] ∧ p0.borrow = true ∧ p1.borrow = true)
    (hArg2 : ∀ v, q.args[2]? = some v → v = .erased)
    (hTyped : q.typed h = true)
    (hLive : LiveArgs h q.args) :
    ∃ (b : ByteArray) (i : Nat) (hLt : i < b.size),
      scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 (b.get i hLt))) h w none := by
  unfold Spec.Request.typed at hTyped
  rw [hName, hPriv] at hTyped
  simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes, Spec.provedIndex, beq_self_eq_true,
    Bool.or_true, Bool.true_or, Bool.not_true, Bool.false_or] at hTyped
  obtain ⟨⟨hLen, hAll⟩, hRange⟩ := hTyped
  have hSz : q.args.size = 3 := by
    have : 3 = q.args.size := by simpa using hLen
    omega
  obtain ⟨v0, v1, v2, hArgs⟩ : ∃ v0 v1 v2, q.args = #[v0, v1, v2] := by
    cases hL : q.args.toList with
    | nil => simp [Array.size_eq_length_toList, hL] at hSz
    | cons a l1 =>
      cases l1 with
      | nil => simp [Array.size_eq_length_toList, hL] at hSz
      | cons b l2 =>
        cases l2 with
        | nil => simp [Array.size_eq_length_toList, hL] at hSz
        | cons c l3 =>
          cases l3 with
          | nil => exact ⟨a, b, c, Array.toList_inj.mp (by simpa using hL)⟩
          | cons _ _ => simp [Array.size_eq_length_toList, hL] at hSz
  rw [hArgs] at hAll hRange hLive hArg2
  have hAdm01 : Spec.ArgType.admits h v0 .bytes = true ∧ Spec.ArgType.admits h v1 .nat = true := by
    change ([Spec.ArgType.bytes, .nat, .any].zip [v0, v1, v2]).all
      (fun (t, v) => t.admits h v) = true at hAll
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
    exact ⟨hAll.1, hAll.2.1⟩
  obtain ⟨l, c, b, rfl, hCell, hObj⟩ := admits_byteArray hAdm01.1
  obtain ⟨c', hCell', hCLive⟩ := live_heap_cell hLive (mem_array_head _ _)
  rw [hCell] at hCell'; cases hCell'
  cases c with
  | mk obj rc pers frz live =>
    simp only at hObj hCLive
    subst hObj; subst hCLive
    have hv2 : v2 = .erased := hArg2 v2 (by simp)
    subst hv2
    obtain ⟨p0, p1, p2, hPs, hB0, hB1⟩ := hParams
    rcases admits_nat hAdm01.2 with ⟨i, hB, rfl⟩ | ⟨li, ci, i, rfl, hCellI, hObjI⟩
    · change Spec.inRange h [.object (.heap l), .object (.tagged i hB), .erased] = true at hRange
      simp only [Spec.inRange, Spec.lengthOf, Spec.indexOf, hCell,
        decide_eq_true_eq] at hRange
      refine ⟨b, i, hRange, ?_⟩
      change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
      unfold leafMeaning
      have hLent : allLent q.params q.args = true := by
        simp [allLent, hPs, hArgs, hB0, hB1, Spec.Value.loc?]
      have hCont : contents h q.args = some [.leaf (.byteArray b), .tagged i hB, .erased] := by
        simp [contents, hArgs, content, hCell, isLeaf]
      have hTab : (leafTable q.name).bind (fun f => f [.leaf (.byteArray b), .tagged i hB, .erased]) =
          some (.scalar (.uint8 (b.get i hRange))) := by
        rw [hName]
        exact fn3?_apply _ _ _ _ b i .mk (b.get i hRange) rfl rfl rfl (by simp [hRange])
      simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType,
        Spec.ScalarValue.type]; rfl
    · obtain ⟨ci', hCellI', hCiLive⟩ := live_heap_cell hLive (mem_array_second _ _ _)
      rw [hCellI] at hCellI'; cases hCellI'
      cases ci with
      | mk objI rcI persI frzI liveI =>
        simp only at hObjI hCiLive
        subst hObjI; subst hCiLive
        change Spec.inRange h [.object (.heap l), .object (.heap li), .erased] = true at hRange
        simp only [Spec.inRange, Spec.lengthOf, Spec.indexOf, hCell,
          hCellI, decide_eq_true_eq] at hRange
        refine ⟨b, i, hRange, ?_⟩
        change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
        unfold leafMeaning
        have hLent : allLent q.params q.args = true := by
          simp [allLent, hPs, hArgs, hB0, hB1, Spec.Value.loc?]
        have hCont : contents h q.args = some [.leaf (.byteArray b), .leaf (.natural i), .erased] := by
          simp [contents, hArgs, content, hCell, hCellI, isLeaf]
        have hTab : (leafTable q.name).bind (fun f => f [.leaf (.byteArray b), .leaf (.natural i), .erased]) =
            some (.scalar (.uint8 (b.get i hRange))) := by
          rw [hName]
          exact fn3?_apply _ _ _ _ b i .mk (b.get i hRange) rfl rfl rfl (by simp [hRange])
        simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType,
          Spec.ScalarValue.type]; rfl

/-- On `d4ee54c35`, `q.typed h = true` directly supplies the live `String`, `Nat` byte offset,
and erased-proof bound `p < s.rawEndPos` for `String.getUTF8Byte`. -/
theorem stringGetUTF8Byte_typed_meaning {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {w : Nat}
    (hName : q.name = ``String.getUTF8Byte)
    (hPriv : q.publicIO = false)
    (hMode : q.resultMode = .owned)
    (hRes : q.result = .scalar .uint8)
    (hParams : ∃ p0 p1 p2, q.params = #[p0, p1, p2] ∧ p0.borrow = true ∧ p1.borrow = true)
    (hArg2 : ∀ v, q.args[2]? = some v → v = .erased)
    (hTyped : q.typed h = true)
    (hLive : LiveArgs h q.args) :
    ∃ (s : String) (p : String.Pos.Raw) (hLt : p < s.rawEndPos),
      scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 (s.getUTF8Byte p hLt))) h w none := by
  unfold Spec.Request.typed at hTyped
  rw [hName, hPriv] at hTyped
  simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes, Spec.provedIndex, beq_self_eq_true,
    Bool.or_true, Bool.not_true] at hTyped
  obtain ⟨⟨hLen, hAll⟩, hRange⟩ := hTyped
  have hSz : q.args.size = 3 := by
    have : 3 = q.args.size := by simpa using hLen
    omega
  obtain ⟨v0, v1, v2, hArgs⟩ : ∃ v0 v1 v2, q.args = #[v0, v1, v2] := by
    cases hL : q.args.toList with
    | nil => simp [Array.size_eq_length_toList, hL] at hSz
    | cons a l1 =>
      cases l1 with
      | nil => simp [Array.size_eq_length_toList, hL] at hSz
      | cons b l2 =>
        cases l2 with
        | nil => simp [Array.size_eq_length_toList, hL] at hSz
        | cons c l3 =>
          cases l3 with
          | nil => exact ⟨a, b, c, Array.toList_inj.mp (by simpa using hL)⟩
          | cons _ _ => simp [Array.size_eq_length_toList, hL] at hSz
  rw [hArgs] at hAll hRange hLive hArg2
  have hAdm01 : Spec.ArgType.admits h v0 .string = true ∧ Spec.ArgType.admits h v1 .nat = true := by
    change ([Spec.ArgType.string, .nat, .any].zip [v0, v1, v2]).all
      (fun (t, v) => t.admits h v) = true at hAll
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
    exact ⟨hAll.1, hAll.2.1⟩
  obtain ⟨l, c, s, rfl, hCell, hObj⟩ := admits_string hAdm01.1
  obtain ⟨c', hCell', hCLive⟩ := live_heap_cell hLive (mem_array_head _ _)
  rw [hCell] at hCell'; cases hCell'
  cases c with
  | mk obj rc pers frz live =>
    simp only at hObj hCLive
    subst hObj; subst hCLive
    have hv2 : v2 = .erased := hArg2 v2 (by simp)
    subst hv2
    obtain ⟨p0, p1, p2, hPs, hB0, hB1⟩ := hParams
    rcases admits_nat hAdm01.2 with ⟨i, hB, rfl⟩ | ⟨li, ci, i, rfl, hCellI, hObjI⟩
    · change Spec.inRange h [.object (.heap l), .object (.tagged i hB), .erased] = true at hRange
      simp only [Spec.inRange, Spec.lengthOf, Spec.indexOf, hCell,
        decide_eq_true_eq] at hRange
      have hLt : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := hRange
      refine ⟨s, ⟨i⟩, hLt, ?_⟩
      change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
      unfold leafMeaning
      have hLent : allLent q.params q.args = true := by
        simp [allLent, hPs, hArgs, hB0, hB1, Spec.Value.loc?]
      have hCont : contents h q.args = some [.leaf (.string s), .tagged i hB, .erased] := by
        simp [contents, hArgs, content, hCell, isLeaf]
      have hTab : (leafTable q.name).bind (fun f => f [.leaf (.string s), .tagged i hB, .erased]) =
          some (.scalar (.uint8 (s.getUTF8Byte ⟨i⟩ hLt))) := by
        rw [hName]
        exact fn3?_apply _ _ _ _ s (⟨i⟩ : String.Pos.Raw) .mk (s.getUTF8Byte ⟨i⟩ hLt) rfl rfl rfl (by simp [hLt])
      simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType,
        Spec.ScalarValue.type]; rfl
    · obtain ⟨ci', hCellI', hCiLive⟩ := live_heap_cell hLive (mem_array_second _ _ _)
      rw [hCellI] at hCellI'; cases hCellI'
      cases ci with
      | mk objI rcI persI frzI liveI =>
        simp only at hObjI hCiLive
        subst hObjI; subst hCiLive
        change Spec.inRange h [.object (.heap l), .object (.heap li), .erased] = true at hRange
        simp only [Spec.inRange, Spec.lengthOf, Spec.indexOf, hCell,
          hCellI, decide_eq_true_eq] at hRange
        have hLt : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := hRange
        refine ⟨s, ⟨i⟩, hLt, ?_⟩
        change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
        unfold leafMeaning
        have hLent : allLent q.params q.args = true := by
          simp [allLent, hPs, hArgs, hB0, hB1, Spec.Value.loc?]
        have hCont : contents h q.args = some [.leaf (.string s), .leaf (.natural i), .erased] := by
          simp [contents, hArgs, content, hCell, hCellI, isLeaf]
        have hTab : (leafTable q.name).bind (fun f => f [.leaf (.string s), .leaf (.natural i), .erased]) =
            some (.scalar (.uint8 (s.getUTF8Byte ⟨i⟩ hLt))) := by
          rw [hName]
          exact fn3?_apply _ _ _ _ s (⟨i⟩ : String.Pos.Raw) .mk (s.getUTF8Byte ⟨i⟩ hLt) rfl rfl rfl (by simp [hLt])
        simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType,
          Spec.ScalarValue.type]; rfl

/-- On `d4ee54c35`, `q.typed h = true` directly supplies both live `String` arguments
for `String.decEq`, `String.decidableLT`, and `String.compare`. -/
theorem stringPair_typed_meaning {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {w : Nat}
    (hName : q.name = ``String.decEq ∨ q.name = ``String.decidableLT ∨ q.name = ``String.compare)
    (hPriv : q.publicIO = false)
    (hMode : q.resultMode = .owned)
    (hRes : q.result = .scalar .uint8)
    (hParams : ∃ p0 p1, q.params = #[p0, p1] ∧ p0.borrow = true ∧ p1.borrow = true)
    (hTyped : q.typed h = true)
    (hLive : LiveArgs h q.args) :
    ∃ (b : UInt8), scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 b)) h w none := by
  have hArgTy : Spec.argTypes .bits32 q.name = some [.string, .string] := by
    rcases hName with hN | hN | hN <;> (rw [hN]; rfl)
  unfold Spec.Request.typed at hTyped
  rw [hPriv, hArgTy] at hTyped
  simp only [Bool.false_or, Bool.and_eq_true] at hTyped
  obtain ⟨⟨hLen, hAll⟩, _⟩ := hTyped
  have hSz : q.args.size = 2 := by
    have : 2 = q.args.size := by simpa using hLen
    omega
  obtain ⟨v0, v1, hArgs⟩ : ∃ v0 v1, q.args = #[v0, v1] := by
    cases hL : q.args.toList with
    | nil => simp [Array.size_eq_length_toList, hL] at hSz
    | cons a l1 =>
      cases l1 with
      | nil => simp [Array.size_eq_length_toList, hL] at hSz
      | cons b l2 =>
        cases l2 with
        | nil => exact ⟨a, b, Array.toList_inj.mp (by simpa using hL)⟩
        | cons _ _ => simp [Array.size_eq_length_toList, hL] at hSz
  rw [hArgs] at hAll hLive
  have hAdm01 : Spec.ArgType.admits h v0 .string = true ∧ Spec.ArgType.admits h v1 .string = true := by
    change ([Spec.ArgType.string, .string].zip [v0, v1]).all
      (fun (t, v) => t.admits h v) = true at hAll
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
    exact ⟨hAll.1, hAll.2.1⟩
  obtain ⟨l0, c0, s0, rfl, hCell0, hObj0⟩ := admits_string hAdm01.1
  obtain ⟨l1, c1, s1, rfl, hCell1, hObj1⟩ := admits_string hAdm01.2
  obtain ⟨c0', hCell0', hLive0⟩ := live_heap_cell hLive (mem_array_head _ _)
  rw [hCell0] at hCell0'; cases hCell0'
  obtain ⟨c1', hCell1', hLive1⟩ := live_heap_cell hLive (mem_array_second _ _ _)
  rw [hCell1] at hCell1'; cases hCell1'
  obtain ⟨p0, p1, hPs, hB0, hB1⟩ := hParams
  have hLent : allLent q.params q.args = true := by
    simp [allLent, hPs, hArgs, hB0, hB1, Spec.Value.loc?]
  have hCont : contents h q.args = some [.leaf (.string s0), .leaf (.string s1)] := by
    simp [contents, hArgs, content, hCell0, hLive0, hObj0, hCell1, hLive1, hObj1, isLeaf]
  rcases hName with hN | hN | hN
  · refine ⟨if decide (s0 = s1) then 1 else 0, ?_⟩
    change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
    unfold leafMeaning
    have hTab : (leafTable q.name).bind (fun f => f [.leaf (.string s0), .leaf (.string s1)]) =
        some (.scalar (.uint8 (if decide (s0 = s1) then 1 else 0))) := by
      rw [hN]; rfl
    simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType,
      Spec.ScalarValue.type]; rfl
  · refine ⟨if decide (s0 < s1) then 1 else 0, ?_⟩
    change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
    unfold leafMeaning
    have hTab : (leafTable q.name).bind (fun f => f [.leaf (.string s0), .leaf (.string s1)]) =
        some (.scalar (.uint8 (if decide (s0 < s1) then 1 else 0))) := by
      rw [hN]; rfl
    simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType,
      Spec.ScalarValue.type]; rfl
  · refine ⟨match String.compare s0 s1 with | .lt => 0 | .eq => 1 | .gt => 2, ?_⟩
    change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
    unfold leafMeaning
    have hTab : (leafTable q.name).bind (fun f => f [.leaf (.string s0), .leaf (.string s1)]) =
        some (.scalar (.uint8 (match String.compare s0 s1 with | .lt => 0 | .eq => 1 | .gt => 2))) := by
      rw [hN]; rfl
    simp [hLent, hMode, hCont, hTab, answerable, build, hRes, Spec.Value.matchesType,
      Spec.ScalarValue.type]; rfl

/-! ## Section 2: `liveTarget`-factored end-to-end `MeetsContract binaryModel` -/

set_option maxHeartbeats 1100000 in
/-- Factor the intermediate target oracle `tgt` separately from the public target
oracle `publicTarget` in `external_headroom` (mirroring `external_headroom_constants`). -/
theorem external_headroom_via {Ext : Name → Prop} {mod : Spec.Module}
    {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    {code : Linker.Code} {ρ : Nat → Nat} {tgt : TargetOracle}
    (publicTarget : TargetOracle)
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (imports : SupportedExternalKeys Ext artifact.artifact.source)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (oracleRel : OracleRel mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt)
    (frugal : Frugal mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt)
    (grows : ExternalCallCursorGrow Ext (hostedServices.externals tgt))
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ)
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround) :
    let art := artifact.artifact
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    (∀ input, legal artifact.abi input → ∀ n tr world why,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry input.args input.rt) n ≠ .inl (.definedFail tr world why)) →
    (∀ input init, legal artifact.abi input → starts input init →
      (∃ base : Nat, base + floorBytes < wordModulus ∧
        init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap) →
      ∀ prims other, Hosts mod prims (binaryHeapRel art) other publicTarget →
      Frugal mod (binaryHeapRel art) other publicTarget →
      SmallRun mod other entry input → SmallRun mod src entry input) →
    (h.artifact.symbolic = art.source →
      Renaming.Tables art.source (prepare art.source) (Fir.Wasm.Emit.BinaryNames.reference art.source) →
      ∀ hosts, resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded → ∀ input init,
      legal artifact.abi input → starts input init →
      PinnedRoomOperations art h.artifact code ρ rows hosts tgt init) →
    NoExhaustionWithinHeadroom artifact legal (RelatedStart (binaryHeapRel art))
      (binaryModel.FitsHeadroom art publicTarget mod entry) (binaryModel.Behaves publicTarget) := by
  intro art legal starts noFail transfer ops input init valid start room tr w ev behavior
  obtain ⟨out, run, matchOut⟩ := behavior
  cases out <;> cases matchOut
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  obtain ⟨rows, decoded, d⟩ := compileBinaryArtifact_decodes compiled
  obtain ⟨link, same, tables⟩ := EntryLink.compiled compiled h empty
  obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolve
  have importsH : SupportedExternalKeys Ext h.artifact.symbolic := same.symm ▸ imports
  have route : RoutedEntryGrowth h hosts tgt := by
    intro m n r mid order adapted resolution
    have resolvedN : resolveHostsIn (.lists CallGuard.strict) n = .ok hosts := by
      rwa [order.output, resolveHostsIn_eliminateDirectSelfCalls _ order.elim] at resolution
    have importsN : SupportedExternalKeys Ext n := by
      obtain ⟨_, _, moduleEq⟩ := eliminateDirectSelfCalls_module_eq order.elim
      unfold SupportedExternalKeys at importsH
      rw [order.output, moduleEq] at importsH
      exact importsH
    intro c trap i s t fixed step
    exact growingAt_of_importedCallsGrowAt
      (importedCallsGrowAt_of_resolved_externalImports adapted resolvedN importsN grows) fixed step
  obtain ⟨bound, prims, oracle, host, cost, small⟩ := room
  have smallSrc := transfer input init valid start bound prims oracle host cost small
  have operations := ops same tables hosts resolved rows decoded d input init valid start
  obtain ⟨_, _, _, found, isCode, repr⟩ := compiled_code_entry h accepted
  have requested := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  obtain ⟨live, target, localFn, offset, f, row, params, _⟩ :=
    requested_entry (code := code) (ρ := ρ) compiled d requested link artifact.exported
  obtain ⟨world, am, state, args⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  let initial := binaryHostedInit art rows blocks init
  have startH := binaryHostedInit_related (blocks := blocks) (input := input) (init := init)
    artifact h same d ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩
  have count : init.args.size = f.numParams :=
    args.1.trans ((binary_entry_arity compiled link artifact.exported valid).trans params.symm)
  have body := entry_bounded_with_externals (init := initial) (tgt := tgt) h accepted link.empty
    found kind isCode repr valid startH resolved row count bound admissible oracleRel frugal
    smallSrc (noFail input valid) route
  have realRow := offset.symm ▸ row
  have growth : GrowingAt h.artifact.adapted.wasmModule hosts.env (hostedServices.externals tgt) :=
    growingAt_of_importedCallsGrowAt (importedCallsGrowAt_of_resolved_externalImports
      h.artifact.adaptedFromSource resolved importsH grows)
  have outer := hostedCall_bounded_external (hosted := h.artifact) (tgt := tgt)
    (a := entryStore h.artifact initial (hostedServices.externals tgt))
    resolved localFn realRow count rfl growth body
  exact pinned_binary_excludes (init := init) (tgt := tgt) compiled d link layout resolved related
    localFn realRow count operations (binarySlots_empty empty) live outer (target.symm ▸ run) tr w ev rfl

private theorem noGround_of_empty_hosted {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (empty : art.artifact.symbolic.initializers = #[]) :
    ∀ n ∈ Fir.Wasm.cachedDeclarationNames mod.program,
      (mod.metaOf n).initClass ≠ .simpleGround := by
  have noCaches : Fir.Wasm.cachedDeclarationNames mod.program = #[] := by
    rw [← hostedArtifact_initializers_eq art.compiled, empty]
  intro n mem
  rw [noCaches] at mem
  simp at mem

private theorem hostedMeetsContract_regular_or_ground_live {mod : Spec.Module}
    {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : art.artifact.symbolic.initializers = #[])
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (noLeaf : ModuleScalarNoLeaf mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src) :
    MeetsContract (hostedModelIn (.lists FirTalos.Concrete.CallGuard.strict) hostedServices)
      art src (liveTarget mod (ClosureTables.ofModule art.artifact.symbolic) (scalarExternalTarget mod)) := by
  have hRel := live_oracleRel (privateScalarLeaf_oracleRel
    (tables := ClosureTables.ofModule art.artifact.symbolic) privateImports noLeaf agrees)
  rcases kind with regular | ground
  · exact compiled_meetsContract_of_protocol art src _ accepted
      (noGround_of_empty_hosted art empty) admissible hRel (.inl regular)
  · obtain ⟨d, body, t, found, code, repr⟩ := compiled_code_entry art accepted
    have nullary : d.params = #[] := by
      cases emptyParams : d.params.isEmpty with
      | true => simpa using emptyParams
      | false =>
        have reg := regular_of_nonempty_params accepted found emptyParams
        rw [ground] at reg
        cases reg
    exact compiled_meetsContract_of_simpleGround art src _ accepted
      (noGround_of_empty_hosted art empty) admissible hRel found nullary ground code repr

set_option maxHeartbeats 1200000 in
/-- End-to-end 3-clause `MeetsContract binaryModel` for regular and simple-ground entries
whose external placement is proved over `liveTarget`, using `TypedScalarHandled`.
The final contract is stated over the public `scalarExternalTarget mod`. -/
theorem binaryMeetsContract_regular_or_ground_live {Ext : Name → Prop}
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
    (nonallocating : Fir.Compiler.Primitives.ScalarExternalNoLeaf Ext)
    (imports : ExternalImports Ext artifact.artifact.source)
    (noPanic : ¬ Ext ResidentPanicReport.panicFunction.name)
    (fresh : ∀ name, Ext name → ∀ f ∈ artifact.artifact.source.functions,
      name ≠ BinaryNames.reference artifact.artifact.source f.name)
    (placed : MixedPlacement Ext entries artifact.artifact h.artifact
      (liveTarget mod (ClosureTables.ofModule h.artifact.symbolic) (scalarExternalTarget mod)))
    (handled : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      TypedScalarHandled mod src entry input)
    (transfer : ScalarWitnessTransfer artifact src) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  let tgt := liveTarget mod (ClosureTables.ofModule h.artifact.symbolic) (scalarExternalTarget mod)
  have calls : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      ClosedSource.PrivatePureScalarCallsFrom mod (Spec.stickyRcPolicy .bits32) src entry input :=
    fun input legal => (handled input legal).callsFrom privateImports agrees accepted regExtern
  have noLeaf : ModuleScalarNoLeaf mod := by
    intro req wf
    obtain ⟨_, d, found, external, _⟩ := wf
    exact nonallocating req.name (covered _ d found _ external)
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨c, ρ, layout, external, runtime⟩ :=
    placed.resolve compiled empty imports noPanic fresh
  obtain ⟨link, _, _⟩ := EntryLink.compiled compiled h empty
  have hosted : MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices) h src tgt :=
    hostedMeetsContract_regular_or_ground_live h accepted link.empty kind privateImports noLeaf
      admissible agrees
  have suppKeys : SupportedExternalKeys Ext artifact.artifact.source := by
    intro i mem
    rcases imports i mem with ⟨op, eq, _⟩ | supported
    · exact .inl ⟨op, eq⟩
    · exact .inr supported
  refine ⟨binaryArtifactRefines_of_pinned (tgt := tgt) artifact h accepted empty layout ?_ ?_ hosted.1,
    external_headroom_via (tgt := tgt) (scalarExternalTarget mod) artifact h accepted empty
      suppKeys admissible
      (live_oracleRel (privateScalarLeaf_oracleRel privateImports noLeaf agrees))
      (live_frugal (privateScalarLeaf_frugal privateImports agrees))
      (live_cursorGrow (hostedScalar_cursorGrow (mod := mod) nonallocating))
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

/-! ## Section 3: General `MixedPlacement` and `MeetsContract binaryModel` for `ByteArrayReadHelper` -/

private theorem byteArrayRead_link_joint_policy {Ext : Name → Prop}
    (hSub : ∀ n, Ext n → n = ``ByteArray.size ∨ n = ``ByteArray.uget)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {source out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (plain : policy.validateEachStep = false)
    (order : AllocatorOrder policy)
    (noCheckedBA : .byteArraysAvailable ∉ policy.steps.toList)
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
      DeclResolved ByteArrayReadHelper Ext out c ρ := by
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
  have hDeclFree : ∀ n f, Ext n → ByteArrayReadHelper n f → Linker.Free f.name := by
    intro n f _ hf
    rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact byteArraySizeTrusted_invariants.free
    · exact byteArrayUgetTrusted_invariants.free
  have hCaches : Caches G D := fun op h set => by
    rw [notCache op h] at set; cases set
  obtain ⟨p, s, install, front, c, ρ, shape, all, decl⟩ :=
    link_joint (F := ByteArrayReadHelper) (Ext := Ext) (G := G) (D := D)
      (policy := policy) plain hRuntimeFree hDeclFree
      (fun p s x install front steps =>
        planned_joint (allocReady_invariant source) hCaches s.functions.size
          policy.steps.toList
          (fun t mem nc light => ⟨light, core t nc, fun n hExt =>
            byteArrayRead_installs nc (fun hEq => noCheckedBA (hEq ▸ mem)) light (hSub n hExt)⟩)
          #[] (by simp) (allocReady_start order.before install front) steps)
      ok
  have non : Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ := by
    refine all.pick (fun _ h => .inl h) ?_
    rintro op p f b (⟨_, made⟩ | ⟨a, _⟩)
    · exact made
    · exact (alloc_disjoint a b).elim
  have alloc : Resolved (AllocatingMaker source) AllocatingOps out c ρ := by
    refine all.pick (fun _ h => .inr h) ?_
    rintro op p f a (⟨b, _⟩ | ⟨_, made⟩)
    · exact (alloc_disjoint a b).elim
    · exact made
  exact ⟨p, s, c, ρ, install, front, shape, non, alloc, decl⟩

/-- Combined core runtime and `ByteArrayReadHelper` placement across `closedApplicationAvailablePolicy`
using `ExternalSlots.link_joint` + `planned_joint` + `LinkerStringRead.byteArrayRead_installs`
+ `LinkerStringRead.closedApplicationAvailablePolicy_no_byteArraysAvailable`. -/
theorem byteArrayRead_link_joint {Ext : Name → Prop}
    (hSub : ∀ n, Ext n → n = ``ByteArray.size ∨ n = ``ByteArray.uget)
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
      DeclResolved ByteArrayReadHelper Ext art.linked c ρ := by
  obtain ⟨d, link⟩ := FirTalos.Linker.compiled_link compiled
  obtain ⟨p, s, c, ρ, install, front, shape, non, alloc, decl⟩ :=
    byteArrayRead_link_joint_policy hSub rfl
      (closed_before_allocator _ _)
      (closedApplicationAvailablePolicy_no_byteArraysAvailable _ _)
      link
  exact ⟨p, s, d, c, ρ, install, front, shape, non, alloc, decl⟩

/-- Direct `ExternalSlots.HelperFacts` for `ByteArray.uget`-only modules (no `ByteArray.size`
declaration required in `mod`). -/
theorem byteArrayUget_helperFacts {mod : Spec.Module} {art : BinaryArtifact} {hosted : HostedArtifact}
    (hOrdUget : ∀ k, OrdinaryExternalImport hosted k ``ByteArray.uget) :
    HelperFacts ByteArrayReadHelper (fun n => n = ``ByteArray.uget)
      art hosted (liveTarget mod (ClosureTables.ofModule hosted.symbolic) (scalarExternalTarget mod)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n f hEq hf
    rcases hf with ⟨hS, _⟩ | ⟨_, rfl⟩
    · exact absurd (hEq.symm.trans hS) (by decide)
    · exact byteArrayUgetTrusted_invariants.free
  · intro n f hEq hf
    rcases hf with ⟨hS, _⟩ | ⟨_, rfl⟩
    · exact absurd (hEq.symm.trans hS) (by decide)
    · exact byteArrayUgetTrusted_invariants.still
  · intro n f hEq hf k _
    rcases hf with ⟨hS, _⟩ | ⟨rfl, rfl⟩
    · exact absurd (hEq.symm.trans hS) (by decide)
    · exact byteArrayUget_trusted_operation (mod := mod) (art := art)
        (hOrdUget k).1 (hOrdUget k).2

/-- General `MixedPlacement` for any module whose external imports are a subset of
`{ByteArray.size, ByteArray.uget}`. -/
theorem byteArrayRead_mixedPlacement {Ext : Name → Prop} {mod : Spec.Module}
    {entries : Array Name} {art : BinaryArtifact} {hosted : HostedArtifact}
    (hSub : ∀ n, Ext n → n = ``ByteArray.size ∨ n = ``ByteArray.uget)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (facts : HelperFacts ByteArrayReadHelper Ext art hosted
      (liveTarget mod (ClosureTables.ofModule hosted.symbolic) (scalarExternalTarget mod)))
    (absent : ∀ n, Ext n → ∀ f ∈ art.linked.functions, f.name ≠ n)
    (unchanged : Unchanged art entries) :
    MixedPlacement Ext entries art hosted
      (liveTarget mod (ClosureTables.ofModule hosted.symbolic) (scalarExternalTarget mod)) := by
  obtain ⟨p, s, d, c, ρ, install, front, shape, non, alloc, decl⟩ :=
    byteArrayRead_link_joint hSub compiled
  exact ⟨p, d, s, c, ρ, install, front, shape, unchanged p d install, non, alloc,
    decl.placed facts absent⟩

/-- **General end-to-end `MeetsContract binaryModel` for modules using `{ByteArray.size, ByteArray.uget}`**
(with zero `HelperFacts`, `Installs`, or `MixedPlacement` hypotheses — all supplied directly
by `FirTalos.Binary.LinkerStringRead`). -/
theorem byteArrayRead_meetsContract {Ext : Name → Prop} {mod : Spec.Module}
    {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (hSub : ∀ n, Ext n → n = ``ByteArray.size ∨ n = ``ByteArray.uget)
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
    (nonallocating : ScalarExternalNoLeaf Ext)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∧ ∀ a o, op ≠ .dec a true o)
    (hDeclSize : Ext ``ByteArray.size →
      ((mod.program.findDecl? ``ByteArray.size).map (·.type)).bind ImpureType.ofExpr? = some .tagged)
    (hOrdSize : Ext ``ByteArray.size → ∀ k, OrdinaryExternalImport h.artifact k ``ByteArray.size)
    (hOrdUget : Ext ``ByteArray.uget → ∀ k, OrdinaryExternalImport h.artifact k ``ByteArray.uget)
    (handled : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      TypedScalarHandled mod src entry input)
    (transfer : ScalarWitnessTransfer artifact src) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  have imports : ExternalImports (ExternalDecl mod) artifact.artifact.source := by
    intro i mem
    cases key : i.key with
    | runtime op => exact .inl ⟨op, rfl, (ops i mem op key).1⟩
    | external n =>
      obtain ⟨d, attr, found, ext, _⟩ := sourceExternal_of_key accepted compiled mem key
      exact .inr ⟨n, rfl, d, found, attr, ext⟩
  have hSubDecl : ∀ n, ExternalDecl mod n → n = ``ByteArray.size ∨ n = ``ByteArray.uget := by
    rintro n ⟨d, found, attr, ext⟩
    exact hSub n (covered n d found attr ext)
  have hNoChecked : NoCheckedImports artifact.artifact.source := by
    intro i mem a o key
    exact (ops i mem _ key).2 a o rfl
  have hFacts : HelperFacts ByteArrayReadHelper (ExternalDecl mod) artifact.artifact h.artifact
      (liveTarget mod (ClosureTables.ofModule h.artifact.symbolic) (scalarExternalTarget mod)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro n f _ hf
      rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact byteArraySizeTrusted_invariants.free
      · exact byteArrayUgetTrusted_invariants.free
    · intro n f _ hf
      rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact byteArraySizeTrusted_invariants.still
      · exact byteArrayUgetTrusted_invariants.still
    · intro n f hED hf k _
      obtain ⟨d, found, attr, ext⟩ := hED
      have hExt := covered n d found attr ext
      rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact @byteArraySize_trusted_operation mod artifact.artifact h.artifact k
          (hDeclSize hExt) (hOrdSize hExt k).1 (hOrdSize hExt k).2
      · exact @byteArrayUget_trusted_operation mod artifact.artifact h.artifact k
          (hOrdUget hExt k).1 (hOrdUget hExt k).2
  have hAbsent : ∀ n, ExternalDecl mod n → ∀ f ∈ artifact.artifact.linked.functions, f.name ≠ n := by
    rintro n ⟨d, found, attr, ext⟩
    have hNotFlat : ¬ ExternalNames.Flat n := by
      rcases hSub n (covered n d found attr ext) with rfl | rfl <;>
        (intro hF; rcases hF with ⟨s, hEq⟩; cases hEq)
    exact ExternalNames.hierarchical_absent (m := mod) compiled
      (ExternalNames.closed_steps _ _) found ext hNotFlat
  have hFresh : ∀ n, ExternalDecl mod n → ∀ f ∈ artifact.artifact.source.functions,
      n ≠ BinaryNames.reference artifact.artifact.source f.name := by
    rintro n ⟨d, found, attr, ext⟩
    exact external_fresh (mod := mod) compiled n d attr found ext
  have hNoPanic : ¬ ExternalDecl mod ResidentPanicReport.panicFunction.name := by
    rintro ⟨d, found, attr, ext⟩
    rcases hSub _ (covered _ d found attr ext) with hEq | hEq <;> cases hEq
  have hNonAlloc : ScalarExternalNoLeaf (ExternalDecl mod) := by
    rintro n ⟨d, found, attr, ext⟩
    exact nonallocating n (covered n d found attr ext)
  exact binaryMeetsContract_regular_or_ground_live (Ext := ExternalDecl mod)
    artifact h accepted empty kind privateImports admissible agrees regExtern
    (fun _ d found attr ext => ⟨d, found, attr, ext⟩)
    hNonAlloc imports hNoPanic hFresh
    (byteArrayRead_mixedPlacement hSubDecl compiled hFacts hAbsent (hNoChecked.cold compiled))
    handled transfer

/-! ## Section 4: Closed compiled non-vacuity control (`program-instance`, `retain-control`) -/

private def ugetParams : Array (LCNF.Param .impure) :=
  #[⟨⟨.num `x 0⟩, `x, LCNF.ImpureType.object, true⟩,
    ⟨⟨.num `x 1⟩, `x, LCNF.ImpureType.usize, false⟩,
    ⟨⟨.num `x 2⟩, `x, LCNF.ImpureType.erased, false⟩]

private def ugetCall : LCNF.LetValue .impure :=
  .fap ``ByteArray.uget #[.fvar ⟨.num `x 0⟩, .fvar ⟨.num `x 1⟩, .fvar ⟨.num `x 2⟩]

/-- Concrete LeanIR control calling `ByteArray.uget` on a borrowed `ByteArray`, a `USize`
index, and an erased proof. Tagged `program-instance` / `retain-control`. -/
def ugetProgram : ImpureProgram :=
  ⟨#[{ name := `zero, params := ugetParams, levelParams := [],
       type := LCNF.ImpureType.uint8, inlineAttr? := none,
       value := .code (.let ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, ugetCall⟩ (.return ⟨`y⟩)) },
     { name := ``ByteArray.uget, params := ugetParams, levelParams := [],
       type := LCNF.ImpureType.uint8, inlineAttr? := none,
       value := .extern ⟨[]⟩ }]⟩

def ugetMod : Spec.Module := Spec.Module.ofProgram ugetProgram fun n =>
  { initClass := .regular, publicIO := n != ``ByteArray.uget }

#guard (Spec.checkTier1Ownership .bits32 ugetMod `zero).isOk
#guard (typedBinaryBackend.compile ugetMod.program #[`zero]).isOk
#guard (FirTalos.hostedBackend.compile ugetMod.program #[`zero]).isOk

/-- Executable Wasm check on the real compiled binary for `ugetProgram`: allocates a 4-byte
`ByteArray` `#[0x12, 0x34, 0x56, 0x78]` in linear memory and checks `zero` at every index. -/
private def runsUgetControl (idx : UInt32) (expected : UInt8) : Bool := Id.run do
  let .ok art := typedBinaryBackend.compile ugetProgram #[`zero] | return false
  let .ok d := decodeWasmModule art.bytes | return false
  let some (exp, _) := typedBinaryBackend.lookupExport art `zero | return false
  let base := linkedReportFinish art.linked
  let initMem : MemoryState := { memory := Array.replicate base 0, heapCursor := base }
  let bytes : ByteArray := ⟨#[0x12, 0x34, 0x56, 0x78]⟩
  let .ok (mem, addr) := allocateByteArray initMem bytes | return false
  let init : TargetInit := {
    args := #[.word32 addr, .word32 (Word32.ofUInt32 idx), .word32 .zero]
    hostAddrs := [], world := 0
    state := { mem, caches := [] } }
  let .Success [.i32 y] _ := Wasm.run 50000 d exp (binaryInitialStore d (binarySlots art) init)
    (binaryEntryArgs init) {} | return false
  return y == expected.toUInt32

#guard runsUgetControl 0 0x12
#guard runsUgetControl 1 0x34
#guard runsUgetControl 2 0x56
#guard runsUgetControl 3 0x78

/-- Executable frontend check for `ugetMod` (matching the pattern of
`ExternalByteControl` / `ExternalImportControl`). -/
def ugetChecks : Bool :=
  (Spec.checkTier1Ownership .bits32 ugetMod `zero).isOk &&
  (match lowerWithTailCalls ugetMod.program with
   | .ok s => s.initializers.isEmpty && s.imports.all (fun i => i.key == .external ``ByteArray.uget)
   | .error _ => false) &&
  (match FirTalos.hostedBackend.compile ugetMod.program #[`zero] with
   | .ok art => art.symbolic.imports.all fun s =>
       (s.signature.results.size == 1) &&
       (match s.externalTypes? with | some ts => !ts.isPanicCore | none => true)
   | .error _ => false)

#guard ugetChecks

private theorem ugetMod_find_zero : ugetMod.program.findDecl? `zero = some ugetProgram.decls[0]! := by
  simp [ugetMod, Spec.Module.ofProgram, Program.findDecl?, ugetProgram]

private theorem ugetMod_find_uget :
    ugetMod.program.findDecl? ``ByteArray.uget = some ugetProgram.decls[1]! := by
  simp [ugetMod, Spec.Module.ofProgram, Program.findDecl?, ugetProgram]

private theorem ugetMod_extern_only {f : Name} {d : Spec.Decl} {attr : ExternAttrData}
    (found : ugetMod.program.findDecl? f = some d) (ext : d.value = .extern attr) :
    f = ``ByteArray.uget ∧ d = ugetProgram.decls[1]! ∧ attr = ⟨[]⟩ := by
  have mem : d ∈ ugetProgram.decls := Array.mem_of_find?_eq_some found
  have name : d.name = f := by simpa [Program.findDecl?] using Array.find?_some found
  subst f
  simp [ugetProgram, Array.mem_def] at mem
  rcases mem with rfl | rfl
  · cases ext
  · exact ⟨rfl, rfl, (LCNF.DeclValue.extern.inj ext).symm⟩

private theorem ugetMod_noLeaf : ScalarExternalNoLeaf (fun n => n = ``ByteArray.uget) := by
  rintro n rfl args c hTab o rfl
  change (fn3? (fun (b : ByteArray) (i : Word) (_ : Gone) =>
      if h : i.toNat < b.size then some (b.get i.toNat h) else none) args) = some (.leaf o) at hTab
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩
  · cases hTab
  · cases hTab
  · cases hTab
  · unfold fn3? at hTab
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
          · simp at hTab
          · cases hTab
  · cases hTab

private theorem ugetMod_checks_decomp (checked : ugetChecks = true)
    {art : BinaryArtifact} (compiled : compileBinaryArtifact ugetMod.program #[`zero] = .ok art)
    {h : HostedArtifact} (hComp : FirTalos.hostedBackend.compile ugetMod.program #[`zero] = .ok h) :
    Accepted ugetMod `zero ∧
    art.source.initializers = #[] ∧
    (∀ i ∈ art.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∧ ∀ a o, op ≠ .dec a true o) ∧
    (∀ k, OrdinaryExternalImport h k ``ByteArray.uget) := by
  unfold ugetChecks at checked
  have hSrc : lowerWithTailCalls ugetMod.program = .ok art.source :=
    compileBinaryArtifact_source compiled
  rw [hSrc, hComp] at checked
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true] at checked
  obtain ⟨⟨hAcc, hInit, hImps⟩, hOrd⟩ := checked
  refine ⟨?_, hInit, ?_, ?_⟩
  · unfold Accepted
    cases hR : Spec.checkTier1Ownership .bits32 ugetMod `zero with
    | ok _ => rfl
    | error err => rw [hR] at hAcc; cases hAcc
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

private theorem ofExpr_object : ImpureType.ofExpr? LCNF.ImpureType.object = some .object := rfl
private theorem ofExpr_usize : ImpureType.ofExpr? LCNF.ImpureType.usize = some (.scalar .usize) := rfl
private theorem ofExpr_erased : ImpureType.ofExpr? LCNF.ImpureType.erased = some .erased := rfl
private theorem ofExpr_uint8 : ImpureType.ofExpr? LCNF.ImpureType.uint8 = some (.scalar .uint8) := rfl

private theorem ugetMod_bindParams {v0 v1 v2 : Spec.Value .bits32}
    (hC0 : Spec.checkedValue v0 .object = .ok v0)
    (hC1 : Spec.checkedValue v1 (.scalar .usize) = .ok v1)
    (hC2 : Spec.checkedValue v2 .erased = .ok v2) :
    Spec.bindParams [] ugetParams #[v0, v1, v2] =
      .ok [(⟨.num `x 2⟩, v2), (⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)] := by
  rw [bind_eq [] (by rfl)]
  change bindList []
    [⟨⟨.num `x 0⟩, `x, LCNF.ImpureType.object, true⟩,
     ⟨⟨.num `x 1⟩, `x, LCNF.ImpureType.usize, false⟩,
     ⟨⟨.num `x 2⟩, `x, LCNF.ImpureType.erased, false⟩]
    [v0, v1, v2] = _
  simp only [bindList, ofExpr_object, ofExpr_usize, ofExpr_erased, Spec.need, hC0, hC1, hC2,
    bind, Except.bind]

private theorem checked_usize {v : Spec.Value .bits32}
    (hC : Spec.checkedValue v (.scalar .usize) = .ok v) :
    ∃ i : BitVec 32, v = .scalar (.usize i) := by
  cases v with
  | scalar s =>
    cases s with
    | usize i => exact ⟨i, rfl⟩
    | uint8 _ | uint16 _ | uint32 _ | uint64 _ | float32 _ | float _ =>
      change Except.error Spec.Fault.invalid = _ at hC; cases hC
  | object r =>
    cases r with
    | tagged _ _ | heap _ =>
      change Except.error Spec.Fault.invalid = _ at hC; cases hC
  | erased =>
    change Except.error Spec.Fault.invalid = _ at hC; cases hC

private theorem checked_erased {v : Spec.Value .bits32}
    (hC : Spec.checkedValue v .erased = .ok v) :
    v = .erased := by
  cases v with
  | erased => rfl
  | object r =>
    cases r with
    | tagged _ _ =>
      change Except.ok Spec.Value.erased = _ at hC; cases hC
    | heap _ =>
      change Except.error Spec.Fault.invalid = _ at hC; cases hC
  | scalar s =>
    cases s with
    | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ | float32 _ | float _ =>
      change Except.error Spec.Fault.invalid = _ at hC; cases hC

private theorem atTime_stopped {m : Spec.Module} {p : Spec.ExclusivityPolicy .bits32}
    {src : Spec.ExternalOracle .bits32} {st : Spec.State .bits32} {n : Nat} {o : Spec.Outcome .bits32}
    (h : Spec.atTime m p src st n = .inl o) :
    ∀ k, Spec.atTime m p src st (k + n) = .inl o := by
  intro k
  induction k with
  | zero => simpa using h
  | succ j ih =>
    rw [show j + 1 + n = (j + n) + 1 by omega, Spec.atTime, ih]

private theorem ugetMod_lookup_x (v0 v1 v2 : Spec.Value .bits32) :
    let env : Spec.Env .bits32 := [(⟨.num `x 2⟩, v2), (⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)]
    env.lookup ⟨.num `x 0⟩ = some v0 ∧
    env.lookup ⟨.num `x 1⟩ = some v1 ∧
    env.lookup ⟨.num `x 2⟩ = some v2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [List.lookup,
      show (({ name := .num `x 0 } : FVarId) == { name := .num `x 2 }) = false by decide,
      show (({ name := .num `x 0 } : FVarId) == { name := .num `x 1 }) = false by decide,
      show (({ name := .num `x 0 } : FVarId) == { name := .num `x 0 }) = true by decide,
      show (({ name := .num `x 1 } : FVarId) == { name := .num `x 2 }) = false by decide,
      show (({ name := .num `x 1 } : FVarId) == { name := .num `x 1 }) = true by decide,
      show (({ name := .num `x 2 } : FVarId) == { name := .num `x 2 }) = true by decide]

private theorem ugetMod_atTime_three {src : Spec.ExternalOracle .bits32} {input : SourceInput}
    {v0 v1 v2 : Spec.Value .bits32}
    (hArgs : input.args = #[v0, v1, v2])
    (hC0 : Spec.checkedValue v0 .object = .ok v0)
    (hC1 : Spec.checkedValue v1 (.scalar .usize) = .ok v1)
    (hC2 : Spec.checkedValue v2 .erased = .ok v2) :
    let sc : Spec.Scope .bits32 :=
      { env := [(⟨.num `x 2⟩, v2), (⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)],
        joins := [], result := some (.scalar .uint8) }
    Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start ugetMod `zero input.args input.rt) 0 =
      .inr ⟨.initialize [] `zero #[v0, v1, v2], [], input.rt⟩ ∧
    Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start ugetMod `zero input.args input.rt) 1 =
      .inr ⟨.call `zero #[v0, v1, v2], [], input.rt⟩ ∧
    Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start ugetMod `zero input.args input.rt) 2 =
      .inr ⟨.code sc (.let ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, ugetCall⟩ (.return ⟨`y⟩)),
        [], input.rt⟩ ∧
    Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start ugetMod `zero input.args input.rt) 3 =
      .inr ⟨.call ``ByteArray.uget #[v0, v1, v2],
        [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], input.rt⟩ := by
  intro sc
  have h0 : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start ugetMod `zero input.args input.rt) 0 =
      .inr ⟨.initialize [] `zero #[v0, v1, v2], [], input.rt⟩ := by
    rw [hArgs]; rfl
  have h1 : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start ugetMod `zero input.args input.rt) 1 =
      .inr ⟨.call `zero #[v0, v1, v2], [], input.rt⟩ := by
    rw [show (1 : Nat) = 0 + 1 from rfl, Spec.atTime, h0]; rfl
  have h2 : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start ugetMod `zero input.args input.rt) 2 =
      .inr ⟨.code sc (.let ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, ugetCall⟩ (.return ⟨`y⟩)),
        [], input.rt⟩ := by
    rw [show (2 : Nat) = 1 + 1 from rfl, Spec.atTime, h1]
    simp only [Spec.step, Spec.advance]
    have hInv : Spec.invoke ugetMod src ⟨.call `zero #[v0, v1, v2], [], input.rt⟩ `zero #[v0, v1, v2] =
        .ok ⟨.code sc (.let ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, ugetCall⟩ (.return ⟨`y⟩)),
          [], input.rt⟩ := by
      unfold Spec.invoke
      rw [ugetMod_find_zero]
      change (do
        let env ← Spec.bindParams [] ugetParams #[v0, v1, v2]
        let result ← Spec.need (ImpureType.ofExpr? LCNF.ImpureType.uint8)
        Spec.ensure .fir (!#[v0, v1, v2].isEmpty)
        pure (Spec.State.mk (.code { env := env, joins := [], result := some result }
          (.let ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, ugetCall⟩ (.return ⟨`y⟩))) [] input.rt)) = _
      rw [ugetMod_bindParams hC0 hC1 hC2, ofExpr_uint8]; rfl
    rw [hInv]; rfl
  have h3 : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) src
      (Spec.start ugetMod `zero input.args input.rt) 3 =
      .inr ⟨.call ``ByteArray.uget #[v0, v1, v2],
        [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], input.rt⟩ := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Spec.atTime, h2]
    simp only [Spec.step, Spec.advance, Spec.runCode]
    have hEval : Spec.evalLet ugetMod (Spec.stickyRcPolicy .bits32)
        ⟨.code sc (.let ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, ugetCall⟩ (.return ⟨`y⟩)), [], input.rt⟩
        sc ⟨⟨`y⟩, `y, LCNF.ImpureType.uint8, ugetCall⟩ (.return ⟨`y⟩) =
        .ok ⟨.call ``ByteArray.uget #[v0, v1, v2],
          [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], input.rt⟩ := by
      unfold Spec.evalLet
      obtain ⟨hL0, hL1, hL2⟩ := ugetMod_lookup_x v0 v1 v2
      have hMap : #[LCNF.Arg.fvar ⟨.num `x 0⟩, .fvar ⟨.num `x 1⟩, .fvar ⟨.num `x 2⟩].mapM sc.arg =
          .ok #[v0, v1, v2] := by
        rw [Array.mapM_eq_mapM_toList]
        simp [Spec.Scope.arg, Spec.Scope.get, sc, hL0, hL1, hL2, Spec.need,
          bind, Except.bind, pure, Except.pure]
      change (do
        let t ← Spec.need (ImpureType.ofExpr? LCNF.ImpureType.uint8)
        let xs ← #[LCNF.Arg.fvar ⟨.num `x 0⟩, .fvar ⟨.num `x 1⟩, .fvar ⟨.num `x 2⟩].mapM sc.arg
        pure (Spec.State.mk (.call ``ByteArray.uget xs)
          [.bind sc ⟨`y⟩ t (.return ⟨`y⟩)] input.rt)) = _
      rw [ofExpr_uint8, hMap]; rfl
    rw [hEval]; rfl
  exact ⟨h0, h1, h2, h3⟩

private theorem ugetMod_legal_args {art : BinaryArtifact} {abi : HostedAbi}
    {input : SourceInput}
    (hLegal : LegalInput ugetMod `zero (binarySlots art) scalarPrimitives.meaning
      (binaryHeapRel art) HostedAbiMatches abi input) :
    ∃ v0 v1 v2, input.args = #[v0, v1, v2] ∧
      Spec.checkedValue v0 .object = .ok v0 ∧
      Spec.checkedValue v1 (.scalar .usize) = .ok v1 ∧
      Spec.checkedValue v2 .erased = .ok v2 ∧
      (∀ l c b, v0 = .object (.heap l) → input.rt.heap[l]? = some c →
        c.object = .byteArray b → LiveArgs input.rt.heap #[v0, v1, v2]) := by
  obtain ⟨d, hFound, hInputs⟩ := hLegal.args.params
  rw [ugetMod_find_zero] at hFound; cases hFound
  generalize hEqL : input.args.toList = argList at hInputs
  change Spec.RC.Inputs
    [⟨⟨.num `x 0⟩, `x, LCNF.ImpureType.object, true⟩,
     ⟨⟨.num `x 1⟩, `x, LCNF.ImpureType.usize, false⟩,
     ⟨⟨.num `x 2⟩, `x, LCNF.ImpureType.erased, false⟩] argList at hInputs
  cases hInputs with
  | cons hT0 hH0 hRest1 =>
    cases hRest1 with
    | cons hT1 hH1 hRest2 =>
      cases hRest2 with
      | cons hT2 hH2 hNil =>
        cases hNil with
        | nil =>
          rename_i v0 t0 v1 t1 v2 t2
          have hT0' : t0 = .object := Option.some.inj (hT0.symm.trans ofExpr_object)
          have hT1' : t1 = .scalar .usize := Option.some.inj (hT1.symm.trans ofExpr_usize)
          have hT2' : t2 = .erased := Option.some.inj (hT2.symm.trans ofExpr_erased)
          subst hT0'; subst hT1'; subst hT2'
          have hArgs : input.args = #[v0, v1, v2] :=
            Array.toList_inj.mp (by simpa using hEqL)
          have hOwned := hLegal.owned.heap
          refine ⟨v0, v1, v2, hArgs, hH0, hH1, hH2, ?_⟩
          intro l c b hV0 hCell hObj
          subst hV0
          have hLiveL : Spec.LiveAt input.rt.heap l := by
            apply hOwned.rootsLive l
            simp only [Spec.start, hArgs, Spec.State.roots, Spec.savedRoots, Spec.Roots.arguments,
              ugetMod_find_zero, ugetProgram, ugetParams, List.foldl_nil, List.mem_append]
            have hStep : ∀ (r : Spec.Roots) (v : Spec.Value .bits32) (bw : Bool),
                l ∈ r.borrowed → l ∈ (r.add v bw).borrowed := by
              intro r v bw hm
              cases hL : v.loc? <;> cases bw <;> simp [Spec.Roots.add, hL, hm]
            have hInB : l ∈ (Spec.Roots.add
                (Spec.Roots.add
                  (Spec.Roots.add (Spec.locals (a := .bits32) [] input.base)
                    (.object (.heap l) : Spec.Value .bits32) true)
                  v1 false) v2 false).borrowed :=
              hStep _ v2 false (hStep _ v1 false (by simp [Spec.Roots.add, Spec.Value.loc?]))
            exact .inr (by simpa [Array.foldl, List.foldl] using hInB)
          obtain ⟨i, rfl⟩ := checked_usize hH1
          have hv2 : v2 = .erased := checked_erased hH2
          subst hv2
          have hEqLoc : ∀ k, Spec.Reachable input.rt.heap #[.object (.heap l), .scalar (.usize i), .erased] k → k = l := by
            intro k hReach
            induction hReach with
            | root hMem hPt =>
              simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hMem
              rcases hMem with rfl | rfl | rfl
              · cases hPt; rfl
              · cases hPt
              · cases hPt
            | @field loc cl fld _ _ hAt _ hFld _ ih =>
              subst ih
              rw [hCell] at hAt; cases hAt
              simp [hObj, Spec.HeapObject.fields] at hFld
          intro k hReach
          rw [hEqLoc k hReach]
          exact hLiveL

private theorem ugetMod_call_step {src : Spec.ExternalOracle .bits32}
    {v0 v1 v2 : Spec.Value .bits32} {fr : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (hC0 : Spec.checkedValue v0 .object = .ok v0)
    (hC1 : Spec.checkedValue v1 (.scalar .usize) = .ok v1)
    (hC2 : Spec.checkedValue v2 .erased = .ok v2) :
    let q : Spec.Request .bits32 :=
      ⟨``ByteArray.uget, ugetParams, .scalar .uint8, #[v0, v1, v2], false, ⟨[]⟩, .owned⟩
    Spec.invoke ugetMod src ⟨.call ``ByteArray.uget #[v0, v1, v2], fr, rt⟩
      ``ByteArray.uget #[v0, v1, v2] =
      (do
        let (rt', v) ← Spec.external src q rt
        pure (Spec.State.mk (.ret v .owned) fr rt')) := by
  intro q
  unfold Spec.invoke
  rw [ugetMod_find_uget]
  change (do
    let env ← Spec.bindParams [] ugetParams #[v0, v1, v2]
    let result ← Spec.need (ImpureType.ofExpr? LCNF.ImpureType.uint8)
    Spec.ensure .fir (!#[v0, v1, v2].isEmpty)
    let args ← ugetParams.mapM fun (p : Spec.Param) => Spec.need (env.lookup p.fvarId)
    let req := Spec.Request.mk ``ByteArray.uget ugetParams result args false ⟨[]⟩ .owned
    let (rt', v) ← Spec.external src req rt
    pure (Spec.State.mk (.ret v .owned) fr rt')) = _
  rw [ugetMod_bindParams hC0 hC1 hC2]
  obtain ⟨hL0, hL1, hL2⟩ := ugetMod_lookup_x v0 v1 v2
  have hMap : ugetParams.mapM
      (fun (p : Spec.Param) =>
        Spec.need ([(⟨.num `x 2⟩, v2), (⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)].lookup p.fvarId)) =
      .ok #[v0, v1, v2] := by
    rw [Array.mapM_eq_mapM_toList]
    simp [ugetParams, hL0, hL1, hL2, Spec.need, bind, Except.bind, pure, Except.pure]
  rw [ofExpr_uint8]
  change (do
    let args ← ugetParams.mapM fun (p : Spec.Param) =>
      Spec.need (([(⟨.num `x 2⟩, v2), (⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)] : Spec.Env .bits32).lookup p.fvarId)
    let req := Spec.Request.mk ``ByteArray.uget ugetParams (.scalar .uint8) args false ⟨[]⟩ .owned
    let (rt', v) ← Spec.external src req rt
    pure (Spec.State.mk (.ret v .owned) fr rt')) = _
  rw [hMap]
  rfl

private theorem ugetMod_trace_from_uget {rt : Spec.Runtime .bits32}
    {v0 v1 v2 : Spec.Value .bits32} {sc : Spec.Scope .bits32}
    (hScRes : sc.result = some (.scalar .uint8))
    (hC0 : Spec.checkedValue v0 .object = .ok v0)
    (hC1 : Spec.checkedValue v1 (.scalar .usize) = .ok v1)
    (hC2 : Spec.checkedValue v2 .erased = .ok v2)
    (hLive : LiveArgs rt.heap #[v0, v1, v2])
    (hTyped : (Spec.Request.mk ``ByteArray.uget ugetParams (.scalar .uint8) #[v0, v1, v2]
      false ⟨[]⟩ .owned).typed rt.heap = true) :
    ∃ (byte : UInt8) (rt' : Spec.Runtime .bits32),
      rt'.heap = rt.heap ∧
      (∃ ev : Spec.Event .bits32, rt'.trace = rt.trace.push ev ∧ ev.name = ``ByteArray.uget ∧ ev.report? = none) ∧
      Spec.step ugetMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        ⟨.call ``ByteArray.uget #[v0, v1, v2], [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], rt⟩ =
        .inr ⟨.ret (.scalar (.uint8 byte)) .owned, [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], rt'⟩ ∧
      Spec.step ugetMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        ⟨.ret (.scalar (.uint8 byte)) .owned, [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], rt'⟩ =
        .inr ⟨.code { sc with env := (⟨`y⟩, .scalar (.uint8 byte)) :: sc.env } (.return ⟨`y⟩), [], rt'⟩ ∧
      Spec.step ugetMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        ⟨.code { sc with env := (⟨`y⟩, .scalar (.uint8 byte)) :: sc.env } (.return ⟨`y⟩), [], rt'⟩ =
        .inr ⟨.ret (.scalar (.uint8 byte)) .owned, [], rt'⟩ ∧
      ∃ res, Spec.step ugetMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        ⟨.ret (.scalar (.uint8 byte)) .owned, [], rt'⟩ = .inl (.terminates rt'.trace rt'.world res) := by
  let q : Spec.Request .bits32 :=
    ⟨``ByteArray.uget, ugetParams, .scalar .uint8, #[v0, v1, v2], false, ⟨[]⟩, .owned⟩
  obtain ⟨i0, rfl⟩ := checked_usize hC1
  have hv2 : v2 = .erased := checked_erased hC2
  subst hv2
  have hArg1 : ∀ v, q.args[1]? = some v → ∃ i : BitVec 32, v = .scalar (.usize i) := by
    intro v hv; have : v = .scalar (.usize i0) := by simpa [q] using hv.symm
    exact ⟨i0, this⟩
  have hArg2 : ∀ v, q.args[2]? = some v → v = .erased := by
    intro v hv; simpa [q] using hv.symm
  obtain ⟨b, i, hLt, hMean⟩ := byteArrayUget_typed_meaning (q := q) (h := rt.heap) (w := rt.world)
    rfl rfl rfl rfl ⟨_, _, _, rfl, rfl⟩ hArg1 hArg2 hTyped hLive
  have hAdm0 : Spec.ArgType.admits rt.heap v0 .bytes = true := by
    unfold Spec.Request.typed at hTyped
    simp only [Spec.argTypes, Spec.provedIndex, beq_self_eq_true, Bool.or_true,
      Bool.false_or, Bool.and_eq_true] at hTyped
    have hAll := hTyped.1.2
    change ([Spec.ArgType.bytes, .any, .any].zip [v0, .scalar (.usize i0), .erased]).all
      (fun (t, v) => t.admits rt.heap v) = true at hAll
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
    exact hAll.1
  obtain ⟨l, c, b', rfl, hCell, hObj⟩ := admits_byteArray hAdm0
  obtain ⟨c', hCell', hCLive⟩ := live_heap_cell hLive (mem_array_head _ _)
  rw [hCell] at hCell'; cases hCell'
  have hObs0 : Spec.observe rt.heap (.object (.heap l)) = .ok (.byteArray b') := by
    obtain ⟨hLtHeap, _⟩ := Array.getElem?_eq_some_iff.mp hCell
    obtain ⟨m, hSz⟩ : ∃ m, rt.heap.size = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simp [Spec.observe, hSz, Spec.observeAt, Spec.live, Spec.need, Spec.ensure, hCell, hCLive, hObj,
      bind, Except.bind, pure, Except.pure]
  let obsArgs : Array (Spec.ObservableValue .bits32) :=
    #[.byteArray b', .scalar (Spec.ScalarValue.usize (a := .bits32) i0), .erased]
  have hObsArgs : q.args.mapM (Spec.observe rt.heap) = .ok obsArgs := by
    change #[Spec.Value.object (.heap l), .scalar (Spec.ScalarValue.usize (a := .bits32) i0), .erased].mapM
      (Spec.observe rt.heap) = _
    rw [Array.mapM_eq_mapM_toList]
    simp only [List.mapM_cons, List.mapM_nil, hObs0, bind, Except.bind, pure, Except.pure, obsArgs]
    simp [Spec.observe, Spec.observeAt]
  let byte := b.get i.toNat hLt
  have hCkU8 : Spec.checkedValue (.scalar (.uint8 byte) : Spec.Value .bits32) (.scalar .uint8) =
      .ok (.scalar (.uint8 byte)) := rfl
  let ev : Spec.Event .bits32 :=
    ⟨``ByteArray.uget, obsArgs, .scalar (.uint8 byte), rt.world, none⟩
  let rt' : Spec.Runtime .bits32 := { rt with trace := rt.trace.push ev }
  have hExt : Spec.external scalarPrimitives.meaning q rt = .ok (rt', .scalar (.uint8 byte)) := by
    rw [Spec.external_ask hTyped]
    unfold Spec.ask
    have hNotPanic : ¬(Spec.isPanicCore q.name q.attr = true) := by
      change ¬(Spec.isPanicCore ``ByteArray.uget ⟨[]⟩ = true)
      decide
    rw [ite_eq_right hNotPanic, hMean]
    simp only [hCkU8, Spec.ensure, le_refl, decide_true, ↓reduceIte, Bool.not_false, beq_self_eq_true,
      hObsArgs, Spec.observe, Spec.observeAt, q, byte, ev, rt', bind, Except.bind, pure, Except.pure]
  refine ⟨byte, rt', rfl, ⟨ev, rfl, rfl, rfl⟩, ?_, ?_, ?_, .scalar (.uint8 byte), ?_⟩
  · simp only [Spec.step, Spec.advance]
    rw [ugetMod_call_step hC0 hC1 hC2, hExt]
    rfl
  · simp only [Spec.step, Spec.advance, Spec.continueLet, hCkU8]
    rfl
  · simp only [Spec.step, Spec.advance, Spec.runCode, Spec.Scope.get, List.lookup, Spec.need,
      show (({ name := `y } : FVarId) == { name := `y }) = true by decide, hScRes]
    rfl
  · simp [Spec.step, Spec.advance, Spec.observe, Spec.observeAt]

/-- **Closed end-to-end `MeetsContract binaryModel` for the compiled `ByteArray.uget` control**
(`program-instance`, `retain-control`), with ZERO remaining `HelperFacts`, `Installs`,
`MixedPlacement`, `ScalarHandled`, or `ScalarWitnessTransfer` hypotheses. -/
theorem ugetControl_meetsContract
    (checked : ugetChecks = true)
    (artifact : CompiledArtifact typedBinaryBackend ugetMod.program #[`zero] `zero)
    (h : CompiledArtifact FirTalos.hostedBackend ugetMod.program #[`zero] `zero) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget ugetMod) := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨hAcc, hEmpty, hOps, hOrdUget⟩ := ugetMod_checks_decomp checked compiled h.compiled
  refine byteArrayRead_meetsContract (Ext := fun n => n = ``ByteArray.uget)
    (fun n hn => .inr hn) artifact h hAcc hEmpty (.inl rfl)
    (fun f d found attr ext => by
      obtain ⟨rfl, _, _⟩ := ugetMod_extern_only found ext; rfl)
    (scalarPrimitives.admissible ugetMod)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun f d found attr ext => (ugetMod_extern_only found ext).1)
    ugetMod_noLeaf hOps
    (fun hBad => absurd hBad (by decide))
    (fun hBad => absurd hBad (by decide))
    (fun _ k => hOrdUget k)
    ?_ ?_
  · -- TypedScalarHandled for ugetMod
    intro input legal n st hAt f args hCall q hDisp hTyped
    obtain ⟨v0, v1, v2, hArgs, hC0, hC1, hC2, hLiveOf⟩ := ugetMod_legal_args legal
    obtain ⟨h0, h1, h2, h3⟩ := ugetMod_atTime_three (src := scalarPrimitives.meaning) hArgs hC0 hC1 hC2
    have hExtName : f = ``ByteArray.uget := by
      rcases hDisp with ⟨_, d, hFind, hVal, _⟩
      exact (ugetMod_extern_only hFind hVal).1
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
              ⟨``ByteArray.uget, ugetParams, .scalar .uint8, #[v0, v1, v2], false, ⟨[]⟩, .owned⟩
            have hQ : q = q0 := by
              rcases hDisp with ⟨hName, d, hFind, hVal, hPs, hRes, hPub, hMode, env, hBind, hCanon⟩
              have ⟨_, hD, hAttr⟩ := ugetMod_extern_only hFind hVal
              subst hD
              have hEnv : env = [(⟨.num `x 2⟩, v2), (⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)] := by
                change Spec.bindParams [] ugetParams #[v0, v1, v2] = .ok env at hBind
                rw [ugetMod_bindParams hC0 hC1 hC2] at hBind
                exact (Except.ok.inj hBind).symm
              subst hEnv
              obtain ⟨hL0, hL1, hL2⟩ := ugetMod_lookup_x v0 v1 v2
              have hXs : q.args = #[v0, v1, v2] := by
                change ugetParams.mapM
                  (fun (p : Spec.Param) =>
                    Spec.need ([(⟨.num `x 2⟩, v2), (⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)].lookup p.fvarId)) =
                  .ok q.args at hCanon
                have hEq : ugetParams.mapM
                    (fun (p : Spec.Param) =>
                      Spec.need ([(⟨.num `x 2⟩, v2), (⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)].lookup p.fvarId)) =
                    .ok #[v0, v1, v2] := by
                  rw [Array.mapM_eq_mapM_toList]
                  simp [ugetParams, hL0, hL1, hL2, Spec.need, bind, Except.bind, pure, Except.pure]
                rw [hEq] at hCanon
                exact (Except.ok.inj hCanon).symm
              have hRt : q.result = .scalar .uint8 :=
                Option.some.inj (hRes.symm.trans ofExpr_uint8)
              cases q with
              | mk qn qp qr qa qpub qat qrm =>
                simp only [q0] at hName hPs hRt hXs hPub hMode hAttr ⊢
                subst hName; subst hPs; subst hRt; subst hXs; subst hAttr
                have hPub' : qpub = false := by simpa [ugetMod, Spec.Module.ofProgram] using hPub.symm
                have hMode' : qrm = .owned := by
                  simpa [ugetMod, Spec.Module.ofProgram, Spec.resultModeFor] using hMode.symm
                subst hPub'; subst hMode'; rfl
            subst hQ
            have hAdm0 : Spec.ArgType.admits input.rt.heap v0 .bytes = true := by
              unfold Spec.Request.typed at hTyped
              simp only [q0, Spec.argTypes, Spec.provedIndex, beq_self_eq_true, Bool.or_true,
                Bool.false_or, Bool.and_eq_true] at hTyped
              have hAll := hTyped.1.2
              change ([Spec.ArgType.bytes, .any, .any].zip [v0, v1, v2]).all
                (fun (t, v) => t.admits input.rt.heap v) = true at hAll
              simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
              exact hAll.1
            obtain ⟨l, c, b, hV0, hCell, hObj⟩ := admits_byteArray hAdm0
            have hLive := hLiveOf l c b hV0 hCell hObj
            obtain ⟨i0, hV1⟩ := checked_usize hC1
            have hV2 : v2 = .erased := checked_erased hC2
            have hArg1 : ∀ v, q0.args[1]? = some v → ∃ i : BitVec 32, v = .scalar (.usize i) := by
              intro v hv; have : v = v1 := by simpa [q0] using hv.symm
              exact ⟨i0, this.trans hV1⟩
            have hArg2 : ∀ v, q0.args[2]? = some v → v = .erased := by
              intro v hv; have : v = v2 := by simpa [q0] using hv.symm
              exact this.trans hV2
            obtain ⟨b', i, hLt, hMean⟩ := byteArrayUget_typed_meaning (q := q0) (h := input.rt.heap)
              (w := input.rt.world) rfl rfl rfl rfl ⟨_, _, _, rfl, rfl⟩ hArg1 hArg2 hTyped hLive
            exact ⟨rfl, _, _, _, _, hMean⟩
          | succ m =>
            let sc : Spec.Scope .bits32 :=
              { env := [(⟨.num `x 2⟩, v2), (⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)],
                joins := [], result := some (.scalar .uint8) }
            let q0 : Spec.Request .bits32 :=
              ⟨``ByteArray.uget, ugetParams, .scalar .uint8, #[v0, v1, v2], false, ⟨[]⟩, .owned⟩
            cases hT0 : q0.typed input.rt.heap with
            | false =>
              have hStep4 : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
                  (Spec.start ugetMod `zero input.args input.rt) 4 = .inl (.goesWrong input.rt.trace) := by
                rw [show (4 : Nat) = 3 + 1 from rfl, Spec.atTime, h3]
                simp only [Spec.step, Spec.advance]
                rw [ugetMod_call_step hC0 hC1 hC2, Spec.external_untyped hT0]
                rfl
              have hStopped := atTime_stopped hStep4 m
              rw [show m + 1 + 1 + 1 + 1 = m + 4 by omega, hStopped] at hAt; cases hAt
            | true =>
              have hAdm0 : Spec.ArgType.admits input.rt.heap v0 .bytes = true := by
                unfold Spec.Request.typed at hT0
                simp only [q0, Spec.argTypes, Spec.provedIndex, beq_self_eq_true, Bool.or_true,
                  Bool.false_or, Bool.and_eq_true] at hT0
                have hAll := hT0.1.2
                change ([Spec.ArgType.bytes, .any, .any].zip [v0, v1, v2]).all
                  (fun (t, v) => t.admits input.rt.heap v) = true at hAll
                simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
                exact hAll.1
              obtain ⟨l, c, b, hV0, hCell, hObj⟩ := admits_byteArray hAdm0
              have hLive := hLiveOf l c b hV0 hCell hObj
              obtain ⟨byte, rt', _, _, hS4, hS5, hS6, res, hS7⟩ :=
                ugetMod_trace_from_uget (sc := sc) rfl hC0 hC1 hC2 hLive hT0
              have h4 : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
                  (Spec.start ugetMod `zero input.args input.rt) 4 =
                  .inr ⟨.ret (.scalar (.uint8 byte)) .owned, [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], rt'⟩ := by
                rw [show (4 : Nat) = 3 + 1 from rfl, Spec.atTime, h3]; exact hS4
              have h5 : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
                  (Spec.start ugetMod `zero input.args input.rt) 5 =
                  .inr ⟨.code { sc with env := (⟨`y⟩, .scalar (.uint8 byte)) :: sc.env } (.return ⟨`y⟩), [], rt'⟩ := by
                rw [show (5 : Nat) = 4 + 1 from rfl, Spec.atTime, h4]; exact hS5
              have h6 : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
                  (Spec.start ugetMod `zero input.args input.rt) 6 =
                  .inr ⟨.ret (.scalar (.uint8 byte)) .owned, [], rt'⟩ := by
                rw [show (6 : Nat) = 5 + 1 from rfl, Spec.atTime, h5]; exact hS6
              have h7 : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
                  (Spec.start ugetMod `zero input.args input.rt) 7 =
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
                    have hStopped := atTime_stopped h7 k
                    rw [show k + 1 + 1 + 1 + 1 + 1 + 1 + 1 = k + 7 by omega, hStopped] at hAt; cases hAt
  · -- ScalarWitnessTransfer for ugetMod (direct 7-step execution; heap is unchanged!)
    intro input init legal _ _ prims other _ _ small
    obtain ⟨v0, v1, v2, hArgs, hC0, hC1, hC2, hLiveOf⟩ := ugetMod_legal_args legal
    obtain ⟨h0, h1, h2, h3⟩ := ugetMod_atTime_three (src := scalarPrimitives.meaning) hArgs hC0 hC1 hC2
    obtain ⟨_, _, _, h3Other⟩ := ugetMod_atTime_three (src := other) hArgs hC0 hC1 hC2
    let sc : Spec.Scope .bits32 :=
      { env := [(⟨.num `x 2⟩, v2), (⟨.num `x 1⟩, v1), (⟨.num `x 0⟩, v0)],
        joins := [], result := some (.scalar .uint8) }
    let q0 : Spec.Request .bits32 :=
      ⟨``ByteArray.uget, ugetParams, .scalar .uint8, #[v0, v1, v2], false, ⟨[]⟩, .owned⟩
    have hTyped : q0.typed input.rt.heap = true := by
      cases hT : q0.typed input.rt.heap with
      | true => rfl
      | false =>
        exfalso
        have hBad : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) other
            (Spec.start ugetMod `zero input.args input.rt) 4 = .inl (.goesWrong input.rt.trace) := by
          rw [show (4 : Nat) = 3 + 1 from rfl, Spec.atTime, h3Other]
          simp only [Spec.step, Spec.advance]
          rw [ugetMod_call_step hC0 hC1 hC2, Spec.external_untyped hT]
          rfl
        exact small.1 4 input.rt.trace hBad
    have hAdm0 : Spec.ArgType.admits input.rt.heap v0 .bytes = true := by
      unfold Spec.Request.typed at hTyped
      simp only [q0, Spec.argTypes, Spec.provedIndex, beq_self_eq_true, Bool.or_true,
        Bool.false_or, Bool.and_eq_true] at hTyped
      have hAll := hTyped.1.2
      change ([Spec.ArgType.bytes, .any, .any].zip [v0, v1, v2]).all
        (fun (t, v) => t.admits input.rt.heap v) = true at hAll
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
      exact hAll.1
    obtain ⟨l, c, b, hV0, hCell, hObj⟩ := admits_byteArray hAdm0
    have hLive := hLiveOf l c b hV0 hCell hObj
    obtain ⟨byte, rt', hHeapEq, ⟨ev, hTraceEq, hEvName, hEvRep⟩, hS4, hS5, hS6, res, hS7⟩ :=
      ugetMod_trace_from_uget (sc := sc) rfl hC0 hC1 hC2 hLive hTyped
    have h4 : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        (Spec.start ugetMod `zero input.args input.rt) 4 =
        .inr ⟨.ret (.scalar (.uint8 byte)) .owned, [.bind sc ⟨`y⟩ (.scalar .uint8) (.return ⟨`y⟩)], rt'⟩ := by
      rw [show (4 : Nat) = 3 + 1 from rfl, Spec.atTime, h3]; exact hS4
    have h5 : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        (Spec.start ugetMod `zero input.args input.rt) 5 =
        .inr ⟨.code { sc with env := (⟨`y⟩, .scalar (.uint8 byte)) :: sc.env } (.return ⟨`y⟩), [], rt'⟩ := by
      rw [show (5 : Nat) = 4 + 1 from rfl, Spec.atTime, h4]; exact hS5
    have h6 : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        (Spec.start ugetMod `zero input.args input.rt) 6 =
        .inr ⟨.ret (.scalar (.uint8 byte)) .owned, [], rt'⟩ := by
      rw [show (6 : Nat) = 5 + 1 from rfl, Spec.atTime, h5]; exact hS6
    have h7 : Spec.atTime ugetMod (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
        (Spec.start ugetMod `zero input.args input.rt) 7 =
        .inl (.terminates rt'.trace rt'.world res) := by
      rw [show (7 : Nat) = 6 + 1 from rfl, Spec.atTime, h6]; exact hS7
    have hTerm := atTime_stopped h7
    have hHeapLe : heapBytes input.rt.heap ≤ floorBytes :=
      small.heap (n := 0) (s := Spec.start ugetMod `zero input.args input.rt) rfl
    have hTr0 : traceBytes input.rt.trace = 0 := by rw [legal.trace]; rfl
    have hRep0 : reportBytes ugetMod input.rt.trace = 0 := by rw [legal.trace]; rfl
    have hTr1 : traceBytes rt'.trace = 0 := by
      rw [hTraceEq, legal.trace]
      change 0 + reservedBytes ev.name ev.args = 0
      rw [hEvName]
      simp [reservedBytes, slotBytes]
    have hRep1 : reportBytes ugetMod rt'.trace = 0 := by
      rw [hTraceEq, legal.trace]
      have hNotPub : Spec.isPublic ugetMod ev = false := by
        unfold Spec.isPublic
        rw [hEvRep, hEvName, ugetMod_find_uget]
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

end FirTalos.Binary.StringReadContract
