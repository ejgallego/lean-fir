import Batteries.Tactic.OpenPrivate
import Fir.Compiler.InventoryProbes
import Fir.Compiler.PrimitiveSignatures
import FirTalos.Binary.JointFixedWidth
import FirTalos.Binary.JointReleased

/-!
# Unconditional Joint-Table Entry for `UInt8.toNat`, `UInt8.toBitVec`, and `UInt16.toNat`

Covers the last three pure fixed-width declarations excluded from `ExternalWords.SupportedWidth`
(because they return immediate tagged `Nat` values rather than scalar lanes), completing
100% of `LinkerFixedWidth.allPureFixedWidthDecls`:

- `UInt8.toNat` (`(x : uint8) → tagged`)
- `UInt8.toBitVec` (`(x : uint8) → tobject`)
- `UInt16.toNat` (`(x : uint16) → tagged`)

All three helpers are pure 5-instruction bit-shifts (`(x <<< 1) ||| 1`) with zero allocation,
already proved in `LinkerFixedWidth` (`operation_fixedWidth`, `fixedWidth_known`) and lifted
into `HelperEntry tablePrimitives tableHostIn` via `HelperEntry.plain` and `HelperEntry.released`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.SmallToNat

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Compiler.PrimitiveSignatures (Row Declared declared?)
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.LinkerFixedWidth
open FirTalos.Linking FirTalos.Linking.Joint

open private applyStep isTailCallStep from Fir.Wasm.Emit.ResidentLinker
open private scalarExternalTarget_eq_leafHost from FirTalos.Binary.ExternalOracleBridge

/-! ## Section 1: Operations, Checked Lean `v4.37.1` Signatures, and Probes -/

inductive Op where
  | uint8ToNat
  | uint8ToBitVec
  | uint16ToNat
  deriving DecidableEq, Repr

def Op.row : Op → Row
  | .uint8ToNat => ⟨``UInt8.toNat, [(.scalar .uint8, false)], .tagged⟩
  | .uint8ToBitVec => ⟨``UInt8.toBitVec, [(.scalar .uint8, false)], .tobject⟩
  | .uint16ToNat => ⟨``UInt16.toNat, [(.scalar .uint16, false)], .tagged⟩

abbrev Op.name (op : Op) : Name := op.row.name

def Op.paramScalar : Op → ScalarType
  | .uint16ToNat => .uint16
  | _ => .uint8

def Op.helper : Op → Fir.Wasm.Function
  | .uint8ToNat => ResidentFixedWidth.uint8ToNatFunction
  | .uint8ToBitVec => ResidentFixedWidth.uint8ToBitVecFunction
  | .uint16ToNat => ResidentFixedWidth.uint16ToNatFunction

theorem Op.pure (op : Op) : PureFixedWidthExt op.name := by
  cases op <;> decide +kernel

theorem Op.emitted (op : Op) : emittedHelper op.name = some op.helper := by
  cases op <;> rfl

theorem Op.not_flat (op : Op) : ¬ FirTalos.Binary.ExternalNames.Flat op.name := by
  cases op <;> (rintro ⟨_, h⟩; cases h)

def Owns (n : Name) : Prop := ∃ op : Op, n = op.name

def Typed (m : Spec.Module) (n : Name) : Prop :=
  ∃ op : Op, n = op.name ∧ Declared m op.row

-- Positive and negative probes against Lean v4.37.1's actual impure signatures.
run_cmd Elab.Command.liftCoreM do
  for op in ([Op.uint8ToNat, Op.uint8ToBitVec, Op.uint16ToNat] : List Op) do
    let r := op.row
    let some sig ← Lean.Compiler.LCNF.getImpureSignature? r.name
      | throwError "{r.name}: no impure signature"
    let d := Fir.Compiler.InventoryProbes.callee sig
    unless r.Matches d do
      throwError "{r.name}: expected {repr r.expected} → {repr r.result}, got \
        {repr (Spec.RC.signature d.params.toList)} → {repr (ImpureType.ofExpr? d.type)}"
    let m := Spec.Module.ofProgram (Fir.Compiler.InventoryProbes.singleCall sig)
      (fun _ => { publicIO := false })
    unless (declared? m r).isSome do
      throwError "{r.name}: generated caller lacks its declared signature"
    let .ok i := externalImport d | throwError "{r.name}: lowering failed"
    unless i.signature == r.abi && ResidentLinker.implements r.name i.signature do
      throwError "{r.name}: ABI projection disagrees with lowering or resident implementation"
    unless i.signature == op.helper.signature do
      throwError "{r.name}: lowered signature differs from emitted helper signature"
    for j in [:d.params.size] do
      let changed := { d with params := d.params.modify j fun p => { p with borrow := !p.borrow } }
      let bad := Spec.Module.ofProgram ⟨#[changed]⟩ (fun _ => { publicIO := false })
      if (declared? bad r).isSome then
        throwError "{r.name}: did not detect borrow change on argument {j}"

/-! ## Section 2: Host Side (`answers`, `tagged_target`, `served`, `bounded`) -/

private theorem tagged_target {m : Spec.Module} {q : Spec.Request .bits32}
    {tables : ClosureTables} {h : Spec.Heap .bits32} {w : Nat}
    {mem : MemoryState} {am : AddrMap} {args : Array ConcreteValue}
    {n : Nat} {hb : n ≤ WordSize.bits32.maxTaggedPayload}
    (io : (m.metaOf q.name).publicIO = false) (wf : q.wellFormed m)
    (live : LiveArgs h q.args) (rel : HeapRel tables h mem am)
    (vals : TraceRel (SpecValueRel am) args q.args)
    (ok : scalarPrimitives.meaning q h w = .ok (.object (.tagged n hb)) h w) :
    scalarExternalTarget m q.name args mem w =
      .ok (.word32 (Word32.encodeImmediate n hb)) mem w none := by
  rw [scalarExternalTarget_eq_leafHost io]
  change (leafPrimitives scalarTable).meaning q h w = _ at ok
  rcases leafHost_agrees m scalarTable w wf live rel vals with
    ⟨_, refused, _⟩ | ⟨c, _, source, target⟩
  · rw [ok] at refused
    contradiction
  · have value := (Spec.Reply.ok.inj (source.symm.trans ok)).1
    cases c with
    | tagged n' hb' =>
      have same : n' = n := Spec.ObjectRef.tagged.inj (Spec.Value.object.inj value)
      subst same
      exact target
    | scalar _ => cases value
    | leaf _ => cases value
    | erased => cases value

theorem Typed.priv {m : Spec.Module} {entry : Name} {n : Name}
    (p : ProgramFacts m entry) (t : Typed m n) : (m.metaOf n).publicIO = false := by
  obtain ⟨op, rfl, d, attr, found, ext, quiet, _⟩ := t
  exact p.priv op.name d found attr ext quiet

private theorem param_of_row (op : Op) {d : Spec.Decl} (hMatch : op.row.Matches d) :
    ∃ p0, d.params = #[p0] ∧
      ImpureType.ofExpr? p0.type = some (.scalar op.paramScalar) ∧
      p0.borrow = false ∧ ImpureType.ofExpr? d.type = some op.row.result := by
  obtain ⟨_, hParams, hRet⟩ := hMatch
  cases hL : d.params.toList with
  | nil => cases op <;> simp [Op.row, Row.expected, Spec.RC.signature, hL] at hParams
  | cons p0 rest =>
    cases rest with
    | cons _ _ => cases op <;> simp [Op.row, Row.expected, Spec.RC.signature, hL] at hParams
    | nil =>
      have hArr : d.params = #[p0] := Array.toList_inj.mp hL
      cases op <;>
        (simp only [Op.row, Row.expected, Spec.RC.signature, hL,
          List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hParams;
         exact ⟨p0, hArr, hParams.1, hParams.2, hRet⟩)

private theorem checkedValue_uint8 {v w : Spec.Value .bits32}
    (h : Spec.checkedValue v (.scalar .uint8) = .ok w) :
    ∃ x : UInt8, v = .scalar (.uint8 x) := by
  have hFalse : (ImpureType.scalar .uint8 == .erased || ImpureType.scalar .uint8 == .void) = false := rfl
  unfold Spec.checkedValue Spec.ensure at h
  rw [hFalse] at h
  cases hM : v.matchesType (.scalar .uint8) with
  | false => simp [hM] at h
  | true =>
    cases v with
    | erased => cases hM
    | object o => cases o <;> cases hM
    | scalar s => cases s <;> first | exact ⟨_, rfl⟩ | cases hM

private theorem checkedValue_uint16 {v w : Spec.Value .bits32}
    (h : Spec.checkedValue v (.scalar .uint16) = .ok w) :
    ∃ x : UInt16, v = .scalar (.uint16 x) := by
  have hFalse : (ImpureType.scalar .uint16 == .erased || ImpureType.scalar .uint16 == .void) = false := rfl
  unfold Spec.checkedValue Spec.ensure at h
  rw [hFalse] at h
  cases hM : v.matchesType (.scalar .uint16) with
  | false => simp [hM] at h
  | true =>
    cases v with
    | erased => cases hM
    | object o => cases o <;> cases hM
    | scalar s => cases s <;> first | exact ⟨_, rfl⟩ | cases hM

theorem answers {m : Spec.Module} {entry : Name} (p : ProgramFacts m entry)
    {q : Spec.Request .bits32} (t : Typed m q.name) (wf : q.wellFormed m) :
    ∃ (n : Nat) (hb : n ≤ WordSize.bits32.maxTaggedPayload),
      ∀ h w, tablePrimitives.meaning q h w = .ok (.object (.tagged n hb)) h w ∧
        scalarPrimitives.meaning q h w = .ok (.object (.tagged n hb)) h w := by
  obtain ⟨op, hName, d, attr, found, ext, quiet, hMatch⟩ := t
  obtain ⟨p0, hDParams, hPTy, hPBorrow, hDRet⟩ := param_of_row op hMatch
  obtain ⟨_, d', found', _, params, result, _, mode, env, bound⟩ := wf
  rw [hName] at found'
  cases Option.some.inj (found.symm.trans found')
  have hOwned : q.resultMode = .owned := by
    have hM := (Spec.checkModule_sound (accepted_start p.accepted).1).mode found
    rw [← mode, hName, hM]
    cases op <;> rfl
  have hQRes : q.result = op.row.result := Option.some.inj (result.symm.trans hDRet)
  obtain ⟨hSzEq, hEach⟩ := Spec.RC.bindParams_typed bound
  rw [params, hDParams] at hSzEq hEach
  have hCnt : q.args.toList.length = 1 := by simpa using hSzEq.symm
  cases hL : q.args.toList with
  | nil => rw [hL] at hCnt; cases hCnt
  | cons v0 rest =>
    cases rest with
    | cons _ _ => rw [hL] at hCnt; cases hCnt
    | nil =>
      have hArgs : q.args = #[v0] := Array.toList_inj.mp hL
      rw [hArgs] at hEach
      obtain ⟨t0, _, hTy0, hChk0⟩ := hEach (p0, v0) (show (p0, v0) ∈ #[p0].toList.zip #[v0].toList by simp)
      cases Option.some.inj (hPTy.symm.trans hTy0)
      have hRun : ∀ (s : Spec.ScalarValue .bits32) (n : Nat)
          (hb : n ≤ WordSize.bits32.maxTaggedPayload),
          v0 = .scalar s →
          (leafTable q.name).bind (fun f => f [.scalar s]) = some (.tagged n hb) →
          ∀ h w, tablePrimitives.meaning q h w = .ok (.object (.tagged n hb)) h w ∧
            scalarPrimitives.meaning q h w = .ok (.object (.tagged n hb)) h w := by
        intro s n hb hV0 hRow h w
        have hSc : scalarPrimitives.meaning q h w = .ok (.object (.tagged n hb)) h w := by
          change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
          unfold leafMeaning
          have hLent : allLent q.params q.args = true := by
            simp [allLent, params, hDParams, hArgs, hV0, Spec.Value.loc?]
          have hCont : contents h q.args = some [.scalar s] := by
            simp [contents, hArgs, hV0, content]
          have hFits : (Spec.Value.object (.tagged n hb)).matchesType q.result = true := by
            rw [hQRes]; cases op <;> rfl
          simp [hLent, hOwned, hCont, hRow, answerable, build, hFits,
            show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl]
        refine ⟨?_, hSc⟩
        simp only [tablePrimitives, Contract.Primitives.select, hName,
          Fixed.not_read op.pure, Bool.false_eq_true, ↓reduceIte]
        exact hSc
      cases op with
      | uint8ToNat =>
        obtain ⟨x, rfl⟩ := checkedValue_uint8 hChk0
        have hb : x.toNat ≤ WordSize.bits32.maxTaggedPayload := by
          have := x.toNat_lt; simp [WordSize.maxTaggedPayload]; omega
        refine ⟨x.toNat, hb, hRun (.uint8 x) x.toNat hb rfl ?_⟩
        rw [hName]; change fn1 UInt8.toNat [.scalar (.uint8 x)] = some (.tagged x.toNat hb)
        simp [fn1, fn1?, Leaf.read, Leaf.give]
        exact dite_eq_left hb
      | uint8ToBitVec =>
        obtain ⟨x, rfl⟩ := checkedValue_uint8 hChk0
        have hb : x.toNat ≤ WordSize.bits32.maxTaggedPayload := by
          have := x.toNat_lt; simp [WordSize.maxTaggedPayload]; omega
        refine ⟨x.toNat, hb, hRun (.uint8 x) x.toNat hb rfl ?_⟩
        rw [hName]; change fn1 UInt8.toNat [.scalar (.uint8 x)] = some (.tagged x.toNat hb)
        simp [fn1, fn1?, Leaf.read, Leaf.give]
        exact dite_eq_left hb
      | uint16ToNat =>
        obtain ⟨x, rfl⟩ := checkedValue_uint16 hChk0
        have hb : x.toNat ≤ WordSize.bits32.maxTaggedPayload := by
          have := x.toNat_lt; simp [WordSize.maxTaggedPayload]; omega
        refine ⟨x.toNat, hb, hRun (.uint16 x) x.toNat hb rfl ?_⟩
        rw [hName]; change fn1 UInt16.toNat [.scalar (.uint16 x)] = some (.tagged x.toNat hb)
        simp [fn1, fn1?, Leaf.read, Leaf.give]
        exact dite_eq_left hb

theorem served : Served tablePrimitives tableHost Typed where
  total w p t wf _ _ _ _ := let ⟨_, _, eq⟩ := answers p t wf; ⟨_, _, (eq _ w).1⟩
  related {m entry tables q h h' s am args w v} p t wf _ live _ mem vals ok := by
    obtain ⟨n, hb, eq⟩ := answers p t wf
    rw [(eq h w).1] at ok
    cases ok
    obtain ⟨op, hName, _⟩ := id t
    have pure : PureFixedWidthExt q.name := hName ▸ op.pure
    refine .inr ⟨.word32 (Word32.encodeImmediate n hb), s, am, ?_, Nat.le_refl _, .refl _,
      mem, .tagged n hb, Nat.le_refl _, Nat.le_add_right _ _⟩
    rw [Fixed.host_same pure (t.priv p)]
    exact tagged_target (t.priv p) wf live mem.heap vals (eq h w).2

theorem bounded {m : Spec.Module} {q : Spec.Request .bits32} {am : AddrMap} {args : Array ConcreteValue}
    (t : Typed m q.name) (wf : q.wellFormed m) (vals : TraceRel (SpecValueRel am) args q.args) :
    boundedArgs narrowLimit q.name args = true := by
  obtain ⟨op, hName, d, attr, found, _, _, hMatch⟩ := t
  obtain ⟨p0, hDParams, hPTy, _, _⟩ := param_of_row op hMatch
  let one : Name → Option Nat := fun k => if k = q.name then narrowLimit k else none
  have declared : DeclaredBounds m one := by
    intro n d' found' attr' _ k bounded p mem
    simp only [one] at bounded
    split at bounded
    case isFalse => cases bounded
    next eq =>
    subst eq
    rw [hName] at found'
    cases Option.some.inj (found.symm.trans found')
    rw [hDParams] at mem
    have hp0 : p = p0 := by simpa using mem
    subst hp0
    rw [hName] at bounded
    cases op with
    | uint8ToNat =>
      have hk : narrowLimit ``UInt8.toNat = some 256 := by decide +kernel
      simp only [Op.name, Op.row, hk, Option.some.injEq] at bounded
      subst bounded
      exact .inl ⟨hPTy, Nat.le_refl _⟩
    | uint8ToBitVec =>
      have hk : narrowLimit ``UInt8.toBitVec = some 256 := by decide +kernel
      simp only [Op.name, Op.row, hk, Option.some.injEq] at bounded
      subst bounded
      exact .inl ⟨hPTy, Nat.le_refl _⟩
    | uint16ToNat =>
      have hk : narrowLimit ``UInt16.toNat = some 65536 := by decide +kernel
      simp only [Op.name, Op.row, hk, Option.some.injEq] at bounded
      subst bounded
      exact .inr ⟨hPTy, Nat.le_refl _⟩
  have := boundedArgs_valid declared q am args wf vals
  simpa [boundedArgs, one] using this

/-! ## Section 3: Placement, Operation, and `HelperEntry tablePrimitives tableHostIn` -/

private theorem step_slots {n t : Name} {s : ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (plain : isTailCallStep s = false) (ok : applyStep false s m = .ok out)
    (slots : ∀ (i : Nat) f, m.functions[i]? = some f → Cells f →
      ∃ g, out.functions[i]? = some g ∧ ∀ (j : Nat) l,
        f.body[j]? = some (.block l [.call (.declaration n)]) →
        g.body[j]? = some (.block l [.call (.declaration t)])) :
    Slots n t m.functions out.functions := by
  intro i f at_
  obtain ⟨g, there, link⟩ := step_track (W := fun _ => False) plain
    (fun _ h => h.elim) m out ok i f at_
  refine ⟨g, there, fun cells => ⟨(link.cells cells).cells, ?_⟩⟩
  obtain ⟨g', there', hit⟩ := slots i f at_ cells
  cases there.symm.trans there'
  exact hit

private theorem smallToNat_installs (s : ResidentLinker.Step) (nc : s ≠ .cacheSets)
    (plain : isTailCallStep s = false) {n : Name} (own : Owns n) :
    Installs (fun n f => emittedHelper n = some f) n s := by
  obtain ⟨op, rfl⟩ := own
  intro m out ok
  obtain ⟨p, one, slots⟩ := fixedWidth_known s nc plain op.name op.pure m out ok
  rcases one with rfl | ⟨f, ⟨pure, made, rfl⟩, root, _⟩
  · exact .inl (step_slots plain ok slots)
  · exact .inr ⟨f, made, root, emittedHelper_silent pure made, step_slots plain ok slots⟩

private theorem typed_matchesImport {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact}
    (accepted : Accepted mod entry) (compiled : compileBinaryArtifact mod.program entries = .ok art)
    {n : Name} {f : Fir.Wasm.Function} (t : Typed mod n) (made : emittedHelper n = some f) :
    FixedWidthImportMatches art.source n f := by
  obtain ⟨op, rfl, decl, attr, found, ext, notPanic, hMatch⟩ := t
  have hf : f = op.helper := Option.some.inj (made.symm.trans op.emitted)
  subst hf
  intro imp impMem key
  obtain ⟨d', attr', found', ext', hEmitted⟩ :=
    sourceExternal_of_key accepted compiled impMem key
  have hd : d' = decl := Option.some.inj (found'.symm.trans found)
  subst d'
  have ha : attr' = attr := by injection ext'.symm.trans ext
  subst attr'
  obtain ⟨loweredImp, hLowEq, _, hLowSig⟩ := hMatch.lower
  have hDeclName : decl.name = op.name := hMatch.1
  have hNP : Spec.isPanicCore decl.name attr = false := hDeclName ▸ notPanic
  have hImpEq : imp = loweredImp := by
    have hE := hEmitted
    unfold Fir.Wasm.externalImport at hE hLowEq
    simp only [ext, hNP] at hE hLowEq
    exact Except.ok.inj (hE.symm.trans hLowEq)
  have hSig : imp.signature = op.row.abi := hImpEq ▸ hLowSig
  have hParams : op.row.abi.params = op.helper.params.map (·.2) := by
    cases op <;> decide +kernel
  have hResults : op.row.abi.results = op.helper.results := by
    cases op <;> decide +kernel
  refine ⟨by rw [hSig, hParams], by rw [hSig, hResults], fun types hExtTypes => ?_⟩
  have hE := hEmitted
  unfold Fir.Wasm.externalImport at hE
  simp only [ext, hNP] at hE
  obtain ⟨sig, _, hE⟩ := Linker.bind_ok hE
  have hEqRow : {
      key := .external decl.name
      moduleName := "lean.extern"
      itemName := Symbol.spelling decl.name
      signature := sig
      externalTypes? := some ⟨decl.params.map (·.type), decl.type, false⟩ : Fir.Wasm.Import } = imp :=
    Except.ok.inj hE
  rw [← hEqRow] at hExtTypes
  injection hExtTypes with hT
  subst hT; rfl

/-- Complete unconditional `HelperEntry tablePrimitives tableHost` for `UInt8.toNat`,
`UInt8.toBitVec`, and `UInt16.toNat`. -/
noncomputable def entryHost : HelperEntry tablePrimitives tableHost :=
  .plain Owns Typed (fun n f => emittedHelper n = some f)
    (own := fun ⟨op, eq, _⟩ => ⟨op, eq⟩)
    (names := fun ⟨op, eq⟩ => eq ▸ op.not_flat)
    (ordinary := by
      rintro m n d attr ⟨op, rfl, d', attr', found', ext', ok, _⟩ found ext
      cases Option.some.inj (found'.symm.trans found)
      cases ext'.symm.trans ext
      exact ok)
    (free := fun ⟨op, eq⟩ made => emittedHelper_free (eq ▸ op.pure) made)
    (still := fun ⟨op, eq⟩ made => emittedHelper_still (eq ▸ op.pure) made)
    (installs := fun _ own s nc light => smallToNat_installs s nc light own)
    served
    (fun m _ => guardedTarget (boundedArgs narrowLimit) (scalarExternalTarget m))
    (agrees := by
      intro m entry tables n p t args s w
      by_cases here : TypedCall m tables n args s
      · left
        obtain ⟨q, h, am, rfl, wf, _, _, _, _, vals⟩ := id here
        obtain ⟨op, hName, _⟩ := id t
        have pure : PureFixedWidthExt q.name := hName ▸ op.pure
        simp [typedTarget, here, guardedTarget, bounded t wf vals, Fixed.host_same pure (t.priv p)]
      · exact .inr ⟨"no related typed arguments", by simp only [typedTarget, here, ↓reduceIte]⟩)
    (operation := by
      intro mod entry entries art hosted before n f l p ok imports t made
      have priv := t.priv p
      obtain ⟨op, rfl, _⟩ := id t
      refine @guarded_fixedWidth_operation (seen art hosted) hosted mod op.name l f op.pure made priv ?_
      intro i mem key
      have mem : i ∈ hosted.symbolic.imports := mem
      rw [imports.same] at mem
      exact typed_matchesImport p.accepted ok t made i mem key)

/-- Complete unconditional `HelperEntry tablePrimitives tableHostIn` for `UInt8.toNat`,
`UInt8.toBitVec`, and `UInt16.toNat` (closing 100% of `allPureFixedWidthDecls`). -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn :=
  entryHost.released
    (fun ⟨n, eq, _⟩ => ⟨n, eq⟩)
    (fun w p ⟨_, eq, t⟩ wf _ _ => by
      cases eq
      obtain ⟨_, _, hEq⟩ := answers p t wf
      exact .inr ⟨_, (hEq _ w).1⟩)

end FirTalos.Linking.Joint.SmallToNat
