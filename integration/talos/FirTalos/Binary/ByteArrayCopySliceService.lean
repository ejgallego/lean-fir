import Fir.Compiler.ByteArrayCopySliceHost
import Fir.Compiler.OwnedHost
import Fir.Compiler.PrimitiveSignatures
import FirTalos.Binary.JointReleased
import FirTalos.HostedEntry

/-!
# Serving `ByteArray.copySlice` in the owned table

Lean's `v4.37.1` LCNF impure signature for `ByteArray.copySlice` is:
`(@&object, tobject, object, tobject, tobject, uint8) -> object`
borrowing `src` (`object`) and consuming `srcOff` (`tobject`), `dest` (`object`),
`destOff` (`tobject`), `len` (`tobject`), and `exact` (`uint8`).

- `byteArrayCopySlice_same` is completely unconditional (`allLent = false` from
  the owned `.object` parameter `dest` alone).
- `byteArrayCopySlice_total_of_admits` proves totality given the `ArgType.admits`
  facts (from `Spec.argTypes` once registered) and sufficient refcount on any
  aliased owned heap `Nat` arguments (`∃ h1, releaseAll h natTaken = .ok h1`,
  which holds automatically in every `CallState` via `copySlice_step1_account`).
- `byteArrayCopySlice_refuse_same` proves that if `releaseAll h natTaken` fails
  (which can only occur in an un-owned heap with aliased `rc = 1` heap `Nat`
  arguments), both `byteArrayCopySliceMeaning` and `byteArrayCopySliceHostIn`
  return `.refuse "unsupported ownership"`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ByteArrayCopySlice

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler.PrimitiveSignatures

/-- Lean `v4.37.1` LCNF impure signature for `ByteArray.copySlice`. -/
def byteArrayCopySliceRow : Row :=
  ⟨``ByteArray.copySlice,
    [(.object, true), (.tobject, false), (.object, false),
     (.tobject, false), (.tobject, false), (.scalar .uint8, false)],
    .object⟩

def ByteArrayCopySliceOwn (n : Name) : Prop :=
  n = ``ByteArray.copySlice

/-- Signature-only typing predicate for `ByteArray.copySlice`. -/
def ByteArrayCopySliceTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``ByteArray.copySlice ∧ Declared m byteArrayCopySliceRow

private theorem checked_matches {v : Spec.Value .bits32} {t : ImpureType}
    (hNe1 : (t == .erased) = false) (hNe2 : (t == .void) = false)
    (hOk : ∃ w, Spec.checkedValue v t = .ok w) :
    v.matchesType t = true := by
  obtain ⟨_, hOk⟩ := hOk
  cases hm : v.matchesType t with
  | true => rfl
  | false => simp [Spec.checkedValue, Spec.ensure, hm, hNe1, hNe2] at hOk

theorem byteArrayCopySlice_args_shape {m : Spec.Module} {q : Spec.Request .bits32}
    (sig : ByteArrayCopySliceTyped m q.name) (wf : q.wellFormed m) :
    ∃ p0 p1 p2 p3 p4 p5 lSrc v1 lDst v3 v4 exact,
      q.params = #[p0, p1, p2, p3, p4, p5] ∧
      p0.borrow = true ∧ p1.borrow = false ∧ p2.borrow = false ∧
      p3.borrow = false ∧ p4.borrow = false ∧ p5.borrow = false ∧
      q.args = #[.object (.heap lSrc), v1, .object (.heap lDst), v3, v4, .scalar (.uint8 exact)] ∧
      v1.matchesType .tobject = true ∧ v3.matchesType .tobject = true ∧ v4.matchesType .tobject = true ∧
      q.result = .object ∧
      allLent q.params q.args = false := by
  obtain ⟨hName, d, _, found, _, _, _, hParamsSig, hRet⟩ := sig
  obtain ⟨_, d', found', _, params, result, _, _, _, bound⟩ := wf
  change m.program.findDecl? ``ByteArray.copySlice = some d at found
  rw [← hName] at found
  cases Option.some.inj (found.symm.trans found')
  have hResult : q.result = .object := Option.some.inj (result.symm.trans hRet)
  obtain ⟨p0, p1, p2, p3, p4, p5, hPs, hT0, hB0, hT1, hB1, hT2, hB2, hT3, hB3, hT4, hB4, hT5, hB5⟩ :
      ∃ p0 p1 p2 p3 p4 p5, d.params = #[p0, p1, p2, p3, p4, p5] ∧
        ImpureType.ofExpr? p0.type = some .object ∧ p0.borrow = true ∧
        ImpureType.ofExpr? p1.type = some .tobject ∧ p1.borrow = false ∧
        ImpureType.ofExpr? p2.type = some .object ∧ p2.borrow = false ∧
        ImpureType.ofExpr? p3.type = some .tobject ∧ p3.borrow = false ∧
        ImpureType.ofExpr? p4.type = some .tobject ∧ p4.borrow = false ∧
        ImpureType.ofExpr? p5.type = some (.scalar .uint8) ∧ p5.borrow = false := by
    match hL : d.params.toList with
    | [p0, p1, p2, p3, p4, p5] =>
      simp [Spec.RC.signature, Row.expected, byteArrayCopySliceRow, hL] at hParamsSig
      obtain ⟨⟨hT0, hB0⟩, ⟨hT1, hB1⟩, ⟨hT2, hB2⟩, ⟨hT3, hB3⟩, ⟨hT4, hB4⟩, ⟨hT5, hB5⟩⟩ := hParamsSig
      exact ⟨p0, p1, p2, p3, p4, p5, Array.toList_inj.mp (by simpa using hL),
        hT0, hB0, hT1, hB1, hT2, hB2, hT3, hB3, hT4, hB4, hT5, hB5⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp [Spec.RC.signature, Row.expected, byteArrayCopySliceRow, hL] at hParamsSig
  have hQParams : q.params = #[p0, p1, p2, p3, p4, p5] := params.trans hPs
  obtain ⟨hSize, hTyped⟩ := Spec.RC.bindParams_typed bound
  rw [hQParams] at hSize hTyped
  obtain ⟨v0, v1, v2, v3, v4, v5, hArgs⟩ : ∃ v0 v1 v2 v3 v4 v5, q.args = #[v0, v1, v2, v3, v4, v5] := by
    rcases eq : q.args with ⟨ls⟩
    rw [eq] at hSize
    match ls, hSize with
    | [v0, v1, v2, v3, v4, v5], _ => exact ⟨v0, v1, v2, v3, v4, v5, rfl⟩
  have getM : ∀ p v t, (p, v) ∈ [p0, p1, p2, p3, p4, p5].zip [v0, v1, v2, v3, v4, v5] →
      ImpureType.ofExpr? p.type = some t → (t == .erased) = false → (t == .void) = false →
      v.matchesType t = true := by
    intro p v t hMem hT h1 h2
    obtain ⟨t', x, ht, hOk⟩ := hTyped (p, v) (by simpa [hArgs] using hMem)
    rw [hT] at ht; cases ht
    exact checked_matches h1 h2 ⟨x, hOk⟩
  have hM0 := getM p0 v0 .object (by simp) hT0 (by decide) (by decide)
  have hM1 := getM p1 v1 .tobject (by simp) hT1 (by decide) (by decide)
  have hM2 := getM p2 v2 .object (by simp) hT2 (by decide) (by decide)
  have hM3 := getM p3 v3 .tobject (by simp) hT3 (by decide) (by decide)
  have hM4 := getM p4 v4 .tobject (by simp) hT4 (by decide) (by decide)
  have hM5 := getM p5 v5 (.scalar .uint8) (by simp) hT5 (by decide) (by decide)
  obtain ⟨lSrc, rfl⟩ : ∃ l, v0 = .object (.heap l) := by
    cases v0 with
    | object r => cases r with | heap l => exact ⟨l, rfl⟩ | tagged _ _ => cases hM0
    | _ => cases hM0
  obtain ⟨lDst, rfl⟩ : ∃ l, v2 = .object (.heap l) := by
    cases v2 with
    | object r => cases r with | heap l => exact ⟨l, rfl⟩ | tagged _ _ => cases hM2
    | _ => cases hM2
  obtain ⟨exact, rfl⟩ : ∃ exact : UInt8, v5 = .scalar (.uint8 exact) := by
    cases v5 with
    | scalar sc => cases sc with | uint8 exact => exact ⟨exact, rfl⟩ | _ => cases hM5
    | object r => cases r <;> cases hM5
    | erased => cases hM5
  refine ⟨p0, p1, p2, p3, p4, p5, lSrc, v1, lDst, v3, v4, exact,
    hQParams, hB0, hB1, hB2, hB3, hB4, hB5, hArgs, hM1, hM3, hM4, hResult, ?_⟩
  simp [allLent, hQParams, hArgs, hB2, Value.loc?]

/-- Source totality for `ByteArray.copySlice` given `ArgType.admits` on the 5
object/nat arguments and a successful release of the 3 owned `Nat` arguments
(`releaseAll h natTaken = .ok h1`, which holds in every `CallState` via
`copySlice_step1_account`). -/
theorem byteArrayCopySlice_total_of_admits {m : Spec.Module} {entry : Name}
    {tables : ClosureTables} {h : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap}
    {q : Spec.Request .bits32} (w : Nat) (prog : ProgramFacts m entry)
    (sig : ByteArrayCopySliceTyped m q.name) (wf : q.wellFormed m)
    (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (hAdmits0 : ∀ v, q.args[0]? = some v → Spec.ArgType.admits h v .bytes = true)
    (hAdmits1 : ∀ v, q.args[1]? = some v → Spec.ArgType.admits h v .nat = true)
    (hAdmits2 : ∀ v, q.args[2]? = some v → Spec.ArgType.admits h v .bytes = true)
    (hAdmits3 : ∀ v, q.args[3]? = some v → Spec.ArgType.admits h v .nat = true)
    (hAdmits4 : ∀ v, q.args[4]? = some v → Spec.ArgType.admits h v .nat = true)
    (hNatRel : ∀ p0 p1 p2 p3 p4 p5 v0 v1 v2 v3 v4 v5,
      q.params = #[p0, p1, p2, p3, p4, p5] → q.args = #[v0, v1, v2, v3, v4, v5] →
      ∃ h1, releaseAll h (taken [p1, p3, p4] [v1, v3, v4]) = .ok h1) :
    allLent q.params q.args = false ∧
      ∃ v h', callPrimitives.meaning q h w = .ok v h' w none := by
  obtain ⟨p0, p1, p2, p3, p4, p5, lSrc, v1, lDst, v3, v4, exact,
    hQParams, hB0, hB1, hB2, hB3, hB4, hB5, hArgs, _, _, _, hResult, hGives⟩ :=
    byteArrayCopySlice_args_shape sig wf
  obtain ⟨hName, d, _, found, _, _, _, _, _⟩ := sig
  obtain ⟨_, d', found', _, _, _, _, mode, _, _⟩ := wf
  change m.program.findDecl? ``ByteArray.copySlice = some d at found
  rw [← hName] at found
  cases Option.some.inj (found.symm.trans found')
  have hOwned : q.resultMode = .owned := by
    have checked := (FirTalos.HostedSteps.accepted_start prog.accepted).1
    rw [← mode, (Spec.checkModule_sound checked).mode found, hName]; rfl
  have readBytes : ∀ (l : Spec.Location), (.object (.heap l) : Spec.Value .bits32) ∈ q.args →
      Spec.ArgType.admits h (.object (.heap l)) .bytes = true →
      ∃ cell b, h[l]? = some cell ∧ cell.live = true ∧ cell.object = .byteArray b ∧
        content h (.object (.heap l)) = some (.leaf (.byteArray b)) := by
    intro l hMem hAdm
    obtain ⟨cell, hCell, hAlive⟩ := live l (.root hMem rfl)
    simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hCell] at hAdm
    cases hO : cell.object with
    | byteArray b => exact ⟨cell, b, hCell, hAlive, hO, by simp [content, hCell, hAlive, hO, isLeaf]⟩
    | _ => rw [hO] at hAdm; cases hAdm
  have readNat : ∀ (v : Spec.Value .bits32), v ∈ q.args → Spec.ArgType.admits h v .nat = true →
      ∃ c n, content h v = some c ∧ (Leaf.read c : Option Nat) = some n ∧
        (∀ l, v.loc? = some l → ∃ cell, h[l]? = some cell ∧ cell.object = .natural n) := by
    intro v hMem hAdm
    cases v with
    | erased | scalar _ => cases hAdm
    | object r =>
      cases r with
      | tagged p b =>
        exact ⟨.tagged p b, p, rfl, rfl, fun _ h => by simp [Spec.Value.loc?] at h⟩
      | heap l =>
        obtain ⟨cell, hCell, hAlive⟩ := live l (.root hMem rfl)
        simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hCell] at hAdm
        cases hO : cell.object with
        | natural n =>
          refine ⟨.leaf (.natural n), n, by simp [content, hCell, hAlive, hO, isLeaf], rfl, fun l' hl => ?_⟩
          simp [Spec.Value.loc?] at hl; subst hl; exact ⟨cell, hCell, hO⟩
        | _ => rw [hO] at hAdm; cases hAdm
  obtain ⟨cSrc, src, hCellSrc, hLiveSrc, hObjSrc, hCont0⟩ :=
    readBytes lSrc (by rw [hArgs]; simp) (hAdmits0 _ (by rw [hArgs]; rfl))
  obtain ⟨c1, srcOff, hCont1, hR1, hNat1⟩ :=
    readNat v1 (by rw [hArgs]; simp) (hAdmits1 _ (by rw [hArgs]; rfl))
  obtain ⟨cDst, dst, hCellDst, hLiveDst, hObjDst, hCont2⟩ :=
    readBytes lDst (by rw [hArgs]; simp) (hAdmits2 _ (by rw [hArgs]; rfl))
  obtain ⟨c3, dstOff, hCont3, hR3, hNat3⟩ :=
    readNat v3 (by rw [hArgs]; simp) (hAdmits3 _ (by rw [hArgs]; rfl))
  obtain ⟨c4, len, hCont4, hR4, hNat4⟩ :=
    readNat v4 (by rw [hArgs]; simp) (hAdmits4 _ (by rw [hArgs]; rfl))
  have hCont5 : content h (.scalar (.uint8 exact)) = some (.scalar (.uint8 exact)) := rfl
  have hContents : contents h q.args =
      some [.leaf (.byteArray src), c1, .leaf (.byteArray dst), c3, c4, .scalar (.uint8 exact)] := by
    simp [contents, hArgs, hCont0, hCont1, hCont2, hCont3, hCont4, hCont5]
  obtain ⟨h1, hRel1⟩ := hNatRel p0 p1 p2 p3 p4 p5 _ v1 _ v3 v4 _ hQParams hArgs
  have hNatMem : ∀ l ∈ taken [p1, p3, p4] [v1, v3, v4],
      v1.loc? = some l ∨ v3.loc? = some l ∨ v4.loc? = some l := by
    intro l hm
    simp only [taken, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons,
      List.filterMap_nil, hB1, hB3, hB4, Bool.false_eq_true, ↓reduceIte] at hm
    cases e1 : v1.loc? <;> cases e3 : v3.loc? <;> cases e4 : v4.loc? <;>
      simp only [e1, e3, e4, List.mem_cons, List.not_mem_nil, or_false] at hm
    all_goals (rcases hm with rfl | rfl | rfl <;> simp)
  have hNatLeaves : Leaves h (taken [p1, p3, p4] [v1, v3, v4]) := by
    intro l hm
    rcases hNatMem l hm with h1' | h3' | h4'
    · obtain ⟨cell, hc, ho⟩ := hNat1 l h1'; exact ⟨cell, hc, by rw [ho]; rfl⟩
    · obtain ⟨cell, hc, ho⟩ := hNat3 l h3'; exact ⟨cell, hc, by rw [ho]; rfl⟩
    · obtain ⟨cell, hc, ho⟩ := hNat4 l h4'; exact ⟨cell, hc, by rw [ho]; rfl⟩
  have hDrop1 := releaseAll_dropped hNatLeaves hRel1
  have hNotNatDst : lDst ∉ taken [p1, p3, p4] [v1, v3, v4] := by
    intro hm
    rcases hNatMem lDst hm with h1' | h3' | h4'
    · obtain ⟨cell, hc, ho⟩ := hNat1 lDst h1'; cases hCellDst.symm.trans hc; rw [hObjDst] at ho; cases ho
    · obtain ⟨cell, hc, ho⟩ := hNat3 lDst h3'; cases hCellDst.symm.trans hc; rw [hObjDst] at ho; cases ho
    · obtain ⟨cell, hc, ho⟩ := hNat4 lDst h4'; cases hCellDst.symm.trans hc; rw [hObjDst] at ho; cases ho
  have hDstAt1 : h1[lDst]? = some cDst := by
    obtain ⟨d1, hAt, _, _, _, _, hKeep⟩ := hDrop1.cell lDst cDst hCellDst
    rw [hKeep (.inl hNotNatDst)] at hAt; exact hAt
  have hPsL : q.params.toList = [p0, p1, p2, p3, p4, p5] := by rw [hQParams]
  have hVsL : q.args.toList = [.object (.heap lSrc), v1, .object (.heap lDst), v3, v4, .scalar (.uint8 exact)] := by
    rw [hArgs]
  by_cases hOob : src.size < srcOff
  · have hOk : byteArrayCopySliceMeaning q h w = .ok (.object (.heap lDst)) h1 w none := by
      unfold byteArrayCopySliceMeaning
      rw [hOwned, hPsL, hVsL, hContents]
      simp only [show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
        ↓reduceIte, hB0, hB1, hB2, hB3, hB4, hB5, Bool.not_false, Bool.and_self]
      rw [hR1, hR3, hR4]
      simp only [Leaf.read, hResult, Spec.Value.matchesType, build, Spec.alloc, hRel1,
        show (ImpureType.object == ImpureType.object) = true from rfl, Bool.true_or, Bool.and_self,
        ↓reduceIte, ite_eq_left hOob]
    exact ⟨hGives, _, _, callPrimitives_of_byteArrayCopySlice hName hGives hOk⟩
  · let b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)
    have hNoFields : cDst.object.fields = #[] := by rw [hObjDst]; rfl
    have hDropDst : ∃ d, drop cDst = some d := by
      obtain ⟨_, _, _, _, _, _, ⟨_, _, rc⟩, _⟩ := rel.live lDst cDst hCellDst hLiveDst
      unfold drop
      simp only [hLiveDst, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ⟨_, rfl⟩
      · next plain =>
        have hNe0 : cDst.rc ≠ 0 := by
          rcases rc with ⟨p, _⟩ | ⟨_, f⟩ | ⟨_, _, pos, _⟩
          · simp [p] at plain
          · simp [f] at plain
          · omega
        rw [ite_eq_right hNe0]
        split <;> exact ⟨_, rfl⟩
    obtain ⟨dDst, hDropDst⟩ := hDropDst
    have hRel2 : releaseAll (build h1 (.leaf (.byteArray b'))).1 [lDst] =
        .ok ((build h1 (.leaf (.byteArray b'))).1.setIfInBounds lDst dDst) := by
      rw [releaseAll_cons (build_old _ hDstAt1) hNoFields, hDropDst]; rfl
    have hTaken2 : taken [p2] [.object (.heap lDst)] = [lDst] := by
      simp [taken, hB2, Spec.Value.loc?]
    have hOk : byteArrayCopySliceMeaning q h w =
        .ok (build h1 (.leaf (.byteArray b'))).2
          ((build h1 (.leaf (.byteArray b'))).1.setIfInBounds lDst dDst) w none := by
      unfold byteArrayCopySliceMeaning
      rw [hOwned, hPsL, hVsL, hContents]
      simp only [show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
        ↓reduceIte, hB0, hB1, hB2, hB3, hB4, hB5, Bool.not_false, Bool.and_self]
      rw [hR1, hR3, hR4]
      simp only [Leaf.read, hResult, Spec.Value.matchesType, build, Spec.alloc, hRel1,
        show (ImpureType.object == ImpureType.object) = true from rfl, Bool.true_or, Bool.and_self,
        ↓reduceIte, ite_eq_right hOob, hTaken2]
      change (match releaseAll (build h1 (.leaf (.byteArray b'))).1 [lDst] with
        | .ok h3 => Spec.Reply.ok (.object (.heap h1.size)) h3 w
        | .error _ => Spec.Reply.refuse "unsupported ownership") = _
      rw [hRel2]
      rfl
    exact ⟨hGives, _, _, callPrimitives_of_byteArrayCopySlice hName hGives hOk⟩

/-- `byteArrayCopySliceHostIn` agrees with `callHost` unconditionally on every
`ByteArrayCopySliceTyped` declaration. -/
theorem byteArrayCopySlice_same :
    SameOn byteArrayCopySliceHostIn callHost
      (fun m t => ∃ n, t = .declaration n ∧ ByteArrayCopySliceTyped m n) := by
  rintro m entry tables n args s w prog ⟨_, eq, sig⟩ ⟨q, h, am, name, wf, _, live, _, mem, vals⟩
  cases eq
  subst n
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGives⟩ :=
    byteArrayCopySlice_args_shape sig wf
  exact callHost_byteArrayCopySlice m w wf live mem.1 vals hGives sig.1

private theorem releaseAll_append (h : Spec.Heap .bits32) (xs ys : List Spec.Location) :
    releaseAll h (xs ++ ys) = (releaseAll h xs).bind (fun h' => releaseAll h' ys) := by
  unfold releaseAll
  exact List.foldlM_append

private theorem releaseAll_ok_of_agree {ys : List Spec.Location} {hA hB k : Spec.Heap .bits32}
    (hLeavesB : Leaves hB ys)
    (hAgree : ∀ l ∈ ys, hA[l]? = hB[l]?)
    (hOkB : releaseAll hB ys = .ok k) :
    ∃ h1, releaseAll hA ys = .ok h1 := by
  induction ys generalizing hA hB with
  | nil => exact ⟨hA, rfl⟩
  | cons l ls ih =>
    obtain ⟨c, hCellB, hLeaf⟩ := hLeavesB l List.mem_cons_self
    have hCellA : hA[l]? = some c := (hAgree l List.mem_cons_self).trans hCellB
    rw [releaseAll_cons hCellB hLeaf] at hOkB
    rw [releaseAll_cons hCellA hLeaf]
    cases hDrop : drop c with
    | none => rw [hDrop] at hOkB; cases hOkB
    | some d =>
      rw [hDrop] at hOkB
      refine ih (hLeavesB.step hCellB (drop_same hDrop).1) ?_ hOkB
      intro i hi
      by_cases hEq : l = i
      · subst hEq
        have hLtA := (Array.getElem?_eq_some_iff.mp hCellA).1
        have hLtB := (Array.getElem?_eq_some_iff.mp hCellB).1
        simp [Array.getElem?_setIfInBounds, hLtA, hLtB]
      · simp only [Array.getElem?_setIfInBounds, hEq, ↓reduceIte]
        exact hAgree i (List.mem_cons_of_mem _ hi)

/-- Complete `Served callPrimitives byteArrayCopySliceHostIn ByteArrayCopySliceTyped`,
discharging the owned-`Nat` release obligation from `SharesPaid`. -/
theorem byteArrayCopySlice_served :
    Served callPrimitives byteArrayCopySliceHostIn ByteArrayCopySliceTyped where
  total {m entry tables q h s am} w prog sig wf typed live paid mem := by
    obtain ⟨p0, p1, p2, p3, p4, p5, lSrc, v1, lDst, v3, v4, exact,
      hQParams, hB0, hB1, hB2, hB3, hB4, hB5, hArgs, _, _, _, _, _⟩ :=
      byteArrayCopySlice_args_shape sig wf
    have hPriv : q.publicIO = false := by
      obtain ⟨hName, d, attr, found, ext, quiet, _, _, _⟩ := sig
      obtain ⟨_, d', found', _, _, _, publicIO, _, _, _⟩ := wf
      change m.program.findDecl? ``ByteArray.copySlice = some d at found
      rw [← hName] at found
      cases Option.some.inj (found.symm.trans found')
      rw [← publicIO, hName]
      exact prog.priv ``ByteArray.copySlice d (by rw [← hName]; exact found) attr ext quiet
    have hAdm :
        Spec.ArgType.admits h (.object (.heap lSrc)) .bytes = true ∧
        Spec.ArgType.admits h v1 .nat = true ∧
        Spec.ArgType.admits h (.object (.heap lDst)) .bytes = true ∧
        Spec.ArgType.admits h v3 .nat = true ∧
        Spec.ArgType.admits h v4 .nat = true := by
      have hT := typed
      unfold Spec.Request.typed at hT
      rw [sig.1, hPriv, hArgs] at hT
      simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes] at hT
      have hAll := hT.1.1.2
      change ([Spec.ArgType.bytes, .nat, .bytes, .nat, .nat, .any].zip
          [.object (.heap lSrc), v1, .object (.heap lDst), v3, v4, .scalar (.uint8 exact)]).all
        (fun (t, v) => t.admits h v) = true at hAll
      simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hAll
      exact ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1, hAll.2.2.2.2.1⟩
    have hNatRel : ∀ p0' p1' p2' p3' p4' p5' v0' v1' v2' v3' v4' v5',
        q.params = #[p0', p1', p2', p3', p4', p5'] →
        q.args = #[v0', v1', v2', v3', v4', v5'] →
        ∃ h1, releaseAll h (taken [p1', p3', p4'] [v1', v3', v4']) = .ok h1 := by
      intro p0' p1' p2' p3' p4' p5' v0' v1' v2' v3' v4' v5' hPs' hAs'
      have hPsEq := hQParams.symm.trans hPs'
      have hAsEq := hArgs.symm.trans hAs'
      simp only [Array.mk.injEq, List.cons.injEq, and_true] at hPsEq hAsEq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hPsEq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hAsEq
      obtain ⟨k, hk⟩ := paid
      have hTakenAll : taken q.params.toList q.args.toList =
          v1.loc?.toList ++ ([lDst] ++ (v3.loc?.toList ++ v4.loc?.toList)) := by
        rw [hQParams, hArgs]
        change taken [p0, p1, p2, p3, p4, p5]
            [.object (.heap lSrc), v1, .object (.heap lDst), v3, v4, .scalar (.uint8 exact)] = _
        have hLoc2 : (Spec.Value.object (.heap lDst) : Spec.Value .bits32).loc? = some lDst := rfl
        have hLoc5 : (Spec.Value.scalar (.uint8 exact) : Spec.Value .bits32).loc? = none := rfl
        cases h1 : v1.loc? <;> cases h3 : v3.loc? <;> cases h4 : v4.loc? <;>
          simp [taken, hB0, hB1, hB2, hB3, hB4, hB5, h1, h3, h4, hLoc2, hLoc5, Option.toList]
      have hTakenNat : taken [p1, p3, p4] [v1, v3, v4] =
          v1.loc?.toList ++ (v3.loc?.toList ++ v4.loc?.toList) := by
        cases h1 : v1.loc? <;> cases h3 : v3.loc? <;> cases h4 : v4.loc? <;>
          simp [taken, hB1, hB3, hB4, h1, h3, h4, Option.toList]
      rw [hTakenAll, releaseAll_append] at hk
      cases hA : releaseAll h v1.loc?.toList with
      | error _ => rw [hA] at hk; cases hk
      | ok hA' =>
        rw [hA] at hk
        simp only [Except.bind] at hk
        rw [hTakenNat, releaseAll_append, hA]
        simp only [Except.bind]
        have hReadNat : ∀ v, v ∈ q.args → Spec.ArgType.admits h v .nat = true →
            ∀ l, v.loc? = some l → ∃ c, h[l]? = some c ∧ ∃ n, c.object = .natural n := by
          intro v hv hAv l hl
          obtain ⟨c, hC, _⟩ := live l (.root hv hl)
          cases v with
          | object r =>
            cases r with
            | heap l' =>
              cases hl
              simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hC] at hAv
              cases hO : c.object with
              | natural n => exact ⟨c, hC, n, hO⟩
              | _ => rw [hO] at hAv; cases hAv
            | tagged _ _ => cases hl
          | _ => cases hl
        obtain ⟨cDst, hCDst, _⟩ :=
          live lDst (.root (v := .object (.heap lDst)) (by rw [hArgs]; simp) rfl)
        obtain ⟨dstBA, hObjDst⟩ : ∃ b, cDst.object = .byteArray b := by
          have hA2 := hAdm.2.2.1
          simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hCDst] at hA2
          cases hO : cDst.object with
          | byteArray b => exact ⟨b, rfl⟩
          | _ => rw [hO] at hA2; cases hA2
        have hNotDstIn : ∀ (v : Spec.Value .bits32), v ∈ q.args → Spec.ArgType.admits h v .nat = true →
            lDst ∉ v.loc?.toList := by
          intro v hv hAv hMem
          have hEq : v.loc? = some lDst := by
            cases hv' : v.loc? with
            | none => simp [hv'] at hMem
            | some x => simp [hv'] at hMem; subst hMem; rfl
          obtain ⟨c, hC, n, hO⟩ := hReadNat v hv hAv lDst hEq
          cases hCDst.symm.trans hC
          rw [hObjDst] at hO; cases hO
        have hLeaves1 : Leaves h v1.loc?.toList := by
          intro l hl
          have hEq : v1.loc? = some l := by
            cases hv' : v1.loc? with
            | none => simp [hv'] at hl
            | some x => simp [hv'] at hl; subst hl; rfl
          obtain ⟨c, hC, n, hO⟩ := hReadNat v1 (by rw [hArgs]; simp) hAdm.2.1 l hEq
          exact ⟨c, hC, by rw [hO]; rfl⟩
        have hDrop1 := releaseAll_dropped hLeaves1 hA
        have hDstAtA : hA'[lDst]? = some cDst := by
          obtain ⟨d, hAt, _, _, _, _, hKeep⟩ := hDrop1.cell lDst cDst hCDst
          rw [hKeep (.inl (hNotDstIn v1 (by rw [hArgs]; simp) hAdm.2.1))] at hAt
          exact hAt
        rw [List.singleton_append, releaseAll_cons hDstAtA (by rw [hObjDst]; rfl)] at hk
        cases hDropD : drop cDst with
        | none => rw [hDropD] at hk; cases hk
        | some dDst =>
          rw [hDropD] at hk
          have hNotDstTail : lDst ∉ v3.loc?.toList ++ v4.loc?.toList := by
            intro hm
            rcases List.mem_append.mp hm with h3 | h4
            · exact hNotDstIn v3 (by rw [hArgs]; simp) hAdm.2.2.2.1 h3
            · exact hNotDstIn v4 (by rw [hArgs]; simp) hAdm.2.2.2.2 h4
          have hLeavesTailB : Leaves (hA'.setIfInBounds lDst dDst) (v3.loc?.toList ++ v4.loc?.toList) := by
            intro l hl
            have hNe : lDst ≠ l := fun hEq => hNotDstTail (hEq ▸ hl)
            have hReadL : ∃ c, h[l]? = some c ∧ ∃ n, c.object = .natural n := by
              rcases List.mem_append.mp hl with h3 | h4
              · have hEq : v3.loc? = some l := by
                  cases hv' : v3.loc? with
                  | none => simp [hv'] at h3
                  | some x => simp [hv'] at h3; subst h3; rfl
                exact hReadNat v3 (by rw [hArgs]; simp) hAdm.2.2.2.1 l hEq
              · have hEq : v4.loc? = some l := by
                  cases hv' : v4.loc? with
                  | none => simp [hv'] at h4
                  | some x => simp [hv'] at h4; subst h4; rfl
                exact hReadNat v4 (by rw [hArgs]; simp) hAdm.2.2.2.2 l hEq
            obtain ⟨c0, hC0, n, hO0⟩ := hReadL
            obtain ⟨cA, hCA, hObjA, _, _, _, _⟩ := hDrop1.cell l c0 hC0
            refine ⟨cA, ?_, by rw [hObjA, hO0]; rfl⟩
            rw [Array.getElem?_setIfInBounds, ite_eq_right hNe]
            exact hCA
          exact releaseAll_ok_of_agree hLeavesTailB (fun l hl => by
            have hNe : lDst ≠ l := fun hEq => hNotDstTail (hEq ▸ hl)
            rw [Array.getElem?_setIfInBounds, ite_eq_right hNe]) hk
    exact (byteArrayCopySlice_total_of_admits w prog sig wf live mem.1
      (fun v0 hv0 => by rw [hArgs] at hv0; simp at hv0; subst hv0; exact hAdm.1)
      (fun v1' hv1 => by rw [hArgs] at hv1; simp at hv1; subst hv1; exact hAdm.2.1)
      (fun v2 hv2 => by rw [hArgs] at hv2; simp at hv2; subst hv2; exact hAdm.2.2.1)
      (fun v3' hv3 => by rw [hArgs] at hv3; simp at hv3; subst hv3; exact hAdm.2.2.2.1)
      (fun v4' hv4 => by rw [hArgs] at hv4; simp at hv4; subst hv4; exact hAdm.2.2.2.2)
      hNatRel).2
  related := by
    intro m entry tables q h h' s am args w v prog sig wf typed live paid mem vals ok
    have same := byteArrayCopySlice_same w prog ⟨q.name, rfl, sig⟩
      (show TypedCall m tables q.name args s from ⟨q, h, am, rfl, wf, typed, live, paid, mem, vals⟩)
    dsimp only at same
    rw [← same]
    exact callHost_related m wf live mem vals ok

/-! ## Exact equivalence of owned-`Nat` release failure (`releaseNatWords` ↔ `releaseAll`) -/

private theorem header_read_of_write_other {m m' : LinearMemory} {a other : Word32} {hdr : Header}
    (hBound : a.value + headerBytes ≤ m.size)
    (hWrite : hdr.write m a = .ok m')
    (hDisj : other.value + headerBytes ≤ a.value ∨ a.value + headerBytes ≤ other.value) :
    Header.read m' other = Header.read m other := by
  have hHB : headerBytes = 32 := rfl
  have hR : ∀ off, off + 4 ≤ headerBytes → m'.readUInt32 (other.value + off) = m.readUInt32 (other.value + off) :=
    fun off hoff => Header.readUInt32_of_write_eq_ok_other m m' a hdr (other.value + off) hBound hWrite (by omega)
  unfold Header.read; dsimp only
  simp only [hR headerKindOffset (by decide), hR headerFlagsOffset (by decide),
    hR headerRefCountOffset (by decide), hR headerAllocationBytesOffset (by decide),
    hR headerAux0Offset (by decide), hR headerAux1Offset (by decide),
    hR headerAux2Offset (by decide), hR headerAux3Offset (by decide)]

private theorem readLiveHeader_err_of_dead {s : MemoryState} {w : Word32} {hdr : Header}
    (hRead : Header.read s.memory w = .ok hdr) (hDead : hdr.live = false) :
    ∀ hdr', s.readLiveHeader w ≠ .ok hdr' := by
  intro hdr' hOk
  unfold MemoryState.readLiveHeader at hOk
  cases hCl : w.classify with
  | immediate | sentinel | invalid => rw [hCl] at hOk; cases hOk
  | heap =>
    rw [hCl] at hOk
    simp only [hRead, Bind.bind, Except.bind, hDead, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hOk

private theorem releaseOnce_err_of_dead {s : MemoryState} {w : Word32} {hdr : Header}
    (hHeap : w.classify = .heap)
    (hRead : Header.read s.memory w = .ok hdr) (hDead : hdr.live = false) :
    ∀ p, releaseOnce (s, s.released) w true ≠ .ok p := by
  intro p hOk
  have hDec : decrementReferenceOnce s w true #[] = .ok p.1 := by
    have hSt := releaseOnce_state (s, s.released) w true #[]
    rw [hOk] at hSt; simpa [Except.map] using hSt.symm
  unfold decrementReferenceOnce decrementReferenceOnceFuel at hDec
  have hDeadLive := readLiveHeader_err_of_dead hRead hDead
  rw [hHeap] at hDec
  cases hRL : s.readLiveHeader w with
  | ok h0 => exact (hDeadLive h0 hRL).elim
  | error e => simp [liftMemory, hRL, Bind.bind, Except.bind] at hDec

private theorem releaseOnce_nat_writes {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s s' : MemoryState} {r' : ReleasedBlockIndex} {am : AddrMap}
    {l : Spec.Location} {cell : Spec.HeapCell .bits32} {m : Nat} {w : Word32} {hdr : Header}
    (mem : MemRel true tables h s am)
    (hCell : h[l]? = some cell) (hLive : cell.live = true) (hObj : cell.object = .natural m)
    (hMap : am l = some w) (hRead : s.readLiveHeader w = .ok hdr)
    (hRel : releaseOnce (s, s.released) w true = .ok (s', r')) :
    s' = s ∨
    (∃ hdr', writeLiveHeader s w hdr' = .ok s' ∧
      (hdr' = hdr.forRelease ∧ cell.persistent = false ∧ cell.frozen = false ∧ cell.rc = 1 ∨
       hdr' = { hdr with refCount := UInt32.ofNat (hdr.refCount.toNat - 1) })) := by
  have hDec : decrementReferenceOnce s w true #[] = .ok s' := by
    have hSt := releaseOnce_state (s, s.released) w true #[]
    rw [hRel] at hSt; simpa [Except.map] using hSt.symm
  obtain ⟨hdr0, hRead0, _, hRcRel, hObjRel⟩ := mem.1.at_live hCell hLive hMap
  cases Except.ok.inj (hRead.symm.trans hRead0)
  simp only [ObjectRel, hObj] at hObjRel
  have hKind : hdr.kind = .natural := hObjRel.1
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s w hdr hRead
  unfold decrementReferenceOnce decrementReferenceOnceFuel at hDec
  rw [hFacts.1] at hDec
  simp only [liftMemory, hRead, Bind.bind, Except.bind] at hDec
  by_cases hProm : hdr.isPromotedTag = true
  · simp only [hProm, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hDec
    exact .inl hDec.symm
  · have hPromF : hdr.isPromotedTag = false := Bool.eq_false_iff.mpr hProm
    simp only [hPromF, Bool.false_eq_true, ↓reduceIte] at hDec
    by_cases hSkip : (hdr.persistent || hdr.isFrozen) = true
    · simp only [hSkip, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hDec
      exact .inl hDec.symm
    · have hSkipF : (hdr.persistent || hdr.isFrozen) = false := Bool.eq_false_iff.mpr hSkip
      simp only [hSkipF, Bool.false_eq_true, ↓reduceIte] at hDec
      simp only [Bool.or_eq_false_iff] at hSkipF
      obtain ⟨hPersF, hFrozF⟩ := hSkipF
      by_cases hZero : (hdr.refCount == 0) = true
      · simp only [hZero, ↓reduceIte] at hDec; cases hDec
      · have hZeroF : (hdr.refCount == 0) = false := Bool.eq_false_iff.mpr hZero
        simp only [hZeroF, Bool.false_eq_true, ↓reduceIte] at hDec
        by_cases hGt1 : 1 < hdr.refCount.toNat
        · rw [ite_eq_left hGt1] at hDec
          exact .inr ⟨_, hDec, .inr rfl⟩
        · rw [ite_eq_right hGt1] at hDec
          have hRc1 : hdr.refCount = 1 := by
            have hNe0 : hdr.refCount ≠ 0 := by intro hz; simp [hz] at hZero
            have hToNat : hdr.refCount.toNat = 1 := by
              have hPos : 0 < hdr.refCount.toNat := by
                by_contra h0
                exact hNe0 (UInt32.toNat_inj.mp (by show hdr.refCount.toNat = (0 : UInt32).toNat; simp; omega))
              omega
            exact UInt32.toNat_inj.mp hToNat
          have hCellInfo : cell.persistent = false ∧ cell.frozen = false ∧ cell.rc = 1 := by
            obtain ⟨hP, hF, hCases⟩ := hRcRel
            rcases hCases with ⟨hp, _, _⟩ | ⟨_, hf⟩ | ⟨hp, hf, _, _, hEq⟩
            · rw [hp] at hP; rw [hP] at hPersF; cases hPersF
            · rw [hf] at hF; rw [hF] at hFrozF; cases hFrozF
            · exact ⟨hp, hf, by rw [← hEq, hRc1]; rfl⟩
          have hOwnedNil : readOwnedReferences s w hdr #[] = .ok [] := by
            unfold readOwnedReferences; rw [hKind]
          rw [hOwnedNil] at hDec
          cases hW : writeLiveHeader s w hdr.forRelease with
          | error _ => rw [hW] at hDec; cases hDec
          | ok sW =>
            rw [hW] at hDec
            simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hDec
            subst hDec
            exact .inr ⟨hdr.forRelease, hW, .inl ⟨rfl, hCellInfo⟩⟩

private theorem releaseWords_one_nat_dead_if_dropped {tables : ClosureTables}
    {h h' : Spec.Heap .bits32} {s s' : MemoryState} {am : AddrMap}
    {l : Spec.Location} {cell : Spec.HeapCell .bits32} {m : Nat} {w : Word32}
    (mem : MemRel true tables h s am)
    (hCell : h[l]? = some cell) (hLive : cell.live = true) (hObj : cell.object = .natural m)
    (hMap : am l = some w)
    (hStep : releaseAll h [l] = .ok h')
    (hDead' : ∃ d, h'[l]? = some d ∧ d.live = false)
    (hRelW : releaseWords s [w] = .ok s') :
    ∃ hdr, Header.read s'.memory w = .ok hdr ∧ hdr.live = false := by
  have hNoFields : cell.object.fields = #[] := by rw [hObj]; rfl
  rw [releaseAll_cons hCell hNoFields] at hStep
  cases hD : drop cell with
  | none => rw [hD] at hStep; cases hStep
  | some d =>
    rw [hD] at hStep
    simp only [releaseAll, List.foldlM_nil] at hStep
    cases hStep
    obtain ⟨d', hAt', hDLive⟩ := hDead'
    have hLtL : l < h.size := (Array.getElem?_eq_some_iff.mp hCell).1
    rw [Array.getElem?_setIfInBounds_self, ite_eq_left hLtL] at hAt'
    cases Option.some.inj hAt'
    have hCellInfo : cell.persistent = false ∧ cell.frozen = false ∧ cell.rc = 1 := by
      unfold drop at hD
      simp only [hLive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hD
      split at hD
      · cases hD; simp [hLive] at hDLive
      · next plain =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at plain
        split at hD
        · cases hD
        · split at hD
          · cases hD; simp at hDLive
          · exact ⟨plain.1, plain.2, by omega⟩
    obtain ⟨hdr, hRead, _, hRcRel, hObjRel⟩ := mem.1.at_live hCell hLive hMap
    simp only [ObjectRel, hObj] at hObjRel
    have hKind : hdr.kind = .natural := hObjRel.1
    have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s w hdr hRead
    unfold releaseWords at hRelW
    simp only [List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind] at hRelW
    cases hRO : releaseOnce (s, s.released) w true with
    | error _ => rw [hRO] at hRelW; cases hRelW
    | ok pair =>
      obtain ⟨p1, p2⟩ := pair
      rw [hRO] at hRelW
      simp only [Except.map, pure, Except.pure, Except.ok.injEq] at hRelW
      have hSEq : s' = { p1 with released := p2 } := hRelW.symm
      have hDec : decrementReferenceOnce s w true #[] = .ok p1 := by
        have hSt := releaseOnce_state (s, s.released) w true #[]
        rw [hRO] at hSt; simpa [Except.map] using hSt.symm
      have hPersF : hdr.persistent = false := by rw [hRcRel.1, hCellInfo.1]
      have hFrozF : hdr.isFrozen = false := by rw [hRcRel.2.1, hCellInfo.2.1]
      have hRc1 : hdr.refCount = 1 := by
        rcases hRcRel.2.2 with ⟨hp, _, _⟩ | ⟨_, hf⟩ | ⟨_, _, _, _, hEq⟩
        · rw [hCellInfo.1] at hp; cases hp
        · rw [hCellInfo.2.1] at hf; cases hf
        · exact UInt32.toNat_inj.mp (by rw [hEq, hCellInfo.2.2]; rfl)
      have hPromF : hdr.isPromotedTag = false := by
        unfold Header.isPromotedTag; rw [hPersF]; simp
      unfold decrementReferenceOnce decrementReferenceOnceFuel at hDec
      rw [hFacts.1] at hDec
      simp only [liftMemory, hRead, Bind.bind, Except.bind, hPromF, hPersF, hFrozF,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, hRc1,
        show ((1 : UInt32) == 0) = false from rfl,
        show ¬ (1 < (1 : UInt32).toNat) by decide] at hDec
      have hOwnedNil : readOwnedReferences s w hdr #[] = .ok [] := by
        unfold readOwnedReferences; rw [hKind]
      rw [hOwnedNil] at hDec
      cases hW : writeLiveHeader s w hdr.forRelease with
      | error _ => rw [hW] at hDec; cases hDec
      | ok sW =>
        rw [hW] at hDec
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hDec
        have hP1Eq0 : p1 = sW := hDec.symm
        unfold writeLiveHeader at hW
        cases hHW : hdr.forRelease.write s.memory w with
        | error _ => simp [liftMemory, hHW, Bind.bind, Except.bind] at hW
        | ok memW =>
          simp only [liftMemory, hHW, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hW
          have hP1Eq : p1 = { s with memory := memW } := hP1Eq0.trans hW.symm
          have hBound : w.value + headerBytes ≤ s.memory.size := by
            have := hFacts.2.2.2.1; have := hFacts.2.2.2.2.2; omega
          have hReadBack := Header.read_of_write_eq_ok s.memory memW w hdr.forRelease hBound hHW
          refine ⟨hdr.forRelease, ?_, rfl⟩
          rw [hSEq, hP1Eq]; exact hReadBack

theorem releaseWords_nat_preserves_disjoint_header {tables : ClosureTables}
    {h : Spec.Heap .bits32} {s s' : MemoryState} {am : AddrMap}
    {l : Spec.Location} {cell : Spec.HeapCell .bits32} {m : Nat} {w other : Word32}
    (mem : MemRel true tables h s am)
    (hCell : h[l]? = some cell) (hLive : cell.live = true) (hObj : cell.object = .natural m)
    (hMap : am l = some w)
    (hDisj : other.value + headerBytes ≤ w.value ∨ w.value + headerBytes ≤ other.value)
    (hRelW : releaseWords s [w] = .ok s') :
    Header.read s'.memory other = Header.read s.memory other := by
  obtain ⟨hdr, hRead, _, _, _⟩ := mem.1.at_live hCell hLive hMap
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s w hdr hRead
  unfold releaseWords at hRelW
  simp only [List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind] at hRelW
  cases hRO : releaseOnce (s, s.released) w true with
  | error _ => rw [hRO] at hRelW; cases hRelW
  | ok pair =>
    obtain ⟨p1, p2⟩ := pair
    rw [hRO] at hRelW
    simp only [pure, Except.pure] at hRelW
    cases hRelW
    rcases releaseOnce_nat_writes mem hCell hLive hObj hMap hRead hRO with hSame | ⟨hdr', hW, _⟩
    · rw [hSame]
    · unfold writeLiveHeader at hW
      cases hHW : hdr'.write s.memory w with
      | error _ => simp [liftMemory, hHW, Bind.bind, Except.bind] at hW
      | ok memW =>
        simp only [liftMemory, hHW, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hW
        cases hW
        have hBound : w.value + headerBytes ≤ s.memory.size := by
          have := hFacts.2.2.2.1; have := hFacts.2.2.2.2.2; omega
        exact header_read_of_write_other hBound hHW hDisj

private theorem drop_of_live_memRel {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {l : Spec.Location} {cell : Spec.HeapCell .bits32}
    (mem : MemRel true tables h s am) (hCell : h[l]? = some cell) (hLive : cell.live = true) :
    ∃ d, drop cell = some d := by
  obtain ⟨_, _, _, _, _, _, hRcRel, _⟩ := mem.1.live l cell hCell hLive
  unfold drop
  simp only [hLive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨_, rfl⟩
  · next plain =>
    have hNe0 : cell.rc ≠ 0 := by
      rcases hRcRel.2.2 with ⟨hp, _, _⟩ | ⟨_, hf⟩ | ⟨_, _, pos, _, _⟩
      · simp [hp] at plain
      · simp [hf] at plain
      · omega
    rw [ite_eq_right hNe0]
    split <;> exact ⟨_, rfl⟩

private theorem releaseNatWords_split (s : MemoryState) (ws1 ws2 : List Word32) :
    releaseNatWords s (ws1 ++ ws2) =
      match releaseNatWords s ws1 with
      | .ok s1 => releaseNatWords s1 ws2
      | .error e => .error e := by
  unfold releaseNatWords
  rw [List.foldlM_append]
  cases List.foldlM releaseByteArray s ws1 with
  | error e => rfl
  | ok s1 => rfl

private theorem copySliceNatWords_append (xs ys : List Word32) :
    copySliceNatWords (xs ++ ys) = copySliceNatWords xs ++ copySliceNatWords ys := by
  unfold copySliceNatWords
  exact List.filter_append (l₁ := xs) (l₂ := ys)

private theorem natArg_word_list {am : AddrMap} {v : Spec.Value .bits32} {w : Word32}
    {h : Spec.Heap .bits32} {c : Content} {n : Nat}
    (hCont : content h v = some c) (hNat : (Leaf.read c : Option Nat) = some n)
    (hVal : SpecValueRel am (.word32 w) v) :
    (v.loc? = none ∧ copySliceNatWords [w] = []) ∨
    (∃ l cell m, v = .object (.heap l) ∧ v.loc? = some l ∧ am l = some w ∧ w.classify = .heap ∧
      h[l]? = some cell ∧ cell.live = true ∧ cell.object = .natural m ∧ copySliceNatWords [w] = [w]) := by
  cases v with
  | erased => simp [content] at hCont; subst hCont; simp [Leaf.read] at hNat
  | scalar _ => simp [content] at hCont; subst hCont; simp [Leaf.read] at hNat
  | object r =>
    cases r with
    | tagged p bp =>
      cases hVal with
      | tagged _ _ =>
        have hNotH : ((Word32.encodeImmediate p bp).classify == .heap) = false := by
          rw [Word32.classify_encodeImmediate p bp]; rfl
        left; refine ⟨rfl, ?_⟩
        unfold copySliceNatWords
        simp only [List.filter_cons, hNotH, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
    | heap l =>
      cases hVal with
      | heap _ _ hMap hHeap =>
        simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hCont
        obtain ⟨cell, hCell, hOk⟩ := hCont
        split at hOk
        · next liveLeaf =>
          have hLive : cell.live = true := (Bool.and_eq_true_iff.mp liveLeaf).1
          have hcEq := Option.some.inj hOk; subst hcEq
          cases hObj : cell.object with
          | natural m =>
            right
            refine ⟨l, cell, m, rfl, rfl, hMap, hHeap, hCell, hLive, hObj, ?_⟩
            unfold copySliceNatWords
            simp only [List.filter_cons, hHeap, List.filter_nil,
              show (ObjectWordClass.heap == ObjectWordClass.heap) = true from rfl, ↓reduceIte]
          | _ => rw [hObj] at hNat; simp [Leaf.read] at hNat
        · cases hOk

/-- If `releaseNatWords s (copySliceNatWords [w1, w3, w4]) = .ok sDec3` on three live `Nat`
arguments represented in `MemRel`, then all three sequential `Spec.release` steps succeed! -/
theorem releaseNatWords_ok_implies_releaseAll_ok {tables : ClosureTables}
    {h : Spec.Heap .bits32} {s sDec3 : MemoryState} {am : AddrMap}
    {v1 v3 v4 : Spec.Value .bits32} {c1 c3 c4 : Content} {n1 n3 n4 : Nat} {w1 w3 w4 : Word32}
    (mem : MemRel true tables h s am)
    (hC1 : content h v1 = some c1) (hN1 : (Leaf.read c1 : Option Nat) = some n1) (hV1 : SpecValueRel am (.word32 w1) v1)
    (hC3 : content h v3 = some c3) (hN3 : (Leaf.read c3 : Option Nat) = some n3) (hV3 : SpecValueRel am (.word32 w3) v3)
    (hC4 : content h v4 = some c4) (hN4 : (Leaf.read c4 : Option Nat) = some n4) (hV4 : SpecValueRel am (.word32 w4) v4)
    (hRelW : releaseNatWords s (copySliceNatWords [w1, w3, w4]) = .ok sDec3) :
    ∃ h1 h2 h3 s1 s2,
      releaseAll h v1.loc?.toList = .ok h1 ∧
      releaseNatWords s (copySliceNatWords [w1]) = .ok s1 ∧
      MemRel true tables h1 s1 am ∧
      releaseAll h1 v3.loc?.toList = .ok h2 ∧
      releaseNatWords s1 (copySliceNatWords [w3]) = .ok s2 ∧
      MemRel true tables h2 s2 am ∧
      releaseAll h2 v4.loc?.toList = .ok h3 ∧
      releaseNatWords s2 (copySliceNatWords [w4]) = .ok sDec3 ∧
      MemRel true tables h3 sDec3 am := by
  have hSplit1 : copySliceNatWords [w1, w3, w4] =
      copySliceNatWords [w1] ++ (copySliceNatWords [w3] ++ copySliceNatWords [w4]) := by
    have h1 := copySliceNatWords_append [w1] [w3, w4]
    have h2 := copySliceNatWords_append [w3] [w4]
    rw [← h2]; exact h1
  rw [hSplit1, releaseNatWords_split] at hRelW
  cases hRW1 : releaseNatWords s (copySliceNatWords [w1]) with
  | error _ => rw [hRW1] at hRelW; cases hRelW
  | ok s1 =>
    rw [hRW1] at hRelW; dsimp only at hRelW
    rw [releaseNatWords_split] at hRelW
    cases hRW2 : releaseNatWords s1 (copySliceNatWords [w3]) with
    | error _ => rw [hRW2] at hRelW; cases hRelW
    | ok s2 =>
      rw [hRW2] at hRelW; dsimp only at hRelW
      -- Helper to advance one live `Nat` step
      have stepOne : ∀ {hx : Spec.Heap .bits32} {sx sx' : MemoryState}
          {vx : Spec.Value .bits32} {wx : Word32},
          MemRel true tables hx sx am →
          ((vx.loc? = none ∧ copySliceNatWords [wx] = []) ∨
           (∃ lx cx mx, vx = .object (.heap lx) ∧ vx.loc? = some lx ∧ am lx = some wx ∧ wx.classify = .heap ∧
             hx[lx]? = some cx ∧ cx.live = true ∧ cx.object = .natural mx ∧ copySliceNatWords [wx] = [wx])) →
          releaseNatWords sx (copySliceNatWords [wx]) = .ok sx' →
          ∃ hx', releaseAll hx vx.loc?.toList = .ok hx' ∧ MemRel true tables hx' sx' am := by
        intro hx sx sx' vx wx hM hShape hRW
        rcases hShape with ⟨hNone, hNil⟩ | ⟨lx, cx, mx, _, hSome, hMap, hHeap, hCell, hLive, hObj, hSingle⟩
        · rw [hNil] at hRW
          have hEq : sx' = sx := by
            unfold releaseNatWords at hRW
            simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hRW
            exact hRW.symm
          subst hEq
          exact ⟨hx, by rw [hNone]; rfl, hM⟩
        · obtain ⟨dx, hDrop⟩ := drop_of_live_memRel hM hCell hLive
          have hNoF : cx.object.fields = #[] := by rw [hObj]; rfl
          have hRA : releaseAll hx [lx] = .ok (hx.setIfInBounds lx dx) := by
            rw [releaseAll_cons hCell hNoF, hDrop]; rfl
          have hNW : NatWords am [wx] [lx] := .cons (.heap lx wx hMap hHeap) .nil
          obtain ⟨tx, hRelT, hM', _⟩ := releaseNatWords_related hNW
            (fun i hi => by simp only [List.mem_singleton] at hi; subst hi; exact ⟨cx, mx, hCell, hObj⟩)
            hM hRA
          rw [hSingle] at hRW
          have hEq : sx' = tx := Except.ok.inj (hRW.symm.trans hRelT)
          subst hEq
          exact ⟨hx.setIfInBounds lx dx, by rw [hSome]; exact hRA, hM'⟩
      -- Step 1 (`v1`) always succeeds since `v1` is live in `h`
      have hSh1 := natArg_word_list hC1 hN1 hV1
      have hSh3 := natArg_word_list hC3 hN3 hV3
      have hSh4 := natArg_word_list hC4 hN4 hV4
      obtain ⟨h1, hRA1, hM1⟩ := stepOne mem hSh1 hRW1
      -- Helper: if `l` was live in `hx` and `l` is dead after `releaseAll hx vx.loc?.toList = .ok hx'`,
      -- then `vx = .object (.heap l)` AND `Header.read sx'.memory w = .ok hdrDead` with `hdrDead.live = false`
      have deadFromStep : ∀ {hx hx' : Spec.Heap .bits32} {sx sx' : MemoryState}
          {vx : Spec.Value .bits32} {wx : Word32} {ly : Spec.Location} {cy : Spec.HeapCell .bits32} {wy : Word32},
          MemRel true tables hx sx am →
          ((vx.loc? = none ∧ copySliceNatWords [wx] = []) ∨
           (∃ lx cx mx, vx = .object (.heap lx) ∧ vx.loc? = some lx ∧ am lx = some wx ∧ wx.classify = .heap ∧
             hx[lx]? = some cx ∧ cx.live = true ∧ cx.object = .natural mx ∧ copySliceNatWords [wx] = [wx])) →
          releaseAll hx vx.loc?.toList = .ok hx' →
          releaseNatWords sx (copySliceNatWords [wx]) = .ok sx' →
          hx[ly]? = some cy → cy.live = true → am ly = some wy →
          (∃ cy', hx'[ly]? = some cy' ∧ cy'.live = true ∧ cy'.object = cy.object) ∨
          (∃ hdrDead, Header.read sx'.memory wy = .ok hdrDead ∧ hdrDead.live = false) := by
        intro hx hx' sx sx' vx wx ly cy wy hM hShape hRA hRW hCy hLiveY hMapY
        rcases hShape with ⟨hNone, _⟩ | ⟨lx, cx, mx, _, hSome, hMapX, hHeapX, hCellX, hLiveX, hObjX, hSingle⟩
        · rw [hNone] at hRA
          simp only [Option.toList_none, releaseAll, List.foldlM_nil] at hRA
          cases hRA
          exact .inl ⟨cy, hCy, hLiveY, rfl⟩
        · rw [hSome, Option.toList_some] at hRA; rw [hSingle] at hRW
          have hNoF : cx.object.fields = #[] := by rw [hObjX]; rfl
          have hRA' := hRA
          rw [releaseAll_cons hCellX hNoF] at hRA'
          cases hD : drop cx with
          | none => rw [hD] at hRA'; cases hRA'
          | some dx =>
            rw [hD] at hRA'
            simp only [releaseAll, List.foldlM_nil] at hRA'
            cases hRA'
            by_cases hEqL : ly = lx
            · subst hEqL
              cases Option.some.inj (hCy.symm.trans hCellX)
              cases Option.some.inj (hMapY.symm.trans hMapX)
              have hLtX : ly < hx.size := (Array.getElem?_eq_some_iff.mp hCellX).1
              have hAtD : (hx.setIfInBounds ly dx)[ly]? = some dx := by
                rw [Array.getElem?_setIfInBounds_self, ite_eq_left hLtX]
              cases hDL : dx.live with
              | true =>
                have hObjEq : dx.object = cy.object := by
                  unfold drop at hD
                  simp only [hLiveX, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hD
                  split at hD
                  · cases hD; rfl
                  · split at hD
                    · cases hD
                    · split at hD
                      · cases hD; rfl
                      · cases hD; rfl
                exact .inl ⟨dx, hAtD, hDL, hObjEq⟩
              | false =>
                have hRW' : releaseWords sx [wx] = .ok sx' := by
                  simpa [releaseNatWords, releaseByteArray, releaseWords, Except.map] using hRW
                exact .inr (releaseWords_one_nat_dead_if_dropped hM hCellX hLiveX hObjX hMapX hRA ⟨dx, hAtD, hDL⟩ hRW')
            · have hAtOther : (hx.setIfInBounds lx dx)[ly]? = some cy := by
                rw [Array.getElem?_setIfInBounds_ne (Ne.symm hEqL)]; exact hCy
              exact .inl ⟨cy, hAtOther, hLiveY, rfl⟩
      -- Step 2 (`v3`) must still be live in `h1` because `hRW2` succeeded!
      have hSh3_1 : (v3.loc? = none ∧ copySliceNatWords [w3] = []) ∨
          (∃ l3 c3' m3, v3 = .object (.heap l3) ∧ v3.loc? = some l3 ∧ am l3 = some w3 ∧ w3.classify = .heap ∧
            h1[l3]? = some c3' ∧ c3'.live = true ∧ c3'.object = .natural m3 ∧ copySliceNatWords [w3] = [w3]) := by
        rcases hSh3 with hN | ⟨l3, c3, m3, hV, hS, hM, hH, hC, hL, hO, hW⟩
        · exact .inl hN
        · rcases deadFromStep mem hSh1 hRA1 hRW1 hC hL hM with ⟨c3', hAt1, hL1, hO1⟩ | ⟨hdrD, hRD, hLD⟩
          · exact .inr ⟨l3, c3', m3, hV, hS, hM, hH, hAt1, hL1, hO1.trans hO, hW⟩
          · exfalso
            rw [hW] at hRW2
            unfold releaseNatWords releaseByteArray at hRW2
            simp only [List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind] at hRW2
            cases hRO : releaseOnce (s1, s1.released) w3 true with
            | error _ => rw [hRO] at hRW2; cases hRW2
            | ok p => exact releaseOnce_err_of_dead hH hRD hLD p hRO
      obtain ⟨h2, hRA2, hM2⟩ := stepOne hM1 hSh3_1 hRW2
      -- Step 3 (`v4`) must still be live in `h2` because `hRelW` succeeded!
      have hSh4_2 : (v4.loc? = none ∧ copySliceNatWords [w4] = []) ∨
          (∃ l4 c4' m4, v4 = .object (.heap l4) ∧ v4.loc? = some l4 ∧ am l4 = some w4 ∧ w4.classify = .heap ∧
            h2[l4]? = some c4' ∧ c4'.live = true ∧ c4'.object = .natural m4 ∧ copySliceNatWords [w4] = [w4]) := by
        rcases hSh4 with hN | ⟨l4, c4, m4, hV, hS, hM, hH, hC, hL, hO, hW⟩
        · exact .inl hN
        · rcases deadFromStep mem hSh1 hRA1 hRW1 hC hL hM with ⟨c4_1, hAt1, hL1, hO1⟩ | ⟨hdrD1, hRD1, hLD1⟩
          · rcases deadFromStep hM1 hSh3_1 hRA2 hRW2 hAt1 hL1 hM with ⟨c4_2, hAt2, hL2, hO2⟩ | ⟨hdrD2, hRD2, hLD2⟩
            · exact .inr ⟨l4, c4_2, m4, hV, hS, hM, hH, hAt2, hL2, hO2.trans (hO1.trans hO), hW⟩
            · exfalso
              rw [hW] at hRelW
              unfold releaseNatWords releaseByteArray at hRelW
              simp only [List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind] at hRelW
              cases hRO : releaseOnce (s2, s2.released) w4 true with
              | error _ => rw [hRO] at hRelW; cases hRelW
              | ok p => exact releaseOnce_err_of_dead hH hRD2 hLD2 p hRO
          · -- `l4` was already freed in step 1! Show `s2` STILL has `hdrD1` at `w4`, contradicting `hRelW`!
            exfalso
            have hDeadS2 : Header.read s2.memory w4 = .ok hdrD1 := by
              rcases hSh3_1 with ⟨_, hNil3⟩ | ⟨l3, c3', m3, _, hSome3, hMap3, _, hCell3, hLive3, hObj3, hSingle3⟩
              · rw [hNil3] at hRW2
                unfold releaseNatWords at hRW2
                simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hRW2
                rw [← hRW2]; exact hRD1
              · -- `l3` is live in `h1` while `l4` was live in `h` and freed in step 1, so `l3 ≠ l4` and `w3` is disjoint from `w4`!
                have hNe34 : l3 ≠ l4 := by
                  intro hEq; subst hEq
                  -- `l3` is live in `h1`, so `s1.readLiveHeader w4` succeeds, contradicting `hRD1`/`hLD1`!
                  obtain ⟨hdrLive, hRL, _, _, _⟩ := hM1.1.at_live hCell3 hLive3 hM
                  exact readLiveHeader_err_of_dead hRD1 hLD1 hdrLive hRL
                have hDisj34 : w4.value + headerBytes ≤ w3.value ∨ w3.value + headerBytes ≤ w4.value := by
                  -- Both `l3` and `l4` were live in `h` (`l3` is live in `h1`, so `l3` was live in `h` too!)
                  rcases hSh3 with ⟨hNo3, _⟩ | ⟨l3', c3_0, _, _, hSome3', hMap3', _, hCell3_0, hLive3_0, _, _⟩
                  · rw [hNo3] at hSome3; cases hSome3
                  · cases Option.some.inj (hSome3'.symm.trans hSome3)
                    obtain ⟨hdr3_0, hR3_0, _, _, _⟩ := mem.1.at_live hCell3_0 hLive3_0 hMap3'
                    obtain ⟨hdr4_0, hR4_0, _, _, _⟩ := mem.1.at_live hC hL hM
                    have hMin3 := (MemoryState.PrefixExtension.readLiveHeader_facts s w3 hdr3_0 hR3_0).2.2.2.1
                    have hMin4 := (MemoryState.PrefixExtension.readLiveHeader_facts s w4 hdr4_0 hR4_0).2.2.2.1
                    have hD := mem.1.disjoint l3 l4 c3_0 c4 w3 w4 hdr3_0 hdr4_0
                      hNe34 hCell3_0 hLive3_0 hC hL hMap3' hM hR3_0 hR4_0
                    omega
                rw [hSingle3] at hRW2
                have hRW2' : releaseWords s1 [w3] = .ok s2 := by
                  simpa [releaseNatWords, releaseByteArray, releaseWords, Except.map] using hRW2
                exact (releaseWords_nat_preserves_disjoint_header hM1 hCell3 hLive3 hObj3 hMap3 hDisj34 hRW2').trans hRD1
            rw [hW] at hRelW
            unfold releaseNatWords releaseByteArray at hRelW
            simp only [List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind] at hRelW
            cases hRO : releaseOnce (s2, s2.released) w4 true with
            | error _ => rw [hRO] at hRelW; cases hRelW
            | ok p => exact releaseOnce_err_of_dead hH hDeadS2 hLD1 p hRO
      obtain ⟨h3, hRA3, hM3⟩ := stepOne hM2 hSh4_2 hRelW
      exact ⟨h1, h2, h3, s1, s2, hRA1, rfl, hM1, hRA2, hRW2, hM2, hRA3, hRelW, hM3⟩

end FirTalos.Linking.Joint.ByteArrayCopySlice
