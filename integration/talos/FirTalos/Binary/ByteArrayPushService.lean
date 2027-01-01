import Fir.Compiler.ByteArrayPushHost
import Fir.Compiler.OwnedHost
import Fir.Compiler.PrimitiveSignatures
import FirTalos.Binary.JointReleased
import FirTalos.HostedEntry

/-!
# Serving `ByteArray.push` in the owned table

Lean's LCNF impure declaration for `ByteArray.push` consumes its `ByteArray`
object (`object`, owned) and takes a `UInt8` scalar (`uint8`), returning an
owned `ByteArray` (`object`). The source meaning is `ownedMeaning (fn2 ByteArray.push)`
and the target host is `byteArrayPushHostIn`.

`byteArrayPush_same` is completely unconditional (from the `.object` parameter
type alone, `allLent q.params q.args = false`). `byteArrayPush_total_of_admits`
proves totality given `Spec.ArgType.admits h v0 .bytes = true`, ready to close
`Served` immediately once `Spec.argTypes` includes `ByteArray.push => some [.bytes, .any]`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ByteArrayPush

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler.PrimitiveSignatures

/-- Lean `v4.37.1` LCNF impure signature for `ByteArray.push`. -/
def byteArrayPushRow : Row :=
  ⟨``ByteArray.push, [(.object, false), (.scalar .uint8, false)], .object⟩

def ByteArrayPushOwn (n : Name) : Prop :=
  n = ``ByteArray.push

/-- Signature-only typing predicate for `ByteArray.push`. -/
def ByteArrayPushTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``ByteArray.push ∧ Declared m byteArrayPushRow

theorem byteArrayPush_args_shape {m : Spec.Module} {q : Spec.Request .bits32}
    (sig : ByteArrayPushTyped m q.name) (wf : q.wellFormed m) :
    ∃ p0 p1 l val,
      q.params = #[p0, p1] ∧ p0.borrow = false ∧ p1.borrow = false ∧
      q.args = #[.object (.heap l), .scalar (.uint8 val)] ∧
      q.result = .object ∧
      allLent q.params q.args = false := by
  obtain ⟨hName, d, _, found, _, _, _, hParamsSig, hRet⟩ := sig
  obtain ⟨_, d', found', _, params, result, _, _, _, bound⟩ := wf
  change m.program.findDecl? ``ByteArray.push = some d at found
  rw [← hName] at found
  cases Option.some.inj (found.symm.trans found')
  have hResult : q.result = .object := Option.some.inj (result.symm.trans hRet)
  obtain ⟨p0, p1, hPs, hT0, hB0, hT1, hB1⟩ :
      ∃ p0 p1, d.params = #[p0, p1] ∧
        ImpureType.ofExpr? p0.type = some .object ∧ p0.borrow = false ∧
        ImpureType.ofExpr? p1.type = some (.scalar .uint8) ∧ p1.borrow = false := by
    cases hL : d.params.toList with
    | nil => simp [Spec.RC.signature, Row.expected, byteArrayPushRow, hL] at hParamsSig
    | cons p0 tl =>
      cases tl with
      | nil => simp [Spec.RC.signature, Row.expected, byteArrayPushRow, hL] at hParamsSig
      | cons p1 tl2 =>
        cases tl2 with
        | cons _ _ => simp [Spec.RC.signature, Row.expected, byteArrayPushRow, hL] at hParamsSig
        | nil =>
          simp [Spec.RC.signature, Row.expected, byteArrayPushRow, hL] at hParamsSig
          obtain ⟨⟨hT0, hB0⟩, ⟨hT1, hB1⟩⟩ := hParamsSig
          exact ⟨p0, p1, Array.toList_inj.mp (by simpa using hL), hT0, hB0, hT1, hB1⟩
  have hQParams : q.params = #[p0, p1] := params.trans hPs
  obtain ⟨hSize, hTyped⟩ := Spec.RC.bindParams_typed bound
  rw [hQParams] at hSize hTyped
  obtain ⟨v0, v1, hArgs⟩ : ∃ v0 v1, q.args = #[v0, v1] := by
    rcases eq : q.args with ⟨ls⟩
    rw [eq] at hSize
    match ls, hSize with
    | [v0, v1], _ => exact ⟨v0, v1, rfl⟩
  have hM0 : v0.matchesType .object = true := by
    obtain ⟨t, _, ht, hOk⟩ := hTyped (p0, v0) (by simp [hArgs])
    rw [hT0] at ht; cases ht
    cases hm : v0.matchesType .object with
    | false =>
      simp [Spec.checkedValue, Spec.ensure, hm,
        show (ImpureType.object == .erased) = false by decide,
        show (ImpureType.object == .void) = false by decide] at hOk
    | true => rfl
  have hM1 : v1.matchesType (.scalar .uint8) = true := by
    obtain ⟨t, _, ht, hOk⟩ := hTyped (p1, v1) (by simp [hArgs])
    rw [hT1] at ht; cases ht
    cases hm : v1.matchesType (.scalar .uint8) with
    | false =>
      simp [Spec.checkedValue, Spec.ensure, hm,
        show (ImpureType.scalar .uint8 == .erased) = false by decide,
        show (ImpureType.scalar .uint8 == .void) = false by decide] at hOk
    | true => rfl
  obtain ⟨l, rfl⟩ : ∃ l, v0 = .object (.heap l) := by
    cases v0 with
    | object r =>
      cases r with
      | heap l => exact ⟨l, rfl⟩
      | tagged _ _ => cases hM0
    | _ => cases hM0
  obtain ⟨val, rfl⟩ : ∃ val : UInt8, v1 = .scalar (.uint8 val) := by
    cases v1 with
    | scalar sc =>
      cases sc with
      | uint8 val => exact ⟨val, rfl⟩
      | _ => cases hM1
    | object r => cases r <;> cases hM1
    | erased => cases hM1
  refine ⟨p0, p1, l, val, hQParams, hB0, hB1, hArgs, hResult, ?_⟩
  simp [allLent, hQParams, hArgs, hB0, Value.loc?]

/-- Source totality for `ByteArray.push` given `ArgType.admits h v0 .bytes = true`
(which follows from `q.typed h = true` once `Spec.argTypes` registers `ByteArray.push`). -/
theorem byteArrayPush_total_of_admits {m : Spec.Module} {entry : Name}
    {tables : ClosureTables} {h : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap}
    {q : Spec.Request .bits32} (w : Nat) (prog : ProgramFacts m entry)
    (sig : ByteArrayPushTyped m q.name) (wf : q.wellFormed m)
    (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (hAdmits : ∀ v0, q.args[0]? = some v0 → Spec.ArgType.admits h v0 .bytes = true) :
    allLent q.params q.args = false ∧
      ∃ v h', callPrimitives.meaning q h w = .ok v h' w none := by
  obtain ⟨p0, p1, l, val, hQParams, hB0, _, hArgs, hResult, hGives⟩ :=
    byteArrayPush_args_shape sig wf
  obtain ⟨hName, d, _, found, _, _, _, _, _⟩ := sig
  obtain ⟨_, d', found', _, _, _, _, mode, _, _⟩ := wf
  change m.program.findDecl? ``ByteArray.push = some d at found
  rw [← hName] at found
  cases Option.some.inj (found.symm.trans found')
  have hOwned : q.resultMode = .owned := by
    have checked := (FirTalos.HostedSteps.accepted_start prog.accepted).1
    rw [← mode, (Spec.checkModule_sound checked).mode found, hName]; rfl
  have hAdm := hAdmits (.object (.heap l)) (by rw [hArgs]; rfl)
  obtain ⟨cell, hCell, hAlive⟩ := live l (.root (v := .object (.heap l)) (by rw [hArgs]; simp) rfl)
  obtain ⟨b, hObj⟩ : ∃ b, cell.object = .byteArray b := by
    simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hCell] at hAdm
    cases hO : cell.object with
    | byteArray b => exact ⟨b, rfl⟩
    | _ => rw [hO] at hAdm; cases hAdm
  have hRead0 : content h (.object (.heap l)) = some (.leaf (.byteArray b)) := by
    simp [content, hCell, hAlive, hObj, isLeaf]
  have hRead1 : content h (.scalar (.uint8 val)) = some (.scalar (.uint8 val)) := rfl
  have hContents : contents h q.args = some [.leaf (.byteArray b), .scalar (.uint8 val)] := by
    simp [contents, hArgs, hRead0, hRead1]
  have hRun : fn2 ByteArray.push [.leaf (.byteArray b), .scalar (.uint8 val)] =
      some (.leaf (.byteArray (b.push val))) := rfl
  have hNoFields : cell.object.fields = #[] := by rw [hObj]; rfl
  obtain ⟨h', hRel⟩ := releaseAll_one rel hCell hAlive hNoFields (.leaf (.byteArray (b.push val)))
  have hTaken : taken q.params.toList q.args.toList = [l] := by
    simp [taken, hQParams, hArgs, hB0, Value.loc?]
  have hOwnedOk : ownedMeaning (fn2 ByteArray.push) q h w =
      .ok (Spec.alloc h (.byteArray (b.push val))).2 h' w none := by
    unfold ownedMeaning
    simp only [hOwned, show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
      ↓reduceIte, hContents, hRun, Option.bind_some, answerable, isLeaf,
      build, hResult, Spec.Value.matchesType, hTaken]
    change (match releaseAll (build h (.leaf (.byteArray (b.push val)))).1 [l] with
      | .ok k => Spec.Reply.ok (Spec.alloc h (.byteArray (b.push val))).2 k w
      | .error _ => Spec.Reply.refuse "unsupported ownership") = _
    rw [hRel]
  exact ⟨hGives, _, _, callPrimitives_of_byteArrayPush hName hGives hOwnedOk⟩

/-- `byteArrayPushHostIn` agrees with `callHost` unconditionally on every
`ByteArrayPushTyped` declaration. -/
theorem byteArrayPush_same :
    SameOn byteArrayPushHostIn callHost
      (fun m t => ∃ n, t = .declaration n ∧ ByteArrayPushTyped m n) := by
  rintro m entry tables n args s w prog ⟨_, eq, sig⟩ ⟨q, h, am, name, wf, _, live, _, mem, vals⟩
  cases eq
  subst n
  obtain ⟨_, _, _, _, _, _, _, _, _, hGives⟩ := byteArrayPush_args_shape sig wf
  exact callHost_byteArrayPush m w wf live mem.1 vals hGives sig.1

/-- Complete `Served callPrimitives byteArrayPushHostIn ByteArrayPushTyped`. -/
theorem byteArrayPush_served :
    Served callPrimitives byteArrayPushHostIn ByteArrayPushTyped where
  total {m entry tables q h s am} w prog sig wf typed live _ mem := by
    have hAdmits : ∀ v0, q.args[0]? = some v0 → Spec.ArgType.admits h v0 .bytes = true := by
      intro v0 hv0
      obtain ⟨_, _, l, val, _, _, _, hArgs, _, _⟩ := byteArrayPush_args_shape sig wf
      obtain ⟨hName, d, attr, found, ext, quiet, _, _, _⟩ := sig
      obtain ⟨_, d', found', _, _, _, publicIO, _, _, _⟩ := wf
      change m.program.findDecl? ``ByteArray.push = some d at found
      rw [← hName] at found
      cases Option.some.inj (found.symm.trans found')
      have hPriv : q.publicIO = false := by
        rw [← publicIO, hName]
        exact prog.priv ``ByteArray.push d (by rw [← hName]; exact found) attr ext quiet
      rw [hArgs] at hv0
      simp only [Array.getElem?_eq_getElem, List.size_toArray, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero,
        Option.some.injEq] at hv0
      subst hv0
      have hT := typed
      unfold Spec.Request.typed at hT
      rw [hName, hPriv, hArgs] at hT
      simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes] at hT
      have hAll := hT.1.1.2
      change ([Spec.ArgType.bytes, .any].zip [.object (.heap l), .scalar (.uint8 val)]).all
        (fun (t, v) => t.admits h v) = true at hAll
      simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hAll
      exact hAll.1
    exact (byteArrayPush_total_of_admits w prog sig wf live mem.1 hAdmits).2
  related := by
    intro m entry tables q h h' s am args w v prog sig wf typed live paid mem vals ok
    have same := byteArrayPush_same w prog ⟨q.name, rfl, sig⟩
      (show TypedCall m tables q.name args s from ⟨q, h, am, rfl, wf, typed, live, paid, mem, vals⟩)
    dsimp only at same
    rw [← same]
    exact callHost_related m wf live mem vals ok

end FirTalos.Linking.Joint.ByteArrayPush
