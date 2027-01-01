import Fir.Compiler.ByteArrayWriteHost
import Fir.Compiler.OwnedHost
import Fir.Compiler.PrimitiveSignatures
import FirTalos.Binary.JointReleased
import FirTalos.HostedEntry

/-!
# Serving `ByteArray.emptyWithCapacity` in the owned table

Lean's LCNF impure declaration for `ByteArray.emptyWithCapacity` borrows its
`Nat` capacity and returns an owned `ByteArray` object. The source meaning
uses `leafMeaning (fn1 ByteArray.emptyWithCapacity)` while the host preserves
the requested capacity via `byteArrayEmptyHostIn` (`emptyBytesReply`).
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ByteArrayEmpty

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler.PrimitiveSignatures

/-- Lean `v4.37.1` LCNF impure signature for `ByteArray.emptyWithCapacity`. -/
def byteArrayEmptyRow : Row :=
  ⟨``ByteArray.emptyWithCapacity, [(.tobject, true)], .object⟩

def ByteArrayEmptyOwn (n : Name) : Prop :=
  n = ``ByteArray.emptyWithCapacity

/-- Signature-only typing predicate for `ByteArray.emptyWithCapacity`. -/
def ByteArrayEmptyTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``ByteArray.emptyWithCapacity ∧ Declared m byteArrayEmptyRow

theorem byteArrayEmpty_natArg {h : Spec.Heap .bits32} {q : Spec.Request .bits32}
    {v0 : Spec.Value .bits32} (name : q.name = ``ByteArray.emptyWithCapacity)
    (priv : q.publicIO = false) (typed : q.typed h = true) (args : q.args = #[v0]) :
    Spec.ArgType.admits h v0 .nat = true := by
  unfold Spec.Request.typed at typed
  rw [name, priv, args] at typed
  simp only [Bool.false_or, Bool.and_eq_true, Spec.argTypes] at typed
  have hAll := typed.1.1.2
  change ([Spec.ArgType.nat].zip [v0]).all (fun (t, v) => t.admits h v) = true at hAll
  simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true] at hAll
  exact hAll

theorem byteArrayEmpty_reads_nat {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (admitted : Spec.ArgType.admits h v .nat = true)
    (live : ∀ l, Spec.pointsTo v l → Spec.LiveAt h l) :
    ∃ c cap, content h v = some c ∧ (Leaf.read c : Option Nat) = some cap := by
  cases v with
  | erased | scalar _ => cases admitted
  | object ref =>
    cases ref with
    | tagged n fits => exact ⟨.tagged n fits, n, rfl, rfl⟩
    | heap l =>
      obtain ⟨c, cell, alive⟩ := live l rfl
      simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, cell] at admitted
      cases obj : c.object with
      | natural n =>
        exact ⟨.leaf (.natural n), n, by simp [content, cell, alive, obj, isLeaf], rfl⟩
      | _ => rw [obj] at admitted; cases admitted

/-- Source totality for `ByteArray.emptyWithCapacity` directly from the checked
private argument contract (`Spec.argTypes`). -/
theorem byteArrayEmpty_total {m : Spec.Module} {entry : Name} {q : Spec.Request .bits32}
    {h : Spec.Heap .bits32} (w : Nat) (prog : ProgramFacts m entry)
    (sig : ByteArrayEmptyTyped m q.name) (wf : q.wellFormed m)
    (typed : q.typed h = true) (live : LiveArgs h q.args) :
    allLent q.params q.args = true ∧
      ∃ v h', callPrimitives.meaning q h w = .ok v h' w none := by
  obtain ⟨hName, d, attr, found, ext, quiet, _, hParamsSig, hRet⟩ := sig
  obtain ⟨_, d', found', _, params, result, publicIO, mode, _, bound⟩ := wf
  change m.program.findDecl? ``ByteArray.emptyWithCapacity = some d at found
  rw [← hName] at found
  cases Option.some.inj (found.symm.trans found')
  have hResult : q.result = .object := Option.some.inj (result.symm.trans hRet)
  have hOwned : q.resultMode = .owned := by
    have checked := (FirTalos.HostedSteps.accepted_start prog.accepted).1
    rw [← mode, (Spec.checkModule_sound checked).mode found, hName]; rfl
  obtain ⟨p0, hPs, hB0⟩ : ∃ p0, d.params = #[p0] ∧ p0.borrow = true := by
    cases hL : d.params.toList with
    | nil => simp [Spec.RC.signature, Row.expected, byteArrayEmptyRow, hL] at hParamsSig
    | cons p0 tl =>
      cases tl with
      | cons _ _ => simp [Spec.RC.signature, Row.expected, byteArrayEmptyRow, hL] at hParamsSig
      | nil =>
        simp [Spec.RC.signature, Row.expected, byteArrayEmptyRow, hL] at hParamsSig
        exact ⟨p0, Array.toList_inj.mp (by simpa using hL), hParamsSig.2⟩
  have hQParams : q.params = #[p0] := params.trans hPs
  have hSize := (Spec.RC.bindParams_typed bound).1
  rw [hQParams] at hSize
  obtain ⟨v0, hArgs⟩ : ∃ v0, q.args = #[v0] := by
    rcases eq : q.args with ⟨ls⟩
    rw [eq] at hSize
    match ls, hSize with
    | [v0], _ => exact ⟨v0, rfl⟩
  have hPriv : q.publicIO = false := by
    rw [← publicIO, hName]
    exact prog.priv ``ByteArray.emptyWithCapacity d (by rw [← hName]; exact found) attr ext quiet
  have hAdm := byteArrayEmpty_natArg hName hPriv typed hArgs
  obtain ⟨c0, cap, hRead0, hNat0⟩ := byteArrayEmpty_reads_nat hAdm (fun l ptr =>
    live l (.root (by rw [hArgs]; simp) ptr))
  have hLent : allLent q.params q.args = true := by
    simp [allLent, hQParams, hArgs, hB0]
  have hContents : contents h q.args = some [c0] := by
    simp [contents, hArgs, hRead0]
  have hRun : fn1 ByteArray.emptyWithCapacity [c0] = some (.leaf (.byteArray .empty)) := by
    simp only [fn1, fn1?, Option.bind_eq_bind, hNat0, Option.bind_some, Option.pure_def]
    rfl
  have hLeafOk : leafMeaning (fn1 ByteArray.emptyWithCapacity) q h w =
      .ok (Spec.alloc h (.byteArray .empty)).2 (Spec.alloc h (.byteArray .empty)).1 w none := by
    unfold leafMeaning
    simp only [hLent, hOwned, show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
      Bool.and_self, ↓reduceIte, hContents, hRun, Option.bind_some, answerable, isLeaf,
      build, hResult, Spec.Value.matchesType]
    rfl
  have ⟨_, hCall⟩ := callPrimitives_of_byteArrayEmpty hName hLeafOk
  exact ⟨hLent, _, _, hCall⟩

theorem byteArrayEmpty_same :
    SameOn byteArrayEmptyHostIn callHost
      (fun m t => ∃ n, t = .declaration n ∧ ByteArrayEmptyTyped m n) := by
  rintro m entry tables n args s w prog ⟨_, eq, sig⟩ ⟨q, h, am, name, wf, typed, live, _, mem, vals⟩
  cases eq
  subst n
  exact callHost_byteArrayEmpty m w wf live mem.1 vals
    (byteArrayEmpty_total w prog sig wf typed live).1 sig.1

theorem byteArrayEmpty_served : Served callPrimitives byteArrayEmptyHostIn ByteArrayEmptyTyped where
  total w prog sig wf typed live _ _ := (byteArrayEmpty_total w prog sig wf typed live).2
  related := by
    intro m entry tables q h h' s am args w v prog sig wf typed live paid mem vals ok
    have same := byteArrayEmpty_same w prog ⟨q.name, rfl, sig⟩
      (show TypedCall m tables q.name args s from ⟨q, h, am, rfl, wf, typed, live, paid, mem, vals⟩)
    dsimp only at same
    rw [← same]
    exact callHost_related m wf live mem vals ok

end FirTalos.Linking.Joint.ByteArrayEmpty
