import FirTalos.Binary.ArrayPushSignature
import FirTalos.Binary.JointReleased
import FirTalos.HostedEntry
import Fir.Compiler.OwnedHost

/-!
# Serving private Array.push calls in the owned table

A private request supplies a live array receiver through the checked argument
table. Its elements are words by the heap relation, and reachable by the
request. The source operation therefore succeeds. This same success selects
the consuming branch in both the source and target oracles.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayWrite

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

variable {m : Spec.Module} {entry : Name} {tables : ClosureTables}
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap}

private theorem array_of_admission {value : Spec.Value .bits32}
    (admits : Spec.ArgType.array.admits h value = true) :
    ∃ l cell xs, value = .object (.heap l) ∧ h[l]? = some cell ∧ cell.object = .array xs := by
  cases value with
  | object ref =>
    cases ref with
    | tagged tag proof =>
      simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at admits
    | heap l =>
      cases hCell : h[l]? with
      | none => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind, hCell] at admits
      | some cell =>
        cases hObj : cell.object with
        | array xs => exact ⟨l, cell, xs, rfl, hCell, hObj⟩
        | _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind, hCell, hObj] at admits
  | scalar scalar => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at admits
  | erased => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at admits

/-- No totality assumption about a different array write is needed. -/
theorem push_total
    (domain : Spec.argTypes .bits32 ``Array.push = some [.any, .array, .any])
    (w : Nat) (prog : ProgramFacts m entry)
    (sig : ArrayPushTyped m q.name)
    (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (mem : MemRel true tables h s am) :
    ∃ v h', arrayWriteMeaning q h w = .ok v h' w none := by
  have name := sig.1
  obtain ⟨d, attr, p0, p1, p2, found, ext, ordinary, sigParams, p0Ty, _,
    p1Owned, p2Ty, p2Owned, resultTy⟩ := sig.params
  obtain ⟨_, d', found', _, params, result, publicIO, mode, _, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have hResult : q.result = .object := Option.some.inj (result.symm.trans resultTy)
  have hMode : q.resultMode = .owned := by
    have checked := (FirTalos.HostedSteps.accepted_start prog.accepted).1
    rw [← mode, (Spec.checkModule_sound checked).mode found, name]
    rfl
  obtain ⟨size, each⟩ := Spec.RC.bindParams_typed bound
  rw [params, sigParams] at size each
  obtain ⟨v0, v1, v2, hArgs⟩ :
      ∃ v0 v1 v2, q.args = #[v0, v1, v2] := by
    rcases eq : q.args with ⟨ls⟩
    rw [eq] at size
    match ls, size with
    | [v0, v1, v2], _ => exact ⟨v0, v1, v2, rfl⟩
  have hParams : q.params = #[p0, p1, p2] := params.trans sigParams
  rw [hArgs] at each
  have hV0None : v0.loc? = none := by
    obtain ⟨t, _, tEq, checked⟩ := each (p0, v0) (by simp)
    have tIsErased : t = .erased := Option.some.inj (tEq.symm.trans p0Ty)
    subst t
    cases v0 with
    | scalar x => rfl
    | erased => rfl
    | object o =>
      cases o with
      | tagged n fits => rfl
      | heap l => cases checked
  have hV2Word : v2.matchesType .tobject = true := by
    obtain ⟨t, _, tEq, checked⟩ := each (p2, v2) (by simp)
    have tIsWord : t = .tobject := Option.some.inj (tEq.symm.trans p2Ty)
    subst t
    cases hWord : v2.matchesType .tobject with
    | false => simp [Spec.checkedValue, Spec.ensure, hWord] at checked
    | true => rfl
  have privateCall := publicIO.symm.trans (prog.priv _ _ found _ ext ordinary)
  have admitted : Spec.ArgType.array.admits h v1 = true := by
    rw [← name] at domain
    simp only [Spec.Request.typed, privateCall, domain, Bool.false_or,
      Bool.and_eq_true] at typed
    apply List.all_eq_true.mp typed.1.2 (Spec.ArgType.array, v1)
    rw [hArgs]
    simp
  obtain ⟨l, c, xs, rfl, cell, obj⟩ := array_of_admission admitted
  have root : Spec.Reachable h q.args l :=
    .root (v := .object (.heap l)) (by rw [hArgs]; simp) rfl
  have cLive : c.live = true := by
    obtain ⟨other, there, alive⟩ := live l root
    rw [Option.some.inj (cell.symm.trans there)]
    exact alive
  have at_ : arrayCellAt h (.object (.heap l)) = some (l, c, xs) :=
    arrayCellAt_of cell cLive obj
  obtain ⟨_, map, _, _⟩ := mem.1.live _ _ cell cLive
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, slots, _⟩ :=
    readArrayWords_of_rel mem.1 cell cLive obj map
  have eachElements := liveArrayElements live (xs := xs) (by
    intro x inside k points
    exact .field root cell cLive (by rw [obj]; exact inside) points) slots
  have hPlan :
      planWrite (sourceWriteReader h) .push (q.params.toList.zip q.args.toList) =
        some (.push (.object (.heap l)) v2 c.exclusive) := by
    rw [hParams, hArgs]
    simp [planWrite, sourceWriteReader, hV0None, hV2Word, p1Owned, p2Owned, at_]
  have hAdmits : admitsWrite q.resultMode q.result = true := by
    simp [admitsWrite, hMode, hResult]
  have hPush : writeOp q.name = some .push := by
    rw [name]
    rfl
  obtain ⟨v, h', run⟩ := execWrite_push_ok w v2 c.exclusive at_ eachElements
  unfold arrayWriteMeaning
  rw [hAdmits]
  simp only [ite_true, hPush, Option.bind_some, hPlan]
  exact ⟨v, h', run⟩

/-- A successful push owns at least the receiver. This rules out the lent
dispatch using exactly the same source execution that establishes totality. -/
theorem push_owned
    (domain : Spec.argTypes .bits32 ``Array.push = some [.any, .array, .any])
    (w : Nat) (prog : ProgramFacts m entry)
    (sig : ArrayPushTyped m q.name)
    (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (mem : MemRel true tables h s am) :
    allLent q.params q.args = false ∧
      ∃ v h', callPrimitives.meaning q h w = .ok v h' w none := by
  obtain ⟨v, h', ok⟩ := push_total domain w prog sig wf typed live mem
  obtain ⟨owned, dispatched⟩ := callPrimitives_of_push sig.1 ok
  exact ⟨owned, v, h', dispatched⟩

/-- Dispatch to the private push helper is identical on every typed call.
The witness includes the request on which the ownership test is made. -/
theorem push_same
    (domain : Spec.argTypes .bits32 ``Array.push = some [.any, .array, .any]) :
    SameOn (fun m => arrayWriteHostIn #[] m) callHost
      (fun m t => ∃ n, t = .declaration n ∧ ArrayPushTyped m n) := by
  rintro m entry tables n args s w prog ⟨_, eq, sig⟩ ⟨q, h, am, name, wf, typed, live, mem, vals⟩
  cases eq
  subst n
  exact callHost_push m w wf live mem.1 vals
    (push_owned domain w prog sig wf typed live mem).1 sig.1

/-- The host-side obligations for the private helper, including both
the success bound and the exhaustion bound from the owned host. -/
theorem push_served
    (domain : Spec.argTypes .bits32 ``Array.push = some [.any, .array, .any]) :
    Served callPrimitives (fun m => arrayWriteHostIn #[] m) ArrayPushTyped where
  total w prog sig wf typed live mem :=
    (push_owned domain w prog sig wf typed live mem).2
  related := by
    intro m entry tables q h h' s am args w v prog sig wf typed live mem vals ok
    have same := push_same domain w prog ⟨q.name, rfl, sig⟩
      (show TypedCall m tables q.name args s from ⟨q, h, am, rfl, wf, typed, live, mem, vals⟩)
    dsimp only at same
    rw [← same]
    exact callHost_related m wf live mem vals ok

end FirTalos.Linking.Joint.ArrayWrite
