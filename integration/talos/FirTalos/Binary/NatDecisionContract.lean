import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.LinkerNatDecision
import FirTalos.Binary.LinkerNumericWords
import FirTalos.Binary.ExternalImportContract
import FirTalos.Binary.ExternalLiveGuard
import FirTalos.Binary.ExternalNameSteps
import FirTalos.Binary.ExternalWarmLayout
import FirTalos.Binary.ExternalWarmRefines
import FirTalos.Binary.ExternalWarmHeadroom
import FirTalos.Binary.ExternalWordSource
import FirTalos.HostedSimpleGround

/-!
# End-to-end binary contract for `Nat`/`Int` decision primitives

Wires all six non-allocating `Nat`/`Int` decision primitives in `scalarPrimitives`
(`Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt`, `Int.decLe`) into:

1. **Source declaration properties (`NatDecisionDeclarations`):**
   Hierarchy/absence from linked function table, non-allocating `ScalarExternalNoLeaf`,
   and `ClosedSource.PrivatePureScalarCallsFrom` for all six primitives.
2. **Canonicality counterexamples (`nonCanonicalNatural_discrepancy`,
   `nonCanonicalInteger_discrepancy`, `nonCanonicalNatural_validate_traps`,
   `nonCanonicalInteger_validate_traps`):**
   Kernel-checked proof that `SpecHeap.ObjectRel` + `CanonicalFrom 0` without `Numbers`
   (which `binaryHeapRel` and `MemRel true` include) admit 2-limb non-canonical heap `Natural` (`[2^31, 0]`)
   and `Integer` (`[2^30, 0]`) representations on which `Spec` + `leafHost` return
   `true` (`1`) while `ResidentBigNumeric.validateNaturalFunction` / `validateIntegerFunction`
   trap with `"unreachable"`. See `bugs/FIR-BUG-wasm-none-spec-heap-big-numeric-canonical.md`.
3. **Transitive helper extraction (`NatDecisionCoreInstalled.of_decoded`,
   `IntDecisionCoreInstalled.of_decoded`):**
   From `compileBinaryArtifact` (`compiled_natDecision_ships`) and `Decoded`, whenever
   any `natDecisionFunction kind` or `intDecisionFunction kind` survives pruning in
   `art.linked.functions`, its exact 13-helper / 14-helper transitive closure is installed
   in `translated art.linked rows`.
4. **Joint resident linker placement & end-to-end `MeetsContract binaryModel`.**
-/

set_option autoImplicit false

namespace FirTalos.Binary.NatDecisionContract

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Linking FirTalos.Linking.NatDecision FirTalos.Linking.Headroom
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract

/-! ## 1. Source Declarations & Primitive Properties -/

/-- The six non-allocating `Nat`/`Int` decision primitive declarations. -/
def IsNatDecisionDecl (n : Name) : Prop :=
  (∃ kind : DecisionKind, n = natDecisionDecl kind) ∨
  (∃ kind : DecisionKind, n = intDecisionDecl kind)

/-- An external declaration of the name `n` is one of the six non-allocating
`Nat`/`Int` decision primitives with its exact Lean signature
`(tobject, tobject) → uint8` and borrowed object parameters. -/
def NatDecisionDeclaration (m : Spec.Module) (n : Name) : Prop :=
  ∀ d, m.program.findDecl? n = some d → ∀ attr, d.value = .extern attr →
    Spec.isPanicCore n attr = false ∧
    IsNatDecisionDecl n ∧
    d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .tobject, some .tobject] ∧
    d.params.toList.all (·.borrow) = true ∧
    ImpureType.ofExpr? d.type = some (.scalar .uint8)

/-- Static declaration evidence for a module whose external declarations are all
among the six decision primitives. -/
def NatDecisionDeclarations (m : Spec.Module) : Prop :=
  ∀ n, NatDecisionDeclaration m n

theorem IsNatDecisionDecl.not_flat {n : Name} (h : IsNatDecisionDecl n) :
    ¬ ExternalNames.Flat n := by
  rintro ⟨s, rfl⟩
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩ <;> cases k <;> cases hk

theorem IsNatDecisionDecl.noLeaf {n : Name} (h : IsNatDecisionDecl n) :
    ∀ args c, scalarTable n args = some c → ∀ o, c ≠ .leaf o := by
  intro args c hTab o
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hLT : leafTable (natDecisionDecl k) = natTable (natDecisionDecl k) := by
      cases k <;> rfl
    simp only [scalarTable, hLT, Option.bind_eq_bind] at hTab
    cases k <;>
      (simp only [natDecisionDecl, natTable, fn2, fn2?, Option.bind_some] at hTab
       rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hTab
       cases hA : Leaf.read (α := Nat) a <;> simp [hA] at hTab
       cases hB : Leaf.read (α := Nat) b <;> simp [hB] at hTab
       rw [← hTab]; intro hEq; cases hEq)
  · have hLT : leafTable (intDecisionDecl k) = intTable (intDecisionDecl k) := by
      cases k <;> rfl
    simp only [scalarTable, hLT, Option.bind_eq_bind] at hTab
    cases k <;>
      (simp only [intDecisionDecl, intTable, fn2, fn2?, Option.bind_some] at hTab
       rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hTab
       cases hA : Leaf.read (α := Int) a <;> simp [hA] at hTab
       cases hB : Leaf.read (α := Int) b <;> simp [hB] at hTab
       rw [← hTab]; intro hEq; cases hEq)

theorem IsNatDecisionDecl.owned {n : Name} (h : IsNatDecisionDecl n) :
    Spec.resultModeFor n = .owned := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> cases k <;> rfl

theorem NatDecisionDeclarations.absent {mod : Spec.Module} {entries : Array Name}
    {art : BinaryArtifact} (typed : NatDecisionDeclarations mod)
    (compiled : compileBinaryArtifact mod.program entries = .ok art) :
    ∀ n, ExternalDecl mod n → ∀ f ∈ art.linked.functions, f.name ≠ n := by
  rintro n ⟨d, found, attr, ext⟩
  obtain ⟨_, hDec, _, _, _⟩ := typed n d found attr ext
  exact ExternalNames.hierarchical_absent (m := mod) compiled
    (ExternalNames.closed_steps _ _) found ext hDec.not_flat

theorem NatDecisionDeclarations.noLeaf {mod : Spec.Module}
    (typed : NatDecisionDeclarations mod) :
    ScalarExternalNoLeaf (ExternalDecl mod) := by
  rintro n ⟨d, found, attr, ext⟩
  exact (typed n d found attr ext).2.1.noLeaf

theorem NatDecisionDeclarations.moduleNoLeaf {mod : Spec.Module}
    (typed : NatDecisionDeclarations mod) :
    ModuleScalarNoLeaf mod := by
  intro req wf
  obtain ⟨_, d, found, ext, _⟩ := wf
  exact typed.noLeaf req.name ⟨d, found, _, ext⟩

theorem NatDecisionDeclarations.noPanic {mod : Spec.Module}
    (typed : NatDecisionDeclarations mod) :
    ¬ ExternalDecl mod ResidentPanicReport.panicFunction.name := by
  rintro ⟨d, found, attr, ext⟩
  have hOrd := (typed _ d found attr ext).1
  change Spec.isPanicCore `panicCore attr = false at hOrd
  contradiction

private theorem allLent_of_all_borrow {ps : Array Spec.Param} {xs : Array (Spec.Value .bits32)}
    (hBorrow : ps.toList.all (·.borrow) = true) :
    allLent ps xs = true := by
  unfold allLent
  apply List.all_eq_true.mpr
  intro pair hMem
  have hP := (List.of_mem_zip hMem).1
  have hB := List.all_eq_true.mp hBorrow pair.1 hP
  simp [hB]

private theorem content_of_admits_nat {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (hAdmit : Spec.ArgType.nat.admits h v = true)
    (hLive : ∀ l, Spec.pointsTo v l → Spec.LiveAt h l) :
    ∃ c x, content h v = some c ∧ Leaf.read (α := Nat) c = some x := by
  cases v with
  | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdmit
  | object ref =>
    cases ref with
    | tagged n hBnd =>
      exact ⟨.tagged n hBnd, n, rfl, rfl⟩
    | heap l =>
      obtain ⟨cell, hAt, hCellLive⟩ := hLive l rfl
      simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hAt] at hAdmit
      cases hObj : cell.object <;> simp [hObj] at hAdmit
      rename_i n
      exact ⟨.leaf (.natural n), n, by simp [content, isLeaf, hAt, hCellLive, hObj], rfl⟩

private theorem content_of_admits_int {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (hAdmit : Spec.ArgType.int.admits h v = true)
    (hLive : ∀ l, Spec.pointsTo v l → Spec.LiveAt h l) :
    ∃ c x, content h v = some c ∧ Leaf.read (α := Int) c = some x := by
  cases v with
  | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdmit
  | object ref =>
    cases ref with
    | tagged n hBnd =>
      exact ⟨.tagged n hBnd, WordSize.bits32.decodeSmallIntPayload n, rfl, rfl⟩
    | heap l =>
      obtain ⟨cell, hAt, hCellLive⟩ := hLive l rfl
      simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hAt] at hAdmit
      cases hObj : cell.object <;> simp [hObj] at hAdmit
      rename_i i
      exact ⟨.leaf (.integer i), i, by simp [content, isLeaf, hAt, hCellLive, hObj], rfl⟩

private theorem array_to_two {α : Type} {xs : Array α} (h : xs.size = 2) :
    ∃ v0 v1, xs = #[v0, v1] := by
  cases xs with
  | mk l =>
    cases l with
    | nil => simp at h
    | cons v0 rest =>
      cases rest with
      | nil => simp at h
      | cons v1 rest2 =>
        cases rest2 with
        | nil => exact ⟨v0, v1, rfl⟩
        | cons _ _ => simp at h

/-- Any well-formed, typed, live private `Nat`/`Int` decision request succeeds
in `scalarPrimitives.meaning` with a boolean `uint8` scalar and unchanged heap/world. -/
theorem natDecision_reply_of_typed {mod : Spec.Module} {entry : Name}
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {w : Nat}
    (typed : NatDecisionDeclaration mod q.name) (accepted : Accepted mod entry)
    (wf : q.wellFormed mod) (hPriv : q.publicIO = false)
    (hTyped : q.typed h = true) (hLive : LiveArgs h q.args) :
    ∃ b : Bool,
      scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 (if b then 1 else 0))) h w none := by
  obtain ⟨_, d, found, ext, paramsEq, resultEq, pubEq, modeEq, env, bound⟩ := wf
  obtain ⟨_, hDec, hParamTypes, hBorrow, hRet⟩ := typed d found q.attr ext
  have hOwned : q.resultMode = .owned :=
    modeEq.symm.trans (((Spec.checkModule_sound (accepted_start accepted).1).mode found).trans
      hDec.owned)
  have hResEq : q.result = .scalar .uint8 := Option.some.inj (resultEq.symm.trans hRet)
  have hLent : allLent q.params q.args = true := by
    rw [paramsEq]; exact allLent_of_all_borrow hBorrow
  have hParamLen : q.params.size = 2 := by
    have hL := congrArg List.length hParamTypes
    rw [← paramsEq] at hL
    simpa using hL
  have hArgsSize : q.args.size = 2 := by
    calc q.args.size = q.params.size := (Spec.RC.bindParams_typed bound).1.symm
    _ = 2 := hParamLen
  obtain ⟨v0, v1, hArgsArr⟩ := array_to_two hArgsSize
  have hLive0 : ∀ l, Spec.pointsTo v0 l → Spec.LiveAt h l := fun l pt =>
    hLive l (.root (by simp [hArgsArr]) pt)
  have hLive1 : ∀ l, Spec.pointsTo v1 l → Spec.LiveAt h l := fun l pt =>
    hLive l (.root (by simp [hArgsArr]) pt)
  have hModeOk : (Spec.ResultMode.owned == Spec.ResultMode.owned) = true := rfl
  have hResOk : (ImpureType.scalar .uint8 == ImpureType.scalar .uint8) = true := rfl
  rcases hDec with ⟨k, hName⟩ | ⟨k, hName⟩
  · have hArgTypes : Spec.argTypes .bits32 q.name = some [.nat, .nat] := by
      rw [hName]; cases k <;> rfl
    have hProved : Spec.provedIndex q.name = false := by
      rw [hName]; cases k <;> rfl
    simp only [Spec.Request.typed, hPriv, hArgTypes, hProved, hArgsArr,
      Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
      List.toList_toArray, List.zip_cons_cons, List.zip_nil_right,
      List.all_cons, List.all_nil] at hTyped
    have hA0 : Spec.ArgType.nat.admits h v0 = true := hTyped.2.1
    have hA1 : Spec.ArgType.nat.admits h v1 = true := hTyped.2.2
    obtain ⟨c0, x, hRC0, hLR0⟩ := content_of_admits_nat hA0 hLive0
    obtain ⟨c1, y, hRC1, hLR1⟩ := content_of_admits_nat hA1 hLive1
    have hGot : contents h q.args = some [c0, c1] := by
      simp [contents, hArgsArr, hRC0, hRC1]
    have hTab : leafTable q.name = some (fn2 (fun a b : Nat => natDecisionBool k a b)) := by
      rw [hName]; cases k <;> rfl
    refine ⟨natDecisionBool k x y, ?_⟩
    change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
    rw [hTab]
    simp [leafMeaning, hLent, hOwned, hGot, fn2, fn2?, hLR0, hLR1, hResEq,
      answerable, build, Spec.Value.matchesType, Spec.ScalarValue.type, hModeOk, Leaf.give]
    rfl
  · have hArgTypes : Spec.argTypes .bits32 q.name = some [.int, .int] := by
      rw [hName]; cases k <;> rfl
    have hProved : Spec.provedIndex q.name = false := by
      rw [hName]; cases k <;> rfl
    simp only [Spec.Request.typed, hPriv, hArgTypes, hProved, hArgsArr,
      Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
      List.toList_toArray, List.zip_cons_cons, List.zip_nil_right,
      List.all_cons, List.all_nil] at hTyped
    have hA0 : Spec.ArgType.int.admits h v0 = true := hTyped.2.1
    have hA1 : Spec.ArgType.int.admits h v1 = true := hTyped.2.2
    obtain ⟨c0, x, hRC0, hLR0⟩ := content_of_admits_int hA0 hLive0
    obtain ⟨c1, y, hRC1, hLR1⟩ := content_of_admits_int hA1 hLive1
    have hGot : contents h q.args = some [c0, c1] := by
      simp [contents, hArgsArr, hRC0, hRC1]
    have hTab : leafTable q.name = some (fn2 (fun a b : Int => intDecisionBool k a b)) := by
      rw [hName]; cases k <;> rfl
    refine ⟨intDecisionBool k x y, ?_⟩
    change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
    rw [hTab]
    simp [leafMeaning, hLent, hOwned, hGot, fn2, fn2?, hLR0, hLR1, hResEq,
      answerable, build, Spec.Value.matchesType, Spec.ScalarValue.type, hModeOk, Leaf.give]
    rfl

section PrivateCalls

open private NoFail noFail_need noFail_ensure noFail_checkedValue noFail_arrayMapM
  from FirTalos.HostedBalancedRC
open private noFail_bindParams from FirTalos.HostedResetReuseExec
open private noFail_observe from FirTalos.HostedGeneralExternalCall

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

private theorem foldl_roots_add_mem (ps : List (Spec.Param × Spec.Value .bits32)) :
    ∀ (r : Spec.Roots) (l : Spec.Location),
      (l ∈ r.owned ++ r.borrowed ∨ ∃ p ∈ ps, Spec.pointsTo p.2 l) →
      let res := ps.foldl (fun acc (p, v) => acc.add v p.borrow) r
      l ∈ res.owned ++ res.borrowed := by
  induction ps with
  | nil =>
    rintro r l (h | ⟨_, h, _⟩)
    · exact h
    · cases h
  | cons pair rest ih =>
    intro r l h
    refine ih _ l ?_
    rcases h with old | ⟨p', hMem, hPt⟩
    · refine .inl ?_
      obtain ⟨p, v⟩ := pair
      simp only [Spec.Roots.add]
      cases v.loc? with
      | none => exact old
      | some k =>
        rcases List.mem_append.mp old with hO | hB <;> cases p.borrow <;> simp_all
    · rcases List.mem_cons.mp hMem with rfl | hTail
      · exact .inl (Spec.Roots.add_live hPt)
      · exact .inr ⟨p', hTail, hPt⟩

open private bind_eq bindList from Fir.LeanIR.Spec.OwnershipParams

private theorem bindParams_lookup_mem_args {ps : Array Spec.Param} {args : Array (Spec.Value .bits32)}
    {env : Spec.Env .bits32} (bound : Spec.bindParams [] ps args = .ok env) :
    ∀ x v, env.lookup x = some v → v ∈ args ∨ v = .erased := by
  have hLenEq : ps.size = args.size := by
    by_cases h : ps.size = args.size
    · exact h
    · simp [Spec.bindParams, Spec.ensure, h, Bind.bind, Except.bind] at bound
  have hStep : ∀ (params : List Spec.Param) (vs : List (Spec.Value .bits32))
      (acc out : Spec.Env .bits32),
      params.length = vs.length →
      (∀ v ∈ vs, v ∈ args) →
      (∀ x v, acc.lookup x = some v → v ∈ args ∨ v = .erased) →
      bindList acc params vs = .ok out →
      ∀ x v, out.lookup x = some v → v ∈ args ∨ v = .erased := by
    intro params
    induction params with
    | nil =>
      intro vs acc out hLen _ hAcc hB
      cases vs with
      | nil => cases hB; exact hAcc
      | cons _ _ => simp at hLen
    | cons p rest ih =>
      intro vs acc out hLen hSub hAcc hB
      cases vs with
      | nil => simp at hLen
      | cons v0 vrest =>
        simp only [bindList, Bind.bind, Except.bind] at hB
        cases hNeed : Spec.need (ImpureType.ofExpr? p.type) with
        | error e => rw [hNeed] at hB; cases hB
        | ok ty =>
          rw [hNeed] at hB; dsimp only at hB
          cases hChk : Spec.checkedValue v0 ty with
          | error e => rw [hChk] at hB; cases hB
          | ok v1 =>
            have hv1 : v1 ∈ args ∨ v1 = .erased := by
              unfold Spec.checkedValue at hChk
              split at hChk
              · simp only [Spec.ensure, Bind.bind, Except.bind, Pure.pure, Except.pure] at hChk
                split at hChk <;> cases hChk; exact .inr rfl
              · simp only [Spec.ensure, Bind.bind, Except.bind, Pure.pure, Except.pure] at hChk
                split at hChk <;> cases hChk; exact .inl (hSub v0 (by simp))
            rw [hChk] at hB; dsimp only at hB
            exact ih vrest ((p.fvarId, v1) :: acc) out (Nat.succ.inj hLen)
              (fun v hv => hSub v (by simp [hv]))
              (fun x v hL => by
                simp only [List.lookup] at hL
                split at hL
                · cases hL; exact hv1
                · exact hAcc x v hL) hB
  rw [bind_eq [] hLenEq] at bound
  exact hStep ps.toList args.toList [] env (by simpa using hLenEq)
    (fun v hv => Array.mem_toList_iff.mp hv) (fun _ _ h => by cases h) bound

/-- Every private `Nat`/`Int` decision call along an accepted execution either
stops with `.error .invalid` (when `q.typed` is false) or returns a scalar
`uint8` quietly (leaving heap, world, public trace, and caller frames unchanged). -/
theorem NatDecisionDeclarations.privateScalarCalls {mod : Spec.Module} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {input : SourceInput}
    (typed : NatDecisionDeclarations mod) (accepted : Accepted mod entry)
    (priv : PrivateScalarImports mod) (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (hArgs : Spec.EntryArgs mod entry input.args input.base)
    (hOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base) :
    ClosedSource.PrivatePureScalarCallsFrom mod (Spec.stickyRcPolicy .bits32) src entry input := by
  obtain ⟨_, _, _, preserved, _⟩ :=
    Spec.wide_preservation accepted.1 hArgs hOwned admissible (Spec.stickyRcPolicy .bits32)
  intro n st hAt f args hCall d attr found ext hPriv
  unfold Spec.invoke
  rw [found]
  have get (k : Spec.Decl → Spec.Exec (Spec.State .bits32)) :
      (Spec.need (some d) >>= k) = k d := rfl
  rw [get]
  refine proceed noFail_bindParams ?_
  intro env bound
  refine proceed (noFail_need _) ?_
  intro result typeAt
  have hModWF := Spec.checkModule_sound (accepted_start accepted).1
  have hMem : d ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have hNameEq : d.name = f := by
    simpa [Program.findDecl?] using Array.find?_some found
  have hValid := hModWF.metadata d hMem
  have hParamTypes := (typed f d found attr ext).2.2.1
  have hParamLen : d.params.size = 2 := by
    have hL := congrArg List.length hParamTypes
    simpa using hL
  have hNonEmpty : d.params.isEmpty = false := by
    simp [Array.isEmpty, hParamLen]
  have hRegular : (mod.metaOf f).initClass = .regular := by
    have hInitSig : Spec.initSignature d = false := by
      unfold Spec.initSignature
      simp [hParamLen]
    simp only [Spec.Module.validDecl, hNameEq, hNonEmpty, hInitSig, Bool.false_and] at hValid
    cases hc : (mod.metaOf f).initClass with
    | regular => rfl
    | simpleGround | closedLazy | initEffect | moduleInit => simp [hc] at hValid
    | ioInit =>
      simp only [hc, pure, Id.run, bne_iff_ne] at hValid
      split_ifs at hValid <;> try cases hValid
      cases hInit : (mod.metaOf f).initializer? with
      | none => simp [hInit] at hValid
      | some nm =>
        cases hFind : mod.program.findDecl? nm <;> simp [hInit, hFind] at hValid
  simp only [hRegular, ext]
  refine proceed (noFail_ensure _ _) ?_
  intro _ _
  refine proceed (noFail_arrayMapM (fun _ => noFail_need _) _) ?_
  intro xs canon
  let q : Spec.Request .bits32 :=
    ⟨f, d.params, result, xs, (mod.metaOf f).publicIO, attr, (mod.metaOf f).resultMode⟩
  have hDisp : Spec.Dispatched mod f args q :=
    ⟨rfl, d, found, ext, rfl, Spec.need_ok typeAt, rfl, rfl, env, bound, canon⟩
  have hOrd : Spec.isPanicCore q.name q.attr = false := (typed f d found attr ext).1
  have wf := dispatched_wellFormed_of_accepted accepted hDisp hOrd
  cases hQT : q.typed st.rt.heap with
  | false =>
    rw [Spec.external_untyped hQT]
    exact .inl rfl
  | true =>
    have hOwnSt := (preserved.owned n st hAt).heap
    have hArgsSize : args.size = d.params.size := (Spec.RC.bindParams_typed bound).1.symm
    have hXsMem : ∀ v ∈ xs, v ∈ args ∨ v = .erased := by
      intro v hv
      have hList : d.params.toList.mapM (fun p => Spec.need (env.lookup p.fvarId)) = .ok xs.toList := by
        rw [Array.mapM_eq_mapM_toList] at canon
        cases hM : d.params.toList.mapM (fun p => Spec.need (env.lookup p.fvarId)) with
        | error e => rw [hM] at canon; cases canon
        | ok ys => rw [hM] at canon; cases canon; rfl
      have hEx : ∀ (ps : List Spec.Param) (ys : List (Spec.Value .bits32)),
          ps.mapM (fun p => Spec.need (env.lookup p.fvarId)) = .ok ys →
          ∀ w ∈ ys, ∃ p ∈ ps, env.lookup p.fvarId = some w := by
        intro ps
        induction ps with
        | nil => intro ys hM w hw; cases hM; cases hw
        | cons p ps ih =>
          intro ys hM w hw
          rw [List.mapM_cons] at hM
          obtain ⟨y, hy, hM⟩ := Linker.bind_ok hM
          obtain ⟨zs, hzs, hM⟩ := Linker.bind_ok hM
          cases hM
          rcases List.mem_cons.mp hw with rfl | hTail
          · exact ⟨p, List.mem_cons_self .., Spec.need_ok hy⟩
          · obtain ⟨p', hp', hL⟩ := ih zs hzs w hTail
            exact ⟨p', List.mem_cons_of_mem _ hp', hL⟩
      obtain ⟨p, _, hL⟩ := hEx d.params.toList xs.toList hList v (Array.mem_toList_iff.mpr hv)
      exact bindParams_lookup_mem_args bound p.fvarId v hL
    have hLeafObj : ∀ v ∈ xs, ∀ l c, Spec.pointsTo v l → st.rt.heap[l]? = some c →
        c.object.fields = #[] := by
      have hDec := (typed f d found attr ext).2.1
      have hXsSz : xs.size = 2 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, hBP⟩ := wf
        have hS := (Spec.RC.bindParams_typed hBP).1
        rw [hParamLen] at hS
        exact hS.symm
      obtain ⟨v0, v1, hXsArr⟩ := array_to_two hXsSz
      intro v hv l c hPt hAtC
      have hV : v = v0 ∨ v = v1 := by simpa [hXsArr] using hv
      cases v with
      | erased | scalar _ => simp [Spec.pointsTo, Spec.Value.loc?] at hPt
      | object ref =>
        cases ref with
        | tagged _ _ => simp [Spec.pointsTo, Spec.Value.loc?] at hPt
        | heap l' =>
          have rflL : l' = l := Option.some.inj hPt
          subst rflL
          rcases hDec with ⟨k, hName⟩ | ⟨k, hName⟩
          · have hAT : Spec.argTypes .bits32 q.name = some [.nat, .nat] := by
              change Spec.argTypes .bits32 f = _; rw [hName]; cases k <;> rfl
            have hPr : Spec.provedIndex q.name = false := by
              change Spec.provedIndex f = _; rw [hName]; cases k <;> rfl
            have hQT' := hQT
            simp only [Spec.Request.typed, q, hPriv, hAT, hPr, hXsArr,
              Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
              List.toList_toArray, List.zip_cons_cons, List.zip_nil_right,
              List.all_cons, List.all_nil] at hQT'
            have hAdm : Spec.ArgType.nat.admits st.rt.heap (.object (.heap l')) = true := by
              rcases hV with hEq | hEq
              · rw [hEq]; exact hQT'.2.1
              · rw [hEq]; exact hQT'.2.2
            simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hAtC] at hAdm
            cases hObj : c.object <;> simp [hObj] at hAdm
            simp [Spec.HeapObject.fields]
          · have hAT : Spec.argTypes .bits32 q.name = some [.int, .int] := by
              change Spec.argTypes .bits32 f = _; rw [hName]; cases k <;> rfl
            have hPr : Spec.provedIndex q.name = false := by
              change Spec.provedIndex f = _; rw [hName]; cases k <;> rfl
            have hQT' := hQT
            simp only [Spec.Request.typed, q, hPriv, hAT, hPr, hXsArr,
              Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
              List.toList_toArray, List.zip_cons_cons, List.zip_nil_right,
              List.all_cons, List.all_nil] at hQT'
            have hAdm : Spec.ArgType.int.admits st.rt.heap (.object (.heap l')) = true := by
              rcases hV with hEq | hEq
              · rw [hEq]; exact hQT'.2.1
              · rw [hEq]; exact hQT'.2.2
            simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hAtC] at hAdm
            cases hObj : c.object <;> simp [hObj] at hAdm
            simp [Spec.HeapObject.fields]
    have hReachRoot : ∀ l, Spec.Reachable st.rt.heap q.args l →
        ∃ v ∈ xs, Spec.pointsTo v l := by
      intro l hReach
      induction hReach with
      | @root v l hv hPt => exact ⟨v, hv, hPt⟩
      | @field l c v k _ hAtC _ hvF _ ih =>
        obtain ⟨u, hu, hPtU⟩ := ih
        have hEmpty := hLeafObj u hu l c hPtU hAtC
        rw [hEmpty] at hvF
        simp at hvF
    have hLive : LiveArgs st.rt.heap q.args := by
      intro l hReach
      obtain ⟨v, hv, hPt⟩ := hReachRoot l hReach
      have hvArgs : v ∈ args := by
        rcases hXsMem v hv with hIn | rfl
        · exact hIn
        · simp [Spec.pointsTo, Spec.Value.loc?] at hPt
      refine hOwnSt.rootsLive l ?_
      simp only [Spec.State.roots, hCall, Spec.Roots.arguments, found]
      rw [← Array.foldl_toList, Array.toList_zip]
      refine foldl_roots_add_mem _ _ l (.inr ?_)
      obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hvArgs
      refine ⟨(d.params[i]'(by omega), args[i]), ?_, hPt⟩
      rw [← Array.toList_zip, Array.mem_toList_iff]
      exact Array.mem_of_getElem (i := i) (h := by simp only [Array.size_zip]; omega) (by simp)
    obtain ⟨b, hReply⟩ := natDecision_reply_of_typed (typed _) accepted wf hPriv hQT hLive
    have hSrc : src q st.rt.heap st.rt.world =
        .ok (.scalar (.uint8 (if b then 1 else 0))) st.rt.heap st.rt.world none :=
      (agrees q st.rt.heap st.rt.world wf hPriv).trans hReply
    have hRetTy : q.result = .scalar .uint8 := by
      have hR := (typed f d found attr ext).2.2.2.2
      exact Option.some.inj ((Spec.need_ok typeAt).symm.trans hR)
    have hChkOk : Spec.checkedValue (.scalar (.uint8 (if b then 1 else 0)) : Spec.Value .bits32) q.result =
        .ok (.scalar (.uint8 (if b then 1 else 0))) := by
      rw [hRetTy]; rfl
    have hEnsSz : Spec.ensure .fir (decide (st.rt.heap.size ≤ st.rt.heap.size)) = .ok () := by
      simp [Spec.ensure]
    have hEnsW : Spec.ensure .fir (st.rt.world == st.rt.world) = .ok () := by
      simp [Spec.ensure]
    have hObsRes : Spec.observe st.rt.heap (.scalar (.uint8 (if b then 1 else 0))) =
        .ok (.scalar (.uint8 (if b then 1 else 0))) := by
      simp [Spec.observe, Spec.observeAt]
    rw [Spec.external_ask hQT]
    unfold Spec.ask
    rw [ite_eq_right (by simp [hOrd]), hSrc]
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hChkOk, hEnsSz,
      show (!q.publicIO) = true by simp [q, hPriv], ↓reduceIte, hEnsW]
    cases hObs : q.args.mapM (Spec.observe st.rt.heap) with
    | error e =>
      cases e with
      | invalid => exact .inl rfl
      | failure err => exact (noFail_arrayMapM (noFail_observe _) _ err hObs).elim
    | ok obsArgs =>
      simp only [hObsRes]
      refine .inr ⟨_, rfl, ⟨_, _, rfl⟩, rfl, ?_, rfl⟩
      unfold Spec.publicTrace
      rw [Array.filter_push]
      have hNP : Spec.isPublic mod
          (Spec.Event.mk q.name obsArgs
            (.scalar (.uint8 (if b then 1 else 0))) st.rt.world none) = false := by
        simp [Spec.isPublic, q, hPriv, found, ext, hOrd]
      rw [hNP]; rfl

end PrivateCalls

/-! ## 2. Canonicality Discrepancy & Counterexamples (`SpecHeap.ObjectRel` vs `ResidentBigNumeric`) -/

/-- Canonical resident-validator admission for every live heap `Natural` and
`Integer` cell in `h` mapped into `s` by `am`. `SpecHeap.ObjectRel` and
`CanonicalFrom 0` do NOT enforce canonical limb counts (trailing-zero limbs),
exact `Natural` allocation extents, or zero `Natural` reserved fields `aux2`/`aux3`,
whereas `ResidentBigNumeric.validateNaturalFunction` / `validateIntegerFunction`
trap with `"unreachable"` on any violation. -/
def CanonicalBigNumericHeap (h : Spec.Heap .bits32) (s : MemoryState) (am : AddrMap) : Prop :=
  ∀ (l : Spec.Location) (c : Spec.HeapCell .bits32) (addr : Word32),
    h[l]? = some c → c.live = true → am l = some addr →
    (∀ n, c.object = .natural n → ∃ hdr, NaturalValidatorAdmission s addr n hdr) ∧
    (∀ i, c.object = .integer i → ∃ hdr, IntegerValidatorAdmission s addr i hdr)

/-- Per-call canonical admission for any heap `Natural`/`Integer` arguments. -/
def CanonicalBigNumericArgs (h : Spec.Heap .bits32) (s : MemoryState) (am : AddrMap)
    (args : Array (Spec.Value .bits32)) : Prop :=
  ∀ v ∈ args, ∀ l c addr, v = .object (.heap l) →
    h[l]? = some c → c.live = true → am l = some addr →
    (∀ n, c.object = .natural n → ∃ hdr, NaturalValidatorAdmission s addr n hdr) ∧
    (∀ i, c.object = .integer i → ∃ hdr, IntegerValidatorAdmission s addr i hdr)

theorem CanonicalBigNumericHeap.args {h : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap}
    (hCanon : CanonicalBigNumericHeap h s am) (args : Array (Spec.Value .bits32)) :
    CanonicalBigNumericArgs h s am args :=
  fun _ _ l c addr _ hAt hLive hMap => hCanon l c addr hAt hLive hMap

section Counterexamples

private def addrBase : Word32 := ⟨heapBase, by decide⟩

private theorem addrBase_classify : addrBase.classify = .heap := by decide

private def nonCanonNatHdr : Header := {
  kind := .natural
  persistent := false
  live := true
  refCount := 1
  allocationBytes := 48
  aux0 := bigNaturalMarker
  aux1 := 2
  aux2 := 0
  aux3 := 0 }

private def nonCanonIntHdr : Header := {
  kind := .integer
  persistent := false
  live := true
  refCount := 1
  allocationBytes := 48
  aux0 := integerSignMagnitudeMarker
  aux1 := 2
  aux2 := 0
  aux3 := 0 }

private def mkTwoLimbMem (hdr : Header) (loLimb hiLimb : UInt64) : MemoryState :=
  let mem0 : LinearMemory := Array.replicate wasmPageBytes 0
  let mem1 : LinearMemory := (Header.write mem0 addrBase hdr).toOption.getD mem0
  let mem2 : LinearMemory := (mem1.writeUInt64 (heapBase + headerBytes) loLimb).toOption.getD mem1
  let mem3 : LinearMemory := (mem2.writeUInt64 (heapBase + headerBytes + 8) hiLimb).toOption.getD mem2
  { memory := mem3, heapCursor := heapBase + 48, released := [] }

private def nonCanonNatMem : MemoryState :=
  mkTwoLimbMem nonCanonNatHdr (UInt64.ofNat (2 ^ 31)) 0

private def nonCanonIntMem : MemoryState :=
  mkTwoLimbMem nonCanonIntHdr (UInt64.ofNat (2 ^ 30)) 0

private def hNonCanonNat : Spec.Heap .bits32 :=
  #[{ object := .natural (2 ^ 31), rc := 1, persistent := false, frozen := false, live := true }]

private def hNonCanonInt : Spec.Heap .bits32 :=
  #[{ object := .integer (2 ^ 30), rc := 1, persistent := false, frozen := false, live := true }]

private def amBase : AddrMap := fun l => if l = 0 then some addrBase else none

private theorem writeUInt64_exists (mem : LinearMemory) (addr : Nat) (v : UInt64)
    (inBnd : addr + 7 < mem.size) :
    ∃ res, mem.writeUInt64 addr v = .ok res ∧ res.size = mem.size := by
  obtain ⟨mid, hLow, hMidSz, _⟩ := LinearMemory.writeUInt32_spec mem addr v.toUInt32 (by omega)
  obtain ⟨res, hHigh, hResSz, _⟩ :=
    LinearMemory.writeUInt32_spec mid (addr + 4) (v >>> (32 : UInt64)).toUInt32 (by omega)
  refine ⟨res, ?_, hResSz.trans hMidSz⟩
  unfold LinearMemory.writeUInt64
  rw [hLow]
  exact hHigh

private theorem readUInt64_of_bytes_eq_local {m₁ m₂ : LinearMemory} {off : Nat} {v : UInt64}
    (hRead : m₁.readUInt64 off = .ok v)
    (hEq : ∀ k, k < 8 → m₂.readByte (off + k) = m₁.readByte (off + k)) :
    m₂.readUInt64 off = .ok v := by
  have hU32 : ∀ d w, m₁.readUInt32 (off + d) = .ok w → d + 4 ≤ 8 →
      m₂.readUInt32 (off + d) = .ok w := by
    intro d w hr hd
    simp only [LinearMemory.readUInt32, bind, Except.bind, pure, Except.pure] at hr ⊢
    rw [show off + d + 1 = off + (d + 1) by omega,
        show off + d + 2 = off + (d + 2) by omega,
        show off + d + 3 = off + (d + 3) by omega] at hr ⊢
    rw [hEq d (by omega), hEq (d + 1) (by omega), hEq (d + 2) (by omega), hEq (d + 3) (by omega)]
    exact hr
  simp only [LinearMemory.readUInt64, bind, Except.bind, pure, Except.pure] at hRead ⊢
  cases h0 : m₁.readUInt32 off with
  | error e => rw [h0] at hRead; cases hRead
  | ok lo =>
    rw [h0] at hRead
    cases h1 : m₁.readUInt32 (off + 4) with
    | error e => rw [h1] at hRead; cases hRead
    | ok hi =>
      rw [h1] at hRead
      have h0' : m₂.readUInt32 off = .ok lo := by simpa using hU32 0 lo (by simpa using h0) (by omega)
      have h1' : m₂.readUInt32 (off + 4) = .ok hi := hU32 4 hi h1 (by omega)
      rw [h0', h1']; exact hRead

private theorem twoLimbMem_facts (hdr : Header) (loLimb hiLimb : UInt64)
    (hAlloc : hdr.allocationBytes = 48) (hLive : hdr.live = true) :
    let s := mkTwoLimbMem hdr loLimb hiLimb
    s.memory.size = wasmPageBytes ∧
    s.heapCursor = heapBase + 48 ∧
    s.readLiveHeader addrBase = .ok hdr ∧
    hdr.ExactWords s.memory addrBase ∧
    s.memory.readUInt64 (heapBase + headerBytes) = .ok loLimb ∧
    s.memory.readUInt64 (heapBase + headerBytes + 8) = .ok hiLimb ∧
    ∀ off, heapBase + 48 ≤ off → off < s.memory.size → s.memory[off]? = some 0 := by
  dsimp only [mkTwoLimbMem]
  let mem0 : LinearMemory := Array.replicate wasmPageBytes 0
  have hSz0 : mem0.size = wasmPageBytes := by simp [mem0]
  have hBndHdr : addrBase.value + headerBytes ≤ mem0.size := by rw [hSz0]; decide
  obtain ⟨mem1, hW1, hPost1⟩ := Header.write_spec mem0 addrBase hdr hBndHdr
  have hSz1 : mem1.size = mem0.size := hPost1.size
  have hExact1 : hdr.ExactWords mem1 addrBase := .ofWrite_eq_ok hBndHdr hW1
  have hBnd0 : heapBase + headerBytes + 7 < mem1.size := by rw [hSz1, hSz0]; decide
  obtain ⟨mem2, hW2, hSz2⟩ := writeUInt64_exists mem1 (heapBase + headerBytes) loLimb hBnd0
  have hBnd1 : heapBase + headerBytes + 8 + 7 < mem2.size := by rw [hSz2, hSz1, hSz0]; decide
  obtain ⟨mem3, hW3, hSz3⟩ := writeUInt64_exists mem2 (heapBase + headerBytes + 8) hiLimb hBnd1
  have hM1 : (Header.write mem0 addrBase hdr).toOption.getD mem0 = mem1 := by rw [hW1]; rfl
  have hM2 : (mem1.writeUInt64 (heapBase + headerBytes) loLimb).toOption.getD mem1 = mem2 := by rw [hW2]; rfl
  have hM3 : (mem2.writeUInt64 (heapBase + headerBytes + 8) hiLimb).toOption.getD mem2 = mem3 := by rw [hW3]; rfl
  rw [hM1, hM2, hM3]
  have hHdrBytes : ∀ off, addrBase.value ≤ off → off < addrBase.value + headerBytes →
      mem3.readByte off = mem1.readByte off := by
    intro off hLo hHi
    have hDisj3 : off + 1 ≤ heapBase + headerBytes + 8 ∨ heapBase + headerBytes + 8 + 8 ≤ off := by
      left; change heapBase ≤ off at hLo; change off < heapBase + headerBytes at hHi; omega
    have hDisj2 : off + 1 ≤ heapBase + headerBytes ∨ heapBase + headerBytes + 8 ≤ off := by
      left; change heapBase ≤ off at hLo; change off < heapBase + headerBytes at hHi; omega
    rw [LinearMemory.readByte_of_writeUInt64_eq_ok_other mem2 mem3 (heapBase + headerBytes + 8) hiLimb hBnd1 hW3 off hDisj3,
        LinearMemory.readByte_of_writeUInt64_eq_ok_other mem1 mem2 (heapBase + headerBytes) loLimb hBnd0 hW2 off hDisj2]
  have hExact3 : hdr.ExactWords mem3 addrBase :=
    exactWords_of_bytes_eq (s := { memory := mem1, heapCursor := heapBase + 48 })
      (t := { memory := mem3, heapCursor := heapBase + 48 }) hExact1 hHdrBytes
  have hReadHdr1 : Header.read mem1 addrBase = .ok hdr :=
    Header.read_of_write_eq_ok mem0 mem1 addrBase hdr hBndHdr hW1
  have hReadHdr3 : Header.read mem3 addrBase = .ok hdr := by
    have hRd1 : ({ memory := mem1, heapCursor := heapBase + 48 } : MemoryState).readLiveHeader addrBase = .ok hdr := by
      unfold MemoryState.readLiveHeader
      rw [addrBase_classify]
      simp only [↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [hReadHdr1]
      dsimp only
      rw [hLive]
      simp only [↓reduceIte]
      have hCond : decide (headerBytes ≤ hdr.allocationBytes.toNat) = true ∧
          decide (hdr.allocationBytes.toNat % target.heapAlignment = 0) = true ∧
          decide (addrBase.value + hdr.allocationBytes.toNat ≤ mem1.size) = true := by
        rw [hAlloc, hSz1, hSz0]; decide
      simp [hCond]
    have hRd3 := readLiveHeader_of_bytes_eq
      (s₁ := { memory := mem1, heapCursor := heapBase + 48 })
      (s₂ := { memory := mem3, heapCursor := heapBase + 48 })
      (by simp [hSz3, hSz2]) hRd1 hHdrBytes
    exact (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ hRd3).2.1
  have hReadLive3 : ({ memory := mem3, heapCursor := heapBase + 48, released := [] } : MemoryState).readLiveHeader addrBase = .ok hdr := by
    unfold MemoryState.readLiveHeader
    rw [addrBase_classify]
    simp only [↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [hReadHdr3]
    dsimp only
    rw [hLive]
    simp only [↓reduceIte]
    have hCond : decide (headerBytes ≤ hdr.allocationBytes.toNat) = true ∧
        decide (hdr.allocationBytes.toNat % target.heapAlignment = 0) = true ∧
        decide (addrBase.value + hdr.allocationBytes.toNat ≤ mem3.size) = true := by
      rw [hAlloc, hSz3, hSz2, hSz1, hSz0]; decide
    simp [hCond]
  have hRdLo2 : mem2.readUInt64 (heapBase + headerBytes) = .ok loLimb :=
    LinearMemory.readUInt64_of_writeUInt64_eq_ok mem1 mem2 (heapBase + headerBytes) loLimb hBnd0 hW2
  have hRdLo3 : mem3.readUInt64 (heapBase + headerBytes) = .ok loLimb := by
    apply readUInt64_of_bytes_eq_local hRdLo2
    intro k hk
    exact LinearMemory.readByte_of_writeUInt64_eq_ok_other mem2 mem3 (heapBase + headerBytes + 8)
      hiLimb hBnd1 hW3 (heapBase + headerBytes + k) (Or.inl (by omega))
  have hRdHi3 : mem3.readUInt64 (heapBase + headerBytes + 8) = .ok hiLimb :=
    LinearMemory.readUInt64_of_writeUInt64_eq_ok mem2 mem3 (heapBase + headerBytes + 8) hiLimb hBnd1 hW3
  have hZeroTail : ∀ off, heapBase + 48 ≤ off → off < mem3.size → mem3[off]? = some 0 := by
    intro off hGe hLt
    have hRb : mem3.readByte off = mem0.readByte off := by
      rw [LinearMemory.readByte_of_writeUInt64_eq_ok_other mem2 mem3 (heapBase + headerBytes + 8)
            hiLimb hBnd1 hW3 off (Or.inr (by simp [headerBytes]; omega)),
          LinearMemory.readByte_of_writeUInt64_eq_ok_other mem1 mem2 (heapBase + headerBytes)
            loLimb hBnd0 hW2 off (Or.inr (by simp [headerBytes]; omega)),
          Header.readByte_of_write_eq_ok_other mem0 mem1 addrBase hdr off hBndHdr hW1
            (Or.inr (by simp [addrBase, headerBytes]; omega))]
    have hLt0 : off < mem0.size := by omega
    have h0 : mem0.readByte off = .ok 0 := by
      simp [LinearMemory.readByte, mem0, show off < wasmPageBytes by omega]
    rw [h0] at hRb
    unfold LinearMemory.readByte at hRb
    cases hAt : mem3[off]? with
    | none => rw [hAt] at hRb; cases hRb
    | some b => rw [hAt] at hRb; cases hRb; rfl
  exact ⟨by omega, rfl, hReadLive3, hExact3, hRdLo3, hRdHi3, hZeroTail⟩

/-- **Counterexample 1 (`SpecHeap.ObjectRel` vs `ResidentBigNumeric.validateNaturalFunction`):**
A 2-limb heap `Natural` for `2^31` with trailing zero limb (`[2^31, 0]`, `aux1 = 2`,
`allocationBytes = 48`) satisfies `Spec.ObjectWF`, `SpecHeap.HeapRel`, `LiveMappedHeapRel` and
`CanonicalFrom 0`, and decodes to `2^31` via `readNatural`, yet
violates `CanonicalBigNumericHeap` (has no `NaturalValidatorAdmission`). `Numbers` excludes
it from `MemRel true`. -/
theorem nonCanonicalNatural_discrepancy (mod : Spec.Module) (tables : ClosureTables) :
    Spec.ObjectWF (a := .bits32) mod (.natural (2 ^ 31)) ∧
    ¬ MemRel true tables hNonCanonNat nonCanonNatMem amBase ∧
    LiveMappedHeapRel tables hNonCanonNat nonCanonNatMem amBase ∧
    CanonicalFrom 0 hNonCanonNat nonCanonNatMem amBase ∧
    readNatural nonCanonNatMem addrBase = .ok (2 ^ 31) ∧
    ¬ CanonicalBigNumericHeap hNonCanonNat nonCanonNatMem amBase := by
  have hFacts := twoLimbMem_facts nonCanonNatHdr (UInt64.ofNat (2 ^ 31)) 0 rfl rfl
  change nonCanonNatMem.memory.size = wasmPageBytes ∧
    nonCanonNatMem.heapCursor = heapBase + 48 ∧
    nonCanonNatMem.readLiveHeader addrBase = .ok nonCanonNatHdr ∧
    nonCanonNatHdr.ExactWords nonCanonNatMem.memory addrBase ∧
    nonCanonNatMem.memory.readUInt64 (heapBase + headerBytes) = .ok (UInt64.ofNat (2 ^ 31)) ∧
    nonCanonNatMem.memory.readUInt64 (heapBase + headerBytes + 8) = .ok 0 ∧
    (∀ off, heapBase + 48 ≤ off → off < nonCanonNatMem.memory.size →
      nonCanonNatMem.memory[off]? = some 0) at hFacts
  obtain ⟨hSz, hCur, hHdr, hExact, hLo, hHi, hTail⟩ := hFacts
  have hLimbs : readNaturalLimbs nonCanonNatMem.memory addrBase.value 0 2 = .ok (2 ^ 31) := by
    simp only [readNaturalLimbs, addrBase, naturalLimbBytes, Nat.mul_zero, Nat.add_zero,
      hLo, hHi, bind, Except.bind, pure, Except.pure]
    rfl
  have hHeapRel : HeapRel tables hNonCanonNat nonCanonNatMem amBase := by
    refine ⟨⟨by rw [hCur]; decide, by rw [hCur, hSz]; decide,
      fun i hGe hLt => hTail i (hCur ▸ hGe) hLt⟩,
      by rw [hCur]; decide, ?_, ?_, ?_⟩
    · intro l a hMap
      unfold amBase at hMap
      split at hMap
      · subst l; simp [hNonCanonNat]
      · cases hMap
    · intro l c hAt _
      cases l with
      | zero =>
        simp [hNonCanonNat] at hAt
        subst hAt
        refine ⟨addrBase, rfl, addrBase_classify, nonCanonNatHdr, hHdr, ?_, ?_, ?_⟩
        · rw [hCur]; decide
        · exact SpecRcRel.fresh nonCanonNatHdr _ rfl rfl rfl rfl rfl
        · exact ⟨rfl, rfl, by decide, hLimbs⟩
      | succ k => simp [hNonCanonNat] at hAt
    · intro l1 l2 c1 c2 a1 a2 h1 h2 hNe hAt1 _ hAt2 _
      cases l1 <;> cases l2
      · exact absurd rfl hNe
      · simp [hNonCanonNat] at hAt2
      · simp [hNonCanonNat] at hAt1
      · simp [hNonCanonNat] at hAt1
  have hLiveMap : LiveMappedHeapRel tables hNonCanonNat nonCanonNatMem amBase := by
    refine ⟨hHeapRel, fun l a hMap => ?_⟩
    unfold amBase at hMap
    split at hMap
    · subst l; cases hMap; exact ⟨hNonCanonNat[0], rfl, rfl⟩
    · cases hMap
  have hCanon0 : CanonicalFrom 0 hNonCanonNat nonCanonNatMem amBase := by
    refine ⟨Nat.zero_le _, fun l c a hdr hAt _ hMap hRead => ?_⟩
    unfold amBase at hMap
    split at hMap
    · subst l; cases hMap; cases hAt
      cases hHdr.symm.trans hRead
      exact ⟨Nat.zero_le _, hExact, fun h => by cases h⟩
    · cases hMap
  have hMemRel : ¬ MemRel true tables hNonCanonNat nonCanonNatMem amBase := by
    intro hRel
    have hCount := (hRel.2.numbers 0 _ addrBase _ rfl rfl rfl hHdr).2.1
    have hLen : (naturalLimbs (2 ^ 31)).length = 1 := by
      unfold naturalLimbs; rfl
    rw [hLen] at hCount
    cases hCount
  have hReadNat : readNatural nonCanonNatMem addrBase = .ok (2 ^ 31) := by
    unfold readNatural
    simp only [addrBase_classify, liftMemory, hHdr, nonCanonNatHdr,
      bind, Except.bind, beq_self_eq_true, ↓reduceIte]
    rw [show (2 : UInt32).toNat = 2 from rfl, hLimbs]
    rfl
  have hNotCanon : ¬ CanonicalBigNumericHeap hNonCanonNat nonCanonNatMem amBase := by
    intro hC
    obtain ⟨hdr', hAdm⟩ := (hC 0 _ addrBase rfl rfl rfl).1 (2 ^ 31) rfl
    cases hHdr.symm.trans hAdm.headerRead
    have hLen : (naturalLimbs (2 ^ 31)).length = 1 := by
      unfold naturalLimbs; rfl
    have hAux := hAdm.limbCount
    rw [hLen] at hAux
    cases hAux
  have hWF : Spec.ObjectWF (a := .bits32) mod (.natural (2 ^ 31)) := by
    change 2 ^ 31 > WordSize.bits32.maxTaggedPayload; decide
  exact ⟨hWF, hMemRel, hLiveMap, hCanon0, hReadNat, hNotCanon⟩

/-- **Counterexample 2 (`SpecHeap.ObjectRel` vs `ResidentBigNumeric.validateIntegerFunction`):**
A 2-limb heap `Integer` for `2^30` with trailing zero limb (`[2^30, 0]`, `aux1 = 2`,
`allocationBytes = 48`) satisfies `Spec.ObjectWF`, `SpecHeap.HeapRel`, `LiveMappedHeapRel` and
`CanonicalFrom 0`, and decodes to `2^30` via `readInteger`, yet
violates `CanonicalBigNumericHeap` (has no `IntegerValidatorAdmission`). `Numbers` excludes
it from `MemRel true`. -/
theorem nonCanonicalInteger_discrepancy (mod : Spec.Module) (tables : ClosureTables) :
    Spec.ObjectWF (a := .bits32) mod (.integer (2 ^ 30)) ∧
    ¬ MemRel true tables hNonCanonInt nonCanonIntMem amBase ∧
    LiveMappedHeapRel tables hNonCanonInt nonCanonIntMem amBase ∧
    CanonicalFrom 0 hNonCanonInt nonCanonIntMem amBase ∧
    readInteger nonCanonIntMem addrBase = .ok (2 ^ 30) ∧
    ¬ CanonicalBigNumericHeap hNonCanonInt nonCanonIntMem amBase := by
  have hFacts := twoLimbMem_facts nonCanonIntHdr (UInt64.ofNat (2 ^ 30)) 0 rfl rfl
  change nonCanonIntMem.memory.size = wasmPageBytes ∧
    nonCanonIntMem.heapCursor = heapBase + 48 ∧
    nonCanonIntMem.readLiveHeader addrBase = .ok nonCanonIntHdr ∧
    nonCanonIntHdr.ExactWords nonCanonIntMem.memory addrBase ∧
    nonCanonIntMem.memory.readUInt64 (heapBase + headerBytes) = .ok (UInt64.ofNat (2 ^ 30)) ∧
    nonCanonIntMem.memory.readUInt64 (heapBase + headerBytes + 8) = .ok 0 ∧
    (∀ off, heapBase + 48 ≤ off → off < nonCanonIntMem.memory.size →
      nonCanonIntMem.memory[off]? = some 0) at hFacts
  obtain ⟨hSz, hCur, hHdr, hExact, hLo, hHi, hTail⟩ := hFacts
  have hLimbs : readNaturalLimbs nonCanonIntMem.memory addrBase.value 0 2 = .ok (2 ^ 30) := by
    simp only [readNaturalLimbs, addrBase, naturalLimbBytes, Nat.mul_zero, Nat.add_zero,
      hLo, hHi, bind, Except.bind, pure, Except.pure]
    rfl
  have hHeapRel : HeapRel tables hNonCanonInt nonCanonIntMem amBase := by
    refine ⟨⟨by rw [hCur]; decide, by rw [hCur, hSz]; decide,
      fun i hGe hLt => hTail i (hCur ▸ hGe) hLt⟩,
      by rw [hCur]; decide, ?_, ?_, ?_⟩
    · intro l a hMap
      unfold amBase at hMap
      split at hMap
      · subst l; simp [hNonCanonInt]
      · cases hMap
    · intro l c hAt _
      cases l with
      | zero =>
        simp [hNonCanonInt] at hAt
        subst hAt
        refine ⟨addrBase, rfl, addrBase_classify, nonCanonIntHdr, hHdr, ?_, ?_, ?_⟩
        · rw [hCur]; decide
        · exact SpecRcRel.fresh nonCanonIntHdr _ rfl rfl rfl rfl rfl
        · exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, hLimbs⟩
      | succ k => simp [hNonCanonInt] at hAt
    · intro l1 l2 c1 c2 a1 a2 h1 h2 hNe hAt1 _ hAt2 _
      cases l1 <;> cases l2
      · exact absurd rfl hNe
      · simp [hNonCanonInt] at hAt2
      · simp [hNonCanonInt] at hAt1
      · simp [hNonCanonInt] at hAt1
  have hLiveMap : LiveMappedHeapRel tables hNonCanonInt nonCanonIntMem amBase := by
    refine ⟨hHeapRel, fun l a hMap => ?_⟩
    unfold amBase at hMap
    split at hMap
    · subst l; cases hMap; exact ⟨hNonCanonInt[0], rfl, rfl⟩
    · cases hMap
  have hCanon0 : CanonicalFrom 0 hNonCanonInt nonCanonIntMem amBase := by
    refine ⟨Nat.zero_le _, fun l c a hdr hAt _ hMap hRead => ?_⟩
    unfold amBase at hMap
    split at hMap
    · subst l; cases hMap; cases hAt
      cases hHdr.symm.trans hRead
      exact ⟨Nat.zero_le _, hExact, fun h => by cases h⟩
    · cases hMap
  have hMemRel : ¬ MemRel true tables hNonCanonInt nonCanonIntMem amBase := by
    intro hRel
    have hCount := (hRel.2.numbers 0 _ addrBase _ rfl rfl rfl hHdr).2
    have hLen : (naturalLimbs (integerMagnitude (2 ^ 30))).length = 1 := by
      unfold integerMagnitude naturalLimbs; rfl
    rw [hLen] at hCount
    cases hCount
  have hReadInt : readInteger nonCanonIntMem addrBase = .ok (2 ^ 30) := by
    unfold readInteger
    simp only [addrBase_classify, liftMemory, hHdr, nonCanonIntHdr,
      bind, Except.bind, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    have hK : (ObjectKind.integer == ObjectKind.integer && true) = true := rfl
    have hC : (true && true && decide (0 < (2 : UInt32).toNat) &&
        decide ((48 : UInt32).toNat = align8 (headerBytes + naturalLimbBytes * (2 : UInt32).toNat))) = true := by
      decide
    simp only [hK, hC, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    rw [show (2 : UInt32).toNat = 2 from rfl, hLimbs]
    rfl
  have hNotCanon : ¬ CanonicalBigNumericHeap hNonCanonInt nonCanonIntMem amBase := by
    intro hC
    obtain ⟨hdr', hAdm⟩ := (hC 0 _ addrBase rfl rfl rfl).2 (2 ^ 30) rfl
    cases hHdr.symm.trans hAdm.headerRead
    have hLen : (naturalLimbs (integerMagnitude (2 ^ 30))).length = 1 := by
      unfold integerMagnitude naturalLimbs; rfl
    have hAux := hAdm.limbCount
    rw [hLen] at hAux
    cases hAux
  have hWF : Spec.ObjectWF (a := .bits32) mod (.integer (2 ^ 30)) := by
    change WordSize.bits32.isSmallInt (2 ^ 30) = false; decide
  exact ⟨hWF, hMemRel, hLiveMap, hCanon0, hReadInt, hNotCanon⟩

private theorem traps_of_wp_body_at
    {host : Type} {env : Wasm.HostEnv host} {module : Wasm.Module}
    {idx : Nat} {tf : Wasm.Function} {st : Wasm.Store host} {args : List Wasm.Value}
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (bodyWP :
      Wasm.wp module tf.body (fun c => c = .Trap st "unreachable")
        st (tf.toLocals (args.take tf.numParams).reverse) env) :
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel module idx st args env = .Trap st "unreachable" := by
  unfold Wasm.wp at bodyWP
  obtain ⟨N, hWp⟩ := bodyWP
  refine ⟨N, fun fuel hle => ?_⟩
  have hBody := hWp fuel hle
  rw [Wasm.run_eq notImport]
  simp only [found]
  cases hExec : Wasm.exec fuel module st
      (tf.toLocals (args.take tf.numParams).reverse) tf.body env with
  | Trap st' msg =>
      rw [hExec] at hBody
      cases hBody
      rfl
  | _ =>
      rw [hExec] at hBody
      cases hBody

private theorem readUInt64_zero_parts {mem : LinearMemory} {off : Nat}
    (hZero : mem.readUInt64 off = .ok 0) :
    mem.readUInt32 off = .ok 0 ∧ mem.readUInt32 (off + 4) = .ok 0 := by
  unfold LinearMemory.readUInt64 at hZero
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hZero
  cases hLo : mem.readUInt32 off with
  | error e => rw [hLo] at hZero; cases hZero
  | ok lo =>
    rw [hLo] at hZero
    cases hHi : mem.readUInt32 (off + 4) with
    | error e => rw [hHi] at hZero; cases hZero
    | ok hi =>
      rw [hHi] at hZero
      have hEq : lo.toUInt64 + hi.toUInt64 * 4294967296 = 0 := Except.ok.inj hZero
      have hN := congrArg UInt64.toNat hEq
      have hLoLt : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
      have hHiLt : hi.toNat < 2 ^ 32 := hi.toBitVec.isLt
      have hLo64 : lo.toUInt64.toNat = lo.toNat := UInt32.toNat_toUInt64 lo
      have hHi64 : hi.toUInt64.toNat = hi.toNat := UInt32.toNat_toUInt64 hi
      have hMul : (hi.toUInt64 * 4294967296).toNat = hi.toNat * 2 ^ 32 := by
        rw [UInt64.toNat_mul, hHi64, show (4294967296 : UInt64).toNat = 2 ^ 32 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hSum : (lo.toUInt64 + hi.toUInt64 * 4294967296).toNat = lo.toNat + hi.toNat * 2 ^ 32 := by
        rw [UInt64.toNat_add, hLo64, hMul, Nat.mod_eq_of_lt (by omega)]
      rw [hSum, show (0 : UInt64).toNat = 0 from rfl] at hN
      have hZ32 : (0 : UInt32).toNat = 0 := rfl
      have hLoZ : lo = 0 := UInt32.toNat_inj.mp (by omega)
      have hHiZ : hi = 0 := UInt32.toNat_inj.mp (by omega)
      exact ⟨by rw [hLoZ], by rw [hHiZ]⟩

/-- Concrete 1-page Wasm memory witness matching any `wasmPageBytes`-sized `MemoryState`. -/
theorem exists_residentMem_of_onePage (s : MemoryState) (hSz : s.memory.size = wasmPageBytes) :
    ∃ mem : Wasm.Mem, ResidentMemoryRel s mem := by
  refine ⟨{ pages := 1, bytes := fun i => s.memory.getD i 0 }, ?_, ?_, ?_⟩
  · simp [hSz]
  · rw [hSz]; decide
  · intro i hi
    simp only [Array.getD, hi, ↓reduceDIte]
    rfl

open private naturalBigValidationProgram loadHeaderProgram equalsConstProgram
  requireTopNonzeroProgram loadTopLowProgram loadTopHighProgram
  from FirTalos.ConcreteResidentBigNumeric

set_option maxHeartbeats 600000 in
/-- **Emitted Wasm trap witness for Counterexample 1:**
`ResidentBigNumeric.validateNaturalFunction` traps with `"unreachable"` on `nonCanonNatMem`
at `addrBase` (trailing zero limb `[2^31, 0]`), even though `nonCanonicalNatural_discrepancy`
proves `nonCanonNatMem` satisfies `LiveMappedHeapRel`, `CanonicalFrom 0`,
and `readNatural nonCanonNatMem addrBase = .ok (2 ^ 31)`. -/
theorem nonCanonicalNatural_validate_traps
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatDecisionCoreInstalled sm n) {store : Wasm.Store host}
    (memRel : ResidentMemoryRel nonCanonNatMem store.mem) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n core.validateNaturalIdx store [.i32 (UInt32.ofNat addrBase.value)] env =
        .Trap store "unreachable" := by
  have hFacts := twoLimbMem_facts nonCanonNatHdr (UInt64.ofNat (2 ^ 31)) 0 rfl rfl
  change nonCanonNatMem.memory.size = wasmPageBytes ∧
    nonCanonNatMem.heapCursor = heapBase + 48 ∧
    nonCanonNatMem.readLiveHeader addrBase = .ok nonCanonNatHdr ∧
    nonCanonNatHdr.ExactWords nonCanonNatMem.memory addrBase ∧
    nonCanonNatMem.memory.readUInt64 (heapBase + headerBytes) = .ok (UInt64.ofNat (2 ^ 31)) ∧
    nonCanonNatMem.memory.readUInt64 (heapBase + headerBytes + 8) = .ok 0 ∧
    (∀ off, heapBase + 48 ≤ off → off < nonCanonNatMem.memory.size →
      nonCanonNatMem.memory[off]? = some 0) at hFacts
  obtain ⟨hSz, _, _, hExact, _, hHi, _⟩ := hFacts
  obtain ⟨hHiLo, hHiHi⟩ := readUInt64_zero_parts hHi
  have hHdrIn : addrBase.value + headerBytes ≤ nonCanonNatMem.memory.size := by rw [hSz]; decide
  obtain ⟨hKindBnd, hKindRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readKind
  obtain ⟨hFlagsBnd, hFlagsRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readFlags
  obtain ⟨hRcBnd, hRcRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readRefCount
  obtain ⟨hAllocBnd, hAllocRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readAllocationBytes
  obtain ⟨hAux0Bnd, hAux0Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readAux0
  obtain ⟨hAux1Bnd, hAux1Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readAux1
  obtain ⟨hAux2Bnd, hAux2Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readAux2
  obtain ⟨hAux3Bnd, hAux3Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readAux3
  have hVC := ResidentBigNumeric.terminatesWith_validateCommon_of_adapted
    (env := env) (tail := [])
    core.validateCommonAdapted core.validateCommonNotImport core.validateCommonInstalled
    (by decide) (by decide) hFlagsBnd hAux1Bnd hAllocBnd hFlagsRd hAux1Rd hAllocRd
    (by decide) (by decide) (by decide) (by decide)
  have hLoAddr : addrBase.value + headerBytes + 8 * (1 : UInt32).toNat +
      (ResidentBigNumeric.byteOffset .low).toNat = heapBase + headerBytes + 8 := rfl
  have hHiAddr : addrBase.value + headerBytes + 8 * (1 : UInt32).toNat +
      (ResidentBigNumeric.byteOffset .high).toNat = heapBase + headerBytes + 8 + 4 := rfl
  have hTopLo := ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
    (env := env) (part := .low) (index := 1) (tail := [])
    core.naturalLowAdapted core.naturalLowNotImport core.naturalLowInstalled
    memRel addrBase_classify (by rw [hSz, hLoAddr]; decide) (by rw [hLoAddr]; exact hHiLo)
  have hTopHi := ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
    (env := env) (part := .high) (index := 1) (tail := [.i32 1])
    core.naturalHighAdapted core.naturalHighNotImport core.naturalHighInstalled
    memRel addrBase_classify (by rw [hSz, hHiAddr]; decide) (by rw [hHiAddr]; exact hHiHi)
  obtain ⟨paramsEq, localsEq, _⟩ :=
    FirTalos.Correctness.function_preserves_signature core.validateNaturalAdapted
  have hBody := ResidentBigNumeric.adaptedValidateNaturalFunction_body
    core.validateNaturalAdapted core.validateCommonAt core.naturalLowAt core.naturalHighAt
  apply traps_of_wp_body_at core.validateNaturalNotImport core.validateNaturalInstalled
  rw [hBody]
  have hP : core.validateNaturalFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : core.validateNaturalFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
  simp only [ResidentBigNumeric.validateNaturalProgram,
    List.cons_append, List.nil_append, List.append_assoc,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rw [show ((1 : UInt32) &&& UInt32.ofNat addrBase.value) = 0 from rfl,
    ite_eq_right (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw hVC
  rintro final vals ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton,
    Nat.not_lt_of_ge (Nat.le_refl 1), ite_false, Nat.sub_self, ite_true,
    show (1 < 1 + 1) by decide, List.set_cons_zero]
  have hKindBnd' : ¬(UInt32.ofNat addrBase.value).toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
      final.mem.pages * 65536 := hKindBnd
  have hAux0Bnd' : ¬(UInt32.ofNat addrBase.value).toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
      final.mem.pages * 65536 := hAux0Bnd
  -- kind == natural
  simp only [ResidentBigNumericAllocator.trapUnlessTrueProgram, ResidentAllocator.trapWhenTrueProgram,
    naturalBigValidationProgram, loadHeaderProgram, equalsConstProgram,
    List.cons_append, List.nil_append, List.append_assoc,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right hKindBnd', hKindRd]
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rw [show (if (if nonCanonNatHdr.kind.code = ObjectKind.natural.code then (1 : UInt32) else 0) = 0
      then (1 : UInt32) else 0) = 0 from rfl, ite_eq_right (by decide)]
  -- aux0 == bigNaturalMarker
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right hAux0Bnd', hAux0Rd]
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rw [show (if (if nonCanonNatHdr.aux0 = bigNaturalMarker then (1 : UInt32) else 0) = 0
      then (1 : UInt32) else 0) = 0 from rfl, ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
  -- requireOrdinaryOrPersistent
  refine ResidentBigNumeric.wp_requireOrdinaryOrPersistentProgram
    (locals := { params := [Wasm.Value.i32 (UInt32.ofNat addrBase.value)], locals := [Wasm.Value.i32 nonCanonNatHdr.aux1] })
    (tail := []) (by simp [Wasm.Locals.get])
    hFlagsBnd hRcBnd hFlagsRd hRcRd (Or.inr ⟨by decide, by decide⟩) ?_
  -- requireReservedZero
  refine ResidentBigNumeric.wp_requireReservedZeroProgram
    (locals := { params := [Wasm.Value.i32 (UInt32.ofNat addrBase.value)], locals := [Wasm.Value.i32 nonCanonNatHdr.aux1] })
    (tail := []) (by simp [Wasm.Locals.get])
    hAux2Bnd hAux3Bnd hAux2Rd hAux3Rd rfl rfl ?_
  -- requireTopNonzero: top low = 0, top high = 0 → traps with "unreachable"!
  simp only [requireTopNonzeroProgram, loadTopLowProgram, loadTopHighProgram,
    ResidentBigNumericAllocator.trapUnlessTrueProgram, ResidentAllocator.trapWhenTrueProgram,
    equalsConstProgram, List.cons_append, List.nil_append, List.append_assoc,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    Nat.not_lt_of_ge (Nat.le_refl 1), ite_false, Nat.sub_self, show (1 < 1 + 1) by decide,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_sub_cons]
  rw [show nonCanonNatHdr.aux1 - 1 = 1 from rfl]
  apply Wasm.wp_call_tw hTopLo
  rintro final vals ⟨rfl, rfl⟩
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    Nat.not_lt_of_ge (Nat.le_refl 1), ite_false, Nat.sub_self, show (1 < 1 + 1) by decide,
    List.getElem?_cons_zero, Wasm.wp_sub_cons]
  rw [show nonCanonNatHdr.aux1 - 1 = 1 from rfl]
  apply Wasm.wp_call_tw hTopHi
  rintro final vals ⟨rfl, rfl⟩
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, Wasm.wp_unreachable_cons]

open FirTalos.Linking.NumericWords (validateIntegerProgram instructions_validateInteger)

set_option maxHeartbeats 600000 in
/-- **Emitted Wasm trap witness for Counterexample 2:**
`ResidentBigNumeric.validateIntegerFunction` traps with `"unreachable"` on `nonCanonIntMem`
at `addrBase` (trailing zero limb `[2^30, 0]`), even though `nonCanonicalInteger_discrepancy`
proves `nonCanonIntMem` satisfies `LiveMappedHeapRel`, `CanonicalFrom 0`,
and `readInteger nonCanonIntMem addrBase = .ok (2 ^ 30)`. -/
theorem nonCanonicalInteger_validate_traps
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntDecisionCoreInstalled sm n) {store : Wasm.Store host}
    (memRel : ResidentMemoryRel nonCanonIntMem store.mem) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n core.validateIntegerIdx store [.i32 (UInt32.ofNat addrBase.value)] env =
        .Trap store "unreachable" := by
  have hFacts := twoLimbMem_facts nonCanonIntHdr (UInt64.ofNat (2 ^ 30)) 0 rfl rfl
  change nonCanonIntMem.memory.size = wasmPageBytes ∧
    nonCanonIntMem.heapCursor = heapBase + 48 ∧
    nonCanonIntMem.readLiveHeader addrBase = .ok nonCanonIntHdr ∧
    nonCanonIntHdr.ExactWords nonCanonIntMem.memory addrBase ∧
    nonCanonIntMem.memory.readUInt64 (heapBase + headerBytes) = .ok (UInt64.ofNat (2 ^ 30)) ∧
    nonCanonIntMem.memory.readUInt64 (heapBase + headerBytes + 8) = .ok 0 ∧
    (∀ off, heapBase + 48 ≤ off → off < nonCanonIntMem.memory.size →
      nonCanonIntMem.memory[off]? = some 0) at hFacts
  obtain ⟨hSz, _, _, hExact, _, hHi, _⟩ := hFacts
  obtain ⟨hHiLo, hHiHi⟩ := readUInt64_zero_parts hHi
  have hHdrIn : addrBase.value + headerBytes ≤ nonCanonIntMem.memory.size := by rw [hSz]; decide
  obtain ⟨hKindBnd, hKindRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readKind
  obtain ⟨hFlagsBnd, hFlagsRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readFlags
  obtain ⟨hRcBnd, hRcRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readRefCount
  obtain ⟨hAllocBnd, hAllocRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readAllocationBytes
  obtain ⟨hAux0Bnd, hAux0Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readAux0
  obtain ⟨hAux1Bnd, hAux1Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readAux1
  obtain ⟨hAux2Bnd, hAux2Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readAux2
  obtain ⟨hAux3Bnd, hAux3Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) hExact.readAux3
  have hVC := ResidentBigNumeric.terminatesWith_validateCommon_of_adapted
    (env := env) (tail := [])
    core.validateCommonAdapted core.validateCommonNotImport core.validateCommonInstalled
    (by decide) (by decide) hFlagsBnd hAux1Bnd hAllocBnd hFlagsRd hAux1Rd hAllocRd
    (by decide) (by decide) (by decide) (by decide)
  have hLoAddr : addrBase.value + headerBytes + 8 * (1 : UInt32).toNat +
      (ResidentBigNumeric.byteOffset .low).toNat = heapBase + headerBytes + 8 := rfl
  have hHiAddr : addrBase.value + headerBytes + 8 * (1 : UInt32).toNat +
      (ResidentBigNumeric.byteOffset .high).toNat = heapBase + headerBytes + 8 + 4 := rfl
  have hTopLo := ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
    (env := env) (part := .low) (index := 1) (tail := [])
    core.naturalLowAdapted core.naturalLowNotImport core.naturalLowInstalled
    memRel addrBase_classify (by rw [hSz, hLoAddr]; decide) (by rw [hLoAddr]; exact hHiLo)
  have hTopHi := ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
    (env := env) (part := .high) (index := 1) (tail := [.i32 1])
    core.naturalHighAdapted core.naturalHighNotImport core.naturalHighInstalled
    memRel addrBase_classify (by rw [hSz, hHiAddr]; decide) (by rw [hHiAddr]; exact hHiHi)
  obtain ⟨paramsEq, localsEq, _⟩ :=
    FirTalos.Correctness.function_preserves_signature core.validateIntegerAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact core.validateIntegerAdapted
    (instructions_validateInteger core.validateCommonAt core.naturalLowAt core.naturalHighAt)
  apply traps_of_wp_body_at core.validateIntegerNotImport core.validateIntegerInstalled
  rw [hBody]
  have hP : core.validateIntegerFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : core.validateIntegerFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
  simp only [validateIntegerProgram, List.cons_append, List.nil_append, List.append_assoc,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rw [show ((1 : UInt32) &&& UInt32.ofNat addrBase.value) = 0 from rfl,
    ite_eq_right (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero]
  apply Wasm.wp_call_tw hVC
  rintro final vals ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton,
    Nat.not_lt_of_ge (Nat.le_refl 1), ite_false, Nat.sub_self, ite_true,
    show (1 < 1 + 1) by decide, List.set_cons_zero]
  have hKindBnd' : ¬(UInt32.ofNat addrBase.value).toNat + (UInt32.ofNat headerKindOffset).toNat + 4 >
      final.mem.pages * 65536 := hKindBnd
  have hAux0Bnd' : ¬(UInt32.ofNat addrBase.value).toNat + (UInt32.ofNat headerAux0Offset).toNat + 4 >
      final.mem.pages * 65536 := hAux0Bnd
  have hAux2Bnd' : ¬(UInt32.ofNat addrBase.value).toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 >
      final.mem.pages * 65536 := hAux2Bnd
  have hAux3Bnd' : ¬(UInt32.ofNat addrBase.value).toNat + (UInt32.ofNat headerAux3Offset).toNat + 4 >
      final.mem.pages * 65536 := hAux3Bnd
  -- kind == integer
  simp only [ResidentBigNumericAllocator.trapUnlessTrueProgram, ResidentAllocator.trapWhenTrueProgram,
    List.cons_append, List.nil_append, List.append_assoc,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right hKindBnd', hKindRd]
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rw [show (if (if nonCanonIntHdr.kind.code = ObjectKind.integer.code then (1 : UInt32) else 0) = 0
      then (1 : UInt32) else 0) = 0 from rfl, ite_eq_right (by decide)]
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
  -- requireOrdinaryOrPersistent
  refine ResidentBigNumeric.wp_requireOrdinaryOrPersistentProgram
    (locals := { params := [Wasm.Value.i32 (UInt32.ofNat addrBase.value)], locals := [Wasm.Value.i32 nonCanonIntHdr.aux1] })
    (tail := []) (by simp [Wasm.Locals.get])
    hFlagsBnd hRcBnd hFlagsRd hRcRd (Or.inr ⟨by decide, by decide⟩) ?_
  -- aux0 == integerSignMagnitudeMarker
  simp only [ResidentBigNumericAllocator.trapUnlessTrueProgram, ResidentAllocator.trapWhenTrueProgram,
    List.cons_append, List.nil_append, List.append_assoc,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right hAux0Bnd', hAux0Rd]
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rw [show (if (if nonCanonIntHdr.aux0 = integerSignMagnitudeMarker then (1 : UInt32) else 0) = 0
      then (1 : UInt32) else 0) = 0 from rfl, ite_eq_right (by decide)]
  -- aux2 < 2
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right hAux2Bnd', hAux2Rd]
  simp only [Wasm.wp_const_cons, Wasm.wp_ltU_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rw [show (if (if nonCanonIntHdr.aux2 < 2 then (1 : UInt32) else 0) = 0
      then (1 : UInt32) else 0) = 0 from rfl, ite_eq_right (by decide)]
  -- aux3 == 0
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_load32_cons]
  rw [ite_eq_right hAux3Bnd', hAux3Rd]
  apply Wasm.wp_iff_cons rfl
  rw [show nonCanonIntHdr.aux3 = 0 from rfl, ite_eq_right (by decide)]
  -- requireTopNonzero: top low = 0, top high = 0 → traps with "unreachable"!
  simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    Nat.not_lt_of_ge (Nat.le_refl 1), ite_false, Nat.sub_self, show (1 < 1 + 1) by decide,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_sub_cons]
  rw [show nonCanonIntHdr.aux1 - 1 = 1 from rfl]
  apply Wasm.wp_call_tw hTopLo
  rintro final vals ⟨rfl, rfl⟩
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    Nat.not_lt_of_ge (Nat.le_refl 1), ite_false, Nat.sub_self, show (1 < 1 + 1) by decide,
    List.getElem?_cons_zero, Wasm.wp_sub_cons]
  rw [show nonCanonIntHdr.aux1 - 1 = 1 from rfl]
  apply Wasm.wp_call_tw hTopHi
  rintro final vals ⟨rfl, rfl⟩
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  simp only [List.take_zero, List.drop_zero, Wasm.wp_unreachable_cons]

end Counterexamples

/-! ## 3. Transitive Helper Extraction from `Decoded` + `compiled_natDecision_ships` -/

section TransitiveHelpers

open private checkBinaryPhysical checkUnaryPhysical from Fir.Wasm.Validate
open private list_mapM_getElem? from FirTalos.HostedBackend
open private checkInstructions_unindexed_eq_indexed from FirTalos.TailCallRefinementSim
open private magnitudeLimbFunction from Fir.Wasm.Emit.ResidentBigNumeric

private theorem uint32_leanCompatible_eq {k : AbiKind}
    (h : AbiKind.uint32.leanCompatible k = true) : k = .uint32 := by
  cases k <;> simp [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike] at h <;> rfl

/-- Extract the unindexed `checkInstructions` proof for any function `k ∈ m.functions`
of a validated module `m`. -/
private theorem checkInstructions_of_mem_valid {m : Fir.Wasm.Module} {k : Fir.Wasm.Function}
    (valid : Fir.Wasm.validateModule m = .ok ()) (mem : k ∈ m.functions) :
    ∃ flow, Fir.Wasm.checkInstructions
      { module := m, function := k, locals := (k.params ++ k.locals).toList } (some []) k.body = .ok flow := by
  have ok := Fir.Wasm.validateFunction_ok_of_validateModule m k valid (by simpa using mem)
  obtain ⟨flow, checked⟩ := Fir.Wasm.checkInstructions_ok_of_validateFunction m k ok
  exact ⟨flow, (checkInstructions_unindexed_eq_indexed m k
    (Fir.Wasm.localNamesNodup_of_validateFunction m k ok) [] (some []) k.body).trans checked⟩

/-- In a validated closed module (`validateModule m = .ok ()`, `m.imports = #[]`),
every direct `.declaration callee` target inside any function `f ∈ m.functions`
is defined in `m.functions`. -/
theorem callee_of_mem_closed {m : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {f : Fir.Wasm.Function} {callee : Name}
    (d : Decoded m bytes rows decoded)
    (mem : f ∈ m.functions)
    (hit : .declaration callee ∈ Linker.targets f.body) :
    ∃ g ∈ m.functions, g.name = callee := by
  obtain ⟨i, hAtF⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨_, _, hAdapt⟩ := list_mapM_getElem? d.translated (Array.getElem?_toList.trans hAtF)
  unfold FirTalos.function at hAdapt
  obtain ⟨body, hIns, _⟩ := Linker.bind_ok hAdapt
  obtain ⟨idx, atIdx⟩ := Linker.targets_found f.body [] body hIns (.declaration callee) hit
  simp only [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?,
    d.closed, Array.findIdx?_empty, Array.size_empty, Nat.zero_add] at atIdx
  cases hF : m.functions.findIdx? (fun x => x.name == callee) with
  | none => simp [hF] at atIdx
  | some j =>
    obtain ⟨hLt, hEq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hF
    exact ⟨m.functions[j], Array.getElem_mem hLt, eq_of_beq hEq⟩

private theorem same_singleton_local {f k : Fir.Wasm.Function} {v : FVarId} {tk : AbiKind}
    (same : Same f k) (hLoc : f.locals = #[(v, tk)]) :
    ∃ kind, k.locals = #[(v, kind)] := by
  have hS := same.locals
  rw [hLoc] at hS
  cases hKL : k.locals.toList with
  | nil => simp [Linker.slots, hKL] at hS
  | cons p ps =>
    cases ps with
    | cons _ _ => simp [Linker.slots, hKL] at hS
    | nil =>
      simp only [Linker.slots, List.toList_toArray, hKL, List.map_cons, List.map_nil,
        List.cons.injEq, Prod.mk.injEq, and_true] at hS
      refine ⟨p.2, ?_⟩
      apply Array.toList_inj.mp
      rw [hKL, List.toList_toArray]
      cases p; simp [← hS.1]

private theorem same_four_locals {f k : Fir.Wasm.Function} {v0 v1 v2 v3 : FVarId}
    {t0 t1 t2 t3 : AbiKind} (same : Same f k)
    (hLoc : f.locals = #[(v0, t0), (v1, t1), (v2, t2), (v3, t3)]) :
    ∃ k0 k1 k2 k3, k.locals = #[(v0, k0), (v1, k1), (v2, k2), (v3, k3)] := by
  have hS := same.locals
  rw [hLoc] at hS
  cases hKL : k.locals.toList with
  | nil => simp [Linker.slots, hKL] at hS
  | cons p0 r0 =>
    cases r0 with
    | nil => simp [Linker.slots, hKL] at hS
    | cons p1 r1 =>
      cases r1 with
      | nil => simp [Linker.slots, hKL] at hS
      | cons p2 r2 =>
        cases r2 with
        | nil => simp [Linker.slots, hKL] at hS
        | cons p3 r3 =>
          cases r3 with
          | cons _ _ => simp [Linker.slots, hKL] at hS
          | nil =>
            simp only [Linker.slots, List.toList_toArray, hKL, List.map_cons, List.map_nil,
              List.cons.injEq, Prod.mk.injEq, and_true] at hS
            refine ⟨p0.2, p1.2, p2.2, p3.2, ?_⟩
            apply Array.toList_inj.mp
            rw [hKL, List.toList_toArray]
            rcases p0 with ⟨_, _⟩; rcases p1 with ⟨_, _⟩; rcases p2 with ⟨_, _⟩; rcases p3 with ⟨_, _⟩
            simp [← hS.1.1, ← hS.2.1.1, ← hS.2.2.1.1, ← hS.2.2.2.1]

private theorem same_eq_of_locals_eq {f k : Fir.Wasm.Function}
    (same : Same f k) (hLoc : k.locals = f.locals) : k = f := by
  cases f; cases k
  cases same.name; cases same.params; cases same.results; cases hLoc; cases same.body; rfl

private theorem popKinds_uint32_singleton {nm : Name} {rest : List AbiKind} {kind : AbiKind}
    {out : List AbiKind}
    (h : Fir.Wasm.popKinds nm (rest ++ [.uint32]) [kind] = .ok out) :
    kind = .uint32 ∧ out = rest := by
  unfold Fir.Wasm.popKinds at h
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
    List.take_left, List.drop_left, Fir.Wasm.stackMatches, List.zip_cons_cons, List.zip_nil_right,
    List.all_cons, List.all_nil, Bool.and_true, beq_self_eq_true, Bool.true_and,
    Nat.not_lt_of_ge (Nat.le_add_left 1 rest.length), ↓reduceIte,
    Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · rename_i hC
    cases h
    exact ⟨uint32_leanCompatible_eq hC, rfl⟩
  · cases h

private theorem check_localSet_uint32 {ctx : Fir.Wasm.CheckContext} {v : FVarId} {kind : AbiKind}
    {pre : List AbiKind} {rest : List Fir.Wasm.Instruction} {flow : Fir.Wasm.Flow}
    (hLoc : ctx.localKind? v = some kind)
    (hChk : Fir.Wasm.checkInstructions ctx (some (pre ++ [.uint32])) (.localSet v :: rest) = .ok flow) :
    kind = .uint32 ∧ ∃ flow', Fir.Wasm.checkInstructions ctx (some pre) rest = .ok flow' := by
  rw [Fir.Wasm.checkInstructions_cons] at hChk
  obtain ⟨f1, h1, h2⟩ := Linker.bind_ok hChk
  obtain ⟨f2, hRest, hEq⟩ := Linker.bind_ok h2
  simp only [Fir.Wasm.checkInstruction, hLoc, Option.mapM_some,
    Bind.bind, Except.bind, Pure.pure, Except.pure] at h1
  cases hPop : Fir.Wasm.popKinds ctx.function.name (pre ++ [.uint32]) [kind] with
  | error e => rw [hPop] at h1; cases h1
  | ok out =>
    rw [hPop] at h1; cases h1
    obtain ⟨rfl, rfl⟩ := popKinds_uint32_singleton hPop
    exact ⟨rfl, f2, hRest⟩

private theorem callSignature_of_closed_mem {m : Fir.Wasm.Module} {g : Fir.Wasm.Function}
    (valid : Fir.Wasm.validateModule m = .ok ()) (closed : m.imports = #[])
    (mem : g ∈ m.functions) :
    ({ module := m, function := g, locals := [] } : Fir.Wasm.CheckContext).callSignature? (.declaration g.name) =
      some g.signature := by
  obtain ⟨j, hFind, hAtJ, _⟩ := Linker.find_name valid mem
  have hUniq : ∀ h ∈ m.functions, h.name = g.name → h = g := by
    intro h hMem hEq
    obtain ⟨i, hFi, hAtI, _⟩ := Linker.find_name valid hMem
    rw [hEq] at hFi
    have := Option.some.inj (hFi.symm.trans hFind)
    subst this
    exact Option.some.inj (hAtI.symm.trans hAtJ)
  unfold Fir.Wasm.CheckContext.callSignature? Fir.Wasm.Module.callSignature?
  simp only [closed, Array.find?_empty]
  cases hF : m.functions.find? (fun (f : Fir.Wasm.Function) => f.name == g.name) with
  | none =>
    have := Array.find?_eq_none.mp hF g mem
    simp at this
  | some h =>
    have hEq := hUniq h (Array.mem_of_find?_eq_some hF)
      (eq_of_beq (Array.find?_some (p := fun (f : Fir.Wasm.Function) => f.name == g.name) hF))
    subst hEq
    rfl

private theorem callSignature_eq_of_same {m : Fir.Wasm.Module} {k g f : Fir.Wasm.Function}
    (valid : Fir.Wasm.validateModule m = .ok ()) (closed : m.imports = #[])
    (mem : g ∈ m.functions) (same : Same f g) :
    ({ module := m, function := k, locals := (k.params ++ k.locals).toList } : Fir.Wasm.CheckContext).callSignature?
      (.declaration f.name) = some f.signature := by
  have h1 := callSignature_of_closed_mem valid closed mem
  have hSig : g.signature = f.signature := by
    simp only [Fir.Wasm.Function.signature, same.params, same.results]
  simpa [Fir.Wasm.CheckContext.callSignature?, same.name, hSig] using h1

private theorem check_ifElse_else {ctx : Fir.Wasm.CheckContext} {v : FVarId}
    {thenB elseB : List Fir.Wasm.Instruction} {flow : Fir.Wasm.Flow}
    (hV : ctx.localKind? v = some .tobject)
    (hChk : Fir.Wasm.checkInstructions ctx (some [])
      [.localGet v, .i32Const .uint32 1, .i32And, .ifElse thenB elseB] = .ok flow) :
    ∃ flowE, Fir.Wasm.checkInstructions ctx (some []) elseB = .ok flowE := by
  rw [Fir.Wasm.checkInstructions_cons] at hChk
  obtain ⟨_, s1, hChk⟩ := Linker.bind_ok hChk; obtain ⟨_, hChk, _⟩ := Linker.bind_ok hChk
  simp only [Fir.Wasm.checkInstruction, hV, Option.mapM_some, Option.map_some, Pure.pure, Except.pure, List.nil_append] at s1; cases s1
  rw [Fir.Wasm.checkInstructions_cons] at hChk
  obtain ⟨_, s2, hChk⟩ := Linker.bind_ok hChk; obtain ⟨_, hChk, _⟩ := Linker.bind_ok hChk
  simp only [Fir.Wasm.checkInstruction, AbiKind.valueType,
    show (Fir.Wasm.ValueType.i32 == Fir.Wasm.ValueType.i32) = true from rfl,
    ↓reduceIte, Option.map_some, Pure.pure, Except.pure, List.cons_append, List.nil_append] at s2; cases s2
  rw [Fir.Wasm.checkInstructions_cons] at hChk
  obtain ⟨_, s3, hChk⟩ := Linker.bind_ok hChk; obtain ⟨_, hChk, _⟩ := Linker.bind_ok hChk
  simp only [Fir.Wasm.checkInstruction, checkBinaryPhysical, AbiKind.valueType,
    show (Fir.Wasm.ValueType.i32 == Fir.Wasm.ValueType.i32) = true from rfl,
    Option.mapM_some, Option.map_some, Bind.bind, Except.bind, Pure.pure, Except.pure,
    List.length_cons, List.length_nil, show 0 + 1 + 1 - 2 = 0 from rfl,
    List.take_zero, List.drop_zero, List.nil_append, ↓reduceIte] at s3; cases s3
  rw [Fir.Wasm.checkInstructions_cons] at hChk
  obtain ⟨_, s4, _⟩ := Linker.bind_ok hChk
  simp only [Fir.Wasm.checkInstruction, Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
    AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
    Option.mapM_some, Option.map_some, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Functor.map, Except.map,
    List.length_cons, List.length_nil, show 0 + 1 - 1 = 0 from rfl, Nat.lt_irrefl,
    List.take_zero, List.drop_zero,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    show (0 + 1 == 0 + 1) = true from rfl, show (AbiKind.uint32 == AbiKind.uint32) = true from rfl,
    Bool.true_or, Bool.true_and, Bool.and_true, ↓reduceIte] at s4
  cases hThen : Fir.Wasm.checkInstructions ctx (some []) thenB with
  | error e => rw [hThen] at s4; cases s4
  | ok fT =>
    rw [hThen] at s4
    cases hElse : Fir.Wasm.checkInstructions ctx (some []) elseB with
    | error e => rw [hElse] at s4; cases s4
    | ok fE => exact ⟨fE, rfl⟩

private theorem exact_of_same_limb {m : Fir.Wasm.Module} {f k : Fir.Wasm.Function}
    (valid : Fir.Wasm.validateModule m = .ok ()) (memK : k ∈ m.functions) (same : Same f k)
    (hF : f = ResidentBigNumeric.naturalLowFunction ∨ f = ResidentBigNumeric.naturalHighFunction ∨
          f = ResidentBigNumeric.integerLowFunction ∨ f = ResidentBigNumeric.integerHighFunction) :
    k = f := by
  have hLocF : f.locals = #[(⟨`scaledValue⟩, .uint32)] := by
    rcases hF with rfl | rfl | rfl | rfl <;> rfl
  have hParF : f.params = #[(⟨`value⟩, .tobject), (⟨`index⟩, .uint32)] := by
    rcases hF with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨kind, hKL⟩ := same_singleton_local same hLocF
  obtain ⟨flow, hChk⟩ := checkInstructions_of_mem_valid valid memK
  have hLocs : (k.params ++ k.locals).toList =
      [(⟨`value⟩, .tobject), (⟨`index⟩, .uint32), (⟨`scaledValue⟩, kind)] := by
    rw [same.params, hParF, hKL]; rfl
  rw [same.body] at hChk
  have hBodyEq : ∃ thenB tailE, f.body =
      [.localGet ⟨`value⟩, .i32Const .uint32 1, .i32And,
       .ifElse thenB (.localGet ⟨`index⟩ :: .localGet ⟨`index⟩ :: .i32Add :: .localSet ⟨`scaledValue⟩ :: tailE)] := by
    rcases hF with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  obtain ⟨thenB, tailE, hB⟩ := hBodyEq
  rw [hB] at hChk
  have hV : ({ module := m, function := k, locals := (k.params ++ k.locals).toList } : Fir.Wasm.CheckContext).localKind? ⟨`value⟩ = some .tobject := by
    simp [Fir.Wasm.CheckContext.localKind?, hLocs]; rfl
  have hIdx : ({ module := m, function := k, locals := (k.params ++ k.locals).toList } : Fir.Wasm.CheckContext).localKind? ⟨`index⟩ = some .uint32 := by
    simp [Fir.Wasm.CheckContext.localKind?, hLocs]; rfl
  have hSc : ({ module := m, function := k, locals := (k.params ++ k.locals).toList } : Fir.Wasm.CheckContext).localKind? ⟨`scaledValue⟩ = some kind := by
    simp [Fir.Wasm.CheckContext.localKind?, hLocs]; rfl
  obtain ⟨fE, hElse⟩ := check_ifElse_else hV hChk
  rw [Fir.Wasm.checkInstructions_cons] at hElse
  obtain ⟨_, h1, hElse⟩ := Linker.bind_ok hElse
  obtain ⟨_, hElse, _⟩ := Linker.bind_ok hElse
  simp only [Fir.Wasm.checkInstruction, hIdx, Option.mapM_some, Pure.pure, Except.pure] at h1; cases h1
  rw [Fir.Wasm.checkInstructions_cons] at hElse
  obtain ⟨_, h2, hElse⟩ := Linker.bind_ok hElse
  obtain ⟨_, hElse, _⟩ := Linker.bind_ok hElse
  simp only [Fir.Wasm.checkInstruction, hIdx, Option.mapM_some, Pure.pure, Except.pure] at h2; cases h2
  rw [Fir.Wasm.checkInstructions_cons] at hElse
  obtain ⟨_, h3, hElse⟩ := Linker.bind_ok hElse
  obtain ⟨_, hElse, _⟩ := Linker.bind_ok hElse
  simp only [Fir.Wasm.checkInstruction, checkBinaryPhysical, Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
    AbiKind.valueType, Bind.bind, Except.bind, Pure.pure, Except.pure,
    List.length_cons, List.length_nil, List.take_zero, List.drop_zero, ↓reduceIte] at h3; cases h3
  obtain ⟨rfl, _⟩ := check_localSet_uint32 (pre := []) hSc (by simpa using hElse)
  exact same_eq_of_locals_eq same (hKL.trans hLocF.symm)

private theorem exact_of_same_validate {m : Fir.Wasm.Module} {f k vc : Fir.Wasm.Function}
    (valid : Fir.Wasm.validateModule m = .ok ()) (closed : m.imports = #[])
    (memK : k ∈ m.functions) (same : Same f k)
    (memVC : vc ∈ m.functions) (sameVC : Same ResidentBigNumeric.validateCommonFunction vc)
    (hF : f = ResidentBigNumeric.validateNaturalFunction ∨ f = ResidentBigNumeric.validateIntegerFunction) :
    k = f := by
  have hLocF : f.locals = #[(⟨`countValue⟩, .uint32)] := by rcases hF with rfl | rfl <;> rfl
  have hParF : f.params = #[(⟨`value⟩, .tobject)] := by rcases hF with rfl | rfl <;> rfl
  obtain ⟨kind, hKL⟩ := same_singleton_local same hLocF
  obtain ⟨flow, hChk⟩ := checkInstructions_of_mem_valid valid memK
  have hLocs : (k.params ++ k.locals).toList =
      [(⟨`value⟩, .tobject), (⟨`countValue⟩, kind)] := by
    rw [same.params, hParF, hKL]; rfl
  rw [same.body] at hChk
  have hBodyEq : ∃ thenB tailE, f.body =
      [.localGet ⟨`value⟩, .i32Const .uint32 1, .i32And,
       .ifElse thenB (.localGet ⟨`value⟩ :: .call (.declaration ResidentBigNumeric.validateCommonName) ::
         .localSet ⟨`countValue⟩ :: tailE)] := by
    rcases hF with rfl | rfl <;> exact ⟨_, _, rfl⟩
  obtain ⟨thenB, tailE, hB⟩ := hBodyEq
  rw [hB] at hChk
  have hV : ({ module := m, function := k, locals := (k.params ++ k.locals).toList } : Fir.Wasm.CheckContext).localKind? ⟨`value⟩ = some .tobject := by
    simp [Fir.Wasm.CheckContext.localKind?, hLocs]; rfl
  have hCnt : ({ module := m, function := k, locals := (k.params ++ k.locals).toList } : Fir.Wasm.CheckContext).localKind? ⟨`countValue⟩ = some kind := by
    simp [Fir.Wasm.CheckContext.localKind?, hLocs]; rfl
  have hSigVC : ({ module := m, function := k, locals := (k.params ++ k.locals).toList } : Fir.Wasm.CheckContext).callSignature?
      (.declaration ResidentBigNumeric.validateCommonName) =
      some { params := #[.tobject], results := #[.uint32] } := by
    simpa [Fir.Wasm.Function.signature, ResidentBigNumeric.validateCommonFunction] using
      callSignature_eq_of_same (k := k) valid closed memVC sameVC
  obtain ⟨fE, hElse⟩ := check_ifElse_else hV hChk
  rw [Fir.Wasm.checkInstructions_cons] at hElse
  obtain ⟨_, h1, hElse⟩ := Linker.bind_ok hElse
  obtain ⟨_, hElse, _⟩ := Linker.bind_ok hElse
  simp only [Fir.Wasm.checkInstruction, hV, Option.mapM_some, Pure.pure, Except.pure] at h1; cases h1
  rw [Fir.Wasm.checkInstructions_cons] at hElse
  obtain ⟨_, h2, hElse⟩ := Linker.bind_ok hElse
  obtain ⟨_, hElse, _⟩ := Linker.bind_ok hElse
  simp only [Fir.Wasm.checkInstruction, hSigVC,
    Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
    AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
    Option.mapM_some, Bind.bind, Except.bind, Pure.pure, Except.pure,
    List.toList_toArray, List.length_cons, List.length_nil, List.nil_append,
    List.take_zero, List.drop_zero,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, ↓reduceIte] at h2
  cases h2
  obtain ⟨rfl, _⟩ := check_localSet_uint32 (pre := []) hCnt (by simpa using hElse)
  exact same_eq_of_locals_eq same (hKL.trans hLocF.symm)

private theorem exact_of_same_magnitudeLimb {m : Fir.Wasm.Module} {f k mc : Fir.Wasm.Function}
    (valid : Fir.Wasm.validateModule m = .ok ()) (closed : m.imports = #[])
    (memK : k ∈ m.functions) (same : Same f k)
    (memMC : mc ∈ m.functions) (sameMC : Same ResidentBigNumeric.magnitudeCountFunction mc)
    (hF : f = ResidentBigNumeric.magnitudeLowFunction ∨ f = ResidentBigNumeric.magnitudeHighFunction) :
    k = f := by
  have hLocF : f.locals = #[(⟨`countValue⟩, .uint32)] := by rcases hF with rfl | rfl <;> rfl
  have hParF : f.params = #[(⟨`value⟩, .tobject), (⟨`flavor⟩, .uint32), (⟨`index⟩, .uint32)] := by
    rcases hF with rfl | rfl <;> rfl
  obtain ⟨kind, hKL⟩ := same_singleton_local same hLocF
  obtain ⟨flow, hChk⟩ := checkInstructions_of_mem_valid valid memK
  have hLocs : (k.params ++ k.locals).toList =
      [(⟨`value⟩, .tobject), (⟨`flavor⟩, .uint32), (⟨`index⟩, .uint32), (⟨`countValue⟩, kind)] := by
    rw [same.params, hParF, hKL]; rfl
  rw [same.body] at hChk
  have hBodyEq : ∃ tailB, f.body =
      .localGet ⟨`value⟩ :: .localGet ⟨`flavor⟩ ::
      .call (.declaration ResidentBigNumeric.magnitudeCountName) ::
      .localSet ⟨`countValue⟩ :: tailB := by
    rcases hF with rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨tailB, hB⟩ := hBodyEq
  rw [hB] at hChk
  let ctx : Fir.Wasm.CheckContext :=
    { module := m, function := k, locals := (k.params ++ k.locals).toList }
  change Fir.Wasm.checkInstructions ctx (some []) _ = .ok flow at hChk
  have hV : ctx.localKind? ⟨`value⟩ = some .tobject := by
    simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl
  have hFl : ctx.localKind? ⟨`flavor⟩ = some .uint32 := by
    simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl
  have hCnt : ctx.localKind? ⟨`countValue⟩ = some kind := by
    simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl
  have hSigMC : ctx.callSignature? (.declaration ResidentBigNumeric.magnitudeCountName) =
      some { params := #[.tobject, .uint32], results := #[.uint32] } := by
    simpa [ctx, Fir.Wasm.CheckContext.callSignature?, Fir.Wasm.Function.signature,
      ResidentBigNumeric.magnitudeCountFunction] using
      callSignature_eq_of_same (k := k) valid closed memMC sameMC
  rw [Fir.Wasm.checkInstructions_cons] at hChk
  obtain ⟨_, s1, hChk⟩ := Linker.bind_ok hChk; obtain ⟨_, hChk, _⟩ := Linker.bind_ok hChk
  simp only [Fir.Wasm.checkInstruction, hV, Option.mapM_some, Pure.pure, Except.pure] at s1; cases s1
  rw [Fir.Wasm.checkInstructions_cons] at hChk
  obtain ⟨_, s2, hChk⟩ := Linker.bind_ok hChk; obtain ⟨_, hChk, _⟩ := Linker.bind_ok hChk
  simp only [Fir.Wasm.checkInstruction, hFl, Option.mapM_some, Pure.pure, Except.pure] at s2; cases s2
  rw [Fir.Wasm.checkInstructions_cons] at hChk
  obtain ⟨_, s3, hChk⟩ := Linker.bind_ok hChk; obtain ⟨_, hChk, _⟩ := Linker.bind_ok hChk
  simp only [Fir.Wasm.checkInstruction, hSigMC, Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
    AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
    Option.mapM_some, Bind.bind, Except.bind, Pure.pure, Except.pure,
    List.toList_toArray, List.length_cons, List.length_nil, List.nil_append,
    List.take_zero, List.drop_zero,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, ↓reduceIte] at s3; cases s3
  obtain ⟨rfl, _⟩ := check_localSet_uint32 (pre := []) hCnt (by simpa using hChk)
  exact same_eq_of_locals_eq same (hKL.trans hLocF.symm)

private theorem exact_of_same_compareAt {m : Fir.Wasm.Module} {k ml mh : Fir.Wasm.Function}
    (valid : Fir.Wasm.validateModule m = .ok ()) (closed : m.imports = #[])
    (memK : k ∈ m.functions) (same : Same ResidentBigNumeric.compareAtFunction k)
    (memML : ml ∈ m.functions) (sameML : Same ResidentBigNumeric.magnitudeLowFunction ml)
    (memMH : mh ∈ m.functions) (sameMH : Same ResidentBigNumeric.magnitudeHighFunction mh) :
    k = ResidentBigNumeric.compareAtFunction := by
  have hLocF : ResidentBigNumeric.compareAtFunction.locals =
      #[(⟨`leftLowValue⟩, .uint32), (⟨`leftHighValue⟩, .uint32),
        (⟨`rightLowValue⟩, .uint32), (⟨`rightHighValue⟩, .uint32)] := rfl
  obtain ⟨k0, k1, k2, k3, hKL⟩ := same_four_locals same hLocF
  obtain ⟨flow, hChk⟩ := checkInstructions_of_mem_valid valid memK
  have hLocs : (k.params ++ k.locals).toList =
      [(⟨`left⟩, .tobject), (⟨`leftFlavor⟩, .uint32),
       (⟨`right⟩, .tobject), (⟨`rightFlavor⟩, .uint32), (⟨`index⟩, .uint32),
       (⟨`leftLowValue⟩, k0), (⟨`leftHighValue⟩, k1),
       (⟨`rightLowValue⟩, k2), (⟨`rightHighValue⟩, k3)] := by
    rw [same.params, hKL]; rfl
  rw [same.body] at hChk
  unfold ResidentBigNumeric.compareAtFunction at hChk
  dsimp only at hChk
  rw [Fir.Wasm.checkInstructions_cons] at hChk
  obtain ⟨_, hLoop, _⟩ := Linker.bind_ok hChk
  simp only [ResidentBigNumeric.compareAtFunction, Fir.Wasm.checkInstruction,
    Bind.bind, Except.bind, Pure.pure, Except.pure, List.any_nil, Bool.false_eq_true, ↓reduceIte] at hLoop
  obtain ⟨_, hBody, _⟩ := Linker.bind_ok hLoop
  let ctx : Fir.Wasm.CheckContext :=
    { module := m, function := k, locals := (k.params ++ k.locals).toList,
      labels := [{ fvarId := ⟨`compareAtLoop⟩, stack? := some [] }] }
  have hSigML : ctx.callSignature? (.declaration ResidentBigNumeric.magnitudeLowName) =
      some { params := #[.tobject, .uint32, .uint32], results := #[.uint32] } := by
    simpa [ctx, Fir.Wasm.CheckContext.callSignature?, Fir.Wasm.Function.signature,
      ResidentBigNumeric.magnitudeLowFunction, magnitudeLimbFunction] using
      callSignature_eq_of_same (k := k) valid closed memML sameML
  have hSigMH : ctx.callSignature? (.declaration ResidentBigNumeric.magnitudeHighName) =
      some { params := #[.tobject, .uint32, .uint32], results := #[.uint32] } := by
    simpa [ctx, Fir.Wasm.CheckContext.callSignature?, Fir.Wasm.Function.signature,
      ResidentBigNumeric.magnitudeHighFunction, magnitudeLimbFunction] using
      callSignature_eq_of_same (k := k) valid closed memMH sameMH
  have hStepLoad : ∀ (v fl loc : FVarId) (lk : AbiKind) (calleeName : Name)
      (rest : List Fir.Wasm.Instruction) (flw : Fir.Wasm.Flow),
      ctx.localKind? v = some .tobject →
      ctx.localKind? fl = some .uint32 →
      ctx.localKind? ⟨`index⟩ = some .uint32 →
      ctx.localKind? loc = some lk →
      ctx.callSignature? (.declaration calleeName) = some { params := #[.tobject, .uint32, .uint32], results := #[.uint32] } →
      Fir.Wasm.checkInstructions ctx (some [])
        (.localGet v :: .localGet fl :: .localGet ⟨`index⟩ :: .call (.declaration calleeName) :: .localSet loc :: rest) = .ok flw →
      lk = .uint32 ∧ ∃ flw', Fir.Wasm.checkInstructions ctx (some []) rest = .ok flw' := by
    intro v fl loc lk calleeName rest flw hv hfl hix hlk hsig hc
    rw [Fir.Wasm.checkInstructions_cons] at hc; obtain ⟨_, s1, hc⟩ := Linker.bind_ok hc; obtain ⟨_, hc, _⟩ := Linker.bind_ok hc
    simp only [Fir.Wasm.checkInstruction, hv, Option.mapM_some, Pure.pure, Except.pure] at s1; cases s1
    rw [Fir.Wasm.checkInstructions_cons] at hc; obtain ⟨_, s2, hc⟩ := Linker.bind_ok hc; obtain ⟨_, hc, _⟩ := Linker.bind_ok hc
    simp only [Fir.Wasm.checkInstruction, hfl, Option.mapM_some, Pure.pure, Except.pure] at s2; cases s2
    rw [Fir.Wasm.checkInstructions_cons] at hc; obtain ⟨_, s3, hc⟩ := Linker.bind_ok hc; obtain ⟨_, hc, _⟩ := Linker.bind_ok hc
    simp only [Fir.Wasm.checkInstruction, hix, Option.mapM_some, Pure.pure, Except.pure] at s3; cases s3
    rw [Fir.Wasm.checkInstructions_cons] at hc; obtain ⟨_, s4, hc⟩ := Linker.bind_ok hc; obtain ⟨_, hc, _⟩ := Linker.bind_ok hc
    simp only [Fir.Wasm.checkInstruction, hsig, Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
      AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
      Option.mapM_some, Bind.bind, Except.bind, Pure.pure, Except.pure,
      List.toList_toArray, List.length_cons, List.length_nil, List.nil_append,
      List.take_zero, List.drop_zero,
      List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, ↓reduceIte] at s4; cases s4
    exact check_localSet_uint32 (pre := []) hlk (by simpa using hc)
  have hBody' : Fir.Wasm.checkInstructions ctx (some [])
      (.localGet ⟨`left⟩ :: .localGet ⟨`leftFlavor⟩ :: .localGet ⟨`index⟩ ::
       .call (.declaration ResidentBigNumeric.magnitudeLowName) :: .localSet ⟨`leftLowValue⟩ ::
       .localGet ⟨`left⟩ :: .localGet ⟨`leftFlavor⟩ :: .localGet ⟨`index⟩ ::
       .call (.declaration ResidentBigNumeric.magnitudeHighName) :: .localSet ⟨`leftHighValue⟩ ::
       .localGet ⟨`right⟩ :: .localGet ⟨`rightFlavor⟩ :: .localGet ⟨`index⟩ ::
       .call (.declaration ResidentBigNumeric.magnitudeLowName) :: .localSet ⟨`rightLowValue⟩ ::
       .localGet ⟨`right⟩ :: .localGet ⟨`rightFlavor⟩ :: .localGet ⟨`index⟩ ::
       .call (.declaration ResidentBigNumeric.magnitudeHighName) :: .localSet ⟨`rightHighValue⟩ :: _) = .ok _ := hBody
  obtain ⟨rfl, _, hB1⟩ := hStepLoad ⟨`left⟩ ⟨`leftFlavor⟩ ⟨`leftLowValue⟩ k0
    ResidentBigNumeric.magnitudeLowName _ _
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl) hSigML hBody'
  obtain ⟨rfl, _, hB2⟩ := hStepLoad ⟨`left⟩ ⟨`leftFlavor⟩ ⟨`leftHighValue⟩ k1
    ResidentBigNumeric.magnitudeHighName _ _
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl) hSigMH hB1
  obtain ⟨rfl, _, hB3⟩ := hStepLoad ⟨`right⟩ ⟨`rightFlavor⟩ ⟨`rightLowValue⟩ k2
    ResidentBigNumeric.magnitudeLowName _ _
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl) hSigML hB2
  obtain ⟨rfl, _, _⟩ := hStepLoad ⟨`right⟩ ⟨`rightFlavor⟩ ⟨`rightHighValue⟩ k3
    ResidentBigNumeric.magnitudeHighName _ _
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl) hSigMH hB3
  exact same_eq_of_locals_eq same (hKL.trans hLocF.symm)

private theorem exact_of_same_compare {m : Fir.Wasm.Module} {k mc : Fir.Wasm.Function}
    (valid : Fir.Wasm.validateModule m = .ok ()) (closed : m.imports = #[])
    (memK : k ∈ m.functions) (same : Same ResidentBigNumeric.compareFunction k)
    (memMC : mc ∈ m.functions) (sameMC : Same ResidentBigNumeric.magnitudeCountFunction mc) :
    k = ResidentBigNumeric.compareFunction := by
  have hLocF : ResidentBigNumeric.compareFunction.locals =
      #[(⟨`leftCount⟩, .uint32), (⟨`rightCount⟩, .uint32)] := rfl
  have hKL : ∃ k0 k1, k.locals = #[(⟨`leftCount⟩, k0), (⟨`rightCount⟩, k1)] := by
    have hS := same.locals
    rw [hLocF] at hS
    cases hL : k.locals.toList with
    | nil => simp [Linker.slots, hL] at hS
    | cons p0 r0 =>
      cases r0 with
      | nil => simp [Linker.slots, hL] at hS
      | cons p1 r1 =>
        cases r1 with
        | cons _ _ => simp [Linker.slots, hL] at hS
        | nil =>
          simp only [Linker.slots, List.toList_toArray, hL, List.map_cons, List.map_nil,
            List.cons.injEq, Prod.mk.injEq, and_true] at hS
          refine ⟨p0.2, p1.2, ?_⟩
          apply Array.toList_inj.mp
          rw [hL, List.toList_toArray]
          rcases p0 with ⟨_, _⟩; rcases p1 with ⟨_, _⟩
          simp [← hS.1.1, ← hS.2.1]
  obtain ⟨k0, k1, hKL⟩ := hKL
  obtain ⟨flow, hChk⟩ := checkInstructions_of_mem_valid valid memK
  have hLocs : (k.params ++ k.locals).toList =
      [(⟨`left⟩, .tobject), (⟨`leftFlavor⟩, .uint32),
       (⟨`right⟩, .tobject), (⟨`rightFlavor⟩, .uint32),
       (⟨`leftCount⟩, k0), (⟨`rightCount⟩, k1)] := by
    rw [same.params, hKL]; rfl
  rw [same.body] at hChk
  let ctx : Fir.Wasm.CheckContext :=
    { module := m, function := k, locals := (k.params ++ k.locals).toList }
  change Fir.Wasm.checkInstructions ctx (some []) ResidentBigNumeric.compareFunction.body = .ok flow at hChk
  have hSigMC : ctx.callSignature? (.declaration ResidentBigNumeric.magnitudeCountName) =
      some { params := #[.tobject, .uint32], results := #[.uint32] } := by
    simpa [ctx, Fir.Wasm.CheckContext.callSignature?, Fir.Wasm.Function.signature,
      ResidentBigNumeric.magnitudeCountFunction] using
      callSignature_eq_of_same (k := k) valid closed memMC sameMC
  have hStepMC : ∀ (v fl loc : FVarId) (lk : AbiKind) (rest : List Fir.Wasm.Instruction) (flw : Fir.Wasm.Flow),
      ctx.localKind? v = some .tobject →
      ctx.localKind? fl = some .uint32 →
      ctx.localKind? loc = some lk →
      Fir.Wasm.checkInstructions ctx (some [])
        (.localGet v :: .localGet fl :: .call (.declaration ResidentBigNumeric.magnitudeCountName) :: .localSet loc :: rest) = .ok flw →
      lk = .uint32 ∧ ∃ flw', Fir.Wasm.checkInstructions ctx (some []) rest = .ok flw' := by
    intro v fl loc lk rest flw hv hfl hlk hc
    rw [Fir.Wasm.checkInstructions_cons] at hc; obtain ⟨_, s1, hc⟩ := Linker.bind_ok hc; obtain ⟨_, hc, _⟩ := Linker.bind_ok hc
    simp only [Fir.Wasm.checkInstruction, hv, Option.mapM_some, Pure.pure, Except.pure] at s1; cases s1
    rw [Fir.Wasm.checkInstructions_cons] at hc; obtain ⟨_, s2, hc⟩ := Linker.bind_ok hc; obtain ⟨_, hc, _⟩ := Linker.bind_ok hc
    simp only [Fir.Wasm.checkInstruction, hfl, Option.mapM_some, Pure.pure, Except.pure] at s2; cases s2
    rw [Fir.Wasm.checkInstructions_cons] at hc; obtain ⟨_, s3, hc⟩ := Linker.bind_ok hc; obtain ⟨_, hc, _⟩ := Linker.bind_ok hc
    simp only [Fir.Wasm.checkInstruction, hSigMC, Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
      AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
      Option.mapM_some, Bind.bind, Except.bind, Pure.pure, Except.pure,
      List.toList_toArray, List.length_cons, List.length_nil, List.nil_append,
      List.take_zero, List.drop_zero,
      List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, ↓reduceIte] at s3; cases s3
    exact check_localSet_uint32 (pre := []) hlk (by simpa using hc)
  have hBody' : Fir.Wasm.checkInstructions ctx (some [])
      (.localGet ⟨`left⟩ :: .localGet ⟨`leftFlavor⟩ ::
       .call (.declaration ResidentBigNumeric.magnitudeCountName) :: .localSet ⟨`leftCount⟩ ::
       .localGet ⟨`right⟩ :: .localGet ⟨`rightFlavor⟩ ::
       .call (.declaration ResidentBigNumeric.magnitudeCountName) :: .localSet ⟨`rightCount⟩ :: _) = .ok flow := hChk
  obtain ⟨rfl, _, hB1⟩ := hStepMC ⟨`left⟩ ⟨`leftFlavor⟩ ⟨`leftCount⟩ k0 _ _
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl) hBody'
  obtain ⟨rfl, _, _⟩ := hStepMC ⟨`right⟩ ⟨`rightFlavor⟩ ⟨`rightCount⟩ k1 _ _
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl)
    (by simp [ctx, Fir.Wasm.CheckContext.localKind?, hLocs]; rfl) hB1
  exact same_eq_of_locals_eq same (hKL.trans hLocF.symm)

private theorem helperEntry_of_adapt
    {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {f k : Fir.Wasm.Function}
    (d : Decoded linked bytes rows decoded)
    (memK : k ∈ linked.functions) (same : Same f k)
    (adapt : ∀ gk, FirTalos.function linked k = .ok gk → FirTalos.function linked f = .ok gk) :
    ∃ (idx : Nat) (fn : Wasm.Function),
      FirTalos.callIndex? linked (.declaration f.name) = some idx ∧
      FirTalos.function linked f = .ok fn ∧
      (translated linked rows).imports[idx]? = none ∧
      (translated linked rows).funcs[idx - (translated linked rows).imports.length]? = some fn := by
  obtain ⟨idx, hFind, hAt, _⟩ := Linker.find_name d.valid memK
  rw [same.name] at hFind
  have hCall : FirTalos.callIndex? linked (.declaration f.name) = some idx := by
    simp [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?,
      d.closed, hFind]
  obtain ⟨fn, hRow, hAdaptK⟩ := list_mapM_getElem? d.translated (Array.getElem?_toList.trans hAt)
  have hImpNil : (translated linked rows).imports = [] := by simp [translated, d.closed]
  exact ⟨idx, fn, hCall, adapt fn hAdaptK, by rw [hImpNil]; rfl, by simpa [translated, d.closed, hImpNil] using hRow⟩

private theorem helperEntry_of_ret
    {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {f : Fir.Wasm.Function}
    (d : Decoded linked bytes rows decoded)
    (kept : Kept linked.functions decisionHelpers)
    (memDec : f ∈ decisionHelpers)
    (hRet : f.body.getLast? = some .ret)
    (there : ∃ h ∈ linked.functions, h.name = f.name) :
    ∃ (idx : Nat) (fn : Wasm.Function),
      FirTalos.callIndex? linked (.declaration f.name) = some idx ∧
      FirTalos.function linked f = .ok fn ∧
      (translated linked rows).imports[idx]? = none ∧
      (translated linked rows).funcs[idx - (translated linked rows).imports.length]? = some fn := by
  obtain ⟨k, memK, same⟩ := kept f memDec there
  exact helperEntry_of_adapt d memK same (fun gk hAd =>
    function_of_same_last_ret d.valid memK same hAd hRet)

private theorem helperEntry_of_noLocals
    {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {f : Fir.Wasm.Function}
    (d : Decoded linked bytes rows decoded)
    (kept : Kept linked.functions decisionHelpers)
    (memDec : f ∈ decisionHelpers)
    (hNoLoc : f.locals = #[])
    (there : ∃ h ∈ linked.functions, h.name = f.name) :
    ∃ (idx : Nat) (fn : Wasm.Function),
      FirTalos.callIndex? linked (.declaration f.name) = some idx ∧
      FirTalos.function linked f = .ok fn ∧
      (translated linked rows).imports[idx]? = none ∧
      (translated linked rows).funcs[idx - (translated linked rows).imports.length]? = some fn := by
  obtain ⟨k, memK, same⟩ := kept f memDec there
  have hKL : k.locals = #[] := by
    have hS := same.locals
    rw [hNoLoc] at hS
    cases hL : k.locals.toList with
    | nil => exact Array.toList_inj.mp (by simpa using hL)
    | cons _ _ => simp [Linker.slots, hL] at hS
  have hEq : k = f := same_eq_of_locals_eq same (hKL.trans hNoLoc.symm)
  subst hEq
  exact helperEntry_of_adapt d memK (Same.refl k) (fun _ h => h)

private theorem callee_trans
    {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    (kept : Kept linked.functions decisionHelpers)
    (f : Fir.Wasm.Function) {callee : Name}
    (memDec : f ∈ decisionHelpers)
    (there : ∃ h ∈ linked.functions, h.name = f.name)
    (calls : .declaration callee ∈ Linker.targets f.body) :
    ∃ g ∈ linked.functions, g.name = callee := by
  obtain ⟨k, memK, same⟩ := kept f memDec there
  exact callee_of_mem_closed d memK (same.body ▸ calls)

private theorem compareCoreInstalled_of_compare
    {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    (kept : Kept linked.functions decisionHelpers)
    (hasVC : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.validateCommonName)
    (hasCmp : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.compareName) :
    Nonempty (CompareCoreInstalled linked (translated linked rows)) := by
  have hMC : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.magnitudeCountName :=
    callee_trans d kept ResidentBigNumeric.compareFunction (by simp [decisionHelpers, decisionInternalHelpers])
      hasCmp (by decide +kernel)
  have hCmpAt : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.compareAtName :=
    callee_trans d kept ResidentBigNumeric.compareFunction (by simp [decisionHelpers, decisionInternalHelpers])
      hasCmp (by decide +kernel)
  have hML : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.magnitudeLowName :=
    callee_trans d kept ResidentBigNumeric.compareAtFunction (by simp [decisionHelpers, decisionInternalHelpers])
      hCmpAt (by decide +kernel)
  have hMH : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.magnitudeHighName :=
    callee_trans d kept ResidentBigNumeric.compareAtFunction (by simp [decisionHelpers, decisionInternalHelpers])
      hCmpAt (by decide +kernel)
  have hNC : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.naturalCountName :=
    callee_trans d kept ResidentBigNumeric.magnitudeCountFunction (by simp [decisionHelpers, decisionInternalHelpers])
      hMC (by decide +kernel)
  have hIC : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.integerCountName :=
    callee_trans d kept ResidentBigNumeric.magnitudeCountFunction (by simp [decisionHelpers, decisionInternalHelpers])
      hMC (by decide +kernel)
  have hNL : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.naturalLowName :=
    callee_trans d kept ResidentBigNumeric.magnitudeLowFunction (by simp [decisionHelpers, decisionInternalHelpers])
      hML (by decide +kernel)
  have hIL : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.integerLowName :=
    callee_trans d kept ResidentBigNumeric.magnitudeLowFunction (by simp [decisionHelpers, decisionInternalHelpers])
      hML (by decide +kernel)
  have hNH : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.naturalHighName :=
    callee_trans d kept ResidentBigNumeric.magnitudeHighFunction (by simp [decisionHelpers, decisionInternalHelpers])
      hMH (by decide +kernel)
  have hIH : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.integerHighName :=
    callee_trans d kept ResidentBigNumeric.magnitudeHighFunction (by simp [decisionHelpers, decisionInternalHelpers])
      hMH (by decide +kernel)
  obtain ⟨vcI, vcF, vcAt, vcAd, vcNI, vcIn⟩ :=
    helperEntry_of_ret (f := ResidentBigNumeric.validateCommonFunction)
      d kept (by simp [decisionHelpers, decisionInternalHelpers]) rfl hasVC
  obtain ⟨ncI, ncF, ncAt, ncAd, ncNI, ncIn⟩ :=
    helperEntry_of_noLocals (f := ResidentBigNumeric.naturalCountFunction)
      d kept (by simp [decisionHelpers, decisionInternalHelpers]) rfl hNC
  obtain ⟨kNL, mNL, sNL⟩ := kept ResidentBigNumeric.naturalLowFunction (by simp [decisionHelpers, decisionInternalHelpers]) hNL
  obtain ⟨nlI, nlF, nlAt, nlAd, nlNI, nlIn⟩ :=
    helperEntry_of_adapt d mNL sNL (by rw [exact_of_same_limb d.valid mNL sNL (Or.inl rfl)]; exact fun _ h => h)
  obtain ⟨kNH, mNH, sNH⟩ := kept ResidentBigNumeric.naturalHighFunction (by simp [decisionHelpers, decisionInternalHelpers]) hNH
  obtain ⟨nhI, nhF, nhAt, nhAd, nhNI, nhIn⟩ :=
    helperEntry_of_adapt d mNH sNH (by rw [exact_of_same_limb d.valid mNH sNH (Or.inr (Or.inl rfl))]; exact fun _ h => h)
  obtain ⟨icI, icF, icAt, icAd, icNI, icIn⟩ :=
    helperEntry_of_noLocals (f := ResidentBigNumeric.integerCountFunction)
      d kept (by simp [decisionHelpers, decisionInternalHelpers]) rfl hIC
  obtain ⟨kIL, mIL, sIL⟩ := kept ResidentBigNumeric.integerLowFunction (by simp [decisionHelpers, decisionInternalHelpers]) hIL
  obtain ⟨ilI, ilF, ilAt, ilAd, ilNI, ilIn⟩ :=
    helperEntry_of_adapt d mIL sIL (by rw [exact_of_same_limb d.valid mIL sIL (Or.inr (Or.inr (Or.inl rfl)))]; exact fun _ h => h)
  obtain ⟨kIH, mIH, sIH⟩ := kept ResidentBigNumeric.integerHighFunction (by simp [decisionHelpers, decisionInternalHelpers]) hIH
  obtain ⟨ihI, ihF, ihAt, ihAd, ihNI, ihIn⟩ :=
    helperEntry_of_adapt d mIH sIH (by rw [exact_of_same_limb d.valid mIH sIH (Or.inr (Or.inr (Or.inr rfl)))]; exact fun _ h => h)
  obtain ⟨mcI, mcF, mcAt, mcAd, mcNI, mcIn⟩ :=
    helperEntry_of_noLocals (f := ResidentBigNumeric.magnitudeCountFunction)
      d kept (by simp [decisionHelpers, decisionInternalHelpers]) rfl hMC
  obtain ⟨kMC, mMC, sMC⟩ := kept ResidentBigNumeric.magnitudeCountFunction (by simp [decisionHelpers, decisionInternalHelpers]) hMC
  obtain ⟨kML, mML, sML⟩ := kept ResidentBigNumeric.magnitudeLowFunction (by simp [decisionHelpers, decisionInternalHelpers]) hML
  obtain ⟨mlI, mlF, mlAt, mlAd, mlNI, mlIn⟩ :=
    helperEntry_of_adapt d mML sML
      (by rw [exact_of_same_magnitudeLimb d.valid d.closed mML sML mMC sMC (Or.inl rfl)]; exact fun _ h => h)
  obtain ⟨kMH, mMH, sMH⟩ := kept ResidentBigNumeric.magnitudeHighFunction (by simp [decisionHelpers, decisionInternalHelpers]) hMH
  obtain ⟨mhI, mhF, mhAt, mhAd, mhNI, mhIn⟩ :=
    helperEntry_of_adapt d mMH sMH
      (by rw [exact_of_same_magnitudeLimb d.valid d.closed mMH sMH mMC sMC (Or.inr rfl)]; exact fun _ h => h)
  obtain ⟨kCA, mCA, sCA⟩ := kept ResidentBigNumeric.compareAtFunction (by simp [decisionHelpers, decisionInternalHelpers]) hCmpAt
  obtain ⟨caI, caF, caAt, caAd, caNI, caIn⟩ :=
    helperEntry_of_adapt d mCA sCA (by rw [exact_of_same_compareAt d.valid d.closed mCA sCA mML sML mMH sMH]; exact fun _ h => h)
  obtain ⟨kCmp, mCmp, sCmp⟩ := kept ResidentBigNumeric.compareFunction (by simp [decisionHelpers, decisionInternalHelpers]) hasCmp
  obtain ⟨cI, cF, cAt, cAd, cNI, cIn⟩ :=
    helperEntry_of_adapt d mCmp sCmp
      (by rw [exact_of_same_compare d.valid d.closed mCmp sCmp mMC sMC]; exact fun _ h => h)
  exact ⟨{
    validateCommonIdx := vcI, validateCommonFn := vcF, validateCommonAt := vcAt,
    validateCommonAdapted := vcAd, validateCommonNotImport := vcNI, validateCommonInstalled := vcIn,
    naturalCountIdx := ncI, naturalCountFn := ncF, naturalCountAt := ncAt,
    naturalCountAdapted := ncAd, naturalCountNotImport := ncNI, naturalCountInstalled := ncIn,
    naturalLowIdx := nlI, naturalLowFn := nlF, naturalLowAt := nlAt,
    naturalLowAdapted := nlAd, naturalLowNotImport := nlNI, naturalLowInstalled := nlIn,
    naturalHighIdx := nhI, naturalHighFn := nhF, naturalHighAt := nhAt,
    naturalHighAdapted := nhAd, naturalHighNotImport := nhNI, naturalHighInstalled := nhIn,
    integerCountIdx := icI, integerCountFn := icF, integerCountAt := icAt,
    integerCountAdapted := icAd, integerCountNotImport := icNI, integerCountInstalled := icIn,
    integerLowIdx := ilI, integerLowFn := ilF, integerLowAt := ilAt,
    integerLowAdapted := ilAd, integerLowNotImport := ilNI, integerLowInstalled := ilIn,
    integerHighIdx := ihI, integerHighFn := ihF, integerHighAt := ihAt,
    integerHighAdapted := ihAd, integerHighNotImport := ihNI, integerHighInstalled := ihIn,
    magnitudeCountIdx := mcI, magnitudeCountFn := mcF, magnitudeCountAt := mcAt,
    magnitudeCountAdapted := mcAd, magnitudeCountNotImport := mcNI, magnitudeCountInstalled := mcIn,
    magnitudeLowIdx := mlI, magnitudeLowFn := mlF, magnitudeLowAt := mlAt,
    magnitudeLowAdapted := mlAd, magnitudeLowNotImport := mlNI, magnitudeLowInstalled := mlIn,
    magnitudeHighIdx := mhI, magnitudeHighFn := mhF, magnitudeHighAt := mhAt,
    magnitudeHighAdapted := mhAd, magnitudeHighNotImport := mhNI, magnitudeHighInstalled := mhIn,
    compareAtIdx := caI, compareAtFn := caF, compareAtAt := caAt,
    compareAtAdapted := caAd, compareAtNotImport := caNI, compareAtInstalled := caIn,
    compareIdx := cI, compareFn := cF, compareAt := cAt,
    compareAdapted := cAd, compareNotImport := cNI, compareInstalled := cIn }⟩

/-- Whenever any `natDecisionFunction kind` survives pruning in a compiled binary,
its exact 13-helper transitive closure `NatDecisionCoreInstalled` and the adapted
`natDecisionFunction kind` itself are installed in `translated art.linked rows`. -/
theorem natDecisionCoreInstalled_of_decoded
    {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {kind : DecisionKind}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (there : ∃ h ∈ art.linked.functions, h.name = (natDecisionFunction kind).name) :
    Nonempty (NatDecisionCoreInstalled art.linked (translated art.linked rows)) ∧
    ∃ idx fn,
      FirTalos.callIndex? art.linked (.declaration (natDecisionFunction kind).name) = some idx ∧
      FirTalos.function art.linked (natDecisionFunction kind) = .ok fn ∧
      (translated art.linked rows).funcs[idx]? = some fn := by
  have kept := compiled_natDecision_ships compiled
  have hMem : natDecisionFunction kind ∈ decisionHelpers := by
    cases kind <;> simp [natDecisionFunction, decisionHelpers, decisionExternalHelpers]
  have hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName :=
    callee_trans d kept (natDecisionFunction kind) hMem there (by cases kind <;> decide +kernel)
  have hCmp : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.compareName :=
    callee_trans d kept (natDecisionFunction kind) hMem there (by cases kind <;> decide +kernel)
  have hVC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateCommonName :=
    callee_trans d kept ResidentBigNumeric.validateNaturalFunction
      (by simp [decisionHelpers, decisionInternalHelpers]) hVN (by decide +kernel)
  obtain ⟨cmpCore⟩ := compareCoreInstalled_of_compare d kept hVC hCmp
  obtain ⟨kVC, mVC, sVC⟩ := kept ResidentBigNumeric.validateCommonFunction
    (by simp [decisionHelpers, decisionInternalHelpers]) hVC
  obtain ⟨kVN, mVN, sVN⟩ := kept ResidentBigNumeric.validateNaturalFunction
    (by simp [decisionHelpers, decisionInternalHelpers]) hVN
  obtain ⟨vnI, vnF, vnAt, vnAd, vnNI, vnIn⟩ :=
    helperEntry_of_adapt d mVN sVN
      (by rw [exact_of_same_validate d.valid d.closed mVN sVN mVC sVC (Or.inl rfl)]; exact fun _ h => h)
  obtain ⟨idx, fn, hAt, hAd, _, hIn⟩ :=
    helperEntry_of_ret (f := natDecisionFunction kind) d kept hMem (by cases kind <;> rfl) there
  have hImpNil : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  rw [hImpNil] at hIn
  exact ⟨⟨{ toCompareCoreInstalled := cmpCore,
            validateNaturalIdx := vnI, validateNaturalFn := vnF, validateNaturalAt := vnAt,
            validateNaturalAdapted := vnAd, validateNaturalNotImport := vnNI,
            validateNaturalInstalled := vnIn }⟩,
         idx, fn, hAt, hAd, by simpa using hIn⟩

/-- Whenever any `intDecisionFunction kind` survives pruning in a compiled binary,
its exact 14-helper transitive closure `IntDecisionCoreInstalled` and the adapted
`intDecisionFunction kind` itself are installed in `translated art.linked rows`. -/
theorem intDecisionCoreInstalled_of_decoded
    {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {kind : DecisionKind}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (there : ∃ h ∈ art.linked.functions, h.name = (intDecisionFunction kind).name) :
    Nonempty (IntDecisionCoreInstalled art.linked (translated art.linked rows)) ∧
    ∃ idx fn,
      FirTalos.callIndex? art.linked (.declaration (intDecisionFunction kind).name) = some idx ∧
      FirTalos.function art.linked (intDecisionFunction kind) = .ok fn ∧
      (translated art.linked rows).funcs[idx]? = some fn := by
  have kept := compiled_natDecision_ships compiled
  have hMem : intDecisionFunction kind ∈ decisionHelpers := by
    cases kind <;> simp [intDecisionFunction, decisionHelpers, decisionExternalHelpers]
  have hVI : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateIntegerName :=
    callee_trans d kept (intDecisionFunction kind) hMem there (by cases kind <;> decide +kernel)
  have hIS : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerSignName :=
    callee_trans d kept (intDecisionFunction kind) hMem there (by cases kind <;> decide +kernel)
  have hCmp : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.compareName :=
    callee_trans d kept (intDecisionFunction kind) hMem there (by cases kind <;> decide +kernel)
  have hVC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateCommonName :=
    callee_trans d kept ResidentBigNumeric.validateIntegerFunction
      (by simp [decisionHelpers, decisionInternalHelpers]) hVI (by decide +kernel)
  obtain ⟨cmpCore⟩ := compareCoreInstalled_of_compare d kept hVC hCmp
  obtain ⟨kVC, mVC, sVC⟩ := kept ResidentBigNumeric.validateCommonFunction
    (by simp [decisionHelpers, decisionInternalHelpers]) hVC
  obtain ⟨isI, isF, isAt, isAd, isNI, isIn⟩ :=
    helperEntry_of_noLocals (f := ResidentBigNumeric.integerSignFunction)
      d kept (by simp [decisionHelpers, decisionInternalHelpers]) rfl hIS
  obtain ⟨kVI, mVI, sVI⟩ := kept ResidentBigNumeric.validateIntegerFunction
    (by simp [decisionHelpers, decisionInternalHelpers]) hVI
  obtain ⟨viI, viF, viAt, viAd, viNI, viIn⟩ :=
    helperEntry_of_adapt d mVI sVI
      (by rw [exact_of_same_validate d.valid d.closed mVI sVI mVC sVC (Or.inr rfl)]; exact fun _ h => h)
  obtain ⟨idx, fn, hAt, hAd, _, hIn⟩ :=
    helperEntry_of_ret (f := intDecisionFunction kind) d kept hMem (by cases kind <;> rfl) there
  have hImpNil : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  rw [hImpNil] at hIn
  exact ⟨⟨{ toCompareCoreInstalled := cmpCore,
            integerSignIdx := isI, integerSignFn := isF, integerSignAt := isAt,
            integerSignAdapted := isAd, integerSignNotImport := isNI,
            integerSignInstalled := isIn,
            validateIntegerIdx := viI, validateIntegerFn := viF, validateIntegerAt := viAt,
            validateIntegerAdapted := viAd, validateIntegerNotImport := viNI,
            validateIntegerInstalled := viIn }⟩,
         idx, fn, hAt, hAd, by simpa using hIn⟩

end TransitiveHelpers

/-! ## 4. Joint Resident Linker Placement & Scratch-Local Disjointness -/

section JointPlacement

open FirTalos.Linker (Code Free Front Placed Kept keep andThen substOne subst planCode
  PlanResult persistentPlan planTargets probeModule linkModule_runs last_places shape_moves
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps
  artifactFrontPolicy)
open FirTalos.Binary.HelperExports (Post)
open private applyStep applySteps applyPersistentPlan applyStepsPlanned isTailCallStep
  requiresMaterializedBodies rewriteProbeName rewriteProbeLabel RewritePlan helperTailCalls
  availableCallSiteRewrites rewriteFunctionBatch callSiteRewritesForStep callSitePolicyForStep
  sourceTailCalls from Fir.Wasm.Emit.ResidentLinker
open private natDecisionCallSiteBody natDecisionCallSiteRewriteFor internalCallSiteRewrites
  natAddCallSiteRewriteFor natSubCallSiteRewriteFor
  inlineDecisionLeftLocal inlineDecisionRightLocal inlineDecisionResultLocal
  replacementNames from Fir.Wasm.Emit.ResidentBigNumeric
open private markPersistentName from Fir.Wasm.Emit.ResidentCache
open private Guarded KnownUnder.guarded KnownRecycled.underReady alloc_disjoint
  from FirTalos.Binary.AllocOpsPlaced
open private lowerWithTailCalls_empty_storage from FirTalos.Binary.BinaryScalarContract
open private instructionCalls from Fir.Wasm.Emit.ResidentCallSite
open private specializeCheckedDecrementInstructions from Fir.Wasm.Emit.ResidentRelease
open private internalizeOperationUnchecked internalizeOperationsUnchecked internalizeOperation
  internalizeOperationWithCallSiteRewrites validateInput RuntimeBinding
  RuntimeBinding.name RuntimeBinding.function
  rewriteRuntimeInstruction rewriteRuntimeInstructionBatch getTagCallSiteRewrite
  from Fir.Wasm.Emit.ResidentRuntime
open private internalizeMatching from Fir.Wasm.Emit.ResidentLiteral
open private internalizeBindings from Fir.Wasm.Emit.ResidentMutation
open private installPanic from Fir.Wasm.Emit.ResidentPanicReport
open private routeOne from Fir.Wasm.Emit.CachedExport
open private list_mapM_getElem? from FirTalos.HostedBackend
open private routed_kept from FirTalos.Binary.ExternalWarmLayout

/-- Comparison instruction used in the inline fast path of `Nat.decEq/Lt/Le`. -/
def natDecisionCmp : DecisionKind → Fir.Wasm.Instruction
  | .eq => .i32Eq
  | .lt => .i32LtU
  | .le => .i32LeU

/-- Exact symbolic code emitted by the resident linker for each of the 6
`Nat`/`Int` decision declarations (`natDecisionCallSiteBody` for `Nat.dec*`,
direct call to `ResidentBigNumeric.externalName` for `Int.dec*`). -/
def natDecisionTargetCode (n : Name) : List Fir.Wasm.Instruction :=
  if n == `Nat.decEq then
    natDecisionCallSiteBody (ResidentBigNumeric.externalName `Nat.decEq) .i32Eq
  else if n == `Nat.decLt then
    natDecisionCallSiteBody (ResidentBigNumeric.externalName `Nat.decLt) .i32LtU
  else if n == `Nat.decLe then
    natDecisionCallSiteBody (ResidentBigNumeric.externalName `Nat.decLe) .i32LeU
  else if n == `Int.decEq then
    [.call (.declaration (ResidentBigNumeric.externalName `Int.decEq))]
  else if n == `Int.decLt then
    [.call (.declaration (ResidentBigNumeric.externalName `Int.decLt))]
  else if n == `Int.decLe then
    [.call (.declaration (ResidentBigNumeric.externalName `Int.decLe))]
  else
    [.call (.declaration n)]

theorem natDecisionTargetCode_nat (kind : DecisionKind) :
    natDecisionTargetCode (natDecisionDecl kind) =
      natDecisionCallSiteBody (natDecisionFunction kind).name (natDecisionCmp kind) := by
  cases kind <;> rfl

theorem natDecisionTargetCode_int (kind : DecisionKind) :
    natDecisionTargetCode (intDecisionDecl kind) =
      [.call (.declaration (intDecisionFunction kind).name)] := by
  cases kind <;> rfl

theorem natDecisionTargetCode_calls_helpers {n : Name} (h : IsNatDecisionDecl n) :
    Calls (fun t => isHelper t = true) (natDecisionTargetCode n) := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [natDecisionTargetCode_nat]
    have hH : isHelper (natDecisionFunction k).name = true := by
      cases k <;> decide +kernel
    cases k <;> simp [natDecisionCallSiteBody, natDecisionCmp, Calls, CallsOne, hH]
  · rw [natDecisionTargetCode_int]
    have hH : isHelper (intDecisionFunction k).name = true := by
      cases k <;> decide +kernel
    simp [Calls, CallsOne, hH]

theorem natDecisionTargetCode_still {n : Name} (h : IsNatDecisionDecl n) (ρ : Nat → Nat) :
    Linker.regl ρ (natDecisionTargetCode n) = natDecisionTargetCode n := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [natDecisionTargetCode_nat]
    cases k <;> simp [natDecisionCallSiteBody, natDecisionCmp, Linker.regl, Linker.reglOne]
  · rw [natDecisionTargetCode_int]
    simp [Linker.regl, Linker.reglOne]

theorem natDecisionTargetCode_falls {n : Name} (h : IsNatDecisionDecl n) :
    Linker.Falls (natDecisionTargetCode n) ∧ natDecisionTargetCode n ≠ [] := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [natDecisionTargetCode_nat]
    cases k <;> simp [natDecisionCallSiteBody, natDecisionCmp, Linker.Falls, Linker.flows, Linker.flowsOne]
  · rw [natDecisionTargetCode_int]
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]

/-- Generalized probe-slot tracker allowing arbitrary instruction sequences
(such as `natDecisionCallSiteBody`) in a probe block. -/
private def CodeSlot (srcCode dstCode : List Fir.Wasm.Instruction)
    (f g : Fir.Wasm.Function) : Prop :=
  Cells f → Cells g ∧ ∀ (j : Nat) l,
    f.body[j]? = some (.block l srcCode) →
    g.body[j]? = some (.block l dstCode)

private def CodeSlots (srcCode dstCode : List Fir.Wasm.Instruction)
    (a b : Array Fir.Wasm.Function) : Prop :=
  ∀ (i : Nat) f, a[i]? = some f → ∃ g, b[i]? = some g ∧ CodeSlot srcCode dstCode f g

private theorem CodeSlots.refl (code : List Fir.Wasm.Instruction) (a : Array Fir.Wasm.Function) :
    CodeSlots code code a a :=
  fun _ f at_ => ⟨f, at_, fun cells => ⟨cells, fun _ _ h => h⟩⟩

private theorem CodeSlots.trans {u v w : List Fir.Wasm.Instruction}
    {a b c : Array Fir.Wasm.Function}
    (x : CodeSlots u v a b) (y : CodeSlots v w b c) : CodeSlots u w a c := by
  intro i f at_
  obtain ⟨g, atG, fg⟩ := x i f at_
  obtain ⟨h, atH, gh⟩ := y i g atG
  exact ⟨h, atH, fun cells =>
    let ⟨cG, sG⟩ := fg cells
    let ⟨cH, sH⟩ := gh cG
    ⟨cH, fun j l eq => sH j l (sG j l eq)⟩⟩

private theorem CodeSlots.append {u v : List Fir.Wasm.Instruction}
    {a b : Array Fir.Wasm.Function} (extra : Array Fir.Wasm.Function)
    (x : CodeSlots u v a b) : CodeSlots u v a (b ++ extra) := by
  intro i f at_
  obtain ⟨g, atG, fg⟩ := x i f at_
  exact ⟨g, by rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp atG).1]; exact atG, fg⟩

private theorem CodeSlots.push {u v : List Fir.Wasm.Instruction}
    {a b : Array Fir.Wasm.Function} (fn : Fir.Wasm.Function)
    (x : CodeSlots u v a b) : CodeSlots u v a (b.push fn) := by
  rw [Array.push_eq_append]; exact x.append _

private theorem CodeSlots.of_track {code : List Fir.Wasm.Instruction}
    {a b : Array Fir.Wasm.Function}
    (hCalls : Calls (fun t => isHelper t = true) code)
    (track : Track (fun _ => False) a b) : CodeSlots code code a b := by
  intro i f at_
  obtain ⟨g, atG, link⟩ := track i f at_
  exact ⟨g, atG, fun cells => ⟨(link.cells cells).cells, fun j l eq =>
    (link.cells cells).stays j l code eq hCalls⟩⟩

private theorem CodeSlots.of_map {srcCode dstCode : List Fir.Wasm.Instruction}
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    (hBlk : ∀ l b, ∃ b', φ (.block l b) = .block l b')
    (hOn : ∀ l, φ (.block l srcCode) = .block l dstCode)
    (a : Array Fir.Wasm.Function) :
    CodeSlots srcCode dstCode a (a.map fun f => { f with body := f.body.map φ }) := by
  intro i f at_
  refine ⟨{ f with body := f.body.map φ }, by rw [Array.getElem?_map, at_]; rfl, ?_⟩
  intro cells
  refine ⟨⟨cells.name, ?_⟩, fun j l eq => ?_⟩
  · intro ins mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, b, rfl⟩ := cells.blocks x hx
    obtain ⟨b', hb'⟩ := hBlk l b
    exact ⟨l, b', hb'⟩
  · simp only [List.getElem?_map, eq, Option.map_some, hOn]

private theorem CodeSlots.of_mapM {ε : Type} {srcCode dstCode : List Fir.Wasm.Instruction}
    {φ : Fir.Wasm.Function → Except ε Fir.Wasm.Function}
    {a b : Array Fir.Wasm.Function}
    (each : ∀ f g, φ f = .ok g → CodeSlot srcCode dstCode f g)
    (ok : a.mapM φ = .ok b) : CodeSlots srcCode dstCode a b := by
  intro i f at_
  obtain ⟨g, atG, hEq⟩ := list_mapM_getElem? (CompiledAbi.mapM_at ok) (index := i) (x := f)
    (by simpa using at_)
  exact ⟨g, by simpa using atG, each f g hEq⟩

open private rewriteInstruction rewriteInstructions from Fir.Wasm.Emit.ResidentCallSite in
open private rewriteFunction from Fir.Wasm.Emit.ResidentCallSite in
private theorem CodeSlots.of_callSite_rewrite {r : Array ResidentCallSite.Rewrite}
    {n : Name} {dstCode : List Fir.Wasm.Instruction}
    {m : Fir.Wasm.Module} {b : Array Fir.Wasm.Function}
    (hFind : match r.find? (·.target == .declaration n) with
      | some rw => rw.body = dstCode
      | none => dstCode = [.call (.declaration n)])
    (ok : ResidentCallSite.rewriteModuleFunctions r m = .ok b) :
    CodeSlots [.call (.declaration n)] dstCode m.functions b := by
  unfold ResidentCallSite.rewriteModuleFunctions at ok
  obtain ⟨_, _, hMap⟩ := Linker.bind_ok ok
  refine CodeSlots.of_mapM (fun f g hFn => ?_) hMap
  unfold rewriteFunction at hFn
  obtain ⟨x, hRes, hEq⟩ := Linker.bind_ok hFn
  cases hEq
  intro cells
  have hRef := refine_same r f
  have hK := Linker.reserveLocals_keeps hRes
  have hBodyX : x.body = f.body := by
    rw [hK.body, Linker.subst_keep, hRef.body]
  have hNameX : x.name = f.name := hK.name.trans hRef.name
  refine ⟨⟨by rw [hNameX]; exact cells.name, ?_⟩, fun j l eq => ?_⟩
  · intro ins mem
    rw [rewriteInstructions, List.mem_flatMap] at mem
    obtain ⟨y, hy, hIn⟩ := mem
    rw [hBodyX] at hy
    obtain ⟨l, body, rfl⟩ := cells.blocks y hy
    rw [rewriteInstruction, List.mem_singleton] at hIn
    exact ⟨l, _, hIn⟩
  · have hFlatMap : ∀ (ps : List Fir.Wasm.Instruction), (∀ i ∈ ps, ∃ l b, i = .block l b) →
        rewriteInstructions r ps = ps.map fun
          | .block l body => .block l (rewriteInstructions r body)
          | i => i := by
      intro ps
      induction ps with
      | nil => intro _; rw [rewriteInstructions]; rfl
      | cons i is ih =>
        intro hAll
        obtain ⟨l, body, rfl⟩ := hAll i (by simp)
        rw [rewriteInstructions, List.flatMap_cons, rewriteInstruction, List.singleton_append,
          List.map_cons, ← rewriteInstructions]
        exact congrArg _ (ih fun j hj => hAll j (by simp [hj]))
    have hEq' : x.body[j]? = some (.block l [.call (.declaration n)]) := by rw [hBodyX]; exact eq
    rw [hFlatMap x.body (by rw [hBodyX]; exact cells.blocks), List.getElem?_map, hEq']
    simp only [Option.map_some, rewriteInstructions, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, rewriteInstruction]
    split at hFind
    · rename_i rw hF; rw [hF]; dsimp only; rw [hFind]
    · rename_i hF; rw [hF]; dsimp only; rw [hFind]

/-- `m` has an external import for declaration `n`. -/
private def HasExtImport (m : Fir.Wasm.Module) (n : Name) : Prop :=
  m.imports.any (·.declaration? == some n) = true

private theorem hasExtImport_of_runtime_filter {m : Fir.Wasm.Module} {n : Name}
    {ops : Array RuntimeOp} (h : HasExtImport m n) :
    (ops.mapIdx Fir.Wasm.runtimeImport ++ m.imports.filter (·.operation?.isNone)).any
      (·.declaration? == some n) = true := by
  obtain ⟨imp, hMem, hDecl⟩ := Array.any_eq_true'.mp h
  have hOpNone : imp.operation?.isNone = true := by
    cases hK : imp.key with
    | runtime op => simp [Fir.Wasm.Import.declaration?, hK] at hDecl
    | external nm => simp [Fir.Wasm.Import.operation?, hK]
  exact Array.any_eq_true'.mpr ⟨imp,
    Array.mem_append_right _ (Array.mem_filter.mpr ⟨hMem, hOpNone⟩), hDecl⟩

private theorem hasExtImport_of_decl_filter {m : Fir.Wasm.Module} {n bad : Name}
    (hNe : n ≠ bad) (h : HasExtImport m n) :
    (m.imports.filter (·.declaration? != some bad)).any (·.declaration? == some n) = true := by
  obtain ⟨imp, hMem, hDecl⟩ := Array.any_eq_true'.mp h
  have hDeclEq : imp.declaration? = some n := beq_iff_eq.mp hDecl
  exact Array.any_eq_true'.mpr ⟨imp,
    Array.mem_filter.mpr ⟨hMem, by simp [hDeclEq, hNe]⟩, hDecl⟩

private theorem CodeSlots.of_foldlM {α ε : Type} {code : List Fir.Wasm.Instruction}
    {φ : Array Fir.Wasm.Function → α → Except ε (Array Fir.Wasm.Function)}
    {xs : Array α} {a b : Array Fir.Wasm.Function}
    (ok : xs.foldlM φ a = .ok b)
    (hEach : ∀ a x, Post (fun b => CodeSlots code code a b) (φ a x)) :
    CodeSlots code code a b := by
  rw [← Array.foldlM_toList] at ok
  generalize xs.toList = l at ok
  induction l generalizing a with
  | nil => cases ok; exact .refl _ _
  | cons hd tl ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, h1, h2⟩ := Linker.bind_ok ok
    exact (hEach a hd mid h1).trans (ih h2)

private theorem CodeSlots.of_forIn {α β ε : Type} {code : List Fir.Wasm.Instruction}
    {proj : β → Array Fir.Wasm.Function}
    {φ : α → β → Except ε (ForInStep β)}
    {xs : Array α} {st outSt : β}
    (ok : ForIn.forIn xs st φ = .ok outSt)
    (hEach : ∀ x st, Post (fun r : ForInStep β => CodeSlots code code (proj st) (proj r.value)) (φ x st)) :
    CodeSlots code code (proj st) (proj outSt) := by
  rw [← Array.forIn_toList] at ok
  generalize xs.toList = l at ok
  induction l generalizing st with
  | nil => cases ok; exact .refl _ _
  | cons hd tl ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨r, hr, ok⟩ := Linker.bind_ok ok
    have hStep := hEach hd st r hr
    cases r with
    | done v => cases ok; exact hStep
    | yield v => exact hStep.trans (ih ok)

section StepKeepsHelpers

open private rewriteInstruction rewriteFunction installBinding from Fir.Wasm.Emit.ResidentConstructor in
private theorem step_keeps_ctor {n : Name} {m out : Fir.Wasm.Module}
    (hOk : ResidentConstructor.internalizeConstructors m false = .ok out) :
    CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
    (HasExtImport m n → HasExtImport out n) := by
  have hPost : Post (fun out =>
      CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
      (HasExtImport m n → HasExtImport out n))
      (ResidentConstructor.internalizeConstructors m false) := by
    unfold ResidentConstructor.internalizeConstructors
    simp only [Bool.false_eq_true, ↓reduceIte]
    post
    all_goals first
      | exact ⟨.refl _ _, id⟩
      | refine ⟨(CodeSlots.of_map
            (srcCode := [.call (.declaration n)]) (dstCode := [.call (.declaration n)])
            (φ := rewriteInstruction _)
            (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
            (fun l => by simp [rewriteInstruction, Instruction.mapCalls]) m.functions).trans
            (CodeSlots.of_foldlM ‹_› fun a x => by
              unfold installBinding; post
              all_goals first | exact .refl _ _ | exact (CodeSlots.refl _ _).push _),
          hasExtImport_of_runtime_filter⟩
  exact hPost out hOk

open private rewriteInstruction rewriteFunction installBinding from Fir.Wasm.Emit.ResidentLiteral in
private theorem step_keeps_immNat {n : Name} {m out : Fir.Wasm.Module}
    (hOk : ResidentLiteral.internalizeImmediateNaturals m false = .ok out) :
    CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
    (HasExtImport m n → HasExtImport out n) := by
  have hPost : Post (fun out =>
      CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
      (HasExtImport m n → HasExtImport out n))
      (ResidentLiteral.internalizeImmediateNaturals m false) := by
    unfold ResidentLiteral.internalizeImmediateNaturals internalizeMatching
    simp only [Bool.false_eq_true, ↓reduceIte]
    post
    all_goals first
      | exact ⟨.refl _ _, id⟩
      | refine ⟨(CodeSlots.of_map
            (srcCode := [.call (.declaration n)]) (dstCode := [.call (.declaration n)])
            (φ := rewriteInstruction _)
            (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
            (fun l => by simp [rewriteInstruction, Instruction.mapCalls]) m.functions).trans
            (CodeSlots.of_foldlM ‹_› fun a x => by
              unfold installBinding; post
              all_goals first | exact .refl _ _ | exact (CodeSlots.refl _ _).push _),
          hasExtImport_of_runtime_filter⟩
  exact hPost out hOk

open private rewriteInstructions rewriteInstruction from Fir.Wasm.Emit.ResidentClosureAllocation in
private theorem step_keeps_pap {n : Name} {m out : Fir.Wasm.Module}
    (hOk : ResidentClosureAllocation.internalizePartialApplications m false = .ok out) :
    CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
    (HasExtImport m n → HasExtImport out n) := by
  have hClos : ∀ r, CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions
      (m.functions.map fun f => { f with body := rewriteInstructions r f.body }) := by
    intro r i f at_
    refine ⟨_, by rw [Array.getElem?_map, at_]; rfl, fun cells => ?_⟩
    have hFlat : ∀ ps : List Fir.Wasm.Instruction, (∀ x ∈ ps, ∃ l b, x = .block l b) →
        rewriteInstructions r ps = ps.map fun
          | .block l body => .block l (rewriteInstructions r body)
          | x => x := by
      intro ps
      induction ps with
      | nil => intro _; rw [rewriteInstructions]; rfl
      | cons x xs ih =>
        intro hAll
        obtain ⟨l, body, rfl⟩ := hAll x (by simp)
        rw [rewriteInstructions, List.flatMap_cons, rewriteInstruction,
          List.singleton_append, List.map_cons, ← rewriteInstructions]
        exact congrArg _ (ih fun y hy => hAll y (by simp [hy]))
    refine ⟨⟨cells.name, ?_⟩, fun j l eq => ?_⟩
    · intro ins mem
      dsimp only at mem
      rw [hFlat f.body cells.blocks, List.mem_map] at mem
      obtain ⟨y, hy, rfl⟩ := mem
      obtain ⟨l, b, rfl⟩ := cells.blocks y hy
      exact ⟨l, _, rfl⟩
    · dsimp only
      rw [hFlat f.body cells.blocks, List.getElem?_map, eq]
      simp only [Option.map_some, rewriteInstructions, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, rewriteInstruction]
  have hPost : Post (fun out =>
      CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
      (HasExtImport m n → HasExtImport out n))
      (ResidentClosureAllocation.internalizePartialApplications m false) := by
    unfold ResidentClosureAllocation.internalizePartialApplications
    simp only [Bool.false_eq_true, ↓reduceIte]
    post
    all_goals first
      | exact ⟨.refl _ _, id⟩
      | exact ⟨(hClos _).append _, hasExtImport_of_runtime_filter⟩
  exact hPost out hOk

open private Binding rewriteInstruction from Fir.Wasm.Emit.ResidentMutation in
private theorem step_keeps_mutation {n : Name} {m out : Fir.Wasm.Module}
    (hOk : ResidentMutation.internalizeSetters m false = .ok out ∨
           ResidentMutation.internalizeTagSetters m false = .ok out) :
    CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
    (HasExtImport m n → HasExtImport out n) := by
  have hBindings : ∀ bs m0,
      Post (fun out0 =>
        CodeSlots [.call (.declaration n)] [.call (.declaration n)] m0.functions out0.functions ∧
        (HasExtImport m0 n → HasExtImport out0 n))
        (internalizeBindings bs m0) := by
    intro bs m0
    unfold internalizeBindings
    post
    all_goals first
      | exact ⟨.refl _ _, id⟩
      | refine ⟨(CodeSlots.of_map
            (srcCode := [.call (.declaration n)]) (dstCode := [.call (.declaration n)])
            (φ := rewriteInstruction _)
            (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
            (fun l => by simp [rewriteInstruction, Instruction.mapCalls]) m0.functions).trans
            (CodeSlots.of_forIn (proj := id) ‹_› fun x a => by
              post
              all_goals first | exact .refl _ _ | exact (CodeSlots.refl _ _).push _),
          hasExtImport_of_runtime_filter⟩
  rcases hOk with hS | hT
  · have hP : Post (fun out =>
        CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
        (HasExtImport m n → HasExtImport out n))
        (ResidentMutation.internalizeSetters m false) := by
      unfold ResidentMutation.internalizeSetters
      simp only [Bool.false_eq_true, ↓reduceIte]
      post
      all_goals exact hBindings _ _ _ ‹_›
    exact hP out hS
  · have hP : Post (fun out =>
        CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
        (HasExtImport m n → HasExtImport out n))
        (ResidentMutation.internalizeTagSetters m false) := by
      unfold ResidentMutation.internalizeTagSetters
      simp only [Bool.false_eq_true, ↓reduceIte]
      post
      all_goals exact hBindings _ _ _ ‹_›
    exact hP out hT

open private rewriteInstruction from Fir.Wasm.Emit.ResidentReferenceCount in
private theorem step_keeps_inc {n : Name} {m out : Fir.Wasm.Module}
    (hOk : ResidentReferenceCount.internalizeIncrements m false = .ok out) :
    CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
    (HasExtImport m n → HasExtImport out n) := by
  have hPost : Post (fun out =>
      CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
      (HasExtImport m n → HasExtImport out n))
      (ResidentReferenceCount.internalizeIncrements m false) := by
    unfold ResidentReferenceCount.internalizeIncrements
    simp only [Bool.false_eq_true, ↓reduceIte]
    post
    all_goals first
      | exact ⟨.refl _ _, id⟩
      | refine ⟨((CodeSlots.refl _ _).push _).trans
            ((CodeSlots.of_map
              (srcCode := [.call (.declaration n)]) (dstCode := [.call (.declaration n)])
              (φ := rewriteInstruction _)
              (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
              (fun l => by simp [rewriteInstruction, Instruction.mapCalls]) _).trans
              (CodeSlots.of_forIn (proj := id) ‹_› fun x a => by
                post
                all_goals first | exact .refl _ _ | exact (CodeSlots.refl _ _).push _)),
          hasExtImport_of_runtime_filter⟩
  exact hPost out hOk

set_option maxHeartbeats 800000 in
open private rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentRelease in
private theorem step_keeps_rel {n : Name} {m out : Fir.Wasm.Module}
    (hOk : ResidentRelease.internalizeReleases m false = .ok out) :
    CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
    (HasExtImport m n → HasExtImport out n) := by
  have hSpec : CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions
      (ResidentRelease.specializeCheckedDecrements m).functions := by
    unfold ResidentRelease.specializeCheckedDecrements
    intro i f at_
    refine ⟨ResidentRelease.specializeCheckedDecrementFunction f,
      by rw [Array.getElem?_map, at_]; rfl, fun cells => ?_⟩
    refine ⟨⟨cells.name, ?_⟩, fun j l eq => ?_⟩
    · intro ins mem
      rw [ResidentRelease.specializeCheckedDecrementFunction,
        specialize_blocks _ f.body cells.blocks, List.mem_map] at mem
      obtain ⟨y, hy, rfl⟩ := mem
      obtain ⟨l, b, rfl⟩ := cells.blocks y hy
      exact ⟨l, _, rfl⟩
    · rw [ResidentRelease.specializeCheckedDecrementFunction,
        specialize_blocks _ f.body cells.blocks, List.getElem?_map, eq]
      simp only [Option.map_some]
      congr 2
      rw [specializeCheckedDecrementInstructions]
      · dsimp only
        rw [specializeCheckedDecrementInstructions]
      · intro _ _ _ _ h _; cases h
      · intro _ _ h; cases h
      · intro _ _ h; cases h
      · intro _ _ h; cases h
  have hPost : Post (fun out =>
      CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
      (HasExtImport m n → HasExtImport out n))
      (ResidentRelease.internalizeReleases m false) := by
    unfold ResidentRelease.internalizeReleases rewriteFunction
    simp only [Bool.false_eq_true, ↓reduceIte]
    post
    all_goals first
      | exact ⟨.refl _ _, id⟩
      | exact ⟨((hSpec.trans (CodeSlots.of_map
          (srcCode := [.call (.declaration n)]) (dstCode := [.call (.declaration n)])
          (φ := rewriteInstruction _)
          (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
          (fun l => by simp [rewriteInstruction, Instruction.mapCalls]) _)).append _).append _,
        fun h => hasExtImport_of_runtime_filter (by
          unfold ResidentRelease.specializeCheckedDecrements
          exact hasExtImport_of_runtime_filter h)⟩
  exact hPost out hOk

open private Binding rewriteInstruction installBinding from Fir.Wasm.Emit.ResidentScalarBox in
private theorem step_keeps_scalarBox {n : Name} (hNotU32 : n ≠ `UInt32.decEq)
    {m out : Fir.Wasm.Module}
    (hOk : ResidentScalarBox.internalizeAvailable m false = .ok out) :
    CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
    (HasExtImport m n → HasExtImport out n) := by
  have hImpBox : ∀ (ops : Array RuntimeOp) (pres : Bool), HasExtImport m n →
      (ops.mapIdx Fir.Wasm.runtimeImport ++ m.imports.filter fun imp =>
        imp.operation?.isNone && !(pres && imp.declaration? == some `UInt32.decEq)).any
        (·.declaration? == some n) = true := by
    intro ops pres h
    obtain ⟨imp, hMem, hDecl⟩ := Array.any_eq_true'.mp h
    have hDeclEq : imp.declaration? = some n := beq_iff_eq.mp hDecl
    have hOpNone : imp.operation?.isNone = true := by
      cases hK : imp.key with
      | runtime op => simp [Fir.Wasm.Import.declaration?, hK] at hDeclEq
      | external nm => simp [Fir.Wasm.Import.operation?, hK]
    exact Array.any_eq_true'.mpr ⟨imp,
      Array.mem_append_right _ (Array.mem_filter.mpr ⟨hMem, by simp [hOpNone, hDeclEq, hNotU32]⟩),
      hDecl⟩
  have hPost : Post (fun out =>
      CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
      (HasExtImport m n → HasExtImport out n))
      (ResidentScalarBox.internalizeAvailable m false) := by
    unfold ResidentScalarBox.internalizeAvailable ResidentScalarBox.internalizeOperations
    simp only [Bool.false_eq_true, ↓reduceIte]
    post
    all_goals
      have hBase : CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions _ :=
        (CodeSlots.of_map
          (srcCode := [.call (.declaration n)]) (dstCode := [.call (.declaration n)])
          (φ := rewriteInstruction _)
          (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
          (fun l => by simp [rewriteInstruction, Instruction.mapCalls, ResidentScalarBox.externalDeclarations, hNotU32]) m.functions).trans
          (CodeSlots.of_foldlM ‹_› fun a x => by
            unfold installBinding; post
            all_goals first | exact .refl _ _ | exact (CodeSlots.refl _ _).push _)
      first
      | exact ⟨hBase.push _, hImpBox _ _⟩
      | exact ⟨hBase, hImpBox _ _⟩
      | (by_cases hP : (m.imports.any fun x => x.declaration? == some `UInt32.decEq) = true <;>
          simp only [hP, ↓reduceIte, Bool.false_eq_true] <;>
          first | exact ⟨hBase.push _, hImpBox _ _⟩ | exact ⟨hBase, hImpBox _ _⟩)
  exact hPost out hOk

end StepKeepsHelpers

open private validateOutput installClosureApplicationGlobals from Fir.Wasm.Emit.ResidentRuntime in
/-- Every step in `commonSteps` before `.cacheSets`, as well as `.scalarBoxesAvailable`,
preserves both `[.call (.declaration n)]` probe blocks and `HasExtImport · n` for every
declaration `n` except the two that these steps replace. -/
private theorem preNumericStep_keeps {s : ResidentLinker.Step} {n : Name}
    (hNotGetObj : n ≠ ResidentRuntime.getObjTagNatDeclaration) (hNotU32 : n ≠ `UInt32.decEq)
    (hStep : s ∈ #[ResidentLinker.Step.getTag, .isShared, .getObjTagNatAvailable,
      .readProjections, .allocator, .closureProjections, .closureMatches,
      .constructors, .immediateNaturals, .partialApplications, .setters,
      .increments, .releases, .tagSetters, .scalarBoxesAvailable])
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
    (HasExtImport m n → HasExtImport out n) := by
  have hOpUnchecked : ∀ op name fn m0,
      Post (fun out0 =>
        CodeSlots [.call (.declaration n)] [.call (.declaration n)] m0.functions out0.functions ∧
        (HasExtImport m0 n → HasExtImport out0 n))
        (internalizeOperationUnchecked op name fn m0) := by
    intro op name fn m0
    unfold internalizeOperationUnchecked
    post
    all_goals
      refine ⟨?_, fun h => hasExtImport_of_runtime_filter h⟩
      · first
        | exact (CodeSlots.of_map
            (srcCode := [.call (.declaration n)]) (dstCode := [.call (.declaration n)])
            (φ := rewriteRuntimeInstruction op name)
            (fun l b => ⟨_, by rw [rewriteRuntimeInstruction, Instruction.mapCalls]⟩)
            (fun l => by simp [rewriteRuntimeInstruction, Instruction.mapCalls]) m0.functions).push _
        | exact CodeSlots.of_map
            (srcCode := [.call (.declaration n)]) (dstCode := [.call (.declaration n)])
            (φ := rewriteRuntimeInstruction op name)
            (fun l b => ⟨_, by rw [rewriteRuntimeInstruction, Instruction.mapCalls]⟩)
            (fun l => by simp [rewriteRuntimeInstruction, Instruction.mapCalls]) m0.functions
  have hOpsUnchecked : ∀ {bs m0 out0},
      internalizeOperationsUnchecked bs m0 = .ok out0 →
      CodeSlots [.call (.declaration n)] [.call (.declaration n)] m0.functions out0.functions ∧
      (HasExtImport m0 n → HasExtImport out0 n) := by
    intro bs m0 out0 hOk
    have hP : Post (fun out0 =>
        CodeSlots [.call (.declaration n)] [.call (.declaration n)] m0.functions out0.functions ∧
        (HasExtImport m0 n → HasExtImport out0 n))
        (internalizeOperationsUnchecked bs m0) := by
      unfold internalizeOperationsUnchecked
      post
      all_goals first
        | exact ⟨.refl _ _, id⟩
        | refine ⟨(CodeSlots.of_map
              (srcCode := [.call (.declaration n)]) (dstCode := [.call (.declaration n)])
              (φ := rewriteRuntimeInstructionBatch _)
              (fun l b => ⟨_, by rw [rewriteRuntimeInstructionBatch, Instruction.mapCalls]⟩)
              (fun l => by simp [rewriteRuntimeInstructionBatch, Instruction.mapCalls]) m0.functions).trans
              (CodeSlots.of_forIn (code := [.call (.declaration n)]) (proj := Prod.fst) ‹_›
                fun x st => by
                  post
                  all_goals
                    dsimp only [ForInStep.value]
                    first
                    | exact CodeSlots.refl [.call (.declaration n)] st.1
                    | exact (CodeSlots.refl [.call (.declaration n)] st.1).push _),
            fun h => hasExtImport_of_runtime_filter h⟩
    exact hP out0 hOk
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hStep
  rcases hStep with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- .getTag
    unfold applyStep at ok
    have hOk := CompiledAbi.transform_ok ok
    unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites at hOk
    simp only [validateInput, validateOutput,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
    cases hCS : ResidentCallSite.rewriteModuleFunctions ResidentRuntime.callSiteRewrites m with
    | error e => simp [hCS, Except.mapError] at hOk
    | ok fs =>
      simp only [hCS, Except.mapError] at hOk
      cases hU : internalizeOperationUnchecked RuntimeOp.getTag ResidentRuntime.getTagName
          ResidentRuntime.getTagFunction { m with functions := fs, runtimeOperations := collectRuntimeOps fs } with
      | error e => simp [hU] at hOk
      | ok res =>
        simp only [hU] at hOk; cases hOk
        have h1 : CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions fs :=
          CodeSlots.of_callSite_rewrite (by
            have hNone : ResidentRuntime.callSiteRewrites.find? (·.target == .declaration n) = none := by
              rw [Array.find?_eq_none]
              intro rw hRw
              simp only [ResidentRuntime.callSiteRewrites, List.mem_toArray, List.mem_singleton] at hRw
              subst hRw; simp [getTagCallSiteRewrite]
            simp [hNone]) hCS
        obtain ⟨h2, hImp⟩ := hOpUnchecked _ _ _ _ out hU
        exact ⟨h1.trans h2, hImp⟩
  · -- .isShared
    unfold applyStep at ok
    have hOk := CompiledAbi.transform_ok ok
    unfold ResidentRuntime.internalizeIsShared internalizeOperation at hOk
    simp only [validateInput, validateOutput,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
    cases hU : internalizeOperationUnchecked RuntimeOp.isShared ResidentRuntime.isSharedName
        ResidentRuntime.isSharedFunction m with
    | error e => simp [hU] at hOk
    | ok res =>
      simp only [hU] at hOk; cases hOk
      exact hOpUnchecked _ _ _ m out hU
  · -- .getObjTagNatAvailable
    unfold applyStep at ok
    have hPost : Post (fun out =>
        CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
        (HasExtImport m n → HasExtImport out n))
        (ResidentRuntime.internalizeGetObjTagNat m false) := by
      unfold ResidentRuntime.internalizeGetObjTagNat
      simp only [validateInput, validateOutput, Bool.false_eq_true, ↓reduceIte]
      post
      all_goals first
        | exact ⟨.refl _ _, id⟩
        | exact ⟨(CodeSlots.refl _ _).push _, hasExtImport_of_decl_filter hNotGetObj⟩
    exact hPost out (CompiledAbi.transform_ok ok)
  · -- .readProjections
    unfold applyStep at ok
    have hPost : Post (fun out =>
        CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
        (HasExtImport m n → HasExtImport out n))
        (ResidentRuntime.internalizeReadProjections m false) := by
      unfold ResidentRuntime.internalizeReadProjections
      simp only [validateInput, validateOutput, Bool.false_eq_true, ↓reduceIte]
      post
      all_goals exact hOpsUnchecked ‹_›
    exact hPost out (CompiledAbi.transform_ok ok)
  · -- .allocator
    unfold applyStep at ok
    have hPost : Post (fun out =>
        CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
        (HasExtImport m n → HasExtImport out n))
        (ResidentAllocator.install m false) := by
      unfold ResidentAllocator.install
      simp only [Bool.false_eq_true, ↓reduceIte]
      post
      all_goals exact ⟨(CodeSlots.refl _ _).append _, id⟩
    exact hPost out (CompiledAbi.transform_ok ok)
  · -- .closureProjections
    unfold applyStep at ok
    have hPost : Post (fun out =>
        CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
        (HasExtImport m n → HasExtImport out n))
        (ResidentRuntime.internalizeClosureProjections m false) := by
      unfold ResidentRuntime.internalizeClosureProjections
      simp only [validateInput, validateOutput, installClosureApplicationGlobals,
        Bool.false_eq_true, ↓reduceIte]
      post
      all_goals first
        | exact ⟨.refl _ _, id⟩
        | (rename_i hOkU; have hG := hOpsUnchecked hOkU; split at hG <;> exact hG)
    exact hPost out (CompiledAbi.transform_ok ok)
  · -- .closureMatches
    unfold applyStep at ok
    have hPost : Post (fun out =>
        CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
        (HasExtImport m n → HasExtImport out n))
        (ResidentRuntime.internalizeClosureMatches m false) := by
      unfold ResidentRuntime.internalizeClosureMatches
      simp only [validateInput, validateOutput, Bool.false_eq_true, ↓reduceIte]
      post
      all_goals first
        | exact ⟨.refl _ _, id⟩
        | (rename_i hOkU; have hG := hOpsUnchecked hOkU;
            exact ⟨((CodeSlots.refl _ _).push _).trans hG.1, hG.2⟩)
    exact hPost out (CompiledAbi.transform_ok ok)
  · unfold applyStep at ok; exact step_keeps_ctor (CompiledAbi.transform_ok ok)
  · unfold applyStep at ok; exact step_keeps_immNat (CompiledAbi.transform_ok ok)
  · unfold applyStep at ok; exact step_keeps_pap (CompiledAbi.transform_ok ok)
  · unfold applyStep at ok; exact step_keeps_mutation (.inl (CompiledAbi.transform_ok ok))
  · unfold applyStep at ok; exact step_keeps_inc (CompiledAbi.transform_ok ok)
  · unfold applyStep at ok; exact step_keeps_rel (CompiledAbi.transform_ok ok)
  · unfold applyStep at ok; exact step_keeps_mutation (.inr (CompiledAbi.transform_ok ok))
  · unfold applyStep at ok; exact step_keeps_scalarBox hNotU32 (CompiledAbi.transform_ok ok)

private theorem IsNatDecisionDecl.stays {n : Name} (hDec : IsNatDecisionDecl n) :
    n ≠ ResidentRuntime.getObjTagNatDeclaration ∧ n ≠ `UInt32.decEq := by
  rcases hDec with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> cases k <;> decide

private theorem preNumericStep_keeps_decision {s : ResidentLinker.Step} {n : Name}
    (hDec : IsNatDecisionDecl n)
    (hStep : s ∈ #[ResidentLinker.Step.getTag, .isShared, .getObjTagNatAvailable,
      .readProjections, .allocator, .closureProjections, .closureMatches,
      .constructors, .immediateNaturals, .partialApplications, .setters,
      .increments, .releases, .tagSetters, .scalarBoxesAvailable])
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
    (HasExtImport m n → HasExtImport out n) :=
  preNumericStep_keeps hDec.stays.1 hDec.stays.2 hStep ok

open private rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentNumeric in
/-- `.numericAvailable` rewrites `[.call (.declaration n)]` to
`[.call (.declaration (ResidentNumeric.externalName n))]` whenever `n` is imported. -/
private theorem numericAvailable_rewrites_decision {n : Name} (hDec : IsNatDecisionDecl n)
    {m out : Fir.Wasm.Module} (hImp : HasExtImport m n)
    (ok : applyStep false .numericAvailable m = .ok out) :
    CodeSlots [.call (.declaration n)]
      [.call (.declaration (ResidentNumeric.externalName n))] m.functions out.functions := by
  have hInDecl : n ∈ ResidentNumeric.externalDeclarations := by
    rcases hDec with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> cases k <;> decide +kernel
  unfold applyStep at ok
  have hInPres : (ResidentNumeric.externalDeclarations.filter fun decl =>
      m.imports.any (·.declaration? == some decl)).contains n = true :=
    Array.contains_iff_mem.mpr (Array.mem_filter.mpr ⟨hInDecl, hImp⟩)
  have hNotEmp : (ResidentNumeric.externalDeclarations.filter fun decl =>
      m.imports.any (·.declaration? == some decl)).isEmpty = false := by
    cases hE : (ResidentNumeric.externalDeclarations.filter fun decl =>
        m.imports.any (·.declaration? == some decl)).isEmpty with
    | false => rfl
    | true =>
      have hSz : (ResidentNumeric.externalDeclarations.filter fun decl =>
          m.imports.any (·.declaration? == some decl)).size = 0 := Array.isEmpty_iff_size_eq_zero.mp hE
      have hMem := Array.contains_iff_mem.mp hInPres
      obtain ⟨i, hi, _⟩ := Array.mem_iff_getElem.mp hMem
      omega
  have hPost : Post (fun out =>
      CodeSlots [.call (.declaration n)]
        [.call (.declaration (ResidentNumeric.externalName n))] m.functions out.functions)
      (ResidentNumeric.internalizeAvailable m false) := by
    unfold ResidentNumeric.internalizeAvailable rewriteFunction
    simp only [Bool.false_eq_true, ↓reduceIte]
    post
    all_goals
      first
      | (exfalso; rename_i hEmp; rw [hNotEmp] at hEmp; cases hEmp)
      | exact ((CodeSlots.of_map
          (srcCode := [.call (.declaration n)])
          (dstCode := [.call (.declaration (ResidentNumeric.externalName n))])
          (φ := rewriteInstruction _)
          (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
          (fun l => by
            simp only [rewriteInstruction, Instruction.mapCalls, List.map_cons, List.map_nil]
            have hC : (ResidentNumeric.externalDeclarations.filter fun decl =>
                m.imports.any (·.declaration? == some decl)).contains n = true := hInPres
            rw [hC]; rfl) m.functions).append _).append _
  exact hPost out (CompiledAbi.transform_ok ok)

private theorem slice!_copy_bytes (s : String) (p1 p2 : s.toSlice.Pos) (hle : p1 ≤ p2) :
    (s.toSlice.slice! p1 p2).copy.toByteArray =
      s.toByteArray.extract p1.offset.byteIdx p2.offset.byteIdx := by
  simp [String.Slice.slice!, String.Slice.slice, hle, String.Slice.toByteArray_copy,
    String.toSlice, String.Slice.Pos.str, String.Pos.Raw.offsetBy]

private theorem isValid_of_ascii (s : String)
    (hAscii : ∀ i (hi : i < s.toByteArray.size), (s.toByteArray[i]'hi).toNat < 128)
    {idx : Nat} (hLt : idx < s.toByteArray.size) :
    String.Pos.Raw.IsValid s ⟨idx⟩ := by
  rw [String.Pos.Raw.isValid_iff_isUTF8FirstByte]
  right
  refine ⟨hLt, ?_⟩
  have h128 : (s.getUTF8Byte ⟨idx⟩ hLt).toNat < 128 := hAscii idx hLt
  unfold UInt8.IsUTF8FirstByte
  have hAnd : (s.getUTF8Byte ⟨idx⟩ hLt &&& 0x80) = 0 := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and]
    change (s.getUTF8Byte ⟨idx⟩ hLt).toNat &&& 128 = 0
    have hBit : ∀ n < 2 ^ 7, n &&& 128 = 0 := by
      intro n hn
      have : Nat.testBit (n &&& 128) = fun _ => false := by
        funext k
        rw [Nat.testBit_and]
        by_cases hk : k = 7
        · subst hk; simp [Nat.testBit_lt_two_pow hn]
        · have : Nat.testBit 128 k = false := by
            change Nat.testBit (2 ^ 7) k = false
            rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hk)
          simp [this]
      exact Nat.eq_of_testBit_eq fun k => by rw [congrFun this k, Nat.zero_testBit]
    exact hBit _ h128
  simp [hAnd]

private theorem toSlice_copy (s : String) : s.toSlice.copy = s := by
  have h := String.Slice.toByteArray_copy (s := s.toSlice)
  have hEx : s.toByteArray.extract 0 s.toByteArray.size = s.toByteArray := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (Nat.le_refl _)
  have hEq : s.toSlice.copy.toByteArray = s.toByteArray := by
    change s.toSlice.copy.toByteArray = s.toByteArray.extract 0 s.toByteArray.size at h
    exact h.trans hEx
  cases h1 : s.toSlice.copy; cases s
  rw [h1] at hEq
  congr

private theorem string_eq_of_data {s t : String}
    (h : s.toByteArray.data = t.toByteArray.data) : s = t := by
  have hb : s.toByteArray = t.toByteArray := ByteArray.ext h
  cases s; cases t; congr

private theorem replace_dot_bytes (s : String)
    (hAscii : ∀ i (hi : i < s.toByteArray.size), (s.toByteArray[i]'hi).toNat < 128) :
    (s.replace "." "_").toByteArray.data =
      s.toByteArray.data.map (fun b => if b == 46 then 95 else b) := by
  have hPatNE : (".".toSlice).isEmpty = false := by decide
  have hDotSz : ".".toByteArray.size = 1 := by decide
  have hDotData : ".".toByteArray.data = #[46] := by decide
  have hDot0 : ".".toByteArray[0]'(by decide) = 46 := by decide
  have hUnderData : ((String.ToSlice.toSlice "_").copy).toByteArray.data = #[95] := by decide
  have hCopy : s.toSlice.copy = s := toSlice_copy s
  have hValid := @String.Slice.Pattern.Model.LawfulToForwardSearcherModel.isValidSearchFrom_toList
    String.Slice ".".toSlice _ _ _ _ _
    (String.Slice.Pattern.Model.ForwardSliceSearcher.lawfulToForwardSearcherModel hPatNE) s.toSlice
  simp only [String.replace, String.Slice.replace]
  change (Std.Iter.fold _ "" (String.Slice.Pattern.ToForwardSearcher.toSearcher ".".toSlice s.toSlice)).toByteArray.data = _
  rw [← Std.Iter.foldl_toList]
  have hAppendSlice : ∀ (a : String) (sl : String.Slice), a ++ sl = a ++ sl.copy := by
    intro a sl; simp [HAppend.hAppend, Append.append]
  have hFold : ∀ (pos : s.toSlice.Pos) (l : List (String.Slice.Pattern.SearchStep s.toSlice))
      (acc : String),
      String.Slice.Pattern.Model.IsValidSearchFrom ".".toSlice pos l →
      (l.foldl (fun x x_1 => match x, x_1 with
        | sofar, .matched _ _ => sofar ++ String.ToSlice.toSlice "_"
        | sofar, .rejected a b => sofar ++ s.toSlice.slice! a b) acc).toByteArray.data =
      acc.toByteArray.data ++
        (s.toByteArray.data.extract pos.offset.byteIdx s.toByteArray.size).map
          (fun b => if b == 46 then 95 else b) := by
    intro pos l acc hv
    induction hv generalizing acc with
    | endPos =>
      have hEnd : s.toSlice.endPos.offset.byteIdx = s.toByteArray.size := rfl
      have hEmpEx : s.toByteArray.data.extract s.toByteArray.size s.toByteArray.size = #[] :=
        Array.extract_eq_empty_iff.mpr (Nat.min_le_left _ _)
      rw [List.foldl_nil, hEnd, hEmpEx, Array.map_empty, Array.append_empty]
    | @matched l p1 p2 hLong hRest ih =>
      rw [List.foldl_cons, ih]
      dsimp only
      rw [hAppendSlice]
      have hEx := (String.Slice.Pattern.Model.ForwardSliceSearcher.isLongestMatchAt_iff_extract hPatNE).mp hLong
      rw [hCopy, toSlice_copy] at hEx
      have hP2Le : p2.offset.byteIdx ≤ s.toByteArray.size := p2.isValidForSlice.le_utf8ByteSize
      have hLe : p1.offset.byteIdx ≤ p2.offset.byteIdx := by
        have hSz := congrArg ByteArray.size hEx
        rw [ByteArray.size_extract, hDotSz] at hSz
        omega
      rw [String.toByteArray_append, ByteArray.data_append, Array.append_assoc]
      congr 1
      rw [hUnderData]
      have hExData : s.toByteArray.data.extract p1.offset.byteIdx p2.offset.byteIdx = #[46] := by
        have := congrArg ByteArray.data hEx
        rwa [ByteArray.data_extract, hDotData] at this
      have hSplit : s.toByteArray.data.extract p1.offset.byteIdx s.toByteArray.size =
          s.toByteArray.data.extract p1.offset.byteIdx p2.offset.byteIdx ++
          s.toByteArray.data.extract p2.offset.byteIdx s.toByteArray.size := by
        have := Array.extract_append_extract (as := s.toByteArray.data)
          (i := p1.offset.byteIdx) (j := p2.offset.byteIdx) (k := s.toByteArray.size)
        rw [Nat.min_eq_left hLe, Nat.max_eq_right hP2Le] at this
        exact this.symm
      rw [hSplit, hExData, Array.map_append]
      simp
    | @mismatched l p1 p2 hLt hNo hRest ih =>
      rw [List.foldl_cons, ih]
      dsimp only
      rw [hAppendSlice]
      have hLtOff : p1.offset.byteIdx < p2.offset.byteIdx := String.Slice.Pos.lt_iff.mp hLt
      have hLe : p1 ≤ p2 := String.Slice.Pos.le_iff.mpr (Nat.le_of_lt hLtOff)
      have hP2Le : p2.offset.byteIdx ≤ s.toByteArray.size := p2.isValidForSlice.le_utf8ByteSize
      rw [String.toByteArray_append, ByteArray.data_append, Array.append_assoc]
      congr 1
      rw [slice!_copy_bytes s p1 p2 hLe, ByteArray.data_extract]
      have hSplit : s.toByteArray.data.extract p1.offset.byteIdx s.toByteArray.size =
          s.toByteArray.data.extract p1.offset.byteIdx p2.offset.byteIdx ++
          s.toByteArray.data.extract p2.offset.byteIdx s.toByteArray.size := by
        have := Array.extract_append_extract (as := s.toByteArray.data)
          (i := p1.offset.byteIdx) (j := p2.offset.byteIdx) (k := s.toByteArray.size)
        rw [Nat.min_eq_left (Nat.le_of_lt hLtOff), Nat.max_eq_right hP2Le] at this
        exact this.symm
      rw [hSplit, Array.map_append]
      congr 1
      apply Array.ext_getElem?
      intro j
      rw [Array.getElem?_map]
      by_cases hj : j < (s.toByteArray.data.extract p1.offset.byteIdx p2.offset.byteIdx).size
      · rw [Array.getElem?_eq_getElem hj, Option.map_some]
        congr 1
        have hIdxLt : p1.offset.byteIdx + j < p2.offset.byteIdx := by
          simp [Array.size_extract] at hj; omega
        have hElem : (s.toByteArray.data.extract p1.offset.byteIdx p2.offset.byteIdx)[j]'hj =
            s.toByteArray[p1.offset.byteIdx + j]'(by omega) := by
          rw [Array.getElem_extract]; rfl
        rw [hElem]
        by_cases hDot : s.toByteArray[p1.offset.byteIdx + j]'(by omega) == 46
        · exfalso
          have hv := isValid_of_ascii s hAscii (idx := p1.offset.byteIdx + j) (by omega)
          let pos : s.toSlice.Pos := (String.Pos.mk ⟨p1.offset.byteIdx + j⟩ hv).toSlice
          have hGe : p1 ≤ pos := String.Slice.Pos.le_iff.mpr (by show p1.offset.byteIdx ≤ p1.offset.byteIdx + j; omega)
          have hLtP : pos < p2 := String.Slice.Pos.lt_iff.mpr (by show p1.offset.byteIdx + j < p2.offset.byteIdx; omega)
          refine hNo pos hGe hLtP ?_
          rw [String.Slice.Pattern.Model.ForwardSliceSearcher.matchesAt_iff_getElem hPatNE]
          refine ⟨by rw [hCopy, toSlice_copy, hDotSz]; show p1.offset.byteIdx + j + 1 ≤ s.toByteArray.size; omega,
            fun k hk => ?_⟩
          rw [toSlice_copy, hDotSz] at hk
          have hk0 : k = 0 := by omega
          subst hk0
          have h46 : s.toByteArray[p1.offset.byteIdx + j]'(by omega) = 46 := beq_iff_eq.mp hDot
          simp only [hCopy, toSlice_copy, Nat.add_zero]
          exact hDot0.trans h46.symm
        · simp [hDot]
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hj), Option.map_none]
  have h0 := hFold s.toSlice.startPos _ "" hValid
  have hStart : s.toSlice.startPos.offset.byteIdx = 0 := rfl
  have hEmpty : "".toByteArray.data = #[] := rfl
  have hFull : s.toByteArray.data.extract 0 s.toByteArray.size = s.toByteArray.data :=
    Array.extract_eq_self_of_le (Nat.le_refl _)
  rw [hStart, hEmpty, Array.empty_append, hFull] at h0
  convert h0 using 4
  funext x step
  cases step <;> rfl

private theorem replace_dot_eq (s t : String)
    (hAscii : s.toByteArray.data.toList.all (·.toNat < 128) = true)
    (hBytes : s.toByteArray.data.toList.map (fun b => if b == 46 then 95 else b) = t.toByteArray.data.toList) :
    s.replace "." "_" = t := by
  apply string_eq_of_data
  rw [replace_dot_bytes s (fun i hi => by
    have hMem : s.toByteArray.data[i]'hi ∈ s.toByteArray.data.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
    have h := List.all_eq_true.mp hAscii _ hMem
    exact of_decide_eq_true h)]
  exact Array.toList_inj.mp (by simpa [Array.toList_map] using hBytes)

open private Lean.Name.needsNoEscape Lean.Name.toStringWithSep.maybeEscape
  from Init.Data.ToString.Name in
private theorem escapePart_of_toList (s : String)
    (h1 : 0 < s.utf8ByteSize)
    (h2 : Lean.isIdFirst (s.front?.getD 'A') = true)
    (h3 : (s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest = true) :
    Lean.Name.escapePart s false = some s := by
  have hall : (s.toRawSubstring.drop 1).all Lean.isIdRest = true := by
    rw [Substring.Raw.all, String.Slice.all_bool_eq]
    exact h3
  simp [Lean.Name.escapePart, Lean.Name.needsNoEscape, h1, h2, hall]

open private Lean.Name.needsNoEscape Lean.Name.toStringWithSep.maybeEscape
  from Init.Data.ToString.Name in
private theorem name_toString_2 (s1 s2 : String)
    (e1 : Lean.Name.escapePart s1 false = some s1)
    (e2 : Lean.Name.escapePart s2 false = some s2) :
    (Lean.Name.str (Lean.Name.str .anonymous s1) s2).toString = s1 ++ "." ++ s2 := by
  unfold Lean.Name.toString Lean.Name.toStringWithToken
  generalize (true && _ && _ && _) = esc
  cases esc <;> simp [Lean.Name.toStringWithSep, Lean.Name.toStringWithSep.maybeEscape, e1, e2]

private theorem numExtName_2 (s1 s2 : String)
    (e1 : Lean.Name.escapePart s1 false = some s1)
    (e2 : Lean.Name.escapePart s2 false = some s2)
    (hAscii : (s1 ++ "." ++ s2).toByteArray.data.toList.all (·.toNat < 128) = true)
    (hBytes : (s1 ++ "." ++ s2).toByteArray.data.toList.map (fun b => if b == 46 then 95 else b) =
      (s1 ++ "_" ++ s2).toByteArray.data.toList) :
    ResidentNumeric.externalName (Lean.Name.str (Lean.Name.str .anonymous s1) s2) =
      Name.mkSimple ("fir_ext_" ++ s1 ++ "_" ++ s2) := by
  unfold ResidentNumeric.externalName
  rw [name_toString_2 s1 s2 e1 e2, replace_dot_eq _ _ hAscii hBytes]
  simp [toString, String.append_assoc]

private theorem escapePart_Nat : Lean.Name.escapePart "Nat" false = some "Nat" :=
  escapePart_of_toList "Nat" (by decide) (by decide +kernel) (by decide +kernel)
private theorem escapePart_Int : Lean.Name.escapePart "Int" false = some "Int" :=
  escapePart_of_toList "Int" (by decide) (by decide +kernel) (by decide +kernel)

private theorem numExtName_intNatAbs :
    ResidentNumeric.externalName `Int.natAbs = Name.mkSimple "fir_ext_Int_natAbs" :=
  numExtName_2 "Int" "natAbs" escapePart_Int
    (escapePart_of_toList "natAbs" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
private theorem numExtName_intSub :
    ResidentNumeric.externalName `Int.sub = Name.mkSimple "fir_ext_Int_sub" :=
  numExtName_2 "Int" "sub" escapePart_Int
    (escapePart_of_toList "sub" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
private theorem numExtName_intAdd :
    ResidentNumeric.externalName `Int.add = Name.mkSimple "fir_ext_Int_add" :=
  numExtName_2 "Int" "add" escapePart_Int
    (escapePart_of_toList "add" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
private theorem numExtName_natAdd :
    ResidentNumeric.externalName `Nat.add = Name.mkSimple "fir_ext_Nat_add" :=
  numExtName_2 "Nat" "add" escapePart_Nat
    (escapePart_of_toList "add" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
private theorem numExtName_natSub :
    ResidentNumeric.externalName `Nat.sub = Name.mkSimple "fir_ext_Nat_sub" :=
  numExtName_2 "Nat" "sub" escapePart_Nat
    (escapePart_of_toList "sub" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
private theorem numExtName_natDecEq :
    ResidentNumeric.externalName `Nat.decEq = Name.mkSimple "fir_ext_Nat_decEq" :=
  numExtName_2 "Nat" "decEq" escapePart_Nat
    (escapePart_of_toList "decEq" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
private theorem numExtName_natDecLt :
    ResidentNumeric.externalName `Nat.decLt = Name.mkSimple "fir_ext_Nat_decLt" :=
  numExtName_2 "Nat" "decLt" escapePart_Nat
    (escapePart_of_toList "decLt" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
private theorem numExtName_natDecLe :
    ResidentNumeric.externalName `Nat.decLe = Name.mkSimple "fir_ext_Nat_decLe" :=
  numExtName_2 "Nat" "decLe" escapePart_Nat
    (escapePart_of_toList "decLe" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
private theorem numExtName_intDecEq :
    ResidentNumeric.externalName `Int.decEq = Name.mkSimple "fir_ext_Int_decEq" :=
  numExtName_2 "Int" "decEq" escapePart_Int
    (escapePart_of_toList "decEq" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
private theorem numExtName_intDecLt :
    ResidentNumeric.externalName `Int.decLt = Name.mkSimple "fir_ext_Int_decLt" :=
  numExtName_2 "Int" "decLt" escapePart_Int
    (escapePart_of_toList "decLt" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
private theorem numExtName_intDecLe :
    ResidentNumeric.externalName `Int.decLe = Name.mkSimple "fir_ext_Int_decLe" :=
  numExtName_2 "Int" "decLe" escapePart_Int
    (escapePart_of_toList "decLe" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
private theorem numExtName_intNegSucc :
    ResidentNumeric.externalName `Int.negSucc = Name.mkSimple "fir_ext_Int_negSucc" :=
  numExtName_2 "Int" "negSucc" escapePart_Int
    (escapePart_of_toList "negSucc" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
private theorem numExtName_intNeg :
    ResidentNumeric.externalName `Int.neg = Name.mkSimple "fir_ext_Int_neg" :=
  numExtName_2 "Int" "neg" escapePart_Int
    (escapePart_of_toList "neg" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)

private theorem replacementNames_get?_of_intDecision (k : DecisionKind) :
    replacementNames.get? (ResidentNumeric.externalName (intDecisionDecl k)) =
      some (ResidentBigNumeric.externalName (intDecisionDecl k)) := by
  unfold replacementNames
  rw [← Array.foldl_toList]
  have hList : ResidentNumeric.externalDeclarations.toList =
      [`Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub,
       `Int.add, `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg, `Int.decEq, `Int.decLe] := by decide
  rw [hList]
  have hTail : ∀ (init : Std.HashMap Name Name) (d : Name) (pre post : List Name),
      (∀ x ∈ post, ResidentNumeric.externalName x ≠ ResidentNumeric.externalName d) →
      ((pre ++ d :: post).foldl (fun (names : Std.HashMap Name Name) decl =>
        names.insert (ResidentNumeric.externalName decl) (ResidentBigNumeric.externalName decl))
        init).get? (ResidentNumeric.externalName d) =
        some (ResidentBigNumeric.externalName d) := by
    intro init d pre post hPost
    rw [List.foldl_append, List.foldl_cons]
    generalize pre.foldl _ init = a
    have hIns : (a.insert (ResidentNumeric.externalName d)
        (ResidentBigNumeric.externalName d)).get? (ResidentNumeric.externalName d) =
        some (ResidentBigNumeric.externalName d) := by
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self]
    generalize a.insert (ResidentNumeric.externalName d) (ResidentBigNumeric.externalName d) = b at hIns ⊢
    induction post generalizing b with
    | nil => exact hIns
    | cons x xs ih =>
      rw [List.foldl_cons]
      refine ih (fun y hy => hPost y (by simp [hy])) _ ?_
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      have hNe := hPost x (by simp)
      simpa [hNe] using hIns
  cases k with
  | eq =>
    exact hTail _ `Int.decEq
      [`Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub,
       `Int.add, `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg]
      [`Int.decLe] (by
        intro x hx; simp only [List.mem_singleton] at hx; subst hx
        rw [numExtName_intDecLe, numExtName_intDecEq]; decide)
  | lt =>
    exact hTail _ `Int.decLt
      [`Int.ofNat]
      [`Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub, `Int.add,
       `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg, `Int.decEq, `Int.decLe] (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [numExtName_intNatAbs, numExtName_intDecLt]; decide
        · rw [numExtName_intSub, numExtName_intDecLt]; decide
        · rw [numExtName_natAdd, numExtName_intDecLt]; decide
        · rw [numExtName_natDecEq, numExtName_intDecLt]; decide
        · rw [numExtName_natSub, numExtName_intDecLt]; decide
        · rw [numExtName_intAdd, numExtName_intDecLt]; decide
        · rw [numExtName_natDecLt, numExtName_intDecLt]; decide
        · rw [numExtName_natDecLe, numExtName_intDecLt]; decide
        · rw [numExtName_intNegSucc, numExtName_intDecLt]; decide
        · rw [numExtName_intNeg, numExtName_intDecLt]; decide
        · rw [numExtName_intDecEq, numExtName_intDecLt]; decide
        · rw [numExtName_intDecLe, numExtName_intDecLt]; decide)
  | le =>
    exact hTail _ `Int.decLe
      [`Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub,
       `Int.add, `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg, `Int.decEq]
      [] (by simp)

open private rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentBigNumeric in
/-- `.bigNumeric` rewrites `[.call (.declaration (ResidentNumeric.externalName n))]` to
`natDecisionTargetCode n` (`natDecisionCallSiteBody` for `Nat.dec*`, direct call to
`ResidentBigNumeric.externalName n` for `Int.dec*`). -/
private theorem bigNumeric_rewrites_decision {n : Name} (hDec : IsNatDecisionDecl n)
    {m out : Fir.Wasm.Module} (ok : applyStep false .bigNumeric m = .ok out) :
    CodeSlots [.call (.declaration (ResidentNumeric.externalName n))]
      (natDecisionTargetCode n) m.functions out.functions := by
  have hPost : Post (fun out =>
      CodeSlots [.call (.declaration (ResidentNumeric.externalName n))]
        (natDecisionTargetCode n) m.functions out.functions)
      (ResidentBigNumeric.internalize m false) := by
    unfold ResidentBigNumeric.internalize
    simp only [Bool.false_eq_true, ↓reduceIte]
    post
    all_goals
      have hCS := CompiledAbi.mapError_ok (by assumption : Except.mapError _
        (ResidentCallSite.rewriteModuleFunctions internalCallSiteRewrites m) = .ok _)
      rcases hDec with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hFind : match internalCallSiteRewrites.find?
            (·.target == .declaration (ResidentNumeric.externalName (natDecisionDecl k))) with
          | some rw => rw.body = natDecisionTargetCode (natDecisionDecl k)
          | none => natDecisionTargetCode (natDecisionDecl k) =
              [.call (.declaration (ResidentNumeric.externalName (natDecisionDecl k)))] := by
          cases k <;> simp [internalCallSiteRewrites, natDecisionTargetCode, natDecisionDecl,
            natDecisionCallSiteRewriteFor, natAddCallSiteRewriteFor, natSubCallSiteRewriteFor,
            numExtName_natAdd, numExtName_natSub,
            numExtName_natDecEq, numExtName_natDecLt, numExtName_natDecLe]
        have h1 := CodeSlots.of_callSite_rewrite hFind hCS
        exact ((h1.trans (CodeSlots.of_track (natDecisionTargetCode_calls_helpers (.inl ⟨k, rfl⟩))
          (Track.map (W := fun _ => False) big_rewrites))).append _).append _
      · have hFind : match internalCallSiteRewrites.find?
            (·.target == .declaration (ResidentNumeric.externalName (intDecisionDecl k))) with
          | some rw => rw.body = ([.call (.declaration (ResidentNumeric.externalName (intDecisionDecl k)))] : List Fir.Wasm.Instruction)
          | none => ([.call (.declaration (ResidentNumeric.externalName (intDecisionDecl k)))] : List Fir.Wasm.Instruction) =
              [.call (.declaration (ResidentNumeric.externalName (intDecisionDecl k)))] := by
          cases k <;> simp [internalCallSiteRewrites, intDecisionDecl,
            natDecisionCallSiteRewriteFor, natAddCallSiteRewriteFor, natSubCallSiteRewriteFor,
            numExtName_natAdd, numExtName_natSub,
            numExtName_natDecEq, numExtName_natDecLt, numExtName_natDecLe,
            numExtName_intDecEq, numExtName_intDecLt, numExtName_intDecLe]
        have h1 := CodeSlots.of_callSite_rewrite hFind hCS
        have hGet : replacementNames.get? (ResidentNumeric.externalName (intDecisionDecl k)) =
            some (intDecisionFunction k).name := by
          have hR := replacementNames_get?_of_intDecision k
          cases k <;> exact hR
        rw [Std.HashMap.get?_eq_getElem?] at hGet
        exact ((h1.trans (by
          rw [natDecisionTargetCode_int]
          unfold rewriteFunction
          exact CodeSlots.of_map
            (srcCode := [.call (.declaration (ResidentNumeric.externalName (intDecisionDecl k)))])
            (dstCode := [.call (.declaration (intDecisionFunction k).name)])
            (φ := rewriteInstruction replacementNames)
            (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
            (fun l => by simp [rewriteInstruction, Instruction.mapCalls, hGet]) _)).append _).append _
  unfold applyStep at ok
  exact hPost out (CompiledAbi.transform_ok ok)

/-- The 14 non-tail steps after `.bigNumeric` in `closedApplicationFamilySteps`. -/
private def postBigNumericSteps : List ResidentLinker.Step := [
  .natArithmeticAvailable,
  .fixedWidthAvailable,
  .floatAvailable,
  .arraysTrustedAvailable,
  .byteArraysTrustedAvailable,
  .natModAvailable,
  .natShiftAvailable,
  .platformAvailable,
  .usizeAvailable,
  .stringOperationsAvailable,
  .hashAvailable,
  .nameAvailable,
  .stringLiterals,
  .fallbacksAvailable]

private theorem postBigNumericSteps_nonTail :
    ∀ s ∈ postBigNumericSteps, isTailCallStep s = false ∧ Spares (fun _ => False) (touches s) := by
  intro s hs
  refine ⟨?_, fun _ h => h.elim⟩
  simp only [postBigNumericSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Batch 2 of `artifactFrontPolicy`: starts with `.scalarBoxesAvailable`, `.numericAvailable`,
`.bigNumeric`, followed by `postBigNumericSteps`. -/
private def batch2Steps : Array ResidentLinker.Step :=
  #[.scalarBoxesAvailable, .numericAvailable, .bigNumeric] ++ postBigNumericSteps.toArray

/-- Every non-`cacheSets`, non-tail step in `preCache` leaves `[.call (.declaration n)]`
unchanged on probe blocks and preserves `HasExtImport · n`. -/
private theorem preCache_steps_keeps {n : Name}
    (hNotGetObj : n ≠ ResidentRuntime.getObjTagNatDeclaration) (hNotU32 : n ≠ `UInt32.decEq) :
    ∀ (xs : List ResidentLinker.Step) (m out : Fir.Wasm.Module),
      (∀ s ∈ xs, s ∈ #[ResidentLinker.Step.getTag, .isShared, .getObjTagNatAvailable,
        .readProjections, .allocator, .closureProjections, .closureMatches,
        .constructors, .immediateNaturals, .partialApplications, .setters,
        .increments, .releases, .tagSetters, .scalarBoxesAvailable]) →
      applySteps false xs m = .ok out →
      CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
      (HasExtImport m n → HasExtImport out n) := by
  intro xs
  induction xs with
  | nil =>
    intro m out _ ok
    rw [applySteps] at ok; cases ok
    exact ⟨.refl _ _, id⟩
  | cons s xs ih =>
    intro m out hSub ok
    rw [applySteps] at ok
    obtain ⟨mid, hFirst, hRest⟩ := Linker.bind_ok ok
    obtain ⟨hC1, hI1⟩ := preNumericStep_keeps hNotGetObj hNotU32 (hSub s (by simp)) hFirst
    obtain ⟨hC2, hI2⟩ := ih mid out (fun t ht => hSub t (by simp [ht])) hRest
    exact ⟨hC1.trans hC2, fun h => hI2 (hI1 h)⟩

private theorem preCache_steps_keeps_decision {n : Name} (hDec : IsNatDecisionDecl n) :
    ∀ (xs : List ResidentLinker.Step) (m out : Fir.Wasm.Module),
      (∀ s ∈ xs, s ∈ #[ResidentLinker.Step.getTag, .isShared, .getObjTagNatAvailable,
        .readProjections, .allocator, .closureProjections, .closureMatches,
        .constructors, .immediateNaturals, .partialApplications, .setters,
        .increments, .releases, .tagSetters, .scalarBoxesAvailable]) →
      applySteps false xs m = .ok out →
      CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∧
      (HasExtImport m n → HasExtImport out n) :=
  preCache_steps_keeps hDec.stays.1 hDec.stays.2

/-- Extract `planCode plan (.declaration n)` from a `CodeSlots` proof on `probeModule m`. -/
private theorem planCode_of_codeSlots {xs : Array ResidentLinker.Step}
    {m out p : Fir.Wasm.Module} {plan : RewritePlan} {n : Name} {dst : List Fir.Wasm.Instruction}
    (_r : PlanResult xs m out p plan) (i : Nat) (lbl : FVarId)
    (target : (planTargets m)[i]? = some (.declaration n))
    (block : (p.functions[m.functions.size]!).body[i]? =
      some (.block lbl (planCode plan (.declaration n))))
    (slots : CodeSlots [.call (.declaration n)] dst (probeModule m).functions p.functions) :
    planCode plan (.declaration n) = dst := by
  let probe : Fir.Wasm.Function := {
    name := rewriteProbeName, params := #[], results := #[], locals := #[]
    body := (planTargets m).toList.zipIdx.map fun (t, idx) =>
      Fir.Wasm.Instruction.block (rewriteProbeLabel idx) [.call t] }
  have at_ : (probeModule m).functions[m.functions.size]? = some probe := by
    simp only [probeModule]
    rw [Array.getElem?_push, ite_eq_left (by simp)]
  have cells : Cells probe := ⟨by show rewriteProbeName ≠ _; decide +kernel, fun x mem => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp mem; exact ⟨_, _, rfl⟩⟩
  have here : probe.body[i]? = some (.block (rewriteProbeLabel i) [.call (.declaration n)]) := by
    show (List.map _ _)[i]? = _
    rw [List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList, target]
    simp
  obtain ⟨g, there, put⟩ := slots _ _ at_
  obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp there
  rw [getElem!_pos p.functions _ lt, eq, (put cells).2 i _ here] at block
  exact (Fir.Wasm.Instruction.block.inj (Option.some.inj block)).2.symm

/-- If `.declaration n ∈ planTargets m`, then `HasExtImport m n`. -/
private theorem hasExtImport_of_planTargets {m : Fir.Wasm.Module} {i : Nat} {n : Name}
    (hAt : (planTargets m)[i]? = some (.declaration n)) : HasExtImport m n := by
  have hMem : Fir.Wasm.CallTarget.declaration n ∈ planTargets m := Array.mem_of_getElem? hAt
  unfold planTargets at hMem
  rcases Array.mem_append.mp hMem with hRt | hExt
  · obtain ⟨op, _, hEq⟩ := Array.mem_map.mp hRt; cases hEq
  · obtain ⟨nm, hNm, hEq⟩ := Array.mem_map.mp hExt
    cases hEq
    have hInFM := (Array.mem_filter.mp hNm).1
    obtain ⟨imp, hImpMem, hDecl⟩ := Array.mem_filterMap.mp hInFM
    exact Array.any_eq_true'.mpr ⟨imp, hImpMem, beq_iff_eq.mpr hDecl⟩

/-- On Batch 2 (`batch2Steps`), every `Nat`/`Int` decision declaration `n` is either
unimported (`planCode plan (.declaration n) = [.call (.declaration n)]`) or rewritten
to `natDecisionTargetCode n`. -/
private theorem batch2_planCode_decision {m out p : Fir.Wasm.Module} {plan : RewritePlan}
    (r : PlanResult batch2Steps m out p plan) {n : Name} (hDec : IsNatDecisionDecl n) :
    planCode plan (.declaration n) = [.call (.declaration n)] ∨
    planCode plan (.declaration n) = natDecisionTargetCode n := by
  rcases r.code (.declaration n) with same | ⟨i, lbl, target, block⟩
  · exact .inl same
  · right
    have hImp0 : HasExtImport (probeModule m) n := by
      show HasExtImport m n
      exact hasExtImport_of_planTargets target
    have hSteps := r.steps
    simp only [batch2Steps, Array.toList_append, List.cons_append, List.nil_append] at hSteps
    rw [applySteps] at hSteps
    obtain ⟨a1, hBox, hSteps⟩ := Linker.bind_ok hSteps
    rw [applySteps] at hSteps
    obtain ⟨a2, hNum, hSteps⟩ := Linker.bind_ok hSteps
    rw [applySteps] at hSteps
    obtain ⟨a3, hBig, hRest⟩ := Linker.bind_ok hSteps
    obtain ⟨hC1, hI1⟩ := preNumericStep_keeps_decision hDec (by simp) hBox
    have hC2 := numericAvailable_rewrites_decision hDec (hI1 hImp0) hNum
    have hC3 := bigNumeric_rewrites_decision hDec hBig
    have hC4 := CodeSlots.of_track (natDecisionTargetCode_calls_helpers hDec)
      (steps_track postBigNumericSteps postBigNumericSteps_nonTail a3 p hRest)
    exact planCode_of_codeSlots r i lbl target block (((hC1.trans hC2).trans hC3).trans hC4)

private theorem applyPersistentPlan_keeps_extImport {xs : Array ResidentLinker.Step}
    {m out : Fir.Wasm.Module} {n : Name}
    (hSteps : ∀ p, applySteps false xs.toList (probeModule m) = .ok p → HasExtImport p n)
    (hM : HasExtImport m n)
    (ok : applyPersistentPlan xs m = .ok out) : HasExtImport out n := by
  have hPost : Post (fun out => HasExtImport out n) (applyPersistentPlan xs m) := by
    unfold applyPersistentPlan
    post
    all_goals first
      | exact hM
      | exact hasExtImport_of_runtime_filter (hSteps _ ‹_›)
  exact hPost out ok

/-- Pre-cache steps of `availableCommonSteps m`. -/
private def preCacheSteps (m : Fir.Wasm.Module) : Array ResidentLinker.Step :=
  (#[ResidentLinker.Step.getTag, .isShared, .getObjTagNatAvailable,
    .readProjections, .allocator, .closureProjections, .closureMatches,
    .constructors, .immediateNaturals, .partialApplications, .setters,
    .increments, .releases, .tagSetters]).filter fun step =>
      match step with
      | .getTag => m.runtimeOperations.contains .getTag
      | .isShared => m.runtimeOperations.contains .isShared
      | _ => true

private theorem preCacheSteps_subset (m : Fir.Wasm.Module) :
    ∀ s ∈ (preCacheSteps m).toList,
      s ∈ #[ResidentLinker.Step.getTag, .isShared, .getObjTagNatAvailable,
        .readProjections, .allocator, .closureProjections, .closureMatches,
        .constructors, .immediateNaturals, .partialApplications, .setters,
        .increments, .releases, .tagSetters, .scalarBoxesAvailable] := by
  intro s hs
  have h1 := (Array.mem_filter.mp (Array.mem_toList_iff.mp hs)).1
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at h1 ⊢
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem artifactFrontPolicy_steps_split (art : BinaryArtifact) (entries : Array Name) :
    (artifactFrontPolicy art entries).steps.toList =
      (preCacheSteps (BinaryNames.prepare art.source)).toList ++
        [.cacheSets] ++ batch2Steps.toList ++ [.directSelfTailCallsAvailable] := by
  simp only [artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy,
    ResidentLinker.availableCommonSteps, ResidentLinker.commonSteps,
    ResidentLinker.closedApplicationFamilySteps, preCacheSteps, batch2Steps, postBigNumericSteps,
    Array.toList_append, Array.toList_filter, List.toList_toArray, List.filter_cons, List.filter_nil,
    List.append_assoc, List.cons_append, List.nil_append]
  cases (BinaryNames.prepare art.source).runtimeOperations.contains .getTag <;>
    cases (BinaryNames.prepare art.source).runtimeOperations.contains .isShared <;> rfl

private theorem applyStepsPlanned_push_all {base : Nat} :
    ∀ (xs : List ResidentLinker.Step) (rest : List ResidentLinker.Step)
      (pending : Array ResidentLinker.Step) (m : Fir.Wasm.Module),
      (∀ s ∈ xs, isTailCallStep s = false ∧ requiresMaterializedBodies s = false) →
      applyStepsPlanned base (xs ++ rest) pending m =
        applyStepsPlanned base rest (pending ++ xs.toArray) m := by
  intro xs
  induction xs with
  | nil => intro rest pending m _; simp
  | cons s xs ih =>
    intro rest pending m hPlain
    have hs := hPlain s (by simp)
    rw [List.cons_append, applyStepsPlanned]
    simp only [hs.1, hs.2, Bool.false_eq_true, ↓reduceIte]
    rw [ih rest (pending.push s) m (fun t ht => hPlain t (by simp [ht]))]
    have hApp : pending.push s ++ xs.toArray = pending ++ (s :: xs).toArray := by
      apply Array.ext'
      simp
    rw [hApp]

/-- Decomposition of `applyStepsPlanned` for `artifactFrontPolicy` into its exact
four phases: Batch 1 (`preCacheSteps`), materialized `.cacheSets`, Batch 2 (`batch2Steps`),
and tail-call rewriting (`.directSelfTailCallsAvailable`). -/
private theorem artifactFrontPolicy_phases {art : BinaryArtifact} {entries : Array Name}
    {s x : Fir.Wasm.Module}
    (ok : applyStepsPlanned s.functions.size (artifactFrontPolicy art entries).steps.toList #[] s = .ok x) :
    ∃ a1 a2 a3,
      applyPersistentPlan (preCacheSteps (BinaryNames.prepare art.source)) s = .ok a1 ∧
      applyStep false .cacheSets a1 = .ok a2 ∧
      applyPersistentPlan batch2Steps a2 = .ok a3 ∧
      x = helperTailCalls s.functions.size a3 := by
  rw [artifactFrontPolicy_steps_split] at ok
  have hPrePlain : ∀ st ∈ (preCacheSteps (BinaryNames.prepare art.source)).toList,
      isTailCallStep st = false ∧ requiresMaterializedBodies st = false := by
    intro st hst
    have hMem := preCacheSteps_subset _ st hst
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hB2Plain : ∀ st ∈ batch2Steps.toList,
      isTailCallStep st = false ∧ requiresMaterializedBodies st = false := by
    intro st hst
    simp only [batch2Steps, postBigNumericSteps, Array.toList_append, List.toList_toArray,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  rw [List.append_assoc, List.append_assoc,
    applyStepsPlanned_push_all _ _ #[] s hPrePlain] at ok
  simp only [Array.empty_append, Array.toArray_toList, List.cons_append, List.nil_append] at ok
  rw [applyStepsPlanned] at ok
  simp only [isTailCallStep, requiresMaterializedBodies, Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨a1, h1, ok⟩ := Linker.bind_ok ok
  obtain ⟨a2, h2, ok⟩ := Linker.bind_ok ok
  rw [applyStepsPlanned_push_all _ _ #[] a2 hB2Plain] at ok
  simp only [Array.empty_append, Array.toArray_toList] at ok
  rw [applyStepsPlanned] at ok
  simp only [isTailCallStep, ↓reduceIte] at ok
  obtain ⟨a3, h3, ok⟩ := Linker.bind_ok ok
  rw [applyStepsPlanned] at ok
  unfold applyPersistentPlan at ok
  simp only [Array.isEmpty_empty, ↓reduceIte, Pure.pure, Except.pure] at ok
  cases ok
  exact ⟨a1, a2, a3, h1, h2, h3, rfl⟩

open private installCacheAwareRewind from Fir.Wasm.Emit.ResidentCache in
private theorem cacheSets_keeps_extImport {a1 a2 : Fir.Wasm.Module} {n : Name}
    (h2 : applyStep false .cacheSets a1 = .ok a2) (hImp : HasExtImport a1 n) :
    HasExtImport a2 n := by
  have hRewind : ∀ {m0 idx m1}, installCacheAwareRewind m0 idx = .ok m1 → m1.imports = m0.imports := by
    intro m0 idx m1 hR
    have hP : Post (fun m1 : Fir.Wasm.Module => m1.imports = m0.imports)
        (installCacheAwareRewind m0 idx) := by
      unfold installCacheAwareRewind
      post
      all_goals rfl
    exact hP m1 hR
  have hPost : Post (fun a2 => HasExtImport a2 n) (ResidentCache.internalizeCacheSets a1 false) := by
    unfold ResidentCache.internalizeCacheSets
    simp only [Bool.false_eq_true, ↓reduceIte]
    post
    all_goals first
      | exact hImp
      | exact hasExtImport_of_runtime_filter hImp
      | (have hEq := hRewind ‹_›; unfold HasExtImport; rw [hEq]; exact hasExtImport_of_runtime_filter hImp)
  unfold applyStep at h2
  exact hPost a2 (CompiledAbi.transform_ok h2)

/-- Every `Nat`/`Int` decision declaration `n` is mapped by `c` either to itself
(when unimported) or to `natDecisionTargetCode n`. -/
def NatDecisionCodeResolved (c : Code) : Prop :=
  ∀ n, IsNatDecisionDecl n →
    c (.declaration n) = [.call (.declaration n)] ∨
    c (.declaration n) = natDecisionTargetCode n

private theorem phases_core_caches_natDecision
    {src s a1 a2 a3 : Fir.Wasm.Module}
    (hI0 : AllocReady src ((preCacheSteps src).toList ++
        [.cacheSets] ++ batch2Steps.toList ++ [.directSelfTailCallsAvailable]) s ∧
      SlotsReady src ((preCacheSteps src).toList ++
        [.cacheSets] ++ batch2Steps.toList ++ [.directSelfTailCallsAvailable]) s)
    (hR0 : FrontierAt src ((preCacheSteps src).toList ++
        [.cacheSets] ++ batch2Steps.toList ++ [.directSelfTailCallsAvailable]) s)
    (h1 : applyPersistentPlan (preCacheSteps src) s = .ok a1)
    (h2 : applyStep false .cacheSets a1 = .ok a2)
    (h3 : applyPersistentPlan batch2Steps a2 = .ok a3) :
    let G := ((Guarded NonAllocatingRecycledMaker NonAllocatingOps).or
      (Guarded (AllocatingMaker src) AllocatingOps)).or (FloorSets src.cacheGlobalCount)
    let D := fun op => (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op
    ∃ c12 c,
      Stage G D s.functions.size s.functions (helperTailCalls s.functions.size a3).functions c ∧
      MarkerStage s.closureDescriptors s.functions (helperTailCalls s.functions.size a3).functions c ∧
      FrontierAt src [] (helperTailCalls s.functions.size a3) ∧
      NatDecisionCodeResolved c ∧
      (∀ f ∈ s.functions, Free f.name → ∃ g2 ∈ a2.functions, Linker.Kept c12 f g2) ∧
      (∀ n, IsNatDecisionDecl n → c12 (.declaration n) = [.call (.declaration n)]) ∧
      (∀ n, IsNatDecisionDecl n → HasExtImport s n → HasExtImport a2 n) := by
  intro G D
  let I := fun ss m => AllocReady src ss m ∧ SlotsReady src ss m
  have inv : PlanInvariant I := (allocReady_invariant src).and (slotsReady_invariant src)
  have runInv := frontierAt_run src
  have notCache : ∀ op, NonAllocatingOps op ∨ AllocatingOps op →
      ResidentCache.isCacheSet op = false := fun op h =>
    h.elim (nonAllocating_not_cacheSet op) (allocating_not_cache op)
  have coreKnown : ∀ st, st ≠ .cacheSets → KnownUnder I G D st := by
    intro st nc
    have hC := (KnownUnder.guarded (KnownRecycled.underReady nonAllocatingRecycled_knownRecycled src nc)).or
      (KnownUnder.guarded (allocating_known src st))
    exact (hC.weaken fun _ _ h => h.1).or (floorSets_known _ st nc).under
  have hPreNoCache : ∀ st ∈ preCacheSteps src, isTailCallStep st = false ∧ st ≠ .cacheSets := by
    intro st hst
    have hMem := preCacheSteps_subset src st (Array.mem_toList_iff.mpr hst)
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, nofun⟩
  have hB2NoCache : ∀ st ∈ batch2Steps, isTailCallStep st = false ∧ st ≠ .cacheSets := by
    intro st hst
    have hMem : st ∈ batch2Steps.toList := Array.mem_toList_iff.mpr hst
    simp only [batch2Steps, postBigNumericSteps, Array.toList_append,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, nofun⟩
  have hI0' : I ((preCacheSteps src).toList ++
      ([.cacheSets] ++ batch2Steps.toList ++ [.directSelfTailCallsAvailable])) s := by
    simpa [List.append_assoc] using hI0
  have hR0' : FrontierAt src ((preCacheSteps src).toList ++
      ([.cacheSets] ++ batch2Steps.toList ++ [.directSelfTailCallsAvailable])) s := by
    simpa [List.append_assoc] using hR0
  have hP1 : ∃ c1, Stage G D s.functions.size s.functions a1.functions c1 ∧
      MarkerStage s.closureDescriptors s.functions a1.functions c1 ∧
      (∀ n, IsNatDecisionDecl n → c1 (.declaration n) = [.call (.declaration n)]) ∧
      (∀ n, IsNatDecisionDecl n → HasExtImport s n → HasExtImport a1 n) := by
    rcases persistentPlan (preCacheSteps src) s a1 h1 with ⟨_, rfl⟩ | ⟨p1, plan1, r1⟩
    · exact ⟨keep, .refl _ _, .refl _ _, fun _ _ => rfl, fun _ _ h => h⟩
    · refine ⟨planCode plan1,
        plan_stage_of inv _ (fun st mem =>
          ⟨(hPreNoCache st mem).1, coreKnown st (hPreNoCache st mem).2 (hPreNoCache st mem).1⟩) hI0' r1 _,
        plan_marked (fun st mem => hPreNoCache st mem) r1 s.closureDescriptors,
        fun n hDec => ?_, fun n hDec hImp =>
          applyPersistentPlan_keeps_extImport
            (fun p1' hSt => (preCache_steps_keeps_decision hDec _ _ _ (preCacheSteps_subset src) hSt).2 hImp)
            hImp h1⟩
      · rcases r1.code (.declaration n) with same | ⟨i, lbl, target, block⟩
        · exact same
        · exact planCode_of_codeSlots r1 i lbl target block
            (preCache_steps_keeps_decision hDec _ _ _ (preCacheSteps_subset src) r1.steps).1
  obtain ⟨c1, st1, mk1, dec1, imp1⟩ := hP1
  have hI1 : I (.cacheSets :: (batch2Steps.toList ++ [.directSelfTailCallsAvailable])) a1 :=
    inv.plan (fun st mem => (hPreNoCache st mem).1) hI0' h1
  have hR1 : FrontierAt src (.cacheSets :: (batch2Steps.toList ++ [.directSelfTailCallsAvailable])) a1 :=
    runInv.plan (fun st mem => (hPreNoCache st mem).1) hR0' h1
  have hTab1 : a1.closureDescriptors = s.closureDescriptors :=
    congrArg Prod.snd (FirTalos.Binary.ClosureTables.persistent _ s a1 h1)
  have hOwn : CachesAt G D a1 := by
    rintro op (one | one) set k floor f floors index made
    · rw [notCache op one] at set; cases set
    · exact .inr (floorSets_own src a1 hI1.2 op one set k floor f floors index made)
  obtain ⟨c2, st2, dec2, mk2⟩ := cache_stage_marked hOwn h2 s.functions.size
  rw [hTab1] at mk2
  have imp2 : ∀ n, IsNatDecisionDecl n → HasExtImport a1 n → HasExtImport a2 n :=
    fun n _ hImp => cacheSets_keeps_extImport h2 hImp
  have hI2 : I (batch2Steps.toList ++ [.directSelfTailCallsAvailable]) a2 := inv.step rfl hI1 h2
  have hR2 : FrontierAt src (batch2Steps.toList ++ [.directSelfTailCallsAvailable]) a2 :=
    runInv.cache hR1 h2
  have hTab2 : a2.closureDescriptors = s.closureDescriptors :=
    (congrArg Prod.snd (FirTalos.Binary.ClosureTables.step _ a1 a2 h2)).trans hTab1
  have hP3 : ∃ c3, Stage G D s.functions.size a2.functions a3.functions c3 ∧
      MarkerStage s.closureDescriptors a2.functions a3.functions c3 ∧
      NatDecisionCodeResolved c3 := by
    rcases persistentPlan batch2Steps a2 a3 h3 with ⟨hEmp, _⟩ | ⟨p3, plan3, r3⟩
    · simp [batch2Steps] at hEmp
    · refine ⟨planCode plan3,
        plan_stage_of inv _ (fun st mem =>
          ⟨(hB2NoCache st mem).1, coreKnown st (hB2NoCache st mem).2 (hB2NoCache st mem).1⟩) hI2 r3 _,
        hTab2 ▸ plan_marked (fun st mem => hB2NoCache st mem) r3 a2.closureDescriptors,
        fun n hDec => batch2_planCode_decision r3 hDec⟩
  obtain ⟨c3, st3, mk3, dec3⟩ := hP3
  have hR3 : FrontierAt src [.directSelfTailCallsAvailable] a3 :=
    runInv.plan (fun st mem => (hB2NoCache st mem).1) hR2 h3
  have st4 : Stage G D s.functions.size a3.functions (helperTailCalls s.functions.size a3).functions keep :=
    tails_stage s.functions.size a3
  have mk4 := tails_marked s.functions.size a3 s.closureDescriptors
  have hR4 : FrontierAt src [] (helperTailCalls s.functions.size a3) :=
    runInv.tails s.functions.size rfl hR3
  have st12 : Stage G D s.functions.size s.functions a2.functions (andThen c1 c2) := st1.trans st2
  have dec12 : ∀ n, IsNatDecisionDecl n → andThen c1 c2 (.declaration n) = [.call (.declaration n)] := by
    intro n hDec
    simp only [andThen, dec1 n hDec, Linker.subst_single, substOne, dec2 n]
  refine ⟨andThen c1 c2, andThen (andThen (andThen c1 c2) c3) keep,
    (st12.trans st3).trans st4, ((mk1.trans mk2).trans mk3).trans mk4, hR4, ?_,
    fun f mem free => by
      obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp mem
      obtain ⟨g2, atG2, k⟩ := st12.keeps i f (Array.getElem?_eq_some_iff.mp hi).1 hi free.1
      exact ⟨g2, Array.mem_of_getElem? atG2, k⟩,
    dec12,
    fun n hDec hImp => imp2 n hDec (imp1 n hDec hImp)⟩
  intro n hDec
  have h123 : andThen (andThen c1 c2) c3 (.declaration n) = c3 (.declaration n) := by
    change subst c3 (andThen c1 c2 (.declaration n)) = c3 (.declaration n)
    rw [dec12 n hDec]
    simp [Linker.subst, substOne]
  have hFin : andThen (andThen (andThen c1 c2) c3) keep (.declaration n) = c3 (.declaration n) := by
    change subst keep (andThen (andThen c1 c2) c3 (.declaration n)) = c3 (.declaration n)
    rw [h123, Linker.subst_keep]
  rw [hFin]
  exact dec3 n hDec

private theorem finalize_core_caches_natDecision
    {src s a3 l out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor} {c : Code}
    (stAll : Stage (((Guarded NonAllocatingRecycledMaker NonAllocatingOps).or
        (Guarded (AllocatingMaker src) AllocatingOps)).or (FloorSets src.cacheGlobalCount))
      (fun op => (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)
      s.functions.size s.functions (helperTailCalls s.functions.size a3).functions c)
    (mkAll : MarkerStage s.closureDescriptors s.functions
      (helperTailCalls s.functions.size a3).functions c)
    (hR4 : FrontierAt src [] (helperTailCalls s.functions.size a3))
    (tables : s.closureDescriptors = out.closureDescriptors)
    (validL : Fir.Wasm.validateModule l = .ok ())
    (ending : helperTailCalls s.functions.size a3 = l ∨
      ∃ exports, ResidentDeadCode.pruneToExports (helperTailCalls s.functions.size a3) exports false = .ok l)
    (last : ResidentPanicReport.reserveRange d (ResidentPanicReport.installBounds d l) = .ok out) :
    ∃ ρ : Nat → Nat,
      (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ h ∈ out.functions, h.name = f.name) → ∃ h ∈ out.functions, Placed c ρ f h)) ∧
      Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ ∧
      Resolved (AllocatingMaker src) AllocatingOps out c ρ ∧
      Resolved CacheSets IsCacheSet out c ρ ∧
      MarkerResolved out c ∧
      FloorLinked src out d c ρ ∧
      (∀ op, NonAllocatingOps op ∨ AllocatingOps op → Linker.Falls (c (.runtime op)) ∧ c (.runtime op) ≠ []) := by
  have notCache : ∀ op, NonAllocatingOps op ∨ AllocatingOps op →
      ResidentCache.isCacheSet op = false := fun op h =>
    h.elim (nonAllocating_not_cacheSet op) (allocating_not_cache op)
  obtain ⟨ρ, moves, places⟩ := last_places ending
  have shape := shape_moves stAll.keeps moves
  have back : ∀ {nm : Name}, Free nm → (∃ h ∈ out.functions, h.name = nm) →
      ∃ h ∈ l.functions, h.name = nm := by
    intro nm free ⟨h, memH, same⟩
    obtain ⟨k, memK, eq⟩ := reserveRange_names last memH
    rcases installBounds_names memK with bad | ⟨k', memK', eq'⟩
    · exact absurd ((same.symm.trans eq.symm).trans bad) free.2.1
    · exact ⟨k', memK', eq'.trans (eq.trans same)⟩
  have forth : ∀ {h : Fir.Wasm.Function}, Free h.name → h ∈ l.functions → h ∈ out.functions :=
    fun free mem => reserveRange_keeps last (installBounds_keeps _ _ mem free) free.1
  have image : ∀ {f : Fir.Wasm.Function}, Free f.name →
      Rooted (helperTailCalls s.functions.size a3).functions f →
      (∃ h ∈ out.functions, h.name = f.name) →
      ∃ h ∈ out.functions, Moved ρ f h := by
    intro f free rooted there
    obtain ⟨h, mem, same⟩ := rooted.here
    obtain ⟨k, memK, eq⟩ := back free there
    have at_ := moves h mem ⟨k, memK, eq.trans same.name.symm⟩
    exact ⟨_, forth (by show Free h.name; rw [same.name]; exact free) at_,
      same.name, same.params, same.results, same.locals, by dsimp only; rw [same.body]⟩
  have allRes : Resolved
      (((Guarded NonAllocatingRecycledMaker NonAllocatingOps).or
        (Guarded (AllocatingMaker src) AllocatingOps)).or
        (FloorSets src.cacheGlobalCount))
      (fun op => (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op) out c ρ := by
    intro op inside
    rcases stAll.code op inside with same | ⟨f, made, rooted, calls⟩
    · exact .inl same
    · refine .inr ⟨f, made, calls, image ?_ rooted⟩
      rcases made with (⟨non, m1⟩ | ⟨_, m2⟩) | m3
      · exact nonAllocatingRecycled_free _ _ _ non m1
      · exact (allocating_core m2).free
      · exact cacheSets_free m3.cacheSets
  have nonRes : Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ := by
    refine allRes.pick (fun _ h => .inl (.inl h)) ?_
    rintro op p' f b ((⟨_, made⟩ | ⟨a, _⟩) | ⟨_, _, _, _, rfl, _⟩)
    · exact made
    · exact (alloc_disjoint a b).elim
    · cases notCache _ (.inl b)
  have allocRes : Resolved (AllocatingMaker src) AllocatingOps out c ρ := by
    refine allRes.pick (fun _ h => .inl (.inr h)) ?_
    rintro op p' f a ((⟨b, _⟩ | ⟨_, made⟩) | ⟨_, _, _, _, rfl, _⟩)
    · exact (alloc_disjoint a b).elim
    · exact made
    · cases notCache _ (.inr a)
  have floorRes : Resolved (FloorSets src.cacheGlobalCount) IsCacheSet out c ρ := by
    refine allRes.pick (fun _ => .inr) ?_
    rintro _ p' f ⟨_, _, rfl⟩ ((⟨b, _⟩ | ⟨a, _⟩) | made)
    · cases notCache _ (.inl b)
    · cases notCache _ (.inr a)
    · exact made
  have markerRes : MarkerResolved out c := by
    intro op object
    rcases mkAll.code op object with same | ⟨f, made, carried⟩
    · exact .inl same
    · refine .inr fun there => ?_
      obtain ⟨h, mem, ship⟩ := carried.here
      have name : h.name = markPersistentName := ship.name.trans (marker_name made)
      obtain ⟨k, memK, eq⟩ := back marker_free there
      have at_ := moves h mem ⟨k, memK, eq.trans name.symm⟩
      rw [ship.still (marker_still made) ρ] at at_
      exact ⟨f, h, by rw [← tables]; exact made, forth (by rw [name]; exact marker_free) at_, ship⟩
  have ends : Ends (helperTailCalls s.functions.size a3) out d ρ :=
    ⟨l, last, validL, moves, places⟩
  refine ⟨ρ, fun f mem free => ⟨(shape f mem free.1).1, fun there => ?_⟩,
    nonRes, allocRes, floorRes.pick (fun _ h => h) (fun _ _ _ _ made => made.cacheSets),
    markerRes, ⟨floorRes, helperTailCalls s.functions.size a3, hR4, ends⟩,
    fun _ h => h.elim (nonAllocatingRecycled_falls nonRes) (allocating_falls allocRes)⟩
  obtain ⟨h, at_, placed⟩ := (shape f mem free.1).2 (back free there)
  exact ⟨h, forth (placed.name ▸ free) at_, placed⟩

private theorem link_core_caches_natDecision
    {config : ResidentPanicReport.Config} {src out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {policy : ResidentLinker.Policy}
    (plain : policy.validateEachStep = false)
    (hSteps : policy.steps.toList = (preCacheSteps src).toList ++
      [.cacheSets] ++ batch2Steps.toList ++ [.directSelfTailCallsAvailable])
    (order : AllocatorOrder policy) (ahead : FrontierOrder policy)
    (start : ∀ p s, ResidentPanicReport.installFunctions config src = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      s.initializers = src.initializers ∧ s.globals = #[])
    (link : ResidentPanicReport.link config policy src = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config src = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat),
        (∀ f ∈ s.functions, Free f.name →
          c (.declaration f.name) = [.call (.declaration f.name)] ∧
          ((∃ h ∈ out.functions, h.name = f.name) → ∃ h ∈ out.functions, Placed c ρ f h)) ∧
        Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ ∧
        Resolved (AllocatingMaker src) AllocatingOps out c ρ ∧
        Resolved CacheSets IsCacheSet out c ρ ∧
        MarkerResolved out c ∧
        FloorLinked src out d c ρ ∧
        (∀ op, NonAllocatingOps op ∨ AllocatingOps op → Linker.Falls (c (.runtime op)) ∧ c (.runtime op) ≠ []) ∧
        NatDecisionCodeResolved c ∧
        ∃ a1 a2 a3 c12,
          applyPersistentPlan (preCacheSteps src) s = .ok a1 ∧
          applyStep false .cacheSets a1 = .ok a2 ∧
          applyPersistentPlan batch2Steps a2 = .ok a3 ∧
          (∀ f ∈ s.functions, Free f.name → ∃ g2 ∈ a2.functions, Linker.Kept c12 f g2) ∧
          (∀ n, IsNatDecisionDecl n → c12 (.declaration n) = [.call (.declaration n)]) ∧
          (∀ n, IsNatDecisionDecl n → HasExtImport s n → HasExtImport a2 n) := by
  have whole := FirTalos.Binary.ClosureTables.link plain link
  unfold ResidentPanicReport.link at link
  obtain ⟨⟨p, d'⟩, install, link⟩ := Linker.bind_ok link
  dsimp only at link
  obtain ⟨l, linked, link⟩ := Linker.bind_ok link
  obtain ⟨r, last, link⟩ := Linker.bind_ok link
  cases link
  let fpol : ResidentLinker.Policy :=
    { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) }
  have plainF : fpol.validateEachStep = false := plain
  have linked' : ResidentLinker.linkModule fpol p = .ok l := CompiledAbi.mapError_ok linked
  obtain ⟨s, x, front, steps, ending⟩ := linkModule_runs plainF linked'
  have hStartRest := start p s install front
  have hFpolSteps : fpol.steps.toList = (preCacheSteps src).toList ++
      [.cacheSets] ++ batch2Steps.toList ++ [.directSelfTailCallsAvailable] := hSteps
  have hPhases : ∃ a1 a2 a3,
      applyPersistentPlan (preCacheSteps src) s = .ok a1 ∧
      applyStep false .cacheSets a1 = .ok a2 ∧
      applyPersistentPlan batch2Steps a2 = .ok a3 ∧
      x = helperTailCalls s.functions.size a3 := by
    have hPrePlain : ∀ st ∈ preCacheSteps src, isTailCallStep st = false ∧ requiresMaterializedBodies st = false := by
      intro st hst
      have hMem := preCacheSteps_subset src st (Array.mem_toList_iff.mpr hst)
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    have hB2Plain : ∀ st ∈ batch2Steps, isTailCallStep st = false ∧ requiresMaterializedBodies st = false := by
      intro st hst
      have hMem : st ∈ batch2Steps.toList := Array.mem_toList_iff.mpr hst
      simp only [batch2Steps, postBigNumericSteps, Array.toList_append,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    have ok := steps
    rw [hFpolSteps, List.append_assoc, List.append_assoc] at ok
    rw [applyStepsPlanned_push_all _ _ #[] s (fun st hst => hPrePlain st (Array.mem_toList_iff.mp hst))] at ok
    simp only [Array.empty_append, Array.toArray_toList] at ok
    rw [List.cons_append, applyStepsPlanned] at ok
    simp only [isTailCallStep, requiresMaterializedBodies, Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨a1, h1, ok⟩ := Linker.bind_ok ok
    obtain ⟨a2, h2, ok⟩ := Linker.bind_ok ok
    rw [List.nil_append] at ok
    rw [applyStepsPlanned_push_all _ _ #[] a2 (fun st hst => hB2Plain st (Array.mem_toList_iff.mp hst))] at ok
    simp only [Array.empty_append, Array.toArray_toList] at ok
    rw [applyStepsPlanned] at ok
    simp only [isTailCallStep, ↓reduceIte] at ok
    obtain ⟨a3, h3, ok⟩ := Linker.bind_ok ok
    rw [applyStepsPlanned] at ok
    unfold applyPersistentPlan at ok
    simp only [Array.isEmpty_empty, ↓reduceIte, Pure.pure, Except.pure] at ok
    cases ok
    exact ⟨a1, a2, a3, h1, h2, h3, rfl⟩
  obtain ⟨a1, a2, a3, h1, h2, h3, rfl⟩ := hPhases
  have hI0 : AllocReady src policy.steps.toList s ∧ SlotsReady src policy.steps.toList s :=
    ⟨allocReady_start order.before install front,
      hStartRest.1, .inr ⟨hStartRest.2, ahead.ahead⟩⟩
  have hR0 : FrontierAt src policy.steps.toList s :=
    ⟨hStartRest.1, .inr ⟨hStartRest.2, ahead.ahead⟩⟩
  rw [hSteps] at hI0 hR0
  obtain ⟨c12, c, stAll, mkAll, hR4, decAll, hKept12, dec12, imp12⟩ :=
    phases_core_caches_natDecision hI0 hR0 h1 h2 h3
  have tables : s.closureDescriptors = out.closureDescriptors := by
    have one := FirTalos.Binary.ClosureTables.plannedSteps _ _ #[] s _ steps
    have two : FirTalos.Binary.ClosureTables.tables l =
        FirTalos.Binary.ClosureTables.tables (helperTailCalls s.functions.size a3) := by
      rcases ending with rfl | ⟨exports, pruned⟩
      · rfl
      · exact FirTalos.Binary.ClosureTables.prune pruned
    have three := FirTalos.Binary.ClosureTables.linkModule plainF linked'
    have four := FirTalos.Binary.ClosureTables.installFunctions install
    exact congrArg Prod.snd ((one.symm.trans two.symm).trans ((three.trans four).trans whole.symm))
  obtain ⟨ρ, shape, nonRes, allocRes, cachesRes, markerRes, floorRes, fallsRes⟩ :=
    finalize_core_caches_natDecision stAll mkAll hR4 tables
      (Linker.linkModule_valid plainF linked') ending last
  exact ⟨p, s, install, front, c, ρ, shape, nonRes, allocRes, cachesRes, markerRes, floorRes,
    fallsRes, decAll, a1, a2, a3, c12, h1, h2, h3, hKept12, dec12, imp12⟩

/-- **Joint core + cache + `Nat`/`Int` decision linker placement (`compiled_core_caches_natDecision`):**
Produces ONE `(p, s, d, c, ρ, g)` satisfying `CoreCachePlaced entries art p s d c ρ g` AND
`NatDecisionCodeResolved c`, together with the Batch-2 intermediate module `a2` (needed for
`NatDecisionCallersClean`). -/
theorem compiled_core_caches_natDecision {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} (success : compileBinaryArtifact program entries = .ok art) :
    ∃ p s d, ∃ (c : Code) (ρ : Nat → Nat) (g : Nat),
      CoreCachePlaced entries art p s d c ρ g ∧
      NatDecisionCodeResolved c ∧
      ∃ a1 a2 a3 c12,
        applyPersistentPlan (preCacheSteps (BinaryNames.prepare art.source)) s = .ok a1 ∧
        applyStep false .cacheSets a1 = .ok a2 ∧
        applyPersistentPlan batch2Steps a2 = .ok a3 ∧
        (∀ f ∈ s.functions, Free f.name → ∃ g2 ∈ a2.functions, Linker.Kept c12 f g2) ∧
        (∀ n, IsNatDecisionDecl n → c12 (.declaration n) = [.call (.declaration n)]) ∧
        (∀ n, IsNatDecisionDecl n → HasExtImport s n → HasExtImport a2 n) := by
  obtain ⟨d, link⟩ := Linker.compiled_link success
  obtain ⟨g, heap⟩ := Linker.compiled_heapStart success
  have storage := (lowerWithTailCalls_empty_storage
    (Fir.Compiler.Contract.compileBinaryArtifact_source success)).2.1
  have empty : (BinaryNames.prepare art.source).globals = #[] :=
    (FirTalos.Binary.BinaryPureBridge.prepare_preserves_metadata art.source).2.1.trans storage
  have hPolSteps : (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      (preCacheSteps (BinaryNames.prepare art.source)).toList ++
      [.cacheSets] ++ batch2Steps.toList ++ [.directSelfTailCallsAvailable] :=
    artifactFrontPolicy_steps_split art entries
  obtain ⟨p, s, install, front, c, ρ, shape, nonRes, allocRes, cachesRes, markerRes, floorRes,
      fallsRes, decAll, a1, a2, a3, c12, h1, h2, h3, hKept12, dec12, imp12⟩ :=
    link_core_caches_natDecision rfl hPolSteps
      (closed_before_allocator _ _) (closed_frontier_ahead _ _)
      (fun p s first front => ⟨(front_rest front).1.trans (install_rest first).1,
        (front_rest front).2.trans ((install_rest first).2.trans empty)⟩) link
  exact ⟨p, s, d, c, ρ, g,
    ⟨install, front, shape, nonRes, allocRes, cachesRes, markerRes, floorRes, heap, fallsRes⟩,
    decAll, a1, a2, a3, c12, h1, h2, h3, hKept12, dec12, imp12⟩

/-! ### Scratch-local disjointness for inline `Nat.decEq/Lt/Le` callers -/

/-- The three scratch locals reserved by `ResidentBigNumeric.callSiteRewrites` for
inline `Nat.decEq/Lt/Le` are absent from `f.params` and `f.locals`. -/
def NatDecisionLocalsDisjoint (f : Fir.Wasm.Function) : Prop :=
  (∀ e ∈ f.params, e.1 ≠ inlineDecisionLeftLocal ∧
    e.1 ≠ inlineDecisionRightLocal ∧ e.1 ≠ inlineDecisionResultLocal) ∧
  (∀ e ∈ f.locals, e.1 ≠ inlineDecisionLeftLocal ∧
    e.1 ≠ inlineDecisionRightLocal ∧ e.1 ≠ inlineDecisionResultLocal)

/-- Every caller of an imported `Nat.decEq`, `Nat.decLt`, or `Nat.decLe` in `m`
keeps the three inline scratch locals disjoint from its original params and locals. -/
def NatDecisionCallersClean (m : Fir.Wasm.Module) : Prop :=
  ∀ f ∈ m.functions, ∀ kind : DecisionKind,
    m.imports.any (·.declaration? == some (natDecisionDecl kind)) = true →
    .declaration (natDecisionDecl kind) ∈ Linker.targets f.body →
    NatDecisionLocalsDisjoint f

private theorem kept_natDecision_disjoint {c : Code} {f g : Fir.Wasm.Function}
    (k : Linker.Kept c f g) (clean : NatDecisionLocalsDisjoint g) :
    NatDecisionLocalsDisjoint f := by
  obtain ⟨extra, eq⟩ := k.locals
  refine ⟨by rw [← k.params]; exact clean.1, ?_⟩
  intro e mem
  have slot : (e.1, e.2.valueType) ∈ Linker.slots g.locals := by
    rw [eq]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨e, Array.mem_toList_iff.mpr mem, rfl⟩)
  obtain ⟨v, atV, same⟩ := List.mem_map.mp slot
  have idEq : v.1 = e.1 := (Prod.mk.inj same).1
  rw [← idEq]
  exact clean.2 _ (Array.mem_toList_iff.mp atV)

private theorem targets_append (a b : List Fir.Wasm.Instruction) :
    Linker.targets (a ++ b) = Linker.targets a ++ Linker.targets b := by
  induction a with
  | nil => simp [Linker.targets]
  | cons i is ih => simp [Linker.targets, ih, List.append_assoc]

private theorem target_in_subst {c : Code} {t : Fir.Wasm.CallTarget}
    (hFix : c t = [.call t]) :
    ∀ p : List Fir.Wasm.Instruction, t ∈ Linker.targets p → t ∈ Linker.targets (subst c p) := by
  intro p
  induction hSz : sizeOf p using Nat.strongRecOn generalizing p with
  | _ sz ih =>
    subst hSz
    cases p with
    | nil => intro h; simp [Linker.targets] at h
    | cons i is =>
      intro h
      rw [Linker.targets, List.mem_append] at h
      simp only [Linker.subst, List.flatMap_cons, targets_append, List.mem_append]
      rcases h with hOne | hRest
      · left
        cases i with
        | call u =>
          rw [Linker.targetsOne, List.mem_singleton] at hOne
          subst u
          rw [Linker.substOne, hFix]
          simp [Linker.targets, Linker.targetsOne]
        | block l b =>
          rw [Linker.targetsOne] at hOne
          rw [Linker.substOne, Linker.targets, Linker.targetsOne, Linker.targets, List.append_nil]
          exact ih (sizeOf b) (by simp +arith) b rfl hOne
        | loop l b =>
          rw [Linker.targetsOne] at hOne
          rw [Linker.substOne, Linker.targets, Linker.targetsOne, Linker.targets, List.append_nil]
          exact ih (sizeOf b) (by simp +arith) b rfl hOne
        | ifElse a b =>
          rw [Linker.targetsOne, List.mem_append] at hOne
          rw [Linker.substOne, Linker.targets, Linker.targetsOne, Linker.targets, List.append_nil, List.mem_append]
          rcases hOne with hA | hB
          · exact .inl (ih (sizeOf a) (by simp +arith) a rfl hA)
          · exact .inr (ih (sizeOf b) (by simp +arith) b rfl hB)
        | _ => simp [Linker.targetsOne] at hOne
      · right
        exact ih (sizeOf is) (by simp +arith) is rfl hRest

private theorem any_instructionCalls_of_mem_targets (t : Fir.Wasm.CallTarget) :
    ∀ p : List Fir.Wasm.Instruction, t ∈ Linker.targets p → p.any (instructionCalls t) = true := by
  intro p
  induction hSz : sizeOf p using Nat.strongRecOn generalizing p with
  | _ sz ih =>
    subst hSz
    cases p with
    | nil => intro h; simp [Linker.targets] at h
    | cons i is =>
      intro h
      rw [Linker.targets, List.mem_append] at h
      rw [List.any_cons, Bool.or_eq_true]
      rcases h with hOne | hRest
      · left
        cases i with
        | call u =>
          rw [Linker.targetsOne, List.mem_singleton] at hOne
          subst u; simp [instructionCalls]
        | block l b | loop l b =>
          rw [Linker.targetsOne] at hOne
          rw [instructionCalls]
          exact ih (sizeOf b) (by simp +arith) b rfl hOne
        | ifElse a b =>
          rw [Linker.targetsOne, List.mem_append] at hOne
          rw [instructionCalls, Bool.or_eq_true]
          rcases hOne with hA | hB
          · exact .inl (ih (sizeOf a) (by simp +arith) a rfl hA)
          · exact .inr (ih (sizeOf b) (by simp +arith) b rfl hB)
        | _ => simp [Linker.targetsOne] at hOne
      · exact .inr (ih (sizeOf is) (by simp +arith) is rfl hRest)

/-- General local-disjointness extraction from `ResidentCallSite.reserveLocals`:
for ANY rewrite `rw ∈ rs`, if `reserveLocals rs f = .ok g` and `f.body` calls `rw.target`,
then every scratch local `(v, _)` in `rw.locals` is absent from `f.params` and `f.locals`. -/
private theorem reserveLocals_disjoint_of_mem {rs : Array ResidentCallSite.Rewrite}
    {f g : Fir.Wasm.Function} (hRes : ResidentCallSite.reserveLocals rs f = .ok g)
    {rw : ResidentCallSite.Rewrite} (hMem : rw ∈ rs)
    (hCalls : f.body.any (instructionCalls rw.target) = true) :
    ∀ req ∈ rw.locals,
      (∀ e ∈ f.params, e.1 ≠ req.1) ∧ (∀ e ∈ f.locals, e.1 ≠ req.1) := by
  unfold ResidentCallSite.reserveLocals at hRes
  obtain ⟨_, hFor, _⟩ := Linker.bind_ok hRes
  rw [← Array.forIn_toList] at hFor
  have hNotIn : ∀ (xs : Array (FVarId × AbiKind)) (v : FVarId),
      ¬(xs.any (·.1 == v) = true) → ∀ e ∈ xs, e.1 ≠ v := by
    intro xs v hA e he hEq
    exact hA (Array.any_eq_true'.mpr ⟨e, he, by
      rw [hEq]; cases v with | mk nm => exact beq_self_eq_true nm⟩)
  have hInner : ∀ (reqs : List (FVarId × AbiKind)) (acc out : Array (FVarId × AbiKind)),
      ForIn.forIn (m := Except ResidentCallSite.Error) reqs acc
        (fun requirement required => do
          if f.params.any (·.1 == requirement.1) || f.locals.any (·.1 == requirement.1) then
            throw (ResidentCallSite.Error.reservedLocal f.name requirement.1)
          if let some previous := required.find? (·.1 == requirement.1) then
            unless previous.2 == requirement.2 do
              throw (ResidentCallSite.Error.conflictingRequirement requirement.1)
            pure (ForInStep.yield required)
          else
            pure (ForInStep.yield (required.push requirement))) = .ok out →
      ∀ req ∈ reqs, (∀ e ∈ f.params, e.1 ≠ req.1) ∧ (∀ e ∈ f.locals, e.1 ≠ req.1) := by
    intro reqs
    induction reqs with
    | nil => intro _ _ _ req h; cases h
    | cons r0 rs0 ih =>
      intro acc out hF req hIn
      rw [List.forIn_cons] at hF
      by_cases hBad : (f.params.any (·.1 == r0.1) || f.locals.any (·.1 == r0.1)) = true
      · simp [hBad, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hF
      · rcases List.mem_cons.mp hIn with rfl | hTail
        · rw [Bool.or_eq_true, not_or] at hBad
          exact ⟨hNotIn _ _ hBad.1, hNotIn _ _ hBad.2⟩
        · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hF
          cases hFind : acc.find? (·.1 == r0.1) with
          | none =>
            simp only [hFind, Bind.bind, Except.bind, Pure.pure, Except.pure] at hF
            exact ih _ out hF req hTail
          | some prev =>
            simp only [hFind] at hF
            by_cases hEq : (prev.2 == r0.2) = true
            · simp only [hEq, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at hF
              exact ih acc out hF req hTail
            · simp [hEq, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hF
  have hOuter : ∀ (rws : List ResidentCallSite.Rewrite) (acc out : Array (FVarId × AbiKind)),
      ForIn.forIn (m := Except ResidentCallSite.Error) rws acc
        (fun rewrite required => do
          if f.body.any (instructionCalls rewrite.target) then
            let required ← ForIn.forIn rewrite.locals required fun requirement required => do
              if f.params.any (·.1 == requirement.1) || f.locals.any (·.1 == requirement.1) then
                throw (ResidentCallSite.Error.reservedLocal f.name requirement.1)
              if let some previous := required.find? (·.1 == requirement.1) then
                unless previous.2 == requirement.2 do
                  throw (ResidentCallSite.Error.conflictingRequirement requirement.1)
                pure (ForInStep.yield required)
              else
                pure (ForInStep.yield (required.push requirement))
            pure (ForInStep.yield required)
          else pure (ForInStep.yield required)) = .ok out →
      rw ∈ rws →
      ∀ req ∈ rw.locals, (∀ e ∈ f.params, e.1 ≠ req.1) ∧ (∀ e ∈ f.locals, e.1 ≠ req.1) := by
    intro rws
    induction rws with
    | nil => intro _ _ _ h; cases h
    | cons rw0 rws0 ih =>
      intro acc out hF hIn
      rw [List.forIn_cons] at hF
      rcases List.mem_cons.mp hIn with rfl | hTail
      · simp only [hCalls, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at hF
        split at hF
        · cases hF
        · rename_i step hStep
          split at hStep
          · cases hStep
          · rename_i mid hInOk
            rw [← Array.forIn_toList] at hInOk
            intro req hReq
            exact hInner rw.locals.toList acc mid hInOk req (Array.mem_toList_iff.mpr hReq)
      · by_cases hC0 : f.body.any (instructionCalls rw0.target) = true
        · simp only [hC0, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at hF
          split at hF
          · cases hF
          · rename_i step hStep
            split at hStep
            · cases hStep
            · rename_i mid hInOk
              cases hStep
              exact ih mid out hF hTail
        · simp only [hC0, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at hF
          exact ih acc out hF hTail
  exact hOuter rs.toList #[] _ hFor (Array.mem_toList_iff.mpr hMem)

open private validateOutput from Fir.Wasm.Emit.ResidentPanicReport in
private theorem hasExtImport_of_install {cfg : ResidentPanicReport.Config}
    {m p : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor} {n : Name}
    (hNePanic : n ≠ ResidentPanicReport.panicFunction.name)
    (install : ResidentPanicReport.installFunctions cfg m = .ok (p, d))
    (h : HasExtImport m n) : HasExtImport p n := by
  have hPanic : ∀ m0 m1, installPanic m0 = .ok m1 → HasExtImport m0 n → HasExtImport m1 n := by
    intro m0 m1 hP hI
    unfold installPanic at hP
    cases hF : m0.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) with
    | none => simp only [hF, Pure.pure, Except.pure] at hP; cases hP; exact hI
    | some imp =>
      simp only [hF] at hP
      by_cases hSig : (imp.signature == {
          params := ResidentPanicReport.panicFunction.params.map (·.2),
          results := ResidentPanicReport.panicFunction.results }) = true
      · simp only [hSig, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at hP; cases hP
        obtain ⟨im, hMem, hDecl⟩ := Array.any_eq_true'.mp hI
        have hDeclEq : im.declaration? = some n := beq_iff_eq.mp hDecl
        have hOpNone : im.operation?.isNone = true := by
          cases hK : im.key with
          | runtime op => simp [Fir.Wasm.Import.declaration?, hK] at hDeclEq
          | external nm => simp [Fir.Wasm.Import.operation?, hK]
        exact Array.any_eq_true'.mpr ⟨im,
          Array.mem_append_right _ (Array.mem_filter.mpr ⟨hMem, by simp [hOpNone, hDeclEq, hNePanic]⟩),
          hDecl⟩
      · simp [hSig, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hP
  have hValOut : ∀ m0 m1, validateOutput m0 = .ok m1 → m1 = m0 := by
    intro m0 m1 hV
    unfold validateOutput at hV
    cases hW : Fir.Wasm.validateModule m0 with
    | error e => simp [hW, Except.mapError, Except.map] at hV
    | ok u => simp [hW, Except.mapError, Except.map] at hV; exact hV.symm
  have hPost : Post (fun res : Fir.Wasm.Module × ResidentPanicReport.Descriptor => HasExtImport res.1 n)
      (ResidentPanicReport.installFunctions cfg m) := by
    unfold ResidentPanicReport.installFunctions
    post
    all_goals
      rename_i m1 hIns _ hVal
      rw [hValOut _ _ hVal]
      exact hPanic m m1 hIns h
  exact hPost (p, d) install

private theorem hasExtImport_of_front {policy : ResidentLinker.Policy}
    {p s : Fir.Wasm.Module} {n : Name} (front : Front policy p s) (h : HasExtImport p n) :
    HasExtImport s n := by
  obtain ⟨routed, hRoute, hTail, _⟩ := front
  have hImpR : HasExtImport routed n := by
    cases hPub : policy.publicExports with
    | none => rw [hPub] at hRoute; rw [hRoute]; exact h
    | some exps =>
      rw [hPub] at hRoute
      dsimp only at hRoute
      have hOne : ∀ m0 nm, Post (fun m1 : Fir.Wasm.Module => m1.imports = m0.imports) (routeOne m0 nm) := by
        intro m0 nm
        unfold routeOne
        post
      have hFold : ∀ (xs : List Name) (m0 m1 : Fir.Wasm.Module),
          xs.foldlM routeOne m0 = .ok m1 → m1.imports = m0.imports := by
        intro xs
        induction xs with
        | nil => intro m0 m1 hF; cases hF; rfl
        | cons x xs ih =>
          intro m0 m1 hF
          rw [List.foldlM_cons] at hF
          obtain ⟨mid, hM, hR⟩ := Linker.bind_ok hF
          exact (ih mid m1 hR).trans (hOne m0 x mid hM)
      unfold CachedExport.route at hRoute
      rw [← Array.foldlM_toList] at hRoute
      have hEq := hFold exps.toList p routed hRoute
      unfold HasExtImport; rw [hEq]; exact h
  have hImpMid : HasExtImport (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (Linker.typed policy routed)
      else Linker.typed policy routed) n := by
    have hTyped : (Linker.typed policy routed).imports = routed.imports := by
      unfold Linker.typed; rfl
    split
    · unfold ResidentRelease.specializeCheckedDecrements
      exact hasExtImport_of_runtime_filter (by unfold HasExtImport; rw [hTyped]; exact hImpR)
    · unfold HasExtImport; rw [hTyped]; exact hImpR
  generalize hMidEq : (if policy.steps.contains ResidentLinker.Step.releases then
      ResidentRelease.specializeCheckedDecrements (Linker.typed policy routed)
      else Linker.typed policy routed) = mMid at hImpMid hTail
  unfold sourceTailCalls at hTail
  split at hTail
  · obtain ⟨res, hE, hTail⟩ := Linker.bind_ok hTail
    have hE' := CompiledAbi.mapError_ok hE
    unfold TailCall.eliminateDirectSelfCalls at hE'
    simp only [Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at hE'
    cases hE'
    split at hTail
    · simp [throw, throwThe, MonadExceptOf.throw] at hTail
    · simp only [Pure.pure, Except.pure] at hTail
      cases hTail
      simpa [HasExtImport] using hImpMid
  · simp only [Pure.pure, Except.pure] at hTail; cases hTail; exact hImpMid

/-- `NatDecisionCallersClean R` holds on the routed module `R` for any compiled binary
whose external declarations are hierarchical (`¬Flat`). -/
theorem natDecisionCallersClean_of_routed {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {R : Fir.Wasm.Module} {Ext : Name → Prop}
    {p s a2 a3 : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor} {c12 : Code}
    (ok : compileBinaryArtifact program entries = .ok art)
    (ops : WarmFamilies Ext art.source)
    (hier : ∀ n ∈ Renaming.externals art.source, ¬ ExternalNames.Flat n)
    (fresh : ∀ n, Ext n → ∀ f ∈ art.source.functions,
      n ≠ BinaryNames.reference art.source f.name)
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map Fir.Wasm.Symbol.binaryName) = .ok R)
    (hImportsR : R.imports = (BinaryNames.prepare art.source).imports)
    (unchanged : WarmUnchanged art entries)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare art.source) = .ok (p, d))
    (front : Front (artifactFrontPolicy art entries) p s)
    (hB2 : applyPersistentPlan batch2Steps a2 = .ok a3)
    (hKept12 : ∀ f ∈ s.functions, Free f.name → ∃ g2 ∈ a2.functions, Linker.Kept c12 f g2)
    (hDec12 : ∀ n, IsNatDecisionDecl n → c12 (.declaration n) = [.call (.declaration n)])
    (hImp12 : ∀ n, IsNatDecisionDecl n → HasExtImport s n → HasExtImport a2 n) :
    NatDecisionCallersClean R := by
  obtain ⟨m, low, valid, _⟩ := Renaming.compiled_separate ok
  cases Except.ok.inj ((compileBinaryArtifact_source ok).symm.trans low)
  have rows := FirTalos.Routed.prepared_rows routed
  have through := routed_kept ok ops hier fresh routed unchanged install front
  intro f mem kind hImpR calls
  obtain ⟨g, atG, kFG⟩ := through f mem
  have hFreeG : Free g.name := by rw [kFG.name]; exact rows.free f mem
  obtain ⟨g2, atG2, kGG2⟩ := hKept12 g atG hFreeG
  have hCallsG : .declaration (natDecisionDecl kind) ∈ Linker.targets g.body := by
    rw [kFG.body, Linker.subst_keep]; exact calls
  have hCallsG2 : .declaration (natDecisionDecl kind) ∈ Linker.targets g2.body := by
    rw [kGG2.body]
    exact target_in_subst (hDec12 (natDecisionDecl kind) (.inl ⟨kind, rfl⟩)) g.body hCallsG
  have hImpPrep : HasExtImport (BinaryNames.prepare art.source) (natDecisionDecl kind) := by
    unfold HasExtImport; rwa [← hImportsR]
  -- Extract reservation from `hB2`
  rcases persistentPlan batch2Steps a2 a3 hB2 with ⟨hEmp, _⟩ | ⟨_, _, rB2⟩
  · simp [batch2Steps] at hEmp
  obtain ⟨_, mapped, _⟩ := rB2.functions
  obtain ⟨idx, atIdx⟩ := Array.mem_iff_getElem?.mp atG2
  obtain ⟨_, _, rewritten⟩ :=
    list_mapM_getElem? (CompiledAbi.mapM_at mapped) (index := idx) (x := g2) (by simpa using atIdx)
  unfold rewriteFunctionBatch at rewritten
  obtain ⟨g3, reserved, _⟩ := Linker.bind_ok rewritten
  rw [rB2.sites] at reserved
  have hRwMem : natDecisionCallSiteRewriteFor (natDecisionDecl kind)
      (natDecisionFunction kind).name (natDecisionCmp kind) ∈
      availableCallSiteRewrites batch2Steps a2 := by
    unfold availableCallSiteRewrites
    refine Array.mem_filter.mpr ⟨?_, ?_⟩
    · refine Array.mem_flatMap.mpr ⟨.bigNumeric, by simp [batch2Steps], ?_⟩
      cases kind <;> simp [callSiteRewritesForStep, callSitePolicyForStep,
        ResidentBigNumeric.callSiteRewrites, natDecisionDecl, natDecisionFunction,
        natDecisionCmp, ResidentBigNumeric.natDecEqFunction,
        ResidentBigNumeric.natDecLtFunction, ResidentBigNumeric.natDecLeFunction]
    · simp only [natDecisionCallSiteRewriteFor]
      have hNePanic : natDecisionDecl kind ≠ ResidentPanicReport.panicFunction.name := by
        cases kind <;> decide
      have hImpA2 := hImp12 _ (.inl ⟨kind, rfl⟩)
        (hasExtImport_of_front front (hasExtImport_of_install hNePanic install hImpPrep))
      obtain ⟨imp, hImpM, hDeclEq⟩ := Array.any_eq_true'.mp hImpA2
      exact Array.contains_iff_mem.mpr (Array.mem_filterMap.mpr ⟨imp, hImpM, beq_iff_eq.mp hDeclEq⟩)
  have hRefK := Linker.refineLocals_keeps (availableCallSiteRewrites batch2Steps a2) g2
  have hCallsRef : (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites batch2Steps a2) g2).body.any
      (instructionCalls (.declaration (natDecisionDecl kind))) = true := by
    rw [hRefK.body, Linker.subst_keep]
    exact any_instructionCalls_of_mem_targets _ _ hCallsG2
  have hDisjRef := reserveLocals_disjoint_of_mem (CompiledAbi.mapError_ok reserved) hRwMem hCallsRef
  have hCleanRef : NatDecisionLocalsDisjoint
      (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites batch2Steps a2) g2) := by
    have hL := hDisjRef (inlineDecisionLeftLocal, .tobject) (by simp [natDecisionCallSiteRewriteFor])
    have hR := hDisjRef (inlineDecisionRightLocal, .tobject) (by simp [natDecisionCallSiteRewriteFor])
    have hRes := hDisjRef (inlineDecisionResultLocal, .uint8) (by simp [natDecisionCallSiteRewriteFor])
    exact ⟨fun e he => ⟨hL.1 e he, hR.1 e he, hRes.1 e he⟩,
           fun e he => ⟨hL.2 e he, hR.2 e he, hRes.2 e he⟩⟩
  exact kept_natDecision_disjoint kFG (kept_natDecision_disjoint kGG2 (kept_natDecision_disjoint hRefK hCleanRef))

end JointPlacement

/-! ## 5. Canonical-Live Guard, Call-Site Decoding, `ScalarStore` Operations & Warm Mixing -/

section OperationBridges

open private scalarTable_natDecision_some scalarTable_intDecision_some contentsAt_two_eq
  decodePhysicalLanes_two_i32 leafHost_decision_reply trap_not_hostedExhausted_of_decode
  decodePhysicalLanes_not_runtime walk_step walk_call_same decode_natWordRel decode_intWordRel
  from FirTalos.Binary.LinkerNatDecision
open private natDecisionCallSiteBody inlineDecisionLeftLocal inlineDecisionRightLocal
  inlineDecisionResultLocal from Fir.Wasm.Emit.ResidentBigNumeric
open private target_of_external_slot prepared_external_import_target_same_imports
  from FirTalos.Binary.ExternalImport
open private routed_kept from FirTalos.Binary.ExternalWarmLayout
open private compiled_plan getTag_first getTag_mem_of_target from FirTalos.Binary.GetTagPlacement
open private kept_disjoint from FirTalos.Binary.ExternalResolve
open private hostedCompile_lower_and_route from FirTalos.HostedBackend
open private findFVar_ge_of_not_mem_prefix findFVar_bounds from FirTalos.Binary.NonAllocatingCoreContract

/-! ### 5.1 Canonical-live target oracle -/

/-- Live source arguments whose `Nat`/`Int` words are canonical at `start`
(exact extent, non-zero top limb, canonical 1-limb threshold, `ExactWords`,
persistent rc = 0, and owned outside `s.released` link words). -/
def CanonicalLiveCall (m : Spec.Module) (tables : ClosureTables) (start : Nat) (n : Name)
    (args : Array ConcreteValue) (s : MemoryState) : Prop :=
  LiveCall m tables n args s ∧
  ∀ w ∈ args, ∀ x, w = .word32 x →
    CanonicalNatOperand start s x ∧ CanonicalIntOperand start s x

/-- Intermediate hosted target oracle guarding every external call on `CanonicalLiveCall`.
Used only in the simulation proof; the public binary model still uses `scalarExternalTarget mod`. -/
noncomputable def canonicalLiveTarget (m : Spec.Module) (tables : ClosureTables)
    (start : Nat) (tgt : TargetOracle) : TargetOracle := by
  classical
  exact fun n args s w =>
    if CanonicalLiveCall m tables start n args s then tgt n args s w
    else .refuse "no canonical live arguments"

theorem call_of_canonicalLive {m : Spec.Module} {tables : ClosureTables} {start : Nat}
    {tgt : TargetOracle} {req : ConcreteExternalRequest} {rt : ConcreteRuntimeState}
    {resp : ConcreteExternalResponse}
    (ok : (hostedServices.externals (canonicalLiveTarget m tables start tgt)).call req rt = .ok resp) :
    (hostedServices.externals tgt).call req rt = .ok resp := by
  cases panic : req.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using ok
  | false =>
    by_cases pass : CanonicalLiveCall m tables start req.name
        (req.args.map ConcreteValue.ofLaneValue) rt.heap
    · simpa only [hostedServices, panic, ExternalOracleReply, canonicalLiveTarget, pass,
        ↓reduceIte] using ok
    · simp [hostedServices, panic, ExternalOracleReply, canonicalLiveTarget, pass] at ok

theorem canonicalLive_cursorGrow {m : Spec.Module} {tables : ClosureTables} {start : Nat}
    {tgt : TargetOracle} {Ext : Name → Prop}
    (grows : ExternalCallCursorGrow Ext (hostedServices.externals tgt)) :
    ExternalCallCursorGrow Ext (hostedServices.externals (canonicalLiveTarget m tables start tgt)) :=
  fun member ok => grows member (call_of_canonicalLive ok)

theorem canonicalLive_observe_none {m : Spec.Module} {tables : ClosureTables} {start : Nat}
    {tgt : TargetOracle} {e : ConcreteExternalEvent}
    (silent : hostedServices.observe tgt e = none) :
    hostedServices.observe (canonicalLiveTarget m tables start tgt) e = none := by
  cases panic : e.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using silent
  | false =>
    by_cases pass : CanonicalLiveCall m tables start e.name
        (e.args.map ConcreteValue.ofLaneValue) e.heapBefore
    · simpa only [hostedServices, panic, canonicalLiveTarget, pass, ↓reduceIte] using silent
    · simp [hostedServices, panic, canonicalLiveTarget, pass]

theorem canonicalLive_of_return {m : Spec.Module} {tables : ClosureTables} {start : Nat}
    {tgt : TargetOracle} {a a' : Wasm.Store Host} {op : ExternalOperation}
    {kind : AbiKind} {args vs : List Wasm.Value} {lanes : List LaneValue}
    (pinned : a.host.externals = hostedServices.externals (canonicalLiveTarget m tables start tgt))
    (ordinary : op.isPanicCore = false)
    (decoded : decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes)
    (ran : (externalFn op kind).invoke a args = .Return vs a') :
    CanonicalLiveCall m tables start op.name (lanes.toArray.map ConcreteValue.ofLaneValue)
      a.host.runtime.heap := by
  by_contra bad
  have refused : a.host.externals.call (concreteExternalRequest op kind lanes.toArray)
      a.host.runtime = .error (.source (.externalFailure op.name "no canonical live arguments")) := by
    rw [pinned]
    simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true,
      ↓reduceIte, ExternalOracleReply, canonicalLiveTarget, bad]
  simp [externalFn, externalStep, decoded, ConcreteExternalImpl.invoke, refused, trap] at ran

/-! ### 5.2 `externalStep` under `canonicalLiveTarget` -/

private theorem scalarTargetOracle_eq_scalarExternalTarget (mod : Spec.Module) :
    scalarTargetOracle mod = scalarExternalTarget mod := rfl

theorem externalStep_canonicalLive_natDecision
    {mod : Spec.Module} {tables : ClosureTables} {start : Nat} {t : MemoryState}
    {op : ExternalOperation} {resultKind k0 k1 : AbiKind} {kind : DecisionKind}
    {a a' : Wasm.Store Host} {args out : List Wasm.Value}
    (hPin : a.host.externals =
      hostedServices.externals (canonicalLiveTarget mod tables start (scalarExternalTarget mod)))
    (hMir : Mirrors start a.host.runtime.heap t)
    (hName : op.name = natDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hRet : externalStep op resultKind a args = .Return out a') :
    ∃ (lw rw : UInt32) (x y : Nat) (e : ConcreteExternalEvent),
      args = [.i32 lw, .i32 rw] ∧
      NatWordRel t lw x ∧ NatWordRel t rw y ∧
      out = [.i32 (boolWord (natDecisionBool kind x y))] ∧
      a' = replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e } ∧
      hostedServices.observe (canonicalLiveTarget mod tables start (scalarExternalTarget mod)) e = none := by
  have hRet0 := hRet
  unfold externalStep at hRet
  rw [hParams] at hRet
  cases hDec : decodePhysicalLanes 0 [k0, k1] args with
  | error f => rw [hDec] at hRet; simp [trap] at hRet
  | ok lanes =>
    obtain ⟨lw, rw, rfl, rfl⟩ := decodePhysicalLanes_two_i32 hK0 hK1 hDec
    have hCanonLive := canonicalLive_of_return hPin hNotPanic (by rw [hParams]; exact hDec) hRet0
    have hCanonL : CanonicalNatOperand start a.host.runtime.heap (Word32.ofUInt32 lw) :=
      (hCanonLive.2 (.word32 (Word32.ofUInt32 lw)) (by simp [ConcreteValue.ofLaneValue]) _ rfl).1
    have hCanonR : CanonicalNatOperand start a.host.runtime.heap (Word32.ofUInt32 rw) :=
      (hCanonLive.2 (.word32 (Word32.ofUInt32 rw)) (by simp [ConcreteValue.ofLaneValue]) _ rfl).1
    rw [hDec] at hRet
    dsimp only at hRet
    rw [hPin] at hRet
    unfold ConcreteExternalImpl.invoke at hRet
    set req := concreteExternalRequest op resultKind
      #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with hReqDef
    have hReqPanic : req.isPanicCore = false := hNotPanic
    have hPass : CanonicalLiveCall mod tables start op.name
        (req.args.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
      simpa [req, concreteExternalRequest] using hCanonLive
    have hReply : ExternalOracleReply (canonicalLiveTarget mod tables start (scalarExternalTarget mod))
        req a.host.runtime =
        leafHost mod scalarTable op.name
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)]
          a.host.runtime.heap a.host.runtime.world := by
      have hMapArgs : Array.map ConcreteValue.ofLaneValue
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] =
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] := by
        simp [ConcreteValue.ofLaneValue]
      have hPass' : CanonicalLiveCall mod tables start op.name
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] a.host.runtime.heap := by
        simpa [req, concreteExternalRequest, hMapArgs] using hPass
      simp only [ExternalOracleReply, canonicalLiveTarget, req, concreteExternalRequest,
        hMapArgs, hPass', ↓reduceIte, scalarExternalTarget, withPublicHost, hPriv,
        Bool.false_eq_true]
    simp only [hostedServices, hReqPanic, Bool.false_eq_true, ↓reduceIte, hReply,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at hRet
    unfold leafHost at hRet
    cases hFind : mod.program.findDecl? op.name with
    | none => rw [hFind] at hRet; simp [trap] at hRet
    | some d =>
      rw [hFind] at hRet; simp only at hRet
      cases hLent : (allLentAt d.params #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] &&
          ((mod.metaOf op.name).resultMode == .owned)) with
      | false => rw [hLent] at hRet; simp [trap] at hRet
      | true =>
        rw [hLent] at hRet; simp only at hRet
        cases hCs : contentsAt a.host.runtime.heap d.params
            #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with
        | none => rw [hCs] at hRet; simp [trap] at hRet
        | some cs =>
          rw [hCs] at hRet; simp only [Option.bind_some] at hRet
          cases hTab : scalarTable op.name cs with
          | none => rw [hTab] at hRet; simp [trap] at hRet
          | some c =>
            rw [hTab] at hRet; simp only at hRet
            cases hAnsOk : (answerable c && (ImpureType.ofExpr? d.type).any (hasType c)) with
            | false => rw [hAnsOk] at hRet; simp [trap] at hRet
            | true =>
              rw [hAnsOk] at hRet
              rw [hName] at hTab
              obtain ⟨c0, c1, x, y, rfl, hRead0, hRead1, rfl⟩ := scalarTable_natDecision_some hTab
              obtain ⟨p0, p1, hDec0, hDec1⟩ := contentsAt_two_eq hCs
              have hL : NatWordRel t lw x := by
                have h := decode_natWordRel hMir hCanonL hDec0 hRead0
                simpa [Word32.ofUInt32] using h
              have hR : NatWordRel t rw y := by
                have h := decode_natWordRel hMir hCanonR hDec1 hRead1
                simpa [Word32.ofUInt32] using h
              simp only [answer, lane, ConcreteValue.toLaneValue, ↓reduceIte] at hRet
              cases hTy : ((LaneValue.word32 (Word32.ofUInt8
                  (if natDecisionBool kind x y then 1 else 0))).valueType ==
                  resultKind.valueType) with
              | false => rw [hTy] at hRet; simp [trap] at hRet
              | true =>
                rw [hTy] at hRet
                simp only [↓reduceIte, Wasm.HostResult.Return.injEq] at hRet
                obtain ⟨rfl, rfl⟩ := hRet
                refine ⟨lw, rw, x, y,
                  req.event a.host.runtime.heap a.host.runtime.world
                    (.word32 (.ofUInt8 (if natDecisionBool kind x y then 1 else 0))) a.host.runtime.world,
                  rfl, hL, hR, ?_, ?_, ?_⟩
                · simp only [physicalOfLane, List.cons.injEq, and_true, Value.i32.injEq]
                  cases natDecisionBool kind x y <;> rfl
                · simp [ConcreteRuntimeState.applyExternalResponse]
                · apply canonicalLive_observe_none
                  simp only [hostedServices, ConcreteExternalRequest.event, req,
                    concreteExternalRequest, hNotPanic, Bool.false_eq_true, ↓reduceIte,
                    scalarExternalTarget, withPublicHost, hPriv]
                  rcases leafHost_decision_reply (mod := mod)
                      (args := Array.map ConcreteValue.ofLaneValue
                        #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)])
                      (s := a.host.runtime.heap) (w := a.host.runtime.world) (.inl ⟨kind, hName⟩)
                    with ⟨_, hRef⟩ | ⟨_, hOk⟩
                  · rw [hRef]
                  · rw [hOk]

theorem externalStep_canonicalLive_intDecision
    {mod : Spec.Module} {tables : ClosureTables} {start : Nat} {t : MemoryState}
    {op : ExternalOperation} {resultKind k0 k1 : AbiKind} {kind : DecisionKind}
    {a a' : Wasm.Store Host} {args out : List Wasm.Value}
    (hPin : a.host.externals =
      hostedServices.externals (canonicalLiveTarget mod tables start (scalarExternalTarget mod)))
    (hMir : Mirrors start a.host.runtime.heap t)
    (hName : op.name = intDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hRet : externalStep op resultKind a args = .Return out a') :
    ∃ (lw rw : UInt32) (x y : Int) (e : ConcreteExternalEvent),
      args = [.i32 lw, .i32 rw] ∧
      IntWordRel t lw x ∧ IntWordRel t rw y ∧
      out = [.i32 (boolWord (intDecisionBool kind x y))] ∧
      a' = replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e } ∧
      hostedServices.observe (canonicalLiveTarget mod tables start (scalarExternalTarget mod)) e = none := by
  have hRet0 := hRet
  unfold externalStep at hRet
  rw [hParams] at hRet
  cases hDec : decodePhysicalLanes 0 [k0, k1] args with
  | error f => rw [hDec] at hRet; simp [trap] at hRet
  | ok lanes =>
    obtain ⟨lw, rw, rfl, rfl⟩ := decodePhysicalLanes_two_i32 hK0 hK1 hDec
    have hCanonLive := canonicalLive_of_return hPin hNotPanic (by rw [hParams]; exact hDec) hRet0
    have hCanonL : CanonicalIntOperand start a.host.runtime.heap (Word32.ofUInt32 lw) :=
      (hCanonLive.2 (.word32 (Word32.ofUInt32 lw)) (by simp [ConcreteValue.ofLaneValue]) _ rfl).2
    have hCanonR : CanonicalIntOperand start a.host.runtime.heap (Word32.ofUInt32 rw) :=
      (hCanonLive.2 (.word32 (Word32.ofUInt32 rw)) (by simp [ConcreteValue.ofLaneValue]) _ rfl).2
    rw [hDec] at hRet
    dsimp only at hRet
    rw [hPin] at hRet
    unfold ConcreteExternalImpl.invoke at hRet
    set req := concreteExternalRequest op resultKind
      #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with hReqDef
    have hReqPanic : req.isPanicCore = false := hNotPanic
    have hPass : CanonicalLiveCall mod tables start op.name
        (req.args.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
      simpa [req, concreteExternalRequest] using hCanonLive
    have hReply : ExternalOracleReply (canonicalLiveTarget mod tables start (scalarExternalTarget mod))
        req a.host.runtime =
        leafHost mod scalarTable op.name
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)]
          a.host.runtime.heap a.host.runtime.world := by
      have hMapArgs : Array.map ConcreteValue.ofLaneValue
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] =
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] := by
        simp [ConcreteValue.ofLaneValue]
      have hPass' : CanonicalLiveCall mod tables start op.name
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] a.host.runtime.heap := by
        simpa [req, concreteExternalRequest, hMapArgs] using hPass
      simp only [ExternalOracleReply, canonicalLiveTarget, req, concreteExternalRequest,
        hMapArgs, hPass', ↓reduceIte, scalarExternalTarget, withPublicHost, hPriv,
        Bool.false_eq_true]
    simp only [hostedServices, hReqPanic, Bool.false_eq_true, ↓reduceIte, hReply,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at hRet
    unfold leafHost at hRet
    cases hFind : mod.program.findDecl? op.name with
    | none => rw [hFind] at hRet; simp [trap] at hRet
    | some d =>
      rw [hFind] at hRet; simp only at hRet
      cases hLent : (allLentAt d.params #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] &&
          ((mod.metaOf op.name).resultMode == .owned)) with
      | false => rw [hLent] at hRet; simp [trap] at hRet
      | true =>
        rw [hLent] at hRet; simp only at hRet
        cases hCs : contentsAt a.host.runtime.heap d.params
            #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with
        | none => rw [hCs] at hRet; simp [trap] at hRet
        | some cs =>
          rw [hCs] at hRet; simp only [Option.bind_some] at hRet
          cases hTab : scalarTable op.name cs with
          | none => rw [hTab] at hRet; simp [trap] at hRet
          | some c =>
            rw [hTab] at hRet; simp only at hRet
            cases hAnsOk : (answerable c && (ImpureType.ofExpr? d.type).any (hasType c)) with
            | false => rw [hAnsOk] at hRet; simp [trap] at hRet
            | true =>
              rw [hAnsOk] at hRet
              rw [hName] at hTab
              obtain ⟨c0, c1, x, y, rfl, hRead0, hRead1, rfl⟩ := scalarTable_intDecision_some hTab
              obtain ⟨p0, p1, hDec0, hDec1⟩ := contentsAt_two_eq hCs
              have hL : IntWordRel t lw x := by
                have h := decode_intWordRel hMir hCanonL hDec0 hRead0
                simpa [Word32.ofUInt32] using h
              have hR : IntWordRel t rw y := by
                have h := decode_intWordRel hMir hCanonR hDec1 hRead1
                simpa [Word32.ofUInt32] using h
              simp only [answer, lane, ConcreteValue.toLaneValue, ↓reduceIte] at hRet
              cases hTy : ((LaneValue.word32 (Word32.ofUInt8
                  (if intDecisionBool kind x y then 1 else 0))).valueType ==
                  resultKind.valueType) with
              | false => rw [hTy] at hRet; simp [trap] at hRet
              | true =>
                rw [hTy] at hRet
                simp only [↓reduceIte, Wasm.HostResult.Return.injEq] at hRet
                obtain ⟨rfl, rfl⟩ := hRet
                refine ⟨lw, rw, x, y,
                  req.event a.host.runtime.heap a.host.runtime.world
                    (.word32 (.ofUInt8 (if intDecisionBool kind x y then 1 else 0))) a.host.runtime.world,
                  rfl, hL, hR, ?_, ?_, ?_⟩
                · simp only [physicalOfLane, List.cons.injEq, and_true, Value.i32.injEq]
                  cases intDecisionBool kind x y <;> rfl
                · simp [ConcreteRuntimeState.applyExternalResponse]
                · apply canonicalLive_observe_none
                  simp only [hostedServices, ConcreteExternalRequest.event, req,
                    concreteExternalRequest, hNotPanic, Bool.false_eq_true, ↓reduceIte,
                    scalarExternalTarget, withPublicHost, hPriv]
                  rcases leafHost_decision_reply (mod := mod)
                      (args := Array.map ConcreteValue.ofLaneValue
                        #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)])
                      (s := a.host.runtime.heap) (w := a.host.runtime.world) (.inr ⟨kind, hName⟩)
                    with ⟨_, hRef⟩ | ⟨_, hOk⟩
                  · rw [hRef]
                  · rw [hOk]

theorem externalStep_canonicalLive_decision_not_exhausted
    {mod : Spec.Module} {tables : ClosureTables} {start : Nat}
    {op : ExternalOperation} {resultKind : AbiKind}
    {a a' : Wasm.Store Host} {args : List Wasm.Value} {msg : String}
    (hPin : a.host.externals =
      hostedServices.externals (canonicalLiveTarget mod tables start (scalarExternalTarget mod)))
    (hIsDec : IsNatDecisionDecl op.name)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hTrap : externalStep op resultKind a args = .Trap a' msg) :
    ¬ HostedExhausted a' := by
  unfold externalStep at hTrap
  cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
  | error f =>
    rw [hDec] at hTrap
    have hNotRt := decodePhysicalLanes_not_runtime hDec
    exact trap_not_hostedExhausted_of_decode hTrap (fun _ => hNotRt _) (fun _ => hNotRt _)
  | ok lanes =>
    rw [hDec] at hTrap; dsimp only at hTrap
    rw [hPin] at hTrap
    unfold ConcreteExternalImpl.invoke at hTrap
    set req := concreteExternalRequest op resultKind lanes.toArray
    have hReqPanic : req.isPanicCore = false := hNotPanic
    simp only [hostedServices, hReqPanic, Bool.false_eq_true, ↓reduceIte,
      ExternalOracleReply, canonicalLiveTarget, Bind.bind, Except.bind, Pure.pure, Except.pure] at hTrap
    by_cases hPass : CanonicalLiveCall mod tables start op.name
        (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap
    · simp only [req, concreteExternalRequest, hPass, ↓reduceIte, scalarExternalTarget,
        withPublicHost, hPriv] at hTrap
      rcases leafHost_decision_reply (mod := mod) (args := Array.map ConcreteValue.ofLaneValue lanes.toArray)
          (s := a.host.runtime.heap) (w := a.host.runtime.world) hIsDec with ⟨r, hRef⟩ | ⟨b, hOk⟩
      · rw [hRef] at hTrap
        exact trap_not_hostedExhausted_of_decode hTrap
          (fun _ h => by simp [ConcreteError.toTrap] at h)
          (fun _ h => by simp [ConcreteError.toTrap] at h)
      · rw [hOk] at hTrap
        simp only [Bool.false_eq_true, ↓reduceIte, ConcreteRuntimeState.applyExternalResponse] at hTrap
        split at hTrap
        · cases hTrap
        · exact trap_not_hostedExhausted_of_decode hTrap
            (fun _ h => by cases h) (fun _ h => by cases h)
    · simp only [req, concreteExternalRequest, hPass, ↓reduceIte] at hTrap
      exact trap_not_hostedExhausted_of_decode hTrap
        (fun _ h => by simp [ConcreteError.toTrap] at h)
        (fun _ h => by simp [ConcreteError.toTrap] at h)

/-! ### 5.3 `ScalarStore`-polymorphic operation theorems for all 6 primitives -/

/-- `Linking.Operation` for inline `Nat.decEq` / `Nat.decLt` / `Nat.decLe` call sites
over ANY `ScalarStore` (serving both `HostedStoreRel` and `RoomStore` uniformly). -/
theorem operation_natDecision_inline_scalarStore
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {mod : Spec.Module} {tables : ClosureTables} {start g : Nat}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {z : Linking.Shape} {k i leftIdx rightIdx resIdx : Nat} {kind : DecisionKind}
    {imp : Wasm.ImportDecl} {op : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {sm : Fir.Wasm.Module} {fn : Wasm.Function}
    (store : ScalarStore (canonicalLiveTarget mod tables start (scalarExternalTarget mod))
      start g R ends)
    (closed : n.imports = []) (emitted : FirTalos.ExecSteps.Emitted n)
    (core : NatDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (natDecisionFunction kind) = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 2)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = natDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hLeftLo : z.own ≤ leftIdx) (hLeftHi : leftIdx < z.own + z.extra)
    (hRightLo : z.own ≤ rightIdx) (hRightHi : rightIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (hLeftNeRight : leftIdx ≠ rightIdx) :
    Linking.Operation m n env R view full ends z k
      (natDecisionCallSiteProgram i leftIdx rightIdx resIdx kind) where
  returns {a a' b s s' t fuel} rel more done := by
    obtain ⟨tMem, hMemRel, hMir⟩ := store.mirror rel
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at done
      split at done
      case h_1 out st ran =>
        cases done
        simp only [run, imported, host] at ran
        split at ran
        case h_1 out0 st0 invoked =>
          cases ran
          obtain ⟨lw, rw, x, y, e, hArgs, hL, hR, hOutEq, rfl, hSilent⟩ :=
            externalStep_canonicalLive_natDecision (store.pinned rel) hMir hName hNotPanic hPriv
              hParams hK0 hK1 invoked
          let tail := s.values.drop 2
          let res := boolWord (natDecisionBool kind x y)
          have hVals : s.values = .i32 rw :: .i32 lw :: tail := by
            have hTake : s.values.take 2 = [.i32 rw, .i32 lw] := by
              rw [paramsLen] at hArgs
              have := congrArg List.reverse hArgs
              simpa using this
            have hSplit := (List.take_append_drop 2 s.values).symm
            rw [hTake] at hSplit
            simpa [tail] using hSplit
          have hTvals : t.values = .i32 rw :: .i32 lw :: tail := by
            rw [more.values, hVals]
          obtain ⟨t1, hSetRight, hGetRight1, _, hMore1⟩ :=
            more.setExtra (v := .i32 rw) hRightLo hRightHi
          obtain ⟨t2, hSetLeft, hGetLeft, hOtherLeft, hMore2⟩ :=
            hMore1.setExtra (v := .i32 lw) hLeftLo hLeftHi
          obtain ⟨t3, hSetRes, hGetRes, _, hMore3⟩ :=
            hMore2.setExtra (v := .i32 res) hResLo hResHi
          have hGetRight : t2.get rightIdx = some (.i32 rw) :=
            (hOtherLeft rightIdx hLeftNeRight.symm).trans hGetRight1
          have hSetWith : ∀ {u u' : Wasm.Locals} {idx : Nat} {v : Wasm.Value} (vs : List Wasm.Value),
              u.set? idx v = some u' →
              ({ u with values := vs } : Wasm.Locals).set? idx v = some { u' with values := vs } := by
            intro u u' idx v vs hSet
            unfold Wasm.Locals.set? at hSet ⊢
            split at hSet
            · cases hSet; simp_all
            · split at hSet
              · cases hSet; simp_all
              · cases hSet
          have hSetLeft' := hSetWith (.i32 lw :: tail) hSetLeft
          have hSetRes' := hSetWith (.i32 res :: tail) hSetRes
          refine .inl ⟨b, { t3 with values := .i32 res :: tail },
            store.silent rel hSilent, ?_, fun rest frames => ?_⟩
          · have hTakeOut : out0.take imp.results.length ++ s.values.drop imp.params.length =
                .i32 res :: tail := by
              rw [hOutEq]; simp [resultsLen, paramsLen, tail, res]
            rw [hTakeOut]
            exact hMore3.withValues (.i32 res :: tail)
          · unfold natDecisionCallSiteProgram
            simp only [List.cons_append, List.nil_append]
            have hStepSetR : execOne 1 n b t (.localSet rightIdx) {} =
                .Fallthrough b { t1 with values := .i32 lw :: tail } := by
              rw [execOne.eq_def]; simp only [hTvals]; rw [hSetRight]
            have hStepSetL : execOne 1 n b { t1 with values := .i32 lw :: tail } (.localSet leftIdx) {} =
                .Fallthrough b { t2 with values := tail } := by
              rw [execOne.eq_def]; dsimp only; rw [hSetLeft']
            have hStepGetL : ∀ vs, execOne 1 n b { t2 with values := vs } (.localGet leftIdx) {} =
                .Fallthrough b { t2 with values := .i32 lw :: vs } := fun vs => by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t2 with values := vs } : Wasm.Locals).get leftIdx = some (.i32 lw) from hGetLeft]
            have hStepGetR : ∀ vs, execOne 1 n b { t2 with values := vs } (.localGet rightIdx) {} =
                .Fallthrough b { t2 with values := .i32 rw :: vs } := fun vs => by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t2 with values := vs } : Wasm.Locals).get rightIdx = some (.i32 rw) from hGetRight]
            have hStepConst : ∀ c vs, execOne 1 n b { t2 with values := vs } (.const c) {} =
                .Fallthrough b { t2 with values := .i32 c :: vs } := fun c vs => by
              rw [execOne.eq_def]
            have hStepAnd : ∀ u v vs, execOne 1 n b { t2 with values := .i32 v :: .i32 u :: vs } .and {} =
                .Fallthrough b { t2 with values := .i32 (v &&& u) :: vs } := fun u v vs => by
              rw [execOne.eq_def]
            have hStepSetRes : execOne 1 n b { t2 with values := .i32 res :: tail } (.localSet resIdx) {} =
                .Fallthrough b { t3 with values := tail } := by
              rw [execOne.eq_def]; dsimp only; rw [hSetRes']
            have hStepGetRes : execOne 1 n b { t3 with values := tail } (.localGet resIdx) {} =
                .Fallthrough b { t3 with values := .i32 res :: tail } := by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t3 with values := tail } : Wasm.Locals).get resIdx = some (.i32 res) from hGetRes]
            have hAfterIf :
                Walk n (Quiet view (Binary.Endless.callDepth frames) b)
                  (Quiet view (Binary.Endless.callDepth frames) b)
                  ⟨b, .running { t3 with values := tail } [],
                    .label 0 tail (.localGet resIdx :: rest) :: frames⟩
                  ⟨b, .running { t3 with values := .i32 res :: tail } rest, frames⟩ := by
              apply walk_step .leaveLabel rfl
              exact .one (.atomic (by trivial) hStepGetRes)
            apply walk_step (.atomic (by trivial) hStepSetR) rfl
            apply walk_step (.atomic (by trivial) hStepSetL) rfl
            apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
            apply walk_step (.atomic (by trivial) (hStepConst 1 (.i32 lw :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd lw 1 tail)) rfl
            apply walk_step (.atomic (by trivial) (hStepGetR (.i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepConst 1 (.i32 rw :: .i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd rw 1 (.i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd (1 &&& lw) (1 &&& rw) tail)) rfl
            by_cases hBoth : ((1 &&& rw) &&& (1 &&& lw)) ≠ 0
            · apply walk_step (.enterIffThen hBoth) rfl
              simp only [List.drop_zero]
              cases hL with
              | heap addr _ hdr adm =>
                have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts _ addr hdr adm.headerRead).1
                rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth; simp at hBoth
              | immediate x hx =>
                cases hR with
                | heap addr _ hdr adm =>
                  have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts _ addr hdr adm.headerRead).1
                  rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth; simp at hBoth
                | immediate y hy =>
                  have hImm := immediate_nat_decision_eq_semantic kind x y hx hy
                  dsimp only at hImm
                  apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
                  apply walk_step (.atomic (by trivial)
                    (hStepGetR (.i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail))) rfl
                  have hAfterCmp :
                      Walk n (Quiet view (Binary.Endless.callDepth frames) b)
                        (Quiet view (Binary.Endless.callDepth frames) b)
                        ⟨b, .running { t2 with values := .i32 res :: tail }
                          [.extendUI32, .wrapI64, .localSet resIdx],
                          .label 0 tail (.localGet resIdx :: rest) :: frames⟩
                        ⟨b, .running { t3 with values := .i32 res :: tail } rest, frames⟩ := by
                    have hExtStep : execOne 1 n b { t2 with values := .i32 res :: tail } .extendUI32 {} =
                        .Fallthrough b { t2 with values := .i64 (UInt64.ofNat res.toNat) :: tail } := by
                      rw [execOne.eq_def]
                    have hWrapStep : execOne 1 n b { t2 with values := .i64 (UInt64.ofNat res.toNat) :: tail } .wrapI64 {} =
                        .Fallthrough b { t2 with values := .i32 res :: tail } := by
                      rw [execOne.eq_def]; dsimp only
                      have hEq : UInt32.ofNat ((UInt64.ofNat res.toNat).toNat % 2 ^ 32) = res := by
                        apply UInt32.toNat_inj.mp
                        have hLt : res.toNat < 2 ^ 32 := res.toBitVec.isLt
                        rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega),
                          Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using hLt)]
                      rw [hEq]
                    apply walk_step (.atomic (by trivial) hExtStep) rfl
                    apply walk_step (.atomic (by trivial) hWrapStep) rfl
                    apply walk_step (.atomic (by trivial) hStepSetRes) rfl
                    exact hAfterIf
                  cases kind with
                  | eq =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .eq {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .eq x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
                  | lt =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .ltU {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .lt x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
                  | le =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .leU {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .le x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
            · have hZero : ((1 &&& rw) &&& (1 &&& lw)) = 0 := Classical.byContradiction hBoth
              rw [hZero]
              apply walk_step .enterIffElse rfl
              simp only [List.drop_zero]
              apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
              apply walk_step (.atomic (by trivial) (hStepGetR (.i32 lw :: tail))) rfl
              have hRuns := natDecision_runs (env := {}) core (kind := kind) (g := fn) (i := i)
                (tail := tail) hMemRel adapted
                (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
              obtain ⟨N, hRuns⟩ := hRuns
              obtain ⟨out', st', hRun, rfl, hOut'⟩ := hRuns N (Nat.le_refl _)
              rw [hOut'] at hRun
              have hCallWalk := walk_call_same (view := view)
                (s := { t2 with values := .i32 rw :: .i32 lw :: tail })
                (rest := [.localSet resIdx])
                (frames := .label 0 tail (.localGet resIdx :: rest) :: frames)
                closed emitted hRun
              refine Walk.trans_same hCallWalk (.inr rfl) ?_
              apply walk_step (.atomic (by trivial) hStepSetRes) rfl
              exact hAfterIf
        all_goals cases ran
      all_goals cases done
  traps {a a' b s t fuel msg} rel more done ended rest frames := by
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at done
      split at done
      case h_2 st msg' ran =>
        cases done
        simp only [run, imported, host] at ran
        split at ran
        case h_2 st0 msg0 invoked =>
          cases ran
          exact absurd (store.exhausted _ ended)
            (externalStep_canonicalLive_decision_not_exhausted (store.pinned rel)
              (.inl ⟨kind, hName⟩) hNotPanic hPriv invoked)
        all_goals cases ran
      all_goals cases done

/-- `Linking.Operation` for direct `Int.decEq` / `Int.decLt` / `Int.decLe` calls
over ANY `ScalarStore` with `heapBase ≤ a.host.runtime.heap.heapCursor`. -/
theorem operation_intDecision_scalarStore
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {mod : Spec.Module} {tables : ClosureTables} {start g : Nat}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {z : Linking.Shape} {k i : Nat} {kind : DecisionKind}
    {imp : Wasm.ImportDecl} {op : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {sm : Fir.Wasm.Module} {fn : Wasm.Function}
    (store : ScalarStore (canonicalLiveTarget mod tables start (scalarExternalTarget mod))
      start g R ends)
    (low : ∀ {a b}, R a b → heapBase ≤ a.host.runtime.heap.heapCursor)
    (closed : n.imports = []) (emitted : FirTalos.ExecSteps.Emitted n)
    (core : IntDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (intDecisionFunction kind) = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = intDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32) :
    Linking.Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd (store.exhausted _ ended)
      (externalStep_canonicalLive_decision_not_exhausted (store.pinned rel)
        (.inr ⟨kind, hName⟩) hNotPanic hPriv trap))
  intro a a' b args vs tail rel ran
  obtain ⟨tMem, hMemRel, hMir⟩ := store.mirror rel
  have hPagesPos : 0 < b.mem.pages := by
    have hCurPos : 0 < tMem.heapCursor := by
      rw [hMir.cursor]
      have hHB : 0 < heapBase := by decide
      have := low rel; omega
    exact pages_pos_of_frontier hMemRel hMir.frontier hCurPos
  obtain ⟨lw, rw, x, y, e, rfl, hL, hR, rfl, rfl, hSilent⟩ :=
    externalStep_canonicalLive_intDecision (store.pinned rel) hMir hName hNotPanic hPriv
      hParams hK0 hK1 ran
  refine .inl ?_
  have hRuns := intDecision_runs (env := {}) core (kind := kind) (g := fn) (i := i) (tail := tail)
    hMemRel hPagesPos adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
  obtain ⟨N, hRuns⟩ := hRuns
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
  subst st
  refine ⟨out, b, hRun, ?_, store.silent rel hSilent⟩
  simp [hOut, resultsLen]

/-! ### 5.4 Decoding inline `Nat.decEq/Lt/Le` call sites from `Linker.table` -/

private theorem findFVar_ne_of_ne : ∀ {xs : List (FVarId × AbiKind)} {v1 v2 : FVarId} {i1 i2 : Nat},
    v1 ≠ v2 →
    FirTalos.findFVar? xs v1 = some i1 →
    FirTalos.findFVar? xs v2 = some i2 → i1 ≠ i2
  | [], _, _, _, _, _, h1, _ => by cases h1
  | (c, _) :: rest, v1, v2, i1, i2, hNe, h1, h2 => by
    simp only [FirTalos.findFVar?] at h1 h2
    split at h1 <;> split at h2
    · rename_i e1 e2
      cases h1; cases h2
      have hv1 : c = v1 := by cases c; cases v1; simp_all
      have hv2 : c = v2 := by cases c; cases v2; simp_all
      exact absurd (hv1.symm.trans hv2) hNe
    · cases h1
      cases h2' : FirTalos.findFVar? rest v2 with
      | none => rw [h2'] at h2; cases h2
      | some k => rw [h2'] at h2; simp only [Option.map_some, Option.some.injEq] at h2; omega
    · cases h2
      cases h1' : FirTalos.findFVar? rest v1 with
      | none => rw [h1'] at h1; cases h1
      | some k => rw [h1'] at h1; simp only [Option.map_some, Option.some.injEq] at h1; omega
    · cases h1' : FirTalos.findFVar? rest v1 with
      | none => rw [h1'] at h1; cases h1
      | some k1 =>
        rw [h1'] at h1; simp only [Option.map_some, Option.some.injEq] at h1
        cases h2' : FirTalos.findFVar? rest v2 with
        | none => rw [h2'] at h2; cases h2
        | some k2 =>
          rw [h2'] at h2; simp only [Option.map_some, Option.some.injEq] at h2
          have := findFVar_ne_of_ne hNe h1' h2'
          omega

private theorem instructions_natDecisionCallSite_decode {out : Fir.Wasm.Module}
    {g : Fir.Wasm.Function} {L : FirTalos.LabelContext} {kind : DecisionKind} {q : Wasm.Program}
    (hCode : FirTalos.instructions out g L
      (natDecisionCallSiteBody (natDecisionFunction kind).name (natDecisionCmp kind)) = .ok q) :
    ∃ leftIdx rightIdx resIdx i,
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineDecisionLeftLocal = some leftIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineDecisionRightLocal = some rightIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineDecisionResultLocal = some resIdx ∧
      FirTalos.callIndex? out (.declaration (natDecisionFunction kind).name) = some i ∧
      leftIdx ≠ rightIdx ∧
      q = natDecisionCallSiteProgram i leftIdx rightIdx resIdx kind := by
  unfold natDecisionCallSiteBody at hCode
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
  -- Extract rightIdx from h1
  rw [FirTalos.instruction] at h1; dsimp only at h1
  cases hR : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineDecisionRightLocal with
  | none => rw [hR] at h1; cases h1
  | some rightIdx =>
  rw [hR] at h1; cases h1
  -- Extract leftIdx from h2
  rw [FirTalos.instruction] at h2; dsimp only at h2
  cases hL : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineDecisionLeftLocal with
  | none => rw [hL] at h2; cases h2
  | some leftIdx =>
  rw [hL] at h2; cases h2
  -- Extract resIdx from hLast
  rw [FirTalos.instruction] at hLast; dsimp only at hLast
  cases hRes : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineDecisionResultLocal with
  | none => rw [hRes] at hLast; cases hLast
  | some resIdx =>
  rw [hRes] at hLast; cases hLast
  -- Reduce simple instructions h3..h9
  rw [FirTalos.instruction] at h3; simp only [hL, Pure.pure, Except.pure] at h3; cases h3
  rw [FirTalos.instruction] at h4; cases h4
  rw [FirTalos.instruction] at h5; cases h5
  rw [FirTalos.instruction] at h6; simp only [hR, Pure.pure, Except.pure] at h6; cases h6
  rw [FirTalos.instruction] at h7; cases h7
  rw [FirTalos.instruction] at h8; cases h8
  rw [FirTalos.instruction] at h9; cases h9
  -- Decode ifElse
  rw [FirTalos.instruction] at hIf
  obtain ⟨thenP, hThen, hIf⟩ := Linker.bind_ok hIf
  obtain ⟨elseP, hElse, hIf⟩ := Linker.bind_ok hIf
  cases hIf
  -- Decode thenP
  obtain ⟨t1, qt1, ht1, hThen1, rfl⟩ := Linker.instructions_cons hThen
  obtain ⟨t2, qt2, ht2, hThen2, rfl⟩ := Linker.instructions_cons hThen1
  obtain ⟨tCmp, qt3, htCmp, hThen3, rfl⟩ := Linker.instructions_cons hThen2
  obtain ⟨t4, qt4, ht4, hThen4, rfl⟩ := Linker.instructions_cons hThen3
  obtain ⟨t5, qt5, ht5, hThen5, rfl⟩ := Linker.instructions_cons hThen4
  obtain ⟨t6, qt6, ht6, htNil, rfl⟩ := Linker.instructions_cons hThen5
  rw [FirTalos.instructions] at htNil; cases htNil
  rw [FirTalos.instruction] at ht1; simp only [hL, Pure.pure, Except.pure] at ht1; cases ht1
  rw [FirTalos.instruction] at ht2; simp only [hR, Pure.pure, Except.pure] at ht2; cases ht2
  rw [FirTalos.instruction] at ht4; cases ht4
  rw [FirTalos.instruction] at ht5; cases ht5
  rw [FirTalos.instruction] at ht6; simp only [hRes, Pure.pure, Except.pure] at ht6; cases ht6
  -- Decode elseP
  obtain ⟨e1, qe1, he1, hElse1, rfl⟩ := Linker.instructions_cons hElse
  obtain ⟨e2, qe2, he2, hElse2, rfl⟩ := Linker.instructions_cons hElse1
  obtain ⟨eCall, qe3, heCall, hElse3, rfl⟩ := Linker.instructions_cons hElse2
  obtain ⟨e4, qe4, he4, heNil, rfl⟩ := Linker.instructions_cons hElse3
  rw [FirTalos.instructions] at heNil; cases heNil
  rw [FirTalos.instruction] at he1; simp only [hL, Pure.pure, Except.pure] at he1; cases he1
  rw [FirTalos.instruction] at he2; simp only [hR, Pure.pure, Except.pure] at he2; cases he2
  rw [FirTalos.instruction] at he4; simp only [hRes, Pure.pure, Except.pure] at he4; cases he4
  rw [FirTalos.instruction] at heCall
  cases hC : FirTalos.callIndex? out (.declaration (natDecisionFunction kind).name) with
  | none => rw [hC] at heCall; cases heCall
  | some i =>
  rw [hC] at heCall; cases heCall
  have hNeLR : inlineDecisionLeftLocal ≠ inlineDecisionRightLocal := by
    intro h
    have hName : inlineDecisionLeftLocal.name = inlineDecisionRightLocal.name := congrArg FVarId.name h
    exact absurd hName (by decide)
  refine ⟨leftIdx, rightIdx, resIdx, i, rfl, rfl, rfl, rfl, findFVar_ne_of_ne hNeLR hL hR, ?_⟩
  cases kind <;> (rw [natDecisionCmp, FirTalos.instruction] at htCmp; cases htCmp; rfl)

/-- Extract the exact `ExternalOperation` and ABI signature of a `NatDecisionDeclaration`
external import row in `hosted`. -/
private theorem natDecision_external_host {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact} {hosted : HostedArtifact}
    {hosts : Concrete.ResolvedHosts} {l : Nat} {srcImp : Fir.Wasm.Import} {imp : Wasm.ImportDecl} {n : Name}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (typed : NatDecisionDeclaration mod n)
    (priv : PrivatePrimitives mod)
    (same : hosted.symbolic.imports = art.source.imports)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (srcAt : hosted.symbolic.imports[l]? = some srcImp)
    (imported : hosted.adapted.wasmModule.imports[l]? = some imp)
    (key : srcImp.key = .external n) :
    ∃ op : ExternalOperation,
      hosts.env.funcs[l]? = some (externalFn op .uint8) ∧
      op.name = n ∧
      op.isPanicCore = false ∧
      (mod.metaOf op.name).publicIO = false ∧
      op.signature.params.toList = [.tobject, .tobject] ∧
      imp.params.length = 2 ∧
      imp.results.length = 1 := by
  have memSrc : srcImp ∈ art.source.imports := by
    rw [← same]; exact Array.mem_of_getElem? srcAt
  obtain ⟨d, attr, found, ext, emitted⟩ := sourceExternal_of_key accepted compiled memSrc key
  obtain ⟨hNotPanic, _, hParamTys, _, hRetTy⟩ := typed d found attr ext
  have hPrivN : (mod.metaOf n).publicIO = false := priv n d found attr ext hNotPanic
  have hDName : d.name = n := by
    have hK := (Fir.Wasm.externalImport_names emitted).1
    rw [key] at hK
    exact (Fir.Wasm.ImportKey.external.inj hK).symm
  -- Unpack `Fir.Wasm.externalImport d = .ok srcImp`
  unfold Fir.Wasm.externalImport at emitted
  obtain ⟨sig, hSig, hImpEq⟩ := Linker.bind_ok emitted
  cases hImpEq
  -- Determine `sig = { params := #[.tobject, .tobject], results := #[.uint8] }`
  have hSigEq : sig = { params := #[.tobject, .tobject], results := #[.uint8] } := by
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
    have hRsEq : rs = #[.uint8] := by
      have hAbiR := Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type (.scalar .uint8) hRetTy
      unfold Fir.Wasm.resultKinds at hRs
      simp only [hAbiR, Fir.Wasm.impureTypeToAbiKind?,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at hRs
      cases hRs; rfl
    rw [hPsEq, hRsEq]
  obtain ⟨types, resKind?, host, hTypes, hResEq, _, hHostAt, hFnEq⟩ :=
    resolveHostsIn_external_at resolved srcAt key
  have hResKind : resKind? = some .uint8 := by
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

/-- Bridge a routed `Linker.table` hit at ANY of the 6 `Nat`/`Int` decision imports
into a `Linking.Operation` over ANY `ScalarStore` (serving both `HostedStoreRel` and `RoomStore`).
The premises are about this name only. -/
theorem natDecision_operation_of_code {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact} {hosted : HostedArtifact}
    {before : Fir.Wasm.Module} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : Concrete.ResolvedHosts} {c : Linker.Code} {ρ : Nat → Nat} {g : Nat}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {V : Type} {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {j l : Nat} {srcImp : Fir.Wasm.Import} {imp : Wasm.ImportDecl} {q : Wasm.Program} {n : Name}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (typed : NatDecisionDeclaration mod n)
    (priv : PrivatePrimitives mod)
    (d : Decoded art.linked art.bytes rows decoded)
    (same : hosted.symbolic.imports = art.source.imports)
    (base : before.imports = (BinaryNames.prepare art.source).imports)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hTarget : c (.declaration n) = natDecisionTargetCode n)
    (cleanDec : ∀ kind : DecisionKind, n = natDecisionDecl kind → ∀ f ∈ before.functions,
      .declaration n ∈ Linker.targets f.body → NatDecisionLocalsDisjoint f)
    (store : ScalarStore
      (canonicalLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (linkedReportFinish art.linked) (scalarExternalTarget mod))
      (linkedReportFinish art.linked) g R ends)
    (low : ∀ {a b}, R a b → heapBase ≤ a.host.runtime.heap.heapCursor)
    (hit : (Linker.table before art.linked c ρ).code j l q)
    (srcAt : hosted.symbolic.imports[l]? = some srcImp)
    (imported : hosted.adapted.wasmModule.imports[l]? = some imp)
    (key : srcImp.key = .external n)
    (hDec : IsNatDecisionDecl n) :
    Linking.Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R
      view full ends ((Linker.table before art.linked c ρ).shape j) l q := by
  have srcAtArt : art.source.imports[l]? = some srcImp := by rw [← same]; exact srcAt
  obtain ⟨op, hHost, hOpName, hNotPanic, hPriv, hOpParams, hPLen, hRLen⟩ :=
    natDecision_external_host accepted compiled typed priv same resolved srcAt imported key
  have hShips := compiled_natDecision_ships compiled
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hEmitted : FirTalos.ExecSteps.Emitted (translated art.linked rows) := translated_emitted d
  rcases hDec with ⟨kind, rfl⟩ | ⟨kind, rfl⟩
  · -- Inline `Nat.decEq` / `Nat.decLt` / `Nat.decLe` call site
    obtain ⟨f, gf, t, L, atF, memG, placed, hCallS, calls, hCode⟩ := hit
    have extAt : FirTalos.findImportTarget? before (.declaration (natDecisionDecl kind)) = some l := by
      have pAt := compiled_prepared_external_import_index compiled srcAtArt key
      unfold FirTalos.findImportTarget? at pAt ⊢; rw [base]; exact pAt
    cases target_of_external_slot extAt hCallS
    rw [hTarget, natDecisionTargetCode_nat,
      show Linker.regl ρ (natDecisionCallSiteBody (natDecisionFunction kind).name (natDecisionCmp kind)) =
        natDecisionCallSiteBody (natDecisionFunction kind).name (natDecisionCmp kind) by
        rw [← natDecisionTargetCode_nat]; exact natDecisionTargetCode_still (.inl ⟨kind, rfl⟩) ρ] at hCode
    obtain ⟨leftIdx, rightIdx, resIdx, i, hL, hR, hRes, hCallIdx, hNeLR, rfl⟩ :=
      instructions_natDecisionCallSite_decode hCode
    obtain ⟨kFn, adaptedFn, atIndex, memFn, nameEq, adaptFn, funcAt⟩ :=
      decoded_func_of_callIndex d hCallIdx
    obtain ⟨⟨hCore⟩, idx', fn', hIdx', hAdaptOrig', funcAt'⟩ :=
      natDecisionCoreInstalled_of_decoded compiled d ⟨kFn, memFn, nameEq⟩
    cases Option.some.inj (hCallIdx.symm.trans hIdx')
    cases Option.some.inj (funcAt.symm.trans funcAt')
    -- Compute shape and scratch-local bounds from `cleanDec`
    obtain ⟨_, _, _, hFindG⟩ := Linker.find_name d.valid memG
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
    have hCleanF := cleanDec kind rfl f (Array.mem_of_getElem? atF) calls
    have hNoL : ∀ e ∈ f.params.toList ++ f.locals.toList, e.1 ≠ inlineDecisionLeftLocal := fun e he =>
      (List.mem_append.mp he).elim (fun h => (hCleanF.1 e (Array.mem_toList_iff.mp h)).1)
        (fun h => (hCleanF.2 e (Array.mem_toList_iff.mp h)).1)
    have hNoR : ∀ e ∈ f.params.toList ++ f.locals.toList, e.1 ≠ inlineDecisionRightLocal := fun e he =>
      (List.mem_append.mp he).elim (fun h => (hCleanF.1 e (Array.mem_toList_iff.mp h)).2.1)
        (fun h => (hCleanF.2 e (Array.mem_toList_iff.mp h)).2.1)
    have hNoRes : ∀ e ∈ f.params.toList ++ f.locals.toList, e.1 ≠ inlineDecisionResultLocal := fun e he =>
      (List.mem_append.mp he).elim (fun h => (hCleanF.1 e (Array.mem_toList_iff.mp h)).2.2)
        (fun h => (hCleanF.2 e (Array.mem_toList_iff.mp h)).2.2)
    have hLeftGe : f.params.size + f.locals.size ≤ leftIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq hNoL hL
    have hRightGe : f.params.size + f.locals.size ≤ rightIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq hNoR hR
    have hResGe : f.params.size + f.locals.size ≤ resIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq hNoRes hRes
    have hLeftLt : leftIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hL
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this
      exact this
    have hRightLt : rightIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hR
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this
      exact this
    have hResLt : resIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hRes
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this
      exact this
    rw [hShape]
    exact operation_natDecision_inline_scalarStore store hClosed hEmitted hCore hAdaptOrig'
      funcAt imported hPLen hRLen hHost hOpName hNotPanic hPriv hOpParams rfl rfl
      hLeftGe (by dsimp only; omega) hRightGe (by dsimp only; omega)
      hResGe (by dsimp only; omega) hNeLR
  · -- Direct `Int.decEq` / `Int.decLt` / `Int.decLe` call
    rw [natDecisionTargetCode_int] at hTarget
    obtain ⟨i, rfl, hCallIdx⟩ :=
      compiled_prepared_external_call_hit_at compiled base srcAtArt key hit hTarget
    obtain ⟨kFn, adaptedFn, atIndex, memFn, nameEq, adaptFn, funcAt⟩ :=
      decoded_func_of_callIndex d hCallIdx
    obtain ⟨⟨hCore⟩, idx', fn', hIdx', hAdaptOrig', funcAt'⟩ :=
      intDecisionCoreInstalled_of_decoded compiled d ⟨kFn, memFn, nameEq⟩
    cases Option.some.inj (hCallIdx.symm.trans hIdx')
    cases Option.some.inj (funcAt.symm.trans funcAt')
    exact operation_intDecision_scalarStore store low hClosed hEmitted hCore hAdaptOrig'
      funcAt imported hRLen hHost hOpName hNotPanic hPriv hOpParams rfl rfl

/-- `natDecision_operation_of_code` for a module whose external declarations are all decisions. -/
theorem natDecision_operationAt {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact} {hosted : HostedArtifact}
    {before : Fir.Wasm.Module} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : Concrete.ResolvedHosts} {c : Linker.Code} {ρ : Nat → Nat} {g : Nat}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {V : Type} {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {j l : Nat} {srcImp : Fir.Wasm.Import} {imp : Wasm.ImportDecl} {q : Wasm.Program} {n : Name}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (typed : NatDecisionDeclarations mod)
    (priv : PrivateScalarImports mod)
    (d : Decoded art.linked art.bytes rows decoded)
    (same : hosted.symbolic.imports = art.source.imports)
    (base : before.imports = (BinaryNames.prepare art.source).imports)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (decRes : NatDecisionCodeResolved c)
    (cleanDec : NatDecisionCallersClean before)
    (store : ScalarStore
      (canonicalLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (linkedReportFinish art.linked) (scalarExternalTarget mod))
      (linkedReportFinish art.linked) g R ends)
    (low : ∀ {a b}, R a b → heapBase ≤ a.host.runtime.heap.heapCursor)
    (hit : (Linker.table before art.linked c ρ).code j l q)
    (srcAt : hosted.symbolic.imports[l]? = some srcImp)
    (imported : hosted.adapted.wasmModule.imports[l]? = some imp)
    (key : srcImp.key = .external n)
    (hDec : IsNatDecisionDecl n) :
    Linking.Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R
      view full ends ((Linker.table before art.linked c ρ).shape j) l q := by
  have srcAtArt : art.source.imports[l]? = some srcImp := by rw [← same]; exact srcAt
  rcases decRes n hDec with hUnchanged | hTarget
  · -- Unchanged: impossible because `n` is absent from `art.linked.functions`
    obtain ⟨_, _, idx⟩ := compiled_prepared_external_call_hit_at compiled base srcAtArt key hit hUnchanged
    obtain ⟨_, _, _, mem, eq, _⟩ := decoded_func_of_callIndex d idx
    obtain ⟨decl, attr, found, extVal, _⟩ :=
      sourceExternal_of_key accepted compiled (Array.mem_of_getElem? srcAtArt) key
    exact (typed.absent compiled n ⟨decl, found, attr, extVal⟩ _ mem eq).elim
  · refine natDecision_operation_of_code accepted compiled (typed n) priv.primitives d same base resolved hTarget ?_
      store low hit srcAt imported key hDec
    rintro kind rfl f mem calls
    refine cleanDec f mem kind ?_ calls
    have extAt : FirTalos.findImportTarget? before (.declaration (natDecisionDecl kind)) = some l := by
      have pAt := compiled_prepared_external_import_index compiled srcAtArt key
      unfold FirTalos.findImportTarget? at pAt ⊢; rw [base]; exact pAt
    obtain ⟨lt, mAt, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp (by
      simpa [FirTalos.findImportTarget?] using extAt)
    exact Array.any_eq_true'.mpr ⟨before.imports[l], Array.getElem_mem lt, mAt⟩

/-! ### 5.5 Warm layout, constants kept, and mixed operations (all 6 decisions + core + caches) -/

theorem ConstantsKept.of_natDecision {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (h : FirTalos.hostedBackend.compile mod.program entries = .ok hosted)
    (accepted : Accepted mod entry) (typed : NatDecisionDeclarations mod) :
    ConstantsKept art hosted := by
  obtain ⟨source, lower, routed⟩ := hostedCompile_lower_and_route h
  cases Except.ok.inj ((compileBinaryArtifact_source compiled).symm.trans lower)
  refine .of_route routed (external_slots_defined compiled ?_)
  intro i mem n key
  obtain ⟨d, attr, found, ext, _⟩ := sourceExternal_of_key accepted compiled mem key
  exact typed.absent compiled n ⟨d, found, attr, ext⟩

theorem warm_natDecision_families {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact}
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (accepted : Accepted mod entry)
    (ops : ∀ i ∈ art.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op) :
    WarmFamilies (ExternalDecl mod) art.source := by
  intro i mem
  cases key : i.key with
  | runtime op => exact .inl ⟨op, rfl, ops i mem op key⟩
  | external n =>
    obtain ⟨d, attr, found, val, _⟩ := sourceExternal_of_key accepted compiled mem key
    exact .inr ⟨n, rfl, d, found, attr, val⟩

theorem WarmImports.natDecision_falls {mod : Spec.Module} {entries : Array Name}
    {art : BinaryArtifact} {hosted : HostedArtifact} {before : Fir.Wasm.Module}
    {p s : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g : Nat}
    (imports : WarmImports art hosted before)
    (typed : NatDecisionDeclarations mod)
    (ops : WarmFamilies (ExternalDecl mod) art.source)
    (placed : CoreCachePlaced entries art p s d c ρ g)
    (decRes : NatDecisionCodeResolved c) :
    ∀ t k, FirTalos.callIndex? before t = some k → k < before.imports.size →
      Linker.Falls (c t) ∧ c t ≠ [] := by
  have classified : WarmFamilies (ExternalDecl mod) before := by
    intro i mem; rw [imports.base] at mem; exact ops.prepared i mem
  refine externalImports_falls_for (Ext := ExternalDecl mod) (D := WarmFamily) classified ?_ ?_
  · intro op one
    rcases one with core | cache
    · exact placed.falls op core
    rcases placed.caches op cache with same | ⟨f, ⟨_, _, _, _, _, _, _, code⟩, _⟩
    · rw [same]; exact ⟨by simp [Linker.Falls, Linker.flows, Linker.flowsOne], by simp⟩
    · rw [code]; exact ⟨by simp [Linker.Falls, Linker.flows, Linker.flowsOne], by simp⟩
  · rintro n ⟨decl, found, attr, ext⟩ _ _
    have hDec : IsNatDecisionDecl n := (typed n decl found attr ext).2.1
    rcases decRes n hDec with hSame | hTarget
    · rw [hSame]; exact ⟨by simp [Linker.Falls, Linker.flows, Linker.flowsOne], by simp⟩
    · rw [hTarget]; exact natDecisionTargetCode_falls hDec

theorem WarmImports.natDecision_layout {mod : Spec.Module} {entries : Array Name}
    {art : BinaryArtifact} {hosted : HostedArtifact} {R : Fir.Wasm.Module}
    {p s : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g : Nat}
    (imports : WarmImports art hosted R)
    (ok : compileBinaryArtifact mod.program entries = .ok art)
    (typed : NatDecisionDeclarations mod)
    (ops : WarmFamilies (ExternalDecl mod) art.source)
    (hier : ∀ n ∈ Renaming.externals art.source, ¬ ExternalNames.Flat n)
    (fresh : ∀ n, ExternalDecl mod n → ∀ f ∈ art.source.functions,
      n ≠ BinaryNames.reference art.source f.name)
    (routed : CachedExport.route (BinaryNames.prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName) = .ok R)
    (unchanged : WarmUnchanged art entries)
    (placed : CoreCachePlaced entries art p s d c ρ g)
    (decRes : NatDecisionCodeResolved c) :
    Linker.Layout R art.linked c ρ ∧ Linker.GetTagCallersClean R := by
  obtain ⟨m, low, valid, _⟩ := Renaming.compiled_separate ok
  cases Except.ok.inj ((compileBinaryArtifact_source ok).symm.trans low)
  have rows := FirTalos.Routed.prepared_rows routed
  constructor
  · have through := routed_kept ok ops hier fresh routed unchanged placed.install placed.front
    have step (f : Fir.Wasm.Function) (mem : f ∈ R.functions) :
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ art.linked.functions, g.name = f.name) →
          ∃ g ∈ art.linked.functions, Linker.Placed c ρ f g) := by
      obtain ⟨g, atG, k⟩ := through f mem
      obtain ⟨stays, kept⟩ := placed.shape g atG (by rw [k.name]; exact rows.free f mem)
      rw [k.name] at stays kept
      refine ⟨stays, fun found => ?_⟩
      obtain ⟨h, atH, hPlaced⟩ := kept found
      exact ⟨h, atH, hPlaced.afterKeep k⟩
    exact ⟨fun f mem => (step f mem).2, fun f mem => (step f mem).1,
      rows.emitted fun _ mem => FirTalos.Linker.Stability.prepared_emitted low mem,
      fun _ _ t _ => WarmImports.natDecision_falls imports typed ops placed decRes t,
      (CompilerImports.compileBinaryArtifact_success_has_closed_encoded_module _ _ _ ok).1⟩
  obtain ⟨p', d', s', out, install, front, plan⟩ := compiled_plan ok
  have through := routed_kept ok ops hier fresh routed unchanged install front
  obtain ⟨_, _, _, validS⟩ := front
  intro f mem calls
  have has : .getTag ∈ (BinaryNames.prepare art.source).runtimeOperations := by
    cases rows.kind f mem with
    | base m0 => exact getTag_mem_of_target valid m0 calls
    | load name slot kind e body =>
      rw [body] at calls
      simp [CachedExport.loadBody, Linker.targets, Linker.targetsOne] at calls
    | evaluator f0 m0 y _ eq =>
      rw [eq] at calls
      exact getTag_mem_of_target valid m0 calls
  obtain ⟨g, gMem, kept⟩ := through f mem
  have gHit : .runtime .getTag ∈ Linker.targets g.body := by
    rw [kept.body, Linker.subst_keep]; exact calls
  obtain ⟨rest, first⟩ := getTag_first (art := art) entries has
  rw [first] at plan
  exact kept_disjoint kept (FirTalos.Linker.getTagCallersClean_of_plan validS plan g gMem gHit)

/-- Combined reporting + bounded operations on the single routed table for ALL 6
`Nat`/`Int` decision primitives together with all core operations and cached constants. -/
theorem WarmImports.mixed_natDecision {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {art : BinaryArtifact} {hosted : HostedArtifact} {before : Fir.Wasm.Module}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {hosts : Concrete.ResolvedHosts}
    {p s : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ : Nat}
    (imports : WarmImports art hosted before)
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (typed : NatDecisionDeclarations mod)
    (priv : PrivateScalarImports mod)
    (dec : Decoded art.linked art.bytes rows decoded)
    (placed : CoreCachePlaced entries art p s d c ρ g₀)
    (decRes : NatDecisionCodeResolved c)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (cleanTag : Linker.GetTagCallersClean before)
    (cleanDec : NatDecisionCallersClean before)
    (ops : WarmFamilies (ExternalDecl mod) art.source)
    (init : TargetInit) (slots : List Name) :
    let tgt := canonicalLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
      (linkedReportFinish art.linked) (scalarExternalTarget mod)
    PinnedInstanceOperationsAt before art hosted c ρ rows hosts tgt init slots ∧
      PinnedRoomOperationsWarmAt before art hosted c ρ rows hosts tgt init slots := by
  intro tgt
  have classify : ∀ {k : Nat} {i : Fir.Wasm.Import}, hosted.symbolic.imports[k]? = some i →
      (∃ op, i.key = .runtime op ∧ ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)) ∨
        ∃ n, i.key = .external n ∧ ExternalDecl mod n := by
    intro k i at_
    rw [imports.same] at at_
    exact ops i (Array.mem_of_getElem? at_)
  constructor
  · intro g heap reading writing allocating j l imp q hit imported
    obtain ⟨srcImp, srcAt, _, _, _⟩ := import_of_adapted_at imported
    rcases classify srcAt with ⟨op, key, one⟩ | ⟨name, key, ext⟩
    · exact Operation.pin resolved srcAt imported
        (imports.reporting compiled dec placed heap resolved cleanTag hit imported srcAt key one
          reading writing allocating)
    · obtain ⟨decl, found, attr, extVal⟩ := ext
      exact natDecision_operationAt accepted compiled typed priv dec imports.same imports.base
        resolved decRes cleanDec (ScalarStore.sized scalarStore_resident)
        (fun rel => Nat.le_trans rel.1.rel.startBase rel.1.rel.startLe)
        hit srcAt imported key (typed name decl found attr extVal).2.1
  · intro g heap reading writing allocating j l imp q hit imported
    obtain ⟨srcImp, srcAt, _, _, _⟩ := import_of_adapted_at imported
    rcases classify srcAt with ⟨op, key, one⟩ | ⟨name, key, ext⟩
    · exact Operation.pin_bounded resolved srcAt imported
        (imports.bounded compiled dec placed heap resolved cleanTag hit imported srcAt key one
          reading writing allocating)
    · obtain ⟨decl, found, attr, extVal⟩ := ext
      exact bounded_operation imported
        (natDecision_operationAt accepted compiled typed priv dec imports.same imports.base
          resolved decRes cleanDec (ScalarStore.sized scalarStore_room)
          (fun rel => Nat.le_trans rel.1.rel.1.startBase rel.1.rel.1.startLe)
          hit srcAt imported key (typed name decl found attr extVal).2.1)

/-- Single routed placement for ALL 6 `Nat`/`Int` decision primitives + core ops + cached constants. -/
theorem warm_natDecision_placement {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (typed : NatDecisionDeclarations mod)
    (priv : PrivateScalarImports mod)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)
    (unchanged : WarmUnchanged artifact.artifact entries) :
    let a := artifact.artifact
    let b := h.artifact
    let tgt := canonicalLiveTarget mod (ClosureTables.ofModule b.symbolic)
      (linkedReportFinish a.linked) (scalarExternalTarget mod)
    SupportedExternalKeys (ExternalDecl mod) a.source ∧
    ∃ R c ρ d, MixedParts artifact h R ∧ Linker.Layout R a.linked c ρ ∧
      FloorLinked (BinaryNames.prepare a.source) a.linked d c ρ ∧
      ∀ {rows decoded hosts}, Decoded a.linked a.bytes rows decoded →
        resolveHostsIn (.lists CallGuard.strict) b.symbolic = .ok hosts →
        ∀ init slots,
          PinnedInstanceOperationsAt R a b c ρ rows hosts tgt init slots ∧
          PinnedRoomOperationsWarmAt R a b c ρ rows hosts tgt init slots := by
  intro a b tgt
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨R, link⟩ := FirTalos.Routed.RoutedLink.compiled (entry := entry) compiled h
  have imports := WarmImports.compiled compiled h.compiled link
  have families := warm_natDecision_families compiled accepted ops
  constructor
  · intro i mem
    rcases families i mem with ⟨op, key, _⟩ | ext
    · exact .inl ⟨op, key⟩
    · exact .inr ext
  have hier : ∀ n ∈ Renaming.externals a.source, ¬ ExternalNames.Flat n := by
    intro n mem
    obtain ⟨i, atI, decl⟩ := Renaming.mem_externals.mp mem
    have key : i.key = .external n := by
      cases eq : i.key <;> simp [Fir.Wasm.Import.declaration?, eq] at decl ⊢
      exact decl
    obtain ⟨d, found, attr, ext⟩ := families.external atI key
    exact (typed n d found attr ext).2.1.not_flat
  have fresh : ∀ n, ExternalDecl mod n → ∀ f ∈ a.source.functions,
      n ≠ BinaryNames.reference a.source f.name := by
    rintro n ⟨d, found, attr, external⟩
    exact external_fresh (mod := mod) compiled n d attr found external
  obtain ⟨p, s, d, c, ρ, g, placed, decRes, _, a2, a3, c12, _, _, hB2, hKept12, hDec12, hImp12⟩ :=
    compiled_core_caches_natDecision compiled
  obtain ⟨layout, cleanTag⟩ :=
    WarmImports.natDecision_layout imports compiled typed families hier fresh link.routed unchanged placed decRes
  have cleanDec :=
    natDecisionCallersClean_of_routed compiled families hier fresh link.routed imports.base
      unchanged placed.install placed.front hB2 hKept12 hDec12 hImp12
  exact ⟨R, c, ρ, d,
    MixedParts.of_link artifact h link (ConstantsKept.of_natDecision compiled h.compiled accepted typed),
    layout, placed.floor,
    fun dec resolved init slots =>
      WarmImports.mixed_natDecision imports accepted compiled typed priv dec placed decRes resolved
        cleanTag cleanDec families init slots⟩

end OperationBridges

/-! ## 6. Witness Transfer & End-to-End `MeetsContract binaryModel` -/

section EndToEndContract

open FirTalos.Binary.ExternalEmbedding
open private bind_eq bindList from Fir.LeanIR.Spec.OwnershipParams

/-! ### 6.1 `CanonicalArgsAt` and `canonicalLiveTarget` bridges -/

/-- Per-call canonicality hypothesis on `MemRel true` heaps at a fixed
linked heap start `start`: every concrete `.word32` argument of a live,
well-formed, typed call satisfies `CanonicalNatOperand` and
`CanonicalIntOperand` (vacuously true for immediate tagged `Nat`/`Int`
operands, and satisfied by every canonical resident heap `BigNat`/`BigInt`). -/
def CanonicalArgsAt (mod : Spec.Module) (tables : ClosureTables) (start : Nat) : Prop :=
  ∀ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (s : MemoryState)
    (am : AddrMap) (args : Array ConcreteValue),
    q.wellFormed mod → q.typed h = true → LiveArgs h q.args →
    MemRel true tables h s am → TraceRel (SpecValueRel am) args q.args →
    ∀ w ∈ args, ∀ x, w = .word32 x →
      CanonicalNatOperand start s x ∧ CanonicalIntOperand start s x

theorem CanonicalArgsAt.oracleRel {mod : Spec.Module} {tables : ClosureTables} {start : Nat}
    {o : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (canon : CanonicalArgsAt mod tables start)
    (rel : OracleRel mod (MemRel true tables) o tgt) :
    OracleRel mod (MemRel true tables) o (canonicalLiveTarget mod tables start tgt) := by
  intro q h s am args w wf typed live mem vals
  have ok : CanonicalLiveCall mod tables start q.name args s :=
    ⟨⟨q, h, am, rfl, wf, live, mem, vals⟩, canon q h s am args wf typed live mem vals⟩
  simpa only [canonicalLiveTarget, ok, ↓reduceIte] using rel q h s am args w wf typed live mem vals

theorem CanonicalArgsAt.frugal {mod : Spec.Module} {tables : ClosureTables} {start : Nat}
    {o : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (canon : CanonicalArgsAt mod tables start)
    (cost : Frugal mod (MemRel true tables) o tgt) :
    Frugal mod (MemRel true tables) o (canonicalLiveTarget mod tables start tgt) := by
  intro q h s am args w wf typed live mem vals
  have ok : CanonicalLiveCall mod tables start q.name args s :=
    ⟨⟨q, h, am, rfl, wf, live, mem, vals⟩, canon q h s am args wf typed live mem vals⟩
  simpa only [canonicalLiveTarget, ok, ↓reduceIte] using cost q h s am args w wf typed live mem vals

/-- Immediate tagged words are unconditionally canonical for both `readNatural`
and `readInteger` (both readers reject immediate-tagged words). -/
theorem canonicalOperand_of_encodeImmediate (start : Nat) (s : MemoryState)
    (n : Nat) (bound : n ≤ WordSize.bits32.maxTaggedPayload) :
    CanonicalNatOperand start s (Word32.encodeImmediate n bound) ∧
    CanonicalIntOperand start s (Word32.encodeImmediate n bound) := by
  have hCls : (Word32.encodeImmediate n bound).classify = .immediate :=
    Word32.classify_encodeImmediate n bound
  constructor
  · intro m hRead
    unfold readNatural at hRead
    rw [hCls] at hRead
    cases hRead
  · intro z hRead
    unfold readInteger at hRead
    rw [hCls] at hRead
    cases hRead

/-- When every well-formed typed call in `mod` passes immediate tagged operands
(no heap-allocated `BigNat`/`BigInt` arguments), `CanonicalArgsAt` holds
unconditionally for every `tables` and `start`. -/
theorem CanonicalArgsAt.of_immediate {mod : Spec.Module}
    (tables : ClosureTables) (start : Nat)
    (imm : ∀ (q : Spec.Request .bits32) (h : Spec.Heap .bits32),
      q.wellFormed mod → q.typed h = true →
      ∀ v ∈ q.args, ∃ n bound, v = .object (.tagged n bound)) :
    CanonicalArgsAt mod tables start := by
  intro q h s am args wf hTyped _ _ vals w hw x hW
  obtain ⟨i, hi, hEqW⟩ := Array.getElem_of_mem hw
  have hV := vals.2 i hi (by rw [← vals.1]; exact hi)
  obtain ⟨n, bound, hTag⟩ := imm q h wf hTyped (q.args[i]'(by rw [← vals.1]; exact hi))
    (Array.getElem_mem _)
  rw [hEqW, hW, hTag] at hV
  cases hV
  exact canonicalOperand_of_encodeImmediate start s n bound

/-! ### 6.2 Witness transfer for `Nat`/`Int` decision primitives -/

private theorem chargeList_mem_le {xs : List (Spec.HeapCell .bits32)} {i : Nat}
    {c : Spec.HeapCell .bits32} (hAt : xs[i]? = some c) :
    Contract.objectBytes c.object ≤
      xs.foldl (fun total cell => total + Contract.objectBytes cell.object) 0 := by
  have hFold : ∀ (ys : List (Spec.HeapCell .bits32)) (acc : Nat),
      ys.foldl (fun total cell => total + Contract.objectBytes cell.object) acc =
      acc + (ys.map fun cell => Contract.objectBytes cell.object).sum := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons y ys ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hFold, Nat.zero_add]
  induction xs generalizing i with
  | nil => simp at hAt
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
      subst hAt
      simp only [List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hAt
      have hRest := ih hAt
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem chargeList_two_le {xs : List (Spec.HeapCell .bits32)} {i j : Nat}
    {c d : Spec.HeapCell .bits32} (hNe : i ≠ j)
    (hI : xs[i]? = some c) (hJ : xs[j]? = some d) :
    Contract.objectBytes c.object + Contract.objectBytes d.object ≤
      xs.foldl (fun total cell => total + Contract.objectBytes cell.object) 0 := by
  have hFold : ∀ (ys : List (Spec.HeapCell .bits32)) (acc : Nat),
      ys.foldl (fun total cell => total + Contract.objectBytes cell.object) acc =
      acc + (ys.map fun cell => Contract.objectBytes cell.object).sum := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons y ys ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hFold, Nat.zero_add]
  have hMemSum : ∀ (ys : List (Spec.HeapCell .bits32)) (k : Nat) (e : Spec.HeapCell .bits32),
      ys[k]? = some e →
      Contract.objectBytes e.object ≤ (ys.map fun cell => Contract.objectBytes cell.object).sum := by
    intro ys
    induction ys with
    | nil => intro _ _ h; simp at h
    | cons y ys ih =>
      intro k e h
      cases k with
      | zero => simp at h; subst h; simp
      | succ k => simp at h; have := ih k e h; simp; omega
  induction xs generalizing i j with
  | nil => simp at hI
  | cons y ys ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hNe
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hI
        simp only [List.getElem?_cons_succ] at hJ
        subst hI
        have hR := hMemSum ys j d hJ
        simp only [List.map_cons, List.sum_cons]
        omega
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_succ] at hI
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hJ
        subst hJ
        have hR := hMemSum ys i c hI
        simp only [List.map_cons, List.sum_cons]
        omega
      | succ j =>
        simp only [List.getElem?_cons_succ] at hI hJ
        have hRest := ih (fun h => hNe (congrArg Nat.succ h)) hI hJ
        simp only [List.map_cons, List.sum_cons]
        omega

private theorem heapBytes_one_le {h : Spec.Heap .bits32} {i : Nat} {c : Spec.HeapCell .bits32}
    (hAt : h[i]? = some c) :
    Contract.objectBytes c.object ≤ Contract.heapBytes h := by
  unfold Contract.heapBytes
  rw [← Array.foldl_toList]
  exact chargeList_mem_le (by simpa using hAt)

private theorem heapBytes_two_le {h : Spec.Heap .bits32} {i j : Nat}
    {c d : Spec.HeapCell .bits32} (hNe : i ≠ j)
    (hI : h[i]? = some c) (hJ : h[j]? = some d) :
    Contract.objectBytes c.object + Contract.objectBytes d.object ≤ Contract.heapBytes h := by
  unfold Contract.heapBytes
  rw [← Array.foldl_toList]
  exact chargeList_two_le hNe (by simpa using hI) (by simpa using hJ)

private def mkPersistLeafCell (c : Spec.HeapCell .bits32) : Spec.HeapCell .bits32 :=
  { c with rc := 0, persistent := true, frozen := false, live := true }

private theorem leafObject_fields (obj : Spec.HeapObject .bits32)
    (hLeaf : (∃ n, obj = .natural n) ∨ (∃ z, obj = .integer z)) :
    obj.fields = #[] := by
  rcases hLeaf with ⟨n, rfl⟩ | ⟨z, rfl⟩ <;> rfl

private theorem leafObject_known {closures : List (Name × Array AbiKind)}
    (obj : Spec.HeapObject .bits32)
    (hLeaf : (∃ n, obj = .natural n) ∨ (∃ z, obj = .integer z)) :
    Contract.Known closures obj := by
  rcases hLeaf with ⟨n, rfl⟩ | ⟨z, rfl⟩ <;> exact trivial

private theorem observe_nat_or_int_val {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (hVal : (∃ n b, v = .object (.tagged n b)) ∨
      ∃ l c, v = .object (.heap l) ∧ h[l]? = some c ∧ c.live = true ∧
        ((∃ n, c.object = .natural n) ∨ (∃ z, c.object = .integer z))) :
    ∃ ov, Spec.observe h v = .ok ov := by
  rcases hVal with ⟨n, b, rfl⟩ | ⟨l, c, rfl, hAt, hLive, hObj⟩
  · exact ⟨.tagged n, by simp [Spec.observe, Spec.observeAt]⟩
  · have hPos : 0 < h.size := Nat.lt_of_le_of_lt (Nat.zero_le l) (Array.getElem?_eq_some_iff.mp hAt).1
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPos)
    rcases hObj with ⟨n, hObj⟩ | ⟨z, hObj⟩
    · refine ⟨.natural n, ?_⟩
      simp [Spec.observe, hd, Spec.observeAt, Spec.live, hAt, hLive, Spec.need, Spec.ensure,
        hObj, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · refine ⟨.integer z, ?_⟩
      simp [Spec.observe, hd, Spec.observeAt, Spec.live, hAt, hLive, Spec.need, Spec.ensure,
        hObj, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem same_leaf_val {hSmall h : Spec.Heap .bits32}
    {vSmall v : Spec.Value .bits32}
    (hCase : (∃ n b, vSmall = .object (.tagged n b) ∧ v = .object (.tagged n b)) ∨
      ∃ i l cSmall c, vSmall = .object (.heap i) ∧ v = .object (.heap l) ∧
        hSmall[i]? = some cSmall ∧ h[l]? = some c ∧
        cSmall.live = true ∧ c.live = true ∧ cSmall.object = c.object ∧
        c.object.fields = #[]) :
    Same hSmall h vSmall v := by
  rcases hCase with ⟨n, b, rfl, rfl⟩ | ⟨i, l, cSmall, c, rfl, rfl, hS, hH, hLS, hLH, hObj, hF⟩
  · exact .tagged n b b
  · refine .heap hS hH hLS hLH ?_ ?_
    · rw [hObj]
    · intro k u w hu _; rw [hObj, hF] at hu; simp at hu

private theorem specValueRel_of_heapRel {tables : ClosureTables}
    {h : Spec.Heap .bits32} {mem : MemoryState} {am : AddrMap}
    (hRel : HeapRel tables h mem am)
    {v : Spec.Value .bits32}
    (hVal : (∃ n b, v = .object (.tagged n b)) ∨
      ∃ i c, v = .object (.heap i) ∧ h[i]? = some c ∧ c.live = true) :
    ∃ cv, SpecValueRel am cv v := by
  rcases hVal with ⟨n, b, rfl⟩ | ⟨i, c, rfl, hAt, hLive⟩
  · exact ⟨.word32 (Word32.encodeImmediate n b), .tagged n b⟩
  · obtain ⟨addr, hMap, hCls, _⟩ := hRel.live i c hAt hLive
    exact ⟨.word32 addr, SpecValueRel.heap i addr hMap hCls⟩

/-- Construct a 0-, 1-, or 2-cell persistent heap representing a typed, live
`Nat`/`Int` decision request `q` on `h` with `heapBytes h ≤ floorBytes`,
recover the target answer via `binaryHostRel_represents` + `hosts.related`,
and transport it back to `h` via `hosts.interprets` + `prims.pure`, which needs
that `h` is the memory of a call of the machine. -/
private theorem natDecision_witness_answer
    {mod : Spec.Module} {entry : Name}
    {art : BinaryArtifact} {prims : Primitives} {other : Spec.ExternalOracle .bits32}
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {w : Nat}
    {globals trace} {caller : Spec.Roots} {o : Spec.OpenSlots}
    (typed : NatDecisionDeclarations mod) (accepted : Accepted mod entry)
    (priv : PrivateScalarImports mod)
    (hosts : Hosts mod prims (binaryHostRel art) other (scalarExternalTarget mod))
    (hCall : Spec.CallState mod ⟨h, globals, w, trace⟩ caller q o)
    (wf : q.wellFormed mod) (hPriv : q.publicIO = false)
    (hTyped : q.typed h = true) (hLive : LiveArgs h q.args)
    (hObjWF : ∀ (l : Nat) (c : Spec.HeapCell .bits32), h[l]? = some c → c.live = true → Spec.ObjectWF mod c.object)
    (hSmallBytes : Contract.heapBytes h ≤ floorBytes) :
    ∃ (b : UInt8) (k' : Spec.Heap .bits32),
      scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 b)) h w none ∧
      other q h w = .ok (.scalar (.uint8 b)) k' w none := by
  have wf0 := wf
  obtain ⟨_, d, found, ext, paramsEq, resultEq, pubEq, modeEq, env, bound⟩ := wf
  obtain ⟨hNotPanic, hDec, hParamTypes, hBorrow, hRet⟩ := typed q.name d found q.attr ext
  have hResEq : q.result = .scalar .uint8 := Option.some.inj (resultEq.symm.trans hRet)
  have hParamLen : q.params.size = 2 := by
    have hL := congrArg List.length hParamTypes
    rw [← paramsEq] at hL; simpa using hL
  have hArgsSize : q.args.size = 2 := by
    calc q.args.size = q.params.size := (Spec.RC.bindParams_typed bound).1.symm
    _ = 2 := hParamLen
  obtain ⟨v0, v1, hArgsArr⟩ := array_to_two hArgsSize
  have hArgLeaf : ∀ v ∈ q.args,
      (∃ n b, v = .object (.tagged n b)) ∨
      ∃ l c, v = .object (.heap l) ∧ h[l]? = some c ∧ c.live = true ∧
        ((∃ n, c.object = .natural n) ∨ (∃ z, c.object = .integer z)) := by
    intro v hv
    have hV : v = v0 ∨ v = v1 := by simpa [hArgsArr] using hv
    have hLiveV : ∀ l, Spec.pointsTo v l → Spec.LiveAt h l := fun l pt =>
      hLive l (.root hv pt)
    rcases hDec with ⟨k, hName⟩ | ⟨k, hName⟩
    · have hAT : Spec.argTypes .bits32 q.name = some [.nat, .nat] := by rw [hName]; cases k <;> rfl
      have hPr : Spec.provedIndex q.name = false := by rw [hName]; cases k <;> rfl
      have hQT := hTyped
      simp only [Spec.Request.typed, hPriv, hAT, hPr, hArgsArr,
        Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
        List.toList_toArray, List.zip_cons_cons, List.zip_nil_right,
        List.all_cons, List.all_nil] at hQT
      have hAdm : Spec.ArgType.nat.admits h v = true := by
        rcases hV with rfl | rfl; exact hQT.2.1; exact hQT.2.2
      cases v with
      | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm
      | object ref =>
        cases ref with
        | tagged n b => exact .inl ⟨n, b, rfl⟩
        | heap l =>
          obtain ⟨c, hAt, hL⟩ := hLiveV l rfl
          simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hAt] at hAdm
          cases hObj : c.object <;> simp [hObj] at hAdm
          exact .inr ⟨l, c, rfl, hAt, hL, .inl ⟨_, hObj⟩⟩
    · have hAT : Spec.argTypes .bits32 q.name = some [.int, .int] := by rw [hName]; cases k <;> rfl
      have hPr : Spec.provedIndex q.name = false := by rw [hName]; cases k <;> rfl
      have hQT := hTyped
      simp only [Spec.Request.typed, hPriv, hAT, hPr, hArgsArr,
        Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
        List.toList_toArray, List.zip_cons_cons, List.zip_nil_right,
        List.all_cons, List.all_nil] at hQT
      have hAdm : Spec.ArgType.int.admits h v = true := by
        rcases hV with rfl | rfl; exact hQT.2.1; exact hQT.2.2
      cases v with
      | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm
      | object ref =>
        cases ref with
        | tagged n b => exact .inl ⟨n, b, rfl⟩
        | heap l =>
          obtain ⟨c, hAt, hL⟩ := hLiveV l rfl
          simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hAt] at hAdm
          cases hObj : c.object <;> simp [hObj] at hAdm
          exact .inr ⟨l, c, rfl, hAt, hL, .inr ⟨_, hObj⟩⟩
  -- Build a 0-, 1-, or 2-cell persistent heap `hSmall` and matching args `#[u0, u1]`
  have hPack : ∃ (hSmall : Spec.Heap .bits32) (u0 u1 : Spec.Value .bits32),
      Contract.heapBytes hSmall ≤ Contract.heapBytes h ∧
      (∀ (i : Nat) (c : Spec.HeapCell .bits32), hSmall[i]? = some c →
        c.rc = 0 ∧ c.persistent = true ∧ c.frozen = false ∧ c.live = true ∧
        Spec.ObjectWF mod c.object ∧
        ((∃ n, c.object = .natural n) ∨ (∃ z, c.object = .integer z))) ∧
      (∀ v ∈ #[u0, u1],
        (∃ n b, v = .object (.tagged n b)) ∨
        ∃ i c, v = .object (.heap i) ∧ hSmall[i]? = some c ∧ c.live = true) ∧
      Same hSmall h u0 v0 ∧ Same hSmall h u1 v1 ∧
      ({ q with args := #[u0, u1] } : Spec.Request .bits32).typed hSmall = true := by
    have hV0 := hArgLeaf v0 (by simp [hArgsArr])
    have hV1 := hArgLeaf v1 (by simp [hArgsArr])
    have hAdmitsSame : ∀ (hS : Spec.Heap .bits32) (u v : Spec.Value .bits32) (t : Spec.ArgType),
        (t = .nat ∨ t = .int) →
        ((∃ n b, u = .object (.tagged n b) ∧ v = .object (.tagged n b)) ∨
         ∃ i l cS c, u = .object (.heap i) ∧ v = .object (.heap l) ∧
           hS[i]? = some cS ∧ h[l]? = some c ∧ cS.object = c.object) →
        t.admits h v = true → t.admits hS u = true := by
      intro hS u v t ht hRel hAdm
      rcases hRel with ⟨n, b, rfl, rfl⟩ | ⟨i, l, cS, c, rfl, rfl, hAtS, hAtH, hObj⟩
      · exact hAdm
      · rcases ht with rfl | rfl <;>
        · simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hAtS, hAtH, hObj] at hAdm ⊢
          exact hAdm
    have hReqTypedOf : ∀ (hS : Spec.Heap .bits32) (u0 u1 : Spec.Value .bits32),
        ((∃ n b, u0 = .object (.tagged n b) ∧ v0 = .object (.tagged n b)) ∨
         ∃ i l cS c, u0 = .object (.heap i) ∧ v0 = .object (.heap l) ∧
           hS[i]? = some cS ∧ h[l]? = some c ∧ cS.object = c.object) →
        ((∃ n b, u1 = .object (.tagged n b) ∧ v1 = .object (.tagged n b)) ∨
         ∃ i l cS c, u1 = .object (.heap i) ∧ v1 = .object (.heap l) ∧
           hS[i]? = some cS ∧ h[l]? = some c ∧ cS.object = c.object) →
        ({ q with args := #[u0, u1] } : Spec.Request .bits32).typed hS = true := by
      intro hS u0 u1 hR0 hR1
      rcases hDec with ⟨k, hName⟩ | ⟨k, hName⟩
      · have hAT : Spec.argTypes .bits32 q.name = some [.nat, .nat] := by rw [hName]; cases k <;> rfl
        have hPr : Spec.provedIndex q.name = false := by rw [hName]; cases k <;> rfl
        have hQT := hTyped
        simp only [Spec.Request.typed, hPriv, hAT, hPr, hArgsArr,
          Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
          List.toList_toArray, List.zip_cons_cons, List.zip_nil_right,
          List.all_cons, List.all_nil] at hQT ⊢
        exact ⟨rfl, hAdmitsSame hS u0 v0 .nat (.inl rfl) hR0 hQT.2.1,
          hAdmitsSame hS u1 v1 .nat (.inl rfl) hR1 hQT.2.2⟩
      · have hAT : Spec.argTypes .bits32 q.name = some [.int, .int] := by rw [hName]; cases k <;> rfl
        have hPr : Spec.provedIndex q.name = false := by rw [hName]; cases k <;> rfl
        have hQT := hTyped
        simp only [Spec.Request.typed, hPriv, hAT, hPr, hArgsArr,
          Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
          List.toList_toArray, List.zip_cons_cons, List.zip_nil_right,
          List.all_cons, List.all_nil] at hQT ⊢
        exact ⟨rfl, hAdmitsSame hS u0 v0 .int (.inr rfl) hR0 hQT.2.1,
          hAdmitsSame hS u1 v1 .int (.inr rfl) hR1 hQT.2.2⟩
    rcases hV0 with ⟨n0, b0, rfl⟩ | ⟨l0, c0, rfl, hAt0, hLive0, hObj0⟩
    · rcases hV1 with ⟨n1, b1, rfl⟩ | ⟨l1, c1, rfl, hAt1, hLive1, hObj1⟩
      · refine ⟨#[], .object (.tagged n0 b0), .object (.tagged n1 b1),
          by simp [Contract.heapBytes], fun i c hAt => by simp at hAt, ?_,
          .tagged n0 b0 b0, .tagged n1 b1 b1, hReqTypedOf _ _ _ (.inl ⟨n0, b0, rfl, rfl⟩) (.inl ⟨n1, b1, rfl, rfl⟩)⟩
        intro v hv; simp at hv; rcases hv with rfl | rfl
        · exact .inl ⟨n0, b0, rfl⟩
        · exact .inl ⟨n1, b1, rfl⟩
      · let c1' := mkPersistLeafCell c1
        refine ⟨#[c1'], .object (.tagged n0 b0), .object (.heap 0), ?_, ?_, ?_,
          .tagged n0 b0 b0, ?_, hReqTypedOf _ _ _ (.inl ⟨n0, b0, rfl, rfl⟩)
            (.inr ⟨0, l1, c1', c1, rfl, rfl, by simp, hAt1, rfl⟩)⟩
        · simpa [Contract.heapBytes, c1', mkPersistLeafCell] using heapBytes_one_le hAt1
        · intro i c hAt
          cases i with
          | zero => simp at hAt; subst hAt; exact ⟨rfl, rfl, rfl, rfl, hObjWF l1 c1 hAt1 hLive1, hObj1⟩
          | succ _ => simp at hAt
        · intro v hv; simp at hv; rcases hv with rfl | rfl
          · exact .inl ⟨n0, b0, rfl⟩
          · exact .inr ⟨0, c1', rfl, by simp, rfl⟩
        · exact same_leaf_val (.inr ⟨0, l1, c1', c1, rfl, rfl, by simp, hAt1, rfl, hLive1, rfl,
            leafObject_fields c1.object hObj1⟩)
    · rcases hV1 with ⟨n1, b1, rfl⟩ | ⟨l1, c1, rfl, hAt1, hLive1, hObj1⟩
      · let c0' := mkPersistLeafCell c0
        refine ⟨#[c0'], .object (.heap 0), .object (.tagged n1 b1), ?_, ?_, ?_, ?_,
          .tagged n1 b1 b1, hReqTypedOf _ _ _
            (.inr ⟨0, l0, c0', c0, rfl, rfl, by simp, hAt0, rfl⟩) (.inl ⟨n1, b1, rfl, rfl⟩)⟩
        · simpa [Contract.heapBytes, c0', mkPersistLeafCell] using heapBytes_one_le hAt0
        · intro i c hAt
          cases i with
          | zero => simp at hAt; subst hAt; exact ⟨rfl, rfl, rfl, rfl, hObjWF l0 c0 hAt0 hLive0, hObj0⟩
          | succ _ => simp at hAt
        · intro v hv; simp at hv; rcases hv with rfl | rfl
          · exact .inr ⟨0, c0', rfl, by simp, rfl⟩
          · exact .inl ⟨n1, b1, rfl⟩
        · exact same_leaf_val (.inr ⟨0, l0, c0', c0, rfl, rfl, by simp, hAt0, rfl, hLive0, rfl,
            leafObject_fields c0.object hObj0⟩)
      · by_cases hEqL : l0 = l1
        · subst hEqL
          cases Option.some.inj (hAt0.symm.trans hAt1)
          let c0' := mkPersistLeafCell c0
          refine ⟨#[c0'], .object (.heap 0), .object (.heap 0), ?_, ?_, ?_, ?_, ?_,
            hReqTypedOf _ _ _
              (.inr ⟨0, l0, c0', c0, rfl, rfl, by simp, hAt0, rfl⟩)
              (.inr ⟨0, l0, c0', c0, rfl, rfl, by simp, hAt0, rfl⟩)⟩
          · simpa [Contract.heapBytes, c0', mkPersistLeafCell] using heapBytes_one_le hAt0
          · intro i c hAt
            cases i with
            | zero => simp at hAt; subst hAt; exact ⟨rfl, rfl, rfl, rfl, hObjWF l0 c0 hAt0 hLive0, hObj0⟩
            | succ _ => simp at hAt
          · intro v hv; simp at hv; rcases hv with rfl | rfl <;> exact .inr ⟨0, c0', rfl, by simp, rfl⟩
          · exact same_leaf_val (.inr ⟨0, l0, c0', c0, rfl, rfl, by simp, hAt0, rfl, hLive0, rfl,
              leafObject_fields c0.object hObj0⟩)
          · exact same_leaf_val (.inr ⟨0, l0, c0', c0, rfl, rfl, by simp, hAt0, rfl, hLive0, rfl,
              leafObject_fields c0.object hObj0⟩)
        · let c0' := mkPersistLeafCell c0
          let c1' := mkPersistLeafCell c1
          refine ⟨#[c0', c1'], .object (.heap 0), .object (.heap 1), ?_, ?_, ?_, ?_, ?_,
            hReqTypedOf _ _ _
              (.inr ⟨0, l0, c0', c0, rfl, rfl, by simp, hAt0, rfl⟩)
              (.inr ⟨1, l1, c1', c1, rfl, rfl, by simp, hAt1, rfl⟩)⟩
          · simpa [Contract.heapBytes, c0', c1', mkPersistLeafCell] using heapBytes_two_le hEqL hAt0 hAt1
          · intro i c hAt
            cases i with
            | zero => simp at hAt; subst hAt; exact ⟨rfl, rfl, rfl, rfl, hObjWF l0 c0 hAt0 hLive0, hObj0⟩
            | succ j =>
              cases j with
              | zero => simp at hAt; subst hAt; exact ⟨rfl, rfl, rfl, rfl, hObjWF l1 c1 hAt1 hLive1, hObj1⟩
              | succ _ => simp at hAt
          · intro v hv; simp at hv; rcases hv with rfl | rfl
            · exact .inr ⟨0, c0', rfl, by simp, rfl⟩
            · exact .inr ⟨1, c1', rfl, by simp, rfl⟩
          · exact same_leaf_val (.inr ⟨0, l0, c0', c0, rfl, rfl, by simp, hAt0, rfl, hLive0, rfl,
              leafObject_fields c0.object hObj0⟩)
          · exact same_leaf_val (.inr ⟨1, l1, c1', c1, rfl, rfl, by simp, hAt1, rfl, hLive1, rfl,
              leafObject_fields c1.object hObj1⟩)
  obtain ⟨hSmall, u0, u1, hBytesLe, hCells, hUVal, hSame0, hSame1, hQSmallTyped⟩ := hPack
  let qSmall : Spec.Request .bits32 := { q with args := #[u0, u1] }
  -- Prove `qSmall.wellFormed mod`
  have hQSmallWF : qSmall.wellFormed mod := by
    have hPList : d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .tobject, some .tobject] :=
      hParamTypes
    rcases hDps : d.params.toList with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp [hDps] at hPList
    have hChk : ∀ u : Spec.Value .bits32, ((∃ n b, u = .object (.tagged n b)) ∨
        ∃ i c, u = .object (.heap i) ∧ hSmall[i]? = some c ∧ c.live = true) →
        Spec.checkedValue u .tobject = .ok u := by
      intro u hu
      rcases hu with ⟨n, b, rfl⟩ | ⟨i, c, rfl, _, _⟩ <;> rfl
    have hBindSmall : ∃ env', Spec.bindParams [] d.params #[u0, u1] = .ok env' := by
      have hArr : d.params = #[p0, p1] := by
        apply Array.toList_inj.mp; simpa using hDps
      have hU0 := hChk u0 (hUVal u0 (by simp))
      have hU1 := hChk u1 (hUVal u1 (by simp))
      refine ⟨[(p1.fvarId, u1), (p0.fvarId, u0)], ?_⟩
      rw [hArr, bind_eq [] (by rfl)]
      simp [bindList, Spec.need, hPList.1, hPList.2, hU0, hU1, Bind.bind, Except.bind]
    obtain ⟨env', hEnv'⟩ := hBindSmall
    exact ⟨hNotPanic, d, found, ext, paramsEq, resultEq, pubEq, modeEq, env',
      by dsimp [qSmall]; rw [paramsEq]; exact hEnv'⟩
  -- Prove `LiveArgs hSmall qSmall.args`
  have hSmallLive : LiveArgs hSmall qSmall.args := by
    intro l hReach
    have hRoot : ∃ v ∈ #[u0, u1], Spec.pointsTo v l := by
      induction hReach with
      | @root v l hv hPt => exact ⟨v, hv, hPt⟩
      | @field l c v k _ hAt _ hvF _ ih =>
        have hF := leafObject_fields c.object (hCells l c hAt).2.2.2.2.2
        rw [hF] at hvF; simp at hvF
    obtain ⟨v, hv, hPt⟩ := hRoot
    rcases hUVal v hv with ⟨n, b, rfl⟩ | ⟨i, c, rfl, hAt, hLiveC⟩
    · simp [Spec.pointsTo, Spec.Value.loc?] at hPt
    · cases Option.some.inj hPt
      exact ⟨c, hAt, hLiveC⟩
  -- Prove `Ownership mod ⟨hSmall, [], 0, #[]⟩ (requestRoots {} qSmall) noSlots`
  have hReqMem : ∀ l ∈ (Spec.requestRoots {} qSmall).owned ++ (Spec.requestRoots {} qSmall).borrowed,
      ∃ c, hSmall[l]? = some c := by
    intro l hMem
    have hReach : Spec.Reachable hSmall qSmall.args l := by
      simp only [Spec.requestRoots] at hMem
      rw [← Array.foldl_toList, Array.toList_zip] at hMem
      have hSub : ∀ (ps : List (Spec.Param × Spec.Value .bits32)) (r : Spec.Roots),
          (∀ k ∈ r.owned ++ r.borrowed, ∃ v ∈ qSmall.args, Spec.pointsTo v k) →
          (∀ pv ∈ ps, pv.2 ∈ qSmall.args) →
          ∀ k ∈ (ps.foldl (fun acc pv => acc.add pv.2 pv.1.borrow) r).owned ++
              (ps.foldl (fun acc pv => acc.add pv.2 pv.1.borrow) r).borrowed,
            ∃ v ∈ qSmall.args, Spec.pointsTo v k := by
        intro ps
        induction ps with
        | nil => intro r hr _ k hk; exact hr k hk
        | cons pv rest ih =>
          intro r hr hps k hk
          refine ih _ (fun j hj => ?_) (fun x hx => hps x (List.mem_cons_of_mem _ hx)) k hk
          simp only [Spec.Roots.add] at hj
          cases hLoc : pv.2.loc? with
          | none => rw [hLoc] at hj; exact hr j hj
          | some m =>
            rw [hLoc] at hj
            cases hB : pv.1.borrow <;> simp [hB] at hj
            · rcases hj with rfl | hO | hBr
              · exact ⟨pv.2, hps pv (by simp), hLoc⟩
              · exact hr j (List.mem_append_left _ hO)
              · exact hr j (List.mem_append_right _ hBr)
            · rcases hj with hO | rfl | hBr
              · exact hr j (List.mem_append_left _ hO)
              · exact ⟨pv.2, hps pv (by simp), hLoc⟩
              · exact hr j (List.mem_append_right _ hBr)
      obtain ⟨v, hv, hPt⟩ := hSub _ {} (fun _ hk => by simp at hk)
        (fun pv hpv => by
          obtain ⟨idx, hIdx, hEq⟩ := List.getElem_of_mem hpv
          have hLt : idx < qSmall.args.size := by
            simp only [List.length_zip, Array.length_toList] at hIdx; omega
          have hSnd : pv.2 = qSmall.args[idx]'hLt := by
            have := congrArg Prod.snd hEq; simpa using this.symm
          rw [hSnd]; exact Array.getElem_mem hLt) l hMem
      exact .root hv hPt
    obtain ⟨c, hAt, _⟩ := hSmallLive l hReach
    exact ⟨c, hAt⟩
  have hOwnSmall : Spec.Ownership mod ⟨hSmall, [], 0, #[]⟩ (Spec.requestRoots {} qSmall) Spec.noSlots := by
    refine ⟨?_, ?_, (fun p hp => by cases hp), ?_, (fun _ _ h => by cases h), ⟨fun _ => 0, ?_⟩⟩
    · intro l hMem
      obtain ⟨c, hAt⟩ := hReqMem l hMem
      exact ⟨c, hAt, (hCells l c hAt).2.2.2.1⟩
    · intro l hMem
      obtain ⟨c, hAt⟩ := hReqMem l (List.mem_append_right _ hMem)
      exact ⟨c, hAt, .inr (.inr (.inl (hCells l c hAt).2.1))⟩
    · intro l c hAt _
      obtain ⟨hRc, hPers, hFrz, _, hWFC, _⟩ := hCells l c hAt
      exact ⟨hWFC, .inl ⟨hPers, hFrz, hRc⟩⟩
    · intro l c j v child hAt _ hF _ _
      have hEmp := leafObject_fields c.object (hCells l c hAt).2.2.2.2.2
      rw [hEmp] at hF; simp at hF
  have hCallSmall : Spec.CallState mod ⟨hSmall, [], 0, #[]⟩ {} qSmall Spec.noSlots :=
    ⟨hOwnSmall, fun _ _ _ => rfl, fun l hMem => by
      obtain ⟨c, hAt⟩ := hReqMem l (List.mem_append_right _ hMem)
      exact .permanent hAt (hCells l c hAt).2.2.2.1 (.inl (hCells l c hAt).2.1)⟩
  -- Represent `hSmall` in `binaryHostRel art`!
  obtain ⟨mem, am, hBinRel⟩ :=
    BinaryModel.binaryHostRel_represents (art := art) hOwnSmall
      (Nat.le_trans hBytesLe hSmallBytes)
      (fun l c hAt _ => leafObject_known c.object (hCells l c hAt).2.2.2.2.2)
  -- Build concrete argument words matching `qSmall.args`
  obtain ⟨cv0, hCV0⟩ := specValueRel_of_heapRel hBinRel.heap (hUVal u0 (by simp))
  obtain ⟨cv1, hCV1⟩ := specValueRel_of_heapRel hBinRel.heap (hUVal u1 (by simp))
  have hValsRel : TraceRel (SpecValueRel am) #[cv0, cv1] qSmall.args := by
    refine ⟨rfl, fun i hi _ => ?_⟩
    match i with
    | 0 => exact hCV0
    | 1 => exact hCV1
    | i + 2 => simp at hi
  -- Evaluate `scalarPrimitives` on `qSmall` and `hSmall`
  obtain ⟨bBool, hSrcSmall⟩ := natDecision_reply_of_typed (typed _) accepted hQSmallWF hPriv hQSmallTyped hSmallLive
  let b : UInt8 := if bBool then 1 else 0
  have hSrcSmall' : scalarPrimitives.meaning qSmall hSmall 0 = .ok (.scalar (.uint8 b)) hSmall 0 none :=
    hSrcSmall
  -- Apply `scalar_target` on `hSmall`
  have hTarget := ExternalWords.scalar_target (priv.name hQSmallWF) hQSmallWF hSmallLive
    hBinRel.heap hValsRel hSrcSmall'
  -- Read `other qSmall hSmall 0` from `hosts.related`
  have hResp := hosts.related qSmall hSmall mem am #[cv0, cv1] 0 hQSmallWF hQSmallTyped
    hSmallLive hBinRel hValsRel
  rw [hTarget] at hResp
  have hOtherSmall : ∃ hSmall', other qSmall hSmall 0 = .ok (.scalar (.uint8 b)) hSmall' 0 none := by
    cases hOk : other qSmall hSmall 0 with
    | refuse _ | panic _ => rw [hOk] at hResp; contradiction
    | ok v a z report =>
      rw [hOk] at hResp
      rcases hResp with ⟨_, hNo⟩ | ⟨_, _, _, _, hEq, _, _, _, hVal, hEv⟩
      · contradiction
      cases hEq
      have hPost := hosts.admissible.preserves ⟨hSmall, [], 0, #[]⟩ {} qSmall Spec.noSlots
        hQSmallWF hCallSmall v a 0 report hOk
      have hVT := hPost.typed
      rw [hResEq] at hVT
      have hResV := scalar_of_lane hVT hVal
      subst v
      cases report with
      | none => exact ⟨a, rfl⟩
      | some r =>
        obtain ⟨ov0, hO0⟩ := observe_nat_or_int_val (by
          rcases hUVal u0 (by simp) with h | ⟨i, c, rfl, hAt, hL⟩
          · exact .inl h
          · exact .inr ⟨i, c, rfl, hAt, hL, (hCells i c hAt).2.2.2.2.2⟩)
        obtain ⟨ov1, hO1⟩ := observe_nat_or_int_val (by
          rcases hUVal u1 (by simp) with h | ⟨i, c, rfl, hAt, hL⟩
          · exact .inl h
          · exact .inr ⟨i, c, rfl, hAt, hL, (hCells i c hAt).2.2.2.2.2⟩)
        have hObsArgs : qSmall.args.mapM (Spec.observe hSmall) = .ok #[ov0, ov1] := by
          simp [qSmall, hO0, hO1, Array.mapM_eq_mapM_toList, Bind.bind, Except.bind, Pure.pure, Except.pure]
        have hObsRet : Spec.observe a (.scalar (.uint8 b)) = .ok (.scalar (.uint8 b)) := by
          simp [Spec.observe, Spec.observeAt]
        simp only [Option.isSome_some, Bool.or_true, ↓reduceIte] at hEv
        cases hEv _ _ hObsArgs hObsRet
  obtain ⟨hSmall', hOtherSmallOk⟩ := hOtherSmall
  -- Transport BOTH `scalarPrimitives` and `other` from `(qSmall, hSmall, 0)` to `(q, h, w)` via purity!
  have hSameArgs : TraceRel (Same hSmall h) qSmall.args q.args := by
    rw [hArgsArr]
    refine ⟨rfl, fun i hi _ => ?_⟩
    match i with
    | 0 => exact hSame0
    | 1 => exact hSame1
    | i + 2 => simp [qSmall] at hi
  have hOtherH : ∃ k', other q h w = .ok (.scalar (.uint8 b)) k' w none := by
    rw [hosts.interprets qSmall hSmall 0 hQSmallWF hPriv] at hOtherSmallOk
    rw [hosts.interprets q h w wf0 hPriv]
    have hPure : match prims.meaning qSmall hSmall 0, prims.meaning q h w with
        | .ok v h' w' r, .ok u k' z' s => Same h' k' v u ∧ r = s ∧ w' = 0 ∧ z' = w
        | .refuse a, .refuse b | .panic a, .panic b => a = b
        | _, _ => False :=
      prims.pure mod qSmall q.args hQSmallWF wf0 hCallSmall hCall hSameArgs
    rw [hOtherSmallOk] at hPure
    cases hRes : prims.meaning q h w with
    | ok v k' z' rep =>
      rw [hRes] at hPure
      obtain ⟨hSV, rfl, _, rfl⟩ := hPure
      cases hSV
      exact ⟨k', rfl⟩
    | _ => rw [hRes] at hPure; contradiction
  have hSrcH : scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 b)) h w none := by
    have hPure := scalar_pure qSmall q.args hSmall h 0 w hSameArgs
    have hEqReq : { qSmall with args := q.args } = q := by cases q; rfl
    rw [hEqReq, hSrcSmall'] at hPure
    obtain ⟨b2, hSrc2⟩ := natDecision_reply_of_typed (typed _) accepted wf0 hPriv hTyped hLive
    rw [hSrc2] at hPure
    obtain ⟨hSV, _, _, _⟩ := hPure
    have hBEq : (if b2 = true then (1 : UInt8) else 0) = b := by
      generalize hX : (if b2 = true then (1 : UInt8) else 0) = x at hSV
      cases hSV
      rfl
    rw [← hBEq]
    exact hSrc2
  obtain ⟨k', hOtherOk⟩ := hOtherH
  exact ⟨b, k', hSrcH, hOtherOk⟩

/-- Generalized external-call answer relation supporting heap-object arguments
related by `Vs ρ l u` across `Heaps ρ h k`. -/
private structure NatDecisionAnswer (src other : Spec.ExternalOracle .bits32)
    (qL qR : Spec.Request .bits32) (h k : Spec.Heap .bits32) (z : Nat) : Prop where
  normal : Spec.isPanicCore qR.name qR.attr = false
  typed_iff : qL.typed h = qR.typed k
  equal : qR.typed k = true →
    ∃ (b : UInt8) (k' : Spec.Heap .bits32) (obs : Array (Spec.ObservableValue .bits32)),
      qR.result = .scalar .uint8 ∧
      qL.args.mapM (Spec.observe h) = .ok obs ∧
      qR.args.mapM (Spec.observe k) = .ok obs ∧
      src qL h z = .ok (.scalar (.uint8 b)) h z none ∧
      other qR k z = .ok (.scalar (.uint8 b)) k' z none ∧
      k.size ≤ k'.size ∧
      ∀ i, i < k.size → k'[i]? = k[i]?

private theorem natDecision_admits_eq {ρ : Spec.Renaming} {h k : Spec.Heap .bits32}
    {u v : Spec.Value .bits32} {t : Spec.ArgType}
    (heaps : Heaps ρ h k) (hv : V ρ u v) (ht : t = .nat ∨ t = .int)
    (hLiveR : ∀ l, Spec.pointsTo v l → Spec.LiveAt k l) :
    t.admits h u = t.admits k v := by
  cases hv with
  | erased | scalar _ | tagged _ _ => rcases ht with rfl | rfl <;> rfl
  | @heap i j pair =>
    obtain ⟨c, d, hAtH, hAtK, hCell⟩ := heaps.atPair pair
    obtain ⟨d', hAtK', hLiveD'⟩ := hLiveR j rfl
    cases Option.some.inj (hAtK.symm.trans hAtK')
    have hLiveC : c.live = true := hCell.live.trans hLiveD'
    have hObj := hCell.obj hLiveC
    rcases ht with rfl | rfl <;>
    · simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hAtH, hAtK]
      generalize hCO : c.object = oc at hObj
      generalize hDO : d.object = od at hObj
      cases hObj <;> rfl

private theorem natDecision_observe_eq {ρ : Spec.Renaming} {h k : Spec.Heap .bits32}
    {u v : Spec.Value .bits32}
    (heaps : Heaps ρ h k) (hv : V ρ u v)
    (hValR : (∃ n b, v = .object (.tagged n b)) ∨
      ∃ l c, v = .object (.heap l) ∧ k[l]? = some c ∧ c.live = true ∧
        ((∃ n, c.object = .natural n) ∨ (∃ z, c.object = .integer z))) :
    ∃ ov, Spec.observe h u = .ok ov ∧ Spec.observe k v = .ok ov := by
  cases hv with
  | erased | scalar _ => rcases hValR with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ <;> cases h
  | tagged n b => exact ⟨.tagged n, by simp [Spec.observe, Spec.observeAt], by simp [Spec.observe, Spec.observeAt]⟩
  | @heap i j pair =>
    rcases hValR with ⟨_, _, h⟩ | ⟨l, d, hEq, hAtK, hLiveD, hObjD⟩
    · cases h
    cases Spec.ObjectRef.heap.inj (Spec.Value.object.inj hEq)
    obtain ⟨c, d', hAtH, hAtK', hCell⟩ := heaps.atPair pair
    cases Option.some.inj (hAtK.symm.trans hAtK')
    have hLiveC : c.live = true := hCell.live.trans hLiveD
    have hObjRel := hCell.obj hLiveC
    have hPosH : 0 < h.size := Nat.lt_of_le_of_lt (Nat.zero_le i) (Array.getElem?_eq_some_iff.mp hAtH).1
    have hPosK : 0 < k.size := Nat.lt_of_le_of_lt (Nat.zero_le j) (Array.getElem?_eq_some_iff.mp hAtK).1
    obtain ⟨dH, hdH⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPosH)
    obtain ⟨dK, hdK⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPosK)
    rcases hObjD with ⟨n, hObjD⟩ | ⟨z, hObjD⟩
    · have hObjC : c.object = .natural n := by
        rw [hObjD] at hObjRel; generalize hCO : c.object = oc at hObjRel; cases hObjRel; rfl
      refine ⟨.natural n, ?_, ?_⟩
      · simp [Spec.observe, hdH, Spec.observeAt, Spec.live, hAtH, hLiveC, Spec.need, Spec.ensure,
          hObjC, Bind.bind, Except.bind, Pure.pure, Except.pure]
      · simp [Spec.observe, hdK, Spec.observeAt, Spec.live, hAtK, hLiveD, Spec.need, Spec.ensure,
          hObjD, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · have hObjC : c.object = .integer z := by
        rw [hObjD] at hObjRel; generalize hCO : c.object = oc at hObjRel; cases hObjRel; rfl
      refine ⟨.integer z, ?_, ?_⟩
      · simp [Spec.observe, hdH, Spec.observeAt, Spec.live, hAtH, hLiveC, Spec.need, Spec.ensure,
          hObjC, Bind.bind, Except.bind, Pure.pure, Except.pure]
      · simp [Spec.observe, hdK, Spec.observeAt, Spec.live, hAtK, hLiveD, Spec.need, Spec.ensure,
          hObjD, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem NatDecisionAnswer.external {src other : Spec.ExternalOracle .bits32}
    {ρ : Spec.Renaming} {qL qR : Spec.Request .bits32} {a b : Spec.Runtime .bits32}
    (hName : qL.name = qR.name)
    (hAttr : qL.attr = qR.attr) (hRes : qL.result = qR.result)
    (ans : NatDecisionAnswer src other qL qR a.heap b.heap b.world)
    (rt : Runtimes ρ a b) :
    Both (fun u v => Runtimes ρ u.1 v.1 ∧ V ρ u.2 v.2)
      (Spec.external src qL a) (Spec.external other qR b) := by
  have checkedU8 (x : UInt8) :
      Spec.checkedValue (a := .bits32) (.scalar (.uint8 x)) (.scalar .uint8) = .ok (.scalar (.uint8 x)) := rfl
  have respond : ∀ (o : Spec.ExternalOracle .bits32) (q : Spec.Request .bits32)
      (r : Spec.Runtime .bits32) (x : UInt8) (h' : Spec.Heap .bits32)
      (obs : Array (Spec.ObservableValue .bits32)),
      q.typed r.heap = true → Spec.isPanicCore q.name q.attr = false →
      q.result = .scalar .uint8 →
      o q r.heap r.world = .ok (.scalar (.uint8 x)) h' r.world none →
      r.heap.size ≤ h'.size →
      q.args.mapM (Spec.observe r.heap) = .ok obs →
      Spec.external o q r = .ok
        ({ r with heap := h', trace := r.trace.push ⟨q.name, obs, .scalar (.uint8 x), r.world, none⟩ },
          .scalar (.uint8 x)) := by
    intro o q r x h' obs hT hN hR hOk hLe hObs
    rw [Spec.external_ask hT]
    cases io : q.publicIO <;>
      simp [Spec.ask, hN, hOk, hR, io, checkedU8, Spec.ensure, hLe, hObs,
        Spec.observe, Spec.observeAt, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases hT : qR.typed b.heap with
  | false =>
    rw [Spec.external_untyped hT, Spec.external_untyped (ans.typed_iff.trans hT)]
    exact .error .invalid
  | true =>
    obtain ⟨x, h', obs, hResR, hObsL, hObsR, hLeft, hRight, hLe, hFrame⟩ := ans.equal hT
    have hLeft' : src qL a.heap a.world = .ok (.scalar (.uint8 x)) a.heap a.world none := by
      rw [rt.world]; exact hLeft
    have hNormL : Spec.isPanicCore qL.name qL.attr = false := by
      rw [hName, hAttr]; exact ans.normal
    have hResL : qL.result = .scalar .uint8 := hRes.trans hResR
    rw [respond src qL a x a.heap obs (ans.typed_iff.trans hT) hNormL hResL hLeft' (Nat.le_refl _) hObsL,
      respond other qR b x h' obs hT ans.normal hResR hRight hLe hObsR]
    exact .ok ⟨⟨rt.heap.appendRight hLe hFrame, rt.globals, rt.world,
      by simp only [rt.trace, rt.world, hName]⟩, .scalar (.uint8 x)⟩

private theorem natDecision_finish_call {m : Spec.Module} {src other : Spec.ExternalOracle .bits32}
    {ρ : Spec.Renaming} {s t : St} {f : Name} {ys : Array Val}
    {d : Spec.Decl} {e g : Spec.Env .bits32} {r : ImpureType}
    {a b : List (Spec.Frame .bits32)}
    (st : States ρ s t) (frames : Pairs (Frames ρ) a b)
    (found : m.program.findDecl? f = some d) (env : Envs ρ e g)
    (bound : Spec.bindParams [] d.params ys = .ok g)
    (result : ImpureType.ofExpr? d.type = some r)
    (answers : ∀ qL qR, Spec.Dispatched m f ys qR →
      qL = { qR with args := qL.args } → Vs ρ qL.args qR.args →
      NatDecisionAnswer src other qL qR s.rt.heap t.rt.heap t.rt.world)
    (canon : Both (Vs ρ) (d.params.mapM fun p => Spec.need (e.lookup p.fvarId))
      (d.params.mapM fun p => Spec.need (g.lookup p.fvarId))) :
    let dispatch := fun (oracle : Spec.ExternalOracle .bits32) (rt : Spec.Runtime .bits32)
        (env : Spec.Env .bits32) (fs : List (Spec.Frame .bits32)) => (do
      match d.value with
      | .code body =>
        return { control := .code { env, result := some r } body, frames := fs, rt }
      | .extern attr =>
        let args ← d.params.mapM fun p => Spec.need (env.lookup p.fvarId)
        let q := Spec.Request.mk f d.params r args (m.metaOf f).publicIO attr (m.metaOf f).resultMode
        let (rt, v) ← Spec.external oracle q rt
        return ⟨.ret v (m.metaOf f).resultMode, fs, rt⟩ : Spec.Exec St)
    Both (States ρ) (dispatch src s.rt e a) (dispatch other t.rt g b) := by
  dsimp only
  cases ext : d.value with
  | code body =>
    exact .ok ⟨.code body ⟨env, .nil, rfl⟩, frames, st.rt⟩
  | extern attr =>
    refine canon.with_eq ?_
    intro l u vs _ mapped
    let qL : Spec.Request .bits32 :=
      ⟨f, d.params, r, l, (m.metaOf f).publicIO, attr, (m.metaOf f).resultMode⟩
    let qR : Spec.Request .bits32 :=
      ⟨f, d.params, r, u, (m.metaOf f).publicIO, attr, (m.metaOf f).resultMode⟩
    have ans := answers qL qR ⟨rfl, d, found, ext, rfl, result, rfl, rfl, g, bound, mapped⟩ rfl vs
    refine (NatDecisionAnswer.external (qL := qL) (qR := qR) rfl rfl rfl ans st.rt).bind ?_
    rintro ⟨left, v⟩ ⟨right, w⟩ ⟨rt, vals⟩
    exact .ok ⟨.ret _ vals, frames, rt⟩

set_option maxHeartbeats 1500000 in
private theorem natDecision_invoke_both {m : Spec.Module} {src other : Spec.ExternalOracle .bits32}
    {ρ : Spec.Renaming} {s t : St} {f : Name} {xs ys : Array Val}
    (st : States ρ s t) (vals : Vs ρ xs ys)
    (answers : ∀ qL qR, Spec.Dispatched m f ys qR →
      qL = { qR with args := qL.args } → Vs ρ qL.args qR.args →
      NatDecisionAnswer src other qL qR s.rt.heap t.rt.heap t.rt.world) :
    Both (States ρ) (Spec.invoke m src s f xs) (Spec.invoke m other t f ys) := by
  have cached : (s.rt.globals.lookup f = none ∧ t.rt.globals.lookup f = none) ∨
      ∃ v w, s.rt.globals.lookup f = some v ∧ t.rt.globals.lookup f = some w ∧ V ρ v w := by
    have both := st.rt.globals.lookup f
    cases l : s.rt.globals.lookup f <;> cases r : t.rt.globals.lookup f <;>
      rw [l, r] at both
    · exact .inl ⟨rfl, rfl⟩
    · exact False.elim both
    · exact False.elim both
    · exact .inr ⟨_, _, rfl, rfl, both⟩
  unfold Spec.invoke
  refine (Both.refl _).with_eq ?_
  rintro d _ rfl found _
  refine (bind_related (ps := d.params) .nil vals).with_eq ?_
  intro e g env _ bound
  refine (Both.refl _).with_eq ?_
  rintro r _ rfl result _
  have finish := fun {a b} (frames : Pairs (Frames ρ) a b) =>
    natDecision_finish_call st frames (Spec.need_ok found) env bound (Spec.need_ok result) answers
      (env_args env _)
  have empty : xs.isEmpty = ys.isEmpty := by simp [Array.isEmpty, vals.1]
  dsimp only
  rw [empty]
  cases cls : (m.metaOf f).initClass with
  | simpleGround =>
    refine (Both.refl _).bind ?_
    intro _ _ _
    rcases cached with ⟨miss, miss'⟩ | ⟨v, w, hit, hit', vw⟩
    · rw [miss, miss']
      exact finish (.cons (.cache f) st.frames)
    · rw [hit, hit']
      exact .ok ⟨.ret _ vw, st.frames, st.rt⟩
  | initEffect | moduleInit =>
    simp only
    refine Both.bind (R := Eq) ?_ ?_
    · have rel := st.frames
      generalize s.frames = u, t.frames = v at rel ⊢
      cases rel with
      | nil => exact Both.refl _
      | cons first _ => cases first <;> exact Both.refl _
    intro _ _ _
    exact finish st.frames
  | regular =>
    refine (Both.refl _).bind ?_
    intro _ _ _
    exact finish st.frames
  | closedLazy | ioInit =>
    refine (Both.refl _).bind ?_
    intro _ _ _
    rcases cached with ⟨miss, miss'⟩ | ⟨v, w, hit, hit', vw⟩
    · rw [miss, miss']
      first
      | exact .error .invalid
      | simp only [show (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false by rfl,
          Bool.false_eq_true, ↓reduceIte]
        refine Both.bind (R := Eq) ?_ ?_
        · have rel := st.frames
          generalize s.frames = u, t.frames = v at rel ⊢
          cases rel with
          | nil => exact Both.refl _
          | cons first _ => cases first <;> exact Both.refl _
        intro _ _ _
        exact finish (.cons (.cache f) st.frames)
    · rw [hit, hit']
      exact .ok ⟨.ret _ vw, st.frames, st.rt⟩

private theorem natDecision_call_step {m : Spec.Module} {src other : Spec.ExternalOracle .bits32}
    {ρ : Spec.Renaming} {s t : St} {f : Name} {xs ys : Array Val}
    (st : States ρ s t) (vals : Vs ρ xs ys)
    (left : s.control = .call f xs) (right : t.control = .call f ys)
    (answers : ∀ qL qR, Spec.Dispatched m f ys qR →
      qL = { qR with args := qL.args } → Vs ρ qL.args qR.args →
      NatDecisionAnswer src other qL qR s.rt.heap t.rt.heap t.rt.world) :
    Advances m src other s t := by
  apply (natDecision_invoke_both st vals answers).next.advance
  · simp only [Spec.step, Spec.advance, left]
    cases Spec.invoke m src s f xs with
    | ok => rfl
    | error e => cases e <;> rfl
  · simp only [Spec.step, Spec.advance, right]
    cases Spec.invoke m other t f ys with
    | ok => rfl
    | error e => cases e <;> rfl

private theorem natDecision_local_step {m : Spec.Module} {src other : Spec.ExternalOracle .bits32}
    {ρ : Spec.Renaming} {s t : St} {a b : Sc} {body : Spec.Code}
    (st : States ρ s t) (sc : Scopes ρ a b)
    (left : s.control = .code a body) (right : t.control = .code b body) :
    Advances m src other s t := by
  cases body with
  | «let» d k => exact (evalLet_both m st sc d k).advance (code_step left) (code_step right)
  | «fun» _ _ h => cases h
  | jp d k => exact (jp_both m st sc d k).advance (code_step left) (code_step right)
  | jmp j args => exact (jmp_both m st sc j args).advance (code_step left) (code_step right)
  | «return» x => exact (return_both m st sc x).advance (code_step left) (code_step right)
  | unreach e =>
    apply Both.advance _ (code_step left) (code_step right)
    exact .error .invalid
  | cases cs => exact (cases_both m st sc cs).advance (code_step left) (code_step right)
  | inc x n check persistent k =>
    exact (inc_both m st sc x n check persistent k).advance (code_step left) (code_step right)
  | dec => exact dec_step st sc left right
  | del x k => exact (del_both m st sc x k).advance (code_step left) (code_step right)
  | oset x i y k => exact (oset_both m st sc x i y k).advance (code_step left) (code_step right)
  | uset x i y k => exact (uset_both m st sc x y i k).advance (code_step left) (code_step right)
  | sset x i off y ty k =>
    exact (sset_both m st sc x y i off ty k).advance (code_step left) (code_step right)
  | setTag x n k => exact (setTag_both m st sc x n k).advance (code_step left) (code_step right)

private theorem natDecision_progress {m : Spec.Module} {src other : Spec.ExternalOracle .bits32}
    {s t : St} (related : Next s t)
    (answers : ∀ ρ, States ρ s t → ∀ f ys, t.control = .call f ys →
      ∀ qL qR, Spec.Dispatched m f ys qR →
        qL = { qR with args := qL.args } → Vs ρ qL.args qR.args →
        NatDecisionAnswer src other qL qR s.rt.heap t.rt.heap t.rt.world) :
    Advances m src other s t := by
  obtain ⟨ρ, st⟩ := related
  cases s with
  | mk c fs r =>
    cases t with
    | mk d gs u =>
      have rel : Controls ρ c d := st.control
      cases rel with
      | «initialize» ns e vals => exact init_step st vals rfl rfl
      | call f vals => exact natDecision_call_step st vals rfl rfl (answers ρ st f _ rfl)
      | apply vals args => exact apply_step st vals args rfl rfl
      | code body sc => exact natDecision_local_step st sc rfl rfl
      | ret mode vals => exact ret_step st vals rfl rfl

/-- Two object parameters receive the arguments unchanged. -/
private theorem lent_dispatch_args {ps : Array Spec.Param} {xs args : Array (Spec.Value .bits32)}
    {env : Spec.Env .bits32}
    (types : ps.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .tobject, some .tobject])
    (unique : (ps.toList.map fun p => p.fvarId.name).Nodup)
    (bound : Spec.bindParams [] ps xs = .ok env)
    (mapped : ps.mapM (fun p => Spec.need (env.lookup p.fvarId)) = .ok args) : args = xs := by
  have size := (Spec.RC.bindParams_typed bound).1
  rcases hPs : ps.toList with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp [hPs] at types unique
  have hArr : ps = #[p0, p1] := by apply Array.toList_inj.mp; simpa using hPs
  subst hArr
  obtain ⟨y0, y1, rfl⟩ := array_to_two size.symm
  rw [bind_eq [] (by rfl)] at bound
  simp only [bindList, Spec.need, types.1, types.2] at bound
  obtain ⟨_, h, bound⟩ := Linker.bind_ok bound
  cases h
  obtain ⟨z0, hz0, bound⟩ := Linker.bind_ok bound
  obtain ⟨_, h, bound⟩ := Linker.bind_ok bound
  cases h
  obtain ⟨z1, hz1, bound⟩ := Linker.bind_ok bound
  have same : ∀ {v w : Spec.Value .bits32}, Spec.checkedValue v .tobject = .ok w → w = v := by
    intro v w h
    obtain ⟨_, _, h⟩ := Linker.bind_ok (show (Spec.ensure .fir (v.matchesType .tobject) >>=
      fun _ => pure v) = .ok w from h)
    exact (Except.ok.inj h).symm
  cases same hz0; cases same hz1; cases bound
  have beq : ∀ a b : Lean.FVarId, (a == b) = (a.name == b.name) := fun ⟨_⟩ ⟨_⟩ => rfl
  have ne : (p0.fvarId.name == p1.fvarId.name) = false := beq_eq_false_iff_ne.mpr unique
  simp [Array.mapM_eq_mapM_toList, List.lookup, beq, ne, Spec.need, Bind.bind, Except.bind, Pure.pure,
    Except.pure] at mapped
  exact mapped.symm

/-- A request that only borrows takes no share. -/
private theorem lent_requestRoots {r : Spec.Roots} {q : Spec.Request .bits32}
    (lent : ∀ p ∈ q.params, p.borrow = true) : (Spec.requestRoots r q).owned = r.owned := by
  unfold Spec.requestRoots
  rw [← Array.foldl_toList, Array.toList_zip]
  have fold : ∀ (ps : List (Spec.Param × Spec.Value .bits32)) (acc : Spec.Roots),
      (∀ pv ∈ ps, pv.1.borrow = true) →
      (ps.foldl (fun a pv => a.add pv.2 pv.1.borrow) acc).owned = acc.owned := by
    intro ps
    induction ps with
    | nil => intro acc _; rfl
    | cons pv rest ih =>
      intro acc all
      rw [List.foldl_cons, ih _ fun x hx => all x (List.mem_cons_of_mem _ hx), all pv (by simp)]
      unfold Spec.Roots.add
      split <;> rfl
  exact fold _ r fun pv mem => lent pv.1 (Array.mem_toList_iff.mp (List.of_mem_zip mem).1)

/-- Core helper building `NatDecisionAnswer` at a witness call state `t` given
existing-cell preservation of `other` on that call. -/
private theorem natDecision_answer_at_call
    {mod : Spec.Module} {entry : Name}
    {art : BinaryArtifact} {prims : Primitives}
    {src other : Spec.ExternalOracle .bits32}
    {ρ : Spec.Renaming} {s t : St} {f : Name} {ys : Array Val}
    {qL qR : Spec.Request .bits32} {roots : Spec.Roots} {o : Spec.OpenSlots}
    (typed : NatDecisionDeclarations mod) (accepted : Accepted mod entry)
    (priv : PrivateScalarImports mod) (agrees : Interprets mod scalarPrimitives src)
    (hosts : Hosts mod prims (binaryHostRel art) other (scalarExternalTarget mod))
    (st : States ρ s t) (hCall : t.control = .call f ys)
    (hOwnT : Spec.Ownership mod t.rt (t.roots mod roots) o)
    (hSmallBytes : Contract.heapBytes t.rt.heap ≤ floorBytes)
    (dispatch : Spec.Dispatched mod f ys qR)
    (hSameReq : qL = { qR with args := qL.args })
    (hVs : Vs ρ qL.args qR.args)
    (hFrameOf : ∀ b k', qR.typed t.rt.heap = true →
      other qR t.rt.heap t.rt.world = .ok (.scalar (.uint8 b)) k' t.rt.world none →
      t.rt.heap.size ≤ k'.size ∧ ∀ i, i < t.rt.heap.size → k'[i]? = t.rt.heap[i]?) :
    NatDecisionAnswer src other qL qR s.rt.heap t.rt.heap t.rt.world := by
  obtain ⟨hNameQ, d, found, ext, hParamsQ, hResQ, hPubQ, hModeQ, env, bound, mapped⟩ := dispatch
  obtain ⟨hNotPanic, hDec, hParamTypes, hBorrow, hRet⟩ := typed qR.name d (by rw [hNameQ]; exact found) qR.attr ext
  have wfR := dispatched_wellFormed_of_accepted accepted
    ⟨hNameQ, d, found, ext, hParamsQ, hResQ, hPubQ, hModeQ, env, bound, mapped⟩ hNotPanic
  have hPrivR : qR.publicIO = false := privateScalarImports_request_private priv wfR
  have hResEq : qR.result = .scalar .uint8 := Option.some.inj (hResQ.symm.trans hRet)
  -- Every location pointed to by `qR.args` is live in `t.rt.heap`
  have hQRArgLive : ∀ v ∈ qR.args, ∀ l, Spec.pointsTo v l → Spec.LiveAt t.rt.heap l := by
    have hXsMem : ∀ v ∈ qR.args, v ∈ ys ∨ v = .erased := by
      intro v hv
      have hList : d.params.toList.mapM (fun p => Spec.need (env.lookup p.fvarId)) = .ok qR.args.toList := by
        rw [Array.mapM_eq_mapM_toList] at mapped
        generalize hM : d.params.toList.mapM (fun p => Spec.need (env.lookup p.fvarId)) = res at mapped
        cases res with
        | error e => cases mapped
        | ok zs =>
          have hEq : zs.toArray = qR.args := Except.ok.inj mapped
          rw [← hEq]
      have hEx : ∀ (ps : List Spec.Param) (zs : List (Spec.Value .bits32)),
          ps.mapM (fun p => Spec.need (env.lookup p.fvarId)) = .ok zs →
          ∀ w ∈ zs, ∃ p ∈ ps, env.lookup p.fvarId = some w := by
        intro ps
        induction ps with
        | nil => intro zs hM w hw; cases hM; cases hw
        | cons p ps ih =>
          intro zs hM w hw
          rw [List.mapM_cons] at hM
          obtain ⟨y, hy, hM⟩ := Linker.bind_ok hM
          obtain ⟨ws, hws, hM⟩ := Linker.bind_ok hM
          cases hM
          rcases List.mem_cons.mp hw with rfl | hTail
          · exact ⟨p, List.mem_cons_self .., Spec.need_ok hy⟩
          · obtain ⟨p', hp', hL⟩ := ih ws hws w hTail
            exact ⟨p', List.mem_cons_of_mem _ hp', hL⟩
      obtain ⟨p, _, hL⟩ := hEx d.params.toList qR.args.toList hList v (Array.mem_toList_iff.mpr hv)
      exact bindParams_lookup_mem_args bound p.fvarId v hL
    have hYsSz : ys.size = d.params.size := (Spec.RC.bindParams_typed bound).1.symm
    intro v hv l hPt
    have hvYs : v ∈ ys := by
      rcases hXsMem v hv with hIn | rfl
      · exact hIn
      · simp [Spec.pointsTo, Spec.Value.loc?] at hPt
    refine hOwnT.rootsLive l ?_
    simp only [Spec.State.roots, hCall, Spec.Roots.arguments, found]
    rw [← Array.foldl_toList, Array.toList_zip]
    refine foldl_roots_add_mem _ _ l (.inr ?_)
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hvYs
    refine ⟨(d.params[i]'(by omega), ys[i]), ?_, hPt⟩
    rw [← Array.toList_zip, Array.mem_toList_iff]
    exact Array.mem_of_getElem (i := i) (h := by simp only [Array.size_zip]; omega) (by simp)
  have hParamLen : d.params.size = 2 := by
    have hL := congrArg List.length hParamTypes; simpa using hL
  have hQRSize : qR.args.size = 2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hBP⟩ := wfR
    have hS := (Spec.RC.bindParams_typed hBP).1
    rw [hParamsQ, hParamLen] at hS; exact hS.symm
  have hQLSize : qL.args.size = 2 := hVs.1.trans hQRSize
  obtain ⟨u0, u1, hQLArr⟩ := array_to_two hQLSize
  obtain ⟨v0, v1, hQRArr⟩ := array_to_two hQRSize
  have hV0 : V ρ u0 v0 := by
    have := hVs.2 0 (by omega) (by omega); simpa [hQLArr, hQRArr] using this
  have hV1 : V ρ u1 v1 := by
    have := hVs.2 1 (by omega) (by omega); simpa [hQLArr, hQRArr] using this
  have hTypedIff : qL.typed s.rt.heap = qR.typed t.rt.heap := by
    have hNameL : qL.name = qR.name := by rw [hSameReq]
    have hPubL : qL.publicIO = false := by rw [hSameReq]; exact hPrivR
    rcases hDec with ⟨k, hName⟩ | ⟨k, hName⟩
    · have hAT : Spec.argTypes .bits32 qR.name = some [.nat, .nat] := by rw [hName]; cases k <;> rfl
      have hPr : Spec.provedIndex qR.name = false := by rw [hName]; cases k <;> rfl
      simp only [Spec.Request.typed, hNameL, hPubL, hPrivR, hAT, hPr, hQLArr, hQRArr,
        Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true,
        List.toList_toArray, List.zip_cons_cons, List.zip_nil_right,
        List.all_cons, List.all_nil, List.length_cons, List.length_nil]
      rw [natDecision_admits_eq st.rt.heap hV0 (.inl rfl) (hQRArgLive v0 (by simp [hQRArr])),
        natDecision_admits_eq st.rt.heap hV1 (.inl rfl) (hQRArgLive v1 (by simp [hQRArr]))]
      rfl
    · have hAT : Spec.argTypes .bits32 qR.name = some [.int, .int] := by rw [hName]; cases k <;> rfl
      have hPr : Spec.provedIndex qR.name = false := by rw [hName]; cases k <;> rfl
      simp only [Spec.Request.typed, hNameL, hPubL, hPrivR, hAT, hPr, hQLArr, hQRArr,
        Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true,
        List.toList_toArray, List.zip_cons_cons, List.zip_nil_right,
        List.all_cons, List.all_nil, List.length_cons, List.length_nil]
      rw [natDecision_admits_eq st.rt.heap hV0 (.inr rfl) (hQRArgLive v0 (by simp [hQRArr])),
        natDecision_admits_eq st.rt.heap hV1 (.inr rfl) (hQRArgLive v1 (by simp [hQRArr]))]
      rfl
  refine ⟨hNotPanic, hTypedIff, fun hTypedR => ?_⟩
  -- Deduce `LiveArgs t.rt.heap qR.args` and shape of `v0, v1`
  have hValR : ∀ v ∈ qR.args,
      (∃ n b, v = .object (.tagged n b)) ∨
      ∃ l c, v = .object (.heap l) ∧ t.rt.heap[l]? = some c ∧ c.live = true ∧
        ((∃ n, c.object = .natural n) ∨ (∃ z, c.object = .integer z)) := by
    intro v hv
    have hV : v = v0 ∨ v = v1 := by simpa [hQRArr] using hv
    rcases hDec with ⟨k, hName⟩ | ⟨k, hName⟩
    · have hAT : Spec.argTypes .bits32 qR.name = some [.nat, .nat] := by rw [hName]; cases k <;> rfl
      have hPr : Spec.provedIndex qR.name = false := by rw [hName]; cases k <;> rfl
      have hQT := hTypedR
      simp only [Spec.Request.typed, hPrivR, hAT, hPr, hQRArr,
        Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
        List.toList_toArray, List.zip_cons_cons, List.zip_nil_right,
        List.all_cons, List.all_nil] at hQT
      have hAdm : Spec.ArgType.nat.admits t.rt.heap v = true := by
        rcases hV with rfl | rfl; exact hQT.2.1; exact hQT.2.2
      cases v with
      | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm
      | object ref =>
        cases ref with
        | tagged n b => exact .inl ⟨n, b, rfl⟩
        | heap l =>
          obtain ⟨c, hAt, hL⟩ := hQRArgLive (.object (.heap l)) hv l rfl
          simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hAt] at hAdm
          cases hObj : c.object <;> simp [hObj] at hAdm
          exact .inr ⟨l, c, rfl, hAt, hL, .inl ⟨_, hObj⟩⟩
    · have hAT : Spec.argTypes .bits32 qR.name = some [.int, .int] := by rw [hName]; cases k <;> rfl
      have hPr : Spec.provedIndex qR.name = false := by rw [hName]; cases k <;> rfl
      have hQT := hTypedR
      simp only [Spec.Request.typed, hPrivR, hAT, hPr, hQRArr,
        Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
        List.toList_toArray, List.zip_cons_cons, List.zip_nil_right,
        List.all_cons, List.all_nil] at hQT
      have hAdm : Spec.ArgType.int.admits t.rt.heap v = true := by
        rcases hV with rfl | rfl; exact hQT.2.1; exact hQT.2.2
      cases v with
      | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAdm
      | object ref =>
        cases ref with
        | tagged n b => exact .inl ⟨n, b, rfl⟩
        | heap l =>
          obtain ⟨c, hAt, hL⟩ := hQRArgLive (.object (.heap l)) hv l rfl
          simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, hAt] at hAdm
          cases hObj : c.object <;> simp [hObj] at hAdm
          exact .inr ⟨l, c, rfl, hAt, hL, .inr ⟨_, hObj⟩⟩
  have hRootR : ∀ l, Spec.Reachable t.rt.heap qR.args l → ∃ v ∈ qR.args, Spec.pointsTo v l := by
    intro l hReach
    induction hReach with
    | @root v l hv hPt => exact ⟨v, hv, hPt⟩
    | @field l c v k _ hAt _ hvF _ ih =>
      obtain ⟨u, hu, hPtU⟩ := ih
      rcases hValR u hu with ⟨_, _, rfl⟩ | ⟨l', c', rfl, hAt', _, hObj'⟩
      · simp [Spec.pointsTo, Spec.Value.loc?] at hPtU
      · cases Option.some.inj hPtU
        cases Option.some.inj (hAt.symm.trans hAt')
        rw [leafObject_fields c.object hObj'] at hvF; simp at hvF
  have hLiveR : LiveArgs t.rt.heap qR.args := by
    intro l hReach
    obtain ⟨v, hv, hPt⟩ := hRootR l hReach
    exact hQRArgLive v hv l hPt
  -- The parameters are lent, so the ownership of `t` makes this a call state.
  have hArgsR : qR.args = ys := lent_dispatch_args hParamTypes
    (checkedModule_declarationParams_nodup (accepted_start accepted).1 found) bound mapped
  have hRootsR : Spec.requestRoots (Spec.savedRoots mod t.frames roots) qR = t.roots mod roots := by
    simp only [Spec.State.roots, hCall, Spec.Roots.arguments, found, Spec.requestRoots, hParamsQ, hArgsR]
  have hOwnR : Spec.Ownership mod t.rt
      (Spec.requestRoots (Spec.savedRoots mod t.frames roots) qR) o := by
    rw [hRootsR]; exact hOwnT
  have hCallR : Spec.CallState mod t.rt (Spec.savedRoots mod t.frames roots) qR o := by
    refine ⟨hOwnR, fun l hReach j => ?_, hOwnR.callerBacked (lent_requestRoots ?_)⟩
    · cases hOpen : o l j with
      | false => rfl
      | true =>
        obtain ⟨c, obj, hAt, _, _, _, hObj, _⟩ := hOwnT.opened l j hOpen
        obtain ⟨v, hv, hPt⟩ := hRootR l hReach
        rcases hValR v hv with ⟨_, _, rfl⟩ | ⟨l', c', rfl, hAt', _, hObj'⟩
        · simp [Spec.pointsTo, Spec.Value.loc?] at hPt
        · cases Option.some.inj hPt
          cases Option.some.inj (hAt.symm.trans hAt')
          rcases hObj' with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hObj] at h <;> cases h
    · rw [hParamsQ]; exact fun p hp => List.all_eq_true.mp hBorrow p (Array.mem_toList_iff.mpr hp)
  obtain ⟨b, k', hSrcR, hOtherR⟩ :=
    natDecision_witness_answer (w := t.rt.world) typed accepted priv hosts hCallR wfR hPrivR hTypedR hLiveR
      (fun l c hAt hLive => (hOwnT.coherent l c hAt hLive).1) hSmallBytes
  obtain ⟨ov0, hObsL0, hObsR0⟩ := natDecision_observe_eq st.rt.heap hV0 (hValR v0 (by simp [hQRArr]))
  obtain ⟨ov1, hObsL1, hObsR1⟩ := natDecision_observe_eq st.rt.heap hV1 (hValR v1 (by simp [hQRArr]))
  have hObsL : qL.args.mapM (Spec.observe s.rt.heap) = .ok #[ov0, ov1] := by
    rw [hQLArr]
    simp [hObsL0, hObsL1, Array.mapM_eq_mapM_toList, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hObsR : qR.args.mapM (Spec.observe t.rt.heap) = .ok #[ov0, ov1] := by
    rw [hQRArr]
    simp [hObsR0, hObsR1, Array.mapM_eq_mapM_toList, Bind.bind, Except.bind, Pure.pure, Except.pure]
  -- Prove `wfL : qL.wellFormed mod` and `src qL s.rt.heap t.rt.world = .ok (.scalar (.uint8 b)) s.rt.heap t.rt.world none`
  have hSameLR : TraceRel (Same s.rt.heap t.rt.heap) qL.args qR.args := by
    have hOne : ∀ u v, V ρ u v →
        ((∃ n b, v = .object (.tagged n b)) ∨
         ∃ l c, v = .object (.heap l) ∧ t.rt.heap[l]? = some c ∧ c.live = true ∧
           ((∃ n, c.object = .natural n) ∨ (∃ z, c.object = .integer z))) →
        Same s.rt.heap t.rt.heap u v := by
      intro u v hv hShape
      cases hv with
      | erased | scalar _ => rcases hShape with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ <;> cases h
      | tagged n b => exact .tagged n b b
      | @heap i j pair =>
        rcases hShape with ⟨_, _, h⟩ | ⟨l, d, hEq, hAtK, hLiveD, hObjD⟩
        · cases h
        cases Spec.ObjectRef.heap.inj (Spec.Value.object.inj hEq)
        obtain ⟨c, d', hAtH, hAtK', hCell⟩ := st.rt.heap.atPair pair
        cases Option.some.inj (hAtK.symm.trans hAtK')
        have hLiveC : c.live = true := hCell.live.trans hLiveD
        have hObjRel := hCell.obj hLiveC
        have hObjEq : c.object = d.object := by
          rcases hObjD with ⟨n, hObjD⟩ | ⟨z, hObjD⟩ <;>
          · rw [hObjD] at hObjRel; generalize hCO : c.object = oc at hObjRel; cases hObjRel; exact hObjD.symm
        exact same_leaf_val (.inr ⟨i, j, c, d, rfl, rfl, hAtH, hAtK, hLiveC, hLiveD, hObjEq,
          leafObject_fields d.object hObjD⟩)
    rw [hQLArr, hQRArr]
    refine ⟨rfl, fun i hi _ => ?_⟩
    match i with
    | 0 => exact hOne u0 v0 hV0 (hValR v0 (by simp [hQRArr]))
    | 1 => exact hOne u1 v1 hV1 (hValR v1 (by simp [hQRArr]))
    | i + 2 => simp at hi
  have wfL : qL.wellFormed mod := by
    have hPList : d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .tobject, some .tobject] :=
      hParamTypes
    rcases hDps : d.params.toList with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp [hDps] at hPList
    have hChk : ∀ u v, V ρ u v →
        ((∃ n b, v = .object (.tagged n b)) ∨
         ∃ l c, v = .object (.heap l) ∧ t.rt.heap[l]? = some c ∧ c.live = true ∧
           ((∃ n, c.object = .natural n) ∨ (∃ z, c.object = .integer z))) →
        Spec.checkedValue u .tobject = .ok u := by
      intro u v hv hShape
      cases hv with
      | erased | scalar _ => rcases hShape with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ <;> cases h
      | tagged _ _ | heap _ => rfl
    have hArr : d.params = #[p0, p1] := by apply Array.toList_inj.mp; simpa using hDps
    have hU0 := hChk u0 v0 hV0 (hValR v0 (by simp [hQRArr]))
    have hU1 := hChk u1 v1 hV1 (hValR v1 (by simp [hQRArr]))
    have hBindL : Spec.bindParams [] d.params qL.args = .ok [(p1.fvarId, u1), (p0.fvarId, u0)] := by
      rw [hArr, hQLArr, bind_eq [] (by rfl)]
      simp [bindList, Spec.need, hPList.1, hPList.2, hU0, hU1, Bind.bind, Except.bind]
    rw [hSameReq]
    refine ⟨hNotPanic, d, by rw [hNameQ]; exact found, ext, hParamsQ, hResQ,
      by rw [hNameQ]; exact hPubQ, by rw [hNameQ]; exact hModeQ, _, by rw [hParamsQ]; exact hBindL⟩
  have hLiveL : LiveArgs s.rt.heap qL.args := by
    have hEach : ∀ u v, V ρ u v →
        ((∃ n b, v = .object (.tagged n b)) ∨
         ∃ l c, v = .object (.heap l) ∧ t.rt.heap[l]? = some c ∧ c.live = true ∧
           ((∃ n, c.object = .natural n) ∨ (∃ z, c.object = .integer z))) →
        ∀ l, Spec.pointsTo u l → ∃ c, s.rt.heap[l]? = some c ∧ c.live = true ∧ c.object.fields = #[] := by
      intro u v hv hShape l hPt
      cases hv with
      | erased | scalar _ | tagged _ _ => simp [Spec.pointsTo, Spec.Value.loc?] at hPt
      | @heap i j pair =>
        cases Option.some.inj hPt
        rcases hShape with ⟨_, _, h⟩ | ⟨_, d, hEq, hAtK, hLiveD, hObjD⟩
        · cases h
        cases Spec.ObjectRef.heap.inj (Spec.Value.object.inj hEq)
        obtain ⟨c, d', hAtH, hAtK', hCell⟩ := st.rt.heap.atPair pair
        cases Option.some.inj (hAtK.symm.trans hAtK')
        have hLiveC : c.live = true := hCell.live.trans hLiveD
        have hObjRel := hCell.obj hLiveC
        have hObjEq : c.object = d.object := by
          rcases hObjD with ⟨n, hObjD⟩ | ⟨z, hObjD⟩ <;>
          · rw [hObjD] at hObjRel; generalize hCO : c.object = oc at hObjRel; cases hObjRel; exact hObjD.symm
        exact ⟨c, hAtH, hLiveC, by rw [hObjEq]; exact leafObject_fields d.object hObjD⟩
    intro l hReach
    have hRoot : ∃ u ∈ qL.args, Spec.pointsTo u l := by
      induction hReach with
      | @root u l hu hPt => exact ⟨u, hu, hPt⟩
      | @field l c w k _ hAt _ hvF _ ih =>
        obtain ⟨u, hu, hPtU⟩ := ih
        have hU : u = u0 ∨ u = u1 := by simpa [hQLArr] using hu
        have hExC : ∃ c', s.rt.heap[l]? = some c' ∧ c'.live = true ∧ c'.object.fields = #[] := by
          rcases hU with hEqU | hEqU
          · rw [hEqU] at hPtU; exact hEach u0 v0 hV0 (hValR v0 (by simp [hQRArr])) l hPtU
          · rw [hEqU] at hPtU; exact hEach u1 v1 hV1 (hValR v1 (by simp [hQRArr])) l hPtU
        obtain ⟨c', hAt', _, hF⟩ := hExC
        cases Option.some.inj (hAt.symm.trans hAt')
        rw [hF] at hvF; simp at hvF
    obtain ⟨u, hu, hPt⟩ := hRoot
    have hU : u = u0 ∨ u = u1 := by simpa [hQLArr] using hu
    rcases hU with hEqU | hEqU
    · rw [hEqU] at hPt
      obtain ⟨c, hAt, hL, _⟩ := hEach u0 v0 hV0 (hValR v0 (by simp [hQRArr])) l hPt
      exact ⟨c, hAt, hL⟩
    · rw [hEqU] at hPt
      obtain ⟨c, hAt, hL, _⟩ := hEach u1 v1 hV1 (hValR v1 (by simp [hQRArr])) l hPt
      exact ⟨c, hAt, hL⟩
  have hSrcL : src qL s.rt.heap t.rt.world = .ok (.scalar (.uint8 b)) s.rt.heap t.rt.world none := by
    have hPrivL : qL.publicIO = false := by rw [hSameReq]; exact hPrivR
    rw [agrees qL s.rt.heap t.rt.world wfL hPrivL]
    obtain ⟨b2, hSrcL2⟩ := natDecision_reply_of_typed (typed _) accepted wfL hPrivL
      (hTypedIff.trans hTypedR) hLiveL
    have hPure := scalar_pure qL qR.args s.rt.heap t.rt.heap t.rt.world t.rt.world hSameLR
    have hEqReq : { qL with args := qR.args } = qR := by rw [hSameReq]
    rw [hEqReq, hSrcL2, hSrcR] at hPure
    obtain ⟨hSV, _, _, _⟩ := hPure
    cases hSV
    exact hSrcL2
  have ⟨hLe, hFrame⟩ := hFrameOf b k' hTypedR hOtherR
  exact ⟨b, k', #[ov0, ov1], hResEq, hObsL, hObsR, hSrcL, hOtherR, hLe, hFrame⟩

/-- Witness transfer for ALL 6 `Nat`/`Int` decision primitives (both immediate
and arbitrary-limb heap `BigNat`/`BigInt` operands), when any witness oracle
`other` leaves existing heap cells unchanged on `Nat`/`Int` decision calls. -/
theorem NatDecisionDeclarations.transfer_of_frame
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {src : Spec.ExternalOracle .bits32}
    {artifact : CompiledArtifact typedBinaryBackend mod.program entries entry}
    (typed : NatDecisionDeclarations mod) (accepted : Accepted mod entry)
    (priv : PrivateScalarImports mod) (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (frame : ∀ {prims : Primitives} {other : Spec.ExternalOracle .bits32},
      Hosts mod prims (binaryHostRel artifact.artifact) other (scalarExternalTarget mod) →
      ∀ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (w : Nat)
        (b : UInt8) (k' : Spec.Heap .bits32),
        IsNatDecisionDecl q.name →
        other q h w = .ok (.scalar (.uint8 b)) k' w none →
        h.size ≤ k'.size ∧ ∀ i, i < h.size → k'[i]? = h[i]?) :
    ScalarWitnessTransfer artifact src := by
  intro input init legal start _ prims other hosts _ small
  obtain ⟨_, _, _, preserved, _⟩ := Spec.wide_preservation accepted.1 legal.args legal.owned
    hosts.admissible (Spec.stickyRcPolicy .bits32)
  refine smallRun accepted admissible legal.args legal.owned (start_related legal) ?_ small
  intro n s t atT pair
  apply natDecision_progress pair
  intro ρ st f ys hCall qL qR dispatch hSameReq hVs
  have hBytes : Contract.heapBytes t.rt.heap ≤ floorBytes := by
    have hRoom := (small.2 n t atT).1
    omega
  refine natDecision_answer_at_call typed accepted priv agrees hosts st hCall
    (preserved.owned n t atT).heap hBytes dispatch hSameReq hVs ?_
  intro b k' _ hOk
  obtain ⟨hNameQ, d, found, ext, _⟩ := dispatch
  exact frame hosts qR t.rt.heap t.rt.world b k'
    (typed qR.name d (by rw [hNameQ]; exact found) qR.attr ext).2.1 hOk

/-- **Unconditional** witness transfer (ZERO frame hypothesis on `other` — works
for EVERY admissible budget witness `other`) when all `Nat`/`Int` decision calls
pass immediate tagged operands (so `LeafPost.frame` automatically protects every
existing heap cell). -/
theorem NatDecisionDeclarations.transfer_immediate
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {src : Spec.ExternalOracle .bits32}
    {artifact : CompiledArtifact typedBinaryBackend mod.program entries entry}
    (typed : NatDecisionDeclarations mod) (accepted : Accepted mod entry)
    (priv : PrivateScalarImports mod) (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (imm : ∀ (q : Spec.Request .bits32) (h : Spec.Heap .bits32),
      q.wellFormed mod → q.typed h = true →
      ∀ v ∈ q.args, ∃ n bound, v = .object (.tagged n bound)) :
    ScalarWitnessTransfer artifact src := by
  intro input init legal start _ prims other hosts _ small
  obtain ⟨_, _, _, preserved, _⟩ := Spec.wide_preservation accepted.1 legal.args legal.owned
    hosts.admissible (Spec.stickyRcPolicy .bits32)
  refine smallRun accepted admissible legal.args legal.owned (start_related legal) ?_ small
  intro n s t atT pair
  apply natDecision_progress pair
  intro ρ st f ys hCall qL qR dispatch hSameReq hVs
  have hBytes : Contract.heapBytes t.rt.heap ≤ floorBytes := by
    have hRoom := (small.2 n t atT).1
    omega
  have hOwnT := (preserved.owned n t atT).heap
  refine natDecision_answer_at_call typed accepted priv agrees hosts st hCall
    hOwnT hBytes dispatch hSameReq hVs ?_
  intro b k' hTypedR hOk
  -- Use `LeafPost.frame` since immediate tagged arguments reach NO heap locations!
  obtain ⟨hNameQ, d, found, ext, hParamsQ, hResQ, hPubQ, hModeQ, env, bound, mapped⟩ := dispatch
  have hNotPanic := (typed qR.name d (by rw [hNameQ]; exact found) qR.attr ext).1
  have wfR := dispatched_wellFormed_of_accepted accepted
    ⟨hNameQ, d, found, ext, hParamsQ, hResQ, hPubQ, hModeQ, env, bound, mapped⟩ hNotPanic
  have hNoLoc : ∀ v ∈ qR.args, v.loc? = none := by
    intro v hv
    obtain ⟨n, bound, rfl⟩ := imm qR t.rt.heap wfR hTypedR v hv
    rfl
  have hClosed : ∀ l, ¬ Spec.Reachable t.rt.heap qR.args l := by
    intro l hReach
    have hRoot : ∃ v ∈ qR.args, ∃ k, Spec.pointsTo v k := by
      induction hReach with
      | @root v k hv hPt => exact ⟨v, hv, k, hPt⟩
      | @field _ _ _ _ _ _ _ _ _ ih => exact ih
    obtain ⟨v, hv, k, hPt⟩ := hRoot
    have hNone := hNoLoc v hv
    simp [Spec.pointsTo, hNone] at hPt
  have hSameRoots : ∀ r : Spec.Roots, Spec.requestRoots r qR = r := by
    intro r
    unfold Spec.requestRoots
    rw [← Array.foldl_toList, Array.toList_zip]
    have hFold : ∀ (ps : List (Spec.Param × Spec.Value .bits32)) (acc : Spec.Roots),
        (∀ pv ∈ ps, pv.2.loc? = none) →
        ps.foldl (fun a pv => a.add pv.2 pv.1.borrow) acc = acc := by
      intro ps
      induction ps with
      | nil => intro acc _; rfl
      | cons pv rest ih =>
        intro acc hN
        simp only [List.foldl_cons, Spec.Roots.add, hN pv (by simp)]
        exact ih acc (fun x hx => hN x (List.mem_cons_of_mem _ hx))
    refine hFold _ r (fun pv hpv => ?_)
    obtain ⟨idx, hIdx, hEq⟩ := List.getElem_of_mem hpv
    have hLt : idx < qR.args.size := by
      simp only [List.length_zip, Array.length_toList] at hIdx; omega
    have hSnd : pv.2 = qR.args[idx]'hLt := by
      have := congrArg Prod.snd hEq; simpa using this.symm
    rw [hSnd]
    exact hNoLoc _ (Array.getElem_mem hLt)
  have hState : ∀ r o, Spec.Ownership mod t.rt r o → Spec.CallState mod t.rt r qR o := by
    intro r o own
    have own' : Spec.Ownership mod t.rt (Spec.requestRoots r qR) o := by rw [hSameRoots]; exact own
    exact ⟨own', fun l hit => (hClosed l hit).elim, own'.callerBacked (by rw [hSameRoots])⟩
  have hPost := hosts.admissible.preserves t.rt (t.roots mod (Spec.locals _ input.base)) qR _
    wfR (hState _ _ hOwnT)
    (.scalar (.uint8 b)) k' t.rt.world none hOk
  exact ⟨hPost.monotone, fun i hi => hPost.frame i hi (hClosed i)⟩

/-! ### 6.3 End-to-End `ArtifactRefines` and `MeetsContract binaryModel` Theorems -/

/-- **Unconditional binary refinement** for all 6 `Nat`/`Int` decision primitives
(`Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt`, `Int.decLe`),
all core operations, and cached constants on `binaryModel` — no witness-transfer
hypothesis needed. -/
theorem binaryArtifactRefines_constants_natDecision
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (typed : NatDecisionDeclarations mod)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)
    (keepsRel : ∀ {o}, OracleRel mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) o
        (scalarExternalTarget mod) →
      OracleRel mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) o
        (canonicalLiveTarget mod (ClosureTables.ofModule h.artifact.symbolic)
          (linkedReportFinish artifact.artifact.linked) (scalarExternalTarget mod)))
    (unchanged : WarmUnchanged artifact.artifact entries) :
    let art := artifact.artifact
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut (scalarExternalTarget mod) art artifact.exportSymbol)
      (LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches)
      (RelatedStart (binaryHeapRel art))
      (SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry)
      (binaryModel.Behaves (scalarExternalTarget mod)) := by
  let tgt := canonicalLiveTarget mod (ClosureTables.ofModule h.artifact.symbolic)
    (linkedReportFinish artifact.artifact.linked) (scalarExternalTarget mod)
  obtain ⟨_, R, c, ρ, d, parts, layout, linked, operations⟩ :=
    warm_natDecision_placement artifact h accepted typed privateImports ops unchanged
  have related : OracleRel mod
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt :=
    keepsRel (privateScalarLeaf_oracleRel privateImports typed.moduleNoLeaf agrees)
  have hosted : MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices)
      h src tgt :=
    compiled_meetsContract_hosted h src tgt accepted (closuresReady_of_compile h) request admissible related
  exact binaryArtifactRefines_constants_pinned (tgt := tgt) artifact h accepted parts layout linked
    (fun _ resolved _ _ dec _ init _ _ => (operations dec resolved init _).1)
    (fun input legal u run =>
      ClosedSource.outcome_privateScalar (accepted_start accepted).2 privateImports
        (typed.privateScalarCalls accepted privateImports admissible agrees legal.args legal.owned) run)
    hosted.1

/-- **End-to-end `MeetsContract binaryModel`** for ALL 6 non-allocating `Nat`/`Int`
decision primitives (`Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt`,
`Int.decLe`), combined with all core operations and cached constants — exact
counterpart of `ExternalWarmWordContract.binaryMeetsContract_constants_words_via`. -/
theorem binaryMeetsContract_constants_natDecision_via
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (request : entry ∈ entries)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (typed : NatDecisionDeclarations mod)
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∀ op, i.key = .runtime op →
      (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)
    (keepsRel : ∀ {o}, OracleRel mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) o
        (scalarExternalTarget mod) →
      OracleRel mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) o
        (canonicalLiveTarget mod (ClosureTables.ofModule h.artifact.symbolic)
          (linkedReportFinish artifact.artifact.linked) (scalarExternalTarget mod)))
    (keepsCost : ∀ {o}, Frugal mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) o
        (scalarExternalTarget mod) →
      Frugal mod (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) o
        (canonicalLiveTarget mod (ClosureTables.ofModule h.artifact.symbolic)
          (linkedReportFinish artifact.artifact.linked) (scalarExternalTarget mod)))
    (transfer : ScalarWitnessTransfer artifact src)
    (unchanged : WarmUnchanged artifact.artifact entries) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  let tgt := canonicalLiveTarget mod (ClosureTables.ofModule h.artifact.symbolic)
    (linkedReportFinish artifact.artifact.linked) (scalarExternalTarget mod)
  obtain ⟨keys, R, c, ρ, d, parts, layout, linked, operations⟩ :=
    warm_natDecision_placement artifact h accepted typed privateImports ops unchanged
  have related : OracleRel mod
      (MemRel true (ClosureTables.ofModule h.artifact.symbolic)) src tgt :=
    keepsRel (privateScalarLeaf_oracleRel privateImports typed.moduleNoLeaf agrees)
  have hosted : MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices)
      h src tgt :=
    compiled_meetsContract_hosted h src tgt accepted (closuresReady_of_compile h) request admissible related
  refine ⟨binaryArtifactRefines_constants_pinned (tgt := tgt) artifact h accepted parts layout linked
      (fun _ resolved _ _ dec _ init _ _ => (operations dec resolved init _).1) ?_ hosted.1,
    external_headroom_constants (scalarExternalTarget mod) artifact h accepted request
      parts keys admissible related
      (keepsCost (privateScalarLeaf_frugal privateImports agrees))
      (canonicalLive_cursorGrow (hostedScalar_cursorGrow (mod := mod) typed.noLeaf))
      layout linked ?_ transfer
      (fun _ resolved _ _ dec _ init _ _ => (operations dec resolved init _).2),
    binaryModel_validCutIsReal artifact src (scalarExternalTarget mod)⟩
  · intro input legal u run
    exact ClosedSource.outcome_privateScalar (accepted_start accepted).2 privateImports
      (typed.privateScalarCalls accepted privateImports admissible agrees legal.args legal.owned) run
  · intro input legal
    exact ClosedSource.noDefinedFailAtTime (accepted_start accepted).2 legal.trace privateImports
      (typed.privateScalarCalls accepted privateImports admissible agrees legal.args legal.owned)

/-- **End-to-end `MeetsContract binaryModel` from `WordRuntimeImports`** for
`scalarPrimitives.meaning` and all 6 `Nat`/`Int` decision primitives + core ops +
cached constants (exact counterpart of `ExternalImportContract.binaryMeetsContract_words_of_imports`). -/
theorem binaryMeetsContract_natDecision_of_imports
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (privateImports : PrivateScalarImports mod)
    (typed : NatDecisionDeclarations mod)
    (ops : WordRuntimeImports artifact.artifact.source)
    (canon : CanonicalArgsAt mod (ClosureTables.ofModule h.artifact.symbolic)
      (linkedReportFinish artifact.artifact.linked))
    (transfer : ScalarWitnessTransfer artifact scalarPrimitives.meaning) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget mod) := by
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  have agrees : Interprets mod scalarPrimitives scalarPrimitives.meaning := fun _ _ _ _ _ => rfl
  have request := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
  exact binaryMeetsContract_constants_natDecision_via artifact h accepted request
    privateImports (scalarPrimitives.admissible mod) agrees typed
    (fun i mem op key => (ops i mem op key).1)
    (fun rel => canon.oracleRel rel)
    (fun cost => canon.frugal cost)
    transfer (ops.absent.warm compiled)

/-- **End-to-end `MeetsContract binaryModel` for arbitrary immediate AND multi-limb
heap `BigNat`/`BigInt` decision calls** under canonical big-numeric heaps and
non-mutating witness oracles. -/
theorem binaryMeetsContract_natDecision_canonical
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (privateImports : PrivateScalarImports mod)
    (typed : NatDecisionDeclarations mod)
    (ops : WordRuntimeImports artifact.artifact.source)
    (canon : CanonicalArgsAt mod (ClosureTables.ofModule h.artifact.symbolic)
      (linkedReportFinish artifact.artifact.linked))
    (frame : ∀ {prims : Primitives} {other : Spec.ExternalOracle .bits32},
      Hosts mod prims (binaryHostRel artifact.artifact) other (scalarExternalTarget mod) →
      ∀ (q : Spec.Request .bits32) (hp : Spec.Heap .bits32) (w : Nat)
        (b : UInt8) (k' : Spec.Heap .bits32),
        IsNatDecisionDecl q.name →
        other q hp w = .ok (.scalar (.uint8 b)) k' w none →
        hp.size ≤ k'.size ∧ ∀ i, i < hp.size → k'[i]? = hp[i]?) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget mod) :=
  binaryMeetsContract_natDecision_of_imports artifact h accepted privateImports
    typed ops canon
    (typed.transfer_of_frame accepted privateImports (scalarPrimitives.admissible mod)
      (fun _ _ _ _ _ => rfl) frame)

/-- **Fully unconditional end-to-end `MeetsContract binaryModel`** (ZERO transfer,
ZERO frame, ZERO canonicality side hypotheses) for all 6 `Nat`/`Int` decision
primitives when calls pass immediate tagged `Nat`/`Int` operands. -/
theorem binaryMeetsContract_natDecision_immediate
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (privateImports : PrivateScalarImports mod)
    (typed : NatDecisionDeclarations mod)
    (ops : WordRuntimeImports artifact.artifact.source)
    (imm : ∀ (q : Spec.Request .bits32) (hp : Spec.Heap .bits32),
      q.wellFormed mod → q.typed hp = true →
      ∀ v ∈ q.args, ∃ n bound, v = .object (.tagged n bound)) :
    MeetsContract binaryModel artifact scalarPrimitives.meaning (scalarExternalTarget mod) :=
  binaryMeetsContract_natDecision_of_imports artifact h accepted privateImports
    typed ops (CanonicalArgsAt.of_immediate _ _ imm)
    (typed.transfer_immediate accepted privateImports (scalarPrimitives.admissible mod)
      (fun _ _ _ _ _ => rfl) imm)

end EndToEndContract

end FirTalos.Binary.NatDecisionContract
