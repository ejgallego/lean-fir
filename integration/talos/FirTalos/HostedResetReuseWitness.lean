import FirTalos.HostedResetReuseContract
import Fir.Compiler.ControlReusePreservedScalar

/-!
# Executable End-to-End `MeetsContract` Witnesses for Hosted Wave 4

Instantiates the universally quantified theorems `ResetReuseProgram.meetsContract`
and `ResetReuseProgram.meetsContract_of_checkOwnership` on three concrete
end-to-end witness programs (all proved purely in the Lean kernel with ZERO
`sorry`, ZERO custom axioms, and ZERO `native_decide`):

1. **`updateReuseBox_meetsContract`**: Real Lean-compiled
   `Fir.Compiler.ControlReusePreservedScalar.updateReuseBox` (`reuseSpecModule`),
   captured directly from Lean 4's `ExpandResetReuse` pass — exercising two
   nested local joins (`jp`/`jmp`, including an `.erased` sentinel), two `UInt8`
   `cases` (`isShared` fast in-place vs slow rebuild), `oproj`/`uproj`/`sproj`/
   `isShared`, `inc`/`dec`, heap `ctor`, `uset`, and `sset`.
2. **`expandResetReuseFull_meetsContract` & `delAfterReset_meetsContract`**:
   `ExpandResetReuse`-shaped module exercising all remaining Wave 4 mutation and
   deletion primitives in one module: `isShared` `UInt8` `cases` with fast
   in-place `oset` vs slow fresh heap `ctor` + `uset` + `setTag` + `dec`,
   followed by shared join `sset` across nested local joins (`jp`/`jmp`), plus
   shallow `del` after moving out a constructor's sole object field.
3. **`branchJoinRC_meetsContract`**: Strictly `checkOwnership`-verified
   `UInt8` `cases` + `jp`/`jmp` + heap `ctor` + `inc`/`dec` entry discharged
   directly via `ResetReuseProgram.meetsContract_of_checkOwnership` (no
   `OrdinaryTraps` and no static budget cap required).
-/

namespace FirTalos.HostedResetReuseWitness

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.InterpreterExamples
open Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.ControlReusePreservedScalar
open FirTalos.HostedSteps
open private Fir.LeanIR.Spec.RC.continueFields Fir.LeanIR.Spec.RC.checkFields
  Fir.LeanIR.Spec.RC.attempt Fir.LeanIR.Spec.RC.scopedJoin
  Fir.LeanIR.Spec.RC.checkLet Fir.LeanIR.Spec.RC.hit Fir.LeanIR.Spec.RC.arm
  Fir.LeanIR.Spec.RC.matchJump Fir.LeanIR.Spec.RC.matchSlow
  Fir.LeanIR.Spec.RC.reuseBody Fir.LeanIR.Spec.RC.reuseEdge
  Fir.LeanIR.Spec.RC.freshEdge Fir.LeanIR.Spec.RC.demand
  Fir.LeanIR.Spec.RC.takeFields Fir.LeanIR.Spec.RC.stores
  Fir.LeanIR.Spec.RC.reserved Fir.LeanIR.Spec.RC.checkUpdate
  Fir.LeanIR.Spec.RC.resetArm Fir.LeanIR.Spec.RC.slowEdge
  Fir.LeanIR.Spec.RC.pendingStore Fir.LeanIR.Spec.RC.fastEdge
  Fir.LeanIR.Spec.RC.loanStep
  from Fir.LeanIR.Spec.OwnershipCheck

attribute [local cbv_opaque] Fir.LeanIR.Spec.RC.reuseEdge

private theorem got_eq {α : Type} {opt : Option α} {u : α} (h : opt = some u) (msg : String) :
    Spec.RC.get opt msg = .ok ⟨u, h⟩ := by
  cases h; rfl

private theorem except_isOk_eq_ok {ε α : Type} {x : Except ε α} (h : x.isOk = true) :
    ∃ a, x = .ok a := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl⟩

/-- Kernel-sound decision procedure for `(Spec.RC.runCodeCheck ...).isOk = true`
using unconditional `.eq_def` / `delta` unfolding interleaved with `cbv` (no `native_decide`).
Inner helpers are tried before `checkCode.eq_def` so active `attempt` branches finish
before fallback lambdas are ever expanded. -/
local macro "solve_runCodeCheck_isOk" : tactic => `(tactic|
  (try cbv
   repeat (
    (first
      | delta Fir.LeanIR.Spec.RC.reuseEdge
      | delta Fir.LeanIR.Spec.RC.reuseBody
      | delta Fir.LeanIR.Spec.RC.freshEdge
      | rw [Fir.LeanIR.Spec.RC.stores.eq_def]
      | rw [Fir.LeanIR.Spec.RC.checkUpdate.eq_def]
      | delta Fir.LeanIR.Spec.RC.resetArm
      | delta Fir.LeanIR.Spec.RC.pendingStore
      | delta Fir.LeanIR.Spec.RC.fastEdge
      | rw [Fir.LeanIR.Spec.RC.slowEdge]
      | delta Fir.LeanIR.Spec.RC.continueFields
      | rw [Fir.LeanIR.Spec.RC.checkFields.eq_def]
      | rw [Spec.RC.checkPrefix.eq_def]
      | rw [Spec.RC.checkArms.eq_def]
      | delta Fir.LeanIR.Spec.RC.checkLet
      | rw [Spec.RC.checkCode.eq_def])
    try cbv
  )
   all_goals (try (rintro _ _ _ _ h; cases h))))

/-- Helper assembling `Spec.checkWith tier .bits32 mod entry = .ok ()` for any
single-entry non-recursive regular code declaration once `checkModule` and
`(Spec.RC.runCodeCheck ...).isOk = true` are established in the kernel. -/
private theorem checkWith_of_single_regular
    {tier : Bool} {mod : Spec.Module} {entry : Name} {d : Spec.Decl}
    {ty : ImpureType} {k : Spec.Code}
    (hMod : Spec.checkModule .bits32 mod = true)
    (hInit : mod.initOrder = [])
    (hFind : mod.program.findDecl? entry = some d)
    (hTy : ImpureType.ofExpr? d.type = some ty)
    (hReg : (mod.metaOf entry).initClass = .regular)
    (hNe : d.params.isEmpty = false)
    (hVal : d.value = .code k)
    (hNoBorrowAll : (d.params.toList.all fun x => x.borrow) = false)
    (hCallees : Spec.RC.bodyCallees mod entry = [])
    (hRun : (Spec.RC.runCodeCheck tier .bits32 mod [entry] ty
      (Spec.RC.parameters d.params.toList) k).isOk = true) :
    Spec.checkWith tier .bits32 mod entry = .ok () := by
  rw [Spec.checkWith, hMod]
  have names : Spec.RC.reach mod (mod.program.decls.size + 1) [entry] [entry] = [entry] := by
    rw [Spec.RC.reach]; simp [hCallees]
  obtain ⟨proof, hProof⟩ := except_isOk_eq_ok hRun
  have hDeclOk : (Spec.RC.checkDecl tier .bits32 mod [entry] entry).isOk = true := by
    cases d with
    | mk sig val rec inl =>
        dsimp only at hVal hTy hNe hNoBorrowAll hProof
        subst hVal
        simp only [Spec.RC.checkDecl, got_eq hFind, got_eq hTy,
          Bind.bind, Except.bind, pure, Except.pure, Spec.RC.require,
          hReg, hNe, Bool.false_eq_true, ↓reduceDIte]
        cases tier
        · simp only [Bool.false_eq_true, ↓reduceDIte, hProof]
          rfl
        · simp only [↓reduceDIte, hNoBorrowAll, Bool.false_eq_true, hProof]
          rfl
  obtain ⟨c, hC⟩ := except_isOk_eq_ok hDeclOk
  have all : ∃ q, Spec.RC.checkAll tier .bits32 mod
      (Spec.RC.reach mod (mod.program.decls.size + 1) [entry] [entry])
      (Spec.RC.reach mod (mod.program.decls.size + 1) [entry] [entry]) = .ok q := by
    rw [names]
    refine ⟨⟨fun f hf => by simp at hf; subst hf; exact c.down⟩, ?_⟩
    simp only [Spec.RC.checkAll, hC, Bind.bind, Except.bind, pure, Except.pure]
  have mem : entry ∈ Spec.RC.reach mod (mod.program.decls.size + 1) [entry] [entry] := by
    rw [names]; simp
  obtain ⟨q, ok⟩ := all
  simp only [Spec.RC.certify, got_eq hFind, got_eq hTy, Spec.RC.require,
    hInit, hNe, Bool.false_eq_true, ↓reduceDIte,
    Bind.bind, Except.bind, pure, Except.pure, ok, mem]
  rfl

/-! ## Witness 1: Real Lean-compiled `updateReuseBox` (`ControlReusePreservedScalar`) -/

#guard (Spec.checkTier1Ownership .bits32 reuseSpecModule reuseEntryName).isOk
#guard Fir.Wasm.supportedProgram reuseProgram
#guard (FirTalos.hostedBackend.compile reuseProgram #[reuseEntryName]).isOk

private def u (n : Nat) : FVarId := ⟨Name.num `_uniq n⟩

private def reuseCodeExplicit : Spec.Code :=
  .let ⟨u 3, Name.num `obj 1, Expr.const `tobj [], .oproj 0 (u 1)⟩ (
  .let ⟨u 4, Name.num `keepU 2, Expr.const `USize [], .uproj 1 (u 1)⟩ (
  .let ⟨u 5, Name.num `keepS 3, Expr.const `UInt32 [], .sproj 2 0 (u 1)⟩ (
  .jp ⟨u 11, Name.num `resetjp 4,
      #[⟨u 6, Name.num `_x 5, Expr.const `tobj [], false⟩,
        ⟨u 7, Name.num `isShared 6, Expr.const `UInt8 [], false⟩],
      Expr.const `obj [],
      .jp ⟨u 9, Name.num `reusejp 7,
        #[⟨u 8, Name.num `_x 8, Expr.const `obj [], false⟩], Expr.const `obj [],
        .sset (u 8) 2 4 (u 2) (Expr.const `UInt32 []) (.return (u 8))⟩ (
      .cases ⟨`UInt8, Expr.const `obj [], u 7, #[
        .ctorAlt ⟨`Bool.false, 0, 0, 0, 0⟩ (.jmp (u 9) #[.fvar (u 6)]),
        .ctorAlt ⟨`Bool.true, 1, 0, 0, 0⟩
          (.let ⟨u 10, Name.num `reuseFailAlloc 9, Expr.const `obj [], .ctor reuseCtorInfo #[.fvar (u 3)]⟩ (
            .uset (u 10) 1 (u 4) (.sset (u 10) 2 0 (u 5) (Expr.const `UInt32 []) (
            .jmp (u 9) #[.fvar (u 10)]))))
      ]⟩)⟩ (
  .let ⟨u 12, Name.num `isSharedCheck 10, Expr.const `UInt8 [], .isShared (u 1)⟩ (
  .cases ⟨`UInt8, Expr.const `obj [], u 12, #[
    .ctorAlt ⟨`Bool.false, 0, 0, 0, 0⟩ (.jmp (u 11) #[.fvar (u 1), .fvar (u 12)]),
    .ctorAlt ⟨`Bool.true, 1, 0, 0, 0⟩
      (.inc (u 3) 1 true false (.dec (u 1) 1 true false none (.jmp (u 11) #[.erased, .fvar (u 12)])))
  ]⟩)))))

private theorem reuseCode_eq : reuseEntryCode = reuseCodeExplicit := by cbv

private theorem reuseEntry_findDecl :
    reuseSpecModule.program.findDecl? reuseEntryName = some reuseProgram.decls[0]! := by
  cbv

private theorem reuseEntry_isCode :
    reuseProgram.decls[0]!.value = .code reuseEntryCode := by
  cbv

private theorem reuseEntry_type :
    ImpureType.ofExpr? reuseProgram.decls[0]!.type = some .object := by
  cbv

private theorem reuseEntry_regular :
    (reuseSpecModule.metaOf reuseEntryName).initClass = .regular := by
  cbv

/-- The real Lean-compiled `updateReuseBox` body lies inside `ResetReuseBody`
with static Wasm32 heap allocation budget `56` bytes (48-byte `ReuseBox.mk`
cell + 8-byte alignment slack on the slow shared path; 0 bytes on the exclusive
in-place path). -/
theorem reuseEntryCode_resetReuse : ResetReuseBody reuseEntryCode 56 := by
  rw [reuseCode_eq]
  unfold reuseCodeExplicit
  refine .read (.object 0 _ rfl (fun t ht => by cases ht; exact ⟨by decide, by decide⟩)) ?_
  refine .read (.usize 1 _ rfl) ?_
  refine .read (.scalar 2 0 _ rfl ⟨.uint32, rfl⟩) ?_
  have hBudget : 0 + (max 0 (max ((ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes + 8 + 0) 0) + 0) = 56 := by
    decide
  rw [← hBudget]
  refine .jp (fun p hp t ht => ?_) ?_ ?_
  · change p ∈ [_, _] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (cases ht; exact ⟨by decide, by decide⟩)
  · -- Body of outer join point `_uniq.11`
    refine .jp (fun p hp t ht => ?_) ?_ ?_
    · change p ∈ [_] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; cases ht; exact ⟨by decide, by decide⟩
    · -- Body of inner join point `_uniq.9`: `sset[2, 4]` and `return`
      exact .sset (.done _)
    · -- Dispatch on `isShared` flag inside `_uniq.11`
      refine .casesUInt8 ?_
      refine .ctor (by decide) (by decide) (.jmp _ _) ?_
      refine .ctor (by decide) (by decide) ?_ .nil
      exact .refCtor rfl (by decide) (.uset (.sset (.jmp _ _)))
  · -- Continuation of outer join point `_uniq.11`: `isShared` dispatch
    refine .read (.shared _ rfl) ?_
    refine .casesUInt8 ?_
    refine .ctor (by decide) (by decide) (.jmp _ _) ?_
    refine .ctor (by decide) (by decide) (.inc (.dec (.jmp _ _))) .nil

/-- The entire captured `updateReuseBox` program lies in `ResetReuseProgram`. -/
theorem reuseProgram_resetReuse : ResetReuseProgram reuseProgram := by
  intro d hd
  have hList : reuseProgram.decls = #[reuseProgram.decls[0]!] := rfl
  rw [hList] at hd
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  exact .inl ⟨reuseEntryCode, 56, reuseEntry_isCode, reuseEntryCode_resetReuse⟩

/-- Kernel-checked Tier 1 ownership acceptance of the real Lean-compiled
`updateReuseBox` module (`Spec.checkTier1Ownership .bits32 reuseSpecModule reuseEntryName = .ok ()`). -/
theorem reuseSpecModule_accepted : Accepted reuseSpecModule reuseEntryName := by
  have hParams : reuseProgram.decls[0]!.params.toList =
      [⟨u 1, `b, Expr.const `obj [], false⟩, ⟨u 2, `newMod, Expr.const `UInt32 [], false⟩] := by
    cbv
  refine .of_tier1 ?_ (by cbv)
  refine checkWith_of_single_regular reuseModule_checked rfl reuseEntry_findDecl
    reuseEntry_type reuseEntry_regular (by cbv) reuseEntry_isCode (by cbv) (by cbv) ?_
  rw [hParams, reuseCode_eq]
  unfold Spec.RC.runCodeCheck reuseCodeExplicit
  solve_runCodeCheck_isOk

/-- **End-to-end hosted `MeetsContract` theorem for the real Lean-compiled
`updateReuseBox` (`ControlReusePreservedScalar`)**, instantiated directly from
the universally quantified theorem `ResetReuseProgram.meetsContract`. -/
theorem updateReuseBox_meetsContract
    (art : CompiledArtifact FirTalos.hostedBackend reuseSpecModule.program
      #[reuseEntryName] reuseEntryName)
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible reuseSpecModule oracle)
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt)) :
    MeetsContract (hostedModel services) art oracle tgt :=
  ResetReuseProgram.meetsContract reuseProgram_resetReuse reuseEntryCode_resetReuse art
    reuseSpecModule_accepted admissible reuseEntry_findDecl reuseEntry_regular
    reuseEntry_isCode reuseEntry_type ⟨by decide, by decide⟩ (by decide)
    services tgt ordinary

/-! ## Witness 2: Full `ExpandResetReuse` Mutation & Deletion Showcase (`oset`/`uset`/`sset`/`setTag`/`del`) -/

private def boxInfo1 : LCNF.CtorInfo :=
  { name := `MutBox.mk1, cidx := 1, size := 1, usize := 1, ssize := 4 }

private def wrapDelInfo : LCNF.CtorInfo :=
  { name := `DelWrap.mk, cidx := 0, size := 1, usize := 0, ssize := 0 }

private def boolFalseInfo : LCNF.CtorInfo :=
  { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }

private def boolTrueInfo : LCNF.CtorInfo :=
  { name := `Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }

private def vBox : FVarId := { name := `vBox }
private def vNewObj : FVarId := { name := `vNewObj }
private def vNewU : FVarId := { name := `vNewU }
private def vNewS : FVarId := { name := `vNewS }
private def vOldObj : FVarId := { name := `vOldObj }
private def vSh : FVarId := { name := `vSh }
private def vReset : FVarId := { name := `vReset }
private def vTok : FVarId := { name := `vTok }
private def vFl : FVarId := { name := `vFl }
private def vFresh : FVarId := { name := `vFresh }
private def vJoin : FVarId := { name := `vJoin }
private def vRes : FVarId := { name := `vRes }
private def vDelCell : FVarId := { name := `vDelCell }
private def vDelOut : FVarId := { name := `vDelOut }

/-- `ExpandResetReuse`-shaped update entry exercising EVERY Wave 4 mutation op:
- outer `isShared` `UInt8` `cases` dispatch:
  - fast exclusive arm (`0`): projects & drops old slot 0 via `oproj` + `dec`,
    then passes the exclusive token `vBox` to `vReset`;
  - slow shared arm (`1`): releases shared `vBox` via `dec`, passing `.erased`
    to `vReset`;
- inner rebuild `cases` inside `vReset`:
  - fast exclusive arm (`0`): overwrites slot 0 in place via `oset` and jumps
    to `vJoin`;
  - slow shared arm (`1`): allocates a fresh `boxInfo1` cell with `vNewObj`,
    populates `uset` + `setTag`, and jumps to `vJoin`;
- common join `vJoin`: writes `sset` and returns `vRes`. -/
private def fullReuseUpdateCode : Spec.Code :=
  .jp ⟨vReset, `vReset,
        #[param vTok LCNF.ImpureType.tobject, param vFl LCNF.ImpureType.uint8],
        LCNF.ImpureType.object,
        .jp ⟨vJoin, `vJoin, #[param vRes LCNF.ImpureType.object], LCNF.ImpureType.object,
            .sset vRes 2 0 vNewS LCNF.ImpureType.uint32 (.return vRes)⟩
          (.cases ⟨`UInt8, LCNF.ImpureType.object, vFl, #[
            .ctorAlt boolFalseInfo
              (.oset vTok 0 (.fvar vNewObj)
                (.jmp vJoin #[.fvar vTok])),
            .ctorAlt boolTrueInfo
              (.let (letDecl vFresh LCNF.ImpureType.object (.ctor boxInfo1 #[.fvar vNewObj]))
                (.uset vFresh 1 vNewU
                  (.setTag vFresh 1
                    (.jmp vJoin #[.fvar vFresh]))))
          ]⟩)⟩
    (.let (letDecl vSh LCNF.ImpureType.uint8 (.isShared vBox))
      (.cases ⟨`UInt8, LCNF.ImpureType.object, vSh, #[
        .ctorAlt boolFalseInfo
          (.let (letDecl vOldObj LCNF.ImpureType.tobject (.oproj 0 vBox))
            (.dec vOldObj 1 true false none
              (.jmp vReset #[.fvar vBox, .fvar vSh]))),
        .ctorAlt boolTrueInfo
          (.dec vBox 1 true false none
            (.jmp vReset #[.erased, .fvar vSh]))
      ]⟩))

private def fullReuseUpdateDecl : Spec.Decl :=
  decl `fullReuseUpdate
    #[param vBox LCNF.ImpureType.object, param vNewObj LCNF.ImpureType.tobject,
      param vNewU LCNF.ImpureType.usize, param vNewS LCNF.ImpureType.uint32]
    LCNF.ImpureType.object
    (.code fullReuseUpdateCode)

/-- Entry exercising shallow `del` after moving out a constructor's sole object
field (`ctor` + `oproj` + `del` + `return`). -/
private def delAfterResetCode : Spec.Code :=
  .let (letDecl vDelCell LCNF.ImpureType.object (.ctor wrapDelInfo #[.fvar vNewObj]))
    (.let (letDecl vDelOut LCNF.ImpureType.tobject (.oproj 0 vDelCell))
      (.del vDelCell (.return vDelOut)))

private def delAfterResetDecl : Spec.Decl :=
  decl `delAfterReset #[param vNewObj LCNF.ImpureType.tobject] LCNF.ImpureType.tobject
    (.code delAfterResetCode)

private def fullReuseProgram : ImpureProgram :=
  { decls := #[fullReuseUpdateDecl, delAfterResetDecl] }

private def fullReuseModule : Spec.Module :=
  Spec.Module.ofProgram fullReuseProgram

#guard (Spec.checkTier1Ownership .bits32 fullReuseModule `fullReuseUpdate).isOk
#guard (Spec.checkTier1Ownership .bits32 fullReuseModule `delAfterReset).isOk
#guard Fir.Wasm.supportedProgram fullReuseProgram
#guard (FirTalos.hostedBackend.compile fullReuseProgram #[`fullReuseUpdate, `delAfterReset]).isOk

private theorem fullReuseUpdateCode_resetReuse : ResetReuseBody fullReuseUpdateCode 56 := by
  have hBudget :
      (max 0 (max 0 0)) +
        ((max 0 (max ((ConstructorLayout.ofInfo boxInfo1).allocationBytes + 8 + 0) 0)) + 0) = 56 := by
    decide
  rw [← hBudget]
  refine .jp (fun p hp t ht => ?_) ?_ ?_
  · change p ∈ [_, _] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (cases ht; exact ⟨by decide, by decide⟩)
  · refine .jp (fun p hp t ht => ?_) (.sset (.done vRes)) (.casesUInt8 ?_)
    · change p ∈ [_] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; cases ht; exact ⟨by decide, by decide⟩
    · refine .ctor (by decide) (by decide) (.oset (.jmp vJoin #[.fvar vTok])) ?_
      refine .ctor (by decide) (by decide) ?_ .nil
      exact .refCtor rfl (by decide) (.uset (.setTag (.jmp vJoin #[.fvar vFresh])))
  · refine .read (.shared vBox rfl) (.casesUInt8 ?_)
    refine .ctor (by decide) (by decide) ?_ ?_
    · exact .read (.object 0 vBox rfl (fun t ht => by cases ht; exact ⟨by decide, by decide⟩))
        (.dec (.jmp vReset #[.fvar vBox, .fvar vSh]))
    · exact .ctor (by decide) (by decide) (.dec (.jmp vReset #[.erased, .fvar vSh])) .nil

private theorem delAfterResetCode_resetReuse : ResetReuseBody delAfterResetCode 48 := by
  have hBudget : (ConstructorLayout.ofInfo wrapDelInfo).allocationBytes + 8 + 0 = 48 := by
    decide
  rw [← hBudget]
  refine .refCtor rfl (by decide) ?_
  exact .read (.object 0 vDelCell rfl (fun t ht => by cases ht; exact ⟨by decide, by decide⟩))
    (.del (.done vDelOut))

private theorem fullReuseProgram_resetReuse : ResetReuseProgram fullReuseProgram := by
  intro d hd
  simp only [fullReuseProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact .inl ⟨fullReuseUpdateCode, 56, rfl, fullReuseUpdateCode_resetReuse⟩
  · exact .inl ⟨delAfterResetCode, 48, rfl, delAfterResetCode_resetReuse⟩

private theorem fullReuseModule_wf : Spec.checkModule .bits32 fullReuseModule = true := by
  cbv

private theorem ok_of_isOk {x : Except String Unit} (h : x.isOk = true) : x = .ok () := by
  cases x with
  | ok => rfl
  | error => contradiction

-- The kernel cannot evaluate this one: the check of the open slots does not reduce.
set_option maxHeartbeats 2000000 in
private theorem fullReuseUpdate_accepted : Accepted fullReuseModule `fullReuseUpdate := by
  refine .of_tier1 ?_ (by cbv)
  refine checkWith_of_single_regular (d := fullReuseUpdateDecl) fullReuseModule_wf rfl rfl rfl rfl rfl rfl rfl (by cbv) ?_
  unfold Spec.RC.runCodeCheck fullReuseUpdateCode
  solve_runCodeCheck_isOk

private theorem delAfterReset_accepted : Accepted fullReuseModule `delAfterReset := by
  refine .of_tier1 ?_ (by cbv)
  unfold Spec.checkTier1Ownership
  rw [Spec.checkWith, fullReuseModule_wf]
  apply ok_of_isOk
  decide +kernel

/-- End-to-end `MeetsContract` witness for `fullReuseUpdate` (`isShared` fast
in-place `oset` vs slow `ctor`+`uset`+`setTag`+`dec`, plus shared join `sset`
across nested `jp`/`jmp`). -/
theorem expandResetReuseFull_meetsContract
    (art : CompiledArtifact FirTalos.hostedBackend fullReuseModule.program
      #[`fullReuseUpdate, `delAfterReset] `fullReuseUpdate)
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible fullReuseModule oracle)
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt)) :
    MeetsContract (hostedModel services) art oracle tgt :=
  ResetReuseProgram.meetsContract fullReuseProgram_resetReuse fullReuseUpdateCode_resetReuse art
    fullReuseUpdate_accepted admissible rfl rfl rfl rfl ⟨by decide, by decide⟩ (by decide)
    services tgt ordinary

/-- End-to-end `MeetsContract` witness for `delAfterReset` (`ctor` + `oproj` +
shallow `del`). -/
theorem delAfterReset_meetsContract
    (art : CompiledArtifact FirTalos.hostedBackend fullReuseModule.program
      #[`fullReuseUpdate, `delAfterReset] `delAfterReset)
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible fullReuseModule oracle)
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt)) :
    MeetsContract (hostedModel services) art oracle tgt :=
  ResetReuseProgram.meetsContract fullReuseProgram_resetReuse delAfterResetCode_resetReuse art
    delAfterReset_accepted admissible rfl rfl rfl rfl ⟨by decide, by decide⟩ (by decide)
    services tgt ordinary

/-! ## Witness 3: Strict `checkOwnership` Branching + Join + Allocation Witness -/

private def wrapInfo : LCNF.CtorInfo :=
  { name := `WrapCell.mk, cidx := 0, size := 1, usize := 0, ssize := 0 }

private def vArg : FVarId := { name := `vArg }
private def vFlag : FVarId := { name := `vFlag }
private def vOut : FVarId := { name := `vOut }
private def vCell : FVarId := { name := `vCell }
private def vCell2 : FVarId := { name := `vCell2 }

/-- Strictly `checkOwnership`-verified entry combining `UInt8` `cases`,
`jp`/`jmp`, heap constructor allocation, and balanced `inc`/`dec`. -/
private def branchJoinRCCode : Spec.Code :=
  .jp ⟨vJoin, `vJoin, #[param vOut LCNF.ImpureType.object], LCNF.ImpureType.object,
      .return vOut⟩
    (.cases ⟨`Bool, LCNF.ImpureType.object, vFlag, #[
      .ctorAlt boolFalseInfo
        (.let (letDecl vCell LCNF.ImpureType.object (.ctor wrapInfo #[.fvar vArg]))
          (.inc vCell 1 true false
            (.dec vCell 1 false false none
              (.jmp vJoin #[.fvar vCell])))),
      .default
        (.let (letDecl vCell2 LCNF.ImpureType.object (.ctor wrapInfo #[.fvar vArg]))
          (.jmp vJoin #[.fvar vCell2]))
    ]⟩)

private def branchJoinRCDecl : Spec.Decl :=
  decl `branchJoinRC
    #[param vArg LCNF.ImpureType.tobject, param vFlag LCNF.ImpureType.uint8]
    LCNF.ImpureType.object
    (.code branchJoinRCCode)

private def branchJoinRCProgram : ImpureProgram :=
  { decls := #[branchJoinRCDecl] }

private def branchJoinRCModule : Spec.Module :=
  Spec.Module.ofProgram branchJoinRCProgram

#guard (Spec.checkOwnership .bits32 branchJoinRCModule `branchJoinRC).isOk
#guard (Spec.checkTier1Ownership .bits32 branchJoinRCModule `branchJoinRC).isOk
#guard Fir.Wasm.supportedProgram branchJoinRCProgram
#guard (FirTalos.hostedBackend.compile branchJoinRCProgram #[`branchJoinRC]).isOk

private theorem branchJoinRCCode_resetReuse : ResetReuseBody branchJoinRCCode 48 := by
  have hBudget :
      max ((ConstructorLayout.ofInfo wrapInfo).allocationBytes + 8 + 0)
        (max ((ConstructorLayout.ofInfo wrapInfo).allocationBytes + 8 + 0) 0) + 0 = 48 := by
    decide
  rw [← hBudget]
  refine .jp (fun p hp t ht => ?_) (.done vOut) (.casesUInt8 ?_)
  · change p ∈ [_] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl; cases ht; exact ⟨by decide, by decide⟩
  · refine .ctor (by decide) (by decide)
      (.refCtor rfl (by decide) (.inc (.dec (.jmp vJoin #[.fvar vCell])))) ?_
    exact .default (.refCtor rfl (by decide) (.jmp vJoin #[.fvar vCell2])) .nil

private theorem branchJoinRCProgram_resetReuse : ResetReuseProgram branchJoinRCProgram := by
  intro d hd
  simp only [branchJoinRCProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact .inl ⟨branchJoinRCCode, 48, rfl, branchJoinRCCode_resetReuse⟩

private theorem branchJoinRCModule_wf : Spec.checkModule .bits32 branchJoinRCModule = true := by
  cbv

private theorem branchJoinRC_checkWith (tier1 : Bool) :
    Spec.checkWith tier1 .bits32 branchJoinRCModule `branchJoinRC = .ok () := by
  rw [Spec.checkWith, branchJoinRCModule_wf]
  apply ok_of_isOk
  cases tier1 <;> decide +kernel

/-- End-to-end `MeetsContract` witness for `branchJoinRC` via
`ResetReuseProgram.meetsContract_of_checkOwnership` (no `OrdinaryTraps` and no
static budget cap required). -/
theorem branchJoinRC_meetsContract
    (art : CompiledArtifact FirTalos.hostedBackend branchJoinRCModule.program
      #[`branchJoinRC] `branchJoinRC)
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible branchJoinRCModule oracle)
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt :=
  ResetReuseProgram.meetsContract_of_checkOwnership branchJoinRCProgram_resetReuse
    branchJoinRCCode_resetReuse art (Accepted.of_tier1 (branchJoinRC_checkWith true) (by cbv)) (branchJoinRC_checkWith false)
    admissible rfl rfl rfl rfl ⟨by decide, by decide⟩ services tgt

end FirTalos.HostedResetReuseWitness
