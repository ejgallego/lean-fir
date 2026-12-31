import Batteries.Tactic.OpenPrivate
import Fir.Compiler.PrimitiveSignatures
import FirTalos.Binary.JointReleased
import FirTalos.Binary.LinkerMiscResident
import FirTalos.Binary.PlanNamesAbsent

/-!
# Unconditional Joint-Table Entry for `UInt32.decEq`

Provides `FirTalos.Linking.Joint.UInt32DecEq.uint32DecEqEntry : HelperEntry tablePrimitives tableHostIn`,
closing 100% of `Fir.Compiler.Primitives.word32Table` with zero argument conditions in `covers`
and zero signature gap against Lean 4.37.1 (`[(scalar .uint32, false), (scalar .uint32, false)] -> scalar .uint8`).

- Consumes `LinkerMiscResident.uint32DecEq_runs`, `scalarBox_uint32DecEq_installs`,
  `uint32DecEq_other_step_slots_id`, and `uint32DecEq_hygiene`.
- Instantiates the generic absent-name linker plan invariant from `FirTalos.Binary.PlanNamesAbsent`
  at `target := ``UInt32.decEq`, `ownerStep := .scalarBoxesAvailable`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.UInt32DecEq

open Lean Lean.Compiler Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.HelperExports FirTalos.Binary.LinkerMiscResident
open FirTalos.Binary.PlanNamesAbsent
open FirTalos.Linker (bind_ok)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private applyStep transform from Fir.Wasm.Emit.ResidentLinker
open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private transform_ok from FirTalos.Binary.JointStringRead
open private decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead
open private ResidentScalarBox.Binding ResidentScalarBox.Binding.mk ResidentScalarBox.Binding.operation
  ResidentScalarBox.Binding.name ResidentScalarBox.Binding.function
  ResidentScalarBox.rewriteInstruction ResidentScalarBox.installBinding
  ResidentScalarBox.runtimeName? ResidentScalarBox.runtimeFunction
  from Fir.Wasm.Emit.ResidentScalarBox

/-! ## Section 1: `UInt32.decEq` — Complete Unconditional `HelperEntry tablePrimitives tableHostIn` -/

/-- Checked source signature row for `UInt32.decEq` matching Lean 4.37.1's
`LCNF.getImpureSignature? ``UInt32.decEq`. -/
def uint32DecEqRow : PrimitiveSignatures.Row :=
  ⟨``UInt32.decEq, [(.scalar .uint32, false), (.scalar .uint32, false)], .scalar .uint8⟩

/-- Signature-only typing predicate for `UInt32.decEq` (zero argument conditions,
zero signature gap against Lean 4.37.1). -/
def UInt32DecEqTyped (m : Spec.Module) (n : Name) : Prop :=
  n = ``UInt32.decEq ∧ PrimitiveSignatures.Declared m uint32DecEqRow

private theorem uint32DecEq_not_arrayRead : isArrayRead ``UInt32.decEq = false := rfl

private theorem uint32DecEq_not_flat : ¬ FirTalos.Binary.ExternalNames.Flat ``UInt32.decEq := by
  rintro ⟨s, hs⟩; cases hs

private theorem uint32DecEq_params_shape {d : Spec.Decl}
    (hMatch : uint32DecEqRow.Matches d) :
    ∃ p0 p1, d.params = #[p0, p1] ∧
      ImpureType.ofExpr? p0.type = some (.scalar .uint32) ∧
      ImpureType.ofExpr? p1.type = some (.scalar .uint32) ∧
      ImpureType.ofExpr? d.type = some (.scalar .uint8) := by
  obtain ⟨_, hSig, hRet⟩ := hMatch
  rcases hPs : d.params with ⟨ps⟩
  rw [hPs] at hSig
  cases ps with
  | nil => simp [Spec.RC.signature, uint32DecEqRow, PrimitiveSignatures.Row.expected] at hSig
  | cons p0 ps1 =>
    cases ps1 with
    | nil => simp [Spec.RC.signature, uint32DecEqRow, PrimitiveSignatures.Row.expected] at hSig
    | cons p1 ps2 =>
      cases ps2 with
      | cons _ _ =>
        simp [Spec.RC.signature, uint32DecEqRow, PrimitiveSignatures.Row.expected] at hSig
      | nil =>
        simp only [Spec.RC.signature, uint32DecEqRow, PrimitiveSignatures.Row.expected,
          List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hSig
        exact ⟨p0, p1, rfl, hSig.1.1, hSig.2.1, hRet⟩

private theorem array_to_two_local {α : Type} {a : Array α} (h : a.size = 2) :
    ∃ x y, a = #[x, y] := by
  rcases a with ⟨l⟩
  cases l with
  | nil => simp at h
  | cons x l1 =>
    cases l1 with
    | nil => simp at h
    | cons y l2 =>
      cases l2 with
      | nil => exact ⟨x, y, rfl⟩
      | cons _ _ => simp at h

private theorem matchesType_uint32 {v : Spec.Value .bits32}
    (h : v.matchesType (.scalar .uint32) = true) :
    ∃ x : UInt32, v = .scalar (.uint32 x) := by
  cases v with
  | erased => cases h
  | object o => cases o <;> cases h
  | scalar s => cases s <;> first | exact ⟨_, rfl⟩ | cases h

private theorem checkedValue_uint32 {v w : Spec.Value .bits32}
    (h : Spec.checkedValue v (.scalar .uint32) = .ok w) :
    ∃ x : UInt32, v = .scalar (.uint32 x) := by
  have hFalse : (ImpureType.scalar .uint32 == .erased || ImpureType.scalar .uint32 == .void) = false := rfl
  unfold Spec.checkedValue Spec.ensure at h
  rw [hFalse] at h
  cases hM : v.matchesType (.scalar .uint32) with
  | false => simp [hM] at h
  | true => exact matchesType_uint32 hM

/-- On every well-formed request for `UInt32.decEq`, both `tablePrimitives` and `scalarPrimitives`
return `.scalar (.uint8 (if x = y then 1 else 0))` leaving the heap unchanged. -/
theorem uint32DecEq_answers {m : Spec.Module} {entry : Name} (p : ProgramFacts m entry)
    {q : Spec.Request .bits32} (t : UInt32DecEqTyped m q.name) (wf : q.wellFormed m) :
    ∃ x y : UInt32, q.args = #[.scalar (.uint32 x), .scalar (.uint32 y)] ∧
      ∀ h w,
        tablePrimitives.meaning q h w = .ok (.scalar (.uint8 (if x = y then 1 else 0))) h w none ∧
        scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 (if x = y then 1 else 0))) h w none := by
  obtain ⟨hName, d, attr, found, ext, _, hMatch⟩ := t
  obtain ⟨p0, p1, hParams, hT0, hT1, hRet⟩ := uint32DecEq_params_shape hMatch
  obtain ⟨_, d', found', ext', qParams, qRes, qPub, qMode, env, bound⟩ := wf
  rw [hName] at found'
  cases Option.some.inj (found.symm.trans found')
  have hRes : q.result = .scalar .uint8 := Option.some.inj (qRes.symm.trans hRet)
  have hOwned : q.resultMode = .owned := by
    have hM := (Spec.checkModule_sound (accepted_start p.accepted).1).mode found
    change (m.metaOf ``UInt32.decEq).resultMode = Spec.resultModeFor ``UInt32.decEq at hM
    rw [← hName] at hM
    exact qMode.symm.trans (hM.trans (by rw [hName]; rfl))
  obtain ⟨hSzEq, hEach⟩ := Spec.RC.bindParams_typed bound
  rw [qParams, hParams] at hSzEq hEach
  have hCnt : q.args.size = 2 := by simpa using hSzEq.symm
  obtain ⟨v0, v1, hArgs⟩ := array_to_two_local hCnt
  rw [hArgs] at hEach
  obtain ⟨t0, _, hTy0, hChk0⟩ := hEach (p0, v0) (show (p0, v0) ∈ #[p0, p1].toList.zip #[v0, v1].toList by simp)
  cases Option.some.inj (hT0.symm.trans hTy0)
  obtain ⟨x, rfl⟩ := checkedValue_uint32 hChk0
  obtain ⟨t1, _, hTy1, hChk1⟩ := hEach (p1, v1) (show (p1, v1) ∈ #[p0, p1].toList.zip #[.scalar (.uint32 x), v1].toList by simp)
  cases Option.some.inj (hT1.symm.trans hTy1)
  obtain ⟨y, rfl⟩ := checkedValue_uint32 hChk1
  refine ⟨x, y, hArgs, fun h w => ?_⟩
  have hScalar : scalarPrimitives.meaning q h w =
      .ok (.scalar (.uint8 (if x = y then 1 else 0))) h w none := by
    change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
    unfold leafMeaning
    have hLent : allLent q.params q.args = true := by
      simp [allLent, qParams, hParams, hArgs, Spec.Value.loc?]
    have hCont : contents h q.args =
        some [.scalar (.uint32 x), .scalar (.uint32 y)] := by
      simp [contents, hArgs, content]
    have hRow : (leafTable q.name).bind
        (fun f => f [.scalar (.uint32 x), .scalar (.uint32 y)]) =
        some (.scalar (.uint8 (if x = y then 1 else 0))) := by
      rw [hName]
      change (word32Table ``UInt32.decEq).bind
        (fun f => f [.scalar (.uint32 x), .scalar (.uint32 y)]) = _
      exact uint32DecEq_matches_word32Table x y
    simp [hLent, hOwned, hCont, hRow, hRes, answerable, build,
      Spec.Value.matchesType, Spec.ScalarValue.type,
      show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl]
    rfl
  refine ⟨?_, hScalar⟩
  simp only [tablePrimitives, Contract.Primitives.select, hName,
    uint32DecEq_not_arrayRead, Bool.false_eq_true, ↓reduceIte]
  exact hScalar

/-- Unconditional `Served tablePrimitives tableHost` for `UInt32.decEq`. -/
theorem uint32DecEqServed : Served tablePrimitives tableHost UInt32DecEqTyped where
  total w p t wf _ _ _ _ := by
    obtain ⟨x, y, _, hEq⟩ := uint32DecEq_answers p t wf
    exact ⟨_, _, (hEq _ w).1⟩
  related {m entry tables q h h' s am args w v} p t wf _ live _ mem vals ok := by
    obtain ⟨x, y, _, hEq⟩ := uint32DecEq_answers p t wf
    rw [(hEq h w).1] at ok
    cases ok
    obtain ⟨hName, d, attr, found, ext, hNotPanic, _⟩ := t
    have hPriv : (m.metaOf ``UInt32.decEq).publicIO = false :=
      p.priv ``UInt32.decEq d found attr ext hNotPanic
    have hHostEq : tableHost m q.name args s w = scalarExternalTarget m q.name args s w := by
      simp [tableHost, hName, uint32DecEq_not_arrayRead, scalarExternalTarget,
        withPublicHost, hPriv]
    refine .inr ⟨lane (.uint8 (if x = y then 1 else 0)), s, am, ?_, Nat.le_refl _, .refl _,
      mem, lane_rel (.uint8 (if x = y then 1 else 0)), Nat.le_refl _, Nat.le_add_right _ _⟩
    rw [hHostEq]
    exact scalar_target (by rwa [hName]) wf live mem.heap vals (hEq h w).2


/-! ### 1.2 Linker installation (`HelperInstalled`) for `UInt32.decEq`

Instantiates `PlanNamesAbsent.namesInvariant` at `target := ``UInt32.decEq`,
`ownerStep := .scalarBoxesAvailable`, and `afterSteps := [.stringOperationsAvailable, .byteArraysTrustedAvailable]`. -/

/-- `ResidentScalarBox.internalizeOperations` unconditionally eliminates any `UInt32.decEq`
import and rewrites every call to `UInt32.decEq` into `uint32DecEqName`, yielding
`NoCell ``UInt32.decEq out` for any input module `m`. -/
private theorem scalarBoxOps_produces_noCell {m out : FwModule} {ops : Array RuntimeOp}
    (ok : ResidentScalarBox.internalizeOperations m ops false = .ok out) :
    NoCell ``UInt32.decEq out := by
  have hImpOut : ∀ (rtOps : Array RuntimeOp),
      (rtOps.mapIdx Fir.Wasm.runtimeImport ++
        m.imports.filter fun import_ =>
          import_.operation?.isNone &&
            !(m.imports.any (·.declaration? == some `UInt32.decEq) &&
              import_.declaration? == some `UInt32.decEq)).any
        (·.declaration? == some ``UInt32.decEq) = false := by
    intro rtOps
    cases hAny : (rtOps.mapIdx Fir.Wasm.runtimeImport ++
        m.imports.filter fun import_ =>
          import_.operation?.isNone &&
            !(m.imports.any (·.declaration? == some `UInt32.decEq) &&
              import_.declaration? == some `UInt32.decEq)).any
        (·.declaration? == some ``UInt32.decEq) with
    | false => rfl
    | true =>
      obtain ⟨imp, hMem, hEq⟩ := Array.any_eq_true'.mp hAny
      rcases Array.mem_append.mp hMem with hRun | hFilt
      · obtain ⟨i, _, rfl⟩ := Array.mem_mapIdx.mp hRun
        simp [Fir.Wasm.runtimeImport, Fir.Wasm.Import.declaration?] at hEq
      · obtain ⟨hInM, hP⟩ := Array.mem_filter.mp hFilt
        have hPres : m.imports.any (·.declaration? == some ``UInt32.decEq) = true :=
          Array.any_eq_true'.mpr ⟨imp, hInM, hEq⟩
        simp [hPres, hEq] at hP
  have hFoldSafe : ∀ (bindings : Array ResidentScalarBox.Binding) (fns : Array FwFunction),
      (∀ b ∈ bindings, ResidentScalarBox.Binding.name b ≠ ``UInt32.decEq ∧
        SafeFn ``UInt32.decEq (ResidentScalarBox.Binding.function b)) →
      bindings.foldlM (init := m.functions.map fun function =>
        { function with body := function.body.map (ResidentScalarBox.rewriteInstruction bindings) })
        ResidentScalarBox.installBinding = .ok fns →
      ∀ g ∈ (if m.imports.any (·.declaration? == some `UInt32.decEq)
          then fns.push ResidentScalarBox.uint32DecEqFunction else fns),
        SafeFn ``UInt32.decEq g := by
    intro bindings fns hBsSafe hFold
    have hInitSafe : ∀ g ∈ m.functions.map (fun function =>
        { function with body := function.body.map (ResidentScalarBox.rewriteInstruction bindings) }),
        SafeFn ``UInt32.decEq g := by
      intro g hg
      obtain ⟨f, _, rfl⟩ := Array.mem_map.mp hg
      right
      refine calls_of_mapCalls_all (fun nm => ?_) (fun op nm hG => ?_) f.body
      · by_cases hC : ResidentScalarBox.externalDeclarations.contains nm
        · simp only [hC, ↓reduceIte]
          exact by decide +kernel
        · simp only [hC, Bool.false_eq_true, ↓reduceIte]
          intro hEq; subst hEq
          exact hC (by decide +kernel)
      · cases hF : bindings.find? (fun b => ResidentScalarBox.Binding.operation b == op) with
        | none => simp [hF] at hG
        | some b =>
          simp only [hF, Option.map_some, Option.some.injEq] at hG
          subst hG; exact (hBsSafe b (Array.mem_of_find?_eq_some hF)).1
    have hFnsSafe : ∀ g ∈ fns, SafeFn ``UInt32.decEq g := by
      refine list_foldlM_push_safe bindings _ fns (fun acc b hb mid hAcc hSt => ?_) hInitSafe hFold
      unfold ResidentScalarBox.installBinding at hSt
      cases hF : acc.find? (·.name == ResidentScalarBox.Binding.name b) with
      | none =>
        simp only [hF, pure, Except.pure, Except.ok.injEq] at hSt
        subst hSt
        intro g hg
        rcases Array.mem_push.mp hg with hOld | rfl
        · exact hAcc g hOld
        · exact (hBsSafe b hb).2
      | some ex =>
        simp only [hF, Bind.bind, Except.bind] at hSt
        split at hSt
        · simp only [pure, Except.pure, Except.ok.injEq] at hSt
          subst hSt; exact hAcc
        · have hErr : (throw (ResidentScalarBox.LinkError.reservedDeclaration
              (ResidentScalarBox.Binding.name b)) :
              Except ResidentScalarBox.LinkError PUnit) =
              .error (ResidentScalarBox.LinkError.reservedDeclaration
              (ResidentScalarBox.Binding.name b)) := rfl
          rw [hErr] at hSt; cases hSt
    intro g hg
    split at hg
    · rcases Array.mem_push.mp hg with hOld | rfl
      · exact hFnsSafe g hOld
      · exact safeFn_of_bool (by decide +kernel)
    · exact hFnsSafe g hg
  have hP : Post (NoCell ``UInt32.decEq) (ResidentScalarBox.internalizeOperations m ops false) := by
    unfold ResidentScalarBox.internalizeOperations
    simp only [Bool.false_eq_true, ite_false]
    have hAfterPres : Post (NoCell ``UInt32.decEq) ((do
        let bindings ← ops.mapM fun operation => do
          let some name := ResidentScalarBox.runtimeName? operation |
            throw ResidentScalarBox.LinkError.unsupportedOperation
          if m.imports.any (·.declaration? == some name) then
            throw (ResidentScalarBox.LinkError.reservedDeclaration name)
          let fn ← ResidentScalarBox.runtimeFunction operation
          return ResidentScalarBox.Binding.mk operation name fn
        let functions := m.functions.map fun function =>
          { function with body := function.body.map (ResidentScalarBox.rewriteInstruction bindings) }
        let functions ← bindings.foldlM (init := functions) ResidentScalarBox.installBinding
        let presentExternal := m.imports.any (·.declaration? == some `UInt32.decEq)
        let functions := if presentExternal then functions.push ResidentScalarBox.uint32DecEqFunction
          else functions
        let runtimeOperations := Fir.Wasm.collectRuntimeOps functions
        let externalImports := m.imports.filter fun import_ =>
          import_.operation?.isNone &&
            !(presentExternal && import_.declaration? == some `UInt32.decEq)
        let exports := bindings.foldl
          (fun exports binding => Fir.Wasm.addUnique exports (ResidentScalarBox.Binding.name binding))
          m.exports
        let exports := if presentExternal then
          Fir.Wasm.addUnique exports ResidentScalarBox.uint32DecEqName
        else exports
        pure ({
          m with
          functions
          runtimeOperations
          imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ externalImports
          exports } : FwModule)) : Except ResidentScalarBox.LinkError FwModule) := by
      refine Post.bind (fun bs : Array ResidentScalarBox.Binding =>
          ∀ b ∈ bs, ResidentScalarBox.Binding.name b ≠ ``UInt32.decEq ∧
            SafeFn ``UInt32.decEq (ResidentScalarBox.Binding.function b))
        (fun bs hBs => by
          refine arrayMapM_forall (fun op _ b hb => ?_) hBs
          cases hNm : ResidentScalarBox.runtimeName? op with
          | none => simp [hNm] at hb
          | some nm =>
            simp only [hNm] at hb
            split at hb
            · exact (Post.throwBind (P := fun _ => False) b hb).elim
            · obtain ⟨fn, hFn, hb⟩ := bind_ok hb
              cases hb
              cases op with
              | box k r =>
                cases k <;> cases r <;> simp [ResidentScalarBox.runtimeName?, ResidentScalarBox.runtimeFunction] at hNm hFn
                all_goals (subst hNm; cases hFn; exact ⟨by decide +kernel, safeFn_of_bool (by decide +kernel)⟩)
              | unbox k =>
                cases k <;> simp [ResidentScalarBox.runtimeName?, ResidentScalarBox.runtimeFunction] at hNm hFn
                all_goals (subst hNm; cases hFn; exact ⟨by decide +kernel, safeFn_of_bool (by decide +kernel)⟩)
              | _ => simp [ResidentScalarBox.runtimeName?] at hNm)
        (fun bs hBsSafe => ?_)
      refine Post.bind (fun fns : Array FwFunction =>
          bs.foldlM (init := m.functions.map fun function =>
            { function with body := function.body.map (ResidentScalarBox.rewriteInstruction bs) })
            ResidentScalarBox.installBinding = .ok fns)
        (fun _ hFold => hFold)
        (fun fns hFold => Post.pure ⟨hImpOut _, hFoldSafe bs fns hBsSafe hFold⟩)
    refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
    refine Post.ite (fun _ =>
      Post.ite (fun _ => Post.throw) (fun _ =>
        Post.ite (fun _ => Post.ite (fun _ => hAfterPres) (fun _ => Post.throw))
          (fun _ => Post.throw)))
      (fun _ => hAfterPres)
  exact hP out ok

private theorem scalarBoxesAvailable_produces_noCell {m out : FwModule}
    (ok : applyStep false .scalarBoxesAvailable m = .ok out) :
    NoCell ``UInt32.decEq out := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := transform_ok ok
  unfold ResidentScalarBox.internalizeAvailable at ok'
  exact scalarBoxOps_produces_noCell ok'


/-- Complete `HelperInstalled` for `UInt32.decEq` across the full closed-application pipeline. -/
def uint32DecEqInstalled :
    HelperInstalled (fun t => t = .declaration ``UInt32.decEq)
      (fun _ t p fs => t = .declaration ``UInt32.decEq ∧
        p = [.call (.declaration ResidentScalarBox.uint32DecEqName)] ∧
        fs = [ResidentScalarBox.uint32DecEqFunction]) :=
  .of_steps (Names ``UInt32.decEq .scalarBoxesAvailable
      [.stringOperationsAvailable, .byteArraysTrustedAvailable])
    (fun _ _ _ => True)
    (namesInvariant uint32DecEq_not_flat
      .scalarBoxesAvailable [.stringOperationsAvailable, .byteArraysTrustedAvailable] 27
      (fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> decide)
      (by decide)
      (fun hIn hLt => preScalarBoxStep_keeps_import (by decide) (preScalarBoxStep_of_order_lt hIn hLt))
      (fun ok => scalarBoxesAvailable_produces_noCell ok)
      (fun hIn hLt => beforeStringStep_preserves_noCell uint32DecEq_not_flat hIn hLt))
    (fun _ => .any)
    (start := fun {program entries art p s d} compiled install front => by
      have hHasBox : ResidentLinker.Step.scalarBoxesAvailable ∈
          (Linker.artifactFrontPolicy art entries).steps.toList := by
        change ResidentLinker.Step.scalarBoxesAvailable ∈
          (ResidentLinker.availableCommonSteps (prepare _) ++
            ResidentLinker.closedApplicationFamilySteps).toList
        rw [Array.toList_append]
        refine List.mem_append_left _ ?_
        unfold ResidentLinker.availableCommonSteps
        rw [Array.mem_toList_iff]
        refine Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp (by simp [ResidentLinker.commonSteps]), rfl⟩
      exact ⟨names_start compiled install front hHasBox, trivial⟩)
    (step := by
      rintro source _ rfl s nc light ss m out hNames run
      have mkSame : Slots ``UInt32.decEq ``UInt32.decEq m.functions out.functions →
          StepAt (fun p fs => CallTarget.declaration ``UInt32.decEq = CallTarget.declaration ``UInt32.decEq ∧
            p = [.call (.declaration ResidentScalarBox.uint32DecEqName)] ∧
            fs = [ResidentScalarBox.uint32DecEqFunction]) (.declaration ``UInt32.decEq) m out := fun rows => by
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := rows i f at_
        exact ⟨g, there, (slot cells).2⟩
      by_cases hBox : s = .scalarBoxesAvailable
      · subst hBox
        rcases hNames.2.2.1 (List.mem_cons_self ..) with ⟨hImp, _⟩ | hNo
        · have hAny : m.imports.any (·.declaration? == some ``UInt32.decEq) = true :=
            (any_decl_eq_true_iff_hasExtImport ``UInt32.decEq m).mpr hImp
          unfold applyStep at run; dsimp only at run
          obtain ⟨hSlots, hRoot, _⟩ := scalarBox_uint32DecEq_installs hAny (transform_ok run)
          refine ⟨[.call (.declaration ResidentScalarBox.uint32DecEqName)],
            .inr ⟨[ResidentScalarBox.uint32DecEqFunction], ⟨rfl, rfl, rfl⟩,
              fun g hg => by
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg
                subst hg; exact hRoot,
              by
                simp only [Calls, CallsOne, List.head?_cons, Option.mem_def, Option.some.injEq]
                exact ⟨⟨ResidentScalarBox.uint32DecEqFunction, rfl, rfl⟩, trivial⟩⟩,
            fun i f at_ cells => ?_⟩
          obtain ⟨g, there, slot⟩ := hSlots i f at_
          exact ⟨g, there, (slot cells).2⟩
        · exact stepAt_of_noCell light hNo run
      · by_cases hStr : s = .stringOperationsAvailable
        · subst hStr
          have hNotBox : ResidentLinker.Step.scalarBoxesAvailable ∉
              ResidentLinker.Step.stringOperationsAvailable :: ss := by
            intro hM; rcases List.mem_cons.mp hM with hC | hT
            · cases hC
            · have := sublist_order_lt hNames.1 hT; dsimp [stepOrder] at this; omega
          exact stepAt_of_noCell light
            (hNames.2.2.2 hNotBox ⟨.stringOperationsAvailable, by simp, List.mem_cons_self ..⟩) run
        · by_cases hBA : s = .byteArraysTrustedAvailable
          · subst hBA
            have hNotBox : ResidentLinker.Step.scalarBoxesAvailable ∉
                ResidentLinker.Step.byteArraysTrustedAvailable :: ss := by
              intro hM; rcases List.mem_cons.mp hM with hC | hT
              · cases hC
              · have := sublist_order_lt hNames.1 hT; dsimp [stepOrder] at this; omega
            exact stepAt_of_noCell light
              (hNames.2.2.2 hNotBox ⟨.byteArraysTrustedAvailable, by simp, List.mem_cons_self ..⟩) run
          · have hInFull : s ∈ fullPolicySteps := hNames.1.subset (List.mem_cons_self ..)
            have hNoStr1 : s ≠ .stringOperations := by
              intro hEq; subst hEq
              have hM : stepOrder .stringOperations ∈ List.range 33 := by
                rw [← fullPolicySteps_order_strict]; exact List.mem_map.mpr ⟨_, hInFull, rfl⟩
              have := List.mem_range.mp hM; dsimp [stepOrder] at this; omega
            have hNoBA1 : s ≠ .byteArraysAvailable := by
              intro hEq; subst hEq
              have hM : stepOrder .byteArraysAvailable ∈ List.range 33 := by
                rw [← fullPolicySteps_order_strict]; exact List.mem_map.mpr ⟨_, hInFull, rfl⟩
              have := List.mem_range.mp hM; dsimp [stepOrder] at this; omega
            exact mkSame (uint32DecEq_other_step_slots_id nc hBox hNoStr1 hStr hNoBA1 hBA light run))
    (finish := by
      rintro _ _ _ _ _ _ ⟨_, _, rfl⟩ _ there
      exact there _ rfl)


/-! ### 1.3 `Operates` and complete `HelperEntry tablePrimitives tableHostIn` for `UInt32.decEq` -/

private theorem pages_pos_of_allocating_local {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    {a : Store Host} {b : Store Unit}
    (alloc : Allocating n R view full ends start g) (rel : R a b) :
    0 < b.mem.pages := by
  have hBase := alloc.startBase
  have hStartLe := alloc.startLe rel
  obtain ⟨t, hMem, hMirr⟩ := (alloc.store rel).memory
  have hSizeEq := hMem.size_eq
  have hCurLe : a.host.runtime.heap.heapCursor ≤ t.memory.size := by
    rw [← hMirr.cursor]; exact hMirr.frontier.cursorInBounds
  have hHb : heapBase = 1024 := rfl
  have hP : wasmPageBytes = 65536 := rfl
  rw [hHb] at hBase
  rw [hP] at hSizeEq
  omega

/-- Direct `Operates tableHost` proof for `UInt32.decEq`, consuming
`LinkerMiscResident.uint32DecEq_runs`. -/
theorem uint32DecEqOperates :
    Operates tableHost (fun m t => ∃ n, t = .declaration n ∧ UInt32DecEqTyped m n)
      (fun _ t p fs => t = .declaration ``UInt32.decEq ∧
        p = [.call (.declaration ResidentScalarBox.uint32DecEqName)] ∧
        fs = [ResidentScalarBox.uint32DecEqFunction])
      (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
  obtain ⟨nm, hTeq, hName, decl, attr, found, ext, notPanic, hMatch⟩ := covered
  subst hName
  change mod.program.findDecl? ``UInt32.decEq = some decl at found
  have key : row.key = .external ``UInt32.decEq := by
    have eq : targetOf art.source row = .declaration ``UInt32.decEq := hTeq
    unfold targetOf at eq
    split at eq
    · next k => cases eq; exact k
    · cases eq
  rw [hTeq] at made
  obtain ⟨_, hCall, rfl⟩ := made
  obtain ⟨types, kind?, hostRow, hExtTypes, hResEq, _, hostAt, hHostFn⟩ :=
    Concrete.resolveHostsIn_external_at site.resolved orig key
  have hSrcMem : row ∈ art.source.imports := by
    rw [← site.imports.same]; exact Array.mem_of_getElem? orig
  obtain ⟨d', attr', found', ext', hEmitted⟩ :=
    sourceExternal_of_key site.program.accepted site.compiled hSrcMem key
  have hd : d' = decl := Option.some.inj (found'.symm.trans found)
  subst d'
  have ha : attr' = attr := by injection ext'.symm.trans ext
  subst attr'
  obtain ⟨loweredImp, hLowEq, _, hLowSig⟩ := hMatch.lower
  have hRowEq : row = loweredImp := by
    have hE := hEmitted
    have hDeclName : decl.name = ``UInt32.decEq := hMatch.1
    have hNP : Spec.isPanicCore decl.name attr = false := hDeclName ▸ notPanic
    unfold Fir.Wasm.externalImport at hE hLowEq
    simp only [ext, hNP] at hE hLowEq
    exact (Except.ok.inj (hE.symm.trans hLowEq))
  have hRowSig : row.signature = { params := #[.uint32, .uint32], results := #[.uint8] } := by
    rw [hRowEq, hLowSig]; rfl
  have hNotPanicTypes : types.isPanicCore = false := by
    have hDeclName : decl.name = ``UInt32.decEq := hMatch.1
    have hNP : Spec.isPanicCore decl.name attr = false := hDeclName ▸ notPanic
    have hE := hEmitted
    unfold Fir.Wasm.externalImport at hE
    simp only [ext, hNP] at hE
    obtain ⟨sig, _, hE⟩ := bind_ok hE
    have hEqRow : {
        key := .external decl.name
        moduleName := "lean.extern"
        itemName := Symbol.spelling decl.name
        signature := sig
        externalTypes? := some ⟨decl.params.map (·.type), decl.type, false⟩ : Fir.Wasm.Import } = row :=
      Except.ok.inj hE
    rw [← hEqRow] at hExtTypes
    injection hExtTypes with hT
    subst hT; rfl
  have hKind : kind? = some .uint8 := by
    rw [hRowSig] at hResEq
    cases kind? with
    | none => simp at hResEq
    | some k =>
      have h0 := congrArg (fun a : Array AbiKind => a[0]?) hResEq
      simp at h0; exact congrArg some h0.symm
  subst hKind
  have hostAt' : hosts.env.funcs[l]? = some (externalFn {
      name := ``UInt32.decEq
      paramTypes := types.params
      resultType := types.result
      signature := row.signature
      isPanicCore := types.isPanicCore } .uint8) := by
    simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt, hHostFn]
  refine mode.lift at_ hostAt' ?_
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨idx, rfl, hCallIdx⟩ :=
    compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit hCall
  obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes hCallIdx
  obtain ⟨actual, there, move⟩ := moved ResidentScalarBox.uint32DecEqFunction (by simp) ⟨k, mem, eq'⟩
  obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move uint32DecEq_hygiene.2.2.2.1) hCallIdx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  have hImpDecl : imp = FirTalos.importDecl row := by
    have hRowsImp := (Linker.rows hosted.adaptedFromSource).imports
    rw [hRowsImp, List.getElem?_map, Array.getElem?_toList, orig] at at_
    exact (Option.some.inj at_).symm
  have hImpParams : imp.params.length = 2 := by rw [hImpDecl]; simp [FirTalos.importDecl, hRowSig]
  have hImpResults : imp.results.length = 1 := by rw [hImpDecl]; simp [FirTalos.importDecl, hRowSig]
  have hPriv : (mod.metaOf ``UInt32.decEq).publicIO = false :=
    site.program.priv ``UInt32.decEq decl found attr ext notPanic
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have hOwned : (mod.metaOf ``UInt32.decEq).resultMode = .owned :=
    (Spec.checkModule_sound (accepted_start site.program.accepted).1).mode found
  have hAdaptU32 : FirTalos.function art.linked ResidentScalarBox.uint32DecEqFunction = .ok fn := by
    have hTermOfRet : ∀ (f : FwFunction), f.body.getLast? = some .ret →
        FirTalos.functionTerminal art.linked f = [] := by
      intro f hLast
      unfold FirTalos.functionTerminal; dsimp only
      cases hChk : Fir.Wasm.checkInstructions
          { module := art.linked, function := f, locals := (f.params ++ f.locals).toList }
          (some []) f.body with
      | error _ => rfl
      | ok flow =>
        have hEq := Linker.functionTerminal_eq (m := art.linked) (f := f) ⟨flow, hChk⟩
        unfold FirTalos.functionTerminal at hEq; dsimp only at hEq
        rw [hChk] at hEq
        rw [hEq, Linker.terminal_eq, hLast]; simp [Linker.ends]
    exact function_of_same same adapt
      ((hTermOfRet ResidentScalarBox.uint32DecEqFunction rfl).trans
        (hTermOfRet k (by rw [same.body]; rfl)).symm)
  let op : ExternalOperation := {
    name := ``UInt32.decEq
    paramTypes := types.params
    resultType := types.result
    signature := row.signature
    isPanicCore := types.isPanicCore }
  refine operation_helper hClosed (translated_emitted site.bytes) func at_ hostAt' ?_ ?_
  · intro a a' b args vs tail rel hInv
    left
    change externalStep op .uint8 a args = .Return vs a' at hInv
    unfold externalStep at hInv
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
    | error _ => rw [hDec] at hInv; simp [trap] at hInv
    | ok lanes =>
      rw [hDec] at hInv
      dsimp only at hInv
      rw [store.pinned rel] at hInv
      have hNotP : (concreteExternalRequest op .uint8 lanes.toArray).isPanicCore = false := hNotPanicTypes
      simp only [ConcreteExternalImpl.invoke, hostedServices, hNotP, Bool.false_eq_true, ↓reduceIte,
        ExternalOracleReply] at hInv
      have hTake : ∃ x y : UInt32, args = [.i32 x, .i32 y] ∧
          lanes = [.word32 (Word32.ofUInt32 x), .word32 (Word32.ofUInt32 y)] := by
        have hSigL : op.signature.params.toList = [.uint32, .uint32] := by simp [op, hRowSig]
        rw [hSigL] at hDec
        match args with
        | [] => simp [decodePhysicalLanes] at hDec
        | [v0] => cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind] at hDec
        | [v0, v1] =>
          cases v0 with
          | i32 x =>
            cases v1 with
            | i32 y =>
              simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure] at hDec
              exact ⟨x, y, rfl, hDec.symm⟩
            | _ => simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind] at hDec
          | _ => simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind] at hDec
        | v0 :: v1 :: _ :: _ =>
          cases v0 <;> try (simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind] at hDec; done)
          cases v1 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind] at hDec
      obtain ⟨x, y, hArgsEq, hLanesEq⟩ := hTake
      have hArgsArr : (concreteExternalRequest op .uint8 lanes.toArray).args.map ConcreteValue.ofLaneValue =
          #[.word32 (Word32.ofUInt32 x), .word32 (Word32.ofUInt32 y)] := by
        simp [concreteExternalRequest, hLanesEq, ConcreteValue.ofLaneValue]
      have hCallName : (concreteExternalRequest op .uint8 lanes.toArray).name = ``UInt32.decEq := rfl
      rw [hCallName, hArgsArr] at hInv
      by_cases hTC : TypedCall mod tables ``UInt32.decEq
          #[.word32 (Word32.ofUInt32 x), .word32 (Word32.ofUInt32 y)] a.host.runtime.heap
      · have hEval : typedTarget mod tables (tableHost mod) ``UInt32.decEq
            #[.word32 (Word32.ofUInt32 x), .word32 (Word32.ofUInt32 y)]
            a.host.runtime.heap a.host.runtime.world =
            .ok (.word32 (Word32.ofUInt32 (if x = y then 1 else 0)))
              a.host.runtime.heap a.host.runtime.world none := by
          obtain ⟨p0, p1, hParams, hT0, hT1, _⟩ := uint32DecEq_params_shape hMatch
          have hAllLent : allLentAt decl.params #[.word32 (Word32.ofUInt32 x), .word32 (Word32.ofUInt32 y)] = true := by
            simp [allLentAt, hParams, paramType, hT0, hT1, isRef]
          have hCont : contentsAt a.host.runtime.heap decl.params
              #[.word32 (Word32.ofUInt32 x), .word32 (Word32.ofUInt32 y)] =
              some [.scalar (.uint32 x), .scalar (.uint32 y)] := by
            simp [contentsAt, hParams, paramType, hT0, hT1, decode, Word32.ofUInt32]
          have hRes : scalarTable ``UInt32.decEq [.scalar (.uint32 x), .scalar (.uint32 y)] =
              some (.scalar (.uint8 (if x = y then 1 else 0))) := by
            unfold scalarTable
            rw [show leafTable ``UInt32.decEq = word32Table ``UInt32.decEq from rfl]
            exact uint32DecEq_matches_word32Table x y
          have hRetT : ImpureType.ofExpr? decl.type = some (.scalar .uint8) := hMatch.2.2
          unfold typedTarget tableHost leafHost
          simp only [hTC, ↓reduceIte, uint32DecEq_not_arrayRead, Bool.false_eq_true,
            found, hAllLent, hOwned, show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
            Bool.and_self, hCont, Option.bind_some, hRes, hRetT]
          by_cases hxy : x = y <;> (simp [hxy, answerable, hasType, build, answer, lane,
            Word32.ofUInt32, Word32.ofUInt8]; rfl)
        simp only [hEval, Bind.bind, Except.bind, pure, Except.pure,
          ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
          physicalOfLane] at hInv
        cases hInv
        have hObsNone : hostedServices.observe (typedTarget mod tables (tableHost mod))
            ((concreteExternalRequest op .uint8 lanes.toArray).event
              a.host.runtime.heap a.host.runtime.world
              (LaneValue.word32 (Word32.ofUInt32 (if x = y then 1 else 0)))
              a.host.runtime.world) = none := by
          simp [hostedServices, ConcreteExternalRequest.event, hNotP, hCallName, hArgsArr, hEval]
        have hRel' := store.silent rel hObsNone
        have hPages : 0 < b.mem.pages := pages_pos_of_allocating_local store.allocating rel
        have hRun := uint32DecEq_runs (sm := art.linked) (n := n) (idx := idx)
          (gf := fn) (b := b) (x := x) (y := y) (tail := tail)
          hClosed hAdaptU32 func hPages
        have hArgsRev : args.reverse ++ tail = .i32 y :: .i32 x :: tail := by rw [hArgsEq]; rfl
        rw [hArgsRev]
        obtain ⟨N, hN⟩ := hRun
        refine ⟨N, fun fuel hFuel => ?_⟩
        obtain ⟨out, b', hRunEq, rfl, rfl⟩ := hN fuel hFuel
        refine ⟨_, b', hRunEq, ?_, ?_⟩
        · simp [hImpResults, Word32.ofUInt32]
        · simpa [replaceRuntime, ConcreteRuntimeState.applyExternalResponse] using hRel'
      · simp only [typedTarget, hTC, ↓reduceIte, Bind.bind, Except.bind, trap] at hInv
        cases hInv
  · intro a a' b args tail msg rel hTrap ended
    have hExh := store.exhausted _ ended
    change externalStep op .uint8 a args = .Trap a' msg at hTrap
    unfold externalStep at hTrap
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
    | error e =>
      have hBad := decodePhysicalLanes_error_not_runtime hDec
      rw [hDec] at hTrap; simp only [trap] at hTrap; cases hTrap
      rcases hExh with ⟨_, h⟩ | ⟨_, h⟩ <;> (simp at h; exact absurd h (hBad _))
    | ok lanes =>
      rw [hDec] at hTrap
      dsimp only at hTrap
      rw [store.pinned rel] at hTrap
      have hNotP : (concreteExternalRequest op .uint8 lanes.toArray).isPanicCore = false := hNotPanicTypes
      simp only [ConcreteExternalImpl.invoke, hostedServices, hNotP, Bool.false_eq_true, ↓reduceIte,
        ExternalOracleReply] at hTrap
      have hTake : ∃ x y : UInt32,
          lanes = [.word32 (Word32.ofUInt32 x), .word32 (Word32.ofUInt32 y)] := by
        have hSigL : op.signature.params.toList = [.uint32, .uint32] := by simp [op, hRowSig]
        rw [hSigL] at hDec
        match args with
        | [] => simp [decodePhysicalLanes] at hDec
        | [v0] => cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind] at hDec
        | [v0, v1] =>
          cases v0 with
          | i32 x =>
            cases v1 with
            | i32 y =>
              simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure] at hDec
              exact ⟨x, y, hDec.symm⟩
            | _ => simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind] at hDec
          | _ => simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind] at hDec
        | v0 :: v1 :: _ :: _ =>
          cases v0 <;> try (simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind] at hDec; done)
          cases v1 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind] at hDec
      obtain ⟨x, y, hLanesEq⟩ := hTake
      have hArgsArr : (concreteExternalRequest op .uint8 lanes.toArray).args.map ConcreteValue.ofLaneValue =
          #[.word32 (Word32.ofUInt32 x), .word32 (Word32.ofUInt32 y)] := by
        simp [concreteExternalRequest, hLanesEq, ConcreteValue.ofLaneValue]
      have hCallName : (concreteExternalRequest op .uint8 lanes.toArray).name = ``UInt32.decEq := rfl
      rw [hCallName, hArgsArr] at hTrap
      by_cases hTC : TypedCall mod tables ``UInt32.decEq
          #[.word32 (Word32.ofUInt32 x), .word32 (Word32.ofUInt32 y)] a.host.runtime.heap
      · have hEval : typedTarget mod tables (tableHost mod) ``UInt32.decEq
            #[.word32 (Word32.ofUInt32 x), .word32 (Word32.ofUInt32 y)]
            a.host.runtime.heap a.host.runtime.world =
            .ok (.word32 (Word32.ofUInt32 (if x = y then 1 else 0)))
              a.host.runtime.heap a.host.runtime.world none := by
          obtain ⟨p0, p1, hParams, hT0, hT1, _⟩ := uint32DecEq_params_shape hMatch
          have hAllLent : allLentAt decl.params #[.word32 (Word32.ofUInt32 x), .word32 (Word32.ofUInt32 y)] = true := by
            simp [allLentAt, hParams, paramType, hT0, hT1, isRef]
          have hCont : contentsAt a.host.runtime.heap decl.params
              #[.word32 (Word32.ofUInt32 x), .word32 (Word32.ofUInt32 y)] =
              some [.scalar (.uint32 x), .scalar (.uint32 y)] := by
            simp [contentsAt, hParams, paramType, hT0, hT1, decode, Word32.ofUInt32]
          have hRes : scalarTable ``UInt32.decEq [.scalar (.uint32 x), .scalar (.uint32 y)] =
              some (.scalar (.uint8 (if x = y then 1 else 0))) := by
            unfold scalarTable
            rw [show leafTable ``UInt32.decEq = word32Table ``UInt32.decEq from rfl]
            exact uint32DecEq_matches_word32Table x y
          have hRetT : ImpureType.ofExpr? decl.type = some (.scalar .uint8) := hMatch.2.2
          unfold typedTarget tableHost leafHost
          simp only [hTC, ↓reduceIte, uint32DecEq_not_arrayRead, Bool.false_eq_true,
            found, hAllLent, hOwned, show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
            Bool.and_self, hCont, Option.bind_some, hRes, hRetT]
          by_cases hxy : x = y <;> (simp [hxy, answerable, hasType, build, answer, lane,
            Word32.ofUInt32, Word32.ofUInt8]; rfl)
        simp only [hEval, Bind.bind, Except.bind, pure, Except.pure,
          ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType] at hTrap
        cases hTrap
      · simp only [typedTarget, hTC, ↓reduceIte, Bind.bind, Except.bind, trap] at hTrap
        cases hTrap
        rcases hExh with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [ConcreteError.toTrap] at h

/-- Complete unconditional `HelperEntry tablePrimitives tableHost` for `UInt32.decEq`. -/
noncomputable def uint32DecEqEntryHost : HelperEntry tablePrimitives tableHost where
  covers m t := ∃ n, t = .declaration n ∧ UInt32DecEqTyped m n
  owns t := t = .declaration ``UInt32.decEq
  owned := by rintro m t ⟨n, rfl, rfl, _⟩; rfl
  make _ t p fs := t = .declaration ``UInt32.decEq ∧
    p = [.call (.declaration ResidentScalarBox.uint32DecEqName)] ∧
    fs = [ResidentScalarBox.uint32DecEqFunction]
  scratch _ := []
  reserved h := (List.not_mem_nil h).elim
  names := by rintro m n ⟨_, eq, rfl, _⟩; cases eq; exact uint32DecEq_not_flat
  ordinary := by
    rintro m n d attr ⟨_, eq, rfl, d', attr', found', ext', notPanic, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases ext'.symm.trans ext
    exact notPanic
  free := by
    rintro _ _ _ _ ⟨_, _, rfl⟩ g hMem
    cases List.mem_singleton.mp hMem
    exact uint32DecEq_hygiene.2.2.1
  falls := by
    rintro _ _ _ _ ⟨_, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact uint32DecEqServed.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact uint32DecEqServed.related p t }
  installed := uint32DecEqInstalled
  operates := uint32DecEqOperates

/-- **Complete unconditional `HelperEntry tablePrimitives tableHostIn` for `UInt32.decEq`**,
closing **100% of `word32Table`** with zero argument conditions in `covers` and zero
signature gap against Lean 4.37.1! -/
noncomputable def uint32DecEqEntry : HelperEntry tablePrimitives tableHostIn :=
  uint32DecEqEntryHost.released
    (fun ⟨n, eq, _⟩ => ⟨n, eq⟩)
    (fun w p ⟨_, eq, t⟩ wf _ _ => by
      cases eq
      obtain ⟨_, _, _, hEq⟩ := uint32DecEq_answers p t wf
      exact .inr ⟨_, (hEq _ w).1⟩)


end FirTalos.Linking.Joint.UInt32DecEq
