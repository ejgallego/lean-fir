import Batteries.Tactic.OpenPrivate
import Fir.Compiler.PrimitiveSignatures
import FirTalos.Binary.ExternalNameSteps
import FirTalos.Binary.JointReleased
import FirTalos.Binary.JointStringRead
import FirTalos.Binary.LinkerMiscResident

/-!
# Unconditional Joint-Table Entry for `UInt32.decEq`

Provides `FirTalos.Linking.Joint.UInt32DecEq.uint32DecEqEntry : HelperEntry tablePrimitives tableHostIn`,
closing 100% of `Fir.Compiler.Primitives.word32Table` with zero argument conditions in `covers`
and zero signature gap against Lean 4.37.1 (`[(scalar .uint32, false), (scalar .uint32, false)] -> scalar .uint8`).

- Consumes `LinkerMiscResident.uint32DecEq_runs`, `scalarBox_uint32DecEq_installs`,
  `uint32DecEq_other_step_slots_id`, and `uint32DecEq_hygiene`.
- Tracks the non-imported case via `PlanInvariant` (`UInt32DecEqNames`), since
  `ResidentScalarBox.rewriteInstruction` rewrites `UInt32.decEq` unconditionally.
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
open FirTalos.Linker (PlanResult persistentPlan probeModule planTargets bind_ok)
open FirTalos.Linking.Joint.StringRead (HasExtImport)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private applyStep applySteps applyPersistentPlan isTailCallStep rewriteFunctionBatch
  rewriteInstructionBatch rewriteInstructionsBatch RewritePlan RewritePlan.mk
  RewritePlan.callSiteRewrites RewritePlan.callRewrites
  transform rewriteProbeName rewriteProbeLabel
  from Fir.Wasm.Emit.ResidentLinker
open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private runtimeOpWithRewrites_keeps_import runtimeOp_keeps_import
  hasExtImport_of_decl_filter hasExtImport_of_runtime_filter
  Post.runtimeOpsUnchecked_of Post.mutBindings Post.cacheRewind_of
  transform_ok mapError_ok from FirTalos.Binary.JointStringRead
open private string_selected_slots byteArray_selected_slots not_contains_of_not_mem
  decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead
open private installClosureApplicationGlobals validateInput validateOutput
  internalizeOperationUnchecked internalizeOperationsUnchecked internalizeOperation
  internalizeOperationWithCallSiteRewrites getObjTagNatFunction RuntimeBinding
  RuntimeBinding.operation RuntimeBinding.name RuntimeBinding.function
  rewriteRuntimeInstructionBatch rewriteRuntimeFunction
  readProjectionFunction objectProjectionFunction usizeProjectionFunction scalarProjectionFunction wordProjection
  isClosureApplicationOperation existingClosureApplicationGlobals closureProjectionFunction
  takeClosureApplicationFunction closureMatchFunction
  from Fir.Wasm.Emit.ResidentRuntime
open private internalizeMatching operationName naturalFunction stringFunction
  from Fir.Wasm.Emit.ResidentLiteral
open private installCacheAwareRewind markPersistentFunction cacheSetFunction retainedObjectCache
  from Fir.Wasm.Emit.ResidentCache
open private internalizeBindings Binding Binding.operation Binding.name Binding.function
  rawAddressPrefix objectSetFunction scalarSetFunction usizeSetFunction
  from Fir.Wasm.Emit.ResidentMutation
open private incrementOnceFunction from Fir.Wasm.Emit.ResidentReferenceCount
open private specializeCheckedDecrementInstructions decrementWrapper deleteWrapper operationFunction
  from Fir.Wasm.Emit.ResidentRelease
open private rewriteInstructions rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentCallSite
open private BinaryNames.instructions from Fir.Wasm.Emit.BinaryNames
open private installPanic ResidentPanicReport.validateOutput from Fir.Wasm.Emit.ResidentPanicReport
open private routeOne singletonResult? freshEvaluator from Fir.Wasm.Emit.CachedExport
open private core_bind fun_sizeOf alt_sizeOf from Fir.Wasm.LoweredCalls
open private ResidentConstructor.installBinding ResidentConstructor.Binding
  ResidentConstructor.Binding.operation ResidentConstructor.Binding.name ResidentConstructor.Binding.function
  ResidentConstructor.rewriteFunction ResidentConstructor.rewriteInstruction
  ResidentConstructor.typedAddressResult
  from Fir.Wasm.Emit.ResidentConstructor
open private ResidentLiteral.installBinding ResidentLiteral.Binding
  ResidentLiteral.Binding.operation ResidentLiteral.Binding.name ResidentLiteral.Binding.function
  ResidentLiteral.rewriteFunction ResidentLiteral.rewriteInstruction ResidentLiteral.retagAddress
  from Fir.Wasm.Emit.ResidentLiteral
open private ResidentClosureAllocation.HelperKey ResidentClosureAllocation.HelperKey.fields
  ResidentClosureAllocation.HelperKey.result
  ResidentClosureAllocation.Binding ResidentClosureAllocation.Binding.key
  ResidentClosureAllocation.Binding.name ResidentClosureAllocation.Binding.function
  ResidentClosureAllocation.RewriteBinding ResidentClosureAllocation.RewriteBinding.mk
  ResidentClosureAllocation.RewriteBinding.name
  ResidentClosureAllocation.rewriteInstructions ResidentClosureAllocation.rewriteInstruction
  ResidentClosureAllocation.partialApplicationFunctionForKey
  from Fir.Wasm.Emit.ResidentClosureAllocation
open private ResidentReferenceCount.Binding ResidentReferenceCount.Binding.operation
  ResidentReferenceCount.Binding.name ResidentReferenceCount.Binding.function
  ResidentReferenceCount.rewriteInstruction
  from Fir.Wasm.Emit.ResidentReferenceCount
open private ResidentRelease.rewriteFunction ResidentRelease.rewriteInstruction
  from Fir.Wasm.Emit.ResidentRelease
open private ResidentCache.rewriteFunction ResidentCache.rewriteInstruction
  from Fir.Wasm.Emit.ResidentCache
open private ResidentScalarBox.Binding ResidentScalarBox.Binding.mk ResidentScalarBox.Binding.operation
  ResidentScalarBox.Binding.name ResidentScalarBox.Binding.function
  ResidentScalarBox.rewriteInstruction ResidentScalarBox.installBinding
  ResidentScalarBox.runtimeName? ResidentScalarBox.runtimeFunction
  from Fir.Wasm.Emit.ResidentScalarBox
open private ResidentNumeric.rewriteFunction ResidentNumeric.rewriteInstruction
  from Fir.Wasm.Emit.ResidentNumeric
open private ResidentBigNumeric.rewriteFunction ResidentBigNumeric.rewriteInstruction
  ResidentBigNumeric.replacementNames ResidentBigNumeric.internalCallSiteRewrites
  from Fir.Wasm.Emit.ResidentBigNumeric
open private ResidentNatArithmetic.rewriteInstruction
  from Fir.Wasm.Emit.ResidentNatArithmetic
open private batch from FirTalos.Binary.ExternalNamePlan
open private ResidentFixedWidth.internalizeSelected ResidentFixedWidth.rewriteInstruction
  from Fir.Wasm.Emit.ResidentFixedWidth
open private ResidentFloat.internalizeRuntime ResidentFloat.internalizeRuntimeOne
  ResidentFloat.rewriteRuntimeFunction ResidentFloat.rewriteRuntimeInstruction
  ResidentFloat.rewriteExternalInstruction ResidentFloat.runtimeName? ResidentFloat.runtimeFunction
  from Fir.Wasm.Emit.ResidentFloat
open private ResidentArray.internalizeSelected ResidentArray.functionsFor
  ResidentArray.rewriteInstruction
  from Fir.Wasm.Emit.ResidentArray
open private ResidentByteArray.internalizeSelected ResidentByteArray.functionsFor
  ResidentByteArray.rewriteInstruction
  from Fir.Wasm.Emit.ResidentByteArray
open private ResidentNatMod.rewriteInstruction from Fir.Wasm.Emit.ResidentNatMod
open private ResidentNatShift.rewriteInstruction from Fir.Wasm.Emit.ResidentNatShift
open private ResidentPlatform.rewriteInstruction from Fir.Wasm.Emit.ResidentPlatform
open private ResidentUSize.rewriteInstruction from Fir.Wasm.Emit.ResidentUSize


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
  total w p t wf _ _ _ := by
    obtain ⟨x, y, _, hEq⟩ := uint32DecEq_answers p t wf
    exact ⟨_, _, (hEq _ w).1⟩
  related {m entry tables q h h' s am args w v} p t wf _ live mem vals ok := by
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

Because `ResidentScalarBox.rewriteInstruction` unconditionally rewrites `UInt32.decEq` even when
`presentExternal = false`, we track a clean `PlanInvariant` (`UInt32DecEqNames`) showing that
whenever `.scalarBoxesAvailable` is still pending, either `UInt32.decEq` is present in `m.imports`
or every function in `m.functions` either has a non-block, non-call instruction (`¬ Cells f`) or
contains no call to `.declaration ``UInt32.decEq` anywhere in its body. -/

/-- Instruction that is a terminal or structured control/set instruction (never `.block`,
`.call`, or `.localGet`, so never deleted by `specializeCheckedDecrementInstructions` and never
satisfies `Cells`). -/
private def IsTerminalOrControl : Ins → Prop
  | .ret | .unreachable | .br _ | .ifElse _ _ | .loop _ _ | .localSet _ => True
  | _ => False

/-- Body containing at least one `IsTerminalOrControl` instruction. -/
private def HasNonBlockNonCall (body : List Ins) : Prop :=
  ∃ i ∈ body, IsTerminalOrControl i

/-- A function that either cannot satisfy `Cells` (via an `IsTerminalOrControl` instruction)
or makes no call to `.declaration ``UInt32.decEq` anywhere in its body. -/
private def SafeUInt32DecEqFn (f : FwFunction) : Prop :=
  HasNonBlockNonCall f.body ∨ Calls (· ≠ ``UInt32.decEq) f.body (fun _ => True)

private theorem safeFn_of_ret {f : FwFunction} (h : .ret ∈ f.body) : SafeUInt32DecEqFn f :=
  .inl ⟨.ret, h, trivial⟩

private theorem safeFn_of_unreach {f : FwFunction} (h : .unreachable ∈ f.body) : SafeUInt32DecEqFn f :=
  .inl ⟨.unreachable, h, trivial⟩

private theorem safeFn_of_ifElse {f : FwFunction} {a b : List Ins}
    (h : .ifElse a b ∈ f.body) : SafeUInt32DecEqFn f :=
  .inl ⟨.ifElse a b, h, trivial⟩

private theorem safeFn_of_localSet {f : FwFunction} {v : FVarId}
    (h : .localSet v ∈ f.body) : SafeUInt32DecEqFn f :=
  .inl ⟨.localSet v, h, trivial⟩

private theorem safeFn_no_cell {f : FwFunction} (hSafe : SafeUInt32DecEqFn f) (hCells : Cells f)
    {j : Nat} {l : FVarId} (hAt : f.body[j]? = some (.block l [.call (.declaration ``UInt32.decEq)])) :
    False := by
  rcases hSafe with ⟨i, hi, htc⟩ | hCalls
  · obtain ⟨l', b', rfl⟩ := hCells.blocks i hi
    exact htc
  · have hMem : Instruction.block l [.call (.declaration ``UInt32.decEq)] ∈ f.body :=
      List.mem_of_getElem? hAt
    have hWalk : ∀ (xs : List Ins), Calls (· ≠ ``UInt32.decEq) xs (fun _ => True) →
        ∀ x ∈ xs, CallsOne (· ≠ ``UInt32.decEq) x (fun _ => True) := by
      intro xs
      induction xs with
      | nil => intro _ _ hm; cases hm
      | cons hd tl ih =>
        intro hc x hm
        rw [Calls] at hc
        rcases List.mem_cons.mp hm with rfl | htl
        · exact hc.1
        · exact ih hc.2 x htl
    have hOne := hWalk f.body hCalls _ hMem
    rw [CallsOne, Calls, CallsOne] at hOne
    exact hOne.1 rfl

private theorem calls_append_iff {P : Name → Prop} {W : RuntimeOp → Prop} (xs ys : List Ins) :
    Calls P (xs ++ ys) W ↔ Calls P xs W ∧ Calls P ys W := by
  induction xs with
  | nil => simp [Calls]
  | cons x xs ih =>
    simp only [List.cons_append, Calls, ih, and_assoc]

private theorem noExtImport_of_any_filter {m : FwModule}
    (h : m.imports.any (·.declaration? == some ``UInt32.decEq) = false)
    (p : Fir.Wasm.Import → Bool) :
    (m.imports.filter p).any (·.declaration? == some ``UInt32.decEq) = false := by
  cases hAny : (m.imports.filter p).any (·.declaration? == some ``UInt32.decEq) with
  | false => rfl
  | true =>
    obtain ⟨imp, hMem, hEq⟩ := Array.any_eq_true'.mp hAny
    have hIn : m.imports.any (·.declaration? == some ``UInt32.decEq) = true :=
      Array.any_eq_true'.mpr ⟨imp, (Array.mem_filter.mp hMem).1, hEq⟩
    rw [h] at hIn; cases hIn

private theorem hasNonBlockNonCall_of_rewriter {φ : Ins → Ins} (w : Rewriter φ)
    {body : List Ins} (h : HasNonBlockNonCall body) :
    HasNonBlockNonCall (body.map φ) := by
  obtain ⟨i, hi, htc⟩ := h
  refine ⟨φ i, List.mem_map_of_mem hi, ?_⟩
  cases i with
  | ret | unreachable | br _ | localSet _ =>
    rw [w.other _ (fun _ hc => by cases hc) (fun _ _ hc => by cases hc)
      (fun _ _ hc => by cases hc) (fun _ _ hc => by cases hc)]
    exact trivial
  | loop l b => rw [w.loop]; exact trivial
  | ifElse a b => rw [w.ifElse]; exact trivial
  | _ => exact htc.elim

mutual
private theorem mapCalls_preserves_calls {fd : Name → Name} {fr : RuntimeOp → Option Name}
    (hFd : ∀ n, n ≠ ``UInt32.decEq → fd n ≠ ``UInt32.decEq)
    (hFr : ∀ op nm, fr op = some nm → nm ≠ ``UInt32.decEq) :
    ∀ (p : List Ins), Calls (· ≠ ``UInt32.decEq) p (fun _ => True) →
      Calls (· ≠ ``UInt32.decEq) (p.map (Instruction.mapCalls fd fr)) (fun _ => True)
  | [], _ => by simp [Calls]
  | i :: is, hc => by
    rw [Calls] at hc
    rw [List.map_cons, Calls]
    exact ⟨mapCalls_preserves_callsOne hFd hFr i hc.1, mapCalls_preserves_calls hFd hFr is hc.2⟩
termination_by p => sizeOf p

private theorem mapCalls_preserves_callsOne {fd : Name → Name} {fr : RuntimeOp → Option Name}
    (hFd : ∀ n, n ≠ ``UInt32.decEq → fd n ≠ ``UInt32.decEq)
    (hFr : ∀ op nm, fr op = some nm → nm ≠ ``UInt32.decEq) :
    ∀ (i : Ins), CallsOne (· ≠ ``UInt32.decEq) i (fun _ => True) →
      CallsOne (· ≠ ``UInt32.decEq) (Instruction.mapCalls fd fr i) (fun _ => True)
  | i, hc => by
    cases i with
    | call t =>
      cases t with
      | declaration n =>
        rw [CallsOne] at hc
        simp only [Instruction.mapCalls, CallsOne]
        exact hFd n hc
      | runtime op =>
        simp only [Instruction.mapCalls]
        cases hO : fr op with
        | none => simp [CallsOne]
        | some nm =>
          simp only [CallsOne]
          exact hFr op nm hO
    | block l b =>
      rw [CallsOne] at hc
      simp only [Instruction.mapCalls, CallsOne]
      exact mapCalls_preserves_calls hFd hFr b hc
    | loop l b =>
      rw [CallsOne] at hc
      simp only [Instruction.mapCalls, CallsOne]
      exact mapCalls_preserves_calls hFd hFr b hc
    | ifElse a b =>
      rw [CallsOne] at hc
      simp only [Instruction.mapCalls, CallsOne]
      exact ⟨mapCalls_preserves_calls hFd hFr a hc.1, mapCalls_preserves_calls hFd hFr b hc.2⟩
    | _ => simp [Instruction.mapCalls, CallsOne]
termination_by i => sizeOf i
end

private theorem safeFn_of_mapCalls {fd : Name → Name} {fr : RuntimeOp → Option Name}
    (hFd : ∀ n, n ≠ ``UInt32.decEq → fd n ≠ ``UInt32.decEq)
    (hFr : ∀ op nm, fr op = some nm → nm ≠ ``UInt32.decEq)
    {f : FwFunction} (h : SafeUInt32DecEqFn f) :
    SafeUInt32DecEqFn { f with body := f.body.map (Instruction.mapCalls fd fr) } := by
  rcases h with hNB | hCalls
  · exact .inl (hasNonBlockNonCall_of_rewriter (Rewriter.mapCalls fd fr) hNB)
  · exact .inr (mapCalls_preserves_calls hFd hFr f.body hCalls)

private theorem safeFn_of_mapCalls_id_helper {fr : RuntimeOp → Option Name}
    (hFr : ∀ op nm, fr op = some nm → nm ≠ ``UInt32.decEq)
    {f : FwFunction} (h : SafeUInt32DecEqFn f) :
    SafeUInt32DecEqFn { f with body := f.body.map (Instruction.mapCalls id fr) } :=
  safeFn_of_mapCalls (fun _ hNe => hNe) hFr h

private theorem flat_ne_uint32DecEq {n : Name} (h : FirTalos.Binary.ExternalNames.Flat n) :
    n ≠ ``UInt32.decEq := fun hEq => uint32DecEq_not_flat (hEq ▸ h)

private theorem isSimple_ne_uint32DecEq (s : String) : Name.mkSimple s ≠ ``UInt32.decEq :=
  flat_ne_uint32DecEq ⟨s, rfl⟩

/-! ### `HasNonBlockNonCall` for every function in `start` (`s` after `Front`) -/

private theorem compileJump_hasNonBlockNonCall {ctx : Fir.Wasm.Context}
    {fvarId : FVarId} {args : Array (LCNF.Arg .impure)} {body : List Ins}
    (ok : Fir.Wasm.compileJump ctx fvarId args = .ok body) :
    HasNonBlockNonCall body := by
  unfold Fir.Wasm.compileJump at ok
  cases hJ : Fir.Wasm.findJoinPoint? ctx.joins fvarId with
  | none => simp [hJ] at ok
  | some decl =>
    simp only [hJ, Bind.bind, Except.bind] at ok
    split at ok
    · simp at ok
    · obtain ⟨_, _, ok⟩ := bind_ok ok
      cases ok
      exact ⟨.br fvarId, by simp, trivial⟩

private theorem compileCaseChainWithM_compileM_hasNonBlockNonCall
    (ctx : Fir.Wasm.Context) (mode : Fir.Wasm.CaseDiscriminatorMode) (discr : FVarId)
    (alts : List (LCNF.Alt .impure)) (fb : List Ins)
    (hFb : HasNonBlockNonCall fb)
    {res : List Ins}
    (ok : Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCodeCore ctx) mode discr alts fb = some (.ok res)) :
    HasNonBlockNonCall res := by
  induction alts with
  | nil =>
    simp only [Fir.Wasm.compileCaseChainWithM] at ok
    cases ok; exact hFb
  | cons alt rest ih =>
    cases alt with
    | default _ =>
      simp only [Fir.Wasm.compileCaseChainWithM] at ok
      exact ih ok
    | ctorAlt info code =>
      simp only [Fir.Wasm.compileCaseChainWithM] at ok
      cases hFit : Fir.Wasm.caseConstructorTagFits mode info with
      | false =>
        simp only [hFit, Bool.false_eq_true, ↓reduceIte] at ok
        cases ok
      | true =>
        simp only [hFit, ↓reduceIte] at ok
        obtain ⟨w1, _, ok⟩ := core_bind ok
        obtain ⟨w2, _, ok⟩ := core_bind ok
        change some (Except.ok _) = some (Except.ok res) at ok
        cases ok
        exact ⟨.ifElse w1 w2, by simp, trivial⟩
    | alt _ _ _ h => nomatch h

private theorem compileCodeCore_hasNonBlockNonCall (code : LCNF.Code .impure)
    {ctx : Fir.Wasm.Context} {body : List Ins}
    (ok : Fir.Wasm.compileCodeCore ctx code = some (.ok body)) :
    HasNonBlockNonCall body := by
  rw [Fir.Wasm.compileCodeCore.eq_def] at ok
  cases code with
  | «let» d k =>
    obtain ⟨v, _, ok⟩ := core_bind ok
    obtain ⟨r, _, ok⟩ := core_bind ok
    cases ok
    exact ⟨.localSet d.fvarId, by simp, trivial⟩
  | «fun» _ _ h => nomatch h
  | jp d k =>
    obtain ⟨e, _, ok⟩ := core_bind ok
    obtain ⟨b, hb, ok⟩ := core_bind ok
    cases ok
    have := fun_sizeOf d k
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall d.value hb
    exact ⟨i, List.mem_cons_of_mem _ hi, htc⟩
  | jmp fvarId args =>
    dsimp only at ok
    exact compileJump_hasNonBlockNonCall (Option.some.inj ok)
  | cases cs =>
    obtain ⟨fb, hf, ok⟩ := core_bind ok
    have hFb : HasNonBlockNonCall fb := by
      unfold Fir.Wasm.compileCaseFallbackWithM at hf
      split at hf
      · next d found =>
        have hMem := List.mem_of_find?_eq_some found
        have : sizeOf d < sizeOf (LCNF.Code.cases cs) :=
          Nat.lt_trans (by simp_wf) (alt_sizeOf hMem)
        exact compileCodeCore_hasNonBlockNonCall d hf
      · rename_i hNomatch; exact nomatch hNomatch
      · cases hf; exact ⟨.unreachable, by simp, trivial⟩
      · cases hf; exact ⟨.unreachable, by simp, trivial⟩
    exact compileCaseChainWithM_compileM_hasNonBlockNonCall ctx _ cs.discr cs.alts.toList fb hFb ok
  | «return» x =>
    obtain ⟨r, _, ok⟩ := core_bind ok
    cases ok
    exact ⟨.ret, by simp, trivial⟩
  | unreach _ =>
    cases ok
    exact ⟨.unreachable, by simp, trivial⟩
  | oset _ _ _ k =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    exact ⟨i, by simp [hi], htc⟩
  | uset _ _ _ k =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    exact ⟨i, by simp [hi], htc⟩
  | sset _ _ _ _ _ k =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    exact ⟨i, by simp [hi], htc⟩
  | setTag _ _ k =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    exact ⟨i, by simp [hi], htc⟩
  | inc _ _ _ pers k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    split at ok
    · cases ok; exact ⟨i, hi, htc⟩
    · obtain ⟨_, _, ok⟩ := core_bind ok
      cases ok; exact ⟨i, by simp [hi], htc⟩
  | dec _ _ _ pers _ k =>
    obtain ⟨r, hr, ok⟩ := core_bind ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    split at ok
    · cases ok; exact ⟨i, hi, htc⟩
    · obtain ⟨_, _, ok⟩ := core_bind ok
      cases ok; exact ⟨i, by simp [hi], htc⟩
  | del _ k =>
    obtain ⟨_, _, ok⟩ := core_bind ok
    obtain ⟨r, hr, ok⟩ := core_bind ok
    cases ok
    obtain ⟨i, hi, htc⟩ := compileCodeCore_hasNonBlockNonCall k hr
    exact ⟨i, by simp [hi], htc⟩
termination_by sizeOf code

private theorem lower_hasNonBlockNonCall {program : ImpureProgram} {m : FwModule}
    (ok : Fir.Wasm.lower program = .ok m) :
    ∀ f ∈ m.functions, HasNonBlockNonCall f.body := by
  have hDeclOne : ∀ d g,
      Fir.Wasm.lowerDeclWithClosureCandidates program (Fir.Wasm.cachedDeclarationNames program) none d =
        .ok (some g) →
      HasNonBlockNonCall g.body := by
    intro d g h1
    unfold Fir.Wasm.lowerDeclWithClosureCandidates at h1
    dsimp only at h1
    cases hV : d.value with
    | extern _ => rw [hV] at h1; cases h1
    | code code =>
      rw [hV] at h1
      dsimp only at h1
      obtain ⟨_, _, h1⟩ := bind_ok h1
      obtain ⟨_, _, h1⟩ := bind_ok h1
      obtain ⟨_, _, h1⟩ := bind_ok h1
      obtain ⟨body, hBody, h1⟩ := bind_ok h1
      have hCore := Fir.Wasm.finishCompileResult_eq_ok_iff.mp hBody
      have hNB := compileCodeCore_hasNonBlockNonCall code hCore
      cases hEff : Fir.Wasm.effectiveDeclarationResultKind? d with
      | some kind =>
        simp only [hEff] at h1; cases h1; exact hNB
      | none =>
        simp only [hEff] at h1
        cases hRk : Fir.Wasm.resultKinds d.type with
        | error _ => simp [hRk] at h1
        | ok _ => simp [hRk] at h1; cases h1; exact hNB
  have hFilterMap : ∀ (xs : List (LCNF.Decl .impure)) (ys : List FwFunction),
      xs.filterMapM (Fir.Wasm.lowerDeclWithClosureCandidates program
        (Fir.Wasm.cachedDeclarationNames program) none) = .ok ys →
      ∀ g ∈ ys, HasNonBlockNonCall g.body := by
    intro xs
    induction xs with
    | nil => intro ys h; cases h; intro _ hm; cases hm
    | cons d ds ih =>
      intro ys h
      rw [List.filterMapM_cons] at h
      obtain ⟨opt, h1, h⟩ := bind_ok h
      cases opt with
      | none => exact ih ys h
      | some g0 =>
        obtain ⟨rest, h2, h⟩ := bind_ok h
        cases h
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact hDeclOne d g h1
        · exact ih rest h2 g hg'
  unfold Fir.Wasm.lower Fir.Wasm.lowerWithClosureTargetFilter at ok
  obtain ⟨declared, hD, ok⟩ := bind_ok ok
  have hDecSafe : ∀ f ∈ declared, HasNonBlockNonCall f.body := by
    have hL : program.decls.toList.filterMapM
        (Fir.Wasm.lowerDeclWithClosureCandidates program
          (Fir.Wasm.cachedDeclarationNames program) none) = .ok declared.toList := by
      dsimp only [Option.map] at hD
      rw [← Array.toList_filterMapM, hD]; rfl
    exact fun f hf => hFilterMap _ _ hL f (Array.mem_toList_iff.mpr hf)
  have hPost : Post (fun o : FwModule => ∀ f ∈ o.functions, HasNonBlockNonCall f.body) ((do
      let applied := Fir.Wasm.applyFunctions program (Option.getD none program.decls) declared
      unless program.decls.all fun decl => (Fir.Wasm.applyArity? decl.name).isNone do
        throw (Fir.Wasm.CompileError.malformed "a declaration uses the name of a generated apply function")
      let functions := declared ++ applied
      let operations := Fir.Wasm.collectRuntimeOps functions
      unless operations.all RuntimeOp.abiWellFormed do
        throw (Fir.Wasm.CompileError.malformed "generated runtime operation violates the semantic ABI")
      let runtimeImports := operations.mapIdx Fir.Wasm.runtimeImport
      let externalImports ← program.decls.filterMapM fun decl =>
        match decl.value with
        | .extern _ => do
            match Fir.Wasm.externalImport decl with
            | .ok import_ => return some import_
            | .error error => throw (Fir.Wasm.CompileError.abi error)
        | .code _ => pure none
      let exports := declared.map (·.name)
      return {
        imports := runtimeImports ++ externalImports
        functions
        exports
        initializers := Fir.Wasm.cachedDeclarationNames program
        runtimeOperations := operations
        closureDispatch := Fir.Wasm.collectClosureDispatch operations
        closureDescriptors := Fir.Wasm.collectClosureDescriptors operations }) :
      Except Fir.Wasm.CompileError FwModule) := by
    post
    intro f hf
    rcases Array.mem_append.mp hf with hMemD | hMemA
    · exact hDecSafe f hMemD
    · unfold Fir.Wasm.applyFunctions at hMemA
      obtain ⟨i, _, rfl⟩ := Array.mem_map.mp hMemA
      exact ⟨.ret, by simp [Fir.Wasm.applyFunction], trivial⟩
  exact hPost m ok

private theorem tailCall_rewriteFunction_hasNonBlockNonCall {f : FwFunction}
    (h : HasNonBlockNonCall f.body) :
    HasNonBlockNonCall (TailCall.rewriteFunction f).1.body := by
  unfold TailCall.rewriteFunction
  split
  · exact h
  · refine ⟨_, List.mem_cons_self .., trivial⟩

private theorem binaryNames_instructions_hasNonBlockNonCall (ren : Name → Name) :
    ∀ (ins : List Ins), HasNonBlockNonCall ins → HasNonBlockNonCall (BinaryNames.instructions ren ins)
  | [], ⟨_, hi, _⟩ => nomatch hi
  | i :: rest, ⟨k, hk, htc⟩ => by
    rcases List.mem_cons.mp hk with rfl | hrest
    · cases k with
      | ret => exact ⟨.ret, by simp [BinaryNames.instructions], trivial⟩
      | unreachable => exact ⟨.unreachable, by simp [BinaryNames.instructions], trivial⟩
      | br l => exact ⟨.br l, by simp [BinaryNames.instructions], trivial⟩
      | localSet v =>
        exact ⟨.localSet (Fir.Wasm.Symbol.binaryLocalName v), by simp [BinaryNames.instructions], trivial⟩
      | loop l b =>
        exact ⟨.loop l (BinaryNames.instructions ren b), by simp [BinaryNames.instructions], trivial⟩
      | ifElse a b =>
        exact ⟨.ifElse (BinaryNames.instructions ren a) (BinaryNames.instructions ren b),
          by simp [BinaryNames.instructions], trivial⟩
      | _ => exact htc.elim
    · obtain ⟨x, hx, hxtc⟩ := binaryNames_instructions_hasNonBlockNonCall ren rest ⟨k, hrest, htc⟩
      cases i with
      | call t => cases t <;> exact ⟨x, by simp [BinaryNames.instructions, hx], hxtc⟩
      | _ => exact ⟨x, by simp [BinaryNames.instructions, hx], hxtc⟩

private theorem specializeCheckedDec_hasNonBlockNonCall (locals : Fir.Wasm.LocalKinds) :
    ∀ (ins : List Ins), HasNonBlockNonCall ins →
      HasNonBlockNonCall (specializeCheckedDecrementInstructions locals ins)
  | [], ⟨_, hi, _⟩ => nomatch hi
  | i :: rest, ⟨k, hk, htc⟩ => by
    unfold specializeCheckedDecrementInstructions
    split
    · rename_i hNil; cases hNil
    · rename_i v a of_ rest' hEq
      have hRest' : k ∈ rest' := by
        rw [hEq] at hk
        rcases List.mem_cons.mp hk with rfl | hk1
        · exact htc.elim
        · rcases List.mem_cons.mp hk1 with rfl | hk2
          · exact htc.elim
          · exact hk2
      have hSz : sizeOf rest' < sizeOf (i :: rest) := by rw [hEq]; simp_wf; omega
      obtain ⟨y, hy, hytc⟩ := specializeCheckedDec_hasNonBlockNonCall locals rest' ⟨k, hRest', htc⟩
      split
      · exact ⟨y, hy, hytc⟩
      · exact ⟨y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy), hytc⟩
    · rename_i hd tl _ hEq
      injection hEq with hHd hTl; subst hHd; subst hTl
      rcases List.mem_cons.mp hk with rfl | hrest
      · cases k with
        | ret | unreachable | br _ | localSet _ =>
          exact ⟨_, List.mem_cons_self .., trivial⟩
        | loop l b =>
          exact ⟨.loop l (specializeCheckedDecrementInstructions locals b),
            List.mem_cons_self .., trivial⟩
        | ifElse a b =>
          exact ⟨.ifElse (specializeCheckedDecrementInstructions locals a)
            (specializeCheckedDecrementInstructions locals b),
            List.mem_cons_self .., trivial⟩
        | _ => exact htc.elim
      · obtain ⟨x, hx, hxtc⟩ := specializeCheckedDec_hasNonBlockNonCall locals rest ⟨k, hrest, htc⟩
        exact ⟨x, List.mem_cons_of_mem _ hx, hxtc⟩
termination_by ins => sizeOf ins

private theorem installFunctions_hasNonBlockNonCall {m0 p : FwModule}
    {d : ResidentPanicReport.Descriptor}
    (h0 : ∀ f ∈ m0.functions, HasNonBlockNonCall f.body)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes } m0 = .ok (p, d)) :
    ∀ f ∈ p.functions, HasNonBlockNonCall f.body := by
  have hPanP : ∀ m1, (∀ f ∈ m1.functions, HasNonBlockNonCall f.body) →
      Post (fun o : FwModule => ∀ f ∈ o.functions, HasNonBlockNonCall f.body) (installPanic m1) := by
    intro m1 h1
    unfold installPanic
    post
    all_goals intro f hf
    · rcases Array.mem_push.mp hf with hOld | rfl
      · exact h1 f hOld
      · exact ⟨.ret, by simp [ResidentPanicReport.panicFunction], trivial⟩
    · exact h1 f hf
  have hValOut : ∀ (m2 : FwModule), (∀ f ∈ m2.functions, HasNonBlockNonCall f.body) →
      Post (fun o : FwModule => ∀ f ∈ o.functions, HasNonBlockNonCall f.body)
        (ResidentPanicReport.validateOutput m2) := by
    intro m2 h2 o ho
    unfold ResidentPanicReport.validateOutput at ho
    cases hV : Fir.Wasm.validateModule m2 with
    | error _ => simp [hV, Except.mapError, Except.map] at ho
    | ok _ =>
      simp only [hV, Except.mapError, Except.map, Except.ok.injEq] at ho
      subst ho; exact h2
  have hInst : Post (fun r : FwModule × ResidentPanicReport.Descriptor =>
      ∀ f ∈ r.1.functions, HasNonBlockNonCall f.body)
      (ResidentPanicReport.installFunctions { capacity := floorReportBytes } m0) := by
    unfold ResidentPanicReport.installFunctions
    refine Post.keep fun _ _ => ?_
    refine Post.ite (fun _ => ?_) (fun _ => Post.throwBind)
    refine Post.keep fun _ _ => ?_
    refine Post.keep fun desc _ => ?_
    refine Post.bind (fun o : FwModule => ∀ f ∈ o.functions, HasNonBlockNonCall f.body)
      (hPanP _ h0) (fun m1 h1 => ?_)
    refine Post.bind (fun o : FwModule => ∀ f ∈ o.functions, HasNonBlockNonCall f.body)
      (hValOut _ (fun f hf => by
        rcases Array.mem_append.mp hf with hOld | hNew
        · exact h1 f hOld
        · simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hNew
          rcases hNew with rfl | rfl
          · exact ⟨_, List.mem_append_left _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), trivial⟩
          · exact ⟨.ret, by simp [ResidentPanicReport.resetFunction], trivial⟩))
      (fun res h2 => Post.pure h2)
  exact hInst (p, d) install

private theorem routeOne_hasNonBlockNonCall {m0 out : FwModule} {x : Name}
    (h0 : ∀ f ∈ m0.functions, HasNonBlockNonCall f.body)
    (ok : routeOne m0 x = .ok out) :
    ∀ f ∈ out.functions, HasNonBlockNonCall f.body := by
  unfold routeOne at ok
  cases hSlot : m0.initializers.findIdx? (· == x) with
  | none => simp only [hSlot] at ok; cases ok; exact h0
  | some slot =>
    simp only [hSlot] at ok
    cases hIdx : m0.functions.findIdx? (·.name == x) with
    | none => simp only [hIdx] at ok; cases ok; exact h0
    | some idx =>
      have hLt : idx < m0.functions.size :=
        (Array.findIdx?_eq_some_iff_getElem.mp hIdx).1
      simp only [hIdx] at ok
      cases hRes : singletonResult? m0.functions[idx]!.results with
      | none => simp [hRes] at ok
      | some kind =>
        simp only [hRes] at ok
        split at ok
        · have hNew : ∀ out',
              out' = { m0 with
                functions := (m0.functions.set! idx
                  { m0.functions[idx]! with locals := #[], body := CachedExport.loadBody x slot kind (freshEvaluator m0 x) }).push
                  { m0.functions[idx]! with name := freshEvaluator m0 x } } →
              ∀ f ∈ out'.functions, HasNonBlockNonCall f.body := by
            rintro _ rfl f hf
            rcases Array.mem_push.mp hf with hSet | rfl
            · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hSet
              have hi' : i < m0.functions.size := by simpa using hi
              have hSetEq : ∀ (v : FwFunction) (h : i < (m0.functions.set! idx v).size),
                  (m0.functions.set! idx v)[i]'h = if idx = i then v else m0.functions[i]'hi' :=
                fun v h => by
                  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_left hLt,
                    Array.getElem_set]
              rw [hSetEq]
              by_cases hEq : idx = i
              · simp only [hEq, ↓reduceIte]
                exact ⟨.ret, by simp [CachedExport.loadBody], trivial⟩
              · simp only [hEq, ↓reduceIte]
                exact h0 _ (Array.getElem_mem hi')
            · dsimp only
              rw [Array.getElem!_eq_getD, Array.getD, dite_eq_left hLt]
              exact h0 _ (Array.getElem_mem hLt)
          split at ok
          · split at ok
            · cases ok; exact h0
            · cases ok; exact hNew _ rfl
          · cases ok; exact hNew _ rfl
        · exact (Post.throw (P := fun _ => False) out ok).elim

private theorem front_hasNonBlockNonCall {policy : ResidentLinker.Policy} {p s : FwModule}
    (hP : ∀ f ∈ p.functions, HasNonBlockNonCall f.body)
    (front : Linker.Front policy p s) :
    ∀ f ∈ s.functions, HasNonBlockNonCall f.body := by
  obtain ⟨routed, hRoute, hTails, _⟩ := front
  have hRouted : ∀ f ∈ routed.functions, HasNonBlockNonCall f.body := by
    cases hExp : policy.publicExports with
    | none => simp only [hExp] at hRoute; subst hRoute; exact hP
    | some exps =>
      simp only [hExp] at hRoute
      have hFold : ∀ (xs : List Name) (m0 m1 : FwModule),
          (∀ f ∈ m0.functions, HasNonBlockNonCall f.body) →
          xs.foldlM routeOne m0 = .ok m1 →
          ∀ f ∈ m1.functions, HasNonBlockNonCall f.body := by
        intro xs
        induction xs with
        | nil => intro m0 m1 h0 h; cases h; exact h0
        | cons x xs ih =>
          intro m0 m1 h0 h
          rw [List.foldlM_cons] at h
          obtain ⟨mid, h1, h2⟩ := bind_ok h
          exact ih mid m1 (routeOne_hasNonBlockNonCall h0 h1) h2
      have hRList : exps.toList.foldlM routeOne p = .ok routed := by
        simpa [CachedExport.route, Array.foldlM_toList] using hRoute
      exact hFold exps.toList p routed hP hRList
  have hTyped : ∀ f ∈ (Linker.typed policy routed).functions,
      HasNonBlockNonCall f.body := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
    rw [(FirTalos.Linker.refineLocals_keeps _ g).body, FirTalos.Linker.subst_keep]
    exact hRouted g hg
  have hSpec : ∀ f ∈ (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (Linker.typed policy routed)
      else Linker.typed policy routed).functions,
      HasNonBlockNonCall f.body := by
    split
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
      exact specializeCheckedDec_hasNonBlockNonCall _ g.body (hTyped g hg)
    · exact hTyped
  rcases ResidentLinker.sourceTailCalls_ok hTails with rfl | rfl
  · exact hSpec
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
    exact tailCall_rewriteFunction_hasNonBlockNonCall (hSpec g hg)

private theorem lowerWithTailCalls_hasNonBlockNonCall {program : ImpureProgram}
    {m : FwModule} (ok : lowerWithTailCalls program = .ok m) :
    ∀ f ∈ m.functions, HasNonBlockNonCall f.body := by
  unfold lowerWithTailCalls at ok
  obtain ⟨lowered, hL', ok⟩ := bind_ok ok
  have hL : Fir.Wasm.lower program = .ok lowered := mapError_ok hL'
  obtain ⟨tcRes, hTC, ok⟩ := bind_ok ok
  have hArtEq : tcRes.module = m := Except.ok.inj ok
  rw [← hArtEq]
  have hLowNB := lower_hasNonBlockNonCall hL
  have hFoldNB : ∀ (xs : List FwFunction) (acc : Array FwFunction × Nat),
      (∀ f ∈ acc.1, HasNonBlockNonCall f.body) →
      (∀ f ∈ xs, HasNonBlockNonCall f.body) →
      ∀ f ∈ (xs.foldl (fun (x : Array FwFunction × Nat) function =>
        let (rewritten, count) := TailCall.rewriteFunction function
        (x.1.push rewritten, x.2 + count)) acc).1,
        HasNonBlockNonCall f.body := by
    intro xs
    induction xs with
    | nil => intro acc hA _; exact hA
    | cons hd tl ih =>
      intro acc hA hXs
      refine ih _ (fun f hf => ?_) (fun f hf => hXs f (List.mem_cons_of_mem _ hf))
      rcases Array.mem_push.mp hf with hOld | rfl
      · exact hA f hOld
      · exact tailCall_rewriteFunction_hasNonBlockNonCall (hXs hd (List.mem_cons_self ..))
  have hP : Post (fun r : TailCall.Result => ∀ f ∈ r.module.functions, HasNonBlockNonCall f.body)
      (TailCall.eliminateDirectSelfCalls lowered true) := by
    unfold TailCall.eliminateDirectSelfCalls
    post
    all_goals
      rw [← Array.foldl_toList]
      exact hFoldNB lowered.functions.toList (#[], 0)
        (fun _ hm => by simp at hm) (fun f hf => hLowNB f (Array.mem_toList_iff.mp hf))
  exact hP tcRes hTC

private theorem start_hasNonBlockNonCall {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {p s : FwModule} {d : ResidentPanicReport.Descriptor}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (prepare art.source) = .ok (p, d))
    (front : Linker.Front (Linker.artifactFrontPolicy art entries) p s) :
    ∀ f ∈ s.functions, HasNonBlockNonCall f.body := by
  have hSrc : ∀ f ∈ art.source.functions, HasNonBlockNonCall f.body :=
    lowerWithTailCalls_hasNonBlockNonCall (compileBinaryArtifact_source compiled)
  have hPrep : ∀ f ∈ (prepare art.source).functions, HasNonBlockNonCall f.body := by
    intro f hf
    rw [FirTalos.Renaming.prepare_eq] at hf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
    exact binaryNames_instructions_hasNonBlockNonCall _ g.body (hSrc g hg)
  have hP : ∀ f ∈ p.functions, HasNonBlockNonCall f.body :=
    installFunctions_hasNonBlockNonCall hPrep install
  exact front_hasNonBlockNonCall hP front

/-! ### Pre-`scalarBoxesAvailable` step preservation of `HasExtImport` and `NoUInt32DecEqCell` -/

/-- The 15 steps of `ResidentLinker.commonSteps` strictly preceding `.scalarBoxesAvailable`. -/
private def PreScalarBoxStep (s : ResidentLinker.Step) : Prop :=
  s ∈ ([.getTag, .isShared, .getObjTagNatAvailable, .readProjections, .allocator,
        .closureProjections, .closureMatches, .constructors, .immediateNaturals,
        .partialApplications, .setters, .increments, .releases, .tagSetters,
        .cacheSets] : List ResidentLinker.Step)

private theorem any_decl_eq_true_iff_hasExtImport (m : FwModule) :
    m.imports.any (·.declaration? == some ``UInt32.decEq) = true ↔ HasExtImport ``UInt32.decEq m := by
  constructor
  · intro h
    obtain ⟨imp, hMem, hEq⟩ := Array.any_eq_true'.mp h
    have hD : imp.declaration? = some ``UInt32.decEq := beq_iff_eq.mp hEq
    cases hK : imp.key with
    | runtime _ => simp [Fir.Wasm.Import.declaration?, hK] at hD
    | external n =>
      simp only [Fir.Wasm.Import.declaration?, hK, Option.some.injEq] at hD
      subst hD; exact ⟨imp, hMem, hK⟩
  · rintro ⟨imp, hMem, hKey⟩
    exact Array.any_eq_true'.mpr ⟨imp, hMem, by simp [Fir.Wasm.Import.declaration?, hKey]⟩

private theorem noExtImport_of_runtime_filter {m : FwModule}
    (hNo : m.imports.any (·.declaration? == some ``UInt32.decEq) = false)
    (ops : Array RuntimeOp) :
    (ops.mapIdx Fir.Wasm.runtimeImport ++ m.imports.filter (·.operation?.isNone)).any
      (·.declaration? == some ``UInt32.decEq) = false := by
  cases h : (ops.mapIdx Fir.Wasm.runtimeImport ++ m.imports.filter (·.operation?.isNone)).any
      (·.declaration? == some ``UInt32.decEq) with
  | false => rfl
  | true =>
    obtain ⟨imp, hMem, hEq⟩ := Array.any_eq_true'.mp h
    rcases Array.mem_append.mp hMem with hRun | hFilt
    · obtain ⟨i, _, rfl⟩ := Array.mem_mapIdx.mp hRun
      simp [Fir.Wasm.runtimeImport, Fir.Wasm.Import.declaration?] at hEq
    · have hIn := (Array.mem_filter.mp hFilt).1
      have hT : m.imports.any (·.declaration? == some ``UInt32.decEq) = true :=
        Array.any_eq_true'.mpr ⟨imp, hIn, hEq⟩
      rw [hT] at hNo; cases hNo

private theorem noExtImport_of_decl_filter {m : FwModule}
    (hNo : m.imports.any (·.declaration? == some ``UInt32.decEq) = false)
    (p : Fir.Wasm.Import → Bool) :
    (m.imports.filter p).any (·.declaration? == some ``UInt32.decEq) = false := by
  cases h : (m.imports.filter p).any (·.declaration? == some ``UInt32.decEq) with
  | false => rfl
  | true =>
    obtain ⟨imp, hMem, hEq⟩ := Array.any_eq_true'.mp h
    have hT : m.imports.any (·.declaration? == some ``UInt32.decEq) = true :=
      Array.any_eq_true'.mpr ⟨imp, (Array.mem_filter.mp hMem).1, hEq⟩
    rw [hT] at hNo; cases hNo

private theorem preScalarBoxStep_keeps_import {s : ResidentLinker.Step}
    (hPre : PreScalarBoxStep s) {m out : FwModule}
    (h : HasExtImport ``UInt32.decEq m) (ok : applyStep false s m = .ok out) :
    HasExtImport ``UInt32.decEq out := by
  have hNeTag : ``UInt32.decEq ≠ ResidentRuntime.getObjTagNatDeclaration := by decide
  simp only [PreScalarBoxStep, List.mem_cons, List.not_mem_nil, or_false] at hPre
  rcases hPre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold applyStep at ok; dsimp only at ok; exact runtimeOpWithRewrites_keeps_import h (transform_ok ok)
  · unfold applyStep at ok; dsimp only at ok; exact runtimeOp_keeps_import h (transform_ok ok)
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``UInt32.decEq) (ResidentRuntime.internalizeGetObjTagNat m false) := by
      unfold ResidentRuntime.internalizeGetObjTagNat validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      post
      · exact h
      · exact hasExtImport_of_decl_filter h fun imp hKey => by
          simp [Fir.Wasm.Import.declaration?, hKey, hNeTag]
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``UInt32.decEq) (ResidentRuntime.internalizeReadProjections m false) := by
      unfold ResidentRuntime.internalizeReadProjections validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.pureBind ?_
        | refine Post.runtimeOpsUnchecked_of h rfl fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      exact h1
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``UInt32.decEq) (ResidentAllocator.install m false) := by
      unfold ResidentAllocator.install; simp only [Bool.false_eq_true, ite_false]; post; all_goals exact h
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hG : ∀ (b : Bool) (g), (if b then installClosureApplicationGlobals m else (m, g)).1.imports = m.imports :=
      fun b _ => by cases b <;> rfl
    have hP : Post (HasExtImport ``UInt32.decEq) (ResidentRuntime.internalizeClosureProjections m false) := by
      unfold ResidentRuntime.internalizeClosureProjections validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.pureBind ?_
        | refine Post.runtimeOpsUnchecked_of h (hG _ _) fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      exact h1
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``UInt32.decEq) (ResidentRuntime.internalizeClosureMatches m false) := by
      unfold ResidentRuntime.internalizeClosureMatches validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.pureBind ?_
        | refine Post.runtimeOpsUnchecked_of h rfl fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      · exact h
      · exact h1
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``UInt32.decEq) (ResidentConstructor.internalizeConstructors m false) := by
      unfold ResidentConstructor.internalizeConstructors; simp only [Bool.false_eq_true, ite_false]; post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``UInt32.decEq) (ResidentLiteral.internalizeImmediateNaturals m false) := by
      unfold ResidentLiteral.internalizeImmediateNaturals internalizeMatching
      simp only [Bool.false_eq_true, ite_false]; post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``UInt32.decEq) (ResidentClosureAllocation.internalizePartialApplications m false) := by
      unfold ResidentClosureAllocation.internalizePartialApplications; simp only [Bool.false_eq_true, ite_false]; post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``UInt32.decEq) (ResidentMutation.internalizeSetters m false) := by
      unfold ResidentMutation.internalizeSetters; simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.mutBindings h fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      exact h1
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``UInt32.decEq) (ResidentReferenceCount.internalizeIncrements m false) := by
      unfold ResidentReferenceCount.internalizeIncrements; simp only [Bool.false_eq_true, ite_false]; post
      exact hasExtImport_of_runtime_filter h _
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hSpec : HasExtImport ``UInt32.decEq (ResidentRelease.specializeCheckedDecrements m) :=
      hasExtImport_of_runtime_filter h _
    have hP : Post (HasExtImport ``UInt32.decEq) (ResidentRelease.internalizeReleases m false) := by
      unfold ResidentRelease.internalizeReleases; simp only [Bool.false_eq_true, ite_false]; post
      exact hasExtImport_of_runtime_filter hSpec _
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``UInt32.decEq) (ResidentMutation.internalizeTagSetters m false) := by
      unfold ResidentMutation.internalizeTagSetters; simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.mutBindings h fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_
      exact h1
    exact hP out ok'
  · unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post (HasExtImport ``UInt32.decEq) (ResidentCache.internalizeCacheSets m false) := by
      unfold ResidentCache.internalizeCacheSets; simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind | refine Post.pureBind ?_
        | refine Post.cacheRewind_of h rfl fun _ h1 => ?_
        | refine Post.keep fun _ _ => ?_ | split
      all_goals first | exact h | exact h1 | exact hasExtImport_of_runtime_filter h _
    exact hP out ok'

/-- `m` has no `UInt32.decEq` import and every function in `m` is `SafeUInt32DecEqFn`. -/
private def NoUInt32DecEqCell (m : FwModule) : Prop :=
  m.imports.any (·.declaration? == some ``UInt32.decEq) = false ∧
  ∀ f ∈ m.functions, SafeUInt32DecEqFn f

private theorem runtimeUnchecked_preserves_noCell {op : RuntimeOp} {nm : Name}
    {fn : FwFunction} {m out : FwModule}
    (hNm : nm ≠ ``UInt32.decEq) (hFn : SafeUInt32DecEqFn fn)
    (h : NoUInt32DecEqCell m) (ok : internalizeOperationUnchecked op nm fn m = .ok out) :
    NoUInt32DecEqCell out := by
  have hMapSafe : ∀ g ∈ m.functions.map (rewriteRuntimeFunction op nm), SafeUInt32DecEqFn g := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
    exact safeFn_of_mapCalls_id_helper (fun _ k heq => by
      split at heq
      · injection heq with hEq; exact hEq ▸ hNm
      · cases heq) (h.2 f hf)
  unfold internalizeOperationUnchecked at ok
  have hP : Post NoUInt32DecEqCell ((do
      unless m.runtimeOperations.contains op do throw (ResidentRuntime.LinkError.missingOperation nm)
      if m.imports.any (·.declaration? == some nm) then throw (ResidentRuntime.LinkError.reservedDeclaration nm)
      let memory ← match m.memory with
        | none => pure ResidentRuntime.residentMemory
        | some memory =>
            unless memory == ResidentRuntime.residentMemory do throw ResidentRuntime.LinkError.incompatibleMemory
            pure memory
      let functions := m.functions.map (rewriteRuntimeFunction op nm)
      let functions ← match functions.find? (·.name == nm) with
        | none => pure (functions.push fn)
        | some existing =>
            unless existing == fn do throw (ResidentRuntime.LinkError.reservedDeclaration nm)
            pure functions
      let runtimeOperations := Fir.Wasm.collectRuntimeOps functions
      let externalImports := m.imports.filter (·.operation?.isNone)
      let imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ externalImports
      return {
        m with
        imports
        functions
        exports := Fir.Wasm.addUnique m.exports nm
        runtimeOperations
        memory := some memory }) : Except ResidentRuntime.LinkError FwModule) := by
    cases hMem : m.memory <;> dsimp only
    all_goals
      refine Post.ite (fun _ => ?_) (fun _ => Post.throwBind)
      refine Post.ite (fun _ => Post.throwBind) (fun _ => ?_)
      first
      | refine Post.pureBind ?_
      | (refine Post.ite (fun _ => ?_) (fun _ => Post.throwBind); refine Post.pureBind ?_)
      cases (m.functions.map (rewriteRuntimeFunction op nm)).find? (·.name == nm)
      · refine Post.pureBind (Post.pure ⟨noExtImport_of_runtime_filter h.1 _, fun g hg => ?_⟩)
        rcases Array.mem_push.mp hg with hOld | rfl
        · exact hMapSafe g hOld
        · exact hFn
      · refine Post.ite (fun _ => Post.pureBind (Post.pure ⟨noExtImport_of_runtime_filter h.1 _, hMapSafe⟩))
          (fun _ => Post.throwBind)
  exact hP out ok

private theorem runtimeOpsUnchecked_preserves_noCell {bs : Array RuntimeBinding}
    {m out : FwModule}
    (hBs : ∀ b ∈ bs, RuntimeBinding.name b ≠ ``UInt32.decEq ∧ SafeUInt32DecEqFn (RuntimeBinding.function b))
    (h : NoUInt32DecEqCell m) (ok : internalizeOperationsUnchecked bs m = .ok out) :
    NoUInt32DecEqCell out := by
  have hNamesNe : ∀ op nm,
      (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
        fun names binding => names.insert (RuntimeBinding.operation binding) (RuntimeBinding.name binding)).get? op = some nm →
      nm ≠ ``UInt32.decEq := by
    rw [← Array.foldl_toList]
    have hFold : ∀ (xs : List RuntimeBinding) (acc : Std.HashMap RuntimeOp Name),
        (∀ op nm, acc.get? op = some nm → nm ≠ ``UInt32.decEq) →
        (∀ b ∈ xs, RuntimeBinding.name b ≠ ``UInt32.decEq) →
        ∀ op nm, (xs.foldl (fun names b => names.insert (RuntimeBinding.operation b) (RuntimeBinding.name b)) acc).get? op = some nm →
          nm ≠ ``UInt32.decEq := by
      intro xs
      induction xs with
      | nil => intro acc hAcc _ op nm hG; exact hAcc op nm hG
      | cons b xs ih =>
        intro acc hAcc hX
        refine ih _ (fun op nm hG => ?_) (fun b' hb' => hX b' (List.mem_cons_of_mem _ hb'))
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG
        split at hG
        · injection hG with hEq; subst hEq; exact hX b (List.mem_cons_self ..)
        · rw [← Std.HashMap.get?_eq_getElem?] at hG; exact hAcc op nm hG
    exact hFold bs.toList _ (fun _ _ hG => by simp at hG)
      (fun b hb => (hBs b (Array.mem_toList_iff.mp hb)).1)
  have hMapSafe : ∀ g ∈ m.functions.map (fun function =>
      { function with
        body := function.body.map (rewriteRuntimeInstructionBatch
          (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
            fun names binding => names.insert (RuntimeBinding.operation binding) (RuntimeBinding.name binding))) }),
      SafeUInt32DecEqFn g := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
    exact safeFn_of_mapCalls_id_helper hNamesNe (h.2 f hf)
  have hForSafe : ∀ (acc : Array FwFunction × Std.HashMap Name FwFunction × Array FwFunction)
      (st : Array FwFunction × Std.HashMap Name FwFunction × Array FwFunction),
      (∀ g ∈ acc.1, SafeUInt32DecEqFn g) →
      forIn (m := Except ResidentRuntime.LinkError) bs acc (fun binding r =>
        match r.2.1.get? (RuntimeBinding.name binding) with
        | none => pure (ForInStep.yield (r.1.push (RuntimeBinding.function binding),
            r.2.1.insert (RuntimeBinding.name binding) (RuntimeBinding.function binding),
            r.2.2.push (RuntimeBinding.function binding)))
        | some existing => do
            unless existing == RuntimeBinding.function binding do
              throw (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name binding))
            pure (ForInStep.yield r)) = .ok st →
      ∀ g ∈ st.1, SafeUInt32DecEqFn g := by
    intro acc st hAcc hFor
    refine FirTalos.Linker.forIn_inv
      (Inv := fun (s : Array FwFunction × Std.HashMap Name FwFunction × Array FwFunction) =>
        ∀ g ∈ s.1, SafeUInt32DecEqFn g)
      (fun binding r =>
        match r.2.1.get? (RuntimeBinding.name binding) with
        | none => pure (ForInStep.yield (r.1.push (RuntimeBinding.function binding),
            r.2.1.insert (RuntimeBinding.name binding) (RuntimeBinding.function binding),
            r.2.2.push (RuntimeBinding.function binding)))
        | some existing => do
            unless existing == RuntimeBinding.function binding do
              throw (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name binding))
            pure (ForInStep.yield r))
      bs.toList acc st (fun b hb s r hr hs => by
        cases hG : s.2.1.get? (RuntimeBinding.name b) with
        | none =>
          simp only [hG, pure, Except.pure, Except.ok.injEq] at hr
          subst hr
          refine ⟨_, rfl, fun g hg => ?_⟩
          rcases Array.mem_push.mp hg with hOld | rfl
          · exact hs g hOld
          · exact (hBs b (Array.mem_toList_iff.mp hb)).2
        | some ex =>
          simp only [hG, Bind.bind, Except.bind] at hr
          split at hr
          · simp only [pure, Except.pure, Except.ok.injEq] at hr
            subst hr; exact ⟨_, rfl, hs⟩
          · have hErr : (throw (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name b)) :
                Except ResidentRuntime.LinkError PUnit) =
                .error (ResidentRuntime.LinkError.reservedDeclaration (RuntimeBinding.name b)) := rfl
            rw [hErr] at hr; cases hr)
      (by simpa [Array.forIn_toList] using hFor) hAcc
  unfold internalizeOperationsUnchecked at ok
  split at ok
  · cases ok; exact h
  · obtain ⟨_, _, ok⟩ := bind_ok ok
    cases hMem : m.memory with
    | none =>
      simp only [hMem] at ok
      obtain ⟨_, _, ok⟩ := bind_ok ok
      obtain ⟨st, hFor, ok⟩ := bind_ok ok
      obtain ⟨_, _, ok⟩ := bind_ok ok
      cases ok
      exact ⟨noExtImport_of_runtime_filter h.1 _, hForSafe _ st hMapSafe hFor⟩
    | some mem =>
      simp only [hMem] at ok
      split at ok
      · obtain ⟨_, _, ok⟩ := bind_ok ok
        obtain ⟨st, hFor, ok⟩ := bind_ok ok
        obtain ⟨_, _, ok⟩ := bind_ok ok
        cases ok
        exact ⟨noExtImport_of_runtime_filter h.1 _, hForSafe _ st hMapSafe hFor⟩
      · exact (Post.throw (P := fun _ => False) out ok).elim

private theorem mutBindings_preserves_noCell {bs : Array Binding} {m out : FwModule}
    (hBs : ∀ b ∈ bs, Binding.name b ≠ ``UInt32.decEq ∧ SafeUInt32DecEqFn (Binding.function b))
    (h : NoUInt32DecEqCell m) (ok : internalizeBindings bs m = .ok out) :
    NoUInt32DecEqCell out := by
  have hNamesNe : ∀ op nm,
      (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
        fun names b => names.insert (Binding.operation b) (Binding.name b)).get? op = some nm →
      nm ≠ ``UInt32.decEq := by
    rw [← Array.foldl_toList]
    have hFold : ∀ (xs : List Binding) (acc : Std.HashMap RuntimeOp Name),
        (∀ op nm, acc.get? op = some nm → nm ≠ ``UInt32.decEq) →
        (∀ b ∈ xs, Binding.name b ≠ ``UInt32.decEq) →
        ∀ op nm, (xs.foldl (fun names b => names.insert (Binding.operation b) (Binding.name b)) acc).get? op = some nm →
          nm ≠ ``UInt32.decEq := by
      intro xs
      induction xs with
      | nil => intro acc hAcc _ op nm hG; exact hAcc op nm hG
      | cons b xs ih =>
        intro acc hAcc hX
        refine ih _ (fun op nm hG => ?_) (fun b' hb' => hX b' (List.mem_cons_of_mem _ hb'))
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG
        split at hG
        · injection hG with hEq; subst hEq; exact hX b (List.mem_cons_self ..)
        · rw [← Std.HashMap.get?_eq_getElem?] at hG; exact hAcc op nm hG
    exact hFold bs.toList _ (fun _ _ hG => by simp at hG)
      (fun b hb => (hBs b (Array.mem_toList_iff.mp hb)).1)
  have hMapSafe : ∀ g ∈ m.functions.map (fun function =>
      { function with
        body := function.body.map (Instruction.mapCalls id
          (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
            fun names b => names.insert (Binding.operation b) (Binding.name b)).get?) }),
      SafeUInt32DecEqFn g := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
    exact safeFn_of_mapCalls_id_helper hNamesNe (h.2 f hf)
  have hForSafe : ∀ (acc st : Array FwFunction),
      (∀ g ∈ acc, SafeUInt32DecEqFn g) →
      forIn (m := Except ResidentMutation.LinkError) bs acc (fun b fns => do
        if fns.any (·.name == Binding.name b) then
          throw (ResidentMutation.LinkError.reservedDeclaration (Binding.name b))
        pure (ForInStep.yield (fns.push (Binding.function b)))) = .ok st →
      ∀ g ∈ st, SafeUInt32DecEqFn g := by
    intro acc st hAcc hFor
    refine FirTalos.Linker.forIn_inv (Inv := fun s : Array FwFunction => ∀ g ∈ s, SafeUInt32DecEqFn g)
      (fun b fns => do
        if fns.any (·.name == Binding.name b) then
          throw (ResidentMutation.LinkError.reservedDeclaration (Binding.name b))
        pure (ForInStep.yield (fns.push (Binding.function b))))
      bs.toList acc st (fun b hb s r hr hs => by
        dsimp only at hr
        split at hr
        · exact (Post.throwBind (P := fun _ => False) r hr).elim
        · simp only [pure, Except.pure, Except.ok.injEq] at hr
          subst hr
          refine ⟨_, rfl, fun g hg => ?_⟩
          rcases Array.mem_push.mp hg with hOld | rfl
          · exact hs g hOld
          · exact (hBs b (Array.mem_toList_iff.mp hb)).2)
      (by simpa [Array.forIn_toList] using hFor) hAcc
  unfold internalizeBindings at ok
  obtain ⟨st, hFor, ok⟩ := bind_ok ok
  cases ok
  exact ⟨noExtImport_of_runtime_filter h.1 _, hForSafe _ st hMapSafe hFor⟩

private theorem arrayMapM_forall {α β ε : Type} {f : α → Except ε β} {P : β → Prop}
    {xs : Array α} {ys : Array β}
    (hEach : ∀ x ∈ xs, ∀ y, f x = .ok y → P y)
    (ok : xs.mapM f = .ok ys) : ∀ y ∈ ys, P y := by
  have hL : xs.toList.mapM f = .ok ys.toList := by
    rw [Array.mapM_eq_mapM_toList] at ok
    cases hM : xs.toList.mapM f with
    | error _ => rw [hM] at ok; simp [Functor.map, Except.map] at ok
    | ok zs =>
      rw [hM] at ok
      simp only [Functor.map, Except.map, Except.ok.injEq] at ok
      subst ok; rfl
  have hAux : ∀ (as : List α) (bs : List β), (∀ a ∈ as, ∀ b, f a = .ok b → P b) →
      as.mapM f = .ok bs → ∀ b ∈ bs, P b := by
    intro as
    induction as with
    | nil => intro bs _ h; cases h; intro _ hm; cases hm
    | cons a as ih =>
      intro bs hE h
      rw [List.mapM_cons] at h
      obtain ⟨b0, h1, h⟩ := bind_ok h
      obtain ⟨rest, h2, h⟩ := bind_ok h
      cases h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hE a (List.mem_cons_self ..) y h1
      · exact ih rest (fun x hx => hE x (List.mem_cons_of_mem _ hx)) h2 y hy'
  exact fun y hy => hAux _ _ (fun x hx => hEach x (Array.mem_toList_iff.mp hx)) hL y
    (Array.mem_toList_iff.mpr hy)

private theorem listMapM_forall {α β ε : Type} {f : α → Except ε β} {P : β → Prop}
    {xs : List α} {ys : List β}
    (hEach : ∀ x ∈ xs, ∀ y, f x = .ok y → P y)
    (ok : xs.mapM f = .ok ys) : ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil => cases ok; intro _ hm; cases hm
  | cons a as ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b0, h1, ok⟩ := bind_ok ok
    obtain ⟨rest, h2, ok⟩ := bind_ok ok
    cases ok
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hEach a (List.mem_cons_self ..) y h1
    · exact ih (fun x hx => hEach x (List.mem_cons_of_mem _ hx)) h2 y hy'

private theorem callSiteRewrite_preserves_hasNonBlockNonCall (rws : Array ResidentCallSite.Rewrite)
    (ins : List Ins) (h : HasNonBlockNonCall ins) :
    HasNonBlockNonCall (rewriteInstructions rws ins) := by
  obtain ⟨k, hk, htc⟩ := h
  induction ins with
  | nil => cases hk
  | cons hd tl iht =>
    rw [rewriteInstructions, List.flatMap_cons]
    rcases List.mem_cons.mp hk with rfl | hktl
    · cases k with
      | ret => exact ⟨.ret, by simp [rewriteInstruction], trivial⟩
      | unreachable => exact ⟨.unreachable, by simp [rewriteInstruction], trivial⟩
      | br l => exact ⟨.br l, by simp [rewriteInstruction], trivial⟩
      | localSet v => exact ⟨.localSet v, by simp [rewriteInstruction], trivial⟩
      | loop l b =>
        exact ⟨.loop l (rewriteInstructions rws b), by simp [rewriteInstruction], trivial⟩
      | ifElse a b =>
        exact ⟨.ifElse (rewriteInstructions rws a) (rewriteInstructions rws b),
          by simp [rewriteInstruction], trivial⟩
      | _ => exact htc.elim
    · obtain ⟨x, hx, hxb⟩ := iht hktl
      rw [rewriteInstructions] at hx
      exact ⟨x, List.mem_append_right _ hx, hxb⟩

mutual
private theorem callSiteRewrite_preserves_calls (rws : Array ResidentCallSite.Rewrite)
    (hRws : ∀ r ∈ rws, Calls (· ≠ ``UInt32.decEq) r.body (fun _ => True)) :
    ∀ (ins : List Ins), Calls (· ≠ ``UInt32.decEq) ins (fun _ => True) →
      Calls (· ≠ ``UInt32.decEq) (rewriteInstructions rws ins) (fun _ => True)
  | [], _ => by simp [rewriteInstructions, Calls]
  | i :: is, hc => by
    rw [Calls] at hc
    rw [rewriteInstructions, List.flatMap_cons, calls_append_iff, ← rewriteInstructions]
    exact ⟨callSiteRewriteOne_preserves_calls rws hRws i hc.1,
      callSiteRewrite_preserves_calls rws hRws is hc.2⟩
termination_by ins => sizeOf ins

private theorem callSiteRewriteOne_preserves_calls (rws : Array ResidentCallSite.Rewrite)
    (hRws : ∀ r ∈ rws, Calls (· ≠ ``UInt32.decEq) r.body (fun _ => True)) :
    ∀ (i : Ins), CallsOne (· ≠ ``UInt32.decEq) i (fun _ => True) →
      Calls (· ≠ ``UInt32.decEq) (rewriteInstruction rws i) (fun _ => True)
  | i, hc => by
    cases i with
    | call t =>
      simp only [rewriteInstruction]
      cases hF : rws.find? (·.target == t) with
      | none =>
        simp only [Calls, and_true]
        exact hc
      | some r =>
        exact hRws r (Array.mem_of_find?_eq_some hF)
    | block l b =>
      rw [CallsOne] at hc
      simp only [rewriteInstruction, Calls, CallsOne, and_true]
      exact callSiteRewrite_preserves_calls rws hRws b hc
    | loop l b =>
      rw [CallsOne] at hc
      simp only [rewriteInstruction, Calls, CallsOne, and_true]
      exact callSiteRewrite_preserves_calls rws hRws b hc
    | ifElse a b =>
      rw [CallsOne] at hc
      simp only [rewriteInstruction, Calls, CallsOne, and_true]
      exact ⟨callSiteRewrite_preserves_calls rws hRws a hc.1,
        callSiteRewrite_preserves_calls rws hRws b hc.2⟩
    | _ => simp [rewriteInstruction, Calls, CallsOne]
termination_by i => sizeOf i
end

private theorem specDec_preserves_calls (locals : Fir.Wasm.LocalKinds) :
    ∀ (ins : List Ins), Calls (· ≠ ``UInt32.decEq) ins (fun _ => True) →
      Calls (· ≠ ``UInt32.decEq) (specializeCheckedDecrementInstructions locals ins) (fun _ => True)
  | [], _ => by simp [specializeCheckedDecrementInstructions, Calls]
  | i :: rest, hc => by
    unfold specializeCheckedDecrementInstructions
    split
    · rename_i hNil; cases hNil
    · rename_i v a of_ rest' hEq
      rw [hEq, Calls] at hc
      have hRest' := hc.2
      rw [Calls] at hRest'
      have hSz : sizeOf rest' < sizeOf (i :: rest) := by rw [hEq]; simp_wf; omega
      split
      · exact specDec_preserves_calls locals rest' hRest'.2
      · simp only [Calls, CallsOne, true_and]
        exact specDec_preserves_calls locals rest' hRest'.2
    · rename_i hd tl _ hEq
      injection hEq with hHd hTl; subst hHd; subst hTl
      rw [Calls] at hc
      simp only [Calls]
      refine ⟨?_, specDec_preserves_calls locals rest hc.2⟩
      cases i with
      | block l b =>
        rw [CallsOne] at hc ⊢
        exact specDec_preserves_calls locals b hc.1
      | loop l b =>
        rw [CallsOne] at hc ⊢
        exact specDec_preserves_calls locals b hc.1
      | ifElse a b =>
        rw [CallsOne] at hc ⊢
        exact ⟨specDec_preserves_calls locals a hc.1.1, specDec_preserves_calls locals b hc.1.2⟩
      | _ => exact hc.1
termination_by ins => sizeOf ins

private theorem closureAllocRewrite_preserves_hasNonBlockNonCall
    (rws : Std.HashMap RuntimeOp ResidentClosureAllocation.RewriteBinding)
    (ins : List Ins) (h : HasNonBlockNonCall ins) :
    HasNonBlockNonCall (ResidentClosureAllocation.rewriteInstructions rws ins) := by
  obtain ⟨k, hk, htc⟩ := h
  induction ins with
  | nil => cases hk
  | cons hd tl iht =>
    rw [ResidentClosureAllocation.rewriteInstructions, List.flatMap_cons]
    rcases List.mem_cons.mp hk with rfl | hktl
    · cases k with
      | ret => exact ⟨.ret, by simp [ResidentClosureAllocation.rewriteInstruction], trivial⟩
      | unreachable => exact ⟨.unreachable, by simp [ResidentClosureAllocation.rewriteInstruction], trivial⟩
      | br l => exact ⟨.br l, by simp [ResidentClosureAllocation.rewriteInstruction], trivial⟩
      | localSet v => exact ⟨.localSet v, by simp [ResidentClosureAllocation.rewriteInstruction], trivial⟩
      | loop l b =>
        exact ⟨.loop l (ResidentClosureAllocation.rewriteInstructions rws b),
          by simp [ResidentClosureAllocation.rewriteInstruction], trivial⟩
      | ifElse a b =>
        exact ⟨.ifElse (ResidentClosureAllocation.rewriteInstructions rws a)
          (ResidentClosureAllocation.rewriteInstructions rws b),
          by simp [ResidentClosureAllocation.rewriteInstruction], trivial⟩
      | _ => exact htc.elim
    · obtain ⟨x, hx, hxb⟩ := iht hktl
      rw [ResidentClosureAllocation.rewriteInstructions] at hx
      exact ⟨x, List.mem_append_right _ hx, hxb⟩

mutual
private theorem closureAllocRewrite_preserves_calls
    (rws : Std.HashMap RuntimeOp ResidentClosureAllocation.RewriteBinding)
    (hRws : ∀ op b, rws.get? op = some b → ResidentClosureAllocation.RewriteBinding.name b ≠ ``UInt32.decEq) :
    ∀ (ins : List Ins), Calls (· ≠ ``UInt32.decEq) ins (fun _ => True) →
      Calls (· ≠ ``UInt32.decEq) (ResidentClosureAllocation.rewriteInstructions rws ins) (fun _ => True)
  | [], _ => by simp [ResidentClosureAllocation.rewriteInstructions, Calls]
  | i :: is, hc => by
    rw [Calls] at hc
    rw [ResidentClosureAllocation.rewriteInstructions, List.flatMap_cons, calls_append_iff,
      ← ResidentClosureAllocation.rewriteInstructions]
    exact ⟨closureAllocRewriteOne_preserves_calls rws hRws i hc.1,
      closureAllocRewrite_preserves_calls rws hRws is hc.2⟩
termination_by ins => sizeOf ins

private theorem closureAllocRewriteOne_preserves_calls
    (rws : Std.HashMap RuntimeOp ResidentClosureAllocation.RewriteBinding)
    (hRws : ∀ op b, rws.get? op = some b → ResidentClosureAllocation.RewriteBinding.name b ≠ ``UInt32.decEq) :
    ∀ (i : Ins), CallsOne (· ≠ ``UInt32.decEq) i (fun _ => True) →
      Calls (· ≠ ``UInt32.decEq) (ResidentClosureAllocation.rewriteInstruction rws i) (fun _ => True)
  | i, hc => by
    cases i with
    | call t =>
      cases t with
      | declaration n =>
        rw [CallsOne] at hc
        simp only [ResidentClosureAllocation.rewriteInstruction, Calls, CallsOne, and_true]
        exact hc
      | runtime op =>
        simp only [ResidentClosureAllocation.rewriteInstruction]
        cases hG : rws.get? op with
        | none => simp [Calls, CallsOne]
        | some b =>
          simp only [Calls, CallsOne, true_and, and_true]
          exact hRws op b hG
    | block l b =>
      rw [CallsOne] at hc
      simp only [ResidentClosureAllocation.rewriteInstruction, Calls, CallsOne, and_true]
      exact closureAllocRewrite_preserves_calls rws hRws b hc
    | loop l b =>
      rw [CallsOne] at hc
      simp only [ResidentClosureAllocation.rewriteInstruction, Calls, CallsOne, and_true]
      exact closureAllocRewrite_preserves_calls rws hRws b hc
    | ifElse a b =>
      rw [CallsOne] at hc
      simp only [ResidentClosureAllocation.rewriteInstruction, Calls, CallsOne, and_true]
      exact ⟨closureAllocRewrite_preserves_calls rws hRws a hc.1,
        closureAllocRewrite_preserves_calls rws hRws b hc.2⟩
    | _ => simp [ResidentClosureAllocation.rewriteInstruction, Calls, CallsOne]
termination_by i => sizeOf i
end

private theorem foldlM_names_ne {α : Type} {opOf : α → RuntimeOp} {nameOf : α → Name}
    (xs : Array α) (hNe : ∀ b ∈ xs, nameOf b ≠ ``UInt32.decEq) :
    ∀ op nm, (xs.foldl (init := Std.HashMap.emptyWithCapacity xs.size)
      fun names b => names.insert (opOf b) (nameOf b)).get? op = some nm →
      nm ≠ ``UInt32.decEq := by
  rw [← Array.foldl_toList]
  have hFold : ∀ (l : List α) (acc : Std.HashMap RuntimeOp Name),
      (∀ op nm, acc.get? op = some nm → nm ≠ ``UInt32.decEq) →
      (∀ b ∈ l, nameOf b ≠ ``UInt32.decEq) →
      ∀ op nm, (l.foldl (fun names b => names.insert (opOf b) (nameOf b)) acc).get? op = some nm →
        nm ≠ ``UInt32.decEq := by
    intro l
    induction l with
    | nil => intro acc hAcc _ op nm hG; exact hAcc op nm hG
    | cons b bs ih =>
      intro acc hAcc hX
      refine ih _ (fun op nm hG => ?_) (fun b' hb' => hX b' (List.mem_cons_of_mem _ hb'))
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG
      split at hG
      · injection hG with hEq; subst hEq; exact hX b (List.mem_cons_self ..)
      · rw [← Std.HashMap.get?_eq_getElem?] at hG; exact hAcc op nm hG
  exact hFold xs.toList _ (fun _ _ hG => by simp at hG)
    (fun b hb => hNe b (Array.mem_toList_iff.mp hb))

private theorem list_foldlM_push_safe {α ε : Type}
    {step : Array FwFunction → α → Except ε (Array FwFunction)}
    (xs : Array α) (init out : Array FwFunction)
    (hStep : ∀ acc b, b ∈ xs → ∀ mid, (∀ g ∈ acc, SafeUInt32DecEqFn g) → step acc b = .ok mid →
      ∀ g ∈ mid, SafeUInt32DecEqFn g)
    (hInit : ∀ g ∈ init, SafeUInt32DecEqFn g)
    (ok : xs.foldlM step init = .ok out) :
    ∀ g ∈ out, SafeUInt32DecEqFn g := by
  rw [← Array.foldlM_toList] at ok
  have hAux : ∀ (l : List α) (acc : Array FwFunction),
      (∀ b ∈ l, b ∈ xs) →
      (∀ g ∈ acc, SafeUInt32DecEqFn g) → l.foldlM step acc = .ok out →
      ∀ g ∈ out, SafeUInt32DecEqFn g := by
    intro l
    induction l with
    | nil => intro acc _ hA h; cases h; exact hA
    | cons b bs ih =>
      intro acc hMem hA h
      rw [List.foldlM_cons] at h
      obtain ⟨mid, h1, h2⟩ := bind_ok h
      exact ih mid (fun x hx => hMem x (List.mem_cons_of_mem _ hx))
        (hStep acc b (hMem b (List.mem_cons_self ..)) mid hA h1) h2
  exact hAux xs.toList init (fun b hb => Array.mem_toList_iff.mp hb) hInit ok

private def hasNonBlockNonCallBool (body : List Ins) : Bool :=
  body.any fun
    | .ret | .unreachable | .br _ | .ifElse _ _ | .loop _ _ | .localSet _ => true
    | _ => false

private theorem safeFn_of_bool {f : FwFunction} (h : hasNonBlockNonCallBool f.body = true) :
    SafeUInt32DecEqFn f := by
  obtain ⟨i, hi, hb⟩ := List.any_eq_true.mp h
  refine .inl ⟨i, hi, ?_⟩
  cases i <;> simp [IsTerminalOrControl] at hb ⊢

private theorem safeFn_of_all_bool {arr : Array FwFunction}
    (hAll : arr.toList.all (fun f => hasNonBlockNonCallBool f.body) = true) {g : FwFunction} (hg : g ∈ arr) :
    SafeUInt32DecEqFn g :=
  safeFn_of_bool (List.all_eq_true.mp hAll g (Array.mem_toList_iff.mpr hg))

mutual
private def callsOneNoUInt32DecEqBool : Ins → Bool
  | .call (.declaration n) => n != ``UInt32.decEq
  | .block _ b => callsNoUInt32DecEqBool b
  | .loop _ b => callsNoUInt32DecEqBool b
  | .ifElse a b => callsNoUInt32DecEqBool a && callsNoUInt32DecEqBool b
  | _ => true

private def callsNoUInt32DecEqBool : List Ins → Bool
  | [] => true
  | i :: is => callsOneNoUInt32DecEqBool i && callsNoUInt32DecEqBool is
end

mutual
private theorem calls_of_bool : ∀ (ins : List Ins),
    callsNoUInt32DecEqBool ins = true → Calls (· ≠ ``UInt32.decEq) ins (fun _ => True)
  | [], _ => by simp [Calls]
  | i :: is, hb => by
    simp only [callsNoUInt32DecEqBool, Bool.and_eq_true] at hb
    rw [Calls]
    exact ⟨callsOne_of_bool i hb.1, calls_of_bool is hb.2⟩
termination_by ins => sizeOf ins

private theorem callsOne_of_bool : ∀ (i : Ins),
    callsOneNoUInt32DecEqBool i = true → CallsOne (· ≠ ``UInt32.decEq) i (fun _ => True)
  | i, hb => by
    cases i with
    | call t =>
      cases t with
      | declaration n =>
        simp only [callsOneNoUInt32DecEqBool, bne_iff_ne] at hb
        rw [CallsOne]; exact hb
      | runtime _ => rw [CallsOne]; trivial
    | block _ b =>
      simp only [callsOneNoUInt32DecEqBool] at hb
      rw [CallsOne]; exact calls_of_bool b hb
    | loop _ b =>
      simp only [callsOneNoUInt32DecEqBool] at hb
      rw [CallsOne]; exact calls_of_bool b hb
    | ifElse a b =>
      simp only [callsOneNoUInt32DecEqBool, Bool.and_eq_true] at hb
      rw [CallsOne]; exact ⟨calls_of_bool a hb.1, calls_of_bool b hb.2⟩
    | _ => simp [CallsOne]
termination_by i => sizeOf i
end

private theorem rws_calls_of_bool {rws : Array ResidentCallSite.Rewrite}
    (hAll : rws.toList.all (fun r => callsNoUInt32DecEqBool r.body) = true) :
    ∀ r ∈ rws, Calls (· ≠ ``UInt32.decEq) r.body (fun _ => True) := fun r hr =>
  calls_of_bool r.body (List.all_eq_true.mp hAll r (Array.mem_toList_iff.mpr hr))

private theorem safeFn_of_mapCalls_general {fExt : Name → Name} {fRun : RuntimeOp → Option Name}
    (hExt : ∀ n, n ≠ ``UInt32.decEq → fExt n ≠ ``UInt32.decEq)
    (hRun : ∀ op n, fRun op = some n → n ≠ ``UInt32.decEq)
    {f : FwFunction} (h : SafeUInt32DecEqFn f) :
    SafeUInt32DecEqFn { f with body := f.body.map (Instruction.mapCalls fExt fRun) } := by
  have hNB : ∀ (ins : List Ins), HasNonBlockNonCall ins →
      HasNonBlockNonCall (ins.map (Instruction.mapCalls fExt fRun)) := by
    intro ins ⟨i, hi, htc⟩
    refine ⟨Instruction.mapCalls fExt fRun i, List.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
    cases i <;> simp [Instruction.mapCalls, IsTerminalOrControl] at htc ⊢
  have hCalls : ∀ (ins : List Ins), Calls (· ≠ ``UInt32.decEq) ins (fun _ => True) →
      Calls (· ≠ ``UInt32.decEq) (ins.map (Instruction.mapCalls fExt fRun)) (fun _ => True) := by
    intro ins hc
    exact calls_mapCalls hExt hRun ins hc
  rcases h with h1 | h2
  · exact .inl (hNB f.body h1)
  · exact .inr (hCalls f.body h2)
where
  calls_mapCalls {fExt : Name → Name} {fRun : RuntimeOp → Option Name}
      (hExt : ∀ n, n ≠ ``UInt32.decEq → fExt n ≠ ``UInt32.decEq)
      (hRun : ∀ op n, fRun op = some n → n ≠ ``UInt32.decEq) :
      ∀ (ins : List Ins), Calls (· ≠ ``UInt32.decEq) ins (fun _ => True) →
        Calls (· ≠ ``UInt32.decEq) (ins.map (Instruction.mapCalls fExt fRun)) (fun _ => True)
    | [], _ => by simp [Calls]
    | i :: rest, hc => by
      rw [Calls] at hc
      simp only [List.map_cons, Calls]
      refine ⟨?_, calls_mapCalls hExt hRun rest hc.2⟩
      cases i with
      | call t =>
        cases t with
        | declaration n =>
          rw [CallsOne] at hc
          simp only [Instruction.mapCalls, CallsOne]
          exact hExt n hc.1
        | runtime op =>
          simp only [Instruction.mapCalls]
          cases hG : fRun op with
          | none => simp [CallsOne]
          | some nm => simp only [CallsOne]; exact hRun op nm hG
      | block l b =>
        rw [CallsOne] at hc
        simp only [Instruction.mapCalls, CallsOne]
        exact calls_mapCalls hExt hRun b hc.1
      | loop l b =>
        rw [CallsOne] at hc
        simp only [Instruction.mapCalls, CallsOne]
        exact calls_mapCalls hExt hRun b hc.1
      | ifElse a b =>
        rw [CallsOne] at hc
        simp only [Instruction.mapCalls, CallsOne]
        exact ⟨calls_mapCalls hExt hRun a hc.1.1, calls_mapCalls hExt hRun b hc.1.2⟩
      | _ => simp [Instruction.mapCalls, CallsOne]
  termination_by ins => sizeOf ins

private theorem calls_of_mapCalls_all {fExt : Name → Name} {fRun : RuntimeOp → Option Name}
    (hExt : ∀ n, fExt n ≠ ``UInt32.decEq)
    (hRun : ∀ op n, fRun op = some n → n ≠ ``UInt32.decEq) :
    ∀ (ins : List Ins),
      Calls (· ≠ ``UInt32.decEq) (ins.map (Instruction.mapCalls fExt fRun)) (fun _ => True)
  | [] => by simp [Calls]
  | i :: rest => by
    simp only [List.map_cons, Calls]
    refine ⟨?_, calls_of_mapCalls_all hExt hRun rest⟩
    cases i with
    | call t =>
      cases t with
      | declaration n => simp only [Instruction.mapCalls, CallsOne]; exact hExt n
      | runtime op =>
        simp only [Instruction.mapCalls]
        cases hG : fRun op with
        | none => simp [CallsOne]
        | some nm => simp only [CallsOne]; exact hRun op nm hG
    | block l b =>
      simp only [Instruction.mapCalls, CallsOne]
      exact calls_of_mapCalls_all hExt hRun b
    | loop l b =>
      simp only [Instruction.mapCalls, CallsOne]
      exact calls_of_mapCalls_all hExt hRun b
    | ifElse a b =>
      simp only [Instruction.mapCalls, CallsOne]
      exact ⟨calls_of_mapCalls_all hExt hRun a, calls_of_mapCalls_all hExt hRun b⟩
    | _ => simp [Instruction.mapCalls, CallsOne]
termination_by ins => sizeOf ins

private theorem callSiteRewriteModule_preserves_safe {rws : Array ResidentCallSite.Rewrite}
    {m : FwModule} {fns : Array FwFunction}
    (hRwsCalls : ∀ r ∈ rws, Calls (· ≠ ``UInt32.decEq) r.body (fun _ => True))
    (hSafe : ∀ f ∈ m.functions, SafeUInt32DecEqFn f)
    (hRw : ResidentCallSite.rewriteModuleFunctions rws m = .ok fns) :
    ∀ f ∈ fns, SafeUInt32DecEqFn f := by
  unfold ResidentCallSite.rewriteModuleFunctions at hRw
  obtain ⟨_, _, hRw⟩ := bind_ok hRw
  refine arrayMapM_forall (fun f hf g hg => ?_) hRw
  unfold rewriteFunction at hg
  obtain ⟨f1, hRes, hg⟩ := bind_ok hg
  cases hg
  have hBodyEq : f1.body = f.body := by
    have hP : Post (fun g : FwFunction => g.body =
        (ResidentCallSite.refineFunctionLocals rws f).body)
        (ResidentCallSite.reserveLocals rws (ResidentCallSite.refineFunctionLocals rws f)) := by
      unfold ResidentCallSite.reserveLocals
      post
    exact (hP f1 hRes).trans ((FirTalos.Linker.refineLocals_keeps _ f).body.trans (FirTalos.Linker.subst_keep _))
  rcases hSafe f hf with hNB | hCalls
  · exact .inl (callSiteRewrite_preserves_hasNonBlockNonCall _ _ (hBodyEq ▸ hNB))
  · exact .inr (callSiteRewrite_preserves_calls _ hRwsCalls _ (hBodyEq ▸ hCalls))

private theorem preScalarBoxStep_preserves_noCell {s : ResidentLinker.Step}
    (hPre : PreScalarBoxStep s) {m out : FwModule}
    (h : NoUInt32DecEqCell m) (ok : applyStep false s m = .ok out) :
    NoUInt32DecEqCell out := by
  simp only [PreScalarBoxStep, List.mem_cons, List.not_mem_nil, or_false] at hPre
  rcases hPre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `.getTag`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
      validateInput validateOutput at ok'
    simp only [Bool.false_eq_true, ite_false, pure_bind, bind_pure] at ok'
    obtain ⟨fns, hR, ok'⟩ := bind_ok ok'
    have hRwsCalls : ∀ r ∈ ResidentRuntime.callSiteRewrites,
        Calls (· ≠ ``UInt32.decEq) r.body (fun _ => True) :=
      rws_calls_of_bool (by decide +kernel)
    have hFns := callSiteRewriteModule_preserves_safe hRwsCalls h.2 (mapError_ok hR)
    let m1 : FwModule := {
      m with
      functions := fns
      runtimeOperations := Fir.Wasm.collectRuntimeOps fns }
    exact runtimeUnchecked_preserves_noCell (nm := ResidentRuntime.getTagName) (by decide)
      (safeFn_of_ret (by simp [ResidentRuntime.getTagFunction]))
      (show NoUInt32DecEqCell m1 from ⟨h.1, hFns⟩) ok'
  · -- `.isShared`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentRuntime.internalizeIsShared internalizeOperation validateInput validateOutput at ok'
    simp only [Bool.false_eq_true, ite_false, pure_bind, bind_pure] at ok'
    exact runtimeUnchecked_preserves_noCell (nm := ResidentRuntime.isSharedName) (by decide)
      (safeFn_of_ret (by simp [ResidentRuntime.isSharedFunction])) h ok'
  · -- `.getObjTagNatAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post NoUInt32DecEqCell (ResidentRuntime.internalizeGetObjTagNat m false) := by
      unfold ResidentRuntime.internalizeGetObjTagNat validateInput validateOutput
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
           rcases Array.mem_push.mp hg with hOld | rfl
           · exact h.2 g hOld
           · exact safeFn_of_bool (by decide +kernel))
    exact hP out ok'
  · -- `.readProjections`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentRuntime.internalizeReadProjections validateInput validateOutput at ok'
    simp only [Bool.false_eq_true, ite_false, pure_bind, bind_pure] at ok'
    obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
    have hBsSafe : ∀ b ∈ bs, RuntimeBinding.name b ≠ ``UInt32.decEq ∧ SafeUInt32DecEqFn (RuntimeBinding.function b) := by
      refine arrayMapM_forall (fun op _ b hb => ?_) hBs
      cases hNm : ResidentRuntime.readProjectionName? op with
      | none => simp [hNm] at hb
      | some nm =>
        simp only [hNm] at hb
        obtain ⟨fn, hFn, hb⟩ := bind_ok hb
        cases hb
        have hNmNe : nm ≠ ``UInt32.decEq := by
          cases op with
          | objectProj idx res =>
            cases res <;> simp [ResidentRuntime.readProjectionName?] at hNm
            all_goals (obtain ⟨_, _, rfl⟩ := hNm; exact isSimple_ne_uint32DecEq _)
          | usizeProj idx =>
            simp [ResidentRuntime.readProjectionName?] at hNm
            subst hNm; exact isSimple_ne_uint32DecEq _
          | scalarProj w off res =>
            cases res <;> simp [ResidentRuntime.readProjectionName?] at hNm
            all_goals (obtain ⟨_, _, rfl⟩ := hNm; exact isSimple_ne_uint32DecEq _)
          | _ => simp [ResidentRuntime.readProjectionName?] at hNm
        have hFnSafe : SafeUInt32DecEqFn fn := by
          have hWordSafe : ∀ n r o, SafeUInt32DecEqFn (wordProjection n r o) := fun n r o =>
            safeFn_of_ret (by unfold wordProjection; exact List.mem_append_right _ (by simp))
          unfold readProjectionFunction at hFn
          cases hAcc : op.constructorAccess with
          | write _ | other => rw [hAcc] at hFn; cases hFn
          | read r =>
            rw [hAcc] at hFn
            cases r with
            | object idx res =>
              unfold objectProjectionFunction at hFn
              cases hNm' : ResidentRuntime.readProjectionName? (.objectProj idx res) with
              | none => simp [hNm'] at hFn
              | some nm' =>
                simp only [hNm'] at hFn
                obtain ⟨_, _, hFn⟩ := bind_ok hFn
                cases hFn; exact hWordSafe _ _ _
            | usize idx =>
              unfold usizeProjectionFunction at hFn
              cases hNm' : ResidentRuntime.readProjectionName? (.usizeProj idx) with
              | none => simp [hNm'] at hFn
              | some nm' =>
                simp only [hNm'] at hFn
                obtain ⟨_, _, hFn⟩ := bind_ok hFn
                cases hFn; exact hWordSafe _ _ _
            | scalar w off res =>
              unfold scalarProjectionFunction at hFn
              cases hNm' : ResidentRuntime.readProjectionName? (.scalarProj w off res) with
              | none => simp [hNm'] at hFn
              | some nm' =>
                simp only [hNm'] at hFn
                obtain ⟨_, _, hFn⟩ := bind_ok hFn
                cases hFn
                exact safeFn_of_ret (List.mem_append_right _ (by simp))
        exact ⟨hNmNe, hFnSafe⟩
    exact runtimeOpsUnchecked_preserves_noCell hBsSafe h ok'
  · -- `.allocator`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post NoUInt32DecEqCell (ResidentAllocator.install m false) := by
      unfold ResidentAllocator.install
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals
        refine ⟨h.1, fun g hg => ?_⟩
        rcases Array.mem_append.mp hg with hOld | hNew
        · exact h.2 g hOld
        · simp only [ResidentAllocator.functions, Array.mem_def, List.mem_cons,
            List.not_mem_nil, or_false] at hNew
          rcases hNew with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact safeFn_of_ret (by simp [ResidentAllocator.frontierFunction,
                ResidentAllocator.setFrontierFunction, ResidentAllocator.rewindFunction,
                ResidentAllocator.allocateFunction, ResidentAllocator.recycleFunction,
                ResidentAllocator.store8Function, ResidentAllocator.store16Function,
                ResidentAllocator.store32Function, ResidentAllocator.store64Function])
            | exact safeFn_of_unreach (by simp [ResidentAllocator.oomTrapFunction])
    exact hP out ok'
  · -- `.closureProjections`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentRuntime.internalizeClosureProjections validateInput validateOutput at ok'
    simp only [Bool.false_eq_true, ite_false, pure_bind, bind_pure] at ok'
    obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
    have hPre0 : ∀ g, NoUInt32DecEqCell (if m.runtimeOperations.any isClosureApplicationOperation
        then installClosureApplicationGlobals m else (m, g)).1 := fun _ => by
      split <;> exact h
    have hBsSafe : ∀ b ∈ bs, RuntimeBinding.name b ≠ ``UInt32.decEq ∧ SafeUInt32DecEqFn (RuntimeBinding.function b) := by
      refine arrayMapM_forall (fun op _ b hb => ?_) hBs
      cases hNm : ResidentRuntime.closureProjectionName? op with
      | none => simp [hNm] at hb
      | some nm =>
        simp only [hNm] at hb
        cases hCoord : ResidentRuntime.closureProjectionCoordinate? op with
        | none => simp [hCoord] at hb
        | some coord =>
          simp only [hCoord] at hb
          obtain ⟨fn, hFn, hb⟩ := bind_ok hb
          cases hb
          have hNmNe : nm ≠ ``UInt32.decEq := by
            unfold ResidentRuntime.closureProjectionName? at hNm
            rw [hCoord] at hNm
            dsimp only [Bind.bind, Option.bind, pure] at hNm
            split at hNm
            · cases hNm
            · simp only [Option.some.injEq] at hNm
              subst hNm
              exact isSimple_ne_uint32DecEq _
          have hFnSafe : SafeUInt32DecEqFn fn := by
            have hP : ∀ g r, Post SafeUInt32DecEqFn (closureProjectionFunction g true coord.1 coord.2 r) := fun _ _ => by
              unfold closureProjectionFunction
              post
              all_goals exact safeFn_of_ret (by simp)
            exact hP _ _ fn hFn
          exact ⟨hNmNe, hFnSafe⟩
    exact runtimeOpsUnchecked_preserves_noCell hBsSafe (hPre0 _) ok'
  · -- `.closureMatches`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentRuntime.internalizeClosureMatches validateInput validateOutput at ok'
    simp only [Bool.false_eq_true, ite_false, pure, Except.pure, bind, Except.bind] at ok'
    split at ok'
    · cases ok'; exact h
    · obtain ⟨globals, _, ok'⟩ := bind_ok ok'
      split at ok'
      · cases ok'
      · obtain ⟨appFn, hApp, ok'⟩ := bind_ok ok'
        have hAppSafe : SafeUInt32DecEqFn appFn := by
          unfold takeClosureApplicationFunction at hApp
          obtain ⟨_, _, hApp⟩ := bind_ok hApp
          cases hApp; exact safeFn_of_ret (by simp)
        let m1 : FwModule := { m with
          functions := m.functions.push appFn
          runtimeOperations := Fir.Wasm.collectRuntimeOpsFrom m.runtimeOperations #[appFn] }
        have hM1 : NoUInt32DecEqCell m1 := by
          refine ⟨h.1, fun g hg => ?_⟩
          rcases Array.mem_push.mp hg with hOld | rfl
          · exact h.2 g hOld
          · exact hAppSafe
        obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
        obtain ⟨res, hU, ok'⟩ := bind_ok ok'
        cases ok'
        have hBsSafe : ∀ b ∈ bs, RuntimeBinding.name b ≠ ``UInt32.decEq ∧ SafeUInt32DecEqFn (RuntimeBinding.function b) := by
          refine arrayMapM_forall (fun op _ b hb => ?_) hBs
          cases hNm : ResidentRuntime.closureMatchName? m.closureDispatch op with
          | none => simp [hNm] at hb; split at hb <;> cases hb
          | some nm =>
            simp only [hNm] at hb
            obtain ⟨fn, hFn, hb⟩ := bind_ok hb
            cases hb
            have hNmNe : nm ≠ ``UInt32.decEq := by
              unfold ResidentRuntime.closureMatchName? at hNm
              simp only [Option.map_eq_some_iff] at hNm
              obtain ⟨_, _, rfl⟩ := hNm
              exact isSimple_ne_uint32DecEq _
            have hFnSafe : SafeUInt32DecEqFn fn := by
              unfold closureMatchFunction at hFn
              cases hC : ResidentRuntime.closureMatchCoordinate? m.closureDispatch op with
              | none => simp [hC] at hFn; split at hFn <;> cases hFn
              | some coord =>
                simp only [hC] at hFn
                cases hN : ResidentRuntime.closureMatchName? m.closureDispatch op with
                | none => simp [hN] at hFn
                | some _ =>
                  simp only [hN] at hFn
                  obtain ⟨_, _, hFn⟩ := bind_ok hFn
                  obtain ⟨_, _, hFn⟩ := bind_ok hFn
                  obtain ⟨_, _, hFn⟩ := bind_ok hFn
                  cases hFn
                  exact safeFn_of_ret (by simp)
            exact ⟨hNmNe, hFnSafe⟩
        exact runtimeOpsUnchecked_preserves_noCell hBsSafe hM1 hU
  · -- `.constructors`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentConstructor.internalizeConstructors at ok'
    simp only [Bool.false_eq_true, ite_false, pure, Except.pure, bind, Except.bind] at ok'
    split at ok'
    · split at ok'
      · obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
        obtain ⟨fns, hFns, ok'⟩ := bind_ok ok'
        cases ok'
        have hBsSafe : ∀ b ∈ bs, ResidentConstructor.Binding.name b ≠ ``UInt32.decEq ∧
            SafeUInt32DecEqFn (ResidentConstructor.Binding.function b) := by
          refine arrayMapM_forall (fun pair _ b hb => ?_) hBs
          split at hb
          · cases hb
          · obtain ⟨fn, hFn, hb⟩ := bind_ok hb
            cases hb
            have hFnSafe : SafeUInt32DecEqFn fn := by
              have hP : Post SafeUInt32DecEqFn (ResidentConstructor.constructorFunction pair.2 pair.1) := by
                unfold ResidentConstructor.constructorFunction
                post
                all_goals exact safeFn_of_ret (by simp [ResidentConstructor.typedAddressResult])
              exact hP fn hFn
            exact ⟨isSimple_ne_uint32DecEq _, hFnSafe⟩
        have hNamesNe := foldlM_names_ne (opOf := ResidentConstructor.Binding.operation)
          (nameOf := ResidentConstructor.Binding.name) bs (fun b hb => (hBsSafe b hb).1)
        have hInitSafe : ∀ g ∈ m.functions.map (ResidentConstructor.rewriteFunction
            (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
              fun names binding => names.insert (ResidentConstructor.Binding.operation binding)
                (ResidentConstructor.Binding.name binding))),
            SafeUInt32DecEqFn g := by
          intro g hg
          obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
          exact safeFn_of_mapCalls_id_helper hNamesNe (h.2 f hf)
        have hOutSafe : ∀ g ∈ fns, SafeUInt32DecEqFn g := by
          refine list_foldlM_push_safe bs _ fns (fun acc b hb mid hAcc hSt => ?_) hInitSafe hFns
          unfold ResidentConstructor.installBinding at hSt
          split at hSt
          · cases hSt
          · simp only [pure, Except.pure, Except.ok.injEq] at hSt
            subst hSt
            intro g hg
            rcases Array.mem_push.mp hg with hOld | rfl
            · exact hAcc g hOld
            · exact (hBsSafe b hb).2
        exact ⟨noExtImport_of_runtime_filter h.1 _, hOutSafe⟩
      · cases ok'
    · cases ok'
  · -- `.immediateNaturals`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentLiteral.internalizeImmediateNaturals internalizeMatching at ok'
    simp only [Bool.false_eq_true, ite_false, pure, Except.pure, bind, Except.bind] at ok'
    split at ok'
    · split at ok'
      · obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
        obtain ⟨fns, hFns, ok'⟩ := bind_ok ok'
        cases ok'
        have hBsSafe : ∀ b ∈ bs, ResidentLiteral.Binding.name b ≠ ``UInt32.decEq ∧
            SafeUInt32DecEqFn (ResidentLiteral.Binding.function b) := by
          refine arrayMapM_forall (fun pair _ b hb => ?_) hBs
          split at hb
          · cases hb
          · obtain ⟨fn, hFn, hb⟩ := bind_ok hb
            cases hb
            have hNmNe : operationName pair.2 pair.1 ≠ ``UInt32.decEq := by
              cases pair.1 <;> first | exact isSimple_ne_uint32DecEq _ | (rename_i l _; cases l <;> exact isSimple_ne_uint32DecEq _)
            have hFnSafe : SafeUInt32DecEqFn fn := by
              have hP : Post SafeUInt32DecEqFn (ResidentLiteral.literalFunction pair.2 pair.1) := by
                unfold ResidentLiteral.literalFunction naturalFunction stringFunction
                post
                all_goals exact safeFn_of_ret (by simp [ResidentLiteral.retagAddress])
              exact hP fn hFn
            exact ⟨hNmNe, hFnSafe⟩
        have hNamesNe := foldlM_names_ne (opOf := ResidentLiteral.Binding.operation)
          (nameOf := ResidentLiteral.Binding.name) bs (fun b hb => (hBsSafe b hb).1)
        have hInitSafe : ∀ g ∈ m.functions.map (ResidentLiteral.rewriteFunction
            (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
              fun names binding => names.insert (ResidentLiteral.Binding.operation binding)
                (ResidentLiteral.Binding.name binding))),
            SafeUInt32DecEqFn g := by
          intro g hg
          obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
          exact safeFn_of_mapCalls_id_helper hNamesNe (h.2 f hf)
        have hOutSafe : ∀ g ∈ fns, SafeUInt32DecEqFn g := by
          refine list_foldlM_push_safe bs _ fns (fun acc b hb mid hAcc hSt => ?_) hInitSafe hFns
          unfold ResidentLiteral.installBinding at hSt
          split at hSt
          · cases hSt
          · simp only [pure, Except.pure, Except.ok.injEq] at hSt
            subst hSt
            intro g hg
            rcases Array.mem_push.mp hg with hOld | rfl
            · exact hAcc g hOld
            · exact (hBsSafe b hb).2
        exact ⟨noExtImport_of_runtime_filter h.1 _, hOutSafe⟩
      · cases ok'
    · cases ok'
  · -- `.partialApplications`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentClosureAllocation.internalizePartialApplications at ok'
    simp only [Bool.false_eq_true, ite_false] at ok'
    split at ok'
    · split at ok'
      · obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
        obtain ⟨rws, hRws, ok'⟩ := bind_ok ok'
        cases ok'
        have hBsSafe : ∀ b ∈ bs, ResidentClosureAllocation.Binding.name b ≠ ``UInt32.decEq ∧
            SafeUInt32DecEqFn (ResidentClosureAllocation.Binding.function b) := by
          refine indexed_names (fun idx key => ?_) hBs
          intro b hb
          split at hb
          · exact (Post.throwBind (P := fun _ => False) b hb).elim
          · obtain ⟨fn, hFn, hb⟩ := bind_ok hb
            cases hb
            have hFnSafe : SafeUInt32DecEqFn fn := by
              have hP : ∀ ds, Post SafeUInt32DecEqFn
                  (ResidentClosureAllocation.partialApplicationFunctionForKey ds idx key) := fun _ => by
                cases key with
                | mk fields result =>
                  unfold ResidentClosureAllocation.partialApplicationFunctionForKey
                  post
                  exact safeFn_of_localSet (v := ResidentClosureAllocation.addressLocal) (by simp)
              exact hP _ fn hFn
            exact ⟨isSimple_ne_uint32DecEq _, hFnSafe⟩
        have : LawfulBEq ResidentClosureAllocation.HelperKey := {
          rfl := fun {a} => by
            cases a with | mk f r =>
              change (f == f && r == r) = true
              simp
          eq_of_beq := fun {a b} hEq => by
            cases a with | mk f1 r1 =>
            cases b with | mk f2 r2 =>
            change (f1 == f2 && r1 == r2) = true at hEq
            simp only [Bool.and_eq_true, beq_iff_eq] at hEq
            cases hEq.1; cases hEq.2; rfl }
        have hHelperNamesNe : ∀ key nm,
            (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
              fun names b => names.insert (ResidentClosureAllocation.Binding.key b)
                (ResidentClosureAllocation.Binding.name b)).get? key = some nm →
            nm ≠ ``UInt32.decEq := by
          rw [← Array.foldl_toList]
          have hFold : ∀ (l : List ResidentClosureAllocation.Binding)
              (acc : Std.HashMap _ Name),
              (∀ k nm, acc.get? k = some nm → nm ≠ ``UInt32.decEq) →
              (∀ b ∈ l, ResidentClosureAllocation.Binding.name b ≠ ``UInt32.decEq) →
              ∀ k nm, (l.foldl (fun names b => names.insert (ResidentClosureAllocation.Binding.key b)
                (ResidentClosureAllocation.Binding.name b)) acc).get? k = some nm →
                nm ≠ ``UInt32.decEq := by
            intro l
            induction l with
            | nil => intro acc hAcc _ k nm hG; exact hAcc k nm hG
            | cons b rest ih =>
              intro acc hAcc hX
              refine ih _ (fun k nm hG => ?_) (fun b' hb' => hX b' (List.mem_cons_of_mem _ hb'))
              rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG
              split at hG
              · injection hG with hEq; subst hEq; exact hX b (List.mem_cons_self ..)
              · rw [← Std.HashMap.get?_eq_getElem?] at hG; exact hAcc k nm hG
          exact hFold bs.toList _ (fun _ _ hG => by simp at hG)
            (fun b hb => (hBsSafe b (Array.mem_toList_iff.mp hb)).1)
        have hRwsNe : ∀ op b, rws.get? op = some b →
            ResidentClosureAllocation.RewriteBinding.name b ≠ ``UInt32.decEq := by
          have hFoldInv : ∀ {α ε σ : Type} {Inv : σ → Prop} {f : σ → α → Except ε σ}
              {xs : Array α} {init res : σ},
              (∀ s x r, Inv s → f s x = .ok r → Inv r) →
              Inv init → xs.foldlM f init = .ok res → Inv res := by
            intro α ε σ Inv f xs init res hStep hInit hRun
            rw [← Array.foldlM_toList] at hRun
            generalize xs.toList = l at hRun
            induction l generalizing init with
            | nil => cases hRun; exact hInit
            | cons x xs ih =>
              rw [List.foldlM_cons] at hRun
              obtain ⟨mid, h1, h2⟩ := bind_ok hRun
              exact ih (hStep init x mid hInit h1) h2
          refine hFoldInv (Inv := fun acc : Std.HashMap RuntimeOp ResidentClosureAllocation.RewriteBinding =>
              ∀ op b, acc.get? op = some b →
                ResidentClosureAllocation.RewriteBinding.name b ≠ ``UInt32.decEq)
            (fun acc op mid hAcc h1 => ?_) (fun _ _ hG => by simp at hG) hRws
          cases op with
          | partialApply targetName arity fixed fields result =>
            dsimp only at h1
            split at h1
            · split at h1
              · split at h1
                · split at h1
                  · rename_i nm hNm
                    obtain ⟨_, _, h1⟩ := bind_ok h1
                    obtain ⟨_, _, h1⟩ := bind_ok h1
                    cases h1
                    intro op' b' hG
                    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG
                    split at hG
                    · injection hG with hEq; subst hEq
                      exact hHelperNamesNe _ nm hNm
                    · rw [← Std.HashMap.get?_eq_getElem?] at hG; exact hAcc op' b' hG
                  · cases h1
                · cases h1
              · cases h1
            · cases h1
          | _ => exact (Post.throw (P := fun _ => False) mid h1).elim
        refine ⟨noExtImport_of_runtime_filter h.1 _, fun g hg => ?_⟩
        rcases Array.mem_append.mp hg with hOld | hNew
        · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
          rcases h.2 f hf with hNB | hCalls
          · exact .inl (closureAllocRewrite_preserves_hasNonBlockNonCall rws f.body hNB)
          · exact .inr (closureAllocRewrite_preserves_calls rws hRwsNe f.body hCalls)
        · obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp hNew
          exact (hBsSafe b hb).2
      · cases ok'
    · cases ok'
  · -- `.setters`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentMutation.internalizeSetters at ok'
    simp only [Bool.false_eq_true, ite_false, bind_pure] at ok'
    split at ok'
    · obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
      have hBsSafe : ∀ b ∈ bs, Binding.name b ≠ ``UInt32.decEq ∧ SafeUInt32DecEqFn (Binding.function b) := by
        refine arrayMapM_forall (fun pair _ b hb => ?_) hBs
        split at hb
        · exact (Post.throwBind (P := fun _ => False) b hb).elim
        · obtain ⟨fn, hFn, hb⟩ := bind_ok hb
          cases hb
          have hFnSafe : SafeUInt32DecEqFn fn := by
            have hRawPrefix : HasNonBlockNonCall rawAddressPrefix := by
              have hb : hasNonBlockNonCallBool rawAddressPrefix = true := by decide +kernel
              obtain ⟨i, hi, hti⟩ := List.any_eq_true.mp hb
              refine ⟨i, hi, ?_⟩
              cases i <;> simp [IsTerminalOrControl] at hti ⊢
            have hP : Post SafeUInt32DecEqFn (ResidentMutation.setterFunction pair.2 pair.1) := by
              unfold ResidentMutation.setterFunction objectSetFunction scalarSetFunction usizeSetFunction
              post
              all_goals
                obtain ⟨i, hi, hti⟩ := hRawPrefix
                exact .inl ⟨i, List.mem_append_left _ hi, hti⟩
            exact hP fn hFn
          exact ⟨isSimple_ne_uint32DecEq _, hFnSafe⟩
      exact mutBindings_preserves_noCell hBsSafe h ok'
    · cases ok'
  · -- `.increments`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentReferenceCount.internalizeIncrements at ok'
    simp only [Bool.false_eq_true, ite_false] at ok'
    split at ok'
    · split at ok'
      · exact (Post.throwBind (P := fun _ => False) out ok').elim
      · obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
        obtain ⟨fns, hFor, ok'⟩ := bind_ok ok'
        cases ok'
        have hBsSafe : ∀ b ∈ bs, ResidentReferenceCount.Binding.name b ≠ ``UInt32.decEq ∧
            SafeUInt32DecEqFn (ResidentReferenceCount.Binding.function b) := by
          refine arrayMapM_forall (fun pair _ b hb => ?_) hBs
          split at hb
          · exact (Post.throwBind (P := fun _ => False) b hb).elim
          · cases hOp : pair.1 with
            | inc amount check =>
              simp only [hOp] at hb
              obtain ⟨fn, hFn, hb⟩ := bind_ok hb
              cases hb
              unfold ResidentReferenceCount.incrementFunction at hFn
              simp only [pure, Except.pure, Except.ok.injEq] at hFn
              subst hFn
              exact ⟨isSimple_ne_uint32DecEq _, .inl ⟨_,
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
                trivial⟩⟩
            | _ => simp [hOp] at hb
        have hNamesNe := foldlM_names_ne (opOf := ResidentReferenceCount.Binding.operation)
          (nameOf := ResidentReferenceCount.Binding.name) bs (fun b hb => (hBsSafe b hb).1)
        have hInitSafe : ∀ g ∈ (m.functions.push incrementOnceFunction).map (fun function =>
            { function with body := function.body.map (ResidentReferenceCount.rewriteInstruction
                (bs.foldl (init := Std.HashMap.emptyWithCapacity bs.size)
                  fun names binding => names.insert (ResidentReferenceCount.Binding.operation binding)
                    (ResidentReferenceCount.Binding.name binding))) }),
            SafeUInt32DecEqFn g := by
          intro g hg
          obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
          have hFSafe : SafeUInt32DecEqFn f := by
            rcases Array.mem_push.mp hf with hM | rfl
            · exact h.2 f hM
            · exact safeFn_of_bool (by decide +kernel)
          exact safeFn_of_mapCalls_id_helper hNamesNe hFSafe
        have hForSafe : ∀ g ∈ fns, SafeUInt32DecEqFn g :=
          FirTalos.Linker.forIn_inv (Inv := fun s : Array FwFunction => ∀ g ∈ s, SafeUInt32DecEqFn g)
            (fun binding fns => do
              if fns.any (·.name == ResidentReferenceCount.Binding.name binding) then
                throw (ResidentReferenceCount.LinkError.reservedDeclaration (ResidentReferenceCount.Binding.name binding))
              pure (ForInStep.yield (fns.push (ResidentReferenceCount.Binding.function binding))))
            bs.toList _ fns (fun b hb s r hr hs => by
              dsimp only at hr
              split at hr
              · exact (Post.throwBind (P := fun _ => False) r hr).elim
              · simp only [pure, Except.pure, Except.ok.injEq] at hr
                subst hr
                refine ⟨_, rfl, fun g hg => ?_⟩
                rcases Array.mem_push.mp hg with hOld | rfl
                · exact hs g hOld
                · exact (hBsSafe b (Array.mem_toList_iff.mp hb)).2)
            (by simpa [Array.forIn_toList] using hFor) hInitSafe
        exact ⟨noExtImport_of_runtime_filter h.1 _, hForSafe⟩
    · cases ok'
  · -- `.releases`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentRelease.internalizeReleases at ok'
    simp only [Bool.false_eq_true, ite_false] at ok'
    split at ok'
    · split at ok'
      · exact (Post.throwBind (P := fun _ => False) out ok').elim
      · obtain ⟨decFn, hDec, ok'⟩ := bind_ok ok'
        obtain ⟨wraps, hWrap, ok'⟩ := bind_ok ok'
        cases ok'
        have hSpecSafe : ∀ f ∈ (ResidentRelease.specializeCheckedDecrements m).functions,
            SafeUInt32DecEqFn f := by
          intro f hf
          obtain ⟨f0, hf0, rfl⟩ := Array.mem_map.mp hf
          rcases h.2 f0 hf0 with hNB | hCalls
          · exact .inl (specializeCheckedDec_hasNonBlockNonCall _ f0.body hNB)
          · exact .inr (specDec_preserves_calls _ f0.body hCalls)
        have hDecSafe : SafeUInt32DecEqFn decFn := by
          unfold ResidentRelease.decrementOnceFunction at hDec
          split at hDec
          · exact (Post.throwBind (P := fun _ => False) decFn hDec).elim
          · obtain ⟨body, hBody, hDec⟩ := bind_ok hDec
            cases hDec
            unfold ResidentRelease.decrementOnceBody at hBody
            obtain ⟨_, _, hBody⟩ := bind_ok hBody
            cases hBody
            exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), trivial⟩
        have hWrapsSafe : ∀ w ∈ wraps, SafeUInt32DecEqFn w := by
          refine listMapM_forall (fun pair _ w hw => ?_) hWrap
          unfold operationFunction at hw
          cases hOp : pair.1 with
          | dec amount check _ =>
            simp only [hOp] at hw
            unfold decrementWrapper at hw
            obtain ⟨_, _, hw⟩ := bind_ok hw
            cases hw; exact safeFn_of_ret (by simp)
          | delete =>
            simp only [hOp, pure, Except.pure, Except.ok.injEq] at hw
            subst hw
            exact .inl ⟨_, List.mem_append_right _ (List.mem_cons_self ..), trivial⟩
          | _ => simp [hOp] at hw
        have hSpecImp : (ResidentRelease.specializeCheckedDecrements m).imports.any
            (·.declaration? == some ``UInt32.decEq) = false :=
          noExtImport_of_runtime_filter h.1 _
        refine ⟨noExtImport_of_runtime_filter hSpecImp _, fun g hg => ?_⟩
        rcases Array.mem_append.mp hg with h1 | hW
        · rcases Array.mem_append.mp h1 with hOld | hTwo
          · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
            refine safeFn_of_mapCalls_id_helper (fun _ nm hFind => ?_) (hSpecSafe f hf)
            simp only [Option.map_eq_some_iff] at hFind
            obtain ⟨pr, hF, rfl⟩ := hFind
            have hM := List.mem_of_find?_eq_some hF
            obtain ⟨_, _, hEq⟩ := List.mem_map.mp hM
            rw [← hEq]; exact isSimple_ne_uint32DecEq _
          · simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hTwo
            rcases hTwo with rfl | rfl
            · exact safeFn_of_bool (by decide +kernel)
            · exact hDecSafe
        · exact hWrapsSafe g (Array.mem_toList_iff.mpr hW)
    · cases ok'
  · -- `.tagSetters`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentMutation.internalizeTagSetters at ok'
    simp only [Bool.false_eq_true, ite_false, bind_pure] at ok'
    split at ok'
    · obtain ⟨bs, hBs, ok'⟩ := bind_ok ok'
      have hBsSafe : ∀ b ∈ bs, Binding.name b ≠ ``UInt32.decEq ∧ SafeUInt32DecEqFn (Binding.function b) := by
        refine arrayMapM_forall (fun pair _ b hb => ?_) hBs
        split at hb
        · exact (Post.throwBind (P := fun _ => False) b hb).elim
        · obtain ⟨fn, hFn, hb⟩ := bind_ok hb
          cases hb
          have hFnSafe : SafeUInt32DecEqFn fn := by
            have hRawPrefix : HasNonBlockNonCall rawAddressPrefix := by
              have hb : hasNonBlockNonCallBool rawAddressPrefix = true := by decide +kernel
              obtain ⟨i, hi, hti⟩ := List.any_eq_true.mp hb
              refine ⟨i, hi, ?_⟩
              cases i <;> simp [IsTerminalOrControl] at hti ⊢
            have hP : Post SafeUInt32DecEqFn (ResidentMutation.tagSetterFunction pair.2 pair.1) := by
              unfold ResidentMutation.tagSetterFunction
              post
              obtain ⟨i, hi, hti⟩ := hRawPrefix
              exact .inl ⟨i, List.mem_append_left _ hi, hti⟩
            exact hP fn hFn
          exact ⟨isSimple_ne_uint32DecEq _, hFnSafe⟩
      exact mutBindings_preserves_noCell hBsSafe h ok'
    · cases ok'
  · -- `.cacheSets`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentCache.internalizeCacheSets at ok'
    simp only [Bool.false_eq_true, ite_false] at ok'
    cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
    | false => simp only [hMem, Bool.false_eq_true, ↓reduceIte] at ok'; cases ok'
    | true =>
      simp only [hMem, ↓reduceIte] at ok'
      split at ok'
      · cases ok'; exact h
      · split at ok'
        · exact (Post.throwBind (P := fun _ => False) out ok').elim
        · split at ok'
          · exact (Post.throwBind (P := fun _ => False) out ok').elim
          · obtain ⟨wraps, hWrap, ok'⟩ := bind_ok ok'
            have hWrapsSafe : ∀ w ∈ wraps, SafeUInt32DecEqFn w := by
              refine listMapM_forall (fun pair _ w hw => ?_) hWrap
              unfold cacheSetFunction at hw
              cases hOp : pair.1 with
              | cacheSet nm val =>
                simp only [hOp] at hw
                split at hw
                · cases hw
                  exact safeFn_of_ret (List.mem_append_right _ (by simp))
                · exact (Post.throwBind (P := fun _ => False) w hw).elim
              | _ =>
                simp only [hOp] at hw
                split at hw
                · cases hw
                · exact (Post.throwBind (P := fun _ => False) w hw).elim
            have hFinishCache : ∀ (rws : List (RuntimeOp × Name)) (exps : Array Name)
                (globs : Array Fir.Wasm.GlobalDecl) (pers : Array FwFunction),
                (∀ pr ∈ rws, pr.2 ≠ ``UInt32.decEq) →
                (∀ p0 ∈ pers, SafeUInt32DecEqFn p0) →
                (let functions := (m.functions.map (ResidentCache.rewriteFunction rws)) ++ pers ++ wraps.toArray
                 let runtimeOperations := Fir.Wasm.collectRuntimeOps functions
                 let result : FwModule := {
                   m with
                   imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ m.imports.filter (·.operation?.isNone)
                   functions
                   exports := exps
                   runtimeOperations
                   globals := globs }
                 match (if ((m.runtimeOperations.filter ResidentCache.isCacheSet).any (retainedObjectCache m)) = true
                     then some (m.cacheGlobalCount + m.globals.size) else none) with
                 | some idx => installCacheAwareRewind result idx
                 | none => Except.ok result) = .ok out →
                NoUInt32DecEqCell out := by
              intro rws exps globs pers hRwsNe hPersSafe hFin
              let functions := (m.functions.map (ResidentCache.rewriteFunction rws)) ++ pers ++ wraps.toArray
              let runtimeOperations := Fir.Wasm.collectRuntimeOps functions
              let result : FwModule := {
                m with
                imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ m.imports.filter (·.operation?.isNone)
                functions
                exports := exps
                runtimeOperations
                globals := globs }
              have hMidSafe : NoUInt32DecEqCell result := by
                refine ⟨noExtImport_of_runtime_filter h.1 _, fun g hg => ?_⟩
                rcases Array.mem_append.mp hg with h1 | hW
                · rcases Array.mem_append.mp h1 with hOld | hP
                  · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
                    exact safeFn_of_mapCalls_id_helper (fun _ nm hFind => by
                      simp only [Option.map_eq_some_iff] at hFind
                      obtain ⟨pr, hF, rfl⟩ := hFind
                      exact hRwsNe pr (List.mem_of_find?_eq_some hF)) (h.2 f hf)
                  · exact hPersSafe g hP
                · exact hWrapsSafe g (Array.mem_toList_iff.mpr hW)
              cases hFl : (if ((m.runtimeOperations.filter ResidentCache.isCacheSet).any (retainedObjectCache m)) = true
                  then some (m.cacheGlobalCount + m.globals.size) else none) with
              | none =>
                simp only [hFl] at hFin; cases hFin; exact hMidSafe
              | some idx =>
                simp only [hFl] at hFin
                have hRew : Post NoUInt32DecEqCell (installCacheAwareRewind result idx) := by
                  unfold installCacheAwareRewind
                  post
                  refine ⟨hMidSafe.1, fun g hg => ?_⟩
                  obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hg
                  split
                  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), trivial⟩
                  · exact hMidSafe.2 f hf
                exact hRew out hFin
            have hRwsNe : ∀ pr ∈ ((m.runtimeOperations.filter ResidentCache.isCacheSet).toList.zipIdx.map
                fun x => (x.1, ResidentCache.cacheSetName x.2)), pr.2 ≠ ``UInt32.decEq := by
              intro pr hPr
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hPr
              exact isSimple_ne_uint32DecEq _
            split at ok'
            · obtain ⟨mp, hMP, ok'⟩ := bind_ok ok'
              have hMPSafe : SafeUInt32DecEqFn mp := by
                have hP : Post SafeUInt32DecEqFn (markPersistentFunction m.closureDescriptors) := by
                  unfold markPersistentFunction
                  post
                  exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), trivial⟩
                exact hP mp hMP
              simp only [pure_bind, bind_pure] at ok'
              exact hFinishCache _ _ _ #[mp] hRwsNe (fun p0 hp0 => by
                simp only [Array.mem_def, List.mem_singleton] at hp0; subst hp0; exact hMPSafe) ok'
            · simp only [pure_bind, bind_pure] at ok'
              exact hFinishCache _ _ _ #[] hRwsNe (fun _ hm => by simp at hm) ok'

/-! ### `.scalarBoxesAvailable` and `BetweenScalarAndString` steps produce/preserve `NoUInt32DecEqCell` -/

/-- `ResidentScalarBox.internalizeOperations` unconditionally eliminates any `UInt32.decEq`
import and rewrites every call to `UInt32.decEq` into `uint32DecEqName`, yielding
`NoUInt32DecEqCell out` for any input module `m`. -/
private theorem scalarBoxOps_produces_noCell {m out : FwModule} {ops : Array RuntimeOp}
    (ok : ResidentScalarBox.internalizeOperations m ops false = .ok out) :
    NoUInt32DecEqCell out := by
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
        SafeUInt32DecEqFn (ResidentScalarBox.Binding.function b)) →
      bindings.foldlM (init := m.functions.map fun function =>
        { function with body := function.body.map (ResidentScalarBox.rewriteInstruction bindings) })
        ResidentScalarBox.installBinding = .ok fns →
      ∀ g ∈ (if m.imports.any (·.declaration? == some `UInt32.decEq)
          then fns.push ResidentScalarBox.uint32DecEqFunction else fns),
        SafeUInt32DecEqFn g := by
    intro bindings fns hBsSafe hFold
    have hInitSafe : ∀ g ∈ m.functions.map (fun function =>
        { function with body := function.body.map (ResidentScalarBox.rewriteInstruction bindings) }),
        SafeUInt32DecEqFn g := by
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
    have hFnsSafe : ∀ g ∈ fns, SafeUInt32DecEqFn g := by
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
  have hP : Post NoUInt32DecEqCell (ResidentScalarBox.internalizeOperations m ops false) := by
    unfold ResidentScalarBox.internalizeOperations
    simp only [Bool.false_eq_true, ite_false]
    have hAfterPres : Post NoUInt32DecEqCell ((do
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
            SafeUInt32DecEqFn (ResidentScalarBox.Binding.function b))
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
    NoUInt32DecEqCell out := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := transform_ok ok
  unfold ResidentScalarBox.internalizeAvailable at ok'
  exact scalarBoxOps_produces_noCell ok'

/-- Steps strictly between `.scalarBoxesAvailable` and `.stringOperationsAvailable` in `fullPolicySteps`. -/
private def BetweenScalarAndString (s : ResidentLinker.Step) : Prop :=
  s ∈ ([.numericAvailable, .bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable,
        .floatAvailable, .arraysTrustedAvailable, .byteArraysTrustedAvailable,
        .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable] :
        List ResidentLinker.Step)

open private trustedCalls from Fir.Wasm.Emit.ResidentByteArray in
private theorem betweenScalarAndString_preserves_noCell {s : ResidentLinker.Step}
    (hBet : BetweenScalarAndString s) {m out : FwModule}
    (h : NoUInt32DecEqCell m) (ok : applyStep false s m = .ok out) :
    NoUInt32DecEqCell out := by
  simp only [BetweenScalarAndString, List.mem_cons, List.not_mem_nil, or_false] at hBet
  rcases hBet with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `.numericAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post NoUInt32DecEqCell (ResidentNumeric.internalizeAvailable m false) := by
      unfold ResidentNumeric.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      post
      refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
      rcases Array.mem_append.mp hg with h1 | hExt
      · rcases Array.mem_append.mp h1 with hOld | hInt
        · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
          refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (h.2 f hf)
          split
          · exact isSimple_ne_uint32DecEq _
          · exact hNe
        · exact safeFn_of_all_bool (by decide +kernel) hInt
      · exact safeFn_of_all_bool (by decide +kernel) hExt
    exact hP out ok'
  · -- `.bigNumeric`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hRwsCalls := rws_calls_of_bool (rws := ResidentBigNumeric.internalCallSiteRewrites) (by decide +kernel)
    have hP : Post NoUInt32DecEqCell (ResidentBigNumeric.internalize m false) := by
      unfold ResidentBigNumeric.internalize
      simp only [Bool.false_eq_true, ite_false]
      refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
      refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
      refine Post.keep fun _ _ => ?_
      refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
      refine Post.keep fun _ _ => ?_
      refine Post.bind (fun fns : Array FwFunction => ∀ f ∈ fns, SafeUInt32DecEqFn f)
        (fun fns hRw => callSiteRewriteModule_preserves_safe hRwsCalls h.2 (mapError_ok hRw))
        (fun fns hFns => Post.pure ?_)
      refine ⟨h.1, fun g hg => ?_⟩
      rcases Array.mem_append.mp hg with h1 | hExt
      · rcases Array.mem_append.mp h1 with hOld | hInt
        · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
          unfold ResidentBigNumeric.rewriteFunction ResidentBigNumeric.rewriteInstruction
          refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (hFns f hf)
          cases hG : ResidentBigNumeric.replacementNames.get? nm with
          | none => simpa [hG] using hNe
          | some nm' =>
            simp only [Option.getD_some]
            have hReplNe : ∀ (xs : List Name) (acc : Std.HashMap Name Name),
                (∀ k v, acc.get? k = some v → v ≠ ``UInt32.decEq) →
                ∀ k v, (xs.foldl (fun names d =>
                  names.insert (ResidentNumeric.externalName d) (ResidentBigNumeric.externalName d))
                  acc).get? k = some v → v ≠ ``UInt32.decEq := by
              intro xs
              induction xs with
              | nil => intro acc hAcc k v h; exact hAcc k v h
              | cons d ds ih =>
                intro acc hAcc
                refine ih _ (fun k v h => ?_)
                rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h
                split at h
                · injection h with hEq; subst hEq; exact isSimple_ne_uint32DecEq _
                · rw [← Std.HashMap.get?_eq_getElem?] at h; exact hAcc k v h
            unfold ResidentBigNumeric.replacementNames at hG
            rw [← Array.foldl_toList] at hG
            exact hReplNe _ _ (fun _ _ h0 => by simp at h0) nm nm' hG
        · exact safeFn_of_all_bool (by decide +kernel) hInt
      · exact safeFn_of_all_bool (by decide +kernel) hExt
    exact hP out ok'
  · -- `.natArithmeticAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hRwsCalls := rws_calls_of_bool (rws := ResidentNatArithmetic.callSiteRewrites) (by decide +kernel)
    have hP : Post NoUInt32DecEqCell (ResidentNatArithmetic.internalizeAvailable m false) := by
      unfold ResidentNatArithmetic.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
      refine Post.ite (fun _ => Post.pure h) (fun _ => ?_)
      refine Post.keep fun _ _ => ?_
      refine Post.keep fun _ _ => ?_
      refine Post.keep fun _ _ => ?_
      refine Post.bind (fun fns : Array FwFunction => ∀ f ∈ fns, SafeUInt32DecEqFn f)
        (fun fns hRw => callSiteRewriteModule_preserves_safe
          (fun r hr => hRwsCalls r (Array.mem_filter.mp hr).1) h.2 (mapError_ok hRw))
        (fun fns hFns => Post.pure ?_)
      refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
      rcases Array.mem_append.mp hg with h1 | hExt
      · rcases Array.mem_append.mp h1 with hOld | hInt
        · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
          refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (hFns f hf)
          split
          · exact isSimple_ne_uint32DecEq _
          · exact hNe
        · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hInt).1
      · have hMemIte : ∀ {c : Prop} [Decidable c] {a b : Array FwFunction},
            g ∈ (if c then a else b) → g ∈ a ∨ g ∈ b := fun {c _ a b} hm => by
          split at hm; exact .inl hm; exact .inr hm
        rcases hMemIte hExt with hP1 | hP2
        · rcases Array.mem_push.mp hP1 with hExt1 | rfl
          · rcases hMemIte hExt1 with hM1 | hM2
            · rcases Array.mem_push.mp hM1 with hExt2 | rfl
              · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hExt2).1
              · exact safeFn_of_bool (by decide +kernel)
            · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hM2).1
          · exact safeFn_of_bool (by decide +kernel)
        · rcases hMemIte hP2 with hM1 | hM2
          · rcases Array.mem_push.mp hM1 with hExt2 | rfl
            · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hExt2).1
            · exact safeFn_of_bool (by decide +kernel)
          · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hM2).1
    exact hP out ok'
  · -- `.fixedWidthAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post NoUInt32DecEqCell (ResidentFixedWidth.internalizeAvailable m false) := by
      unfold ResidentFixedWidth.internalizeAvailable ResidentFixedWidth.internalizeSelected
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
           rcases Array.mem_append.mp hg with hOld | hNew
           · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
             refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (h.2 f hf)
             split
             · exact isSimple_ne_uint32DecEq _
             · exact hNe
           · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hNew).1)
    exact hP out ok'
  · -- `.floatAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hRunOne : ∀ (m0 : FwModule) (op : RuntimeOp), NoUInt32DecEqCell m0 →
        Post NoUInt32DecEqCell (ResidentFloat.internalizeRuntimeOne m0 op) := by
      intro m0 op h0
      unfold ResidentFloat.internalizeRuntimeOne
      intro r hr
      cases hNm : ResidentFloat.runtimeName? op with
      | none => simp [hNm] at hr
      | some nm =>
        simp only [hNm] at hr
        split at hr
        · cases hr
        · obtain ⟨fn, hFn, hr⟩ := bind_ok hr
          cases hr
          have hNmNe : nm ≠ ``UInt32.decEq := by
            cases op with
            | box k r =>
              cases k <;> cases r <;> simp [ResidentFloat.runtimeName?] at hNm
              all_goals (subst hNm; exact isSimple_ne_uint32DecEq _)
            | unbox k =>
              cases k <;> simp [ResidentFloat.runtimeName?] at hNm
              all_goals (subst hNm; exact isSimple_ne_uint32DecEq _)
            | scalarProj w o r =>
              cases r <;> simp [ResidentFloat.runtimeName?] at hNm
              subst hNm; exact isSimple_ne_uint32DecEq _
            | _ => simp [ResidentFloat.runtimeName?] at hNm
          have hFnSafe : SafeUInt32DecEqFn fn := by
            cases op with
            | box k r =>
              cases k <;> cases r <;> simp [ResidentFloat.runtimeFunction] at hFn
              all_goals (cases hFn; exact safeFn_of_bool (by decide +kernel))
            | unbox k =>
              cases k <;> simp [ResidentFloat.runtimeFunction] at hFn
              all_goals (cases hFn; exact safeFn_of_bool (by decide +kernel))
            | scalarProj w o r =>
              cases r <;> simp [ResidentFloat.runtimeFunction] at hFn
              have hP : Post SafeUInt32DecEqFn (ResidentFloat.scalarProjectionFunction w o) := by
                unfold ResidentFloat.scalarProjectionFunction; post; exact safeFn_of_ret (by simp)
              exact hP fn hFn
            | _ => simp [ResidentFloat.runtimeFunction] at hFn
          refine ⟨noExtImport_of_runtime_filter h0.1 _, fun g hg => ?_⟩
          rcases Array.mem_push.mp hg with hOld | rfl
          · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
            exact safeFn_of_mapCalls_id_helper (fun _ k heq => by
              split at heq
              · injection heq with hEq; exact hEq ▸ hNmNe
              · cases heq) (h0.2 f hf)
          · exact hFnSafe
    have hRunAll : ∀ (m0 : FwModule), NoUInt32DecEqCell m0 →
        Post NoUInt32DecEqCell (ResidentFloat.internalizeRuntime m0) := by
      intro m0 h0 r hr
      unfold ResidentFloat.internalizeRuntime at hr
      rw [← Array.foldlM_toList] at hr
      have hAux : ∀ (l : List RuntimeOp) (acc : FwModule), NoUInt32DecEqCell acc →
          l.foldlM ResidentFloat.internalizeRuntimeOne acc = .ok r → NoUInt32DecEqCell r := by
        intro l
        induction l with
        | nil => intro acc hA hOk; cases hOk; exact hA
        | cons op ops ih =>
          intro acc hA hOk
          rw [List.foldlM_cons] at hOk
          obtain ⟨mid, h1, h2⟩ := bind_ok hOk
          exact ih mid (hRunOne acc op hA mid h1) h2
      exact hAux _ m0 h0 hr
    have hP : Post NoUInt32DecEqCell (ResidentFloat.internalizeAvailable m false) := by
      unfold ResidentFloat.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      repeat' with_reducible first
        | refine Post.pure ?_ | refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | exact Post.throwBind
        | refine Post.bind NoUInt32DecEqCell (hRunAll m h) (fun m1 h1 => ?_)
        | refine Post.keep fun _ _ => ?_
      all_goals first
        | exact h
        | (refine ⟨noExtImport_of_decl_filter h1.1 _, fun g hg => ?_⟩
           rcases Array.mem_append.mp hg with hOld | hNew
           · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
             refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (h1.2 f hf)
             split
             · exact isSimple_ne_uint32DecEq _
             · exact hNe
           · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hNew).1)
    exact hP out ok'
  · -- `.arraysTrustedAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hRwsCalls := rws_calls_of_bool (rws := ResidentArray.trustedCallSiteRewrites) (by decide +kernel)
    have hP : Post NoUInt32DecEqCell (ResidentArray.internalizeAvailableTrusted m false) := by
      unfold ResidentArray.internalizeAvailableTrusted ResidentArray.internalizeSelected
      simp only [Bool.false_eq_true, ite_false]
      refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
      refine Post.ite (fun _ => ?_) (fun _ => Post.throw)
      refine Post.keep fun _ _ => ?_
      refine Post.keep fun _ _ => ?_
      refine Post.keep fun _ _ => ?_
      refine Post.keep fun _ _ => ?_
      refine Post.bind (fun fns : Array FwFunction => ∀ f ∈ fns, SafeUInt32DecEqFn f)
        (fun fns hRw => callSiteRewriteModule_preserves_safe
          (fun r hr => hRwsCalls r (Array.mem_filter.mp hr).1) h.2 (mapError_ok hRw))
        (fun fns hFns => Post.pure (by
          refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
          rcases Array.mem_append.mp hg with hOld | hNew
          · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
            refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (hFns f hf)
            split
            · exact isSimple_ne_uint32DecEq _
            · exact hNe
          · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hNew).1))
    exact hP out ok'
  · -- `.byteArraysTrustedAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    unfold ResidentByteArray.internalizeAvailableTrusted at ok'
    dsimp only at ok'
    split at ok'
    · cases ok'; exact h
    · have hSel : ∀ m1 decs, NoUInt32DecEqCell m1 →
          Post NoUInt32DecEqCell (ResidentByteArray.internalizeSelected m1 decs trustedCalls false) := by
        intro m1 decs h1
        unfold ResidentByteArray.internalizeSelected
        simp only [Bool.false_eq_true, ite_false]
        post
        all_goals (
          refine ⟨noExtImport_of_decl_filter h1.1 _, fun g hg => ?_⟩
          rcases Array.mem_append.mp hg with hOld | hNew
          · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
            refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (h1.2 f hf)
            split
            · exact isSimple_ne_uint32DecEq _
            · exact hNe
          · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hNew).1)
      split at ok'
      · obtain ⟨m1, hM1, ok'⟩ := bind_ok ok'
        cases hM1
        exact hSel m _ h out ok'
      · obtain ⟨m1, hM1, ok'⟩ := bind_ok ok'
        exact hSel m1 _ (scalarBoxOps_produces_noCell (mapError_ok hM1)) out ok'
  · -- `.natModAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post NoUInt32DecEqCell (ResidentNatMod.internalizeAvailable m false) := by
      unfold ResidentNatMod.internalizeAvailable ResidentNatMod.internalize
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
           rcases Array.mem_push.mp hg with hOld | rfl
           · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
             refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (h.2 f hf)
             split
             · exact isSimple_ne_uint32DecEq _
             · exact hNe
           · exact safeFn_of_bool (by decide +kernel))
    exact hP out ok'
  · -- `.natShiftAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hRwsCalls := rws_calls_of_bool (rws := ResidentNatShift.callSiteRewrites) (by decide +kernel)
    have hNatShiftAfter : ∀ (b1 b2 : Bool) (fns : Array FwFunction),
        (∀ f ∈ fns, SafeUInt32DecEqFn f) →
        ∀ g ∈ (let linked := fns.map fun candidate =>
                 { candidate with body := candidate.body.map (ResidentNatShift.rewriteInstruction b1 b2) }
               let fns1 := if b1 then linked.push ResidentNatShift.function else linked
               if b2 then fns1.push ResidentNatShift.log2Function else fns1),
          SafeUInt32DecEqFn g := by
      intro b1 b2 fns hFns g hg
      have hLinked : ∀ f ∈ fns.map (fun candidate =>
          { candidate with body := candidate.body.map (ResidentNatShift.rewriteInstruction b1 b2) }),
          SafeUInt32DecEqFn f := by
        intro f hf
        obtain ⟨f0, hf0, rfl⟩ := Array.mem_map.mp hf
        refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (hFns f0 hf0)
        split
        · exact isSimple_ne_uint32DecEq _
        · split
          · exact isSimple_ne_uint32DecEq _
          · exact hNe
      dsimp only at hg
      split at hg
      · rcases Array.mem_push.mp hg with h1 | rfl
        · split at h1
          · rcases Array.mem_push.mp h1 with hL | rfl
            · exact hLinked g hL
            · exact safeFn_of_bool (by decide +kernel)
          · exact hLinked g h1
        · exact safeFn_of_bool (by decide +kernel)
      · split at hg
        · rcases Array.mem_push.mp hg with hL | rfl
          · exact hLinked g hL
          · exact safeFn_of_bool (by decide +kernel)
        · exact hLinked g hg
    have hP : Post NoUInt32DecEqCell (ResidentNatShift.internalizeAvailable m false) := by
      unfold ResidentNatShift.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      repeat' first
        | with_reducible refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | with_reducible exact Post.throwBind
        | refine Post.bind (fun fns : Array FwFunction => ∀ f ∈ fns, SafeUInt32DecEqFn f)
            (fun fns hRw => callSiteRewriteModule_preserves_safe
              (fun r hr => by
                by_cases hN : (m.imports.any fun x => x.declaration? == some ResidentNatShift.declaration) = true
                · simp [hN] at hr; exact hRwsCalls r hr
                · simp [hN] at hr) h.2 (mapError_ok hRw))
            (fun fns hFns => Post.pure ⟨noExtImport_of_any_filter h.1 _, hNatShiftAfter _ _ fns hFns⟩)
        | with_reducible refine Post.keep fun _ _ => ?_
        | with_reducible exact Post.pure h
    exact hP out ok'
  · -- `.platformAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hP : Post NoUInt32DecEqCell (ResidentPlatform.internalizeAvailable m false) := by
      unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | exact h
        | (refine ⟨noExtImport_of_decl_filter h.1 _, fun g hg => ?_⟩
           rcases Array.mem_push.mp hg with hOld | rfl
           · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
             refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (h.2 f hf)
             split
             · exact isSimple_ne_uint32DecEq _
             · exact hNe
           · exact safeFn_of_bool (by decide +kernel))
    exact hP out ok'
  · -- `.usizeAvailable`
    unfold applyStep at ok; dsimp only at ok
    have ok' := transform_ok ok
    have hRwsCalls := rws_calls_of_bool (rws := ResidentUSize.callSiteRewrites) (by decide +kernel)
    have hP : Post NoUInt32DecEqCell (ResidentUSize.internalizeAvailable m false) := by
      unfold ResidentUSize.internalizeAvailable
      simp only [Bool.false_eq_true, ite_false]
      repeat' first
        | with_reducible refine Post.ite (fun _ => ?_) (fun _ => ?_)
        | with_reducible exact Post.throwBind
        | refine Post.bind (fun fns : Array FwFunction => ∀ f ∈ fns, SafeUInt32DecEqFn f)
            (fun fns hRw => callSiteRewriteModule_preserves_safe
              (fun r hr => hRwsCalls r (Array.mem_filter.mp hr).1) h.2 (mapError_ok hRw))
            (fun fns hFns => Post.pure (by
              refine ⟨noExtImport_of_any_filter h.1 _, fun g hg => ?_⟩
              rcases Array.mem_append.mp hg with hOld | hNew
              · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hOld
                refine safeFn_of_mapCalls_general (fun nm hNe => ?_) (fun _ _ hC => by cases hC) (hFns f hf)
                split
                · exact isSimple_ne_uint32DecEq _
                · exact hNe
              · exact safeFn_of_all_bool (by decide +kernel) (Array.mem_filter.mp hNew).1))
        | with_reducible refine Post.keep fun _ _ => ?_
    exact hP out ok'

/-! ### `UInt32DecEqNames` (`PlanInvariant`) and `uint32DecEqInstalled` (`HelperInstalled`) -/

private def fullPolicySteps : List ResidentLinker.Step :=
  ResidentLinker.commonSteps.toList ++ ResidentLinker.closedApplicationFamilySteps.toList

private def stepOrder : ResidentLinker.Step → Nat
  | .getTag => 0
  | .isShared => 1
  | .getObjTagNatAvailable => 2
  | .readProjections => 3
  | .allocator => 4
  | .closureProjections => 5
  | .closureMatches => 6
  | .constructors => 7
  | .immediateNaturals => 8
  | .partialApplications => 9
  | .setters => 10
  | .increments => 11
  | .releases => 12
  | .tagSetters => 13
  | .cacheSets => 14
  | .scalarBoxesAvailable => 15
  | .numericAvailable => 16
  | .bigNumeric => 17
  | .natArithmeticAvailable => 18
  | .fixedWidthAvailable => 19
  | .floatAvailable => 20
  | .arraysTrustedAvailable => 21
  | .byteArraysTrustedAvailable => 22
  | .natModAvailable => 23
  | .natShiftAvailable => 24
  | .platformAvailable => 25
  | .usizeAvailable => 26
  | .stringOperationsAvailable => 27
  | .hashAvailable => 28
  | .nameAvailable => 29
  | .stringLiterals => 30
  | .fallbacksAvailable => 31
  | .directSelfTailCallsAvailable => 32
  | _ => 100

private theorem fullPolicySteps_order_strict :
    fullPolicySteps.map stepOrder = List.range 33 := rfl

private theorem sublist_order_lt {s t : ResidentLinker.Step} {ss : List ResidentLinker.Step}
    (hSub : (s :: ss).Sublist fullPolicySteps) (hIn : t ∈ ss) :
    stepOrder s < stepOrder t := by
  have hMap : (stepOrder s :: ss.map stepOrder).Sublist (List.range 33) := by
    rw [← fullPolicySteps_order_strict]
    exact hSub.map stepOrder
  have hInM : stepOrder t ∈ ss.map stepOrder := List.mem_map.mpr ⟨t, hIn, rfl⟩
  have hAux : ∀ {l : List Nat} {x y : Nat} {ys : List Nat},
      l.Pairwise (· < ·) → (x :: ys).Sublist l → y ∈ ys → x < y := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hs; cases hs
    | cons a as ih =>
      intro x y ys hPw hs hy
      obtain ⟨hLt, hPwAs⟩ := List.pairwise_cons.mp hPw
      cases hs with
      | cons _ hs' => exact ih hPwAs hs' hy
      | cons_cons _ hs' => exact hLt y (hs'.subset hy)
  exact hAux (List.pairwise_lt_range) hMap hInM

private theorem preScalarBoxStep_of_order_lt {s : ResidentLinker.Step}
    (hIn : s ∈ fullPolicySteps) (hLt : stepOrder s < 15) : PreScalarBoxStep s := by
  change s ∈ ([.getTag, .isShared, .getObjTagNatAvailable, .readProjections, .allocator,
      .closureProjections, .closureMatches, .constructors, .immediateNaturals,
      .partialApplications, .setters, .increments, .releases, .tagSetters,
      .cacheSets, .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
      .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
      .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
      .natShiftAvailable, .platformAvailable, .usizeAvailable,
      .stringOperationsAvailable, .hashAvailable, .nameAvailable,
      .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] :
      List ResidentLinker.Step) at hIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
  rcases hIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (simp [PreScalarBoxStep]; done) | (dsimp only [stepOrder] at hLt; omega)

private theorem beforeString_cases_of_order_lt {s : ResidentLinker.Step}
    (hIn : s ∈ fullPolicySteps) (hLt : stepOrder s < 27) :
    PreScalarBoxStep s ∨ s = .scalarBoxesAvailable ∨ BetweenScalarAndString s := by
  change s ∈ ([.getTag, .isShared, .getObjTagNatAvailable, .readProjections, .allocator,
      .closureProjections, .closureMatches, .constructors, .immediateNaturals,
      .partialApplications, .setters, .increments, .releases, .tagSetters,
      .cacheSets, .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
      .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
      .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
      .natShiftAvailable, .platformAvailable, .usizeAvailable,
      .stringOperationsAvailable, .hashAvailable, .nameAvailable,
      .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] :
      List ResidentLinker.Step) at hIn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
  rcases hIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (left; simp [PreScalarBoxStep]; done)
    | (right; left; rfl)
    | (right; right; simp [BetweenScalarAndString]; done)
    | (dsimp only [stepOrder] at hLt; omega)

private theorem preScalarBoxStep_of_sublist_mem {s : ResidentLinker.Step}
    {ss : List ResidentLinker.Step}
    (hSub : (s :: ss).Sublist fullPolicySteps)
    (hIn : ResidentLinker.Step.scalarBoxesAvailable ∈ ss) :
    PreScalarBoxStep s :=
  preScalarBoxStep_of_order_lt (hSub.subset (List.mem_cons_self ..))
    (sublist_order_lt hSub hIn)

private theorem no_scalarBox_after_tail {s : ResidentLinker.Step} {ss : List ResidentLinker.Step}
    (hSub : (s :: ss).Sublist fullPolicySteps) (hTail : isTailCallStep s = true) :
    ∀ t ∈ ss, False := by
  intro t ht
  have hLt := sublist_order_lt hSub ht
  have hIn := hSub.subset (List.mem_cons_self ..)
  have hInT := hSub.subset (List.mem_cons_of_mem _ ht)
  have hLeT : stepOrder t < 33 := by
    have hM : stepOrder t ∈ List.range 33 := by
      rw [← fullPolicySteps_order_strict]; exact List.mem_map.mpr ⟨t, hInT, rfl⟩
    exact List.mem_range.mp hM
  have hS32 : stepOrder s = 32 := by
    change s ∈ ([.getTag, .isShared, .getObjTagNatAvailable, .readProjections, .allocator,
        .closureProjections, .closureMatches, .constructors, .immediateNaturals,
        .partialApplications, .setters, .increments, .releases, .tagSetters,
        .cacheSets, .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
        .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
        .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
        .natShiftAvailable, .platformAvailable, .usizeAvailable,
        .stringOperationsAvailable, .hashAvailable, .nameAvailable,
        .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] :
        List ResidentLinker.Step) at hIn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
    rcases hIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | (simp [isTailCallStep] at hTail)
  omega

private theorem probeModule_preserves_noCell {m : FwModule} (h : NoUInt32DecEqCell m) :
    NoUInt32DecEqCell (probeModule m) := by
  refine ⟨h.1, fun g hg => ?_⟩
  rcases Array.mem_push.mp hg with hSkel | rfl
  · obtain ⟨f, _, rfl⟩ := Array.mem_map.mp hSkel
    exact .inr (by simp [Calls])
  · right
    have hWalk : ∀ (xs : List (CallTarget × Nat)),
        (∀ p ∈ xs, p.1 ≠ .declaration ``UInt32.decEq) →
        Calls (· ≠ ``UInt32.decEq)
          (xs.map fun (t, i) => Instruction.block (rewriteProbeLabel i) [.call t]) (fun _ => True) := by
      intro xs
      induction xs with
      | nil => intro _; simp [Calls]
      | cons p ps ih =>
        intro hNe
        simp only [List.map_cons, Calls, CallsOne, and_true]
        refine ⟨?_, ih fun q hq => hNe q (List.mem_cons_of_mem _ hq)⟩
        cases hT : p.1 with
        | runtime _ => simp [CallsOne]
        | declaration nm =>
          simp only [CallsOne]
          intro hEq
          exact hNe p (List.mem_cons_self ..) (by rw [hT, hEq])
    refine hWalk _ fun p hp => ?_
    have hMem : p.1 ∈ (planTargets m).toList := by
      have : ∀ {α : Type} (l : List α) (k : Nat) (q : α × Nat),
          q ∈ l.zipIdx k → q.1 ∈ l := by
        intro α l
        induction l with
        | nil => intro _ _ hq; simp at hq
        | cons a as iha =>
          intro k q hq
          simp only [List.zipIdx_cons, List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (iha (k + 1) q hq')
      exact this _ 0 p hp
    intro hEq
    rw [hEq] at hMem
    have hArr : CallTarget.declaration ``UInt32.decEq ∈ planTargets m :=
      Array.mem_toList_iff.mp hMem
    unfold planTargets at hArr
    rcases Array.mem_append.mp hArr with hRun | hDecl
    · obtain ⟨_, _, hc⟩ := Array.mem_map.mp hRun; cases hc
    · obtain ⟨nm, hFilt, hDecEq⟩ := Array.mem_map.mp hDecl
      injection hDecEq with hNm; subst hNm
      have hFM := (Array.mem_filter.mp hFilt).1
      obtain ⟨imp, hImp, hDeclOpt⟩ := Array.mem_filterMap.mp hFM
      have hTrue : m.imports.any (·.declaration? == some ``UInt32.decEq) = true :=
        Array.any_eq_true'.mpr ⟨imp, hImp, by simp [hDeclOpt]⟩
      have hFalse := h.1
      rw [hTrue] at hFalse
      exact Bool.false_ne_true hFalse.symm

private theorem rewriteInstructionsBatch_preserves_hasNonBlockNonCall (plan : RewritePlan) :
    ∀ (ins : List Ins), HasNonBlockNonCall ins →
      HasNonBlockNonCall (rewriteInstructionsBatch plan ins) := by
  intro ins ⟨k, hk, htc⟩
  induction ins with
  | nil => cases hk
  | cons hd tl ih =>
    rw [rewriteInstructionsBatch, List.flatMap_cons]
    rcases List.mem_cons.mp hk with rfl | htl
    · cases k with
      | ret => exact ⟨.ret, by simp [rewriteInstructionBatch], trivial⟩
      | unreachable => exact ⟨.unreachable, by simp [rewriteInstructionBatch], trivial⟩
      | br l => exact ⟨.br l, by simp [rewriteInstructionBatch], trivial⟩
      | localSet v => exact ⟨.localSet v, by simp [rewriteInstructionBatch], trivial⟩
      | loop l b =>
        exact ⟨.loop l (rewriteInstructionsBatch plan b), by simp [rewriteInstructionBatch], trivial⟩
      | ifElse a b =>
        exact ⟨.ifElse (rewriteInstructionsBatch plan a) (rewriteInstructionsBatch plan b),
          by simp [rewriteInstructionBatch], trivial⟩
      | _ => exact htc.elim
    · obtain ⟨x, hx, hxb⟩ := ih htl
      rw [rewriteInstructionsBatch] at hx
      exact ⟨x, List.mem_append_right _ hx, hxb⟩

mutual
private theorem rewriteInstructionsBatch_preserves_calls (plan : RewritePlan)
    (hPlan : ∀ t, t ≠ .declaration ``UInt32.decEq →
      Calls (· ≠ ``UInt32.decEq) (FirTalos.Linker.planCode plan t) (fun _ => True)) :
    ∀ (ins : List Ins), Calls (· ≠ ``UInt32.decEq) ins (fun _ => True) →
      Calls (· ≠ ``UInt32.decEq) (rewriteInstructionsBatch plan ins) (fun _ => True)
  | [], _ => by simp [rewriteInstructionsBatch, Calls]
  | i :: is, hc => by
    rw [Calls] at hc
    rw [rewriteInstructionsBatch, List.flatMap_cons, calls_append_iff, ← rewriteInstructionsBatch]
    exact ⟨rewriteInstructionBatchOne_preserves_calls plan hPlan i hc.1,
      rewriteInstructionsBatch_preserves_calls plan hPlan is hc.2⟩
termination_by ins => sizeOf ins

private theorem rewriteInstructionBatchOne_preserves_calls (plan : RewritePlan)
    (hPlan : ∀ t, t ≠ .declaration ``UInt32.decEq →
      Calls (· ≠ ``UInt32.decEq) (FirTalos.Linker.planCode plan t) (fun _ => True)) :
    ∀ (i : Ins), CallsOne (· ≠ ``UInt32.decEq) i (fun _ => True) →
      Calls (· ≠ ``UInt32.decEq) (rewriteInstructionBatch plan i) (fun _ => True)
  | i, hc => by
    cases i with
    | call t =>
      have hNe : t ≠ .declaration ``UInt32.decEq := by
        cases t with
        | runtime _ => intro h; cases h
        | declaration n => rw [CallsOne] at hc; intro h; exact hc (CallTarget.declaration.inj h)
      exact hPlan t hNe
    | block l b =>
      rw [CallsOne] at hc
      simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
      exact rewriteInstructionsBatch_preserves_calls plan hPlan b hc
    | loop l b =>
      rw [CallsOne] at hc
      simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
      exact rewriteInstructionsBatch_preserves_calls plan hPlan b hc
    | ifElse a b =>
      rw [CallsOne] at hc
      simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
      exact ⟨rewriteInstructionsBatch_preserves_calls plan hPlan a hc.1,
        rewriteInstructionsBatch_preserves_calls plan hPlan b hc.2⟩
    | _ => simp [rewriteInstructionBatch, Calls, CallsOne]
termination_by i => sizeOf i
end

mutual
private theorem rewriteInstructionsBatch_calls_all (plan : RewritePlan)
    (hPlan : ∀ t, Calls (· ≠ ``UInt32.decEq) (FirTalos.Linker.planCode plan t) (fun _ => True)) :
    ∀ (ins : List Ins),
      Calls (· ≠ ``UInt32.decEq) (rewriteInstructionsBatch plan ins) (fun _ => True)
  | [] => by simp [rewriteInstructionsBatch, Calls]
  | i :: is => by
    rw [rewriteInstructionsBatch, List.flatMap_cons, calls_append_iff, ← rewriteInstructionsBatch]
    exact ⟨rewriteInstructionBatchOne_calls_all plan hPlan i,
      rewriteInstructionsBatch_calls_all plan hPlan is⟩
termination_by ins => sizeOf ins

private theorem rewriteInstructionBatchOne_calls_all (plan : RewritePlan)
    (hPlan : ∀ t, Calls (· ≠ ``UInt32.decEq) (FirTalos.Linker.planCode plan t) (fun _ => True)) :
    ∀ (i : Ins),
      Calls (· ≠ ``UInt32.decEq) (rewriteInstructionBatch plan i) (fun _ => True)
  | .call t => hPlan t
  | .block l b => by
      simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
      exact rewriteInstructionsBatch_calls_all plan hPlan b
  | .loop l b => by
      simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
      exact rewriteInstructionsBatch_calls_all plan hPlan b
  | .ifElse a b => by
      simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
      exact ⟨rewriteInstructionsBatch_calls_all plan hPlan a,
        rewriteInstructionsBatch_calls_all plan hPlan b⟩
  | i => by
      cases i <;> first
        | exact hPlan _
        | (simp only [rewriteInstructionBatch, Calls, CallsOne, and_true];
           exact rewriteInstructionsBatch_calls_all plan hPlan _)
        | (simp only [rewriteInstructionBatch, Calls, CallsOne, and_true];
           exact ⟨rewriteInstructionsBatch_calls_all plan hPlan _,
             rewriteInstructionsBatch_calls_all plan hPlan _⟩)
        | simp only [rewriteInstructionBatch, Calls, CallsOne, and_true]
termination_by i => sizeOf i
end

private theorem probeModule_preserves_import {m : FwModule}
    (h : HasExtImport ``UInt32.decEq m) :
    HasExtImport ``UInt32.decEq (probeModule m) := h

private theorem applySteps_preserves_import {steps : List ResidentLinker.Step}
    (hPre : ∀ s ∈ steps, PreScalarBoxStep s) {m out : FwModule}
    (h : HasExtImport ``UInt32.decEq m) (ok : applySteps false steps m = .ok out) :
    HasExtImport ``UInt32.decEq out := by
  induction steps generalizing m with
  | nil => rw [applySteps] at ok; cases ok; exact h
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨mid, h1, h2⟩ := bind_ok ok
    exact ih (fun t ht => hPre t (List.mem_cons_of_mem _ ht))
      (preScalarBoxStep_keeps_import (hPre s (List.mem_cons_self ..)) h h1) h2

private theorem applySteps_preserves_noCell {steps : List ResidentLinker.Step}
    (hStep : ∀ s ∈ steps, PreScalarBoxStep s ∨ s = .scalarBoxesAvailable ∨ BetweenScalarAndString s)
    {m out : FwModule}
    (h : NoUInt32DecEqCell m) (ok : applySteps false steps m = .ok out) :
    NoUInt32DecEqCell out := by
  induction steps generalizing m with
  | nil => rw [applySteps] at ok; cases ok; exact h
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨mid, h1, h2⟩ := bind_ok ok
    have hMid : NoUInt32DecEqCell mid := by
      rcases hStep s (List.mem_cons_self ..) with hPre | rfl | hBet
      · exact preScalarBoxStep_preserves_noCell hPre h h1
      · exact scalarBoxesAvailable_produces_noCell h1
      · exact betweenScalarAndString_preserves_noCell hBet h h1
    exact ih (fun t ht => hStep t (List.mem_cons_of_mem _ ht)) hMid h2

private theorem applySteps_produces_noCell_of_scalarBox {steps : List ResidentLinker.Step}
    (hStep : ∀ s ∈ steps, PreScalarBoxStep s ∨ s = .scalarBoxesAvailable ∨ BetweenScalarAndString s)
    (hHasBox : ResidentLinker.Step.scalarBoxesAvailable ∈ steps)
    {m out : FwModule} (ok : applySteps false steps m = .ok out) :
    NoUInt32DecEqCell out := by
  induction steps generalizing m with
  | nil => cases hHasBox
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨mid, h1, h2⟩ := bind_ok ok
    rcases List.mem_cons.mp hHasBox with rfl | hInTail
    · exact applySteps_preserves_noCell (fun t ht => hStep t (List.mem_cons_of_mem _ ht))
        (scalarBoxesAvailable_produces_noCell h1) h2
    · exact ih (fun t ht => hStep t (List.mem_cons_of_mem _ ht)) hInTail h2

private theorem applyPersistentPlan_preserves_import {xs : Array ResidentLinker.Step}
    (hPre : ∀ s ∈ xs.toList, PreScalarBoxStep s) {m out : FwModule}
    (h : HasExtImport ``UInt32.decEq m) (ok : applyPersistentPlan xs m = .ok out) :
    HasExtImport ``UInt32.decEq out := by
  unfold applyPersistentPlan at ok
  split at ok
  · cases ok; exact h
  · extract_lets exts targets probe skeletons prefixSize empty sites k₁ at ok
    split at ok
    · cases ok
    · simp only [k₁] at ok
      obtain ⟨p, hp, ok⟩ := bind_ok ok
      have hp' : applySteps false xs.toList (probeModule m) = .ok p := hp
      have hP : HasExtImport ``UInt32.decEq p :=
        applySteps_preserves_import hPre (probeModule_preserves_import h) hp'
      refine (show Post (HasExtImport ``UInt32.decEq) _ from ?_) out ok
      post
      exact hasExtImport_of_runtime_filter hP _

private theorem applyPersistentPlan_probe_planCalls {xs : Array ResidentLinker.Step}
    (hLight : ∀ s ∈ xs.toList, isTailCallStep s = false)
    {m out p : FwModule} {plan : RewritePlan}
    (r : PlanResult xs m out p plan) (hP : NoUInt32DecEqCell p) :
    ∀ t, t ≠ .declaration ``UInt32.decEq →
      Calls (· ≠ ``UInt32.decEq) (FirTalos.Linker.planCode plan t) (fun _ => True) := by
  intro t hNe
  rcases r.code t with hId | ⟨i, l, _, hBodyAt⟩
  · rw [hId]
    cases t with
    | runtime _ => simp [Calls, CallsOne]
    | declaration nm =>
      simp only [Calls, CallsOne, and_true]
      intro hEq; exact hNe (congrArg CallTarget.declaration hEq)
  · have hLt : m.functions.size < p.functions.size := by have := r.size; omega
    have hProbeMem : p.functions[m.functions.size]! ∈ p.functions := by
      simp [hLt]
    have hProbeSafe := hP.2 _ hProbeMem
    have hCellsProbe : Cells (p.functions[m.functions.size]!) := by
      have hStepTr := steps_track (W := fun _ => False) xs.toList
        (fun s hs => ⟨hLight s hs, fun _ x => x.elim⟩) (probeModule m) p r.steps
      have hAt0 : (probeModule m).functions[m.functions.size]? = some {
          name := rewriteProbeName, params := #[], results := #[], locals := #[]
          body := (planTargets m).toList.zipIdx.map fun (t, i) =>
            Instruction.block (rewriteProbeLabel i) [.call t] } := by
        unfold probeModule
        simpa [Array.size_map] using Array.getElem?_push_size (xs := m.functions.map _)
      obtain ⟨g, hAtG, hLink⟩ := hStepTr m.functions.size _ hAt0
      have hCells0 : Cells {
          name := rewriteProbeName, params := #[], results := #[], locals := #[]
          body := (planTargets m).toList.zipIdx.map fun (t, i) =>
            Instruction.block (rewriteProbeLabel i) [.call t] } :=
        ⟨by show rewriteProbeName ≠ _; decide +kernel, fun ins hins => by
          obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hins
          exact ⟨_, _, rfl⟩⟩
      have hEqG : p.functions[m.functions.size]! = g := by
        rw [Array.getElem!_eq_getD, Array.getD, dite_eq_left hLt]
        have h1 : p.functions[m.functions.size]? = some p.functions[m.functions.size] :=
          Array.getElem?_eq_getElem hLt
        exact Option.some.inj (h1.symm.trans hAtG)
      rw [hEqG]
      exact (hLink.cells hCells0).cells
    rcases hProbeSafe with ⟨ins, hins, htc⟩ | hCalls
    · obtain ⟨l', b', rfl⟩ := hCellsProbe.blocks ins hins
      exact htc.elim
    · have hMemB : Instruction.block l (FirTalos.Linker.planCode plan t) ∈
          (p.functions[m.functions.size]!).body := List.mem_of_getElem? hBodyAt
      have hWalk : ∀ (ys : List Ins), Calls (· ≠ ``UInt32.decEq) ys (fun _ => True) →
          ∀ y ∈ ys, CallsOne (· ≠ ``UInt32.decEq) y (fun _ => True) := by
        intro ys
        induction ys with
        | nil => intro _ _ hm; cases hm
        | cons hd tl ih =>
          intro hc y hm
          rw [Calls] at hc
          rcases List.mem_cons.mp hm with rfl | htl
          · exact hc.1
          · exact ih hc.2 y htl
      have hOne := hWalk _ hCalls _ hMemB
      rw [CallsOne] at hOne
      exact hOne

private theorem applyPersistentPlan_preserves_noCell {xs : Array ResidentLinker.Step}
    (hStep : ∀ s ∈ xs.toList, PreScalarBoxStep s ∨ s = .scalarBoxesAvailable ∨ BetweenScalarAndString s)
    (hLight : ∀ s ∈ xs.toList, isTailCallStep s = false)
    {m out : FwModule} (h : NoUInt32DecEqCell m) (ok : applyPersistentPlan xs m = .ok out) :
    NoUInt32DecEqCell out := by
  rcases persistentPlan xs m out ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
  · exact h
  · have hP : NoUInt32DecEqCell p :=
      applySteps_preserves_noCell hStep (probeModule_preserves_noCell h) r.steps
    have hImpOut : out.imports.any (·.declaration? == some ``UInt32.decEq) = false := by
      unfold applyPersistentPlan at ok
      split at ok
      · cases ok; exact h.1
      · extract_lets exts targets probe skeletons prefixSize empty sites k₁ at ok
        split at ok
        · cases ok
        · simp only [k₁] at ok
          obtain ⟨p', hp', ok⟩ := bind_ok ok
          have hP' : NoUInt32DecEqCell p' :=
            applySteps_preserves_noCell hStep (probeModule_preserves_noCell h) hp'
          refine (show Post (fun o : FwModule =>
              o.imports.any (·.declaration? == some ``UInt32.decEq) = false) _ from ?_) out ok
          post
          exact noExtImport_of_runtime_filter hP'.1 _
    have hPlanCalls := applyPersistentPlan_probe_planCalls hLight r hP
    obtain ⟨fs, hMapM, hSplit⟩ := r.functions
    refine ⟨hImpOut, fun g hg => ?_⟩
    rw [hSplit] at hg
    rcases Array.mem_append.mp hg with hFs | hExt
    · have hFsSafe : ∀ f ∈ fs, SafeUInt32DecEqFn f := by
        refine arrayMapM_forall (fun f hf g' hg' => ?_) hMapM
        unfold rewriteFunctionBatch at hg'
        obtain ⟨f1, hRes, hg'⟩ := bind_ok hg'
        have hBodyEq : f1.body = f.body := by
          have hP' : Post (fun g0 : FwFunction => g0.body =
              (ResidentCallSite.refineFunctionLocals (RewritePlan.callSiteRewrites plan) f).body)
              (ResidentCallSite.reserveLocals (RewritePlan.callSiteRewrites plan)
                (ResidentCallSite.refineFunctionLocals (RewritePlan.callSiteRewrites plan) f)) := by
            unfold ResidentCallSite.reserveLocals; post
          exact (hP' f1 (mapError_ok hRes)).trans
            ((FirTalos.Linker.refineLocals_keeps _ f).body.trans (FirTalos.Linker.subst_keep _))
        have hSafe1 : SafeUInt32DecEqFn f1 := by
          rcases h.2 f hf with hNB | hC
          · exact .inl (hBodyEq ▸ hNB)
          · exact .inr (hBodyEq ▸ hC)
        split at hg'
        · cases hg'; exact hSafe1
        · cases hg'
          rcases h.2 f hf with hNB | hCalls
          · exact .inl (rewriteInstructionsBatch_preserves_hasNonBlockNonCall plan f1.body (hBodyEq ▸ hNB))
          · exact .inr (rewriteInstructionsBatch_preserves_calls plan hPlanCalls f1.body (hBodyEq ▸ hCalls))
      exact hFsSafe g hFs
    · obtain ⟨i, hi, rfl⟩ := Array.mem_extract_iff_getElem.mp hExt
      exact hP.2 _ (Array.getElem_mem _)

private theorem applyPersistentPlan_produces_noCell_of_scalarBox {xs : Array ResidentLinker.Step}
    (hStep : ∀ s ∈ xs.toList, PreScalarBoxStep s ∨ s = .scalarBoxesAvailable ∨ BetweenScalarAndString s)
    (hLight : ∀ s ∈ xs.toList, isTailCallStep s = false)
    (hHasBox : ResidentLinker.Step.scalarBoxesAvailable ∈ xs.toList)
    {m out : FwModule} (h : HasExtImport ``UInt32.decEq m)
    (hNoDef : ∀ f ∈ m.functions, f.name ≠ ``UInt32.decEq)
    (ok : applyPersistentPlan xs m = .ok out) :
    NoUInt32DecEqCell out := by
  unfold applyPersistentPlan at ok
  split at ok
  · rename_i hEmp
    rw [Array.isEmpty_iff.mp hEmp] at hHasBox; cases hHasBox
  · extract_lets exts targets probe skeletons prefixSize empty sites k₁ at ok
    split at ok
    · cases ok
    · simp only [k₁] at ok
      obtain ⟨p, hp, ok⟩ := bind_ok ok
      have sk : skeletons.size = m.functions.size := by simp [skeletons]
      split at ok
      case isFalse => cases ok
      next large =>
      obtain ⟨_, _, ok⟩ := bind_ok ok
      split at ok
      case isFalse => cases ok
      next shape =>
      obtain ⟨table, hLoop, ok⟩ := bind_ok ok
      obtain ⟨_, _, ok⟩ := bind_ok ok
      obtain ⟨fs, hMapM, ok⟩ := bind_ok ok
      cases ok
      have hP : NoUInt32DecEqCell p :=
        applySteps_produces_noCell_of_scalarBox hStep hHasBox hp
      have hImpOut : ((Fir.Wasm.collectRuntimeOps (fs ++ p.functions.extract prefixSize)).mapIdx
          Fir.Wasm.runtimeImport ++ p.imports.filter (·.operation?.isNone)).any
          (·.declaration? == some ``UInt32.decEq) = false :=
        noExtImport_of_runtime_filter hP.1 _
      have hLt : skeletons.size < p.functions.size := by simp only [prefixSize] at large; omega
      have hProbeMem : p.functions[skeletons.size]! ∈ p.functions := by
        simp [hLt]
      have hCellsProbe : Cells (p.functions[skeletons.size]!) := by
        have hStepTr := steps_track (W := fun _ => False) xs.toList
          (fun s hs => ⟨hLight s hs, fun _ x => x.elim⟩) (probeModule m) p hp
        have hAt0 : (probeModule m).functions[skeletons.size]? = some {
            name := rewriteProbeName, params := #[], results := #[], locals := #[]
            body := (planTargets m).toList.zipIdx.map fun (t, i) =>
              Instruction.block (rewriteProbeLabel i) [.call t] } := by
          unfold probeModule
          simpa [sk, Array.size_map] using Array.getElem?_push_size (xs := m.functions.map _)
        obtain ⟨g, hAtG, hLink⟩ := hStepTr skeletons.size _ hAt0
        have hCells0 : Cells {
            name := rewriteProbeName, params := #[], results := #[], locals := #[]
            body := (planTargets m).toList.zipIdx.map fun (t, i) =>
              Instruction.block (rewriteProbeLabel i) [.call t] } :=
          ⟨by show rewriteProbeName ≠ _; decide +kernel, fun ins hins => by
            obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hins
            exact ⟨_, _, rfl⟩⟩
        have hEqG : p.functions[skeletons.size]! = g := by
          rw [Array.getElem!_eq_getD, Array.getD, dite_eq_left hLt]
          have h1 : p.functions[skeletons.size]? = some p.functions[skeletons.size] :=
            Array.getElem?_eq_getElem hLt
          exact Option.some.inj (h1.symm.trans hAtG)
        rw [hEqG]
        exact (hLink.cells hCells0).cells
      have hProbeCalls : Calls (· ≠ ``UInt32.decEq) (p.functions[skeletons.size]!).body (fun _ => True) := by
        rcases hP.2 _ hProbeMem with ⟨ins, hins, htc⟩ | hCalls
        · obtain ⟨l', b', rfl⟩ := hCellsProbe.blocks ins hins
          exact htc.elim
        · exact hCalls
      have hWalkProbe : ∀ {l : FVarId} {body : List Ins},
          Fir.Wasm.Instruction.block l body ∈ (p.functions[skeletons.size]!).body →
          Calls (· ≠ ``UInt32.decEq) body (fun _ => True) := by
        intro l body hMem
        have hWalk : ∀ (ys : List Ins), Calls (· ≠ ``UInt32.decEq) ys (fun _ => True) →
            ∀ y ∈ ys, CallsOne (· ≠ ``UInt32.decEq) y (fun _ => True) := by
          intro ys
          induction ys with
          | nil => intro _ _ hm; cases hm
          | cons hd tl ih =>
            intro hc y hm
            rw [Calls] at hc
            rcases List.mem_cons.mp hm with rfl | htl
            · exact hc.1
            · exact ih hc.2 y htl
        have hOne := hWalk _ hProbeCalls _ hMem
        rw [CallsOne] at hOne
        exact hOne
      have hLenEq : (p.functions[skeletons.size]!).body.length = targets.size := by
        simp only [Bool.and_eq_true] at shape
        exact beq_iff_eq.mp shape.2
      obtain ⟨imp, hImpMem, hImpKey⟩ := h
      have hInTargets : CallTarget.declaration ``UInt32.decEq ∈ targets := by
        change CallTarget.declaration ``UInt32.decEq ∈ planTargets m
        unfold planTargets
        refine Array.mem_append_right _ ?_
        refine Array.mem_map.mpr ⟨``UInt32.decEq, ?_, rfl⟩
        refine Array.mem_filter.mpr ⟨?_, ?_⟩
        · exact Array.mem_filterMap.mpr ⟨imp, hImpMem, by simp [Fir.Wasm.Import.declaration?, hImpKey]⟩
        · rw [Bool.not_eq_true', Array.any_eq_false']
          intro f hf hEq; exact hNoDef f hf (beq_iff_eq.mp hEq)
      have hTableInv :
          (∀ t body, table.get? t = some body → Calls (· ≠ ``UInt32.decEq) body (fun _ => True)) ∧
          (∃ body, table.get? (.declaration ``UInt32.decEq) = some body) := by
        rw [← Array.forIn_toList] at hLoop
        have hInv := FirTalos.Linker.forIn_inv
          (Inv := fun (acc : Std.HashMap CallTarget (List Ins)) =>
            ∀ t body, acc.get? t = some body → Calls (· ≠ ``UInt32.decEq) body (fun _ => True))
          _ _ empty table (fun ⟨⟨t, ins⟩, idx⟩ hMem acc r hStep1 hAcc => by
            have hAt := Array.mem_zipIdx_iff_getElem?.mp (Array.mem_toList_iff.mp hMem)
            have hZip := Array.getElem?_zip_eq_some.mp hAt
            have hInsMem : ins ∈ (p.functions[skeletons.size]!).body := by
              have hArrMem : ins ∈ (p.functions[skeletons.size]!).body.toArray :=
                Array.mem_of_getElem? hZip.2
              exact List.mem_toArray.mp hArrMem
            dsimp only at hStep1
            cases ins with
            | block l body =>
              dsimp only at hStep1
              split at hStep1
              · have hBodyCalls := hWalkProbe hInsMem
                have hAccIns : ∀ t' b', (acc.insert t body).get? t' = some b' →
                    Calls (· ≠ ``UInt32.decEq) b' (fun _ => True) := by
                  intro t' b' hG
                  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG
                  split at hG
                  · injection hG with hEq; subst hEq; exact hBodyCalls
                  · rw [← Std.HashMap.get?_eq_getElem?] at hG; exact hAcc t' b' hG
                cases body with
                | nil =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hStep1
                  cases hStep1; exact ⟨_, rfl, hAccIns⟩
                | cons hd tl =>
                  cases hd with
                  | call callee =>
                    cases tl with
                    | nil =>
                      cases hEqC : (callee == t) with
                      | true =>
                        simp only [hEqC, ↓reduceIte] at hStep1
                        cases hStep1; exact ⟨_, rfl, hAcc⟩
                      | false =>
                        simp only [hEqC, Bool.false_eq_true, ↓reduceIte] at hStep1
                        cases hStep1; exact ⟨_, rfl, hAccIns⟩
                    | cons _ _ =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hStep1
                      cases hStep1; exact ⟨_, rfl, hAccIns⟩
                  | _ =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hStep1
                    cases hStep1; exact ⟨_, rfl, hAccIns⟩
              · cases hStep1
            | _ => cases hStep1) hLoop (fun _ _ hG => by simp [empty] at hG)
        have hEx : ∃ body, table.get? (.declaration ``UInt32.decEq) = some body := by
          have hVisit : ∀ {step : ((CallTarget × Ins) × Nat) → Std.HashMap CallTarget (List Ins) →
                Except Source.CompileError (ForInStep (Std.HashMap CallTarget (List Ins)))}
              (zs : List ((CallTarget × Ins) × Nat))
              (acc : Std.HashMap CallTarget (List Ins)),
              (∀ x ∈ zs, ∀ (s0 : Std.HashMap CallTarget (List Ins)) r,
                step x s0 = .ok r →
                ∃ s1, r = ForInStep.yield s1 ∧
                  ((∃ b, s0.get? (.declaration ``UInt32.decEq) = some b) ∨ x.1.1 = .declaration ``UInt32.decEq →
                    ∃ b, s1.get? (.declaration ``UInt32.decEq) = some b)) →
              forIn (m := Except Source.CompileError) zs acc step = .ok table →
              (∃ body, acc.get? (.declaration ``UInt32.decEq) = some body) ∨
                (∃ x ∈ zs, x.1.1 = .declaration ``UInt32.decEq) →
              ∃ body, table.get? (.declaration ``UInt32.decEq) = some body := by
            intro step zs
            induction zs with
            | nil => intro acc _ hOk hOr; cases hOk; exact hOr.elim id (fun ⟨_, hm, _⟩ => nomatch hm)
            | cons hd tl ih =>
              intro acc hStepAll hOk hOr
              rw [List.forIn_cons] at hOk
              obtain ⟨stepRes, h1, h2⟩ := bind_ok hOk
              obtain ⟨s1, rfl, hAdv⟩ := hStepAll hd (List.mem_cons_self ..) acc stepRes h1
              refine ih s1 (fun x hx => hStepAll x (List.mem_cons_of_mem _ hx)) h2 ?_
              rcases hOr with hOld | ⟨x, hx, hxEq⟩
              · exact .inl (hAdv (.inl hOld))
              · rcases List.mem_cons.mp hx with rfl | hxtl
                · exact .inl (hAdv (.inr hxEq))
                · exact .inr ⟨x, hxtl, hxEq⟩
          refine hVisit _ empty ?_ hLoop (.inr ?_)
          · rintro ⟨⟨t, ins⟩, idx⟩ hMem acc r h1
            have hAt := Array.mem_zipIdx_iff_getElem?.mp (Array.mem_toList_iff.mp hMem)
            have hZip := Array.getElem?_zip_eq_some.mp hAt
            have hInsMem : ins ∈ (p.functions[skeletons.size]!).body :=
              List.mem_toArray.mp (Array.mem_of_getElem? hZip.2)
            dsimp only at h1
            cases ins with
            | block l body =>
              dsimp only at h1
              split at h1
              · have hBodyCalls := hWalkProbe hInsMem
                have hInsOk : (∃ b, acc.get? (.declaration ``UInt32.decEq) = some b) ∨
                    t = .declaration ``UInt32.decEq →
                    ∃ b, (acc.insert t body).get? (.declaration ``UInt32.decEq) = some b := by
                  intro hOr
                  by_cases hTEq : t = .declaration ``UInt32.decEq
                  · subst hTEq; refine ⟨body, ?_⟩
                    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]; simp
                  · rcases hOr with ⟨b0, hb0⟩ | hEq
                    · refine ⟨b0, ?_⟩
                      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
                      simp [beq_iff_eq, hTEq, ← Std.HashMap.get?_eq_getElem?, hb0]
                    · exact absurd hEq hTEq
                cases body with
                | nil =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h1
                  cases h1; exact ⟨_, rfl, hInsOk⟩
                | cons hdB tlB =>
                  cases hdB with
                  | call callee =>
                    cases tlB with
                    | nil =>
                      cases hEqC : (callee == t) with
                      | true =>
                        simp only [hEqC, ↓reduceIte] at h1
                        cases h1
                        refine ⟨acc, rfl, fun hOr => hOr.elim id fun hTEq => ?_⟩
                        subst hTEq
                        have hCEq : callee = .declaration ``UInt32.decEq := beq_iff_eq.mp hEqC
                        subst hCEq
                        simp [Calls, CallsOne] at hBodyCalls
                      | false =>
                        simp only [hEqC, Bool.false_eq_true, ↓reduceIte] at h1
                        cases h1; exact ⟨_, rfl, hInsOk⟩
                    | cons _ _ =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at h1
                      cases h1; exact ⟨_, rfl, hInsOk⟩
                  | _ =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h1
                    cases h1; exact ⟨_, rfl, hInsOk⟩
              · exact (Post.throwBind (P := fun _ => False) r h1).elim
            | _ => exact (Post.throwBind (P := fun _ => False) r h1).elim
          · obtain ⟨i, hi, hAtI⟩ := Array.mem_iff_getElem.mp hInTargets
            have hiB : i < (p.functions[skeletons.size]!).body.toArray.size := by simpa [hLenEq] using hi
            refine ⟨((targets[i], (p.functions[skeletons.size]!).body.toArray[i]), i), ?_, hAtI⟩
            rw [Array.mem_toList_iff, Array.mem_zipIdx_iff_getElem?, Array.getElem?_zip_eq_some]
            exact ⟨Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hiB⟩
        exact ⟨hInv, hEx⟩
      have hPlanCallsAll : ∀ t, Calls (· ≠ ``UInt32.decEq)
          (FirTalos.Linker.planCode (RewritePlan.mk table sites) t)
          (fun _ => True) := by
        intro t
        unfold FirTalos.Linker.planCode rewriteInstructionBatch
        dsimp only
        cases hG : table.get? t with
        | some body =>
          have hEqD : table.getD t [.call t] = body := by
            rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hG]; rfl
          rw [hEqD]; exact hTableInv.1 t body hG
        | none =>
          have hEqD : table.getD t [.call t] = [.call t] := by
            rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hG]; rfl
          rw [hEqD]
          cases t with
          | runtime _ => simp [Calls, CallsOne]
          | declaration nm =>
            simp only [Calls, CallsOne, and_true]
            intro hEq; subst hEq
            obtain ⟨b0, hb0⟩ := hTableInv.2
            rw [hb0] at hG; cases hG
      refine ⟨hImpOut, fun g hg => ?_⟩
      rcases Array.mem_append.mp hg with hFs | hExt
      · have hFsSafe : ∀ f ∈ fs, SafeUInt32DecEqFn f := by
          refine arrayMapM_forall (fun f hf g' hg' => ?_) hMapM
          unfold rewriteFunctionBatch at hg'
          obtain ⟨f1, _, hg'⟩ := bind_ok hg'
          split at hg'
          · rename_i hEmpRws
            obtain ⟨b0, hb0⟩ := hTableInv.2
            have hFalse : table.isEmpty = false := by
              rw [Std.HashMap.isEmpty_eq_false_iff_exists_mem]
              exact ⟨.declaration ``UInt32.decEq,
                Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [← Std.HashMap.get?_eq_getElem?, hb0]; rfl)⟩
            rw [hFalse] at hEmpRws; cases hEmpRws
          · cases hg'
            exact .inr (rewriteInstructionsBatch_calls_all (RewritePlan.mk table sites) hPlanCallsAll f1.body)
        exact hFsSafe g hFs
      · obtain ⟨i, hi, rfl⟩ := Array.mem_extract_iff_getElem.mp hExt
        exact hP.2 _ (Array.getElem_mem _)

private theorem growth_preserves_noDef {a b : Array FwFunction}
    (hG : FirTalos.Binary.ExternalNames.Growth a b) (hNo : ∀ f ∈ a, f.name ≠ ``UInt32.decEq) :
    ∀ g ∈ b, g.name ≠ ``UInt32.decEq := by
  intro g hg hEq
  rcases hG g hg with ⟨f, hf, hNm⟩ | hFlat
  · exact hNo f hf (hNm.symm.trans hEq)
  · exact uint32DecEq_not_flat (hEq ▸ hFlat)

private theorem probeModule_preserves_noDef {m : FwModule}
    (hNo : ∀ f ∈ m.functions, f.name ≠ ``UInt32.decEq) :
    ∀ g ∈ (probeModule m).functions, g.name ≠ ``UInt32.decEq := by
  intro g hg
  rcases Array.mem_push.mp hg with hSkel | rfl
  · obtain ⟨f, hf, rfl⟩ := Array.mem_map.mp hSkel
    exact hNo f hf
  · show rewriteProbeName ≠ ``UInt32.decEq; decide +kernel

/-- `PlanInvariant` for `UInt32.decEq`: tracks that remaining steps are a sublist of
`fullPolicySteps` (all of which satisfy `ExternalNames.StepGrows`), that while
`.scalarBoxesAvailable` is pending either `UInt32.decEq` is in `m.imports` (with no
local definition named `UInt32.decEq`) or `NoUInt32DecEqCell m` holds, and that once
`.scalarBoxesAvailable` has passed while `.byteArraysTrustedAvailable` or
`.stringOperationsAvailable` is still pending, `NoUInt32DecEqCell m` holds unconditionally. -/
private def UInt32DecEqNames : StepInv := fun _ ss m =>
  ss.Sublist fullPolicySteps ∧
  (∀ s ∈ ss, FirTalos.Binary.ExternalNames.StepGrows s) ∧
  (ResidentLinker.Step.scalarBoxesAvailable ∈ ss →
    (HasExtImport ``UInt32.decEq m ∧ ∀ f ∈ m.functions, f.name ≠ ``UInt32.decEq) ∨
    NoUInt32DecEqCell m) ∧
  (ResidentLinker.Step.scalarBoxesAvailable ∉ ss →
    (ResidentLinker.Step.stringOperationsAvailable ∈ ss ∨
     ResidentLinker.Step.byteArraysTrustedAvailable ∈ ss) →
    NoUInt32DecEqCell m)

private theorem uint32DecEqNames_invariant (source : FwModule) :
    PlanInvariant (UInt32DecEqNames source) where
  probe {ss m} h := by
    refine ⟨h.1, h.2.1, fun hIn => ?_, fun hNotIn hSB => probeModule_preserves_noCell (h.2.2.2 hNotIn hSB)⟩
    rcases h.2.2.1 hIn with ⟨hImp, hNoDef⟩ | hNo
    · exact .inl ⟨hImp, probeModule_preserves_noDef hNoDef⟩
    · exact .inr (probeModule_preserves_noCell hNo)
  step {s ss m out} _ h ok := by
    refine ⟨List.Sublist.trans (List.sublist_cons_self s ss) h.1,
      fun t ht => h.2.1 t (List.mem_cons_of_mem s ht), fun hIn => ?_, fun hNotIn hSB => ?_⟩
    · have hPre : PreScalarBoxStep s := preScalarBoxStep_of_sublist_mem h.1 hIn
      rcases h.2.2.1 (List.mem_cons_of_mem s hIn) with ⟨hImp, hNoDef⟩ | hNo
      · exact .inl ⟨preScalarBoxStep_keeps_import hPre hImp ok,
          growth_preserves_noDef (h.2.1 s (List.mem_cons_self ..) m out ok) hNoDef⟩
      · exact .inr (preScalarBoxStep_preserves_noCell hPre hNo ok)
    · by_cases hBox : s = .scalarBoxesAvailable
      · subst hBox; exact scalarBoxesAvailable_produces_noCell ok
      · have hNotIn' : ResidentLinker.Step.scalarBoxesAvailable ∉ s :: ss := by
          intro hM; rcases List.mem_cons.mp hM with rfl | hT
          · exact hBox rfl
          · exact hNotIn hT
        have hSB' : ResidentLinker.Step.stringOperationsAvailable ∈ s :: ss ∨
            ResidentLinker.Step.byteArraysTrustedAvailable ∈ s :: ss :=
          hSB.imp (List.mem_cons_of_mem s) (List.mem_cons_of_mem s)
        have hNo := h.2.2.2 hNotIn' hSB'
        have hLt : stepOrder s < 27 := by
          rcases hSB with hStr | hBA
          · exact sublist_order_lt h.1 hStr
          · have h22 : stepOrder s < 22 := sublist_order_lt h.1 hBA
            omega
        rcases beforeString_cases_of_order_lt (h.1.subset (List.mem_cons_self ..)) hLt with hPre | rfl | hBet
        · exact preScalarBoxStep_preserves_noCell hPre hNo ok
        · exact absurd rfl hBox
        · exact betweenScalarAndString_preserves_noCell hBet hNo ok
  tails {s ss m} _ hTail h := by
    refine ⟨List.Sublist.trans (List.sublist_cons_self s ss) h.1,
      fun t ht => h.2.1 t (List.mem_cons_of_mem s ht),
      fun hIn => (no_scalarBox_after_tail h.1 hTail _ hIn).elim,
      fun _ hSB => by rcases hSB with hS | hB <;> exact (no_scalarBox_after_tail h.1 hTail _ (by assumption)).elim⟩
  plan {xs ss m out} hLight h ok := by
    refine ⟨List.Sublist.trans (List.sublist_append_right xs.toList ss) h.1,
      fun t ht => h.2.1 t (List.mem_append_right xs.toList ht), fun hIn => ?_, fun hNotIn hSB => ?_⟩
    · have hPre : ∀ s ∈ xs.toList, PreScalarBoxStep s := fun s hs => by
        obtain ⟨pre1, pre2, hEq⟩ := List.append_of_mem hs
        have hSub1 : (s :: ss).Sublist fullPolicySteps :=
          List.Sublist.trans (by
            rw [hEq, List.append_assoc, List.cons_append]
            exact List.Sublist.trans (List.sublist_append_right pre1 (s :: ss))
              (List.Sublist.append_left (List.Sublist.cons_cons s (List.sublist_append_right pre2 ss)) pre1)) h.1
        exact preScalarBoxStep_of_sublist_mem hSub1 hIn
      rcases h.2.2.1 (List.mem_append_right xs.toList hIn) with ⟨hImp, hNoDef⟩ | hNo
      · have hGr := batch (fun s hs => h.2.1 s (List.mem_append_left ss (Array.mem_toList_iff.mpr hs))) ok
        exact .inl ⟨applyPersistentPlan_preserves_import hPre hImp ok,
          growth_preserves_noDef hGr hNoDef⟩
      · exact .inr (applyPersistentPlan_preserves_noCell (fun s hs => .inl (hPre s hs))
          (fun s hs => hLight s (Array.mem_toList_iff.mp hs)) hNo ok)
    · have hStep : ∀ s ∈ xs.toList, PreScalarBoxStep s ∨ s = .scalarBoxesAvailable ∨ BetweenScalarAndString s := by
        intro s hs
        obtain ⟨pre1, pre2, hEq⟩ := List.append_of_mem hs
        have hSub1 : (s :: ss).Sublist fullPolicySteps :=
          List.Sublist.trans (by
            rw [hEq, List.append_assoc, List.cons_append]
            exact List.Sublist.trans (List.sublist_append_right pre1 (s :: ss))
              (List.Sublist.append_left (List.Sublist.cons_cons s (List.sublist_append_right pre2 ss)) pre1)) h.1
        have hLt : stepOrder s < 27 := by
          rcases hSB with hStr | hBA
          · exact sublist_order_lt hSub1 hStr
          · have h22 : stepOrder s < 22 := sublist_order_lt hSub1 hBA
            omega
        exact beforeString_cases_of_order_lt (hSub1.subset (List.mem_cons_self ..)) hLt
      by_cases hInXs : ResidentLinker.Step.scalarBoxesAvailable ∈ xs.toList
      · rcases h.2.2.1 (List.mem_append_left ss hInXs) with ⟨hImp, hNoDef⟩ | hNo
        · exact applyPersistentPlan_produces_noCell_of_scalarBox hStep
            (fun s hs => hLight s (Array.mem_toList_iff.mp hs)) hInXs hImp hNoDef ok
        · exact applyPersistentPlan_preserves_noCell hStep
            (fun s hs => hLight s (Array.mem_toList_iff.mp hs)) hNo ok
      · have hNotInAll : ResidentLinker.Step.scalarBoxesAvailable ∉ xs.toList ++ ss := by
          intro hM; rcases List.mem_append.mp hM with h1 | h2
          · exact hInXs h1
          · exact hNotIn h2
        have hSBAll : ResidentLinker.Step.stringOperationsAvailable ∈ xs.toList ++ ss ∨
            ResidentLinker.Step.byteArraysTrustedAvailable ∈ xs.toList ++ ss :=
          hSB.imp (List.mem_append_right xs.toList) (List.mem_append_right xs.toList)
        exact applyPersistentPlan_preserves_noCell hStep
          (fun s hs => hLight s (Array.mem_toList_iff.mp hs)) (h.2.2.2 hNotInAll hSBAll) ok

/-- Complete `HelperInstalled` for `UInt32.decEq` across the full closed-application pipeline. -/
def uint32DecEqInstalled :
    HelperInstalled (fun t => t = .declaration ``UInt32.decEq)
      (fun _ t p fs => t = .declaration ``UInt32.decEq ∧
        p = [.call (.declaration ResidentScalarBox.uint32DecEqName)] ∧
        fs = [ResidentScalarBox.uint32DecEqFunction]) :=
  .of_steps UInt32DecEqNames (fun _ _ _ => True)
    uint32DecEqNames_invariant (fun _ => .any)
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
      refine ⟨⟨?_, FirTalos.Binary.ExternalNames.closed_steps art entries, ?_, fun hNot => (hNot hHasBox).elim⟩, trivial⟩
      · change (ResidentLinker.availableCommonSteps (prepare _) ++
            ResidentLinker.closedApplicationFamilySteps).toList.Sublist
            (ResidentLinker.commonSteps.toList ++ ResidentLinker.closedApplicationFamilySteps.toList)
        rw [Array.toList_append]
        refine List.Sublist.append ?_ (List.Sublist.refl _)
        simp [ResidentLinker.availableCommonSteps]
      · intro _
        cases hImp : s.imports.any (·.declaration? == some ``UInt32.decEq) with
        | true =>
          have hExt := (any_decl_eq_true_iff_hasExtImport s).mp hImp
          obtain ⟨imp, hImpMem, hImpKey⟩ := hExt
          have hInExt : ``UInt32.decEq ∈ FirTalos.Renaming.externals s :=
            FirTalos.Renaming.mem_externals.mpr ⟨imp, hImpMem, by simp [Fir.Wasm.Import.declaration?, hImpKey]⟩
          have hNoDef : ∀ f ∈ s.functions, f.name ≠ ``UInt32.decEq := by
            obtain ⟨_, _, _, hVal⟩ := front
            rintro f hf hNm
            exact (List.nodup_append.mp (FirTalos.Renaming.valid_names hVal).2.1).2.2 _ hInExt _
              (List.mem_map_of_mem (f := Fir.Wasm.Function.name) (Array.mem_toList_iff.mpr hf)) hNm.symm
          exact .inl ⟨⟨imp, hImpMem, hImpKey⟩, hNoDef⟩
        | false =>
          exact .inr ⟨hImp, fun f hf => .inl (start_hasNonBlockNonCall compiled install front f hf)⟩)
    (step := by
      rintro source _ rfl s nc light ss m out hNames run
      have mkSame : Slots ``UInt32.decEq ``UInt32.decEq m.functions out.functions →
          StepAt (fun p fs => CallTarget.declaration ``UInt32.decEq = CallTarget.declaration ``UInt32.decEq ∧
            p = [.call (.declaration ResidentScalarBox.uint32DecEqName)] ∧
            fs = [ResidentScalarBox.uint32DecEqFunction]) (.declaration ``UInt32.decEq) m out := fun rows => by
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := rows i f at_
        exact ⟨g, there, (slot cells).2⟩
      have mkVacuous : NoUInt32DecEqCell m →
          StepAt (fun p fs => CallTarget.declaration ``UInt32.decEq = CallTarget.declaration ``UInt32.decEq ∧
            p = [.call (.declaration ResidentScalarBox.uint32DecEqName)] ∧
            fs = [ResidentScalarBox.uint32DecEqFunction]) (.declaration ``UInt32.decEq) m out := fun hNo => by
        have hTr := step_track (W := fun _ => False) light (fun _ x => x.elim) m out run
        refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, _⟩ := hTr i f at_
        exact ⟨g, there, fun j l hAt =>
          (safeFn_no_cell (hNo.2 f (Array.mem_of_getElem? at_)) cells hAt).elim⟩
      by_cases hBox : s = .scalarBoxesAvailable
      · subst hBox
        rcases hNames.2.2.1 (List.mem_cons_self ..) with ⟨hImp, _⟩ | hNo
        · have hAny : m.imports.any (·.declaration? == some ``UInt32.decEq) = true :=
            (any_decl_eq_true_iff_hasExtImport m).mpr hImp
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
        · exact mkVacuous hNo
      · by_cases hStr : s = .stringOperationsAvailable
        · subst hStr
          have hNotBox : ResidentLinker.Step.scalarBoxesAvailable ∉
              ResidentLinker.Step.stringOperationsAvailable :: ss := by
            intro hM; rcases List.mem_cons.mp hM with hC | hT
            · cases hC
            · have := sublist_order_lt hNames.1 hT; dsimp [stepOrder] at this; omega
          exact mkVacuous (hNames.2.2.2 hNotBox (.inl (List.mem_cons_self ..)))
        · by_cases hBA : s = .byteArraysTrustedAvailable
          · subst hBA
            have hNotBox : ResidentLinker.Step.scalarBoxesAvailable ∉
                ResidentLinker.Step.byteArraysTrustedAvailable :: ss := by
              intro hM; rcases List.mem_cons.mp hM with hC | hT
              · cases hC
              · have := sublist_order_lt hNames.1 hT; dsimp [stepOrder] at this; omega
            exact mkVacuous (hNames.2.2.2 hNotBox (.inr (List.mem_cons_self ..)))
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
