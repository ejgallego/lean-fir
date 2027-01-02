module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedApplyRouted
public import FirTalos.HostedProtocolWarm
public import FirTalos.HostedGeneralLazyEntry
public import FirTalos.HostedGeneralEntry
public import FirTalos.HostedExternalServiceBridge
import all Fir.Wasm.Lower
import all Fir.Wasm.Validate
import all FirTalos.ExportRoutingRefinementTransport
import all FirTalos.HostedBackend
import all FirTalos.HostedDirectCall
import all FirTalos.HostedGeneralInternalFallback
import all FirTalos.HostedGeneralSimulation
import all FirTalos.HostedEntry
import all FirTalos.HostedDirectCallContract
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedCacheStep
import all FirTalos.ExportRoutingRefinementPrecheck

/-!
# Cold-miss simulation for routed lazy exports (`HostedProtocolCold.lean`)

Discharges the `coldSimulation` premise of
`HostedProtocolWarm.compiled_meetsContract_of_closedLazy_cold` across BOTH
`Hosting` modes (`reuse = .frontier` and `reuse = .lists guard`), keeping
`coldFits` completely distinct.

## Architecture
Given a compiled artifact `art` for a requested nullary non-void `.closedLazy`
export `entry ∈ entries`, `reordered_of_compile_eq` recovers the pre-tail
lowered module `m` (`Fir.Wasm.lower mod.program = .ok m`) and the pre-tail
routed module `n` (`CachedExport.route m entries = .ok n`).

1. **Shallow dispatch plan (`shallowPlan_plan`) & non-guard lowerings
   (`compileCode_not_loadBody`):** Because `Plan.request` is idempotent once a
   guard is installed, every original function index `j < m.functions.size`
   either remains `.original j` or has a single-layer wrapper `.cached s alias`
   whose evaluator `s.evaluator` maps directly to `.original j`. Moreover, no
   `compileCode`-produced body ever equals `CachedExport.loadBody`, so every
   slotted requested export is wrapped cleanly in one layer.
2. **Routed `OpenStepObligations` on `artN`:** On an adapted pre-tail routed
   artifact `artN` (`artN.symbolic = n`), we discharge ALL 5 fields of
   `OpenStepObligations` over `GeneralFrameV2`:
   - `internalFunc?` and `internalCallFallback` for all non-nullary `.code`
     declarations (untouched by `CachedExport.route`), with nullary nonempty
     calls discharged as `.sourceFault`;
   - `cachedCall` for BOTH unrouted internal lazy constants (3 steps →
     `GeneralFrameV2.cacheBind`) and routed internal lazy constants (6 steps →
     `GeneralFrameV2.cacheNested`);
   - `externalCall` via `externalCall_obligation` on `hostedServices`;
   - `customFrameReturn` via `erasedBind_return_obligation` +
     `generalFrameV2_cacheFrame_return` (`erasedBind`, `cacheTop`, `cacheBind`,
     `cacheNested`).
3. **Consumer (`compiled_meetsContract_of_closedLazy_cold_discharged`):**
   Plugs `protocol_cold_simulation` straight into
   `compiled_meetsContract_of_closedLazy_cold` over arbitrary
   `{reuse : FirTalos.Concrete.Hosting}`.

## Explicit Audit of Remaining Premises vs `HostedProtocolWarm`
Beyond `compiled_meetsContract_of_closedLazy_cold` (and distinct `coldFits`),
this module takes only 5 explicit premises:
1. Cache discovery must omit simple ground names. Ground declarations
   without a cache slot are allowed.
2. `admissible : Spec.ExternalOracle.Admissible mod src` — supplied by `Contract.Correct`.
3. `relatedHost : OracleRel mod (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt`
   — supplied by `Contract.Correct`.
4. `slotted : entry ∈ instanceSlots art.artifact` — ensures `entry` received a
   cache slot and guard (`GeneralFrameV2.cacheTop`). Note: for an unslotted
   heap-returning `.closedLazy` export (`entry ∉ instanceSlots art.artifact`),
   `Spec.persistAt` marks the returned object persistent on the source side
   while the target never runs `cacheSet`; `Contract.ResultRel` holds via `Same`,
   but `HostedGeneralSimulation.GeneralStepOutcome.topReturn` currently requires
   `MemRel` on the exact `finalRt.heap` rather than `Same`.
5. `hAdaptN : ∀ m n, Fir.Wasm.lower mod.program = .ok m → CachedExport.route m entries = .ok n →
   ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid` — bridges
   `AdaptedLayout n` (already derived unconditionally) to `HostedArtifact`
   (required by `HostedGeneralSimulation.SimStateRel`).
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Compiler.Primitives (MemRel)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement

open private lower_success_has_code_row findDecl_of_nameUnique_mem
  from FirTalos.HostedBackend
open private bind_success from FirTalos.HostedEntry
open private validateFunction_checked from FirTalos.HostedDirectCall
open private check_let_tail_dc' from FirTalos.HostedDirectCallContract
open private declarationNames_nodup from Fir.Wasm.Validate
open private NoFail noFail_pure noFail_bind noFail_need noFail_ensure noFail_scopeArg
  noFail_arrayMapM from FirTalos.HostedBalancedRC
open private progress_of_runCode_or_fault from FirTalos.HostedGeneralSimulation
open private lowerWithClosureTargetFilter_fields erased_type_iff_of_entry
  from FirTalos.HostedGeneralInternalFallback
open private declaredParameterKinds? straightLineResultKind? from Fir.Wasm.Lower
open private CheckAgreement CheckAgreement.mk instructions_transport
  checkInstructions_toOption_transport functionTerminal_transport
  from FirTalos.ExportRoutingRefinementTransport
open private Image.function_checked from FirTalos.ExportRoutingRefinementPrecheck
open private cache_atomic_get from FirTalos.HostedCacheStep

/-! ## 1. Shallow Plan & Non-Guard Lowered Bodies -/

/-- Every original function index `j < m.functions.size` in `p` either remains
`.original j` or is wrapped in a single guard `.cached s aliasName` whose evaluator
`s.evaluator` maps directly back to `.original j`. -/
def ShallowPlan (m : Fir.Wasm.Module) (p : Plan) : Prop :=
  m.functions.size ≤ p.names.size ∧
  ∀ j, j < m.functions.size →
    p.row j = .original j ∨
    ∃ s aliasName,
      p.row j = .cached s aliasName ∧
      p.row s.evaluator = .original j ∧
      m.functions.size ≤ s.evaluator ∧
      s.evaluator < p.names.size ∧
      s.name = m.functions[j]!.name ∧
      m.initializers.findIdx? (· == s.name) = some s.slot ∧
      m.functions[j]!.results[0]? = some s.kind ∧
      callIndex? m (.runtime (.cacheSet s.name s.kind)) = some s.mark

private theorem hasGuard_loadBody (name : Name) (slot : Nat) (kind : AbiKind) (aliasName : Name) :
    hasGuard name slot kind (loadBody name slot kind aliasName) = true := by
  simp [hasGuard, loadBody]

private theorem shallowPlan_request (m : Fir.Wasm.Module) (p : Plan) (name : Name)
    (hp : ShallowPlan m p) : ShallowPlan m (Plan.request m p name) := by
  unfold Plan.request
  simp only [Id.run]
  cases hSlot : m.initializers.findIdx? (· == name) with
  | none => exact hp
  | some slot =>
      dsimp only
      cases hIdx : m.functions.findIdx? (·.name == name) with
      | none => exact hp
      | some idx =>
          dsimp only
          cases hKind : m.functions[idx]!.results[0]? with
          | none => exact hp
          | some kind =>
              dsimp only
              cases hGuard : hasGuard name slot kind ((p.row idx).symbolic m name).body with
              | true => exact hp
              | false =>
                  cases hMark : callIndex? m (.runtime (.cacheSet name kind)) with
                  | none => exact hp
                  | some mark =>
                      have hIdxLt : idx < m.functions.size := (selected hIdx).1
                      have hIdxName : m.functions[idx]!.name = name :=
                        beq_iff_eq.mp (selected hIdx).2.1
                      have hRowOrig : p.row idx = .original idx := by
                        rcases hp.2 idx hIdxLt with hOrig |
                            ⟨s, aliasName, hCached, _, _, _, hSName, hSSlot, hSKind, _⟩
                        · exact hOrig
                        · exfalso
                          have hNameEq : s.name = name := hSName.trans hIdxName
                          have hSlotEq : s.slot = slot := by
                            rw [hNameEq] at hSSlot
                            exact Option.some.inj (hSSlot.symm.trans hSlot)
                          have hKindEq : s.kind = kind :=
                            Option.some.inj (hSKind.symm.trans hKind)
                          rw [hCached] at hGuard
                          simp only [Row.symbolic] at hGuard
                          rw [hNameEq, hSlotEq, hKindEq, hasGuard_loadBody] at hGuard
                          cases hGuard
                      change ShallowPlan m
                        (p.install idx ⟨name, kind, slot, mark, p.names.size⟩ (p.fresh m name))
                      have hSz : m.functions.size ≤ p.names.size := hp.1
                      refine ⟨by simp [Plan.install]; omega, ?_⟩
                      intro j hj
                      by_cases hEq : j = idx
                      · subst hEq
                        right
                        refine ⟨⟨name, kind, slot, mark, p.names.size⟩, p.fresh m name, ?_, ?_,
                          hSz, by simp [Plan.install], hIdxName.symm, hSlot, hKind, hMark⟩
                        · simp [Plan.install]
                        · have hNe : p.names.size ≠ j := by omega
                          simp [Plan.install, hNe, hRowOrig]
                      · rcases hp.2 j hj with hOrig |
                            ⟨s, aliasName, hCached, hEval, hGe, hLt, hSName, hSSlot, hSKind, hSMark⟩
                        · left
                          have hNeSz : j ≠ p.names.size := by omega
                          simp [Plan.install, hEq, hNeSz, hOrig]
                        · right
                          have hNeSz : j ≠ p.names.size := by omega
                          have hEvalNeIdx : s.evaluator ≠ idx := by omega
                          have hEvalNeSz : s.evaluator ≠ p.names.size := by omega
                          refine ⟨s, aliasName, ?_, ?_, hGe, by simp [Plan.install]; omega,
                            hSName, hSSlot, hSKind, hSMark⟩
                          · simp [Plan.install, hEq, hNeSz, hCached]
                          · simp [Plan.install, hEvalNeIdx, hEvalNeSz, hEval]

/-- `plan m entries` is unconditionally shallow for every `m` and `entries`. -/
theorem shallowPlan_plan (m : Fir.Wasm.Module) (entries : Array Name) :
    ShallowPlan m (plan m entries) := by
  unfold plan
  have hEmpty : ShallowPlan m (.empty m) :=
    ⟨by simp [Plan.empty], fun j _ => .inl rfl⟩
  generalize entries.toList = names
  generalize hP : Plan.empty m = p at hEmpty
  clear hP
  induction names generalizing p with
  | nil => exact hEmpty
  | cons name rest ih =>
      exact ih (Plan.request m p name) (shallowPlan_request m p name hEmpty)

private theorem compileJump_mem_br {ctx : Fir.Wasm.Context} {fvarId : FVarId}
    {args : Array (LCNF.Arg .impure)} {instrs : List Instruction}
    (h : compileJump ctx fvarId args = .ok instrs) :
    Instruction.br fvarId ∈ instrs := by
  unfold compileJump at h
  cases hFind : findJoinPoint? ctx.joins fvarId with
  | none => simp [hFind, throw, throwThe, MonadExceptOf.throw] at h
  | some decl =>
      simp only [hFind] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      · obtain ⟨arguments, _, hRet⟩ := bind_success h
        simp only [pure, Except.pure, Except.ok.injEq] at hRet
        rw [← hRet]
        simp

private theorem compileM_bind_ok {α β : Type} {x : CompileM α} {f : α → CompileM β} {y : β}
    (h : (x >>= f) = some (.ok y)) : ∃ a, x = some (.ok a) ∧ f a = some (.ok y) := by
  cases x with
  | none => cases h
  | some r =>
      cases r with
      | error e => cases h
      | ok a => exact ⟨a, rfl, h⟩

private theorem compileM_lift_bind_ok {α β : Type} {x : Except CompileError α}
    {f : α → CompileM β} {y : β}
    (h : (liftCompileResult x >>= f) = some (.ok y)) :
    ∃ a, x = .ok a ∧ f a = some (.ok y) := by
  obtain ⟨a, h1, h2⟩ := compileM_bind_ok h
  exact ⟨a, Option.some.inj h1, h2⟩

private theorem compileCaseChainWithM_not_loadBody
    {compile : LCNF.Code .impure → CompileM (List Instruction)}
    (mode : CaseDiscriminatorMode) (discr : FVarId)
    (alts : List (LCNF.Alt .impure)) (fallback instrs : List Instruction)
    (hFallback : ∀ name slot kind target, fallback ≠ loadBody name slot kind target)
    (hOk : compileCaseChainWithM compile mode discr alts fallback = some (.ok instrs)) :
    ∀ name slot kind target, instrs ≠ loadBody name slot kind target := by
  induction alts generalizing instrs with
  | nil =>
      simp only [compileCaseChainWithM, pure, ExceptT.pure] at hOk
      have hEq : fallback = instrs := Except.ok.inj (Option.some.inj hOk)
      subst hEq
      exact hFallback
  | cons alt rest ih =>
      cases alt with
      | alt _ _ _ h => nomatch h
      | default _ =>
          simp only [compileCaseChainWithM] at hOk
          exact ih instrs hOk
      | ctorAlt info code =>
          simp only [compileCaseChainWithM] at hOk
          by_cases hFits : caseConstructorTagFits mode info = true
          · simp only [hFits, ↓reduceIte] at hOk
            obtain ⟨thenBody, _, hOk⟩ := compileM_bind_ok hOk
            obtain ⟨elseBody, _, hOk⟩ := compileM_bind_ok hOk
            have hOkEq : caseTagTest mode discr info ++ [caseTagEq mode, .ifElse thenBody elseBody] = instrs :=
              Except.ok.inj (Option.some.inj hOk)
            intro name slot kind target hEq
            have hMem : caseTagEq mode ∈ loadBody name slot kind target := by
              rw [← hEq, ← hOkEq]; simp
            cases mode <;> simp [caseTagEq, loadBody] at hMem
          · simp only [hFits, Bool.false_eq_true, ↓reduceIte] at hOk
            cases hOk

private theorem sizeOf_alt_lt_cases (cs : LCNF.Cases .impure)
    {alt : LCNF.Alt .impure} (hMem : alt ∈ cs.alts.toList) :
    sizeOf alt < sizeOf (LCNF.Code.cases cs) := by
  cases cs with
  | mk typeName resultType discr alts =>
      rw [Fir.LeanIR.CoreBodies.cases_alts_mk] at hMem
      have h1 : sizeOf alt < sizeOf alts := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp hMem)
      simp only [LCNF.Code.cases.sizeOf_spec, LCNF.Cases.mk.sizeOf_spec]
      omega

/-- No `compileCode`-produced instruction sequence equals `CachedExport.loadBody`. -/
theorem compileCode_not_loadBody (ctx : Fir.Wasm.Context) (code : LCNF.Code .impure) :
    ∀ {instrs : List Instruction}, compileCode ctx code = .ok instrs →
      ∀ name slot kind target, instrs ≠ loadBody name slot kind target := by
  match code with
  | .let decl continuation =>
      intro instrs hOk name slot kind target hEq
      have hCore := finishCompileResult_eq_ok_iff.mp hOk
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨valCode, _, hCore⟩ := compileM_lift_bind_ok hCore
      obtain ⟨restCode, _, hCore⟩ := compileM_bind_ok hCore
      have hCoreEq : valCode ++ [.localSet decl.fvarId] ++ restCode = instrs :=
        Except.ok.inj (Option.some.inj hCore)
      have hMem : Instruction.localSet decl.fvarId ∈ loadBody name slot kind target := by
        rw [← hEq, ← hCoreEq]; simp
      simp [loadBody] at hMem
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      intro instrs hOk name slot kind target hEq
      have hCore := finishCompileResult_eq_ok_iff.mp hOk
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨entryCode, _, hCore⟩ := compileM_bind_ok hCore
      obtain ⟨bodyCode, _, hCore⟩ := compileM_bind_ok hCore
      have hCoreEq : [.block decl.fvarId entryCode] ++ bodyCode = instrs :=
        Except.ok.inj (Option.some.inj hCore)
      rw [← hCoreEq] at hEq
      simp [loadBody] at hEq
  | .jmp fvarId args =>
      intro instrs hOk name slot kind target hEq
      have hCore := finishCompileResult_eq_ok_iff.mp hOk
      rw [compileCodeCore.eq_def] at hCore
      have hJmp : compileJump ctx fvarId args = .ok instrs := Option.some.inj hCore
      have hMem : Instruction.br fvarId ∈ loadBody name slot kind target := by
        rw [← hEq]; exact compileJump_mem_br hJmp
      simp [loadBody] at hMem
  | .cases cs =>
      intro instrs hOk name slot kind target
      have hCore := finishCompileResult_eq_ok_iff.mp hOk
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨fbCode, hFb, hCore⟩ := compileM_bind_ok hCore
      have hFbNot : ∀ nm sl kd tg, fbCode ≠ loadBody nm sl kd tg := by
        unfold compileCaseFallbackWithM at hFb
        cases hFind : cs.alts.toList.find? isDefaultAlt with
        | none =>
            simp only [hFind] at hFb
            have hFbEq : [Instruction.unreachable] = fbCode :=
              Except.ok.inj (Option.some.inj hFb)
            rw [← hFbEq]; intro _ _ _ _ h; simp [loadBody] at h
        | some alt =>
            have hAltMem : alt ∈ cs.alts.toList := List.mem_of_find?_eq_some hFind
            cases alt with
            | alt _ _ _ h => nomatch h
            | ctorAlt _ _ =>
                simp only [hFind] at hFb
                have hFbEq : [Instruction.unreachable] = fbCode :=
                  Except.ok.inj (Option.some.inj hFb)
                rw [← hFbEq]; intro _ _ _ _ h; simp [loadBody] at h
            | default dCode =>
                simp only [hFind] at hFb
                have _hDec : sizeOf dCode < sizeOf (LCNF.Code.cases cs) := by
                  have hAltLt := sizeOf_alt_lt_cases cs hAltMem
                  simp only [LCNF.Alt.default.sizeOf_spec] at hAltLt
                  omega
                exact compileCode_not_loadBody ctx dCode
                  (finishCompileResult_eq_ok_iff.mpr hFb)
      exact compileCaseChainWithM_not_loadBody (caseDiscriminatorMode ctx cs.discr)
        cs.discr cs.alts.toList fbCode instrs hFbNot hCore name slot kind target
  | .return fvarId =>
      intro instrs hOk name slot kind target hEq
      have hCore := finishCompileResult_eq_ok_iff.mp hOk
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨pair, _, hCore⟩ := compileM_lift_bind_ok hCore
      have hCoreEq : [pair.1, Instruction.ret] = instrs :=
        Except.ok.inj (Option.some.inj hCore)
      rw [← hCoreEq] at hEq
      simp [loadBody] at hEq
  | .unreach _ =>
      intro instrs hOk name slot kind target hEq
      rw [compileCode_unreach] at hOk
      cases hOk
      simp [loadBody] at hEq
  | .oset fvarId index arg continuation =>
      intro instrs hOk name slot kind target hEq
      have hCore := finishCompileResult_eq_ok_iff.mp hOk
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨p1, _, hCore⟩ := compileM_lift_bind_ok hCore
      obtain ⟨p2, _, hCore⟩ := compileM_lift_bind_ok hCore
      obtain ⟨rest, _, hCore⟩ := compileM_bind_ok hCore
      have hCoreEq : p1.1 :: p2.1 ++ [.call (.runtime (.objectSet index p2.2))] ++ rest = instrs :=
        Except.ok.inj (Option.some.inj hCore)
      have hMem : Instruction.call (.runtime (.objectSet index p2.2)) ∈
          loadBody name slot kind target := by
        rw [← hEq, ← hCoreEq]; simp
      simp [loadBody] at hMem
  | .uset fvarId index fieldId continuation =>
      intro instrs hOk name slot kind target hEq
      have hCore := finishCompileResult_eq_ok_iff.mp hOk
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨p1, _, hCore⟩ := compileM_lift_bind_ok hCore
      obtain ⟨p2, _, hCore⟩ := compileM_lift_bind_ok hCore
      obtain ⟨rest, _, hCore⟩ := compileM_bind_ok hCore
      have hCoreEq : [p1.1, p2.1, .call (.runtime (.usizeSet index))] ++ rest = instrs :=
        Except.ok.inj (Option.some.inj hCore)
      have hMem : Instruction.call (.runtime (.usizeSet index)) ∈
          loadBody name slot kind target := by
        rw [← hEq, ← hCoreEq]; simp
      simp [loadBody] at hMem
  | .sset fvarId width offset fieldId _ continuation =>
      intro instrs hOk name slot kind target hEq
      have hCore := finishCompileResult_eq_ok_iff.mp hOk
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨p1, _, hCore⟩ := compileM_lift_bind_ok hCore
      obtain ⟨p2, _, hCore⟩ := compileM_lift_bind_ok hCore
      obtain ⟨rest, _, hCore⟩ := compileM_bind_ok hCore
      have hCoreEq : [p1.1, p2.1, .call (.runtime (.scalarSet width offset p2.2))] ++ rest = instrs :=
        Except.ok.inj (Option.some.inj hCore)
      have hMem : Instruction.call (.runtime (.scalarSet width offset p2.2)) ∈
          loadBody name slot kind target := by
        rw [← hEq, ← hCoreEq]; simp
      simp [loadBody] at hMem
  | .setTag fvarId tag continuation =>
      intro instrs hOk name slot kind target hEq
      have hCore := finishCompileResult_eq_ok_iff.mp hOk
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨p1, _, hCore⟩ := compileM_lift_bind_ok hCore
      obtain ⟨rest, _, hCore⟩ := compileM_bind_ok hCore
      have hCoreEq : [p1.1, .call (.runtime (.setTag tag))] ++ rest = instrs :=
        Except.ok.inj (Option.some.inj hCore)
      have hMem : Instruction.call (.runtime (.setTag tag)) ∈
          loadBody name slot kind target := by
        rw [← hEq, ← hCoreEq]; simp
      simp [loadBody] at hMem
  | .inc fvarId amount check persistent continuation =>
      intro instrs hOk name slot kind target hEq
      have hCore := finishCompileResult_eq_ok_iff.mp hOk
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨rest, hRest, hCore⟩ := compileM_bind_ok hCore
      cases persistent with
      | true =>
          simp only [↓reduceIte] at hCore
          have hCoreEq : rest = instrs := Except.ok.inj (Option.some.inj hCore)
          subst hCoreEq
          exact compileCode_not_loadBody ctx continuation
            (finishCompileResult_eq_ok_iff.mpr hRest) name slot kind target hEq
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hCore
          obtain ⟨p1, _, hCore⟩ := compileM_lift_bind_ok hCore
          have hCoreEq : [p1.1, .call (.runtime (.inc amount check))] ++ rest = instrs :=
            Except.ok.inj (Option.some.inj hCore)
          have hMem : Instruction.call (.runtime (.inc amount check)) ∈
              loadBody name slot kind target := by
            rw [← hEq, ← hCoreEq]; simp
          simp [loadBody] at hMem
  | .dec fvarId amount check persistent objectFields? continuation =>
      intro instrs hOk name slot kind target hEq
      have hCore := finishCompileResult_eq_ok_iff.mp hOk
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨rest, hRest, hCore⟩ := compileM_bind_ok hCore
      cases persistent with
      | true =>
          simp only [↓reduceIte] at hCore
          have hCoreEq : rest = instrs := Except.ok.inj (Option.some.inj hCore)
          subst hCoreEq
          exact compileCode_not_loadBody ctx continuation
            (finishCompileResult_eq_ok_iff.mpr hRest) name slot kind target hEq
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hCore
          obtain ⟨p1, _, hCore⟩ := compileM_lift_bind_ok hCore
          have hCoreEq : [p1.1, .call (.runtime (.dec amount check objectFields?))] ++ rest = instrs :=
            Except.ok.inj (Option.some.inj hCore)
          have hMem : Instruction.call (.runtime (.dec amount check objectFields?)) ∈
              loadBody name slot kind target := by
            rw [← hEq, ← hCoreEq]; simp
          simp [loadBody] at hMem
  | .del fvarId continuation =>
      intro instrs hOk name slot kind target hEq
      have hCore := finishCompileResult_eq_ok_iff.mp hOk
      rw [compileCodeCore.eq_def] at hCore
      obtain ⟨p1, _, hCore⟩ := compileM_lift_bind_ok hCore
      obtain ⟨rest, _, hCore⟩ := compileM_bind_ok hCore
      have hCoreEq : [p1.1, .call (.runtime .delete)] ++ rest = instrs :=
        Except.ok.inj (Option.some.inj hCore)
      have hMem : Instruction.call (.runtime .delete) ∈
          loadBody name slot kind target := by
        rw [← hEq, ← hCoreEq]; simp
      simp [loadBody] at hMem
termination_by sizeOf code

/-- `hasGuard` is always `false` on any `compileCode`-produced function body. -/
theorem hasGuard_false_of_compileCode {ctx : Fir.Wasm.Context} {code : LCNF.Code .impure}
    {instrs : List Instruction} (hComp : compileCode ctx code = .ok instrs)
    (name : Name) (slot : Nat) (kind : AbiKind) :
    hasGuard name slot kind instrs = false := by
  unfold hasGuard
  cases instrs with
  | nil => rfl
  | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b tail =>
          cases b with
          | ifElse th el =>
              cases th with
              | cons _ _ => rfl
              | nil =>
                  cases el with
                  | nil => rfl
                  | cons c _ =>
                      cases c with
                      | call target =>
                          cases target with
                          | declaration nm =>
                              exact beq_eq_false_iff_ne.mpr
                                (compileCode_not_loadBody ctx code hComp name slot kind nm)
                          | runtime _ => rfl
                      | _ => rfl
          | _ => rfl

/-! ## 2. Aligning the Routed Pre-Tail Artifact `artN` with `m`, `pre`, and `art` -/

private theorem routed_artN_facts
    {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {m n : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result}
    {pre mid : AdaptedModule}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (reord : Reordered art m n r)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (init : TargetInit) (externals : ConcreteExternalImpl) :
    let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
    ClosureTables.ofModule artN.symbolic = ClosureTables.ofModule m ∧
    ClosureTables.ofModule artN.symbolic = ClosureTables.ofModule art.artifact.symbolic ∧
    cacheDeclarations artN.symbolic = cacheDeclarations art.artifact.symbolic ∧
    instanceSlots artN = instanceSlots art.artifact ∧
    FirTalos.Concrete.resolveHostsIn reuse artN.symbolic =
      FirTalos.Concrete.resolveHostsIn reuse m ∧
    initializeInstance artN init externals =
      initializeInstance art.artifact init externals ∧
    readInstance artN init = readInstance art.artifact init ∧
    readInstance artN init = projectInput m init ∧
    Dispatch (plan m entries) pre.wasmModule artN.adapted.wasmModule := by
  dsimp only
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  have img := (route_image reord.valid reord.routed).1
  obtain ⟨hValidN, _, hModEq⟩ := eliminateDirectSelfCalls_module_eq reord.elim
  obtain ⟨hTablesArt, hInitArt, hProjArt, _⟩ :=
    reordered_tables_and_start reord layout init externals
  have hTablesN : ClosureTables.ofModule artN.symbolic = ClosureTables.ofModule m := by
    have hDisp : n.closureDispatch = m.closureDispatch := by rw [img.data]
    have hDesc : n.closureDescriptors = m.closureDescriptors := by rw [img.data]
    have hOps : n.runtimeOperations = m.runtimeOperations := by rw [img.data]
    simp [artN, ClosureTables.ofModule, hDisp, hDesc, hOps]
  have hCacheN : cacheDeclarations artN.symbolic = cacheDeclarations m :=
    img.declarations reord.valid
  have hCacheArt : cacheDeclarations art.artifact.symbolic = cacheDeclarations m := by
    have hTailExt : Extends n r.module := by
      refine ⟨by rw [hModEq], by rw [hModEq]; simp, ?_, ?_, ?_⟩
      all_goals
        intro j hj
        have hAt : (n.functions.map fun f => (Fir.Wasm.Emit.TailCall.rewriteFunction f).1)[j]! =
            (Fir.Wasm.Emit.TailCall.rewriteFunction n.functions[j]!).1 := by
          have hSome : (n.functions.map fun f => (Fir.Wasm.Emit.TailCall.rewriteFunction f).1)[j]? =
              some (Fir.Wasm.Emit.TailCall.rewriteFunction n.functions[j]!).1 := by
            rw [Array.getElem?_map, Array.getElem?_eq_some_getElem! _ _ hj]; rfl
          rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hSome]; rfl
        rw [hModEq, hAt]
      · exact (Fir.Wasm.Emit.TailCall.rewriteFunction_preservesHeader n.functions[j]!).1
      · exact (Fir.Wasm.Emit.TailCall.rewriteFunction_preservesHeader n.functions[j]!).2.1
      · exact (Fir.Wasm.Emit.TailCall.rewriteFunction_preservesHeader n.functions[j]!).2.2.1
    have hCacheR : cacheDeclarations r.module = cacheDeclarations n := by
      unfold cacheDeclarations
      have hInits : r.module.initializers = n.initializers := by rw [hModEq]
      rw [hInits]
      refine List.filterMap_congr rfl ?_
      intro nm hnm
      obtain ⟨_, hSel⟩ := initializerResultKind_of_validateModule hValidN hnm
      rw [hTailExt.known (name := nm) (by intro hAbs; rw [hAbs] at hSel; contradiction)]
    rw [reord.output, hCacheR, hCacheN]
  have hCacheEq : cacheDeclarations artN.symbolic = cacheDeclarations art.artifact.symbolic :=
    hCacheN.trans hCacheArt.symm
  have hSlotsEq : instanceSlots artN = instanceSlots art.artifact := by
    simp [instanceSlots, hCacheEq]
  have hResEq : FirTalos.Concrete.resolveHostsIn reuse artN.symbolic =
      FirTalos.Concrete.resolveHostsIn reuse m :=
    img.resolverIn reuse reord.valid hValidN
  have hStartN : initializeInstance artN init externals =
      (plan m entries).reserve pre.wasmModule.imports.length
        (restoreInput m pre.wasmModule init externals) := by
    have hPreTables := Tables.of_layout reord.valid layout
    have hPostTables := Tables.of_adapt hAdaptN
    have hImpN : artN.adapted.wasmModule.imports = pre.wasmModule.imports :=
      img.imports hPreTables hPostTables
    have hInitStoreN : artN.adapted.wasmModule.initialStore (α := Host) =
        (plan m entries).reserve pre.wasmModule.imports.length
          (pre.wasmModule.initialStore (α := Host)) := by
      obtain ⟨preFns, preMap, preLayout, _⟩ := layout
      obtain ⟨postFns, postMap, postLayout, _⟩ := layout_of_adapt hAdaptN
      have hMapLen : ∀ {α β ε : Type} (f : α → Except ε β) {xs : List α} {ys : List β},
          xs.mapM f = .ok ys → ys.length = xs.length := by
        intro α β ε f xs
        induction xs with
        | nil => intro ys h; cases h; rfl
        | cons x xs ih =>
            intro ys h; rw [List.mapM_cons] at h
            obtain ⟨_, _, h⟩ := bind_success h
            obtain ⟨_, hT, hEq⟩ := bind_success h
            simp only [pure, Except.pure, Except.ok.injEq] at hEq
            subst ys; simp [ih hT]
      have hPostLen : postFns.length = (plan m entries).names.size :=
        (hMapLen _ postMap).trans (by simpa using img.length.symm)
      have hCacheKinds : n.cacheGlobalKinds = m.cacheGlobalKinds :=
        (img.stable.cache reord.valid img.initializers).symm
      have hGlobals : FirTalos.globalDecls n = FirTalos.globalDecls m := by
        unfold FirTalos.globalDecls; rw [hCacheKinds, img.data]
      have hExports :
          (n.exports.toList.filterMap fun name =>
            (n.functions.findIdx? (·.name == name)).map fun index =>
              { name := Fir.Wasm.Symbol.spelling name,
                funcIdx := n.imports.size + index : Wasm.Export }) =
          (m.exports.toList.filterMap fun name =>
            (m.functions.findIdx? (·.name == name)).map fun index =>
              { name := Fir.Wasm.Symbol.spelling name,
                funcIdx := m.imports.size + index : Wasm.Export }) := by
        have hExpN : n.exports = m.exports := by rw [img.data]
        have hImpSz : n.imports.size = m.imports.size := congrArg Array.size img.stable.imports
        rw [hExpN]
        refine List.filterMap_congr rfl ?_
        intro name mem
        obtain ⟨i, found⟩ := valid_export reord.valid (Array.mem_toList_iff.mp mem)
        rw [img.stable.index found, found, hImpSz]
      have hPostTarget : adaptedWasmLayout n Fir.Wasm.Symbol.spelling postFns =
          { adaptedWasmLayout m Fir.Wasm.Symbol.spelling preFns with funcs := postFns } := by
        unfold adaptedWasmLayout
        have hImpEq : n.imports = m.imports := img.stable.imports
        have hMemEq : n.memory = m.memory := by rw [img.data]
        have hSegEq : n.dataSegments = m.dataSegments := by rw [img.data]
        rw [hExports, hImpEq, hGlobals, hMemEq, hSegEq]
      rw [postLayout, hPostTarget, preLayout]
      simp only [Wasm.Module.initialStore, Plan.reserve, hPostLen]
    exact img.restoreInput reord.valid hInitStoreN init externals
  have hInitEq : initializeInstance artN init externals =
      initializeInstance art.artifact init externals :=
    hStartN.trans hInitArt.symm
  have hReadN : readInstance artN init = projectInput m init := by
    funext store
    unfold readInstance projectInput
    simp only [artN, hCacheN]
  have hReadEq : readInstance artN init = readInstance art.artifact init :=
    hReadN.trans hProjArt.symm
  have hDisp : Dispatch (plan m entries) pre.wasmModule artN.adapted.wasmModule :=
    route_dispatch reord.routed (Tables.of_layout reord.valid layout) (Tables.of_adapt hAdaptN)
  exact ⟨hTablesN, hTablesN.trans hTablesArt.symm, hCacheEq, hSlotsEq,
    hResEq, hInitEq, hReadEq, hReadN, hDisp⟩

private theorem routed_artN_protocolBehaves_iff
    {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {m n : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result}
    {pre mid : AdaptedModule}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (reord : Reordered art m n r)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (services : HostServices) (tgt : TargetOracle) (init : TargetInit)
    (expSymN : HostedExport) (hSrcIdx : expSymN.sourceIndex = art.exportSymbol.sourceIndex)
    (b : TargetBehavior) :
    ProtocolBehaves reuse services tgt m entries pre art.exportSymbol init b ↔
      (hostedModelIn reuse services).Behaves tgt ⟨n, mid, hAdaptN⟩ expSymN init b := by
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  obtain ⟨_, _, _, _, hResEq, hInitEq, _, hReadN, hDisp⟩ :=
    routed_artN_facts (reuse := reuse) art reord layout hAdaptN init (services.externals tgt)
  obtain ⟨_, hInitArt, _, _⟩ :=
    reordered_tables_and_start reord layout init (services.externals tgt)
  have hStoreN : initializeInstance artN init (services.externals tgt) =
      (plan m entries).reserve pre.wasmModule.imports.length
        (restoreInput m pre.wasmModule init (services.externals tgt)) :=
    hInitEq.trans hInitArt
  have hRawIff : ∀ raw,
      protocolInstanceFromIn reuse (plan m entries) m pre.wasmModule
        art.exportSymbol.sourceIndex services tgt init raw ↔
      instanceRunsIn reuse services tgt artN expSymN init raw := by
    intro raw
    unfold protocolInstanceFromIn instanceRunsIn
    dsimp only
    rw [← hStoreN]
    cases (initializeInstance artN init (services.externals tgt)).host.failure?.isSome with
    | true => simp
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold protocolRawFromIn rawAtIn
        rw [hResEq, hSrcIdx, ← hDisp.lookup, ← hReadN]
        cases FirTalos.Concrete.resolveHostsIn reuse m with
        | error _ => rfl
        | ok hosts =>
            cases artN.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? with
            | none => rfl
            | some f =>
                change (∃ out, TraceRuns (protocolStep (plan m entries) pre.wasmModule hosts.env
                    (fun s => s.host.runtime.trace) (readReturn (readInstance artN init))
                    (classifyHeapTrap (viewEvents id) (services.trap tgt)))
                  hostedTrace hostedWorld (entryFrame (initializeInstance artN init (services.externals tgt)) f init) out ∧
                  raw = filterMapEvents (services.observe tgt) init.world out) ↔ _
                rw [← hDisp.steps]
  constructor
  · rintro ⟨raw, hRaw, rfl⟩
    exact ⟨raw, (hRawIff raw).mp hRaw, rfl⟩
  · rintro ⟨raw, hRaw, rfl⟩
    exact ⟨raw, (hRawIff raw).mpr hRaw, rfl⟩

/-- Build a `CacheLayout` from `CacheRows` for any set of cached names. -/
theorem CacheRows.withSlotPolicy {mod : Spec.Module} {art : HostedArtifact} {names : Array Name}
    (rows : CacheRows mod art names) :
    CacheLayout mod art names :=
  ⟨rows⟩

private theorem routed_artN_cacheRows
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {m n : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result}
    {pre mid : AdaptedModule}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (reord : Reordered art m n r)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (rows : CacheRows mod art.artifact (cachedDeclarationNames mod.program)) :
    CacheRows mod ⟨n, mid, hAdaptN⟩ (cachedDeclarationNames mod.program) := by
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  obtain ⟨_, _, hCacheEq, _, _, _, _, _, _⟩ :=
    routed_artN_facts (reuse := .frontier) art reord layout hAdaptN
      { state := { mem := .initial, caches := [] }, args := #[], hostAddrs := [], world := 0 }
      rejectExternalImpl
  intro name decl kind slot hFind hKind hIdx
  rw [hCacheEq]
  exact rows name decl kind slot hFind hKind hIdx

private theorem routed_artN_instanceImage
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {m n : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result}
    {pre mid : AdaptedModule}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (reord : Reordered art m n r)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    {init : TargetInit} {am0 : AddrMap} {gs : List (Name × Spec.Value .bits32)}
    {externals : ConcreteExternalImpl}
    (image : InstanceImage art.artifact init am0 gs
      (initializeInstance art.artifact init externals)) :
    InstanceImage ⟨n, mid, hAdaptN⟩ init am0 gs
      (initializeInstance ⟨n, mid, hAdaptN⟩ init externals) := by
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  obtain ⟨_, _, hCacheEq, hSlotsEq, _, hInitEq, _, _, _⟩ :=
    routed_artN_facts (reuse := .frontier) art reord layout hAdaptN init externals
  rw [hInitEq]
  refine {
    slots := by rw [hCacheEq]; exact image.slots
    typed := by rw [hCacheEq]; exact image.typed
    passthrough := by rw [hSlotsEq]; exact image.passthrough
  }

private theorem routed_artN_externalImportMap
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {m n : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result}
    {mid : AdaptedModule}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (reord : Reordered art m n r)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid) :
    ExternalImportMap mod ⟨n, mid, hAdaptN⟩ := by
  have hBase := ExternalImportMap.of_compiled art
  have img := (route_image reord.valid reord.routed).1
  obtain ⟨_, _, hModEq⟩ := eliminateDirectSelfCalls_module_eq reord.elim
  have hImpEq : n.imports = art.artifact.symbolic.imports := by
    rw [reord.output, hModEq]
  intro callee calleeDecl attr hFind hExtern
  obtain ⟨idx, hIdx, hImp, hKey, hTypes⟩ := hBase callee calleeDecl attr hFind hExtern
  refine ⟨idx, by simpa [findImportTarget?, hImpEq] using hIdx, by rwa [hImpEq], hKey, hTypes⟩

/-! ## 3. Routed `OpenStepObligations` on `artN` -/

private theorem checkAgreement_of_image {m n : Fir.Wasm.Module} {p : Plan}
    (img : Image m n p) (valid : validateModule m = .ok ())
    (fn : Fir.Wasm.Function) (checkLabels : List Fir.Wasm.LabelTarget) :
    CheckAgreement m (fnCheckContextWithLabels m fn checkLabels)
      (fnCheckContextWithLabels n fn checkLabels) := by
  refine CheckAgreement.mk ?_ ?_ (fun _ => rfl) ?_ rfl rfl
  · change m.memory = n.memory; rw [img.data]
  · exact img.globalKinds valid
  · intro t i idx
    simp only [fnCheckContextWithLabels, fnCheckContext, validationContext,
      Fir.Wasm.CheckContext.callSignature?, FirTalos.ValidateLaws.checkIndex_callSignature_eq]
    exact (img.stable.call t i idx).2

private theorem checkInstructions_transport_of_image {m n : Fir.Wasm.Module} {p : Plan}
    (img : Image m n p) (valid : validateModule m = .ok ())
    (fn : Fir.Wasm.Function) (checkLabels : List Fir.Wasm.LabelTarget)
    {body : List Instruction} {code : Wasm.Program} {flow : Flow}
    (hEmit : FirTalos.instructions m fn [] body = .ok code)
    (hChk : checkInstructions (fnCheckContextWithLabels m fn checkLabels) (some []) body = .ok flow) :
    checkInstructions (fnCheckContextWithLabels n fn checkLabels) (some []) body = .ok flow := by
  have hSame := checkInstructions_toOption_transport
    (checkAgreement_of_image img valid fn checkLabels) [] body hEmit (some [])
  rw [hChk] at hSame
  cases hR : checkInstructions (fnCheckContextWithLabels n fn checkLabels) (some []) body with
  | error _ => rw [hR] at hSame; cases hSame
  | ok flow' =>
      rw [hR] at hSame
      have hEq : flow = flow' := Option.some.inj hSame
      rw [hEq]

/-- Recover the lowered function in `m` for any `.code` declaration `d ∈ mod.program.decls`. -/
private theorem lowered_function_in_m
    {mod : Spec.Module} {m : Fir.Wasm.Module} {d : Spec.Decl} {body : Spec.Code}
    (_hChecked : Spec.checkModule .bits32 mod = true)
    (hLower : Fir.Wasm.lower mod.program = .ok m)
    (hValid : validateModule m = .ok ())
    (hMem : d ∈ mod.program.decls)
    (hCode : d.value = .code body) :
    ∃ idx fnSym,
      m.functions[idx]? = some fnSym ∧
      m.functions.findIdx? (·.name == d.name) = some idx ∧
      fnSym.name = d.name ∧
      lowerDeclWithClosureCandidates mod.program (cachedDeclarationNames mod.program) none d =
        .ok (some fnSym) := by
  obtain ⟨fnSym, hLowerDecl⟩ :=
    lower_success_has_code_row hLower hMem hCode
  have hFnMem : fnSym ∈ m.functions :=
    Fir.Compiler.Coverage.lower_success_emitted_function_member hLower hMem hLowerDecl
  have hFnName : fnSym.name = d.name := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hEq, _⟩ :=
      Fir.Compiler.Coverage.lowerDecl_code_success_fields hCode hLowerDecl
    exact hEq
  obtain ⟨idx, hIdxLt, hAt⟩ := Array.mem_iff_getElem.mp hFnMem
  have hSymAt : m.functions[idx]? = some fnSym := by
    rw [Array.getElem?_eq_getElem hIdxLt, hAt]
  have hNodup : (m.functions.toList.map (·.name)).Nodup := by
    have hDeclNd := declarationNames_nodup hValid
    rw [Array.toList_append, Array.toList_filterMap, Array.toList_map, List.nodup_append] at hDeclNd
    exact hDeclNd.2.1
  have hFindIdx : m.functions.findIdx? (·.name == d.name) = some idx := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨hIdxLt, by simp [hAt, hFnName], ?_⟩
    intro j hj hEq
    have hJName : m.functions[j].name = d.name := beq_iff_eq.mp hEq
    have hLen : idx < (m.functions.toList.map (·.name)).length := by simpa using hIdxLt
    have hLenJ : j < (m.functions.toList.map (·.name)).length := by simpa using Nat.lt_trans hj hIdxLt
    have hGetEq : (m.functions.toList.map (·.name))[j]'hLenJ =
        (m.functions.toList.map (·.name))[idx]'hLen := by
      simp [hAt, hFnName, hJName]
    have hEqJI : j = idx := (List.Nodup.getElem_inj_iff hNodup).mp hGetEq
    omega
  exact ⟨idx, fnSym, hSymAt, hFindIdx, hFnName, hLowerDecl⟩

/-- Every non-nullary `.code` declaration has its function row untouched in `n`
(`CachedExport.route m entries = .ok n`) and therefore admits a full
`GeneralInternalFuncEntry` on `artN`. -/
private theorem routed_internalFuncEntry_of_nonNullary
    {mod : Spec.Module} {entries : Array Name} {m n : Fir.Wasm.Module}
    {pre mid : AdaptedModule} {d : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hLower : Fir.Wasm.lower mod.program = .ok m)
    (hValid : validateModule m = .ok ())
    (hRouted : route m entries = .ok n)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (hMem : d ∈ mod.program.decls)
    (hCode : d.value = .code body)
    (hNonNullary : d.params ≠ #[])
    (hTy : ImpureType.ofExpr? d.type = some ty)
    (hNotVoid : ty ≠ .void) :
    Nonempty (GeneralInternalFuncEntry mod ⟨n, mid, hAdaptN⟩
      (cachedDeclarationNames mod.program) none d body) := by
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  have hValidN : validateModule n = .ok () := adapt_source_valid hAdaptN
  have img := (route_image hValid hRouted).1
  obtain ⟨idx, fnSym, hSymAtM, hFindIdxM, hFnName, hLowerDecl⟩ :=
    lowered_function_in_m hChecked hLower hValid hMem hCode
  have hIdxLtM : idx < m.functions.size := (Array.getElem?_eq_some_iff.mp hSymAtM).1
  have hBangM : m.functions[idx]! = fnSym := by
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hSymAtM]; rfl
  have hFoundD : mod.program.findDecl? d.name = some d :=
    findDecl_of_nameUnique_mem (Spec.checkModule_sound hChecked).typed.names hMem rfl
  have hUniqueParams := checkedModule_declarationParams_nodup hChecked hFoundD
  obtain ⟨hParamOrder, hCompiled⟩ := regular_lower hUniqueParams hCode hLowerDecl
  have hNotInit : d.name ∉ m.initializers := by
    intro hInInit
    have hP0 := (valid_initializer hValid hInInit hFindIdxM).1
    rw [hBangM] at hP0
    have hMapNil : d.params.toList.map (·.fvarId) = [] := by
      rw [← hParamOrder, hP0]; rfl
    have hLen0 : d.params.size = 0 := by
      have := congrArg List.length hMapNil; simpa using this
    exact hNonNullary (Array.eq_empty_of_size_eq_zero hLen0)
  have hRowOrig : (plan m entries).row idx = .original idx :=
    plan_unchanged hIdxLtM (.inl (by rwa [hBangM, hFnName]))
  have hIdxLtN : idx < n.functions.size := Nat.lt_of_lt_of_le hIdxLtM img.stable.size
  have hSymAtN : n.functions[idx]? = some fnSym := routed_row hValid hRouted hSymAtM (hFnName ▸ hNotInit)
  have hFindIdxN : n.functions.findIdx? (·.name == d.name) = some idx :=
    img.stable.index hFindIdxM
  have hNoImpN : findImportTarget? n (.declaration d.name) = none := by
    cases hImp : findImportTarget? n (.declaration d.name) with
    | none => rfl
    | some impIdx =>
        exfalso
        have hDeclNd := declarationNames_nodup hValidN
        rw [Array.toList_append, Array.toList_filterMap, Array.toList_map, List.nodup_append] at hDeclNd
        have hInFn : d.name ∈ n.functions.toList.map (·.name) :=
          List.mem_map.mpr ⟨fnSym, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hSymAtN), hFnName⟩
        obtain ⟨hImpLt, hImpEq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hImp
        have hInImp : d.name ∈ n.imports.toList.filterMap (·.declaration?) :=
          List.mem_filterMap.mpr ⟨n.imports[impIdx], Array.mem_toList_iff.mpr (Array.getElem_mem hImpLt),
            by simpa [findImportTarget?] using hImpEq⟩
        exact hDeclNd.2.2 d.name hInImp d.name hInFn rfl
  have hCallIdN : callIndex? n (.declaration d.name) = some (n.imports.size + idx) := by
    simp [callIndex?, hNoImpN, findFunctionTarget?, hFindIdxN]
  have hImpCountN : mid.wasmModule.imports.length = n.imports.size :=
    adapt_preserves_import_count hAdaptN
  have hNoWasmImpN : mid.wasmModule.imports[n.imports.size + idx]? = none :=
    List.getElem?_eq_none (by omega)
  obtain ⟨fOrig, hFuncAtM, hAdaptedM⟩ := (Tables.of_layout hValid layout).atIndex hIdxLtM
  rw [hBangM] at hAdaptedM
  have hDisp := route_dispatch hRouted (Tables.of_layout hValid layout) (Tables.of_adapt hAdaptN)
  have hFuncAtN : mid.wasmModule.funcs[idx]? = some fOrig := by
    rw [hDisp.lookup, Plan.lookup, hRowOrig]
    exact hFuncAtM
  have hAdaptedN : FirTalos.function n fnSym = .ok fOrig := by
    have hTr := function_transport fnSym.name
      (by rw [img.data]) (img.globalKinds hValid)
      (fun t i hi => img.stable.call t i hi) hAdaptedM
    simpa using hTr
  obtain ⟨calleeProg, hEmitN, hBodyEqN⟩ : ∃ calleeProg,
      instructions n fnSym [] fnSym.body = .ok calleeProg ∧
      fOrig.body = calleeProg ++ functionTerminal n fnSym := by
    have hAd := hAdaptedN
    unfold FirTalos.function at hAd
    cases hP : instructions n fnSym [] fnSym.body with
    | error _ => simp [hP, Bind.bind, Except.bind] at hAd
    | ok prog =>
        simp only [hP, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAd
        exact ⟨prog, rfl, by rw [← hAd]⟩
  obtain ⟨kRet, hFnRes, _⟩ :=
    lowerDeclWithClosureCandidates_resultKind_sound_not_void hCode hTy hNotVoid hLowerDecl
  obtain ⟨hP, _, hR⟩ := function_preserves_signature hAdaptedN
  have hNumParams : fOrig.numParams = d.params.size := by
    have hLenP : fnSym.params.size = d.params.size := by
      have := congrArg List.length hParamOrder; simpa using this
    simp [Wasm.Function.numParams, hP, hLenP]
  have hResLen : fOrig.results.length = 1 := by simp [hR, hFnRes]
  have hValN : ∃ flow, checkInstructions (fnCheckContext n fnSym) (some []) fnSym.body = .ok flow :=
    validateFunction_checked hValidN (Array.mem_of_getElem? hSymAtN)
  exact ⟨{
    idx := idx
    fnSym := fnSym
    fWasm := fOrig
    calleeProg := calleeProg
    nameEq := hFnName
    symAt := hSymAtN
    findIdx := hFindIdxN
    noImport := hNoImpN
    callId := hCallIdN
    noWasmImport := hNoWasmImpN
    funcAt := hFuncAtN
    lowered := hLowerDecl
    adaptedFn := hAdaptedN
    compiled := hCompiled
    emitted := hEmitN
    bodyEq := hBodyEqN
    paramOrder := hParamOrder
    numParams := hNumParams
    resultsLen := hResLen
    validated := hValN
  }⟩

/-- `OpenStepObligations.internalFunc?` for the routed pre-tail artifact `artN`. -/
private noncomputable def routed_internalFunc?
    {mod : Spec.Module} {entries : Array Name} {m n : Fir.Wasm.Module}
    {pre mid : AdaptedModule}
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hLower : Fir.Wasm.lower mod.program = .ok m)
    (hValid : validateModule m = .ok ())
    (hRouted : route m entries = .ok n)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid) :
    ∀ (d : Spec.Decl) (body : Spec.Code),
      d ∈ mod.program.decls → d.value = .code body →
      Option (GeneralInternalFuncEntry mod ⟨n, mid, hAdaptN⟩
        (cachedDeclarationNames mod.program) none d body) := by
  classical
  intro d body hMem hCode
  by_cases hNN : d.params ≠ #[]
  · by_cases hEx : ∃ ty, ImpureType.ofExpr? d.type = some ty ∧ ty ≠ .void
    · exact some (Classical.choice (routed_internalFuncEntry_of_nonNullary hChecked hLower hValid
        hRouted layout hAdaptN hMem hCode hNN hEx.choose_spec.1 hEx.choose_spec.2))
    · exact none
  · exact none

/-- A nonempty `.fap` call to a nullary declaration faults immediately at `Spec.bindParams`. -/
private theorem nullary_nonempty_fap_sourceFault
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0 initial reuse)
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    {calleeDecl : Spec.Decl}
    (hBody : st.body = .let d tail)
    (hVal : d.value = .fap callee args)
    (hEmptyArgs : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hNullary : calleeDecl.params = #[]) :
    Nonempty (GeneralStepOutcome st) := by
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hProg1 : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
    apply progress_of_runCode_or_fault hSrcAt
    simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
    exact noFail_bind (noFail_need _) fun _ =>
      noFail_bind (noFail_arrayMapM (noFail_scopeArg st.sc) args) fun _ =>
        noFail_pure _
  rcases hProg1 with ⟨next1, hStep1⟩ | hFault1
  · have hRun1 : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
        ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc (.let d tail) = .ok next1 := by
      unfold Spec.step Spec.advance at hStep1; dsimp only at hStep1
      cases hR : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
          ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc (.let d tail) with
      | error e => rw [hR] at hStep1; cases e <;> simp [Bind.bind, Except.bind] at hStep1
      | ok r =>
          rw [hR] at hStep1
          simp only [Bind.bind, Except.bind, pure, Except.pure, Sum.inr.injEq] at hStep1
          subst r; rfl
    simp only [Spec.runCode, Spec.evalLet, hVal] at hRun1
    obtain ⟨tDecl, _, hRun1⟩ := bind_success hRun1
    obtain ⟨rawVals, hRaw, hRun1⟩ := bind_success hRun1
    simp only [pure, Except.pure, Except.ok.injEq] at hRun1
    subst next1
    have hRawPos : 0 < rawVals.size := by
      have hSz : args.size = rawVals.size := by
        rw [Array.mapM_eq_mapM_toList] at hRaw
        cases hL : args.toList.mapM st.sc.arg with
        | error _ => simp [hL] at hRaw
        | ok zs =>
            simp only [hL, Functor.map, Except.map, Except.ok.injEq] at hRaw
            subst rawVals
            have go : ∀ (xs : List Spec.Arg) (ys : List (Spec.Value .bits32)),
                xs.mapM st.sc.arg = .ok ys → xs.length = ys.length := by
              intro xs; induction xs with
              | nil => intro ys h; simp [pure, Except.pure] at h; subst ys; rfl
              | cons _ _ ih =>
                  intro ys h; rw [List.mapM_cons] at h
                  obtain ⟨_, _, h⟩ := bind_success h
                  obtain ⟨vs, hVs, hEq⟩ := bind_success h
                  simp only [pure, Except.pure, Except.ok.injEq] at hEq
                  subst ys; simp [ih vs hVs]
            simpa using go args.toList zs hL
      simp only [Array.isEmpty, decide_eq_false_iff_not] at hEmptyArgs
      omega
    have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 1) =
        .inr ⟨.call callee rawVals, .bind st.sc d.fvarId tDecl tail :: st.sFrames, st.rt⟩ := by
      rw [Spec.atTime, hSrcAt]; exact hStep1
    have hBindFail : Spec.bindParams [] #[] rawVals = .error .invalid := by
      unfold Spec.bindParams Spec.ensure
      have hNe : 0 ≠ rawVals.size := by omega
      simp [hNe, Bind.bind, Except.bind]
    have hWrong2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 2) = .inl (.goesWrong st.rt.trace) := by
      rw [Spec.atTime, hAt1]
      unfold Spec.step Spec.advance Spec.invoke
      dsimp only
      rw [hFind]
      simp [Spec.need, hNullary, hBindFail, Bind.bind, Except.bind]
    exact ⟨.sourceFault (st.n + 2) st.rt.trace hWrong2 rfl (.other hAt1 trivial)⟩
  · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault1 rfl .here⟩

/-- A `.void`-typed internal `.code` callee cannot be called in a `.let` on `artN`
(its signature in `n` equals its signature in `m`, which has 0 results). -/
private theorem routed_voidCallee_impossible_at_let
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {m n : Fir.Wasm.Module} {mid : AdaptedModule}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    {calleeDecl : Spec.Decl} {calleeBody : Spec.Code}
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hLower : Fir.Wasm.lower mod.program = .ok m)
    (hValid : validateModule m = .ok ())
    (hRouted : route m entries = .ok n)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (st : SimStateRel mod entry ⟨n, mid, hAdaptN⟩ tables hosts services oracle tgt
      (cachedDeclarationNames mod.program) none CustomFrame budgetGuard input init am0 initial reuse)
    (hBody : st.body = .let d tail)
    (hVal : d.value = .fap callee args)
    (hEmptyArgs : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hCalleeCode : calleeDecl.value = .code calleeBody)
    (hCalleeVoid : ImpureType.ofExpr? calleeDecl.type = some .void) :
    False := by
  have hCalleeMem : calleeDecl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some hFind
  have hCalleeName : calleeDecl.name = callee := by
    simpa [Program.findDecl?] using Array.find?_some hFind
  obtain ⟨idx, fnSym, hSymAtM, hFindIdxM, hFnName, hLowerDecl⟩ :=
    lowered_function_in_m hChecked hLower hValid hCalleeMem hCalleeCode
  have hIdxLtM : idx < m.functions.size := (Array.getElem?_eq_some_iff.mp hSymAtM).1
  have hBangM : m.functions[idx]! = fnSym := by
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hSymAtM]; rfl
  -- `fnSym.results = #[]` since `calleeDecl.type` is `.void`
  have hResEmpty : fnSym.results = #[] := by
    obtain ⟨_, _, _, _, results, _, _, _, _, hResShape, _, _, hFnRes, _, _⟩ :=
      Fir.Compiler.Coverage.lowerDecl_code_success_fields hCalleeCode hLowerDecl
    have hAbi : Fir.Wasm.abiKind? calleeDecl.type = .ok none := by
      simpa [Fir.Wasm.impureTypeToAbiKind?] using
        Fir.Wasm.abiKind?_eq_impureType_ofExpr? calleeDecl.type .void hCalleeVoid
    have hEff : effectiveDeclarationResultKind? calleeDecl = none := by
      simp [effectiveDeclarationResultKind?, hAbi]
    rw [hEff] at hResShape
    have hRK : resultKinds calleeDecl.type = .ok #[] := by
      simp [resultKinds, hAbi, Bind.bind, Except.bind, pure, Except.pure]
    rw [hRK] at hResShape
    have hResEq : results = #[] := by simpa using hResShape.symm
    exact hFnRes.trans hResEq
  have img := (route_image hValid hRouted).1
  have hValidN : validateModule n = .ok () := adapt_source_valid hAdaptN
  -- Extract `.call (.declaration callee)` followed by `.localSet d.fvarId` in `st.code`
  have hComp := st.compiled; rw [hBody] at hComp
  have hCore := finishCompileResult_eq_ok_iff.mp hComp
  rw [compileCodeCore.eq_def] at hCore
  obtain ⟨valCode, hLetVal, hCore⟩ := compileM_lift_bind_ok hCore
  obtain ⟨restCode, _, hCore⟩ := compileM_bind_ok hCore
  have hCoreEq : valCode ++ [.localSet d.fvarId] ++ restCode = st.code :=
    Except.ok.inj (Option.some.inj hCore)
  have hValShape : ∃ argCode, valCode = argCode ++ [.call (.declaration callee)] := by
    unfold compileLetValue at hLetVal
    obtain ⟨rk, _, hLetVal⟩ := bind_success hLetVal
    simp only [hVal, hFind, hEmptyArgs, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] at hLetVal
    obtain ⟨⟨argCode, _⟩, _, hLetVal⟩ := bind_success hLetVal
    simp only [pure, Except.pure, Except.ok.injEq] at hLetVal
    exact ⟨argCode, hLetVal.symm⟩
  obtain ⟨argCode, rfl⟩ := hValShape
  -- Now `st.validated` checks `argCode ++ [.call (.declaration callee)] ++ [.localSet d.fvarId] ++ restCode`
  have hChk := st.validated
  rw [← hCoreEq, List.append_assoc, List.append_assoc, checkInstructions_append] at hChk
  obtain ⟨fArg, hChkArg, hChkAfter⟩ := bind_success hChk
  obtain ⟨fRest, hChkRest, _⟩ := bind_success hChkAfter
  rw [List.cons_append, List.nil_append] at hChkRest
  obtain ⟨fCall, fAfterCall, hChkCall, hChkSet, _⟩ := checkInstructions_cons_ok hChkRest
  -- `n.callSignature? (.declaration callee)` has empty results
  have hNoImpN : findImportTarget? n (.declaration callee) = none := by
    cases hImp : findImportTarget? n (.declaration callee) with
    | none => rfl
    | some impIdx =>
        exfalso
        have hDeclNd := declarationNames_nodup hValidN
        rw [Array.toList_append, Array.toList_filterMap, Array.toList_map,
          List.nodup_append] at hDeclNd
        have hIdxLtN : idx < n.functions.size :=
          Nat.lt_of_lt_of_le hIdxLtM img.stable.size
        have hNameN : n.functions[idx]!.name = callee := by
          rw [img.stable.names idx hIdxLtM, hBangM, hFnName, hCalleeName]
        have hInFn : callee ∈ n.functions.toList.map (·.name) := by
          refine List.mem_map.mpr ⟨n.functions[idx]!, ?_, hNameN⟩
          have hAtN : n.functions[idx]? = some n.functions[idx]! :=
            Array.getElem?_eq_some_getElem! _ _ hIdxLtN
          exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hAtN)
        obtain ⟨hImpLt, hImpEq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hImp
        have hInImp : callee ∈ n.imports.toList.filterMap (·.declaration?) :=
          List.mem_filterMap.mpr ⟨n.imports[impIdx], Array.mem_toList_iff.mpr (Array.getElem_mem hImpLt),
            by simpa [findImportTarget?] using hImpEq⟩
        exact hDeclNd.2.2 callee hInImp callee hInFn rfl
  have hSigM : m.callSignature? (.declaration callee) = some fnSym.signature := by
    have hNoImpM : findImportTarget? m (.declaration callee) = none := by
      simpa [findImportTarget?, img.stable.imports] using hNoImpN
    have hFindM' : m.functions.find? (·.name == callee) = some fnSym := by
      rw [← hCalleeName]
      have hMemF := Array.mem_of_getElem? hSymAtM
      cases hF : m.functions.find? (·.name == calleeDecl.name) with
      | none =>
          exfalso
          have hNo := Array.find?_eq_none.mp hF fnSym hMemF
          simp [hFnName] at hNo
      | some fn' =>
          have hFn'Mem := Array.mem_of_find?_eq_some hF
          have hFn'Name : fn'.name = calleeDecl.name :=
            beq_iff_eq.mp (Array.find?_some (p := fun (x : Fir.Wasm.Function) => x.name == calleeDecl.name) hF)
          obtain ⟨j, hj, hAtJ⟩ := Array.mem_iff_getElem.mp hFn'Mem
          have hNd := declarationNames_nodup hValid
          rw [Array.toList_append, Array.toList_filterMap, Array.toList_map,
            List.nodup_append] at hNd
          have hLenJ : j < (m.functions.toList.map (·.name)).length := by simpa using hj
          have hLenI : idx < (m.functions.toList.map (·.name)).length := by simpa using hIdxLtM
          have hEqJI : j = idx := by
            have hAtIdx : m.functions[idx] = fnSym := by
              rw [← Option.some.inj (hSymAtM.symm.trans (Array.getElem?_eq_getElem hIdxLtM))]
            have hMapEq : (m.functions.toList.map (·.name))[j]'hLenJ =
                (m.functions.toList.map (·.name))[idx]'hLenI := by
              rw [List.getElem_map, List.getElem_map, Array.getElem_toList, Array.getElem_toList,
                hAtJ, hAtIdx, hFn'Name, hFnName]
            exact (List.Nodup.getElem_inj_iff hNd.2.1).mp hMapEq
          subst j
          have hAtIdx : m.functions[idx] = fnSym := by
            rw [← Option.some.inj (hSymAtM.symm.trans (Array.getElem?_eq_getElem hIdxLtM))]
          rw [hAtJ] at hAtIdx; rw [hAtIdx]
    have hImpFindNone : m.imports.find? (fun imp => imp.declaration? == some callee) = none := by
      rw [Array.find?_eq_none]
      intro imp hImpMem
      by_contra hTrue
      have hMatch : (imp.declaration? == some callee) = true := by simpa using hTrue
      have hIsSome : (findImportTarget? m (.declaration callee)).isSome = true := by
        unfold findImportTarget?
        rw [Array.findIdx?_isSome]
        exact Array.any_eq_true'.mpr ⟨imp, hImpMem, by simpa using hMatch⟩
      rw [hNoImpM] at hIsSome; simp at hIsSome
    simp [Fir.Wasm.Module.callSignature?, hImpFindNone, hFindM']
  have hCallIdxM : callIndex? m (.declaration callee) = some (m.imports.size + idx) := by
    have hNoImpM : findImportTarget? m (.declaration callee) = none := by
      simpa [findImportTarget?, img.stable.imports] using hNoImpN
    rw [callIndex?, hNoImpM]
    simp [findFunctionTarget?, ← hCalleeName, hFindIdxM]
  have hSigN : n.callSignature? (.declaration callee) = some fnSym.signature := by
    rw [← (img.stable.call (.declaration callee) (m.imports.size + idx) hCallIdxM).2]
    exact hSigM
  -- Recover `argCode` length and push-only shape from `compileDeclarationArguments`
  have hArgProps : argCode.length = calleeDecl.params.size ∧
      ∀ i ∈ argCode, (∃ f, i = .localGet f) ∨ (∃ k v, i = .i32Const k v) := by
    unfold compileLetValue at hLetVal
    obtain ⟨rk, _, hLetVal⟩ := bind_success hLetVal
    simp only [hVal, hFind, hEmptyArgs, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hLetVal
    obtain ⟨⟨argCode', kinds'⟩, hDeclArgs, hEqAC⟩ := bind_success hLetVal
    simp only [pure, Except.pure, Except.ok.injEq] at hEqAC
    have hArgEq : argCode = argCode' := (List.append_inj_left' hEqAC rfl).symm
    subst hArgEq
    unfold compileDeclarationArguments at hDeclArgs
    split at hDeclArgs
    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hDeclArgs
    · rename_i hSzEq
      have hSz : args.size = calleeDecl.params.size := by
        simpa [bne_iff_ne] using hSzEq
      rw [← Array.foldlM_toList] at hDeclArgs
      have hOneArg : ∀ (param : Spec.Param) (arg : Spec.Arg) (comp : List Instruction) (act : AbiKind),
          compileDeclarationArgument st.ctx param arg = .ok (comp, act) →
          comp.length = 1 ∧ ∀ i ∈ comp, (∃ f, i = .localGet f) ∨ (∃ k v, i = .i32Const k v) := by
        intro param arg comp act hCA
        unfold compileDeclarationArgument at hCA
        obtain ⟨⟨c0, a0⟩, hArg, hCA⟩ := bind_success hCA
        obtain ⟨optK, _, hCA⟩ := bind_success hCA
        cases optK with
        | none =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCA
            rw [← hCA.1]
            exact ⟨rfl, fun i hi => by simp at hi; subst i; exact .inr ⟨_, _, rfl⟩⟩
        | some _ =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCA
            rw [← hCA.1]
            unfold compileArg at hArg
            cases arg with
            | erased =>
                simp only [Except.ok.injEq, Prod.mk.injEq] at hArg
                rw [← hArg.1]
                exact ⟨rfl, fun i hi => by simp at hi; subst i; exact .inr ⟨_, _, rfl⟩⟩
            | type _ h => nomatch h
            | fvar fv =>
                cases hLk : findLocalKind? st.ctx.localKinds fv with
                | none => simp [hLk] at hArg
                | some _ =>
                    simp only [hLk, Except.ok.injEq, Prod.mk.injEq] at hArg
                    rw [← hArg.1]
                    exact ⟨rfl, fun i hi => by simp at hi; subst i; exact .inl ⟨_, rfl⟩⟩
      have go : ∀ (pairs : List (Spec.Param × Spec.Arg))
          (acc out : List Instruction × Array AbiKind),
          pairs.foldlM (fun acc p => do
            let expected ← checkedDeclarationParamKind st.ctx.program calleeDecl p.fst
            let (argument, actual) ← compileDeclarationArgument st.ctx p.fst p.snd
            unless actual.leanCompatible expected do
              throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
            return (acc.fst ++ argument, acc.snd.push actual)) acc = .ok out →
          (∀ i ∈ acc.1, (∃ f, i = .localGet f) ∨ (∃ k v, i = .i32Const k v)) →
          out.1.length = acc.1.length + pairs.length ∧
          ∀ i ∈ out.1, (∃ f, i = .localGet f) ∨ (∃ k v, i = .i32Const k v) := by
        intro pairs
        induction pairs with
        | nil =>
            intro acc out hF hAcc
            simp [pure, Except.pure] at hF; subst out; exact ⟨by simp, hAcc⟩
        | cons pr rest ihP =>
            intro acc out hF hAcc
            rw [List.foldlM_cons] at hF
            obtain ⟨midAcc, hStep, hRestF⟩ := bind_success hF
            obtain ⟨expK, _, hStep⟩ := bind_success hStep
            obtain ⟨⟨comp, act⟩, hCompArg, hStep⟩ := bind_success hStep
            dsimp only at hStep
            split at hStep
            · simp only [pure, Except.pure, Except.ok.injEq] at hStep
              subst midAcc
              have hC1 := hOneArg pr.1 pr.2 comp act hCompArg
              obtain ⟨hLenO, hMemO⟩ := ihP _ out hRestF (fun i hi => by
                rcases List.mem_append.mp hi with hA | hC
                · exact hAcc i hA
                · exact hC1.2 i hC)
              exact ⟨by simp [hLenO, hC1.1]; omega, hMemO⟩
            · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hStep
      obtain ⟨hL, hM⟩ := go (calleeDecl.params.zip args).toList ([], #[]) (argCode, kinds')
        hDeclArgs (fun _ h => nomatch h)
      have hZipLen : (calleeDecl.params.zip args).toList.length = calleeDecl.params.size := by
        simp [hSz]
      exact ⟨by rw [hL, hZipLen]; simp, hM⟩
  -- Every push-only sequence preserves `some` fallthrough and increases stack height by its length
  have hPushLen : ∀ (xs : List Instruction) (ctx' : Fir.Wasm.CheckContext)
      (st0 : List AbiKind) (fl : Flow),
      (∀ i ∈ xs, (∃ f, i = .localGet f) ∨ (∃ k v, i = .i32Const k v)) →
      checkInstructions ctx' (some st0) xs = .ok fl →
      ∃ st1, fl.fallthrough = some st1 ∧ st1.length = st0.length + xs.length := by
    intro xs
    induction xs with
    | nil =>
        intro ctx' st0 fl _ hC
        simp [checkInstructions, pure, Except.pure] at hC
        subst fl; exact ⟨st0, rfl, by simp⟩
    | cons i rest ih =>
        intro ctx' st0 fl hAll hC
        obtain ⟨fl1, fl2, hC1, hCRest, rfl⟩ := checkInstructions_cons_ok hC
        have hStep1 : ∃ k, fl1.fallthrough = some (st0 ++ [k]) := by
          rcases hAll i List.mem_cons_self with ⟨f, rfl⟩ | ⟨k, v, rfl⟩
          · unfold checkInstruction at hC1
            cases hLk : ctx'.localKind? f with
            | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at hC1
            | some k =>
                simp only [hLk, pure, Except.pure, Except.ok.injEq, Option.map_some] at hC1
                subst fl1; exact ⟨k, rfl⟩
          · unfold checkInstruction at hC1
            split at hC1
            · simp only [pure, Except.pure, Except.ok.injEq, Option.map_some] at hC1
              subst fl1; exact ⟨k, rfl⟩
            · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hC1
        obtain ⟨k, hFl1⟩ := hStep1
        rw [hFl1] at hCRest
        obtain ⟨st2, hFl2, hLen2⟩ := ih ctx' (st0 ++ [k]) fl2
          (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) hCRest
        exact ⟨st2, hFl2, by simp at hLen2 ⊢; omega⟩
  obtain ⟨stArg, hFallArg, hStArgLen⟩ := hPushLen argCode _ [] fArg hArgProps.2 hChkArg
  have hUniqueP := checkedModule_declarationParams_nodup hChecked (hCalleeName ▸ hFind)
  obtain ⟨hPOrd, _⟩ := regular_lower hUniqueP hCalleeCode hLowerDecl
  have hFnPLen : fnSym.signature.params.toList.length = calleeDecl.params.size := by
    have h1 := congrArg List.length hPOrd
    simp [Fir.Wasm.Function.signature] at h1 ⊢
    exact h1
  have hStackLen : stArg.length = fnSym.signature.params.toList.length := by
    rw [hFnPLen, ← hArgProps.1]; simpa using hStArgLen
  -- Evaluate `checkInstruction` on `.call (.declaration callee)`
  have hCtxSig : (fnCheckContextWithLabels n st.fn st.checkLabels).callSignature?
      (.declaration callee) = some fnSym.signature := by
    simp only [fnCheckContextWithLabels, fnCheckContext, Fir.Wasm.validationContext,
      Fir.Wasm.CheckContext.callSignature?]
    rw [FirTalos.ValidateLaws.checkIndex_callSignature_eq n (.declaration callee)]
    exact hSigN
  rw [hFallArg] at hChkCall
  unfold checkInstruction at hChkCall
  rw [hCtxSig] at hChkCall
  dsimp only at hChkCall
  obtain ⟨stackOpt, hMapM, hCallEq⟩ := bind_success hChkCall
  simp only [pure, Except.pure, Except.ok.injEq] at hCallEq
  simp only [Option.mapM, Bind.bind, Except.bind] at hMapM
  cases hPop : popKinds (fnCheckContextWithLabels n st.fn st.checkLabels).function.name
      stArg fnSym.signature.params.toList with
  | error _ => simp [hPop] at hMapM
  | ok remStack =>
      simp only [hPop, pure, Except.pure, Functor.map, Except.map, Except.ok.injEq] at hMapM
      have hRemNil : remStack = [] := by
        unfold popKinds at hPop
        have hNotLt : ¬ stArg.length < fnSym.signature.params.toList.length := by omega
        simp only [hNotLt, ↓reduceIte] at hPop
        split at hPop
        · simp only [pure, Except.pure, Except.ok.injEq] at hPop
          rw [← hPop, hStackLen, Nat.sub_self, List.take_zero]
        · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hPop
      have hFallCall : fCall.fallthrough = some [] := by
        rw [← hCallEq, ← hMapM, hRemNil]
        simp [Fir.Wasm.Function.signature, hResEmpty]
      -- Now `.localSet d.fvarId` underflows on `some []`!
      rw [hFallCall] at hChkSet
      obtain ⟨fSet, _, hChkSet1, _, _⟩ := checkInstructions_cons_ok hChkSet
      unfold checkInstruction at hChkSet1
      cases hLk : (fnCheckContextWithLabels n st.fn st.checkLabels).localKind? d.fvarId with
      | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at hChkSet1
      | some k =>
          simp only [hLk, Option.mapM, popKinds, List.length_nil, List.length_cons,
            Nat.zero_lt_succ, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
            Functor.map, Except.map, Bind.bind, Except.bind] at hChkSet1
          cases hChkSet1

/-- Polymorphic erased-call entry helper over any `art : HostedArtifact`,
avoiding unfolding concrete `adapt` proofs during `whnf`. -/
private theorem erasedCall_fallback_of_entry
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    {calleeDecl : Spec.Decl} {calleeBody : Spec.Code} {tDecl calleeTy : ImpureType}
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      (cachedDeclarationNames mod.program) none
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program) none)
      budgetGuard input init am0 initial reuse)
    (hMem : calleeDecl ∈ mod.program.decls) (hCode : calleeDecl.value = .code calleeBody)
    (hEntry : GeneralInternalFuncEntry mod art (cachedDeclarationNames mod.program) none calleeDecl calleeBody)
    (hBody : st.body = .let d tail) (hVal : d.value = .fap callee args)
    (hEmptyArgs : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hReg : (mod.metaOf callee).initClass = .regular)
    (hTyDecl : ImpureType.ofExpr? d.type = some tDecl)
    (hCalleeTy : ImpureType.ofExpr? calleeDecl.type = some calleeTy)
    (_hLetVoid : tDecl ≠ .void) (hCalleeVoid : calleeTy ≠ .void)
    (hEv : tDecl = .erased ∨ calleeTy = .erased) :
    Nonempty (GeneralStepOutcome st) := by
  have hChecked : Spec.checkModule .bits32 mod = true := accepted.start.1
  have hValidA : validateModule art.symbolic = .ok () := adapt_source_valid art.adaptedFromSource
  have hAlign : ∀ ky,
      findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some ky →
      (tDecl = .erased ↔ ky = .erased) := fun ky hKy =>
    callerLetErasedAlign_of_lowerDecl hChecked st.declMem st.declCode st.lowered
      (hBody ▸ st.bodySub) hVal hTyDecl hKy
  have hIff := erased_type_iff_of_entry hValidA st hCode hEntry hBody hVal hEmptyArgs
    hFind hTyDecl hCalleeTy hCalleeVoid hAlign
  have hBothEr : tDecl = .erased ∧ calleeTy = .erased := by
    rcases hEv with hE | hE
    · exact ⟨hE, hIff.mp hE⟩
    · exact ⟨hIff.mpr hE, hE⟩
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hProducer : Spec.RC.KeptProducer mod st.sc d true :=
    checked_representation accepted entryArgs owned admissible hSrcAt
  simp only [Spec.RC.KeptProducer, hVal] at hProducer
  exact erasedCall_enter_obligation accepted hChecked hValidA
    (generalFrameV2_pushesErasedBind mod art (cachedDeclarationNames mod.program) none)
    st hMem hCode hEntry hBody hVal hEmptyArgs hFind hReg
    (hBothEr.1 ▸ hTyDecl) (hBothEr.2 ▸ hCalleeTy)
    (fun i p a hP hA hEr => named_erased_argument hProducer.1 hFind hP hA hEr)

/-- Discharges `OpenStepObligations.internalCallFallback` on the routed pre-tail artifact `artN`. -/
private theorem routed_internalCallFallback_obligation
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {m n : Fir.Wasm.Module} {pre mid : AdaptedModule}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (hLower : Fir.Wasm.lower mod.program = .ok m)
    (hValid : validateModule m = .ok ())
    (hRouted : route m entries = .ok n)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base) :
    let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
    ∀ (st : SimStateRel mod entry artN tables hosts services oracle tgt
        (cachedDeclarationNames mod.program) none
        (GeneralFrameV2 mod artN (cachedDeclarationNames mod.program) none)
        budgetGuard input init am0 initial reuse)
      (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
      (calleeDecl : Spec.Decl) (calleeBody : Spec.Code)
      (hMem : calleeDecl ∈ mod.program.decls) (hCode : calleeDecl.value = .code calleeBody),
      st.body = .let d tail → d.value = .fap callee args → args.isEmpty = false →
      mod.program.findDecl? callee = some calleeDecl →
      (routed_internalFunc? accepted.start.1 hLower hValid hRouted layout hAdaptN
          calleeDecl calleeBody hMem hCode = none ∨
        (mod.metaOf callee).initClass ≠ .regular ∨
        (∃ t, ImpureType.ofExpr? d.type = some t ∧ (t = .erased ∨ t = .void)) ∨
        (∃ t, ImpureType.ofExpr? calleeDecl.type = some t ∧ (t = .erased ∨ t = .void))) →
      Nonempty (GeneralStepOutcome st) := by
  dsimp only
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  have hChecked : Spec.checkModule .bits32 mod = true := accepted.start.1
  intro st d callee args tail calleeDecl calleeBody hMem hCode hBody hVal hEmptyArgs hFind hFall
  by_cases hReg : (mod.metaOf callee).initClass = .regular
  · by_cases hNullary : calleeDecl.params = #[]
    · exact nullary_nonempty_fap_sourceFault st hBody hVal hEmptyArgs hFind hNullary
    · obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
      obtain ⟨tDecl, _, hTyDecl, _, _⟩ := check_let_tail_dc' hChk0
      obtain ⟨calleeTy, _, hCalleeTy, _, _⟩ :=
        (Spec.checkModule_sound hChecked).typed.declarations calleeDecl hMem
      by_cases hLetVoid : tDecl = .void
      · exact False.elim (voidLet_fap_impossible st hBody hVal (hLetVoid ▸ hTyDecl))
      · by_cases hCalleeVoid : calleeTy = .void
        · exact False.elim (routed_voidCallee_impossible_at_let hChecked hLower hValid hRouted
            hAdaptN st hBody hVal hEmptyArgs hFind hCode (hCalleeVoid ▸ hCalleeTy))
        · obtain ⟨hEntry⟩ := routed_internalFuncEntry_of_nonNullary hChecked hLower hValid
            hRouted layout hAdaptN hMem hCode hNullary hCalleeTy hCalleeVoid
          have hEv : tDecl = .erased ∨ calleeTy = .erased := by
            rcases hFall with hNone | hNR | ⟨t, ht, hE⟩ | ⟨t, ht, hE⟩
            · exfalso
              have hNotNone : routed_internalFunc? hChecked hLower hValid hRouted layout hAdaptN
                  calleeDecl calleeBody hMem hCode ≠ none := by
                unfold routed_internalFunc?
                simp [hNullary, hCalleeTy, hCalleeVoid]
              exact hNotNone hNone
            · exact False.elim (hNR hReg)
            · have hEq : t = tDecl := Option.some.inj (ht.symm.trans hTyDecl)
              subst t
              exact hE.elim .inl (fun hV => False.elim (hLetVoid hV))
            · have hEq : t = calleeTy := Option.some.inj (ht.symm.trans hCalleeTy)
              subst t
              exact hE.elim .inr (fun hV => False.elim (hCalleeVoid hV))
          exact erasedCall_fallback_of_entry (art := artN) accepted admissible entryArgs owned
            st hMem hCode hEntry hBody hVal hEmptyArgs hFind hReg hTyDecl hCalleeTy
            hLetVoid hCalleeVoid hEv
  · exact nonRegular_fap_sourceFault accepted.start st hBody hVal hEmptyArgs hFind hReg

/-- Discharges `OpenStepObligations.cachedCall` on the routed pre-tail artifact `artN`
for BOTH unrouted internal lazy constants (3 target steps → `GeneralFrameV2.cacheBind`)
AND routed internal lazy constants (6 target steps → `GeneralFrameV2.cacheNested`). -/
private theorem routed_coldCall_obligation
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {m n : Fir.Wasm.Module} {pre mid : AdaptedModule}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (hLower : Fir.Wasm.lower mod.program = .ok m)
    (hValid : validateModule m = .ok ())
    (hRouted : route m entries = .ok n)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base) :
    let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
    ∀ (st : SimStateRel mod entry artN tables hosts services oracle tgt
        (cachedDeclarationNames mod.program) none
        (GeneralFrameV2 mod artN (cachedDeclarationNames mod.program) none)
        budgetGuard input init am0 initial reuse)
      (d : LCNF.LetDecl .impure) (callee : Name) (tail : Spec.Code),
      st.body = .let d tail → d.value = .fap callee #[] →
      st.rt.globals.lookup callee = none →
      Nonempty (GeneralStepOutcome st) := by
  classical
  dsimp only
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  have hChecked : Spec.checkModule .bits32 mod = true := accepted.start.1
  have hValidN : validateModule n = .ok () := adapt_source_valid hAdaptN
  have img := (route_image hValid hRouted).1
  have hDisp := route_dispatch hRouted (Tables.of_layout hValid layout) (Tables.of_adapt hAdaptN)
  have hShallow := shallowPlan_plan m entries
  intro st d callee tail hBody hVal hMiss
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hComp := st.compiled; rw [hBody] at hComp
  have hHyg := st.hygiene; rw [hBody] at hHyg
  simp only [ImpureHygiene.codeBinders] at hHyg
  obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
  obtain ⟨tDecl, g', hTyDecl, _, hChkRest⟩ := check_let_tail_dc' hChk0
  obtain ⟨calleeDecl, kind, slot, evalId, setId, dest, rest, last, restFlow,
      found, nullary, result, index, evalCall, setCall, localLookup,
      ⟨destKind, findKind, compatible⟩, restCompiled, restEmitted,
      shape, tailValid, branches⟩ :=
    cachedCall_validated_continuation (ctx := st.ctx) (mod := mod)
      rfl hVal hComp st.emitted st.nodup st.validated
  have selected := st.cacheLayout.rows callee calleeDecl kind slot found result index
  have hProducer : Spec.RC.KeptProducer mod st.sc d true :=
    checked_representation (input := input) accepted entryArgs owned admissible hSrcAt
  simp only [Spec.RC.KeptProducer, hVal] at hProducer
  obtain ⟨constantBody, kept⟩ := hProducer.2 trivial
  obtain ⟨constantDecl, calleeBody, constantFound, calleeCode, classCase⟩ := constantBody
  have sameDecl : constantDecl = calleeDecl := Option.some.inj (constantFound.symm.trans found)
  subst constantDecl
  have hCalleeMem : calleeDecl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have hCalleeName : calleeDecl.name = callee := by simpa using Array.find?_some found
  have hNullary : calleeDecl.params = #[] :=
    Array.eq_empty_of_size_eq_zero (by simpa [Array.isEmpty] using nullary)
  obtain ⟨calleeTy, gCallee, hCalleeTy, _, hCalleeCheck⟩ :=
    (Spec.checkModule_sound hChecked).typed.declarations calleeDecl hCalleeMem
  rw [calleeCode] at hCalleeCheck
  -- Recover the original lowered evaluator `fnSym` and adapted `fOrig` in `m`/`pre`
  obtain ⟨cIdx, fnSym, hSymAtM, hFindIdxM, hFnName, hLowerDecl⟩ :=
    lowered_function_in_m hChecked hLower hValid hCalleeMem calleeCode
  have hCIdxLtM : cIdx < m.functions.size := (Array.getElem?_eq_some_iff.mp hSymAtM).1
  have hBangM : m.functions[cIdx]! = fnSym := by
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hSymAtM]; rfl
  obtain ⟨fOrig, hFuncAtM, hAdaptedM⟩ := (Tables.of_layout hValid layout).atIndex hCIdxLtM
  rw [hBangM] at hAdaptedM
  have hAdaptedN : FirTalos.function n fnSym = .ok fOrig := by
    have hTr := function_transport fnSym.name
      (by rw [img.data]) (img.globalKinds hValid)
      (fun t i hi => img.stable.call t i hi) hAdaptedM
    simpa using hTr
  obtain ⟨hResults, hRetSound⟩ :=
    lowerCode_effective_result_kind_sound calleeCode hCalleeTy result hLowerDecl
  have hUniqueP := checkedModule_declarationParams_nodup hChecked found
  obtain ⟨hParamOrder, hEvalCompiledRaw⟩ := regular_lower hUniqueP calleeCode hLowerDecl
  have hEvalCompiled : compileCode
      { program := mod.program, localKinds := fnSym.params.toList ++ fnSym.locals.toList,
        joins := [], cachedDeclarations := cachedDeclarationNames mod.program,
        closureCandidates? := none } calleeBody = .ok fnSym.body := by
    simpa [entryContext] using hEvalCompiledRaw
  obtain ⟨calleeProg, hEmitM, hEmitN, hWasmParams, hWasmRes, hBodyEqN⟩ :
      ∃ calleeProg,
        instructions m fnSym [] fnSym.body = .ok calleeProg ∧
        instructions n fnSym [] fnSym.body = .ok calleeProg ∧
        fOrig.params = [] ∧
        fOrig.results = [abiKind kind] ∧
        fOrig.body = calleeProg ++ functionTerminal n fnSym := by
    have hAdM := hAdaptedM
    unfold FirTalos.function at hAdM
    cases hPM : instructions m fnSym [] fnSym.body with
    | error _ => simp [hPM, Bind.bind, Except.bind] at hAdM
    | ok prog =>
        have hPN : instructions n fnSym [] fnSym.body = .ok prog := by
          simpa using instructions_transport fnSym.name
            (fun t i hi => img.stable.call t i hi) [] fnSym.body hPM
        have hTermEq : functionTerminal m fnSym = functionTerminal n fnSym := by
          simpa using functionTerminal_transport fnSym.name
            (by rw [img.data]) (img.globalKinds hValid)
            (fun t i hi => img.stable.call t i hi) hPM
        simp only [hPM, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdM
        have hParamsNil : fnSym.params.toList = [] := by
          have hMapNil : fnSym.params.toList.map Prod.fst = [] := by
            simpa [hNullary] using hParamOrder
          cases hP : fnSym.params.toList with
          | nil => rfl
          | cons _ _ => simp [hP] at hMapNil
        refine ⟨prog, rfl, hPN, ?_, ?_, ?_⟩
        · rw [← hAdM]; simp [hParamsNil]
        · rw [← hAdM]; simp [hResults]
        · rw [← hAdM, hTermEq]
  have hNodupC : ((fnSym.params.toList ++ fnSym.locals.toList).map fun r => r.fst.name).Nodup :=
    validateFunction_localsNodup hValid (Array.mem_of_getElem? hSymAtM)
  obtain ⟨calleeFlow, hValM⟩ := validateFunction_checked hValid (Array.mem_of_getElem? hSymAtM)
  have hValN : checkInstructions (fnCheckContextWithLabels n fnSym []) (some []) fnSym.body =
      .ok calleeFlow :=
    checkInstructions_transport_of_image img hValid fnSym [] hEmitM hValM
  have hArgsRelEmpty : TraceRel (SpecValueRel st.am)
      (#[] : Array ConcreteValue) (#[] : Array (Spec.Value .bits32)) :=
    ⟨rfl, fun i hi _ => by simp at hi⟩
  have hLocalsImg : Nonempty (LocalImage st.am ({ env := [], result := some calleeTy } : Spec.Scope .bits32)
      (fun _ => True) fnSym (fOrig.toLocals [])) := by
    have hImg := callee_entry_locals (am := st.am) (ty := calleeTy) (cs := []) (bs := [])
      hParamOrder hUniqueP (by simp [hNullary]) hArgsRelEmpty hAdaptedN
    simpa [hNullary, Fir.LeanIR.Spec.RC.pairs] using hImg
  obtain ⟨localsImage⟩ := hLocalsImg
  have hLocalsKS : KindSound (fnSym.params.toList ++ fnSym.locals.toList)
      ({ env := [], result := some calleeTy } : Spec.Scope .bits32) := by
    intro x v k hGet _; simp [Spec.Scope.get, Spec.need] at hGet
  have hCalleeHyg : ImpureHygiene.BinderNamesUnique
      (([] : List FVarId) ++ ([] : List FVarId) ++ ImpureHygiene.codeBinders calleeBody) := by
    have hDeclHyg := Array.all_eq_true_iff_forall_mem.mp
      (Spec.checkModule_sound hChecked).typed.hygiene calleeDecl hCalleeMem
    have hBNU := ImpureHygiene.declHygienic_binderNamesUnique hDeclHyg
    simpa [ImpureHygiene.declBinders, ImpureHygiene.paramIds, hNullary, calleeCode] using hBNU
  let slotRef : CacheSlotRef artN callee slot kind setId := ⟨selected, setCall⟩
  have emptySlot := st.cachesRel.slot_miss selected hMiss
  have hAtColdGuard : atTime (returnMachine (readInstance artN init) (services.trap tgt)
      artN.adapted.wasmModule hosts.env) initial st.time =
      .inr ⟨st.store, .running st.ls
        ((cacheGuardProgram slot evalId setId ++ [.localSet dest] ++ last) ++ st.outer),
        st.curLabels ++ st.restWasm⟩ := by
    have hAt := st.targetAt
    rw [shape] at hAt
    simpa [List.append_assoc] using hAt
  -- Connect `evalId` to `n.imports.size + cIdx`
  have hFindIdxN : n.functions.findIdx? (·.name == callee) = some cIdx := by
    rw [← hCalleeName]; exact img.stable.index hFindIdxM
  have hEvalIdEq : evalId = n.imports.size + cIdx := by
    unfold callIndex? at evalCall
    cases hImp : findImportTarget? n (.declaration callee) with
    | some impIdx =>
        exfalso
        have hDeclNd := declarationNames_nodup hValidN
        rw [Array.toList_append, Array.toList_filterMap, Array.toList_map, List.nodup_append] at hDeclNd
        have hIdxLtN : cIdx < n.functions.size := Nat.lt_of_lt_of_le hCIdxLtM img.stable.size
        have hNameN : n.functions[cIdx]!.name = callee := by
          rw [img.stable.names cIdx hCIdxLtM, hBangM, hFnName, hCalleeName]
        have hInFn : callee ∈ n.functions.toList.map (·.name) := by
          refine List.mem_map.mpr ⟨n.functions[cIdx]!, ?_, hNameN⟩
          exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? (Array.getElem?_eq_some_getElem! _ _ hIdxLtN))
        obtain ⟨hImpLt, hImpEq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hImp
        have hInImp : callee ∈ n.imports.toList.filterMap (·.declaration?) :=
          List.mem_filterMap.mpr ⟨n.imports[impIdx], Array.mem_toList_iff.mpr (Array.getElem_mem hImpLt),
            by simpa [findImportTarget?] using hImpEq⟩
        exact hDeclNd.2.2 callee hInImp callee hInFn rfl
    | none =>
        simpa [hImp, findFunctionTarget?, hFindIdxN] using evalCall.symm
  have hImpCountN : mid.wasmModule.imports.length = n.imports.size :=
    adapt_preserves_import_count hAdaptN
  have hNoWasmImp : mid.wasmModule.imports[evalId]? = none :=
    List.getElem?_eq_none (by omega)
  have hSubIdx : evalId - mid.wasmModule.imports.length = cIdx := by omega
  -- Step 1–2 of the inline cache guard: reach `.call evalId :: cachePublishProg setId slot`
  have hAfterGuard2 : atTime (returnMachine (readInstance artN init) (services.trap tgt)
      artN.adapted.wasmModule hosts.env) initial (st.time + 2) =
      .inr ⟨st.store, .running st.ls (.call evalId :: cachePublishProg setId slot),
        .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
        (st.curLabels ++ st.restWasm)⟩ := by
    have hGuardShape : atTime (returnMachine (readInstance artN init) (services.trap tgt)
        artN.adapted.wasmModule hosts.env) initial st.time =
        .inr ⟨st.store, .running st.ls
          (.globalGet (2 * slot) ::
            .iff 0 0 [] (.call evalId :: cachePublishProg setId slot) ::
            .globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)),
          st.curLabels ++ st.restWasm⟩ := by
      simpa [cacheGuardProgram, cachePublishProg, List.append_assoc] using hAtColdGuard
    have hStep1 : atTime (returnMachine (readInstance artN init) (services.trap tgt)
        artN.adapted.wasmModule hosts.env) initial (st.time + 1) =
        .inr ⟨st.store, .running { st.ls with values := [.i32 0] }
          (.iff 0 0 [] (.call evalId :: cachePublishProg setId slot) ::
            .globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)),
          st.curLabels ++ st.restWasm⟩ := by
      rw [atTime_succ, hGuardShape]
      simpa [st.emptyStack] using
        (cache_atomic_get (isAtomic := hostedAtomic)
          (fun s : Wasm.Store Host => s.host.runtime.trace)
          (readReturn (readInstance artN init))
          (classifyHeapTrap (viewEvents id) (services.trap tgt))
          artN.adapted.wasmModule hosts.env (locals := st.ls)
          (rest := .iff 0 0 [] (.call evalId :: cachePublishProg setId slot) ::
            .globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer))
          (frames := st.curLabels ++ st.restWasm) (n := st.time) rfl emptySlot.flag)
    rw [show st.time + 2 = (st.time + 1) + 1 by omega, atTime_succ, hStep1]
    cases hLs : st.ls with
    | mk ps ls vals =>
        have hValsNil : vals = [] := by simpa [hLs] using st.emptyStack
        subst vals
        rfl
  let call : NullaryCallFacts mod callee d calleeDecl tDecl calleeTy :=
    ⟨hVal, hTyDecl, found, hNullary, hCalleeTy⟩
  have hSourceLater := call.cold_code hSrcAt classCase hMiss calleeCode
  -- Now split on `ShallowPlan` at `cIdx`: either `.original cIdx` (cacheBind) or `.cached s_c alias` (cacheNested)!
  rcases hShallow.2 cIdx hCIdxLtM with hOrigC | ⟨s_c, alias_c, hCachedC, hEvalOrigC, _, _, hSCName, hSCSlot, hSCKind, hSCMark⟩
  · -- Unrouted internal lazy constant: 3 target steps → `GeneralFrameV2.cacheBind`
    have hFuncAtC : mid.wasmModule.funcs[cIdx]? = some fOrig := by
      rw [hDisp.lookup, Plan.lookup, hOrigC]
      exact hFuncAtM
    have hTarget3 : atTime (returnMachine (readInstance artN init) (services.trap tgt)
        artN.adapted.wasmModule hosts.env) initial (st.time + 3) =
        .inr ⟨st.store, .running (fOrig.toLocals []) (calleeProg ++ functionTerminal n fnSym),
          [] ++ (.call 1 [] st.ls (cachePublishProg setId slot) ::
            .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
            (st.curLabels ++ st.restWasm))⟩ := by
      rw [show st.time + 3 = (st.time + 2) + 1 by omega, atTime_succ, hAfterGuard2]
      have hResLen : fOrig.results.length = 1 := by simp [hWasmRes]
      simp [artN, returnMachine, targetStepWithTerminal, hNoWasmImp, hSubIdx, hFuncAtC,
        Wasm.Function.numParams, hWasmParams, hResLen, hBodyEqN, st.emptyStack]
    have hCustom : GeneralFrameV2 mod artN (cachedDeclarationNames mod.program) none
        (.cache callee :: .bind st.sc d.fvarId tDecl tail :: st.sFrames)
        (.call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm)) st.am kind :=
      .cacheBind slotRef hCalleeMem hCalleeName (classCase.imp_right (·.1)) hCalleeTy
        st.declMem st.declCode st.lowered st.results (.letTail (hBody ▸ st.bodySub))
        ⟨g', hChkRest⟩ st.declTy st.resEq (kept tDecl hTyDecl) restCompiled restEmitted tailValid
        localLookup findKind compatible st.nodup st.retSound st.emptyStack st.image st.kindSound
        hHyg (st.labelStack.weakenFlow branches) (.refl st.am) st.stackRel
    exact ⟨.next
      { st with
        n := st.n + 2, time := st.time + 3
        decl := calleeDecl, declBody := calleeBody, fn := fnSym
        labels := [], joinsCtx := [], checkLabels := [], curFlow := calleeFlow
        sc := { env := [], result := some calleeTy }, body := calleeBody
        sFrames := .cache callee :: .bind st.sc d.fvarId tDecl tail :: st.sFrames
        ls := fOrig.toLocals [], code := fnSym.body, prog := calleeProg
        outer := functionTerminal n fnSym, curLabels := []
        restWasm := .call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm)
        resTy := calleeTy, retKind := kind
        declMem := hCalleeMem, declCode := calleeCode, lowered := hLowerDecl, results := fun _ => hResults
        bodySub := .refl calleeBody, checkCode := ⟨gCallee, hCalleeCheck⟩
        declTy := hCalleeTy, resEq := rfl, retSound := hRetSound
        compiled := hEvalCompiled, emitted := hEmitN, validated := hValN
        nodup := hNodupC, image := localsImage, emptyStack := by simp [Wasm.Function.toLocals]
        kindSound := hLocalsKS, hygiene := by simpa using hCalleeHyg
        labelStack := .nil, stackRel := .custom hCustom
        sourceAt := hSourceLater, targetAt := hTarget3 }
      (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
  · -- Routed internal lazy constant: 6 target steps → `GeneralFrameV2.cacheNested`!
    have hSCNameEq : s_c.name = callee := by rw [hSCName, hBangM, hFnName, hCalleeName]
    have hInitsM : m.initializers = cachedDeclarationNames mod.program :=
      (Fir.Compiler.Coverage.lower_success_field_equations hLower).2.1
    have hSCSlotEq : s_c.slot = slot := by
      rw [hSCNameEq, hInitsM] at hSCSlot
      exact Option.some.inj (hSCSlot.symm.trans index)
    have hSCKindEq : s_c.kind = kind := by
      rw [hBangM, hResults] at hSCKind
      simp at hSCKind
      exact hSCKind.symm
    have hSCMarkEq : s_c.mark = setId := by
      rw [hSCNameEq, hSCKindEq] at hSCMark
      have hCallN := (img.stable.call (.runtime (.cacheSet callee kind)) s_c.mark hSCMark).1
      exact Option.some.inj (hCallN.symm.trans setCall)
    let guardFn := s_c.entry mid.wasmModule.imports.length
    have hFuncAtGuard : mid.wasmModule.funcs[cIdx]? = some guardFn := by
      rw [hDisp.lookup, Plan.lookup, hCachedC]
      simp [guardFn, hDisp.imports]
    have hFuncAtEval : mid.wasmModule.funcs[s_c.evaluator]? = some fOrig := by
      rw [hDisp.lookup, Plan.lookup, hEvalOrigC]
      exact hFuncAtM
    -- Step 3: enter `guardFn`
    have hAtGuard3 : atTime (returnMachine (readInstance artN init) (services.trap tgt)
        artN.adapted.wasmModule hosts.env) initial (st.time + 3) =
        .inr ⟨st.store, .running (guardFn.toLocals []) guardFn.body,
          .call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm)⟩ := by
      rw [show st.time + 3 = (st.time + 2) + 1 by omega, atTime_succ, hAfterGuard2]
      simp [artN, returnMachine, targetStepWithTerminal, hNoWasmImp, hSubIdx, hFuncAtGuard,
        guardFn, Slot.entry, Wasm.Function.numParams, st.emptyStack]
    -- Steps 4–6: `Slot.entry_miss_to_evaluator` enters `fOrig`
    have hTarget6 : atTime (returnMachine (readInstance artN init) (services.trap tgt)
        artN.adapted.wasmModule hosts.env) initial (st.time + 6) =
        .inr ⟨st.store, .running (fOrig.toLocals []) (calleeProg ++ functionTerminal n fnSym),
          [] ++ (.call 1 [] (guardFn.toLocals []) (cachePublishProg setId slot) ::
            .label 0 [] (cacheReadRetProg slot) ::
            .call 1 [] st.ls (cachePublishProg setId slot) ::
            .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
            (st.curLabels ++ st.restWasm))⟩ := by
      have hStep6 := s_c.entry_miss_to_evaluator (readInstance artN init) (services.trap tgt)
        artN.adapted.wasmModule hosts.env
        (start := initial) (store := st.store) (locals := guardFn.toLocals [])
        (rest := [])
        (frames := .call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm))
        (time := st.time + 3) (f := fOrig)
        hFuncAtEval hWasmParams (by rw [hSCKindEq]; exact hWasmRes)
        (by rw [hSCSlotEq]; exact emptySlot.flag)
        (by simpa [guardFn, Slot.entry, Slot.read] using hAtGuard3)
      have hTimeEq : st.time + 6 = st.time + 3 + 3 := by omega
      rw [hTimeEq]
      simpa [hBodyEqN, hSCSlotEq, hSCMarkEq, Slot.publish, Slot.read,
        cachePublishProg, cacheReadRetProg, Wasm.Function.toLocals] using hStep6
    have hCustom : GeneralFrameV2 mod artN (cachedDeclarationNames mod.program) none
        (.cache callee :: .bind st.sc d.fvarId tDecl tail :: st.sFrames)
        (.call 1 [] (guardFn.toLocals []) (cachePublishProg setId slot) ::
          .label 0 [] (cacheReadRetProg slot) ::
          .call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm)) st.am kind :=
      .cacheNested slotRef hCalleeMem hCalleeName (classCase.imp_right (·.1)) hCalleeTy
        (by simp [Wasm.Function.toLocals])
        st.declMem st.declCode st.lowered st.results (.letTail (hBody ▸ st.bodySub))
        ⟨g', hChkRest⟩ st.declTy st.resEq (kept tDecl hTyDecl) restCompiled restEmitted tailValid
        localLookup findKind compatible st.nodup st.retSound st.emptyStack st.image st.kindSound
        hHyg (st.labelStack.weakenFlow branches) (.refl st.am) st.stackRel
    exact ⟨.next
      { st with
        n := st.n + 2, time := st.time + 6
        decl := calleeDecl, declBody := calleeBody, fn := fnSym
        labels := [], joinsCtx := [], checkLabels := [], curFlow := calleeFlow
        sc := { env := [], result := some calleeTy }, body := calleeBody
        sFrames := .cache callee :: .bind st.sc d.fvarId tDecl tail :: st.sFrames
        ls := fOrig.toLocals [], code := fnSym.body, prog := calleeProg
        outer := functionTerminal n fnSym, curLabels := []
        restWasm := .call 1 [] (guardFn.toLocals []) (cachePublishProg setId slot) ::
          .label 0 [] (cacheReadRetProg slot) ::
          .call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm)
        resTy := calleeTy, retKind := kind
        declMem := hCalleeMem, declCode := calleeCode, lowered := hLowerDecl, results := fun _ => hResults
        bodySub := .refl calleeBody, checkCode := ⟨gCallee, hCalleeCheck⟩
        declTy := hCalleeTy, resEq := rfl, retSound := hRetSound
        compiled := hEvalCompiled, emitted := hEmitN, validated := hValN
        nodup := hNodupC, image := localsImage, emptyStack := by simp [Wasm.Function.toLocals]
        kindSound := hLocalsKS, hygiene := by simpa using hCalleeHyg
        labelStack := .nil, stackRel := .custom hCustom
        sourceAt := hSourceLater, targetAt := hTarget6 }
      (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩

/-- Polymorphic `GeneralFrameV2` return obligation over any `HostedArtifact` (avoids
unfolding a concrete `adapt` proof term inside `customFrameReturn`). -/
private theorem generalFrameV2_customFrameReturn_of_resolved
    {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entry : Name}
    {art : HostedArtifact} {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)} {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (tablesEq : tables = .ofModule art.symbolic)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt
        caches closureCands (GeneralFrameV2 mod art caches closureCands)
        budgetGuard input init am0 initial reuse)
      (x : FVarId),
      st.body = .return x →
      GeneralFrameV2 mod art caches closureCands st.sFrames st.restWasm st.am st.retKind →
      (∃ v, st.sc.get x = .ok v ∧ v.matchesType st.resTy = true) →
      Nonempty (GeneralStepOutcome st) := by
  intro st x hBody hFrame hReturn
  by_cases hData : ErasedBindFrameData mod art caches closureCands
      (GeneralFrameV2 mod art caches closureCands)
      st.sFrames st.restWasm st.am st.retKind
  · have hRetEr : st.retKind = .erased := by
      generalize hS : st.sFrames = sf at hData ⊢
      generalize hW : st.restWasm = wf at hData ⊢
      generalize hA : st.am = am at hData ⊢
      generalize hR : st.retKind = rk at hData ⊢
      cases hData; rfl
    have hResultsEr : st.fn.results = #[.erased] := by
      rw [st.results (st.return_not_void hBody), hRetEr]
    have hResEr : st.resTy = .erased :=
      sourceErased_of_loweredErasedResult st.declCode st.declTy st.lowered hResultsEr
    have hValErased : ∀ v, st.sc.get x = .ok v → v = .erased := by
      intro v hGet
      obtain ⟨v', hGet', hMatches⟩ := hReturn
      have hEq : v = v' := Except.ok.inj (hGet.symm.trans hGet')
      subst v'
      rw [hResEr] at hMatches
      cases v with
      | erased => rfl
      | object ref =>
          cases ref with
          | heap _ =>
              simp only [Spec.Value.matchesType] at hMatches
              have h1 : (ImpureType.erased == ImpureType.object) = false := rfl
              have h2 : (ImpureType.erased == ImpureType.tobject) = false := rfl
              simp [h1, h2] at hMatches
          | tagged _ _ =>
              simp only [Spec.Value.matchesType] at hMatches
              have h1 : (ImpureType.erased == ImpureType.tagged) = false := rfl
              have h2 : (ImpureType.erased == ImpureType.tobject) = false := rfl
              simp [h1, h2] at hMatches
      | scalar value =>
          simp only [Spec.Value.matchesType] at hMatches
          have h1 : (ImpureType.erased == ImpureType.scalar value.type) = false := by
            cases value.type <;> rfl
          simp [h1] at hMatches
    exact erasedBind_return_obligation
      (CustomFrame := GeneralFrameV2 mod art caches closureCands)
      (fun h hExt => GeneralFrameV2.mono h hExt) (st := st) hBody hResEr hData hValErased
  · exact generalFrameV2_cacheFrame_return resolved tablesEq accepted entryArgs owned admissible
      st x hBody hFrame hData hReturn

set_option maxHeartbeats 600000 in
/-- Complete `OpenStepObligations` for the routed pre-tail artifact `artN` over
`GeneralFrameV2` (`erasedBind`, `cacheTop`, `cacheBind`, `cacheNested`) and
a dispatch observer for either `Hosting` mode. -/
private noncomputable def routed_openStepObligations_observed
    {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {m n : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result}
    {pre mid : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {entryFn : Wasm.Function}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (reord : Reordered art m n r)
    (hLower : Fir.Wasm.lower mod.program = .ok m)
    (hValid : validateModule m = .ok ())
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolvedN : FirTalos.Concrete.resolveHostsIn reuse n = .ok hosts)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (oracleRel : PaidOracleRel mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt)
    (frugalOfGuard : budgetGuard → PaidFrugal mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt)
    (o : DispatchObserver hostedServices mod (ClosureTables.ofModule n) reuse)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
    OpenStepObligations mod entry artN (ClosureTables.ofModule n) hosts o.watched oracle tgt
      (cachedDeclarationNames mod.program) none
      (GeneralFrameV2 mod artN (cachedDeclarationNames mod.program) none)
      budgetGuard input init am0
      (entryFrame (initializeInstance artN init (hostedServices.externals tgt)) entryFn init)
      reuse := by
  dsimp only
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  have hChecked : Spec.checkModule .bits32 mod = true := accepted.start.1
  let ctxExt : HostedExternalCallContext mod entry artN (ClosureTables.ofModule n) hosts
      hostedServices oracle tgt (cachedDeclarationNames mod.program) none
      (GeneralFrameV2 mod artN (cachedDeclarationNames mod.program) none)
      budgetGuard input init am0
      (entryFrame (initializeInstance artN init (hostedServices.externals tgt)) entryFn init)
      reuse := {
    externalImports := routed_artN_externalImportMap art reord hAdaptN
    initialExternals := initializeInstance_externals artN init (hostedServices.externals tgt)
    entryArgs := entryArgs
    initialOwned := owned
    oracleRel := oracleRel
    frugalOfGuard := frugalOfGuard
    ordinaryService := hostedServices_ordinaryExternalServiceLaw mod tgt
    panicService := hostedServices_panicCoreReporterLaw mod _ tgt _
  }
  exact {
    customFrameMono := fun h hExt => GeneralFrameV2.mono h hExt
    internalFunc? := routed_internalFunc? hChecked hLower hValid reord.routed layout hAdaptN
    cachedCall := routed_coldCall_obligation hLower hValid reord.routed layout hAdaptN
      accepted admissible entryArgs owned
    externalCall := @externalCall_obligation_observed reuse mod entry artN (ClosureTables.ofModule n)
        hosts hostedServices oracle tgt (cachedDeclarationNames mod.program) none
        (GeneralFrameV2 mod artN (cachedDeclarationNames mod.program) none) budgetGuard input init am0
        (entryFrame (initializeInstance artN init (hostedServices.externals tgt)) entryFn init)
        accepted admissible resolvedN
      (fun h hExt => GeneralFrameV2.mono h hExt) ctxExt o
    internalCallFallback := routed_internalCallFallback_obligation hLower hValid reord.routed
      layout hAdaptN accepted admissible entryArgs owned
    closureStep := closureSteps_of_ready
      (CustomFrame := GeneralFrameV2 mod artN (cachedDeclarationNames mod.program) none) accepted resolvedN rfl
      (fun facts _ _ _ _ frame => .apply facts frame)
      (fun h hExt => GeneralFrameV2.mono h hExt) entryArgs owned admissible closures
      (applyFacts_of_routed hChecked hLower hValid reord.routed hAdaptN fun _ _ mem code some_ _ type kept =>
        routed_internalFuncEntry_of_nonNullary hChecked hLower hValid reord.routed layout hAdaptN mem code some_ type kept)
    customFrameReturn := generalFrameV2_customFrameReturn_of_resolved (art := artN) rfl
      accepted admissible resolvedN entryArgs owned
  }

private noncomputable def routed_openStepObligations
    {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {m n : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result}
    {pre mid : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {entryFn : Wasm.Function}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (reord : Reordered art m n r)
    (hLower : Fir.Wasm.lower mod.program = .ok m)
    (hValid : validateModule m = .ok ())
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolvedN : FirTalos.Concrete.resolveHostsIn reuse n = .ok hosts)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (oracleRel : PaidOracleRel mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt)
    (frugalOfGuard : budgetGuard → PaidFrugal mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
    OpenStepObligations mod entry artN (ClosureTables.ofModule n) hosts hostedServices oracle tgt
      (cachedDeclarationNames mod.program) none
      (GeneralFrameV2 mod artN (cachedDeclarationNames mod.program) none)
      budgetGuard input init am0
      (entryFrame (initializeInstance artN init (hostedServices.externals tgt)) entryFn init)
      reuse := by
  exact routed_openStepObligations_observed (init := init) (am0 := am0) (entryFn := entryFn) art reord hLower hValid layout hAdaptN
    accepted closures admissible resolvedN entryArgs owned oracleRel frugalOfGuard .original

/-! ## 4. Discharging `coldSimulation` & Compiled Consumer -/

/-- From `ProtocolColdMissReached`, a requested slotted export `entry ∈ entries`
with `entry ∈ instanceSlots art.artifact`, and `FirTalos.adapt n = .ok mid`,
constructs the exact `RoutedLazyEntry` and `RoutedLazyEvaluator` on `artN`. -/
private theorem routed_entry_and_eval_of_reached
    {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {evalTy : ImpureType}
    {m n : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result}
    {pre mid : AdaptedModule}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (reord : Reordered art m n r)
    (request : entry ∈ entries)
    (slotted : entry ∈ instanceSlots art.artifact)
    (declCode : decl.value = .code body)
    (_hLower : Fir.Wasm.lower mod.program = .ok m)
    (hValid : validateModule m = .ok ())
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (reached : ProtocolColdMissReached reuse mod entries entry decl body evalTy art m pre
      hostedServices src tgt input init am0) :
    let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
    let expSymN : HostedExport := { art.exportSymbol with }
    ∃ s : ExportRoutingRefinement.Slot,
      RoutedLazyEntry mod artN expSymN entry s ∧
      Nonempty (RoutedLazyEvaluator mod artN (cachedDeclarationNames mod.program) none
        decl body s) := by
  dsimp only
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  let expSymN : HostedExport := { art.exportSymbol with }
  have img := (route_image hValid reord.routed).1
  have hDisp := route_dispatch reord.routed (Tables.of_layout hValid layout) (Tables.of_adapt hAdaptN)
  have hShallow := shallowPlan_plan m entries
  have hOrigIdxLt : art.exportSymbol.sourceIndex < m.functions.size := (selected reord.found).1
  have hBangM : m.functions[art.exportSymbol.sourceIndex]! = reached.fnSym := by
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, reached.fnSymAt]; rfl
  -- `entry ∈ m.initializers`, so `m.initializers.findIdx? (· == entry) = some slot`
  obtain ⟨_, _, hCacheEq, _, _, _, _, _, _⟩ :=
    routed_artN_facts (reuse := reuse) art reord layout hAdaptN init (hostedServices.externals tgt)
  have hCacheN : cacheDeclarations n = cacheDeclarations m := img.declarations hValid
  have hNames : (cacheDeclarations art.artifact.symbolic).map Prod.fst = m.initializers.toList := by
    obtain ⟨_, _, hModEq⟩ := eliminateDirectSelfCalls_module_eq reord.elim
    rw [cacheDeclarationNames art.artifact, reord.output, hModEq, img.initializers]
  have hEntryInit : entry ∈ m.initializers := by
    change entry ∈ (cacheDeclarations art.artifact.symbolic).map Prod.fst at slotted
    rwa [hNames, Array.mem_toList_iff] at slotted
  obtain ⟨slot, hInitSlot⟩ := Option.isSome_iff_exists.mp (show
      (m.initializers.findIdx? (· == entry)).isSome = true from by
    rw [Array.findIdx?_isSome]
    exact Array.any_eq_true'.mpr ⟨entry, hEntryInit, by simp⟩)
  -- `hasGuard` is false on `reached.fnSym.body` because it came from `compileCode`
  have hNotGuard : ∀ kind, m.functions[art.exportSymbol.sourceIndex]!.results = #[kind] →
      hasGuard entry slot kind m.functions[art.exportSymbol.sourceIndex]!.body = false := by
    intro kind _
    rw [hBangM]
    exact hasGuard_false_of_compileCode reached.compiled entry slot kind
  -- Therefore `(plan m entries).row origIdx` MUST be `.cached s aliasName`!
  have hCachedRow : ∃ s aliasName,
      (plan m entries).row art.exportSymbol.sourceIndex = .cached s aliasName ∧
      (plan m entries).row s.evaluator = .original art.exportSymbol.sourceIndex ∧
      s.name = entry ∧ s.slot = slot ∧ s.kind = reached.retKind ∧
      callIndex? m (.runtime (.cacheSet entry reached.retKind)) = some s.mark := by
    rcases hShallow.2 art.exportSymbol.sourceIndex hOrigIdxLt with hOrig |
        ⟨s, aliasName, hRowC, hEvalOrig, _, _, hSName, hSSlot, hSKind, hSMark⟩
    · exfalso
      have hAvail := (route_image hValid reord.routed).2
      obtain ⟨kind, mark, hRes, hCall⟩ :=
        hAvail entry (Array.mem_toList_iff.mpr request) slot art.exportSymbol.sourceIndex
          hInitSlot reord.found
      exact (plan_original_iff hOrigIdxLt).mp hOrig entry request
        ⟨slot, kind, mark, hInitSlot, reord.found, by rw [hRes]; rfl, hCall, hNotGuard kind hRes⟩
    · have hNameEq : s.name = entry := by rw [hSName, hBangM, reached.fnSymName]
      have hSlotEq : s.slot = slot := by
        rw [hNameEq] at hSSlot
        exact Option.some.inj (hSSlot.symm.trans hInitSlot)
      have hKindEq : s.kind = reached.retKind := by
        rw [hBangM, reached.fnResultsEq] at hSKind
        simp at hSKind
        exact hSKind.symm
      rw [hNameEq, hKindEq] at hSMark
      exact ⟨s, aliasName, hRowC, hEvalOrig, hNameEq, hSlotEq, hKindEq, hSMark⟩
  obtain ⟨s, aliasName, hRowC, hEvalOrig, hSName, hSSlot, hSKind, hSMark⟩ := hCachedRow
  -- Build `CacheSlotRef artN entry s.slot s.kind s.mark`
  have hSlotAtN : (cacheDeclarations n)[s.slot]? = some (entry, s.kind) := by
    rw [hCacheN]
    have hDeclNames : (cacheDeclarations m).map Prod.fst = m.initializers.toList := by
      rw [← hCacheN, hCacheEq]; exact hNames
    have hSlotLt : s.slot < m.initializers.size := by
      rw [hSSlot]; exact (Array.findIdx?_eq_some_iff_getElem.mp hInitSlot).1
    have hLen : s.slot < (cacheDeclarations m).length := by
      have hSz : (cacheDeclarations m).length = m.initializers.toList.length := by
        simpa [List.length_map] using congrArg List.length hDeclNames
      simpa [hSz] using hSlotLt
    have hAtPair : (cacheDeclarations m)[s.slot]? = some ((cacheDeclarations m)[s.slot]'hLen) :=
      List.getElem?_eq_getElem hLen
    have hPair1 : ((cacheDeclarations m)[s.slot]'hLen).1 = entry := by
      have hM : ((cacheDeclarations m).map Prod.fst)[s.slot]? =
          some ((cacheDeclarations m)[s.slot]'hLen).1 := by
        rw [List.getElem?_map, hAtPair]; rfl
      rw [hDeclNames] at hM
      have hInitAt : m.initializers.toList[s.slot]? = some m.initializers[s.slot] := by
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hSlotLt]
      rw [hInitAt] at hM
      have hEqName : m.initializers[s.slot] = entry := by
        have hEqB := (Array.findIdx?_eq_some_iff_getElem.mp hInitSlot).2.1
        simpa [hSSlot] using beq_iff_eq.mp hEqB
      exact (Option.some.inj hM).symm.trans hEqName
    have hPair2 : ((cacheDeclarations m)[s.slot]'hLen).2 = s.kind := by
      -- `cacheDeclarations m` computes `(name, kind)` from `m.functions.find? (·.name == name)`
      have hMemC := List.mem_of_getElem? hAtPair
      unfold cacheDeclarations at hMemC
      obtain ⟨nm, _, hFilter⟩ := List.mem_filterMap.mp hMemC
      obtain ⟨sig, hFindSig, hBind2⟩ := Option.bind_eq_some_iff.mp hFilter
      obtain ⟨kd, hR0, hPairEq⟩ := Option.bind_eq_some_iff.mp hBind2
      have hRes0 : nm = ((cacheDeclarations m)[s.slot]'hLen).1 ∧
          kd = ((cacheDeclarations m)[s.slot]'hLen).2 :=
        Prod.mk.inj (Option.some.inj hPairEq)
      have hNmEq : nm = entry := hRes0.1.trans hPair1
      subst nm
      have hSigEq : m.callSignature? (.declaration entry) = some reached.fnSym.signature := by
        have hNoImpM : m.imports.find? (fun imp => imp.declaration? == some entry) = none := by
          rw [Array.find?_eq_none]
          intro imp hImpMem
          by_contra hTrue
          have hMatch : imp.declaration? = some entry := by
            simpa using hTrue
          have hDeclNd := declarationNames_nodup hValid
          rw [Array.toList_append, Array.toList_filterMap, Array.toList_map,
            List.nodup_append] at hDeclNd
          have hInImp : entry ∈ m.imports.toList.filterMap (·.declaration?) :=
            List.mem_filterMap.mpr ⟨imp, Array.mem_toList_iff.mpr hImpMem, hMatch⟩
          have hInFn : entry ∈ m.functions.toList.map (·.name) :=
            List.mem_map.mpr ⟨reached.fnSym,
              Array.mem_toList_iff.mpr (Array.mem_of_getElem? reached.fnSymAt),
              reached.fnSymName⟩
          exact hDeclNd.2.2 entry hInImp entry hInFn rfl
        have hFindM : m.functions.find? (·.name == entry) = some reached.fnSym := by
          cases hF : m.functions.find? (·.name == entry) with
          | none =>
              exfalso
              have hNo := Array.find?_eq_none.mp hF reached.fnSym
                (Array.mem_of_getElem? reached.fnSymAt)
              simp [reached.fnSymName] at hNo
          | some fn' =>
              have hFn'Mem := Array.mem_of_find?_eq_some hF
              have hFn'Name : fn'.name = entry :=
                beq_iff_eq.mp (Array.find?_some (p := fun (x : Fir.Wasm.Function) => x.name == entry) hF)
              obtain ⟨j, hj, hAtJ⟩ := Array.mem_iff_getElem.mp hFn'Mem
              have hNd := declarationNames_nodup hValid
              rw [Array.toList_append, Array.toList_filterMap, Array.toList_map,
                List.nodup_append] at hNd
              have hLenJ : j < (m.functions.toList.map (·.name)).length := by simpa using hj
              have hLenI : art.exportSymbol.sourceIndex < (m.functions.toList.map (·.name)).length := by
                simpa using hOrigIdxLt
              have hEqJI : j = art.exportSymbol.sourceIndex := by
                have hAtI : m.functions[art.exportSymbol.sourceIndex] = reached.fnSym := by
                  rw [← Option.some.inj (reached.fnSymAt.symm.trans (Array.getElem?_eq_getElem hOrigIdxLt))]
                have hMapEq : (m.functions.toList.map (·.name))[j]'hLenJ =
                    (m.functions.toList.map (·.name))[art.exportSymbol.sourceIndex]'hLenI := by
                  rw [List.getElem_map, List.getElem_map, Array.getElem_toList, Array.getElem_toList,
                    hAtJ, hAtI, hFn'Name, reached.fnSymName]
                exact (List.Nodup.getElem_inj_iff hNd.2.1).mp hMapEq
              subst hEqJI
              have hAtI : m.functions[art.exportSymbol.sourceIndex] = reached.fnSym := by
                rw [← Option.some.inj (reached.fnSymAt.symm.trans (Array.getElem?_eq_getElem hOrigIdxLt))]
              rw [← hAtJ, hAtI]
        simp [Fir.Wasm.Module.callSignature?, hNoImpM, hFindM]
      have hSigMatch : sig = reached.fnSym.signature :=
        Option.some.inj (hFindSig.symm.trans hSigEq)
      subst hSigMatch
      simp only [Fir.Wasm.Function.signature, reached.fnResultsEq] at hR0
      simp at hR0
      rw [← hRes0.2, ← hR0, ← hSKind]
    rw [hAtPair, ← hPair1, ← hPair2]
  have hSetCallN : callIndex? n (.runtime (.cacheSet entry s.kind)) = some s.mark := by
    rw [hSKind]
    exact (img.stable.call (.runtime (.cacheSet entry reached.retKind)) s.mark hSMark).1
  have hPubRow : mid.wasmModule.funcs[art.exportSymbol.sourceIndex]? =
      some (s.entry mid.wasmModule.imports.length) := by
    rw [hDisp.lookup, Plan.lookup, hRowC, hDisp.imports]
  have hEvalRow : mid.wasmModule.funcs[s.evaluator]? = some reached.fOrig := by
    rw [hDisp.lookup, Plan.lookup, hEvalOrig]
    exact reached.origRow
  have hEffKind : effectiveDeclarationResultKind? decl = some s.kind := by
    obtain ⟨_, _, _, _, results, _, _, _, _, hResShape, _, _, hFnRes, _, _⟩ :=
      Fir.Compiler.Coverage.lowerDecl_code_success_fields declCode reached.loweredDecl
    have hResEq : results = #[s.kind] := by
      rw [← hFnRes, reached.fnResultsEq, hSKind]
    cases hEff : effectiveDeclarationResultKind? decl with
    | some kd =>
        simp only [hEff] at hResShape
        have hEq : #[kd] = #[s.kind] := hResShape.symm.trans hResEq
        have hKd : kd = s.kind := (List.cons.inj (congrArg Array.toList hEq)).1
        rw [hKd]
    | none =>
        -- If `effectiveDeclarationResultKind? decl = none`, then `resultKinds decl.type = .ok #[s.kind]`,
        -- which contradicts `abiKind?` giving `some k` (since `effectiveDeclarationResultKind?` is `some` whenever `abiKind?` is `some`!).
        exfalso
        simp only [hEff] at hResShape
        rw [hResEq] at hResShape
        unfold resultKinds at hResShape
        cases hAbi : Fir.Wasm.abiKind? decl.type with
        | error _ => simp [hAbi, Bind.bind, Except.bind] at hResShape
        | ok opt =>
            cases opt with
            | none => simp [hAbi, Bind.bind, Except.bind, pure, Except.pure] at hResShape
            | some k0 =>
                unfold effectiveDeclarationResultKind? at hEff
                simp only [hAbi, declCode] at hEff
                cases k0 with
                | tobject =>
                    cases hDP : declaredParameterKinds? decl with
                    | none => simp [hDP] at hEff
                    | some locals =>
                        simp only [hDP] at hEff
                        cases hSL : straightLineResultKind? locals body with
                        | none => simp [hSL] at hEff
                        | some actual =>
                            simp only [hSL, Bind.bind, Option.bind, pure] at hEff
                            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hEff
                            split at hEff <;> simp at hEff
                | _ => simp at hEff
  have hAdaptedN : FirTalos.function n reached.fnSym = .ok reached.fOrig := by
    have hTr := function_transport reached.fnSym.name
      (by rw [img.data]) (img.globalKinds hValid)
      (fun t i hi => img.stable.call t i hi) reached.origAdapted
    simpa using hTr
  obtain ⟨fl, hValM⟩ := reached.validated
  have hValN : checkInstructions (fnCheckContextWithLabels n reached.fnSym []) (some [])
      reached.fnSym.body = .ok fl :=
    checkInstructions_transport_of_image img hValid reached.fnSym [] reached.emitted hValM
  refine ⟨s, ⟨hSName, ⟨hSlotAtN, hSetCallN⟩, hPubRow⟩, ⟨{
    fnSym := reached.fnSym
    fnWasm := reached.fOrig
    evalRow := hEvalRow
    lowered := reached.loweredDecl
    effectiveKind := hEffKind
    adapted := hAdaptedN
    nodup := reached.nodup
    validated := ⟨fl, hValN⟩
  }⟩⟩

/-- **Main cold-miss simulation theorem (`protocol_cold_simulation`):**
Directly discharges the `coldSimulation` premise of
`HostedProtocolWarm.compiled_meetsContract_of_closedLazy_cold` across BOTH
`Hosting` modes (`reuse = .frontier` and `reuse = .lists guard`). -/
theorem protocol_cold_simulation {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {evalTy : ImpureType}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (request : entry ∈ entries)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : PaidOracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (slotted : entry ∈ instanceSlots art.artifact)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (hAdaptN : ∀ m n, Fir.Wasm.lower mod.program = .ok m →
      route m entries = .ok n →
      ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    ∀ (m : Fir.Wasm.Module) (pre : AdaptedModule)
      (input : SourceInput) (init : TargetInit) (am0 : AddrMap),
      Fir.Wasm.lower mod.program = .ok m → validateModule m = .ok () →
      AdaptedLayout m Fir.Wasm.Symbol.spelling pre →
      LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
        ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input →
      RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init →
      input.rt.globals.lookup entry = none →
      ProtocolColdMissReached reuse mod entries entry decl body evalTy art m pre
        hostedServices src tgt input init am0 →
      ∀ b, ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init b →
      ∃ s, SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input s ∧
        Behavior.Refines Eq (ResultRel mod src ((hostedModelIn reuse hostedServices).HeapRel art.artifact))
          (fun _ _ _ => True) b s := by
  intro m pre input init am0 lowered valid layout legal start hMiss reached b beh
  obtain ⟨n, r, reord⟩ := reordered_of_compile_eq art lowered
  obtain ⟨mid, hAdapt⟩ := hAdaptN m n lowered reord.routed
  let artN : HostedArtifact := ⟨n, mid, hAdapt⟩
  let expSymN : HostedExport := { art.exportSymbol with }
  obtain ⟨hTablesM, hTablesArt, _, hSlotsEq, hResEq, hInitEq, _, _, _⟩ :=
    routed_artN_facts (reuse := reuse) art reord layout hAdapt init (hostedServices.externals tgt)
  obtain ⟨s, hRoutedEntry, ⟨hRoutedEval⟩⟩ :=
    routed_entry_and_eval_of_reached art reord request slotted declCode lowered valid layout
      hAdapt reached
  have hResN : FirTalos.Concrete.resolveHostsIn reuse artN.symbolic = .ok reached.hosts :=
    hResEq.trans reached.resolved
  have hRowsN : CacheRows mod artN (cachedDeclarationNames mod.program) :=
    routed_artN_cacheRows art reord layout hAdapt reached.rows
  have hLegalN : LegalInput mod entry (instanceSlots artN) src
      (MemRel reuse (ClosureTables.ofModule artN.symbolic)) HostedAbiMatches art.abi input := by
    rw [hSlotsEq, hTablesArt]
    exact legal
  have hStartSpec := start.2.choose_spec
  have hRelN : StateRel (MemRel reuse (ClosureTables.ofModule artN.symbolic))
      start.2.choose input.rt init.state input.base init.hostAddrs := by
    rw [hTablesArt]
    exact hStartSpec.1
  -- Re-anchor `InstanceImage` at `start.2.choose` via `compiledCacheStart` on `art`
  obtain ⟨_, hImageArt'⟩ := compiledCacheStart art accepted legal.caches hStartSpec.1.caches
    (hostedServices.externals tgt)
  have hImageN' : InstanceImage artN init start.2.choose input.rt.globals
      (initializeInstance artN init (hostedServices.externals tgt)) :=
    routed_artN_instanceImage art reord layout hAdapt hImageArt'
  have hRelHostN : PaidOracleRel mod (MemRel reuse (ClosureTables.ofModule n)) src tgt := by
    simpa [hTablesArt] using relatedHost
  let st0 := entry_simStateRel_of_closedLazy_miss (reuse := reuse) (hosts := reached.hosts)
    (services := hostedServices) (oracle := src) (tgt := tgt) (budgetGuard := False)
    accepted admissible found nullary declTy lazy declCode hRoutedEntry hRoutedEval
    legal.trace legal.args legal.owned start.1 hRelN hRowsN.withSlotPolicy hImageN' hMiss
  let openObs := routed_openStepObligations (reuse := reuse) (budgetGuard := False)
    (init := init) (am0 := start.2.choose)
    (entryFn := s.entry artN.adapted.wasmModule.imports.length)
    art reord lowered valid layout hAdapt accepted closures admissible hResN
    legal.args legal.owned hRelHostN (fun h => False.elim h)
  have hBehN : (hostedModelIn reuse hostedServices).Behaves tgt artN expSymN init b :=
    (routed_artN_protocolBehaves_iff art reord layout hAdapt hostedServices tgt init
      expSymN rfl b).mp beh
  obtain ⟨sBeh, hSrcBeh, hRefN⟩ :=
    general_refines_artifact artN expSymN art.abi accepted admissible hResN
      hRoutedEntry.publicRow hostedServices tgt
      (hostedServices_ordinaryTraps tgt) (hostedServices_trapPreservesTrace tgt)
      hLegalN hRelN hImageN'.initialReady st0 openObs hBehN
  refine ⟨sBeh, hSrcBeh, ?_⟩
  have hRefEq : Behavior.Refines Eq
      (ResultRel mod src ((hostedModelIn reuse hostedServices).HeapRel art.artifact))
      ((hostedModelIn reuse hostedServices).ValidCut tgt artN expSymN init) b sBeh := by
    dsimp only [hostedModelIn]
    rw [← hTablesArt]
    exact hRefN
  cases b <;> cases sBeh <;> first | exact hRefEq | exact ⟨trivial, hRefEq.2⟩

/-- **Compiled consumer theorem (`compiled_meetsContract_of_closedLazy_cold_discharged`):**
Plugs `protocol_cold_simulation` directly into
`HostedProtocolWarm.compiled_meetsContract_of_closedLazy_cold` across BOTH
`Hosting` modes (`reuse = .frontier` and `reuse = .lists guard`), keeping
`coldFits` completely distinct. -/
theorem compiled_meetsContract_of_closedLazy_cold_discharged {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {evalTy : ImpureType}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (request : entry ∈ entries)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : PaidOracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (slotted : entry ∈ instanceSlots art.artifact)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (hNotVoid : evalTy ≠ .void)
    (hAdaptN : ∀ m n, Fir.Wasm.lower mod.program = .ok m →
      route m entries = .ok n →
      ∃ mid, FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (coldFits : ∀ (m : Fir.Wasm.Module) (pre : AdaptedModule)
      (input : SourceInput) (init : TargetInit) (am0 : AddrMap)
      (frugalOracle : Spec.ExternalOracle .bits32),
      Fir.Wasm.lower mod.program = .ok m → validateModule m = .ok () →
      AdaptedLayout m Fir.Wasm.Symbol.spelling pre →
      LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
        ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input →
      RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init →
      (hostedModelIn reuse hostedServices).FitsHeadroom art.artifact src tgt mod entry input init →
      input.rt.globals.lookup entry = none →
      ProtocolColdMissReached reuse mod entries entry decl body evalTy art m pre
        hostedServices frugalOracle tgt input init am0 →
      ∀ tr w ev, ¬ ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init
        (.exhausted tr w ev))
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt :=
  compiled_meetsContract_of_closedLazy_cold art src tgt (fun _ _ _ _ => True)
    request accepted found nullary declTy lazy declCode hNotVoid
    (protocol_cold_simulation art src tgt request accepted closures admissible relatedHost
      slotted found nullary declTy lazy declCode hAdaptN)
    coldFits

end FirTalos.HostedSteps
