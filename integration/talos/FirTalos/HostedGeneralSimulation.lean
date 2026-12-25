import Batteries.Tactic.OpenPrivate
import FirTalos.HostedCompileResolves
import FirTalos.HostedGeneralErasure
import FirTalos.HostedGeneralLiteral
import FirTalos.HostedGeneralSimulationHelpers
import FirTalos.HostedInstanceStart
import FirTalos.HostedCacheCompiled
import FirTalos.HostedCacheSourceStep
import FirTalos.HostedReadControl
import FirTalos.HostedResetReuseContract

/-!
# Hosted Wave 5: General Hosted Simulation Skeleton (`HostedGeneralSimulation.lean`)

Provides ONE general multi-function simulation over arbitrary `mod : Spec.Module`,
arbitrary `LCNF.Code .impure` bodies, and arbitrary call stacks
(`List (Spec.Frame .bits32)` ↔ `List StructuredWasmFrame`) on the concrete Talos
structured hosted machine (`hostedModel services`).

### Cases proved in the step theorem
- All checked returns at top level and through direct call frames, including erased and void results
- `.unreach` (discharged via `.sourceFault` — NO `NoFault` / `checkOwnership` needed!)
- `.let` for:
  - `.lit` (scalar, natural and UTF-8 string literals, including exact exhaustion cuts)
  - `.erased`
  - `.ctor` (immediate enum constructors AND heap-allocating `refCtor` with both success & exhaustion cut)
  - `.oproj`, `.uproj`, `.sproj`, `.unbox`, `.isShared`
  - `.box` (tagged AND heap-allocated scalar boxing with both success & exhaustion cut)
  - warm nullary calls to lazy constants, including receiver type faults
  - internal regular direct `.fap` calls (multi-frame stack entry, pre-tail-call lowering)
  - `.reset`, `.reuse` (discharged via `.sourceFault`)
  - `.pap` and `.fvar` cannot be reached under the current ownership checker.
- `.inc`, `.dec` (both persistent elision AND non-persistent sticky RC)
- `.del`, `.oset`, `.uset`, `.sset`, `.setTag` (all 5 exclusive mutation & shallow-delete ops)
- `.cases` (`scalarUInt8` and `objectTag` via `getTag`, arbitrary normalized arms)
- `.jp` and `.jmp` (direct `.block`/`.br` join-point lowering & parameter transfer!)

### Remaining semantic cases
1. `cachedCall`: cold nullary calls to lazy constants
2. `externalCall`: `.let` with `.fap callee args` targeting `.extern attr` (`oracle`/`PrimitiveTable`/`panicCore`)
3. `internalCallFallback`: nonempty `.code` `.fap` outside direct regular `GeneralInternalFuncEntry`
4. `customFrameReturn`: `.return` into a non-`.bind` frame (`.closureBind`, `.apply`, `.cacheTop`/`.cacheNested`, `.init`)

### Architectural alignment (v3 — Claude review + Astra integration):
- **Pre-tail-call base theorem (`general_refines_artifact`):** `general_refines_artifact`
  (proved on raw pre-tail-call `(art : HostedArtifact) (expSym : HostedExport) (abi : HostedAbi)`,
  without assuming a second `CompiledArtifact` exists). Relating this run to a compiled
  export also requires composition of tail-call elimination and cached-export routing.
- **Two-run `general_meetsContract` (NO `oracleAgree` in `SimStateRel`!):**
  - Run 1 runs on the caller's `oracle` (possibly non-frugal) to prove `ArtifactRefines`
    (using `GenuineCaches mod oracle input.rt` and `CacheView.result`).
  - Run 2 runs on the frugal `source` oracle from `chargedBudget` (where `Frugal` holds,
    without needing `GenuineCaches` for the frugal oracle) to prove `NoExhaustionWithinHeadroom`!
    Target determinism ties both runs to the exact same target behavior.
- **Frugal-guarded `WithinBudget` (`SimStateRel.chargeKeep`):**
  Guarded by `budgetGuard : Prop` (instantiated with `Frugal mod (LiveMappedHeapRel tables) oracle tgt`
  in `general_meetsContract` / `general_noExhaustion`), so non-frugal Run 1 never needs `WithinBudget`
  at external calls while frugal Run 2 gets `WithinBudget` automatically.
- **Typed cache slots** (`InstanceImage`):
  Physical globals and host slots represent the initialized source values.
  The derived `CacheView` also preserves entries outside the compiled module.
- **No `simpleGround` in this simulation (`NoSimpleGround mod`):**
  On a second use of a heap ground constant, `Spec` allocates a second live cell while Wasm shares
  one cached object (violating `HeapRel.disjoint`). `simpleGround` is therefore excluded here via the
  premise `NoSimpleGround mod`. Ground initializers can also have observable effects.
  See `bugs/FIR-BUG-wasm-none-ground-repeat-io.md`.
- **Optional observation filtering (`HostServices.observe : TargetOracle → ConcreteExternalEvent → Option Observed`):**
  Matches `filterMapEvents`, `filterMap_tracePrefix`, `filterMapEvents_matchesPrefix`,
  `filterMapEvents_reacts`, `filterMapEvents_silent`, `pathEmits_observed`, and `HiddenTail.stable`.
- **Tier-1 `Accepted` support (`.sourceFault` + automatic `owned_return_of_accepted_any`):**
  `general_step`, `general_behavior`, `general_refines_artifact`, `general_artifactRefines`, and
  `general_validCutIsReal` use the Tier-1 checker. They do not require a separate
  strict ownership check or an external return-ownership proof.

### Main public theorems:
1. `general_step`: single-step simulation (both immediate and post-effect source faults) over arbitrary `Code`
   and arbitrary call/label stacks, given `Accepted`, a related state and the open cases.
2. `general_behavior`: 6-way behavioral correspondence (`terminates`, `definedFail`, `exhausted`,
   `silentDiverges`, `reacts`, `sourceFault`) over arbitrary traces, worlds, and `CacheView`.
3. `owned_return_of_accepted_any`: unconditional closed `Spec.noSlots` return ownership for EVERY
   Tier-1 `Accepted` entry (regular, `simpleGround`, and `closedLazy`).
4. `general_refines_artifact`: the pre-tail-call base theorem for a supplied entry relation.
5. `general_artifactRefines`, `general_noExhaustion`, `general_validCutIsReal`: component theorems
   for `ArtifactRefines`, frugal `NoExhaustion`, and `ValidCutIsReal`.
6. `general_meetsContract` (two-run) & `general_meetsContract_of_checkOwnership`: universally
   quantified `MeetsContract (hostedModel services) art oracle tgt`.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
  Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private split_program Elided.lower from FirTalos.HostedContinuation
open private return_compiled return_source return_adapted from FirTalos.HostedReturn
open private literal_compiled from Fir.Compiler.HeapLiterals
open private projection_compiled usize_compiled scalar_compiled unbox_compiled shared_compiled
  from FirTalos.HostedReads
open private Push Push.step scalar_shape from FirTalos.HostedConstants
open private bind_success from FirTalos.HostedEntry
open private source_inc_step' source_dec_step from FirTalos.HostedDecrement
open private validator_bind_ok from FirTalos.HostedReadResolver
open private PersistentPreserved persistentPreserved_refl persistentPreserved_trans
  persistentPreserved_alloc persistentPreserved_retains persistentPreserved_release
  genuineCaches_of_persistentPreserved NoFail noFail_pure noFail_bind noFail_need
  noFail_ensure noFail_live noFail_ctorAt noFail_checkedValue noFail_continueLet
  noFail_scopeArg noFail_arrayMapM noFail_tag noFail_scalarRead noFail_unbox
  noFail_releaseAt spec_stopped from FirTalos.HostedBalancedRC
open private check_let_tail_dc' check_inc_tail_dc' check_dec_tail_dc'
  check_cases_normalized_and_alts
  evalLet_bound_matchesType letValueKind_of_matchesType
  step_code_oracle_indep from FirTalos.HostedDirectCallContract
open private readDeclaredCaches readDeclaredCachesFrom from FirTalos.HostedCacheState
open private no_fields from FirTalos.HostedInline
open private bind_eq bindList from Fir.LeanIR.Spec.OwnershipParams
open private hostedAtomic_emitted execOne_hostedAtomic_preserves_host from FirTalos.HostedTrace
open private PendingPlus PendingPlus.close PendingPlus.assumed PendingPlus.step_closed
  step_append_frames from FirTalos.HostedResetReuseContract

/-! ## 1. Structural Sub-Code & Label/Join-Point Stack Invariant (`SubCode`, `LabelStackRel`) -/

/-- Structural sub-code relation tracking that the currently executing code `sub`
is a syntactic sub-expression of a function's original `declBody`. Enables any
syntactic fragment (such as `DirectCallProgram` or concrete witnesses) to discharge
all unreachable `OpenStepObligations` directly from `st.declMem`, `st.declCode`, and
`st.bodySub`. -/
inductive SubCode : Spec.Code → Spec.Code → Prop where
  | refl (c : Spec.Code) : SubCode c c
  | letTail {d tail root} : SubCode (.let d tail) root → SubCode tail root
  | incTail {x a ch p tail root} : SubCode (.inc x a ch p tail) root → SubCode tail root
  | decTail {x a ch p k tail root} : SubCode (.dec x a ch p k tail) root → SubCode tail root
  | osetTail {x i arg tail root} : SubCode (.oset x i arg tail) root → SubCode tail root
  | usetTail {x i y tail root} : SubCode (.uset x i y tail) root → SubCode tail root
  | ssetTail {x w o y ty tail root} : SubCode (.sset x w o y ty tail) root → SubCode tail root
  | setTagTail {x tag tail root} : SubCode (.setTag x tag tail) root → SubCode tail root
  | delTail {x tail root} : SubCode (.del x tail) root → SubCode tail root
  | casesAlt {cs alt root} : alt ∈ cs.alts.toList → SubCode (.cases cs) root → SubCode alt.getCode root
  | jpBody {d k root} : SubCode (.jp d k) root → SubCode d.value root
  | jpCont {d k root} : SubCode (.jp d k) root → SubCode k root

/-- Exact lockstep invariant relating the adapter's `LabelContext`, the Talos
machine's active `.label` frames (`curLabels`), the compiler's `joinsCtx`,
`Spec.Scope.joins`, `Spec.Scope.env`, the symbolic validator's `checkLabels`,
and the current sub-code's `Flow`. -/
inductive LabelStackRel
    (mod : Spec.Module) (source : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl))
    (resTy : Option ImpureType) (declBody : Spec.Code) :
    LabelContext → List StructuredWasmFrame → Fir.Wasm.JoinPoints →
    List (FVarId × Spec.Join .bits32) → Spec.Env .bits32 →
    List Fir.Wasm.LabelTarget → Flow → Prop where
  | nil {scEnv : Spec.Env .bits32} {flow : Flow} :
      LabelStackRel mod source fn caches closureCands resTy declBody
        [] [] [] [] scEnv [] flow
  | ifElse {labels : LabelContext} {curLabels : List StructuredWasmFrame}
      {joinsCtx : Fir.Wasm.JoinPoints} {scJoins : List (FVarId × Spec.Join .bits32)}
      {scEnv : Spec.Env .bits32} {checkLabels : List Fir.Wasm.LabelTarget}
      {outerProg : Wasm.Program} {parentFlow curFlow : Flow}
      (branchSub : ∀ l ∈ curFlow.branches, l ∈ parentFlow.branches)
      (rest : LabelStackRel mod source fn caches closureCands resTy declBody
        labels curLabels joinsCtx scJoins scEnv checkLabels parentFlow) :
      LabelStackRel mod source fn caches closureCands resTy declBody
        (none :: labels) (.label 0 [] outerProg :: curLabels)
        joinsCtx scJoins scEnv checkLabels curFlow
  | jp {labels : LabelContext} {curLabels : List StructuredWasmFrame}
      {joinsCtx : Fir.Wasm.JoinPoints} {scJoins : List (FVarId × Spec.Join .bits32)}
      {jcEnv scEnv : Spec.Env .bits32} {checkLabels : List Fir.Wasm.LabelTarget}
      {d : LCNF.FunDecl .impure} {bodyCode : List Instruction}
      {bodyProg outerProg : Wasm.Program} {parentFlow curFlow : Flow}
      (envExt : EnvExtends jcEnv scEnv)
      (jpSub : ∃ k, SubCode (.jp d k) declBody)
      (bodySub : SubCode d.value declBody)
      (bodyCompiled : compileCode
        { program := mod.program
          localKinds := fn.params.toList ++ fn.locals.toList
          joins := (d.fvarId, d) :: joinsCtx
          cachedDeclarations := caches
          closureCandidates? := closureCands } d.value = .ok bodyCode)
      (bodyEmitted : instructions source fn labels bodyCode = .ok bodyProg)
      (bodyCheck : ∃ gBody, Spec.Check.code gBody d.value = .ok ())
      (bodyFlow : (∃ l ∈ curFlow.branches, l.name = d.fvarId.name) →
        ∃ bf, checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) bodyCode = .ok bf ∧
          ∀ l ∈ bf.branches, l ∈ parentFlow.branches)
      (branchSub : ∀ l ∈ curFlow.branches, l.name ≠ d.fvarId.name → l ∈ parentFlow.branches)
      (bodyHygiene : ImpureHygiene.BinderNamesUnique
        (jcEnv.map Prod.fst ++ ImpureHygiene.paramIds d.params ++
          scJoins.map Prod.fst ++ ImpureHygiene.codeBinders d.value))
      (freshJoin : d.fvarId.name ∉ scJoins.map (·.1.name))
      (rest : LabelStackRel mod source fn caches closureCands resTy declBody
        labels curLabels joinsCtx scJoins jcEnv checkLabels parentFlow) :
      LabelStackRel mod source fn caches closureCands resTy declBody
        (some d.fvarId :: labels) (.label 0 [] (bodyProg ++ outerProg) :: curLabels)
        ((d.fvarId, d) :: joinsCtx) ((d.fvarId, ⟨d, jcEnv, scJoins⟩) :: scJoins)
        scEnv ({ fvarId := d.fvarId, stack? := some [] } :: checkLabels) curFlow
  | extraJoin {labels : LabelContext} {curLabels : List StructuredWasmFrame}
      {joinsCtx : Fir.Wasm.JoinPoints} {scJoins : List (FVarId × Spec.Join .bits32)}
      {scEnv : Spec.Env .bits32} {checkLabels : List Fir.Wasm.LabelTarget} {curFlow : Flow}
      {x : FVarId} {d' : LCNF.FunDecl .impure}
      (notLive : x.name ∉ scJoins.map (·.1.name))
      (rest : LabelStackRel mod source fn caches closureCands resTy declBody
        labels curLabels joinsCtx scJoins scEnv checkLabels curFlow) :
      LabelStackRel mod source fn caches closureCands resTy declBody
        labels curLabels ((x, d') :: joinsCtx) scJoins scEnv checkLabels curFlow

theorem LabelStackRel.allLabels {mod source fn caches closureCands resTy declBody labels curLabels
    joinsCtx scJoins scEnv checkLabels curFlow}
    (h : LabelStackRel mod source fn caches closureCands resTy declBody
      labels curLabels joinsCtx scJoins scEnv checkLabels curFlow) :
    AllLabels curLabels := by
  induction h with
  | nil => trivial
  | ifElse _ _ ih => exact ih
  | jp _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | extraJoin _ _ ih => exact ih

theorem LabelStackRel.join_subCode {mod source fn caches closureCands resTy declBody labels curLabels
    joinsCtx scJoins scEnv checkLabels curFlow j jc}
    (h : LabelStackRel mod source fn caches closureCands resTy declBody
      labels curLabels joinsCtx scJoins scEnv checkLabels curFlow)
    (hLook : scJoins.lookup j = some jc) :
    ∃ k, SubCode (.jp jc.decl k) declBody := by
  induction h with
  | nil => simp [List.lookup] at hLook
  | ifElse _ _ ih => exact ih hLook
  | @jp _ _ _ _ _ _ _ d' _ _ _ _ _ _ jpSub _ _ _ _ _ _ _ _ _ ih =>
      simp only [List.lookup] at hLook
      by_cases hHit : j = d'.fvarId
      · subst hHit; simp only [beq_self_eq_true, Option.some.injEq] at hLook; subst jc; exact jpSub
      · simp only [beq_eq_false_iff_ne.mpr hHit] at hLook; exact ih hLook
  | extraJoin _ _ ih => exact ih hLook

theorem LabelStackRel.weakenFlow {mod source fn caches closureCands resTy declBody labels curLabels
    joinsCtx scJoins scEnv checkLabels curFlow newFlow}
    (h : LabelStackRel mod source fn caches closureCands resTy declBody
      labels curLabels joinsCtx scJoins scEnv checkLabels curFlow)
    (hSub : ∀ l ∈ newFlow.branches, l ∈ curFlow.branches) :
    LabelStackRel mod source fn caches closureCands resTy declBody
      labels curLabels joinsCtx scJoins scEnv checkLabels newFlow := by
  induction h with
  | nil => exact .nil
  | ifElse bSub rest _ =>
      exact .ifElse (fun l hl => bSub l (hSub l hl)) rest
  | jp envExt jpSub bSubCode bComp bEmit bChk bFl bSub bHyg fresh rest _ =>
      exact .jp envExt jpSub bSubCode bComp bEmit bChk
        (fun ⟨l, hl, hn⟩ => bFl ⟨l, hSub l hl, hn⟩)
        (fun l hl hne => bSub l (hSub l hl) hne)
        bHyg fresh rest
  | extraJoin notLive _ ih =>
      exact .extraJoin notLive (ih hSub)

theorem LabelStackRel.extendEnv {mod source fn caches closureCands resTy declBody labels curLabels
    joinsCtx scJoins scEnv scEnv' checkLabels curFlow}
    (h : LabelStackRel mod source fn caches closureCands resTy declBody
      labels curLabels joinsCtx scJoins scEnv checkLabels curFlow)
    (hExt : EnvExtends scEnv scEnv') :
    LabelStackRel mod source fn caches closureCands resTy declBody
      labels curLabels joinsCtx scJoins scEnv' checkLabels curFlow := by
  induction h with
  | nil => exact .nil
  | ifElse bSub _ ih => exact .ifElse bSub (ih hExt)
  | jp envExt jpSub bSubCode bComp bEmit bChk bFl bSub bHyg fresh rest _ =>
      exact .jp (envExt.trans hExt) jpSub bSubCode bComp bEmit bChk bFl bSub bHyg fresh rest
  | extraJoin notLive _ ih => exact .extraJoin notLive (ih hExt)

theorem AllEmptyLabels.append {a b : List StructuredWasmFrame}
    (ha : AllEmptyLabels a) (hb : AllEmptyLabels b) : AllEmptyLabels (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons f rest ih =>
      cases f with
      | label r vs _ =>
          cases r with
          | zero => cases vs with | nil => exact ih ha | cons _ _ => exact False.elim ha
          | succ _ => exact False.elim ha
      | _ => exact False.elim ha

theorem LabelStackRel.pushEmptyNones {mod source fn caches closureCands resTy declBody labels curLabels
    joinsCtx scJoins scEnv checkLabels curFlow branchFlow}
    (h : LabelStackRel mod source fn caches closureCands resTy declBody
      labels curLabels joinsCtx scJoins scEnv checkLabels curFlow)
    (extraLabels : List StructuredWasmFrame) (nNone : Nat)
    (hLen : extraLabels.length = nNone)
    (hEmpty : AllEmptyLabels extraLabels)
    (hSub : ∀ l ∈ branchFlow.branches, l ∈ curFlow.branches) :
    LabelStackRel mod source fn caches closureCands resTy declBody
      (List.replicate nNone none ++ labels) (extraLabels ++ curLabels)
      joinsCtx scJoins scEnv checkLabels branchFlow := by
  induction extraLabels generalizing nNone with
  | nil =>
      cases hLen
      exact h.weakenFlow hSub
  | cons f fs ih =>
      cases nNone with
      | zero => simp at hLen
      | succ k =>
          cases f with
          | label r vs prog =>
              cases r with
              | succ _ => exact False.elim hEmpty
              | zero =>
                  cases vs with
                  | cons _ _ => exact False.elim hEmpty
                  | nil =>
                      simp only [List.replicate_succ, List.cons_append]
                      exact .ifElse (fun _ hl => hl) (ih k (by simpa using hLen) hEmpty)
          | _ => exact False.elim hEmpty

/-- Looking up an active join point `j` with `scJoins.lookup j = some jc` and
`j ∈ curFlow.branches` recovers the exact target `.label 0 [] (bodyProg ++ outerProg)`
at depth `findLabel? labels j = some depth`, together with the restored outer
`LabelStackRel` and full validation/compilation/hygiene invariants for `jc.decl.value`! -/
theorem LabelStackRel.lookupJoin {mod source fn caches closureCands resTy declBody labels curLabels
    joinsCtx scJoins scEnv checkLabels curFlow j jc}
    (h : LabelStackRel mod source fn caches closureCands resTy declBody
      labels curLabels joinsCtx scJoins scEnv checkLabels curFlow)
    (hLook : scJoins.lookup j = some jc)
    (hInBr : j ∈ curFlow.branches) :
    ∃ (depth : Nat) (skipLabels restLabels : List StructuredWasmFrame)
      (bodyCode : List Instruction) (bodyProg outerProg : Wasm.Program)
      (targetLabels : LabelContext) (targetJoinsCtx : Fir.Wasm.JoinPoints)
      (targetCheckLabels : List Fir.Wasm.LabelTarget) (targetFlow : Flow),
      findJoinPoint? joinsCtx j = some jc.decl ∧
      findLabel? labels j = some depth ∧
      curLabels = skipLabels ++ (.label 0 [] (bodyProg ++ outerProg) :: restLabels) ∧
      skipLabels.length = depth ∧
      AllLabels skipLabels ∧
      EnvExtends jc.env scEnv ∧
      SubCode jc.decl.value declBody ∧
      compileCode
        { program := mod.program
          localKinds := fn.params.toList ++ fn.locals.toList
          joins := (jc.decl.fvarId, jc.decl) :: targetJoinsCtx
          cachedDeclarations := caches
          closureCandidates? := closureCands } jc.decl.value = .ok bodyCode ∧
      instructions source fn targetLabels bodyCode = .ok bodyProg ∧
      checkInstructions (fnCheckContextWithLabels source fn targetCheckLabels) (some []) bodyCode =
        .ok targetFlow ∧
      (∃ gBody, Spec.Check.code gBody jc.decl.value = .ok ()) ∧
      ImpureHygiene.BinderNamesUnique
        (jc.env.map Prod.fst ++ ImpureHygiene.paramIds jc.decl.params ++
          jc.joins.map Prod.fst ++ ImpureHygiene.codeBinders jc.decl.value) ∧
      LabelStackRel mod source fn caches closureCands resTy declBody
        targetLabels restLabels ((jc.decl.fvarId, jc.decl) :: targetJoinsCtx)
        jc.joins jc.env targetCheckLabels targetFlow := by
  induction h with
  | nil => simp [List.lookup] at hLook
  | @ifElse labels' curLabels' joinsCtx' scJoins' scEnv' checkLabels' outerProg' parentFlow' curFlow'
      bSub rest ih =>
      obtain ⟨depth, skip, restL, bCode, bProg, oProg, tLbls, tJCtx, tChkLbls, tFlow,
        hFJ, hFL, hCL, hSLen, hSAll, hEE, hBSubC, hBC, hBE, hBChk, hG, hHyg, hRestRel⟩ :=
        ih hLook (bSub j hInBr)
      refine ⟨depth + 1, .label 0 [] outerProg' :: skip, restL, bCode, bProg, oProg,
        tLbls, tJCtx, tChkLbls, tFlow, hFJ, by simp [findLabel?, hFL],
        by rw [hCL]; rfl, by simp [hSLen], hSAll, hEE, hBSubC, hBC, hBE, hBChk, hG, hHyg, hRestRel⟩
  | @jp labels' curLabels' joinsCtx' scJoins' jcEnv' scEnv' checkLabels' d' bCode'
      bProg' oProg' parentFlow' curFlow' envExt _ bSubCode bComp bEmit bChk bFl bSub bHyg fresh rest ih =>
      simp only [List.lookup] at hLook
      by_cases hHit : j = d'.fvarId
      · subst hHit
        simp only [beq_self_eq_true, Option.some.injEq] at hLook
        subst jc
        obtain ⟨bf, hBf, hBfSub⟩ := bFl ⟨d'.fvarId, hInBr, rfl⟩
        refine ⟨0, [], curLabels', bCode', bProg', oProg', labels', joinsCtx', checkLabels', bf,
          by simp [findJoinPoint?], by simp [findLabel?], rfl, rfl, trivial, envExt, bSubCode,
          bComp, bEmit, hBf, bChk, bHyg, .extraJoin fresh (rest.weakenFlow hBfSub)⟩
      · have hBeqF : (j == d'.fvarId) = false := beq_eq_false_iff_ne.mpr hHit
        simp only [hBeqF] at hLook
        have hNameNe : j.name ≠ d'.fvarId.name := by
          intro hEq
          cases j; cases d'.fvarId; simp only at hEq; subst hEq; exact hHit rfl
        have hNameNeSymm : (d'.fvarId.name == j.name) = false :=
          beq_eq_false_iff_ne.mpr (Ne.symm hNameNe)
        obtain ⟨depth, skip, restL, bCode, bProg, oProg, tLbls, tJCtx, tChkLbls, tFlow,
          hFJ, hFL, hCL, hSLen, hSAll, hEE, hBSubC, hBC, hBE, hBChk, hG, hHyg, hRestRel⟩ :=
          ih hLook (bSub j hInBr hNameNe)
        refine ⟨depth + 1, .label 0 [] (bProg' ++ oProg') :: skip, restL, bCode, bProg, oProg,
          tLbls, tJCtx, tChkLbls, tFlow,
          by simp [findJoinPoint?, hNameNeSymm, hFJ],
          by simp [findLabel?, hNameNeSymm, hFL],
          by rw [hCL]; rfl, by simp [hSLen], hSAll, hEE.trans envExt, hBSubC,
          hBC, hBE, hBChk, hG, hHyg, hRestRel⟩
  | @extraJoin labels' curLabels' joinsCtx' scJoins' scEnv' checkLabels' curFlow' x d' notLive rest ih =>
      obtain ⟨depth, skip, restL, bCode, bProg, oProg, tLbls, tJCtx, tChkLbls, tFlow,
        hFJ, hFL, hCL, hSLen, hSAll, hEE, hBSubC, hBC, hBE, hBChk, hG, hHyg, hRestRel⟩ :=
        ih hLook hInBr
      have hJIn : j.name ∈ scJoins'.map (·.1.name) := by
        obtain ⟨l, r, hEq, _⟩ := List.lookup_eq_some_iff.mp hLook
        exact List.mem_map.mpr ⟨(j, jc), by rw [hEq]; simp, rfl⟩
      have hXNe : x.name ≠ j.name := fun hEq => notLive (hEq ▸ hJIn)
      refine ⟨depth, skip, restL, bCode, bProg, oProg, tLbls, tJCtx, tChkLbls, tFlow,
        by simp [findJoinPoint?, beq_eq_false_iff_ne.mpr hXNe, hFJ],
        hFL, hCL, hSLen, hSAll, hEE, hBSubC, hBC, hBE, hBChk, hG, hHyg, hRestRel⟩

/-! ## 2. General Multi-Frame Call Stack Relation (`GeneralFrameStackRel`) -/

/-- Extensible call-stack relation matching `List (Spec.Frame .bits32)` against
`List StructuredWasmFrame`. Handles empty stacks (`.nil`) and `.bind` frames
directly, and exposes `.custom` for future `.apply`/`.cache`/`.ground`/`.init`
frame plugins. -/
inductive GeneralFrameStackRel
    (mod : Spec.Module) (art : HostedArtifact)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl))
    (CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop) :
    List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop where
  | nil {am : AddrMap} {retKind : AbiKind} :
      GeneralFrameStackRel mod art caches closureCands CustomFrame [] [] am retKind
  | bind {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
      {callerDecl : Spec.Decl} {callerBody tail : Spec.Code}
      {callerFn : Fir.Wasm.Function} {callerLabels : LabelContext}
      {callerJoinsCtx : Fir.Wasm.JoinPoints}
      {callerCheckLabels : List Fir.Wasm.LabelTarget} {callerFlow : Flow}
      {callerSc : Spec.Scope .bits32} {y : FVarId} {letTy callerResTy : ImpureType}
      {yIdx : Nat} {restCode : List Instruction} {restProg callerOuter : Wasm.Program}
      {callerLs : Wasm.Locals} {callerCurLabels : List StructuredWasmFrame}
      {amSaved am : AddrMap} {calleeRetKind callerRetKind ky : AbiKind}
      (callerMem : callerDecl ∈ mod.program.decls)
      (callerCode : callerDecl.value = .code callerBody)
      (callerLowered : lowerDeclWithClosureCandidates mod.program caches closureCands callerDecl =
        .ok (some callerFn))
      (callerResults : callerFn.results = #[callerRetKind])
      (callerTailSub : SubCode tail callerBody)
      (callerCheck : ∃ g, Spec.Check.code g tail = .ok ())
      (callerDeclTy : ImpureType.ofExpr? callerDecl.type = some callerResTy)
      (callerResEq : callerSc.result = some callerResTy)
      (callerLetKept : letTy ≠ .erased ∧ letTy ≠ .void)
      (callerCompiled : compileCode
        { program := mod.program
          localKinds := callerFn.params.toList ++ callerFn.locals.toList
          joins := callerJoinsCtx
          cachedDeclarations := caches
          closureCandidates? := closureCands } tail = .ok restCode)
      (callerEmitted : instructions art.symbolic callerFn callerLabels restCode = .ok restProg)
      (callerRestChecked :
        checkInstructions (fnCheckContextWithLabels art.symbolic callerFn callerCheckLabels)
          (some []) restCode = .ok callerFlow)
      (callerYSlot : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) y = some yIdx)
      (callerYKind : findLocalKind? (callerFn.params.toList ++ callerFn.locals.toList) y = some ky)
      (callerCompat : calleeRetKind.leanCompatible ky = true)
      (callerNodup : ((callerFn.params.toList ++ callerFn.locals.toList).map fun r => r.fst.name).Nodup)
      (callerRetSound : ∀ ky' v, callerRetKind.leanCompatible ky' = true →
        v.matchesType callerResTy = true → ValueMatchesKind ky' v)
      (callerImage : LocalImage amSaved callerSc (fun _ => True) callerFn callerLs)
      (callerKindSound : KindSound (callerFn.params.toList ++ callerFn.locals.toList) callerSc)
      (callerHygiene : ImpureHygiene.BinderNamesUnique
        (callerSc.env.map Prod.fst ++ callerSc.joins.map Prod.fst ++
          (y :: ImpureHygiene.codeBinders tail)))
      (callerLabelStack : LabelStackRel mod art.symbolic callerFn caches closureCands
        callerSc.result callerBody callerLabels callerCurLabels callerJoinsCtx callerSc.joins
        callerSc.env callerCheckLabels callerFlow)
      (amExt : amSaved.Extends am)
      (tailStack : GeneralFrameStackRel mod art caches closureCands CustomFrame
        sRest wRest amSaved callerRetKind) :
      GeneralFrameStackRel mod art caches closureCands CustomFrame
        (.bind callerSc y letTy tail :: sRest)
        (.call 1 [] callerLs (.localSet yIdx :: (restProg ++ callerOuter)) ::
          (callerCurLabels ++ wRest))
        am calleeRetKind
  | custom {sFrames : List (Spec.Frame .bits32)} {wFrames : List StructuredWasmFrame}
      {am : AddrMap} {retKind : AbiKind}
      (hCustom : CustomFrame sFrames wFrames am retKind) :
      GeneralFrameStackRel mod art caches closureCands CustomFrame sFrames wFrames am retKind

/-- O(1) `AddrMap` monotonicity for `GeneralFrameStackRel` (assuming `CustomFrame`
is monotonic in `AddrMap`). -/
theorem GeneralFrameStackRel.mono {mod art caches closureCands CustomFrame
    sFrames wFrames am am' retKind}
    (hCustomMono : ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk)
    (hStack : GeneralFrameStackRel mod art caches closureCands CustomFrame sFrames wFrames am retKind)
    (hExt : am.Extends am') :
    GeneralFrameStackRel mod art caches closureCands CustomFrame sFrames wFrames am' retKind := by
  cases hStack with
  | nil => exact .nil
  | bind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 amExt tailStack =>
      exact .bind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
        (amExt.trans hExt) tailStack
  | custom hC => exact .custom (hCustomMono hC hExt)

/-! ## 3. General Simulation Invariant (`SimStateRel`) -/

/-- Explicit module premise excluding `simpleGround` declarations from the
general hosted simulation. On a second use of a heap ground constant, `Spec`
can allocate a second live cell while Wasm shares one cached object, violating
`HeapRel.disjoint`. -/
def NoSimpleGround (mod : Spec.Module) : Prop :=
  ∀ d ∈ mod.program.decls, (mod.metaOf d.name).initClass ≠ .simpleGround

/-- A cached call's index in the compiler context selects exactly the row
with that name and result kind in the generated instance. Ground initializers
are outside the supported cache semantics. -/
def CacheLayout (mod : Spec.Module) (art : HostedArtifact) (caches : Array Name) : Prop :=
  ∀ name decl kind slot, mod.program.findDecl? name = some decl →
    effectiveDeclarationResultKind? decl = some kind →
    caches.findIdx? (· == name) = some slot →
    (cacheDeclarations art.symbolic)[slot]? = some (name, kind) ∧
      (mod.metaOf name).initClass ≠ .simpleGround

/-- General multi-function simulation state relating an arbitrary `Spec.State .bits32`
at `.code sc body` (arbitrary `body : LCNF.Code .impure`, arbitrary `sFrames`,
arbitrary `rt`) to a `StructuredWasmState Host` on `hostedModel services`.
Uses:
- `Fir.Wasm.Concrete.SpecHeap.WithinBudget` guarded by `budgetGuard` (instantiated
  with `Frugal mod (LiveMappedHeapRel tables) oracle tgt` in `general_meetsContract`),
- physical slots and typed cache values from `FirTalos.HostedInstanceImage`,
- guarded `genuineLift` (requiring `GenuineCaches mod oracle input.rt`, so Run 2 on
  a frugal `chargedBudget` oracle needs no `GenuineCaches`),
- optional observation filtering `store.host.runtime.trace.filterMap (services.observe tgt)`,
- NO `oracleAgree` (two-run `general_meetsContract` runs separately on `oracle` and
  on the frugal oracle, tied by target determinism). -/
structure SimStateRel
    (mod : Spec.Module) (entry : Name) (art : HostedArtifact)
    (tables : ClosureTables) (hosts : FirTalos.Concrete.ResolvedHosts)
    (services : HostServices) (oracle : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl))
    (CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop)
    (budgetGuard : Prop)
    (input : SourceInput) (init : TargetInit) (am0 : AddrMap)
    (initial : StructuredWasmState Host) where
  n : Nat
  time : Nat
  decl : Spec.Decl
  declBody : Spec.Code
  fn : Fir.Wasm.Function
  labels : LabelContext
  joinsCtx : Fir.Wasm.JoinPoints
  checkLabels : List Fir.Wasm.LabelTarget
  curFlow : Flow
  sc : Spec.Scope .bits32
  body : Spec.Code
  sFrames : List (Spec.Frame .bits32)
  rt : Spec.Runtime .bits32
  am : AddrMap
  store : Wasm.Store Host
  ls : Wasm.Locals
  code : List Instruction
  prog : Wasm.Program
  outer : Wasm.Program
  curLabels : List StructuredWasmFrame
  restWasm : List StructuredWasmFrame
  resTy : ImpureType
  retKind : AbiKind
  declMem : decl ∈ mod.program.decls
  declCode : decl.value = .code declBody
  /-- Keep the declaration that produced the local slots across calls and jumps. -/
  lowered : lowerDeclWithClosureCandidates mod.program caches closureCands decl = .ok (some fn)
  results : fn.results = #[retKind]
  bodySub : SubCode body declBody
  checkCode : ∃ g, Spec.Check.code g body = .ok ()
  declTy : ImpureType.ofExpr? decl.type = some resTy
  resEq : sc.result = some resTy
  retSound : ∀ ky v, retKind.leanCompatible ky = true →
    v.matchesType resTy = true → ValueMatchesKind ky v
  compiled : compileCode
    { program := mod.program
      localKinds := fn.params.toList ++ fn.locals.toList
      joins := joinsCtx
      cachedDeclarations := caches
      closureCandidates? := closureCands } body = .ok code
  emitted : instructions art.symbolic fn labels code = .ok prog
  validated : checkInstructions (fnCheckContextWithLabels art.symbolic fn checkLabels)
    (some []) code = .ok curFlow
  nodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup
  image : LocalImage am sc (fun _ => True) fn ls
  emptyStack : ls.values = []
  kindSound : KindSound (fn.params.toList ++ fn.locals.toList) sc
  hygiene : ImpureHygiene.BinderNamesUnique
    (sc.env.map Prod.fst ++ sc.joins.map Prod.fst ++ ImpureHygiene.codeBinders body)
  labelStack : LabelStackRel mod art.symbolic fn caches closureCands sc.result declBody
    labels curLabels joinsCtx sc.joins sc.env checkLabels curFlow
  stackRel : GeneralFrameStackRel mod art caches closureCands CustomFrame sFrames restWasm am retKind
  sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
    (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, sFrames, rt⟩
  traceRel : TraceRel Eq
    (store.host.runtime.trace.filterMap (services.observe tgt))
    (publicObservedTrace mod rt.trace)
  worldEq : store.host.runtime.world = rt.world
  hiddenWorld : ∀ (i : Nat), i ≤ store.host.runtime.trace.size →
    (∀ j, i ≤ j → (hj : j < store.host.runtime.trace.size) →
      services.observe tgt store.host.runtime.trace[j] = none) →
    (match i with
     | 0 => init.world
     | k + 1 =>
       match store.host.runtime.trace[k]? with
       | some e => e.worldAfter
       | none => init.world) = store.host.runtime.world
  cachesRel : InstanceImage art init am rt.globals store
  cacheLayout : CacheLayout mod art caches
  genuineLift : ∀ {h' : Spec.Heap .bits32}, GenuineCaches mod oracle input.rt →
    PersistentPreserved rt.heap h' →
    GenuineCaches mod oracle { rt with heap := h' }
  amExt : am0.Extends am
  heapRel : HeapRel tables rt.heap store.host.runtime.heap am
  descriptors : store.host.closureDescriptors = tables.descriptors
  ready : clearFailure store = store
  chargeKeep : budgetGuard → WithinBudget init.state.mem input.rt →
    WithinBudget store.host.runtime.heap rt
  targetAt : atTime (returnMachine (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env) initial time =
    .inr ⟨store, .running ls (prog ++ outer), curLabels ++ restWasm⟩

/-- Current compiler `Fir.Wasm.Context` for a matched `SimStateRel`. -/
def SimStateRel.ctx {mod entry art tables hosts services oracle tgt caches closureCands CustomFrame
    budgetGuard input init am0 initial}
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame
      budgetGuard input init am0 initial) : Fir.Wasm.Context :=
  { program := mod.program
    localKinds := st.fn.params.toList ++ st.fn.locals.toList
    joins := st.joinsCtx
    cachedDeclarations := caches
    closureCandidates? := closureCands }

/-- Direct projection from `SimStateRel` to `CodeImage` whenever `budgetGuard` and
`WithinCharge` hold (e.g. `traceBytes st.rt.trace = 0`), enabling direct composition with
`CodeImage.advance_pap`, `CodeImage.advanceUnder`, `CodeImage.advanceSaturated`,
`CodeImage.advanceCacheHit`, `CodeImage.advanceCacheMiss`, and `CodeImage.advance_*`! -/
theorem SimStateRel.toCodeImage {mod entry art tables hosts services oracle tgt caches closureCands
    CustomFrame budgetGuard input init am0 initial}
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame
      budgetGuard input init am0 initial)
    (hGuard : budgetGuard)
    (hWithin : WithinCharge init.state.mem input.rt.heap)
    (hZero : traceBytes st.rt.trace = 0) :
    CodeImage mod tables am0 st.ctx art.symbolic st.fn st.labels [] st.outer
      (st.curLabels ++ st.restWasm) (fun tr => tr.filterMap (services.observe tgt)) Eq
      ⟨.code st.sc st.body, st.sFrames, st.rt⟩
      ⟨st.store, .running st.ls (st.prog ++ st.outer), st.curLabels ++ st.restWasm⟩ :=
  ⟨st.traceRel, st.worldEq, rfl,
    st.sc, st.body, st.code, st.prog, st.ls, st.am,
    rfl, st.compiled, st.emitted, rfl, st.emptyStack, st.amExt,
    st.heapRel,
    (by
      have hB := st.chargeKeep hGuard (WithinCharge.budget hWithin)
      unfold WithinBudget at hB
      unfold WithinCharge
      dsimp only
      omega),
    ⟨st.image⟩⟩

/-! ## 4. General Step Outcome & Minimal `OpenStepObligations` -/

/-- Outcome of one general simulation step from `st : SimStateRel` (6 outcomes,
including `.sourceFault` so Tier-1 `Accepted` sources require NO `NoFault` /
`checkOwnership` assumption!). -/
inductive GeneralStepOutcome
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame
      budgetGuard input init am0 initial) : Type where
  | topReturn
      (finalN finalTime : Nat) (finalRt : Spec.Runtime .bits32)
      (v : Spec.Value .bits32) (c : ConcreteValue) (am' : AddrMap)
      (finalStore : Wasm.Store Host)
      (hSrc : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) finalN = .inr ⟨.ret v, [], finalRt⟩)
      (hTr : TraceRel Eq
        (finalStore.host.runtime.trace.filterMap (services.observe tgt))
        (publicObservedTrace mod finalRt.trace))
      (hW : finalStore.host.runtime.world = finalRt.world)
      (hCaches : CacheView (instanceSlots art) am' finalRt.globals (readInstance art init finalStore))
      (hGenuine : GenuineCaches mod oracle input.rt → GenuineCaches mod oracle finalRt)
      (hExt : am0.Extends am')
      (hHeap : HeapRel tables finalRt.heap finalStore.host.runtime.heap am')
      (hVal : SpecValueRel am' c v)
      (hTerm : atTime (returnMachine (readInstance art init) (services.trap tgt)
          art.adapted.wasmModule hosts.env) initial finalTime =
        .inl (.terminates finalStore.host.runtime.trace finalStore.host.runtime.world
          ⟨⟨finalStore.host.runtime.heap, readInstance art init finalStore⟩, c⟩)) :
      GeneralStepOutcome st
  | definedFail
      (finalN finalTime : Nat) (finalTr : Array (Spec.Event .bits32))
      (finalWorld : Nat) (why : DefinedFailure)
      (finalTgtTr : Array ConcreteExternalEvent)
      (hSrc : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) finalN =
        .inl (.definedFail finalTr finalWorld why))
      (hTr : TraceRel Eq
        (finalTgtTr.filterMap (services.observe tgt))
        (publicObservedTrace mod finalTr))
      (hStop : atTime (returnMachine (readInstance art init) (services.trap tgt)
          art.adapted.wasmModule hosts.env) initial finalTime =
        .inl (.definedFail finalTgtTr finalWorld why)) :
      GeneralStepOutcome st
  | exhaustion
      (failAt : Nat) (witness : ExhaustionWitness)
      (cut : ValidCut (classifyHeapTrap (viewEvents id) (services.trap tgt))
        art.adapted.wasmModule hosts.env initial failAt)
      (hNoRoom : budgetGuard → WithinBudget init.state.mem input.rt →
        (∀ n s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) n = .inr s →
          heapBytes s.rt.heap + traceBytes s.rt.trace ≤ floorBytes) → False)
      (hIdx : witness.stepIndex = failAt)
      (hClass : classifyHeapTrap (viewEvents id) (services.trap tgt) failAt cut.trapStore =
        .exhausted st.store.host.runtime.trace st.store.host.runtime.world witness)
      (hLive : ∃ s, atTime (returnMachine (readInstance art init) (services.trap tgt)
          art.adapted.wasmModule hosts.env) initial failAt = .inr s)
      (hStop : atTime (returnMachine (readInstance art init) (services.trap tgt)
          art.adapted.wasmModule hosts.env) initial (failAt + 1) =
        .inl (.exhausted st.store.host.runtime.trace st.store.host.runtime.world witness)) :
      GeneralStepOutcome st
  | sourceFault
      (faultN : Nat) (faultTr : Array (Spec.Event .bits32))
      (hFault : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) faultN = .inl (.goesWrong faultTr))
      (hTrEq : faultTr = st.rt.trace) :
      GeneralStepOutcome st
  /-- A callback can publish its event before the receiving let rejects a
  narrowed value. Use the actual target state where the same public prefix
  is already visible. -/
  | sourceFaultAfter
      (faultN : Nat) (faultTr : Array (Spec.Event .bits32))
      (hFault : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) faultN = .inl (.goesWrong faultTr))
      (time : Nat) (state : StructuredWasmState Host)
      (atTarget : atTime (returnMachine (readInstance art init) (services.trap tgt)
        art.adapted.wasmModule hosts.env) initial time = .inr state)
      (trace : TraceRel Eq ((hostedTrace state).filterMap (services.observe tgt))
        (publicObservedTrace mod faultTr)) :
      GeneralStepOutcome st
  | next
      (st' : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame
        budgetGuard input init am0 initial)
      (hN : st.n < st'.n)
      (hTimeGe : st.time ≤ st'.time)
      (hProg : st.time < st'.time ∨ sizeOf st'.body < sizeOf st.body) :
      GeneralStepOutcome st

/-- Semantic cases still needed by the general step theorem. The lookup table
and frame extension law are shared inputs to the other cases. -/
structure OpenStepObligations
    (mod : Spec.Module) (entry : Name) (art : HostedArtifact)
    (tables : ClosureTables) (hosts : FirTalos.Concrete.ResolvedHosts)
    (services : HostServices) (oracle : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl))
    (CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop)
    (budgetGuard : Prop)
    (input : SourceInput) (init : TargetInit) (am0 : AddrMap)
    (initial : StructuredWasmState Host) where
  /-- `AddrMap` monotonicity for any custom call-stack frames. -/
  customFrameMono :
    ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk
  /-- Lookup table of directly-callable (pre-tail-call) internal `.code` declarations. -/
  internalFunc? : ∀ (d : Spec.Decl) (body : Spec.Code),
    d ∈ mod.program.decls → d.value = .code body →
    Option (GeneralInternalFuncEntry mod art caches closureCands d body)
  /-- A cold nullary constant call. Hits are handled by the general theorem. -/
  cachedCall :
    ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands
        CustomFrame budgetGuard input init am0 initial)
      (d : LCNF.LetDecl .impure) (callee : Name) (tail : Spec.Code),
      st.body = .let d tail → d.value = .fap callee #[] →
      st.rt.globals.lookup callee = none → Nonempty (GeneralStepOutcome st)
  /-- 2. External / primitive / `panicCore` `.fap` calls (host `oracle` / `PrimitiveTable`). -/
  externalCall :
    ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands
        CustomFrame budgetGuard input init am0 initial)
      (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
      (calleeDecl : Spec.Decl) (attr : ExternAttrData),
      st.body = .let d tail → d.value = .fap callee args → args.isEmpty = false →
      mod.program.findDecl? callee = some calleeDecl → calleeDecl.value = .extern attr →
      Nonempty (GeneralStepOutcome st)
  /-- 3. Non-direct internal `.fap` fallback (non-regular `initClass`, erased/void let or
      return types or declarations absent from `internalFunc?`). -/
  internalCallFallback :
    ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands
        CustomFrame budgetGuard input init am0 initial)
      (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
      (calleeDecl : Spec.Decl) (calleeBody : Spec.Code)
      (hMem : calleeDecl ∈ mod.program.decls) (hCode : calleeDecl.value = .code calleeBody),
      st.body = .let d tail → d.value = .fap callee args → args.isEmpty = false →
      mod.program.findDecl? callee = some calleeDecl →
      (internalFunc? calleeDecl calleeBody hMem hCode = none ∨
        (mod.metaOf callee).initClass ≠ .regular ∨
        (∃ t, ImpureType.ofExpr? d.type = some t ∧ (t = .erased ∨ t = .void)) ∨
        (∃ t, ImpureType.ofExpr? calleeDecl.type = some t ∧ (t = .erased ∨ t = .void))) →
      Nonempty (GeneralStepOutcome st)

  /-- 4. Return into a non-`.bind` custom stack frame (`.closureBind`, `.apply`, `.cacheTop`/`.cacheNested`, `.init`). -/
  customFrameReturn :
    ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands
        CustomFrame budgetGuard input init am0 initial)
      (x : FVarId),
      st.body = .return x → CustomFrame st.sFrames st.restWasm st.am st.retKind →
      (∃ v, st.sc.get x = .ok v ∧ v.matchesType st.resTy = true) →
      Nonempty (GeneralStepOutcome st)


/-! ## 5. Hygiene & Oracle-Agreement Preservation Lemmas -/

private theorem binderNamesUnique_perm {xs ys : List FVarId}
    (h : ImpureHygiene.BinderNamesUnique xs) (hPerm : xs.Perm ys) :
    ImpureHygiene.BinderNamesUnique ys := by
  have hNd : (xs.map (·.name)).Nodup := List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr h)
  have hNdY : (ys.map (·.name)).Nodup := (hPerm.map (·.name)).nodup_iff.mp hNd
  exact List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hNdY)

private theorem binderNamesUnique_let_step {env joins tailB : List FVarId} {x : FVarId}
    (h : ImpureHygiene.BinderNamesUnique (env ++ joins ++ (x :: tailB))) :
    (∀ y ∈ env, y.name ≠ x.name) ∧
    ImpureHygiene.BinderNamesUnique ((x :: env) ++ joins ++ tailB) := by
  have hApp := List.pairwise_append.mp h
  have hTail := List.pairwise_cons.mp hApp.2.1
  constructor
  · intro y hy
    exact hApp.2.2 y (List.mem_append_left _ hy) x (by simp)
  · apply binderNamesUnique_perm h
    have p1 : ((env ++ joins) ++ (x :: tailB)).Perm (x :: ((env ++ joins) ++ tailB)) :=
      List.perm_middle
    simpa [List.append_assoc] using p1

private theorem binderNamesUnique_jp_step {env joins pIds bodyB contB : List FVarId} {j : FVarId}
    (h : ImpureHygiene.BinderNamesUnique (env ++ joins ++ (j :: (pIds ++ bodyB ++ contB)))) :
    j.name ∉ joins.map (·.name) ∧
    ImpureHygiene.BinderNamesUnique (env ++ (j :: joins) ++ contB) ∧
    ImpureHygiene.BinderNamesUnique (env ++ pIds ++ joins ++ bodyB) := by
  have hApp := List.pairwise_append.mp h
  refine ⟨?_, ?_, ?_⟩
  · intro hIn
    obtain ⟨u, hu, hName⟩ := List.mem_map.mp hIn
    exact hApp.2.2 u (List.mem_append_right _ hu) j (by simp) hName
  · have hSub : (env ++ joins ++ (j :: contB)).Sublist
        (env ++ joins ++ (j :: (pIds ++ bodyB ++ contB))) := by
      apply List.Sublist.append (List.Sublist.refl _)
      apply List.Sublist.cons_cons
      exact List.sublist_append_right _ _
    apply binderNamesUnique_perm (h.sublist hSub)
    simpa [List.append_assoc] using
      List.Perm.append_left env (List.perm_middle (l₁ := joins) (a := j) (l₂ := contB))
  · have hSub : (env ++ joins ++ (pIds ++ bodyB)).Sublist
        (env ++ joins ++ (j :: (pIds ++ bodyB ++ contB))) := by
      apply List.Sublist.append (List.Sublist.refl _)
      apply List.Sublist.cons
      exact List.sublist_append_left _ _
    apply binderNamesUnique_perm (h.sublist hSub)
    have p1 : (joins ++ pIds).Perm (pIds ++ joins) := List.perm_append_comm
    have p2 : (env ++ ((joins ++ pIds) ++ bodyB)).Perm (env ++ ((pIds ++ joins) ++ bodyB)) :=
      List.Perm.append_left env (List.Perm.append_right bodyB p1)
    simpa [List.append_assoc] using p2

private theorem binderNamesUnique_jmp_step {jcEnv pIds jcJoins bodyB : List FVarId}
    {ps : List Spec.Param} {bs : List (Spec.Value .bits32)}
    (hPIds : pIds = ps.map (·.fvarId))
    (hLen : bs.length = ps.length)
    (h : ImpureHygiene.BinderNamesUnique (jcEnv ++ pIds ++ jcJoins ++ bodyB)) :
    (ps.map fun p => p.fvarId.name).Nodup ∧
    ImpureHygiene.BinderNamesUnique
      (((Spec.RC.pairs ps bs).reverse.map Prod.fst ++ jcEnv) ++ jcJoins ++ bodyB) := by
  have hMapPairs : ∀ (qs : List Spec.Param) (vs : List (Spec.Value .bits32)),
      vs.length = qs.length → (Spec.RC.pairs qs vs).map Prod.fst = qs.map (·.fvarId) := by
    intro qs; induction qs with
    | nil => intro vs _; cases vs <;> simp [Spec.RC.pairs]
    | cons q qs' ih =>
        intro vs hL
        cases vs with
        | nil => simp at hL
        | cons v vs' =>
            have hPC : Spec.RC.pairs (q :: qs') (v :: vs') = (q.fvarId, v) :: Spec.RC.pairs qs' vs' := rfl
            rw [hPC, List.map_cons, ih vs' (by simpa using hL)]; rfl
  have hRevPerm : ((Spec.RC.pairs ps bs).reverse.map Prod.fst).Perm pIds := by
    rw [hPIds, ← hMapPairs ps bs hLen, List.map_reverse]
    exact List.reverse_perm _
  constructor
  · have hSub : pIds.Sublist (jcEnv ++ pIds ++ jcJoins ++ bodyB) := by
      have s1 : pIds.Sublist (jcEnv ++ pIds) := List.sublist_append_right _ _
      have s2 : (jcEnv ++ pIds).Sublist (jcEnv ++ pIds ++ jcJoins) := List.sublist_append_left _ _
      have s3 : (jcEnv ++ pIds ++ jcJoins).Sublist (jcEnv ++ pIds ++ jcJoins ++ bodyB) :=
        List.sublist_append_left _ _
      exact (s1.trans s2).trans s3
    have hPNd := List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (h.sublist hSub))
    rw [hPIds, List.map_map] at hPNd; exact hPNd
  · apply binderNamesUnique_perm h
    have p1 : (jcEnv ++ pIds).Perm (((Spec.RC.pairs ps bs).reverse.map Prod.fst) ++ jcEnv) :=
      List.perm_append_comm.trans (List.Perm.append_right jcEnv hRevPerm.symm)
    exact List.Perm.append_right bodyB (List.Perm.append_right jcJoins p1)

private theorem binderNamesUnique_cases_alt {env joins : List FVarId}
    {cs : LCNF.Cases .impure} {alt : LCNF.Alt .impure}
    (hMem : alt ∈ cs.alts.toList)
    (h : ImpureHygiene.BinderNamesUnique (env ++ joins ++ ImpureHygiene.codeBinders (.cases cs))) :
    ImpureHygiene.BinderNamesUnique (env ++ joins ++ ImpureHygiene.codeBinders alt.getCode) := by
  have hSubAlt : ∀ (alts : List (LCNF.Alt .impure)), alt ∈ alts →
      (ImpureHygiene.codeBinders alt.getCode).Sublist (ImpureHygiene.altsBinders alts) := by
    intro alts; induction alts with
    | nil => intro hm; cases hm
    | cons a as ih =>
        intro hm
        simp only [ImpureHygiene.altsBinders]
        rcases List.mem_cons.mp hm with rfl | hT
        · exact List.sublist_append_left _ _
        · exact (ih hT).trans (List.sublist_append_right _ _)
  simp only [ImpureHygiene.codeBinders] at h
  exact h.sublist (List.Sublist.append (List.Sublist.refl _) (hSubAlt cs.alts.toList hMem))

private theorem readInstance_replaceHeap (art : HostedArtifact) (init : TargetInit)
    (store : Wasm.Store Host) (mem : MemoryState) :
    readInstance art init (replaceHeap store mem) = readInstance art init store := by
  have go : ∀ (decls : List (Name × AbiKind)) (idx : Nat),
      readDeclaredCachesFrom decls (replaceHeap store mem) idx =
        readDeclaredCachesFrom decls store idx := by
    intro decls; induction decls with
    | nil => intro _; rfl
    | cons d rest ih =>
        intro idx
        rcases d with ⟨name, kind⟩
        simp only [readDeclaredCachesFrom, ih (idx + 1)]
        rfl
  unfold readInstance readDeclaredCaches
  dsimp only
  rw [go]

/-- Trace-general safety predicate: no reachable step ever produces `.goesWrong tr`
for ANY event trace `tr`. Strictly generalizes `HostedBalancedRC.NoLocalFault`. -/
def NoFault (mod : Spec.Module) (entry : Name) (oracle : Spec.ExternalOracle .bits32)
    (input : SourceInput) : Prop :=
  ∀ n tr, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
    (Spec.start mod entry input.args input.rt) n ≠ .inl (.goesWrong tr)

theorem noFault_of_checkOwnership
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput}
    (strict : Spec.checkOwnership .bits32 mod entry = .ok ())
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (initial : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (fresh : input.rt.trace = #[])
    (admissible : Spec.ExternalOracle.Admissible mod oracle) :
    NoFault mod entry oracle input := by
  obtain ⟨b, exec, safe, uniq⟩ :=
    Spec.checked_executes strict entryArgs initial fresh admissible (Spec.stickyRcPolicy .bits32)
  intro n tr hWrong
  have hExec : Spec.Executes mod (Spec.stickyRcPolicy .bits32) oracle entry input.args input.rt
      (.goesWrong (Spec.publicTrace mod tr)) :=
    ⟨fresh, .goesWrong tr, .finite hWrong, rfl⟩
  have hEq : b = .goesWrong (Spec.publicTrace mod tr) := uniq _ hExec
  rw [hEq] at safe
  exact safe

private theorem progress_of_runCode_or_fault
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {body : Spec.Code} {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (atCode : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, sFrames, rt⟩)
    (nf : NoFail (Spec.runCode mod (Spec.stickyRcPolicy .bits32)
      ⟨.code sc body, sFrames, rt⟩ sc body)) :
    (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc body, sFrames, rt⟩ = .inr next) ∨
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong rt.trace) := by
  cases hRun : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
      ⟨.code sc body, sFrames, rt⟩ sc body with
  | ok next =>
      exact .inl ⟨next, by simp [Spec.step, Spec.advance, hRun, bind, Except.bind, pure, Except.pure]⟩
  | error err =>
      cases err with
      | failure why => exact False.elim (nf why hRun)
      | invalid =>
          right
          rw [Spec.atTime, atCode]
          simp [Spec.step, Spec.advance, hRun, bind, Except.bind]

private theorem noFail_discriminator_gen (h : Spec.Heap .bits32) (v : Spec.Value .bits32) :
    NoFail (Spec.discriminator h v) := by
  unfold Spec.discriminator
  cases v with
  | erased => intro _ e; cases e
  | scalar sv =>
      cases sv with
      | uint8 _ => exact noFail_pure _
      | _ => intro _ e; cases e
  | object ref =>
      cases ref with
      | tagged _ _ => exact noFail_pure _
      | heap _ => exact noFail_bind (noFail_ctorAt _ _) fun _ => noFail_pure _

private theorem cases_progress_or_fault
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {cs : LCNF.Cases .impure} {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (atCases : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.cases cs), sFrames, rt⟩) :
    (∃ discr tag alt,
      sc.get cs.discr = .ok discr ∧
      Spec.discriminator rt.heap discr = .ok tag ∧
      cs.alts.find? (fun | .ctorAlt i _ => i.cidx == tag | .default _ => true) = some alt ∧
      (∀ o, Spec.step mod (Spec.stickyRcPolicy .bits32) o ⟨.code sc (.cases cs), sFrames, rt⟩ =
        .inr ⟨.code sc alt.getCode, sFrames, rt⟩)) ∨
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong rt.trace) := by
  have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.cases cs), sFrames, rt⟩ = .inr next) ∨
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong rt.trace) := by
    apply progress_of_runCode_or_fault atCases
    dsimp only [Spec.runCode]
    refine noFail_bind (noFail_need _) fun discr =>
      noFail_bind (noFail_discriminator_gen _ _) fun tag =>
      noFail_bind (noFail_need _) fun alt => ?_
    cases alt with
    | alt _ _ _ h => nomatch h
    | default _ => exact noFail_pure _
    | ctorAlt _ _ =>
        dsimp only; split
        · exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
        · exact noFail_pure _
  rcases hProg with ⟨next, hStep⟩ | hFault
  · left
    have hRun : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
        ⟨.code sc (.cases cs), sFrames, rt⟩ sc (.cases cs) = .ok next := by
      unfold Spec.step Spec.advance at hStep
      dsimp only at hStep
      cases hR : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
          ⟨.code sc (.cases cs), sFrames, rt⟩ sc (.cases cs) with
      | error e => rw [hR] at hStep; cases e <;> simp [bind, Except.bind] at hStep
      | ok m => rw [hR] at hStep; simp [bind, Except.bind, pure, Except.pure] at hStep; subst m; rfl
    have hRunOrig := hRun
    simp only [Spec.runCode] at hRun
    obtain ⟨discr, hGet, hRun⟩ := bind_success hRun
    obtain ⟨tag, hDiscr, hRun⟩ := bind_success hRun
    obtain ⟨alt, hAltNeed, hRun⟩ := bind_success hRun
    have hFind : cs.alts.find? (fun | .ctorAlt i _ => i.cidx == tag | .default _ => true) = some alt := by
      unfold Spec.need at hAltNeed; split at hAltNeed <;> cases hAltNeed; assumption
    have hNextEq : next = ⟨.code sc alt.getCode, sFrames, rt⟩ := by
      cases alt with
      | alt _ _ _ h => nomatch h
      | default _ => simp [pure, Except.pure] at hRun; exact hRun.symm
      | ctorAlt _ _ =>
          dsimp only at hRun; split at hRun
          · obtain ⟨_, _, hRun⟩ := bind_success hRun; simp [pure, Except.pure] at hRun; exact hRun.symm
          · simp [pure, Except.pure] at hRun; exact hRun.symm
    subst next
    exact ⟨discr, tag, alt, hGet, hDiscr, hFind, fun _ => by
      simp [Spec.step, Spec.advance, hRunOrig, bind, Except.bind, pure, Except.pure]⟩
  · exact .inr hFault

private theorem directCall_progress_or_fault
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg}
    {tail : Spec.Code} {calleeDecl : Spec.Decl} {calleeBody : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (atCall : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), sFrames, rt⟩)
    (hValue : d.value = .fap callee args)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hRegular : (mod.metaOf callee).initClass = .regular)
    (hCalleeCode : calleeDecl.value = .code calleeBody) :
    (∃ letTy rawVals calleeTy calleeEnv,
      ImpureType.ofExpr? d.type = some letTy ∧
      args.mapM sc.arg = .ok rawVals ∧
      ImpureType.ofExpr? calleeDecl.type = some calleeTy ∧
      Spec.bindParams [] calleeDecl.params rawVals = .ok calleeEnv) ∨
    (∃ faultN, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) faultN = .inl (.goesWrong rt.trace)) := by
  have hProg1 : (∃ mid, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr mid) ∨
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong rt.trace) := by
    apply progress_of_runCode_or_fault atCall
    dsimp only [Spec.runCode]; unfold Spec.evalLet; rw [hValue]
    exact noFail_bind (noFail_need _) fun _ =>
      noFail_bind (noFail_arrayMapM (noFail_scopeArg sc) args) fun _ => noFail_pure _
  rcases hProg1 with ⟨mid, hStep1⟩ | hFault1
  · have hRun1 : Spec.evalLet mod (Spec.stickyRcPolicy .bits32)
        ⟨.code sc (.let d tail), sFrames, rt⟩ sc d tail = .ok mid := by
      unfold Spec.step Spec.advance at hStep1; simp only [Spec.runCode] at hStep1
      cases hE : Spec.evalLet mod (Spec.stickyRcPolicy .bits32)
          ⟨.code sc (.let d tail), sFrames, rt⟩ sc d tail with
      | error e => rw [hE] at hStep1; cases e <;> simp [bind, Except.bind] at hStep1
      | ok m => rw [hE] at hStep1; simp [bind, Except.bind, pure, Except.pure] at hStep1; subst m; rfl
    unfold Spec.evalLet at hRun1; rw [hValue] at hRun1
    obtain ⟨letTy, hLetNeed, hRun1⟩ := bind_success hRun1
    have hLetTy : ImpureType.ofExpr? d.type = some letTy := by
      unfold Spec.need at hLetNeed; split at hLetNeed <;> cases hLetNeed; assumption
    obtain ⟨rawVals, hRaw, hMidEq⟩ := bind_success hRun1
    simp only [pure, Except.pure, Except.ok.injEq] at hMidEq; subst mid
    have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 1) =
        .inr ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ := by
      rw [Spec.atTime, atCall]; exact hStep1
    have hNoFailInvoke : NoFail (Spec.invoke mod oracle
        ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ callee rawVals) := by
      unfold Spec.invoke
      simp only [hFind, hRegular, hCalleeCode, Spec.need, Bind.bind, Except.bind]
      refine noFail_bind ?_ fun _ =>
        noFail_bind (noFail_need _) fun _ =>
        noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
      intro why eq
      cases hEqSz : (calleeDecl.params.size == rawVals.size) with
      | false => unfold Spec.bindParams at eq; simp [hEqSz, Spec.ensure, Bind.bind, Except.bind] at eq
      | true =>
          have hSz : calleeDecl.params.size = rawVals.size := beq_iff_eq.mp hEqSz
          rw [bind_eq [] hSz] at eq
          have go : ∀ (ps : List Spec.Param) (vs : List (Spec.Value .bits32)) (acc : Spec.Env .bits32),
              NoFail (bindList acc ps vs) := by
            intro ps; induction ps with
            | nil => intro vs acc; cases vs with | nil => exact noFail_pure _ | cons _ _ => intro _ h; cases h
            | cons p ps' ih =>
                intro vs acc; cases vs with
                | nil => intro _ h; cases h
                | cons v vs' =>
                    simp only [bindList]
                    exact noFail_bind (noFail_need _) fun _ =>
                      noFail_bind (noFail_checkedValue _ _) fun _ => ih vs' _
          exact go calleeDecl.params.toList rawVals.toList [] why eq
    cases hInv : Spec.invoke mod oracle
        ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ callee rawVals with
    | error err =>
        cases err with
        | failure why => exact False.elim (hNoFailInvoke why hInv)
        | invalid =>
            right
            refine ⟨n + 2, ?_⟩
            rw [Spec.atTime, hAt1]; simp [Spec.step, Spec.advance, hInv, bind, Except.bind]
    | ok _ =>
        left
        unfold Spec.invoke at hInv
        simp only [hFind, hRegular, hCalleeCode, Spec.need, Bind.bind, Except.bind] at hInv
        obtain ⟨calleeEnv, hBind, hInv⟩ := bind_success hInv
        obtain ⟨calleeTy, hCTyNeed, _⟩ := bind_success hInv
        have hCalleeTy : ImpureType.ofExpr? calleeDecl.type = some calleeTy := by
          cases hO : ImpureType.ofExpr? calleeDecl.type with
          | none => rw [hO] at hCTyNeed; cases hCTyNeed
          | some t => rw [hO] at hCTyNeed; cases hCTyNeed; rfl
        exact ⟨letTy, rawVals, calleeTy, calleeEnv, hLetTy, hRaw, hCalleeTy, hBind⟩
  · exact .inr ⟨n + 1, hFault1⟩

private theorem return_frame_progress_or_fault
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {v : Spec.Value .bits32}
    {callerSc : Spec.Scope .bits32} {y : FVarId} {letTy : ImpureType}
    {tail : Spec.Code} {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (atRet : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
      .inr ⟨.ret v, .bind callerSc y letTy tail :: sFrames, rt⟩)
    (hKept : letTy ≠ .erased ∧ letTy ≠ .void) :
    (v.matchesType letTy = true ∧
      ∀ o, Spec.step mod (Spec.stickyRcPolicy .bits32) o
        ⟨.ret v, .bind callerSc y letTy tail :: sFrames, rt⟩ =
        .inr ⟨.code (Spec.boundScope callerSc y v) tail, sFrames, rt⟩) ∨
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong rt.trace) := by
  have hCond : (letTy == .erased || letTy == .void) = false := by
    cases letTy <;> first | exact False.elim (hKept.1 rfl) | exact False.elim (hKept.2 rfl) | rfl
  cases hMatch : v.matchesType letTy with
  | false =>
      right
      rw [Spec.atTime, atRet]
      simp [Spec.step, Spec.advance, Spec.continueLet, Spec.checkedValue, hCond, hMatch,
        Spec.ensure, bind, Except.bind]
  | true =>
      left
      refine ⟨rfl, fun _ => by
        simp [Spec.step, Spec.advance, Spec.continueLet, Spec.checkedValue, hCond, hMatch,
          Spec.ensure, Spec.boundScope, bind, Except.bind, pure, Except.pure]⟩

private theorem enum_source_or_fault
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {tail : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (ctor : d.value = .ctor info #[]) (tag : info.isRef = false)
    (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload)
    (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), sFrames, rt⟩) :
    (∀ o, Spec.step mod (Spec.stickyRcPolicy .bits32) o ⟨.code sc (.let d tail), sFrames, rt⟩ =
      .inr ⟨.code (Spec.boundScope sc d.fvarId (.object (.tagged info.cidx bound))) tail, sFrames, rt⟩) ∨
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong rt.trace) := by
  have fits : Spec.layoutFits .bits32 .leanC info := by
    simp only [Spec.layoutFits, tag, Bool.false_eq_true, ↓reduceIte, decide_eq_true bound]
  have size := (no_fields tag).1
  cases type : ImpureType.ofExpr? d.type with
  | none =>
      right
      rw [Spec.atTime, sourceAt]
      simp [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet, type,
        Spec.need, bind, Except.bind]
  | some t =>
      obtain ⟨e, z⟩ := kept t type
      have rep : (t == .erased || t == .void) = false := by
        cases t <;> first | rfl | contradiction
      cases hM : (Spec.Value.object (.tagged info.cidx bound)).matchesType t with
      | true =>
          left
          intro o
          simp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet, ctor, tag, fits, size,
            Spec.ensure, Spec.tag, bound, Array.size_empty, beq_self_eq_true, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, type, Spec.need, Spec.continueLet,
            Spec.checkedValue, rep, hM, bind, Except.bind, pure, Except.pure]
          cases rt; rfl
      | false =>
          right
          rw [Spec.atTime, sourceAt]
          simp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet, ctor, tag, fits, size,
            Spec.ensure, Spec.tag, bound, Array.size_empty, beq_self_eq_true, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, type, Spec.need, Spec.continueLet,
            Spec.checkedValue, rep, hM, bind, Except.bind, pure, Except.pure]

private theorem skip_step_or_fault {body tail : Spec.Code}
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (skip : Elided body tail)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, sFrames, rt⟩) :
    (∀ o, Spec.step mod (Spec.stickyRcPolicy .bits32) o ⟨.code sc body, sFrames, rt⟩ =
      .inr ⟨.code sc tail, sFrames, rt⟩) ∨
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong rt.trace) := by
  cases skip with
  | inc => exact .inl fun _ => rfl
  | dec x k check fields =>
      by_cases one : k = 1
      · subst k; exact .inl fun _ => rfl
      · right
        rw [Spec.atTime, sourceAt]
        simp [Spec.step, Spec.advance, Spec.runCode, Spec.ensure, one, bind, Except.bind]

private theorem publicPrefix_getElem_eq_publicIndex {m : Spec.Module}
    {f : Nat → Spec.Event .bits32} (hInf : Spec.InfinitelyPublic m f) (n : Nat) :
    (∀ j, j < (Spec.publicPrefix m f n).size → Spec.publicIndex hInf j < n) ∧
    n ≤ Spec.publicIndex hInf (Spec.publicPrefix m f n).size ∧
    (∀ i, i < (Spec.publicPrefix m f n).size →
      (Spec.publicPrefix m f n)[i]? = some (f (Spec.publicIndex hInf i))) := by
  have hOfFnPush : ∀ k, Array.ofFn (fun i : Fin (k + 1) => f i) =
      (Array.ofFn (fun i : Fin k => f i)).push (f k) := by
    intro k
    apply Array.ext (by simp)
    intro i h1 h2
    simp only [Array.getElem_ofFn, Array.getElem_push]
    by_cases hLt : i < k
    · simp [hLt]
    · have hEq : i = k := by simp at h1; omega
      simp [hEq]
  have hMono : ∀ {a b}, a < b → Spec.publicIndex hInf a < Spec.publicIndex hInf b := by
    intro a b hLt
    induction b with
    | zero => omega
    | succ b ih =>
        by_cases hEq : a = b
        · subst hEq; exact Spec.publicIndex_strict hInf a
        · exact Nat.lt_trans (ih (by omega)) (Spec.publicIndex_strict hInf b)
  induction n with
  | zero =>
      refine ⟨fun _ h => by simp [Spec.publicPrefix, Spec.publicTrace] at h, Nat.zero_le _,
        fun _ h => by simp [Spec.publicPrefix, Spec.publicTrace] at h⟩
  | succ k ih =>
      obtain ⟨hLtK, hGeK, hAtK⟩ := ih
      have hStep : Spec.publicPrefix m f (k + 1) =
          if Spec.isPublic m (f k) then (Spec.publicPrefix m f k).push (f k)
          else Spec.publicPrefix m f k := by
        unfold Spec.publicPrefix Spec.publicTrace
        rw [hOfFnPush k, Array.filter_push]
      by_cases hPub : Spec.isPublic m (f k) = true
      · rw [hStep, ite_eq_left hPub]
        have hIdxEq : Spec.publicIndex hInf (Spec.publicPrefix m f k).size = k := by
          obtain ⟨idx, hIdx⟩ := Spec.publicIndex_complete hInf hPub
          by_cases hLt : idx < (Spec.publicPrefix m f k).size
          · have := hLtK idx hLt; omega
          · by_cases hGt : (Spec.publicPrefix m f k).size < idx
            · have := hMono hGt; omega
            · have hSame : idx = (Spec.publicPrefix m f k).size := by omega
              rw [← hSame]; exact hIdx
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          rw [Array.size_push] at hj
          by_cases hJ : j < (Spec.publicPrefix m f k).size
          · exact Nat.lt_succ_of_lt (hLtK j hJ)
          · have hEq : j = (Spec.publicPrefix m f k).size := by omega
            rw [hEq, hIdxEq]; omega
        · rw [Array.size_push]
          have := Spec.publicIndex_strict hInf (Spec.publicPrefix m f k).size
          omega
        · intro i hi
          rw [Array.size_push] at hi
          rw [Array.getElem?_push]
          by_cases hI : i = (Spec.publicPrefix m f k).size
          · rw [ite_eq_left hI, hI, hIdxEq]
          · rw [ite_eq_right hI]
            exact hAtK i (by omega)
      · have hPriv : Spec.isPublic m (f k) = false := by
          cases h : Spec.isPublic m (f k) <;> simp_all
        rw [hStep, ite_eq_right (by rw [hPriv]; exact Bool.false_ne_true)]
        refine ⟨fun j hj => Nat.lt_succ_of_lt (hLtK j hj), ?_, hAtK⟩
        have hNe : Spec.publicIndex hInf (Spec.publicPrefix m f k).size ≠ k := by
          intro hEq
          have hV := Spec.publicIndex_visible hInf (Spec.publicPrefix m f k).size
          rw [hEq, hPriv] at hV; cases hV
        omega

private theorem check_update_tail_gen {g : Spec.Check.Context} :
    (∀ x i y k, Spec.Check.code g (.oset x i y k) = .ok () → Spec.Check.code g k = .ok ()) ∧
    (∀ x i y k, Spec.Check.code g (.uset x i y k) = .ok () → Spec.Check.code g k = .ok ()) ∧
    (∀ x i off y e k, Spec.Check.code g (.sset x i off y e k) = .ok () → Spec.Check.code g k = .ok ()) ∧
    (∀ x tag k, Spec.Check.code g (.setTag x tag k) = .ok () → Spec.Check.code g k = .ok ()) ∧
    (∀ x k, Spec.Check.code g (.del x k) = .ok () → Spec.Check.code g k = .ok ()) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x i y k h; unfold Spec.Check.code at h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h; exact h
  · intro x i y k h; unfold Spec.Check.code at h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h; exact h
  · intro x i off y e k h; unfold Spec.Check.code at h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h; exact h
  · intro x tag k h; unfold Spec.Check.code at h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h; exact h
  · intro x k h; unfold Spec.Check.code at h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h; exact h

/-! ## 6. General Single-Step Simulation Theorem (`general_step`) -/

/-- Progress, a source fault, a target cut or a final result for one reached
state. The checker supplies representation facts along this same source run. -/
theorem general_step
    {mod : Spec.Module} {entry : Name}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (art : HostedArtifact)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (openObs : OpenStepObligations mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0 initial)
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0 initial) :
    Nonempty (GeneralStepOutcome st) := by
  have hValidatedMod := adapt_source_valid art.adaptedFromSource
  have hCheckedMod := (accepted_start accepted).1
  cases hBody : st.body with
  | «fun» _ _ h => nomatch h
  | unreach ty =>
      -- `Spec.runCode` throws `.invalid` on `.unreach` → immediate `.sourceFault`
      have hWrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 1) =
          .inl (.goesWrong st.rt.trace) := by
        rw [Spec.atTime, st.sourceAt, hBody]
        simp [Spec.step, Spec.advance, Spec.runCode, throw, throwThe, MonadExceptOf.throw]
      exact ⟨.sourceFault (st.n + 1) st.rt.trace hWrong rfl⟩
  | «return» x =>
      rcases st with ⟨n, time, decl, declBody, fn, labels, joinsCtx, checkLabels, curFlow,
        sc, body, sFrames, rt, am, store, ls, code, prog, outer, curLabels, restWasm,
        resTy, retKind, declMem, declCode, lowered, results, bodySub, checkCode, declTy, resEq, retSound,
        compiled, emitted, validated, nodup, image, emptyStack, kindSound, hygiene,
        labelStack, stackRel, sourceAt, traceRel, worldEq, hiddenWorld, cachesRel, cacheLayout,
        genuineLift, amExt, heapRel, descriptors, ready, chargeKeep, targetAt⟩
      dsimp only at hBody; subst body
      have hFixed : Spec.RC.ReturnFixed sc x :=
        checked_representation (input := input) accepted entryArgs owned admissible sourceAt
      have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code sc (.return x), sFrames, rt⟩ = .inr next) ∨
          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong rt.trace) := by
        apply progress_of_runCode_or_fault sourceAt
        dsimp only [Spec.runCode]
        refine noFail_bind (noFail_need _) fun v => ?_
        cases sc.result with
        | none => exact noFail_pure _
        | some t => exact noFail_bind (noFail_checkedValue v t) fun _ => noFail_pure _
      rcases hProg with ⟨next, hStep⟩ | hFault
      · have hRetInfo : ∃ v, sc.get x = .ok v ∧
            v.matchesType resTy = true ∧
            next = ⟨.ret v, sFrames, rt⟩ := by
          have hRun : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code sc (.return x), sFrames, rt⟩ = .ok (.inr next) := by
            unfold Spec.step at hStep; split at hStep <;> cases hStep; assumption
          simp only [Spec.advance, Spec.runCode] at hRun
          obtain ⟨_, hRun, hDone⟩ := bind_success hRun; cases hDone
          obtain ⟨v, hGet, hRun⟩ := bind_success hRun
          rw [resEq] at hRun
          obtain ⟨w, hCheck, hNext⟩ := bind_success hRun
          have same : w = v := hFixed resTy v w resEq hGet hCheck
          subst w
          cases hNext
          exact ⟨v, hGet, Spec.RC.HasType.matches hCheck, rfl⟩
        obtain ⟨v, hGet, hVMatches, hNextEq⟩ := hRetInfo
        obtain ⟨c, hLocC, hValRel⟩ := image.reads trivial hGet
        obtain ⟨xIdx, hXSlot, hXPhys⟩ := image.physical hLocC
        have hCodeRet : code = [.localGet x, .ret] := return_compiled compiled
        have hProgRet : prog = [.localGet xIdx, .ret] := return_adapted (hCodeRet ▸ emitted) hXSlot
        have hAtRet1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (n + 1) =
            .inr ⟨.ret v, sFrames, rt⟩ := by
          rw [Spec.atTime, sourceAt]; dsimp only; rw [hStep, hNextEq]
        cases stackRel with
        | nil =>
            have hTargetAt := targetAt
            rw [hProgRet] at hTargetAt
            simp only [List.append_nil] at hTargetAt
            have hTerm := directCall_return_top (c := c) labelStack.allLabels hTargetAt hXPhys emptyStack
            exact ⟨.topReturn (n + 1) (time + curLabels.length + 4) rt v c am store
              hAtRet1 traceRel worldEq cachesRel.view
              (fun hGen => genuineLift hGen (persistentPreserved_refl rt.heap))
              amExt heapRel hValRel hTerm⟩
        | @bind sRest wRest callerDecl callerBody tail callerFn callerLabels callerJoinsCtx
            callerCheckLabels callerFlow callerSc y letTy callerResTy yIdx restCode restProg
            callerOuter callerLs callerCurLabels amSaved _ _ callerRetKind ky hCMem hCCode hCLowered hCResults
            hCTailSub hCCheck hCDeclTy hCResEq hCLetKept hCComp hCEmit hCRestChk hCYSlot hCYKind
            hCCompat hCNodup hCRetSound hCImg hCKS hCHyg hCLblStack hAmSavedExt hTailStack =>
            rcases return_frame_progress_or_fault hAtRet1 hCLetKept with ⟨_, hStepPop⟩ | hFaultPop
            · have hAtRet2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                  (Spec.start mod entry input.args input.rt) (n + 2) =
                  .inr ⟨.code (Spec.boundScope callerSc y v) tail, sRest, rt⟩ := by
                rw [Spec.atTime, hAtRet1]; exact hStepPop oracle
              have hTargetAt := targetAt
              rw [hProgRet] at hTargetAt
              obtain ⟨callerOut, ⟨hCallerImg'⟩, hCallerEmpty, hTargetNext⟩ :=
                directCall_return_frame (c := c) labelStack.allLabels hTargetAt hXPhys emptyStack
                  hAmSavedExt hValRel hCYSlot hCImg
              have hValKy : ∀ k', findLocalKind? (callerFn.params.toList ++ callerFn.locals.toList) y = some k' →
                  ValueMatchesKind k' v := by
                intro k' hk'; rw [hCYKind] at hk'; cases hk'
                exact retSound ky v hCCompat hVMatches
              obtain ⟨hFreshY, hNextHyg⟩ := binderNamesUnique_let_step hCHyg
              have hEnvExtY : EnvExtends callerSc.env (Spec.boundScope callerSc y v).env :=
                EnvExtends.cons_fresh fun p hp => hFreshY p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
              exact ⟨.next
                { n := n + 2
                  time := time + curLabels.length + 4
                  decl := callerDecl, declBody := callerBody, fn := callerFn
                  labels := callerLabels, joinsCtx := callerJoinsCtx
                  checkLabels := callerCheckLabels, curFlow := callerFlow
                  sc := Spec.boundScope callerSc y v, body := tail, sFrames := sRest, rt := rt
                  am := am, store := store, ls := callerOut
                  code := restCode, prog := restProg, outer := callerOuter
                  curLabels := callerCurLabels, restWasm := wRest
                  resTy := callerResTy, retKind := callerRetKind
                  declMem := hCMem, declCode := hCCode, lowered := hCLowered, results := hCResults
                  bodySub := hCTailSub, checkCode := hCCheck
                  declTy := hCDeclTy, resEq := hCResEq, retSound := hCRetSound
                  compiled := hCComp, emitted := hCEmit, validated := hCRestChk, nodup := hCNodup
                  image := hCallerImg', emptyStack := hCallerEmpty
                  kindSound := KindSound.bind hCKS hValKy
                  hygiene := by simpa [Spec.boundScope] using hNextHyg
                  labelStack := hCLblStack.extendEnv hEnvExtY
                  stackRel := hTailStack.mono openObs.customFrameMono hAmSavedExt
                  sourceAt := hAtRet2
                  traceRel := traceRel, worldEq := worldEq, hiddenWorld := hiddenWorld
                  cachesRel := cachesRel, cacheLayout := cacheLayout, genuineLift := genuineLift
                  amExt := amExt, heapRel := heapRel
                  descriptors := descriptors, ready := ready
                  chargeKeep := chargeKeep, targetAt := hTargetNext }
                (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
            · exact ⟨.sourceFault (n + 2) rt.trace hFaultPop rfl⟩
        | custom hCustom =>
            exact openObs.customFrameReturn
              ⟨n, time, decl, declBody, fn, labels, joinsCtx, checkLabels, curFlow,
                sc, .return x, sFrames, rt, am, store, ls, code, prog, outer, curLabels, restWasm,
                resTy, retKind, declMem, declCode, lowered, results, bodySub, checkCode, declTy, resEq, retSound,
                compiled, emitted, validated, nodup, image, emptyStack, kindSound, hygiene,
                labelStack, .custom hCustom, sourceAt, traceRel, worldEq, hiddenWorld,
                cachesRel, cacheLayout, genuineLift, amExt, heapRel, descriptors, ready, chargeKeep, targetAt⟩
              x rfl hCustom ⟨v, hGet, hVMatches⟩
      · exact ⟨.sourceFault (n + 1) rt.trace hFault rfl⟩
  | inc x amount check persistent tail =>
      have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
      have hComp := st.compiled; rw [hBody] at hComp
      have hHyg := st.hygiene; rw [hBody] at hHyg; simp only [ImpureHygiene.codeBinders] at hHyg
      obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
      have hChkRest := check_inc_tail_dc' hChk0
      cases persistent with
      | true =>
          rcases skip_step_or_fault (.inc x amount check tail) hSrcAt with hStepAll | hFault
          · have hCompRest : compileCode st.ctx tail = .ok st.code := by
              rw [← Elided.lower (.inc x amount check tail)]; exact hComp
            have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) =
                .inr ⟨.code st.sc tail, st.sFrames, st.rt⟩ := by
              rw [Spec.atTime, hSrcAt]; exact hStepAll oracle
            exact ⟨.next
              { st with
                n := st.n + 1, body := tail
                bodySub := .incTail (hBody ▸ st.bodySub)
                checkCode := ⟨g0, hChkRest⟩, compiled := hCompRest
                hygiene := hHyg, sourceAt := hAtNext }
              (by dsimp only; omega) (Nat.le_refl _) (.inr (by dsimp only; rw [hBody]; simp))⟩
          · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
      | false =>
          have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.inc x amount check false tail), st.sFrames, st.rt⟩ = .inr next) ∨
              Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
            apply progress_of_runCode_or_fault hSrcAt
            simp only [Spec.runCode]
            refine noFail_bind (noFail_need _) fun v => noFail_bind ?_ (fun _ => noFail_pure _)
            unfold Spec.retains
            refine noFail_bind (noFail_ensure _ _) fun _ => ?_
            cases v with
            | scalar _ => intro _ h; cases h
            | erased => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
            | object ref =>
                cases ref with
                | tagged _ _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
                | heap l => exact noFail_bind (noFail_live _ _) fun _ => noFail_pure _
          rcases hProg with ⟨next, hStep⟩ | hFault
          · obtain ⟨value, get, retained, nextEq⟩ := source_inc_step' rfl hStep
            have persStep := persistentPreserved_retains retained
            have nonScalar := nonScalar_of_retains retained
            obtain ⟨restCode, compiledRest, hCodeEq⟩ := compileCode_inc_nonPersistent_inv hComp
            obtain ⟨first, last, emitFirst, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
            obtain ⟨cv, localVal, relVal⟩ := st.image.reads trivial get
            cases cv with
            | word64 _ => exact False.elim (nonScalar _ (by cases relVal; rfl))
            | float32 _ => exact False.elim (nonScalar _ (by cases relVal; rfl))
            | float64 _ => exact False.elim (nonScalar _ (by cases relVal; rfl))
            | word32 a =>
                have objRel := relVal.toObjectRel nonScalar
                obtain ⟨idx, found, phys⟩ := st.image.physical localVal
                have loadX : ∀ i, findFVar? (st.fn.params.toList ++ st.fn.locals.toList) x = some i →
                    st.ls.get i = some (.i32 (UInt32.ofNat a.value)) := by
                  intro i found'; cases Option.some.inj (found'.symm.trans found)
                  simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys
                obtain ⟨mem, invoke, cursor, postHeap⟩ := incrementStep_of_objectRel st.heapRel objRel retained
                have done := exec_unary_void_call (op := .inc amount check) (hf := incrementFn amount check)
                  (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
                  (terminal := readReturn (readInstance art init))
                  (classify := classifyHeapTrap (viewEvents id) (services.trap tgt))
                  (rest := last ++ st.outer) (frames := st.curLabels ++ st.restWasm)
                  art.adaptedFromSource resolved emitFirst rfl rfl rfl loadX invoke (fun _ => rfl)
                have hTargetAt := st.targetAt; rw [hProgEq, List.append_assoc] at hTargetAt
                have hLater := atTime_compose_returnMachine hTargetAt done
                have hVal0 := st.validated; rw [hCodeEq] at hVal0
                obtain ⟨flowRest, hValRest, hBrSub⟩ :=
                  checkInstructions_unary_void_rest_labels (op := .inc amount check) rfl hVal0
                have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                    (Spec.start mod entry input.args input.rt) (st.n + 1) =
                    .inr ⟨.code st.sc tail, st.sFrames, { st.rt with heap := next.rt.heap }⟩ := by
                  rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, nextEq]
                exact ⟨.next
                  { st with
                    n := st.n + 1, time := st.time + 2
                    body := tail, rt := { st.rt with heap := next.rt.heap }
                    store := replaceHeap st.store mem
                    code := restCode, prog := last, curFlow := flowRest
                    bodySub := .incTail (hBody ▸ st.bodySub)
                    checkCode := ⟨g0, hChkRest⟩, compiled := compiledRest, emitted := emittedRest
                    validated := hValRest, hygiene := hHyg
                    labelStack := st.labelStack.weakenFlow hBrSub
                    sourceAt := hAtNext
                    cachesRel := st.cachesRel.replaceHeap (.refl _) _
                    genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans persStep hP)
                    heapRel := postHeap, ready := rfl
                    chargeKeep := fun hG b => by
                      have hb := st.chargeKeep hG b
                      unfold WithinBudget at hb ⊢
                      change mem.heapCursor ≤ heapBase + heapBytes next.rt.heap + traceBytes st.rt.trace
                      rw [cursor, heapBytes_retains retained]; exact hb
                    targetAt := hLater }
                  (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
          · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
  | dec x amount check persistent known tail =>
      have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
      have hComp := st.compiled; rw [hBody] at hComp
      have hHyg := st.hygiene; rw [hBody] at hHyg; simp only [ImpureHygiene.codeBinders] at hHyg
      obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
      have hChkRest := check_dec_tail_dc' hChk0
      cases persistent with
      | true =>
          rcases skip_step_or_fault (.dec x amount check known tail) hSrcAt with hStepAll | hFault
          · have hCompRest : compileCode st.ctx tail = .ok st.code := by
              rw [← Elided.lower (.dec x amount check known tail)]; exact hComp
            have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) =
                .inr ⟨.code st.sc tail, st.sFrames, st.rt⟩ := by
              rw [Spec.atTime, hSrcAt]; exact hStepAll oracle
            exact ⟨.next
              { st with
                n := st.n + 1, body := tail
                bodySub := .decTail (hBody ▸ st.bodySub)
                checkCode := ⟨g0, hChkRest⟩, compiled := hCompRest
                hygiene := hHyg, sourceAt := hAtNext }
              (by dsimp only; omega) (Nat.le_refl _) (.inr (by dsimp only; rw [hBody]; simp))⟩
          · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
      | false =>
          have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.dec x amount check false known tail), st.sFrames, st.rt⟩ = .inr next) ∨
              Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
            apply progress_of_runCode_or_fault hSrcAt
            simp only [Spec.runCode]
            refine noFail_bind (noFail_ensure _ _) fun _ =>
              noFail_bind (noFail_need _) fun v => noFail_bind ?_ (fun _ => noFail_pure _)
            unfold Spec.release
            cases known with
            | none =>
                dsimp only; split
                · exact noFail_bind (noFail_ensure _ _) fun _ => noFail_releaseAt _ _ _
                · exact noFail_releaseAt _ _ _
            | some k =>
                dsimp only
                refine noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_live _ _) fun c => ?_
                cases c.object with
                | ctor _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_releaseAt _ _ _
                | _ => intro _ h; cases h
          rcases hProg with ⟨next, hStep⟩ | hFault
          · obtain ⟨rfl, value, get, released, nextEq⟩ := source_dec_step rfl hStep
            have persStep := persistentPreserved_release released
            have nonScalar := nonScalar_of_release released
            obtain ⟨restCode, compiledRest, hCodeEq⟩ := compileCode_dec_nonPersistent_inv hComp
            obtain ⟨first, last, emitFirst, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
            obtain ⟨cv, localVal, relVal⟩ := st.image.reads trivial get
            cases cv with
            | word64 _ => exact False.elim (nonScalar _ (by cases relVal; rfl))
            | float32 _ => exact False.elim (nonScalar _ (by cases relVal; rfl))
            | float64 _ => exact False.elim (nonScalar _ (by cases relVal; rfl))
            | word32 a =>
                have objRel := relVal.toObjectRel nonScalar
                obtain ⟨idx, found, phys⟩ := st.image.physical localVal
                have loadX : ∀ i, findFVar? (st.fn.params.toList ++ st.fn.locals.toList) x = some i →
                    st.ls.get i = some (.i32 (UInt32.ofNat a.value)) := by
                  intro i found'; cases Option.some.inj (found'.symm.trans found)
                  simpa [ConcreteValue.toLaneValue, physicalOfLane] using phys
                obtain ⟨mem, invoke, cursor, postHeap⟩ :=
                  decrementStep_of_objectRel st.heapRel st.descriptors objRel released
                have done := exec_unary_void_call (op := .dec 1 check known)
                  (hf := decrementFn 1 check known)
                  (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
                  (terminal := readReturn (readInstance art init))
                  (classify := classifyHeapTrap (viewEvents id) (services.trap tgt))
                  (rest := last ++ st.outer) (frames := st.curLabels ++ st.restWasm)
                  art.adaptedFromSource resolved emitFirst rfl rfl rfl loadX invoke (fun _ => rfl)
                have hTargetAt := st.targetAt; rw [hProgEq, List.append_assoc] at hTargetAt
                have hLater := atTime_compose_returnMachine hTargetAt done
                have hVal0 := st.validated; rw [hCodeEq] at hVal0
                obtain ⟨flowRest, hValRest, hBrSub⟩ :=
                  checkInstructions_unary_void_rest_labels (op := .dec 1 check known) rfl hVal0
                have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                    (Spec.start mod entry input.args input.rt) (st.n + 1) =
                    .inr ⟨.code st.sc tail, st.sFrames, { st.rt with heap := next.rt.heap }⟩ := by
                  rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, nextEq]
                exact ⟨.next
                  { st with
                    n := st.n + 1, time := st.time + 2
                    body := tail, rt := { st.rt with heap := next.rt.heap }
                    store := replaceHeap st.store mem
                    code := restCode, prog := last, curFlow := flowRest
                    bodySub := .decTail (hBody ▸ st.bodySub)
                    checkCode := ⟨g0, hChkRest⟩, compiled := compiledRest, emitted := emittedRest
                    validated := hValRest, hygiene := hHyg
                    labelStack := st.labelStack.weakenFlow hBrSub
                    sourceAt := hAtNext
                    cachesRel := st.cachesRel.replaceHeap (.refl _) _
                    genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans persStep hP)
                    heapRel := postHeap, ready := rfl
                    chargeKeep := fun hG b => by
                      have hb := st.chargeKeep hG b
                      unfold WithinBudget at hb ⊢
                      change mem.heapCursor ≤ heapBase + heapBytes next.rt.heap + traceBytes st.rt.trace
                      rw [cursor, heapBytes_release released]; exact hb
                    targetAt := hLater }
                  (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
          · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
  | oset x i arg tail =>
      have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
      have hComp := st.compiled; rw [hBody] at hComp
      have hHyg := st.hygiene; rw [hBody] at hHyg; simp only [ImpureHygiene.codeBinders] at hHyg
      obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
      have hChkRest := check_update_tail_gen.1 x i arg tail hChk0
      have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.oset x i arg tail), st.sFrames, st.rt⟩ = .inr next) ∨
          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
        apply progress_of_runCode_or_fault hSrcAt
        simp only [Spec.runCode]
        refine noFail_bind (noFail_scopeArg st.sc arg) fun v => ?_
        cases v with
        | scalar _ => intro _ h; cases h
        | _ =>
            refine noFail_bind (noFail_need _) fun obj =>
              noFail_bind ?_ fun _ => noFail_pure _
            unfold Spec.modifyCtor
            refine noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_live _ _) fun c =>
              noFail_bind (noFail_ensure _ _) fun _ => ?_
            cases c.object with
            | ctor _ => exact noFail_bind (noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _)
                          fun _ => noFail_pure _
            | _ => intro _ h; cases h
      rcases hProg with ⟨next, hStep⟩ | hFault
      · obtain ⟨secondInstr, fieldKind, restCode, restProg, mem, hSecond, hCompRest, hEmitRest,
          hCodeEq, hNextEq, hPers, hPostHeap, hKeepCharge, hLater⟩ :=
          oset_step_exec_frames hStep hComp st.emitted st.image
            art.adaptedFromSource resolved st.heapRel st.targetAt
        have hVal0 := st.validated; rw [hCodeEq] at hVal0
        obtain ⟨flowRest, hValRest, hBrSub⟩ :=
          checkInstructions_binary_void_rest_labels (op := .objectSet i fieldKind) (p1 := .object) (p2 := fieldKind)
            hSecond (by simp [RuntimeOp.signature]) hVal0
        have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) =
            .inr ⟨.code st.sc tail, st.sFrames, { st.rt with heap := next.rt.heap }⟩ := by
          rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, hNextEq]
        exact ⟨.next
          { st with
            n := st.n + 1, time := st.time + 3
            body := tail, rt := { st.rt with heap := next.rt.heap }
            store := replaceHeap st.store mem
            code := restCode, prog := restProg, curFlow := flowRest
            bodySub := .osetTail (hBody ▸ st.bodySub)
            checkCode := ⟨g0, hChkRest⟩, compiled := hCompRest, emitted := hEmitRest
            validated := hValRest, hygiene := hHyg
            labelStack := st.labelStack.weakenFlow hBrSub
            sourceAt := hAtNext
            cachesRel := st.cachesRel.replaceHeap (.refl _) _
            genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans hPers hP)
            heapRel := hPostHeap, ready := rfl
            chargeKeep := fun hG b => hKeepCharge (traceBytes st.rt.trace) (st.chargeKeep hG b)
            targetAt := hLater }
          (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
      · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
  | uset x i y tail =>
      have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
      have hComp := st.compiled; rw [hBody] at hComp
      have hHyg := st.hygiene; rw [hBody] at hHyg; simp only [ImpureHygiene.codeBinders] at hHyg
      obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
      have hChkRest := check_update_tail_gen.2.1 x i y tail hChk0
      have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.uset x i y tail), st.sFrames, st.rt⟩ = .inr next) ∨
          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
        apply progress_of_runCode_or_fault hSrcAt
        simp only [Spec.runCode]
        refine noFail_bind (noFail_need _) fun v => ?_
        cases v with
        | scalar s =>
            cases s with
            | usize _ =>
                refine noFail_bind (noFail_need _) fun _ => noFail_bind ?_ fun _ => noFail_pure _
                unfold Spec.modifyCtor
                refine noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_live _ _) fun c =>
                  noFail_bind (noFail_ensure _ _) fun _ => ?_
                cases c.object with
                | ctor _ => exact noFail_bind (noFail_bind (noFail_bind (noFail_ensure _ _) fun _ =>
                    noFail_pure _) fun _ => noFail_pure _) fun _ => noFail_pure _
                | _ => intro _ h; cases h
            | _ => intro _ h; cases h
        | _ => intro _ h; cases h
      rcases hProg with ⟨next, hStep⟩ | hFault
      · obtain ⟨restCode, restProg, mem, hCompRest, hEmitRest, hCodeEq, hNextEq, hPers,
          hPostHeap, hKeepCharge, hLater⟩ :=
          uset_step_exec_frames hStep hComp st.emitted st.image
            art.adaptedFromSource resolved st.heapRel st.targetAt
        have hVal0 := st.validated; rw [hCodeEq] at hVal0
        obtain ⟨flowRest, hValRest, hBrSub⟩ :=
          checkInstructions_binary_void_rest_labels (op := .usizeSet i) (p1 := .object) (p2 := .usize)
            (.localGet y) (by simp [RuntimeOp.signature]) hVal0
        have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) =
            .inr ⟨.code st.sc tail, st.sFrames, { st.rt with heap := next.rt.heap }⟩ := by
          rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, hNextEq]
        exact ⟨.next
          { st with
            n := st.n + 1, time := st.time + 3
            body := tail, rt := { st.rt with heap := next.rt.heap }
            store := replaceHeap st.store mem
            code := restCode, prog := restProg, curFlow := flowRest
            bodySub := .usetTail (hBody ▸ st.bodySub)
            checkCode := ⟨g0, hChkRest⟩, compiled := hCompRest, emitted := hEmitRest
            validated := hValRest, hygiene := hHyg
            labelStack := st.labelStack.weakenFlow hBrSub
            sourceAt := hAtNext
            cachesRel := st.cachesRel.replaceHeap (.refl _) _
            genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans hPers hP)
            heapRel := hPostHeap, ready := rfl
            chargeKeep := fun hG b => hKeepCharge (traceBytes st.rt.trace) (st.chargeKeep hG b)
            targetAt := hLater }
          (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
      · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
  | sset x width offset y ty tail =>
      have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
      have hComp := st.compiled; rw [hBody] at hComp
      have hHyg := st.hygiene; rw [hBody] at hHyg; simp only [ImpureHygiene.codeBinders] at hHyg
      obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
      have hChkRest := check_update_tail_gen.2.2.1 x width offset y ty tail hChk0
      have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.sset x width offset y ty tail), st.sFrames, st.rt⟩ = .inr next) ∨
          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
        apply progress_of_runCode_or_fault hSrcAt
        simp only [Spec.runCode]
        refine noFail_bind (noFail_need _) fun v => ?_
        cases v with
        | scalar sv =>
            refine noFail_bind (noFail_ensure _ _) fun _ => noFail_bind (noFail_need _) fun _ =>
              noFail_bind ?_ fun _ => noFail_pure _
            unfold Spec.modifyCtor
            refine noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_live _ _) fun c =>
              noFail_bind (noFail_ensure _ _) fun _ => ?_
            cases c.object with
            | ctor ctor =>
                refine noFail_bind ?_ fun _ => noFail_pure _
                unfold Spec.Constructor.write Spec.Constructor.width
                refine noFail_bind (noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _) fun n => ?_
                intro why hBad
                dsimp only at hBad
                rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hBad
                have hLoopOk : ∀ (xs : List Nat) (arr : Array (Option UInt8)),
                    ∃ res, forIn xs arr (fun i (__s : Array (Option UInt8)) =>
                      (pure (ForInStep.yield
                        (__s.setIfInBounds (offset + i) (some (sv.bits / 256 ^ i).toUInt8))) :
                        Spec.Exec (ForInStep (Array (Option UInt8))))) = .ok res := by
                  intro xs; induction xs with
                  | nil => intro arr; exact ⟨arr, rfl⟩
                  | cons a as ih => intro arr; simp only [List.forIn_cons, bind, Except.bind, pure, Except.pure]; exact ih _
                obtain ⟨res, hOk⟩ := hLoopOk (List.range' [:n].start [:n].size [:n].step) ctor.scalarBytes
                rw [hOk] at hBad
                simp only [bind, Except.bind, pure, Except.pure] at hBad
                cases hBad
            | _ => intro _ h; cases h
        | _ => intro _ h; cases h
      rcases hProg with ⟨next, hStep⟩ | hFault
      · obtain ⟨fieldKind, restCode, restProg, mem, hCompRest, hEmitRest, hCodeEq, hNextEq, hPers,
          hPostHeap, hKeepCharge, hLater⟩ :=
          sset_step_exec_frames rfl hStep hComp st.emitted st.image st.kindSound
            art.adaptedFromSource resolved st.heapRel st.targetAt
        have hVal0 := st.validated; rw [hCodeEq] at hVal0
        obtain ⟨flowRest, hValRest, hBrSub⟩ :=
          checkInstructions_binary_void_rest_labels (op := .scalarSet width offset fieldKind) (p1 := .object) (p2 := fieldKind)
            (.localGet y) (by simp [RuntimeOp.signature]) hVal0
        have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) =
            .inr ⟨.code st.sc tail, st.sFrames, { st.rt with heap := next.rt.heap }⟩ := by
          rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, hNextEq]
        exact ⟨.next
          { st with
            n := st.n + 1, time := st.time + 3
            body := tail, rt := { st.rt with heap := next.rt.heap }
            store := replaceHeap st.store mem
            code := restCode, prog := restProg, curFlow := flowRest
            bodySub := .ssetTail (hBody ▸ st.bodySub)
            checkCode := ⟨g0, hChkRest⟩, compiled := hCompRest, emitted := hEmitRest
            validated := hValRest, hygiene := hHyg
            labelStack := st.labelStack.weakenFlow hBrSub
            sourceAt := hAtNext
            cachesRel := st.cachesRel.replaceHeap (.refl _) _
            genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans hPers hP)
            heapRel := hPostHeap, ready := rfl
            chargeKeep := fun hG b => hKeepCharge (traceBytes st.rt.trace) (st.chargeKeep hG b)
            targetAt := hLater }
          (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
      · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
  | setTag x tag tail =>
      have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
      have hComp := st.compiled; rw [hBody] at hComp
      have hHyg := st.hygiene; rw [hBody] at hHyg; simp only [ImpureHygiene.codeBinders] at hHyg
      obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
      have hChkRest := check_update_tail_gen.2.2.2.1 x tag tail hChk0
      have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.setTag x tag tail), st.sFrames, st.rt⟩ = .inr next) ∨
          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
        apply progress_of_runCode_or_fault hSrcAt
        simp only [Spec.runCode]
        refine noFail_bind (noFail_ensure _ _) fun _ => noFail_bind (noFail_need _) fun _ =>
          noFail_bind ?_ fun _ => noFail_pure _
        unfold Spec.modifyCtor
        refine noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_live _ _) fun c =>
          noFail_bind (noFail_ensure _ _) fun _ => ?_
        cases c.object with
        | ctor _ => exact noFail_bind (noFail_pure _) fun _ => noFail_pure _
        | _ => intro _ h; cases h
      rcases hProg with ⟨next, hStep⟩ | hFault
      · obtain ⟨restCode, restProg, mem, hCompRest, hEmitRest, hCodeEq, hNextEq, hPers,
          hPostHeap, hKeepCharge, hLater⟩ :=
          setTag_step_exec_frames hStep hComp st.emitted st.image
            art.adaptedFromSource resolved st.heapRel st.targetAt
        have hVal0 := st.validated; rw [hCodeEq] at hVal0
        obtain ⟨flowRest, hValRest, hBrSub⟩ :=
          checkInstructions_unary_void_rest_labels (op := .setTag tag) (p1 := .object) (by simp [RuntimeOp.signature]) hVal0
        have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) =
            .inr ⟨.code st.sc tail, st.sFrames, { st.rt with heap := next.rt.heap }⟩ := by
          rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, hNextEq]
        exact ⟨.next
          { st with
            n := st.n + 1, time := st.time + 2
            body := tail, rt := { st.rt with heap := next.rt.heap }
            store := replaceHeap st.store mem
            code := restCode, prog := restProg, curFlow := flowRest
            bodySub := .setTagTail (hBody ▸ st.bodySub)
            checkCode := ⟨g0, hChkRest⟩, compiled := hCompRest, emitted := hEmitRest
            validated := hValRest, hygiene := hHyg
            labelStack := st.labelStack.weakenFlow hBrSub
            sourceAt := hAtNext
            cachesRel := st.cachesRel.replaceHeap (.refl _) _
            genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans hPers hP)
            heapRel := hPostHeap, ready := rfl
            chargeKeep := fun hG b => hKeepCharge (traceBytes st.rt.trace) (st.chargeKeep hG b)
            targetAt := hLater }
          (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
      · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
  | del x tail =>
      have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
      have hComp := st.compiled; rw [hBody] at hComp
      have hHyg := st.hygiene; rw [hBody] at hHyg; simp only [ImpureHygiene.codeBinders] at hHyg
      obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
      have hChkRest := check_update_tail_gen.2.2.2.2 x tail hChk0
      have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.del x tail), st.sFrames, st.rt⟩ = .inr next) ∨
          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
        apply progress_of_runCode_or_fault hSrcAt
        simp only [Spec.runCode]
        refine noFail_bind (noFail_need _) fun v => ?_
        cases v with
        | erased => exact noFail_pure _
        | _ =>
            refine noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_live _ _) fun c => ?_
            cases c.object with
            | ctor _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
            | _ => intro _ h; cases h
      rcases hProg with ⟨next, hStep⟩ | hFault
      · obtain ⟨restCode, restProg, mem, hCompRest, hEmitRest, hCodeEq, hNextEq, hPers,
          hPostHeap, hKeepCharge, hLater⟩ :=
          del_step_exec_frames hStep hComp st.emitted st.image
            art.adaptedFromSource resolved st.heapRel st.targetAt
        have hVal0 := st.validated; rw [hCodeEq] at hVal0
        obtain ⟨flowRest, hValRest, hBrSub⟩ :=
          checkInstructions_unary_void_rest_labels (op := .delete) (p1 := .object) (by simp [RuntimeOp.signature]) hVal0
        have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) =
            .inr ⟨.code st.sc tail, st.sFrames, { st.rt with heap := next.rt.heap }⟩ := by
          rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, hNextEq]
        exact ⟨.next
          { st with
            n := st.n + 1, time := st.time + 2
            body := tail, rt := { st.rt with heap := next.rt.heap }
            store := replaceHeap st.store mem
            code := restCode, prog := restProg, curFlow := flowRest
            bodySub := .delTail (hBody ▸ st.bodySub)
            checkCode := ⟨g0, hChkRest⟩, compiled := hCompRest, emitted := hEmitRest
            validated := hValRest, hygiene := hHyg
            labelStack := st.labelStack.weakenFlow hBrSub
            sourceAt := hAtNext
            cachesRel := st.cachesRel.replaceHeap (.refl _) _
            genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans hPers hP)
            heapRel := hPostHeap, ready := rfl
            chargeKeep := fun hG b => hKeepCharge (traceBytes st.rt.trace) (st.chargeKeep hG b)
            targetAt := hLater }
          (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
      · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
  | cases cs =>
      have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
      have hComp := st.compiled; rw [hBody] at hComp
      have hHyg := st.hygiene; rw [hBody] at hHyg
      obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
      rcases cases_progress_or_fault hSrcAt with ⟨discr, tag, chosenAlt, hGet, hDiscr, hFind, hStepAll⟩ | hFault
      · obtain ⟨hNorm, hAltsChk⟩ := check_cases_normalized_and_alts hChk0
        obtain ⟨branchCode, branchProg, branchLabels, branchOuter, extraLabels, branchFlow, steps,
          hBComp, hBEmit, hBVal, hBrSub, ⟨nNone, rfl, hExLen⟩, hExtraEmpty, hProgOrSize, hAfterCases⟩ :=
          cases_step_exec_general (_mod := mod) resolved st.nodup hNorm hComp st.emitted st.validated
            st.image st.emptyStack st.kindSound st.heapRel st.ready hGet hDiscr hFind st.targetAt
        have hAltMem : chosenAlt ∈ cs.alts.toList :=
          Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hFind)
        have hAltChk := hAltsChk chosenAlt hAltMem
        have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) =
            .inr ⟨.code st.sc chosenAlt.getCode, st.sFrames, st.rt⟩ := by
          rw [Spec.atTime, hSrcAt]; exact hStepAll oracle
        exact ⟨.next
          { st with
            n := st.n + 1, time := st.time + steps
            body := chosenAlt.getCode
            labels := List.replicate nNone none ++ st.labels
            code := branchCode, prog := branchProg, outer := branchOuter
            curLabels := extraLabels ++ st.curLabels, curFlow := branchFlow
            bodySub := .casesAlt hAltMem (hBody ▸ st.bodySub)
            checkCode := hAltChk, compiled := hBComp, emitted := hBEmit, validated := hBVal
            hygiene := binderNamesUnique_cases_alt hAltMem hHyg
            labelStack := st.labelStack.pushEmptyNones extraLabels nNone hExLen hExtraEmpty hBrSub
            sourceAt := hAtNext, targetAt := hAfterCases }
          (by dsimp only; omega) (by dsimp only; omega) (by
            rcases hProgOrSize with hPos | hSz
            · exact .inl (by dsimp only; omega)
            · exact .inr (by dsimp only; rw [hBody]; exact hSz))⟩
      · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
  | jp d k =>
      have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
      have hComp := st.compiled; rw [hBody] at hComp
      have hHyg := st.hygiene; rw [hBody] at hHyg
      obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
      obtain ⟨hBodyChk, hKChk⟩ := check_jp_inv hChk0
      obtain ⟨entryCode, bodyCode, hEntryComp, hBodyComp, hCodeEq⟩ := compileCode_jp_inv_gen hComp
      have hVal0 := st.validated; rw [hCodeEq] at hVal0
      obtain ⟨entryFlow, hEntryVal, hEntryBrSub, hBodyFlow⟩ := checkInstructions_jp_inv hVal0
      obtain ⟨entryProg, bodyProg, hEntryEmit, hBodyEmit, hAfterJp⟩ :=
        jp_step_exec (hCodeEq ▸ st.emitted) st.emptyStack st.targetAt
      have hStepAll : ∀ o, Spec.step mod (Spec.stickyRcPolicy .bits32) o
          ⟨.code st.sc (.jp d k), st.sFrames, st.rt⟩ =
          .inr ⟨.code { st.sc with joins := (d.fvarId, ⟨d, st.sc.env, st.sc.joins⟩) :: st.sc.joins } k,
            st.sFrames, st.rt⟩ := fun _ => rfl
      have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 1) =
          .inr ⟨.code { st.sc with joins := (d.fvarId, ⟨d, st.sc.env, st.sc.joins⟩) :: st.sc.joins } k,
            st.sFrames, st.rt⟩ := by
        rw [Spec.atTime, hSrcAt]; exact hStepAll oracle
      simp only [ImpureHygiene.codeBinders] at hHyg
      obtain ⟨hFreshJoin, hKHyg, hBodyHyg⟩ := binderNamesUnique_jp_step hHyg
      have hImgK : LocalImage st.am
          { st.sc with joins := (d.fvarId, ⟨d, st.sc.env, st.sc.joins⟩) :: st.sc.joins }
          (fun _ => True) st.fn st.ls :=
        { locals := st.image.locals, shape := st.image.shape,
          reads := st.image.reads, physical := st.image.physical }
      have hKSK : KindSound (st.fn.params.toList ++ st.fn.locals.toList)
          { st.sc with joins := (d.fvarId, ⟨d, st.sc.env, st.sc.joins⟩) :: st.sc.joins } :=
        st.kindSound
      exact ⟨.next
        { st with
          n := st.n + 1, time := st.time + 1
          labels := some d.fvarId :: st.labels
          joinsCtx := (d.fvarId, d) :: st.joinsCtx
          checkLabels := { fvarId := d.fvarId, stack? := some [] } :: st.checkLabels
          curFlow := entryFlow
          sc := { st.sc with joins := (d.fvarId, ⟨d, st.sc.env, st.sc.joins⟩) :: st.sc.joins }
          body := k
          code := entryCode, prog := entryProg, outer := []
          curLabels := .label 0 [] (bodyProg ++ st.outer) :: st.curLabels
          bodySub := .jpCont (hBody ▸ st.bodySub)
          checkCode := hKChk, compiled := hEntryComp, emitted := hEntryEmit
          validated := hEntryVal, image := hImgK, kindSound := hKSK
          hygiene := hKHyg
          labelStack := .jp (.refl _) ⟨k, hBody ▸ st.bodySub⟩ (.jpBody (hBody ▸ st.bodySub)) hBodyComp hBodyEmit hBodyChk
            hBodyFlow hEntryBrSub hBodyHyg (by simpa [List.map_map] using hFreshJoin) st.labelStack
          sourceAt := hAtNext
          targetAt := hAfterJp }
        (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
  | jmp j args =>
      have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
      have hComp := st.compiled; rw [hBody] at hComp
      have hJmpComp := compileCode_jmp_inv_gen hComp
      have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.jmp j args), st.sFrames, st.rt⟩ = .inr next) ∨
          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
        apply progress_of_runCode_or_fault hSrcAt
        simp only [Spec.runCode]
        refine noFail_bind (noFail_need _) fun jc =>
          noFail_bind (noFail_arrayMapM (noFail_scopeArg st.sc) args) fun rawVals =>
          noFail_bind ?_ fun _ => noFail_pure _
        intro why eq
        cases hEqSz : (jc.decl.params.size == rawVals.size) with
        | false => unfold Spec.bindParams at eq; simp [hEqSz, Spec.ensure, Bind.bind, Except.bind] at eq
        | true =>
            have hSz : jc.decl.params.size = rawVals.size := beq_iff_eq.mp hEqSz
            rw [bind_eq jc.env hSz] at eq
            have go : ∀ (ps : List Spec.Param) (vs : List (Spec.Value .bits32)) (acc : Spec.Env .bits32),
                NoFail (bindList acc ps vs) := by
              intro ps; induction ps with
              | nil => intro vs acc; cases vs with | nil => exact noFail_pure _ | cons _ _ => intro _ h; cases h
              | cons p ps' ih =>
                  intro vs acc; cases vs with
                  | nil => intro _ h; cases h
                  | cons v vs' =>
                      simp only [bindList]
                      exact noFail_bind (noFail_need _) fun _ =>
                        noFail_bind (noFail_checkedValue _ _) fun _ => ih vs' _
            exact go jc.decl.params.toList rawVals.toList jc.env why eq
      rcases hProg with ⟨next, hStep⟩ | hFault
      case inr => exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
      have hRun : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
          ⟨.code st.sc (.jmp j args), st.sFrames, st.rt⟩ st.sc (.jmp j args) = .ok next := by
        unfold Spec.step Spec.advance at hStep
        dsimp only at hStep
        cases hR : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
            ⟨.code st.sc (.jmp j args), st.sFrames, st.rt⟩ st.sc (.jmp j args) with
        | error e => rw [hR] at hStep; cases e <;> simp [bind, Except.bind] at hStep
        | ok m => rw [hR] at hStep; simp [bind, Except.bind, pure, Except.pure] at hStep; subst m; rfl
      simp only [Spec.runCode] at hRun
      obtain ⟨jc, hNeedJc, hRun⟩ := bind_success hRun
      have hLookJc : st.sc.joins.lookup j = some jc := by
        unfold Spec.need at hNeedJc; split at hNeedJc <;> cases hNeedJc; assumption
      obtain ⟨rawVals, hRaw, hRun⟩ := bind_success hRun
      obtain ⟨nextEnv, hBind, hNextEq⟩ := bind_success hRun
      simp only [pure, Except.pure, Except.ok.injEq] at hNextEq
      subst next
      have hJump : Spec.RC.JumpInputs st.sc j args :=
        checked_representation (input := input) accepted entryArgs owned admissible hSrcAt
      have hErasedOk : ∀ (i : Nat) p a,
          jc.decl.params[i]? = some p → args[i]? = some a →
          ImpureType.ofExpr? p.type = some .erased → st.sc.arg a = .ok .erased := by
        intro i p a hp ha erased
        exact inputs_erased_argument (hJump jc rawVals nextEnv hLookJc hRaw hBind) hRaw hp ha erased
      -- Read the selected label from validation of the compiled jump.
      have hFindCtx : findJoinPoint? st.joinsCtx j = some jc.decl := by
        have go : ∀ {ls cl jCtx sj se chLbl fl},
            LabelStackRel mod art.symbolic st.fn caches closureCands st.sc.result st.declBody
              ls cl jCtx sj se chLbl fl →
            sj.lookup j = some jc → findJoinPoint? jCtx j = some jc.decl := by
          intro ls cl jCtx sj se chLbl fl hLS hL
          induction hLS with
          | nil => simp [List.lookup] at hL
          | ifElse _ _ ih => exact ih hL
          | @jp _ _ _ _ _ _ _ d' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
              simp only [List.lookup] at hL
              by_cases hHit : j = d'.fvarId
              · subst hHit; simp only [beq_self_eq_true, Option.some.injEq] at hL; subst jc
                simp [findJoinPoint?]
              · have hNe : (j == d'.fvarId) = false := beq_eq_false_iff_ne.mpr hHit
                simp only [hNe] at hL
                have hN : (d'.fvarId.name == j.name) = false :=
                  beq_eq_false_iff_ne.mpr (fun hEq => by cases j; cases d'.fvarId; simp at hEq; subst hEq; exact hHit rfl)
                simp [findJoinPoint?, hN, ih hL]
          | @extraJoin _ _ _ sj' _ _ _ x _ notLive _ ih =>
              have hIn : j.name ∈ sj'.map (·.1.name) := by
                obtain ⟨l, r, hEq, _⟩ := List.lookup_eq_some_iff.mp hL
                exact List.mem_map.mpr ⟨(j, jc), by rw [hEq]; simp, rfl⟩
              have hNe : x.name ≠ j.name := fun hEq => notLive (hEq ▸ hIn)
              simp [findJoinPoint?, beq_eq_false_iff_ne.mpr hNe, ih hL]
        exact go st.labelStack hLookJc
      have hJInBr : j ∈ st.curFlow.branches := by
        -- Extract `argCode` from `hJmpComp` and apply `checkInstructions_jmp_validated`!
        have hJmpC := hJmpComp
        unfold compileJump at hJmpC
        rw [hFindCtx] at hJmpC; dsimp only at hJmpC
        by_cases hSz : args.size = jc.decl.params.size
        · simp only [bne_iff_ne, ne_eq, hSz, not_true_eq_false, ↓reduceIte] at hJmpC
          obtain ⟨argCode, hFold, hCodeEq⟩ := bind_success hJmpC
          simp only [pure, Except.pure, Except.ok.injEq] at hCodeEq
          have hValJ := st.validated; rw [← hCodeEq] at hValJ
          have hInstsAndLen : (∀ i ∈ argCode, JumpArgInst i) ∧ argCode.length = jc.decl.params.size := by
            rw [← Array.foldlM_toList] at hFold
            let stepFn : List Instruction → Spec.Param × Spec.Arg → Except CompileError (List Instruction) :=
              fun (instructions : List Instruction) (pair : Spec.Param × Spec.Arg) => do
                let expected ← checkedJoinParamKind jc.decl pair.fst
                let (argument, actual) ←
                  match pair.snd, expected with
                  | .erased, .object => pure ([Instruction.i32Const AbiKind.object 0], AbiKind.object)
                  | arg@(.fvar fvarId), .object =>
                      let compiled@(_, actual) ← compileArg st.ctx arg
                      if actual == AbiKind.tobject && guardedObjectJoinParam jc.decl pair.fst then
                        pure ([Instruction.localGetObject fvarId], AbiKind.object)
                      else pure compiled
                  | arg, _ => compileArg st.ctx arg
                unless actual.leanCompatible expected do
                  throw (CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI")
                return instructions ++ argument
            have hStepOne : ∀ {ac m : List Instruction} {pr : Spec.Param × Spec.Arg},
                stepFn ac pr = .ok m → ∃ i1, JumpArgInst i1 ∧ m = ac ++ [i1] := by
              intro ac m ⟨p', a'⟩ hm
              dsimp only [stepFn] at hm
              obtain ⟨exp', _, hm⟩ := bind_success hm
              have hRun : ∀ (c1 : List Instruction) (act' : AbiKind),
                  (if act'.leanCompatible exp' = true then (pure (ac ++ c1) : Except CompileError (List Instruction))
                    else do
                      throw (CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI")
                      pure (ac ++ c1)) = Except.ok m →
                  m = ac ++ c1 := by
                intro c1 act' hI
                by_cases hC : act'.leanCompatible exp' = true
                · simp only [hC, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hI; exact hI.symm
                · simp [hC, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hI
              cases a' with
              | type _ h => nomatch h
              | erased =>
                  cases exp' with
                  | object =>
                      simp only [pure, Except.pure, Bind.bind, Except.bind] at hm
                      exact ⟨.i32Const .object 0, .constZero .object rfl, hRun _ _ hm⟩
                  | _ =>
                      obtain ⟨⟨c1, act'⟩, hCA, hm⟩ := bind_success hm
                      simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hCA
                      obtain ⟨rfl, _⟩ := hCA
                      exact ⟨.i32Const .erased 0, .constZero .erased rfl, hRun _ _ hm⟩
              | fvar y =>
                  cases exp' with
                  | object =>
                      obtain ⟨⟨c0, act0⟩, hCA, hm⟩ := bind_success hm
                      rcases compileArg_shape hCA with ⟨hB, _, _⟩ | ⟨_, hY, rfl, _⟩
                      · cases hB
                      · cases hY
                        by_cases hG : (act0 == AbiKind.tobject && guardedObjectJoinParam jc.decl p') = true
                        · simp only [hG, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hm
                          exact ⟨.localGetObject y, .localGetObject y, hRun _ _ hm⟩
                        · simp only [hG, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hm
                          exact ⟨.localGet y, .localGet y, hRun _ _ hm⟩
                  | _ =>
                      obtain ⟨⟨c1, act'⟩, hCA, hm⟩ := bind_success hm
                      rcases compileArg_shape hCA with ⟨hB, _, _⟩ | ⟨_, hY, rfl, _⟩
                      · cases hB
                      · cases hY
                        exact ⟨.localGet y, .localGet y, hRun _ _ hm⟩
            have go : ∀ (prs : List (Spec.Param × Spec.Arg)) (ac oc : List Instruction),
                (∀ i ∈ ac, JumpArgInst i) →
                prs.foldlM stepFn ac = .ok oc →
                (∀ i ∈ oc, JumpArgInst i) ∧ oc.length = ac.length + prs.length := by
              intro prs; induction prs with
              | nil => intro ac oc hA hF; simp [pure, Except.pure] at hF; subst oc; exact ⟨hA, by simp⟩
              | cons pr prs' ih =>
                  intro ac oc hA hF; rw [List.foldlM_cons] at hF
                  obtain ⟨m, hm, hr⟩ := bind_success hF
                  obtain ⟨i1, hI1, rfl⟩ := hStepOne hm
                  obtain ⟨hAllR, hLenR⟩ := ih (ac ++ [i1]) oc (fun i hi => by
                    rcases List.mem_append.mp hi with hL | hR
                    · exact hA i hL
                    · simp at hR; subst i; exact hI1) hr
                  exact ⟨hAllR, by simp [hLenR]; omega⟩
            have hFold' : (jc.decl.params.toList.zip args.toList).foldlM stepFn [] = .ok argCode := by
              rw [Array.toList_zip] at hFold; exact hFold
            obtain ⟨hA, hL⟩ := go (jc.decl.params.toList.zip args.toList) [] argCode (by simp) hFold'
            exact ⟨hA, by simpa [hSz] using hL⟩
          exact checkInstructions_jmp_validated st.nodup hInstsAndLen.1
            (by simpa using hInstsAndLen.2) hValJ
        · have hNe : (args.size != jc.decl.params.size) = true := by simp [hSz]
          simp [hNe, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hJmpC
      obtain ⟨depth, skipLabels, restLabels, bodyCode, bodyProg, outerProg,
        targetLabels, targetJoinsCtx, targetCheckLabels, targetFlow,
        _, hFindLbl, hCurLblEq, hSkipLen, hSkipAll, hEnvExt, hBodySubC, hBodyComp, hBodyEmit,
        hBodyVal, hBodyChk, hBodyHyg, hRestLblStack⟩ :=
        st.labelStack.lookupJoin hLookJc hJInBr
      have hSizeParam : jc.decl.params.size = rawVals.size := (Spec.RC.bindParams_typed hBind).1
      -- Get `bs` list & `Nodup` from `hBodyHyg`
      have hBindEq := hBind
      rw [bind_eq jc.env hSizeParam] at hBindEq
      have hTargetAt := st.targetAt
      rw [hCurLblEq, List.append_assoc] at hTargetAt
      have hNodupParams : (jc.decl.params.toList.map fun p => p.fvarId.name).Nodup := by
        have hSub : (ImpureHygiene.paramIds jc.decl.params).Sublist
            (jc.env.map Prod.fst ++ ImpureHygiene.paramIds jc.decl.params ++
              jc.joins.map Prod.fst ++ ImpureHygiene.codeBinders jc.decl.value) := by
          have s1 := List.sublist_append_right (jc.env.map Prod.fst) (ImpureHygiene.paramIds jc.decl.params)
          have s2 := List.sublist_append_left (jc.env.map Prod.fst ++ ImpureHygiene.paramIds jc.decl.params) (jc.joins.map Prod.fst)
          have s3 := List.sublist_append_left (jc.env.map Prod.fst ++ ImpureHygiene.paramIds jc.decl.params ++ jc.joins.map Prod.fst)
            (ImpureHygiene.codeBinders jc.decl.value)
          exact (s1.trans s2).trans s3
        have hNd := List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (hBodyHyg.sublist hSub))
        simpa [ImpureHygiene.paramIds, List.map_map, Function.comp_def] using hNd
      obtain ⟨out, _, ⟨hOutImg⟩, hOutVals, hOutKS, hAfterJmp⟩ :=
        jmp_step_exec (_mod := mod) hFindCtx rfl st.nodup hNodupParams hJmpComp st.emitted
          st.validated hFindLbl hSkipLen hSkipAll st.image st.kindSound hEnvExt
          st.emptyStack hRaw hBind hErasedOk hTargetAt
      -- Show `EnvExtends jc.env nextEnv` & `hygiene` for `nextEnv`!
      have hBindDecomp : ∃ bs, bs.length = jc.decl.params.size ∧
          nextEnv = (Spec.RC.pairs jc.decl.params.toList bs).reverse ++ jc.env := by
        have go : ∀ (ps : List Spec.Param) (rvs : List (Spec.Value .bits32)) (acc : Spec.Env .bits32),
            ps.length = rvs.length → bindList acc ps rvs = .ok nextEnv →
            ∃ bs, bs.length = ps.length ∧ nextEnv = (Spec.RC.pairs ps bs).reverse ++ acc := by
          intro ps; induction ps with
          | nil =>
              intro rvs acc hL hB; cases rvs with
              | cons _ _ => simp at hL
              | nil => simp [bindList] at hB; subst nextEnv; exact ⟨[], rfl, by simp [Spec.RC.pairs]⟩
          | cons p ps' ih =>
              intro rvs acc hL hB; cases rvs with
              | nil => simp at hL
              | cons rv rvs' =>
                  simp only [bindList] at hB
                  obtain ⟨_, _, hB⟩ := bind_success hB
                  obtain ⟨bv, _, hB⟩ := bind_success hB
                  obtain ⟨bs', hL', hE'⟩ := ih rvs' ((p.fvarId, bv) :: acc) (by simpa using hL) hB
                  exact ⟨bv :: bs', by simp [hL'], by rw [hE']; simp [Spec.RC.pairs, List.reverse_cons, List.append_assoc]⟩
        obtain ⟨bs, hL, hE⟩ := go jc.decl.params.toList rawVals.toList jc.env (by simpa using hSizeParam) hBindEq
        exact ⟨bs, by simpa using hL, hE⟩
      obtain ⟨bs, hBsLen, hNextEnvEq⟩ := hBindDecomp
      have hNextHyg : ImpureHygiene.BinderNamesUnique
          (nextEnv.map Prod.fst ++ jc.joins.map Prod.fst ++ ImpureHygiene.codeBinders jc.decl.value) := by
        rw [hNextEnvEq, List.map_append]
        exact (binderNamesUnique_jmp_step rfl (by simpa using hBsLen) hBodyHyg).2
      have hEnvExtNext : EnvExtends jc.env nextEnv := by
        intro x v hLook
        rw [hNextEnvEq, List.lookup_append]
        have hXInJc : x ∈ jc.env.map Prod.fst := by
          obtain ⟨l, r, hEq, _⟩ := List.lookup_eq_some_iff.mp hLook
          exact List.mem_map.mpr ⟨(x, v), by rw [hEq]; simp, rfl⟩
        have hNotInPairs : (Spec.RC.pairs jc.decl.params.toList bs).reverse.lookup x = none := by
          apply List.lookup_eq_none_iff.mpr
          intro p hp
          have hInP : p.1 ∈ ImpureHygiene.paramIds jc.decl.params := by
            have hM : p ∈ Spec.RC.pairs jc.decl.params.toList bs := List.mem_reverse.mp hp
            have hMapP : (Spec.RC.pairs jc.decl.params.toList bs).map Prod.fst =
                jc.decl.params.toList.map (·.fvarId) := by
              have hLen0 : bs.length = jc.decl.params.toList.length := by simpa using hBsLen
              clear hp hM hNextEnvEq hBindEq hBind hNextHyg hBsLen
              generalize jc.decl.params.toList = qs at hLen0 ⊢
              induction qs generalizing bs with
              | nil => cases bs <;> simp [Spec.RC.pairs] at hLen0 ⊢
              | cons q qs' ih =>
                  cases bs with
                  | nil => simp at hLen0
                  | cons b bs' =>
                      have hSub : bs'.length = qs'.length := by simpa using hLen0
                      simpa [Spec.RC.pairs] using ih bs' hSub
            rw [ImpureHygiene.paramIds, ← hMapP]
            exact List.mem_map.mpr ⟨p, hM, rfl⟩
          have hSub : (jc.env.map Prod.fst ++ ImpureHygiene.paramIds jc.decl.params).Sublist
              (jc.env.map Prod.fst ++ ImpureHygiene.paramIds jc.decl.params ++
                jc.joins.map Prod.fst ++ ImpureHygiene.codeBinders jc.decl.value) :=
            (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
          have hDisj := (List.pairwise_append.mp (hBodyHyg.sublist hSub)).2.2
          exact bne_iff_ne.mpr (fun hEq => hDisj x hXInJc p.1 hInP (congrArg FVarId.name hEq))
        rw [hNotInPairs]; exact hLook
      have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 1) =
          .inr ⟨.code { env := nextEnv, joins := jc.joins, result := st.sc.result } jc.decl.value,
            st.sFrames, st.rt⟩ := by
        rw [Spec.atTime, hSrcAt]; exact hStep
      exact ⟨.next
        { st with
          n := st.n + 1
          time := st.time + jc.decl.params.size + jc.decl.params.size + depth + 2
          labels := targetLabels
          joinsCtx := (jc.decl.fvarId, jc.decl) :: targetJoinsCtx
          checkLabels := targetCheckLabels
          curFlow := targetFlow
          sc := { env := nextEnv, joins := jc.joins, result := st.sc.result }
          body := jc.decl.value
          ls := out
          code := bodyCode, prog := bodyProg, outer := outerProg
          curLabels := restLabels
          bodySub := hBodySubC
          checkCode := hBodyChk, compiled := hBodyComp, emitted := hBodyEmit
          validated := hBodyVal, image := hOutImg, emptyStack := hOutVals
          kindSound := hOutKS, hygiene := hNextHyg
          labelStack := hRestLblStack.extendEnv hEnvExtNext
          sourceAt := hAtNext
          targetAt := by simpa [List.append_assoc] using hAfterJmp }
        (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
  | «let» d tail =>
      have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
      have hComp := st.compiled; rw [hBody] at hComp
      have hHyg := st.hygiene; rw [hBody] at hHyg; simp only [ImpureHygiene.codeBinders] at hHyg
      obtain ⟨hFreshD, hTailHyg⟩ := binderNamesUnique_let_step hHyg
      have hEnvExtD : ∀ v, EnvExtends st.sc.env (Spec.boundScope st.sc d.fvarId v).env :=
        fun v => EnvExtends.cons_fresh fun p hp => hFreshD p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
      obtain ⟨tDecl, g', hTyDecl, hLetChk, hChkRest⟩ := check_let_tail_dc' hChk0
      have hProducer : Spec.RC.KeptProducer mod st.sc d :=
        checked_representation (input := input) accepted entryArgs owned admissible hSrcAt
      cases hVal : d.value with
      | proj _ _ _ h => nomatch h
      | const _ _ _ h => nomatch h
      | reset _ _ | reuse _ _ _ _ =>
          -- Raw `reset`/`reuse` throws `.invalid` in `Spec.evalLet` → immediate `.sourceFault`
          have hWrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (st.n + 1) =
              .inl (.goesWrong st.rt.trace) := by
            rw [Spec.atTime, hSrcAt]
            simp [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet, hTyDecl, Spec.need,
              hVal, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
          exact ⟨.sourceFault (st.n + 1) st.rt.trace hWrong rfl⟩
      | erased =>
          have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
              Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
            apply progress_of_runCode_or_fault hSrcAt
            simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
            exact noFail_bind (noFail_need _) fun _ =>
              noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _
          rcases hProg with ⟨next, hStep⟩ | hFault
          case inr => exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
          obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv hComp
          obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
          have hTargetAt := st.targetAt; rw [hProgEq, List.append_assoc] at hTargetAt
          obtain ⟨out, hValCodeEq, hNextEq, ⟨imgOut⟩, hStackEq, hLater⟩ :=
            erased_step_exec_frames hVal hStep head part st.image hTargetAt
          have hVal0 := st.validated; rw [hCodeEq, hValCodeEq] at hVal0
          obtain ⟨kP, ky, flowRest, rfl, hFindY, hCompatY, hValRest, hBrSub⟩ :=
            checkInstructions_let_rest_kind_labels st.nodup checkInstructions_erased_push_labels hVal0
          have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
              ValueMatchesKind k' .erased := by
            intro k' hk'; rw [hFindY] at hk'; cases hk'
            exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp (.inr rfl)
          have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (st.n + 1) =
              .inr ⟨.code (Spec.boundScope st.sc d.fvarId .erased) tail, st.sFrames, st.rt⟩ := by
            rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, hNextEq]
          exact ⟨.next
            { st with
              n := st.n + 1, time := st.time + 2
              sc := Spec.boundScope st.sc d.fvarId .erased, body := tail
              ls := out, code := restCode, prog := last, curFlow := flowRest
              bodySub := .letTail (hBody ▸ st.bodySub)
              checkCode := ⟨g', hChkRest⟩, compiled := compiledRest, emitted := emittedRest
              validated := hValRest, image := imgOut, emptyStack := hStackEq.trans st.emptyStack
              kindSound := KindSound.bind st.kindSound hValKy
              hygiene := by simpa [Spec.boundScope] using hTailHyg
              labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv (hEnvExtD .erased)
              sourceAt := hAtNext, targetAt := hLater }
            (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
      | lit lit =>
          have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
              Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
            apply progress_of_runCode_or_fault hSrcAt
            simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
            refine noFail_bind (noFail_need _) fun _ =>
              noFail_bind ?_ (fun _ => noFail_continueLet _ _ _ _ _ _)
            cases lit with
            | nat n =>
                simp only [Spec.literal]
                split
                · exact noFail_bind (noFail_tag _) fun _ => noFail_pure _
                · exact noFail_pure _
            | _ => exact noFail_pure _
          rcases hProg with ⟨next, hStep⟩ | hFault
          case inr => exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
          obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv hComp
          obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
          by_cases hRtLit : ∃ p, RuntimeLiteral lit p
          · obtain ⟨p, hP⟩ := hRtLit
            have hTargetAt := st.targetAt; rw [hProgEq, List.append_assoc] at hTargetAt
            rcases literal_step_exec_frames hP hVal hTyDecl hStep head part st.image
              art.adaptedFromSource resolved st.heapRel hTargetAt with
              ⟨v, out, mem, am', nextEq, obj, _, persStep, ext, postHeap, keepCharge, ⟨img'⟩, stackEq, later⟩ |
              ⟨failAt, witness, cut, noRoom, idxEq, classified, live, stopped⟩
            · obtain ⟨rk, _, accepts, hLitCode⟩ := literal_compiled hVal head
              have hVal0 := st.validated
              rw [hCodeEq, hLitCode, hP.emitted] at hVal0
              obtain ⟨kP, ky, flowRest, hKpEq, hFindY, hCompatY, hValRest, hBrSub⟩ :=
                checkInstructions_let_rest_kind_labels st.nodup checkInstructions_runtime_literal_labels hVal0
              subst kP
              have hValRK := runtimeLiteral_matches hP accepts obj
              have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
                  ValueMatchesKind k' v := by
                intro k' hk'; rw [hFindY] at hk'; cases hk'
                exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hValRK
              have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                  (Spec.start mod entry input.args input.rt) (st.n + 1) =
                  .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames,
                    { st.rt with heap := next.rt.heap }⟩ := by
                rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, nextEq]
              exact ⟨.next
                { st with
                  n := st.n + 1, time := st.time + 2
                  sc := Spec.boundScope st.sc d.fvarId v, body := tail
                  rt := { st.rt with heap := next.rt.heap }
                  am := am', store := replaceHeap st.store mem, ls := out
                  code := restCode, prog := last, curFlow := flowRest
                  bodySub := .letTail (hBody ▸ st.bodySub)
                  checkCode := ⟨g', hChkRest⟩, compiled := compiledRest, emitted := emittedRest
                  validated := hValRest, image := img', emptyStack := stackEq.trans st.emptyStack
                  kindSound := KindSound.bind st.kindSound hValKy
                  hygiene := by simpa [Spec.boundScope] using hTailHyg
                  labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv (hEnvExtD v)
                  stackRel := st.stackRel.mono openObs.customFrameMono ext
                  sourceAt := hAtNext
                  cachesRel := st.cachesRel.replaceHeap ext _
                  genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans persStep hP)
                  amExt := st.amExt.trans ext, heapRel := postHeap, ready := rfl
                  chargeKeep := fun hG b => keepCharge (traceBytes st.rt.trace) (st.chargeKeep hG b)
                  targetAt := later }
                (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
            · refine ⟨.exhaustion failAt witness cut ?_ idxEq classified live stopped⟩
              intro hG hWithin hSmall
              have hNextAtOracle : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                  (Spec.start mod entry input.args input.rt) (st.n + 1) = .inr next := by
                rw [Spec.atTime, hSrcAt]; exact hStep
              have hSmallBound := hSmall (st.n + 1) next hNextAtOracle
              have hTrSame : next.rt.trace = st.rt.trace := by
                obtain ⟨_, _, _, _, _, hNextEq⟩ := step_literal hVal rfl hStep head
                rw [hNextEq]
              rw [hTrSame] at hSmallBound
              exact noRoom (traceBytes st.rt.trace) (st.chargeKeep hG hWithin)
                (by have : heapBase + (heapBytes next.rt.heap + traceBytes st.rt.trace) ≤ heapBase + floorBytes :=
                      Nat.add_le_add_left hSmallBound heapBase
                    have hW : heapBase + floorBytes ≤ wordModulus := by decide
                    omega)
          · obtain ⟨kind, v, hLitValCode, _, valueEq, stepEq⟩ := step_literal hVal rfl hStep head
            rw [hLitValCode] at part
            obtain ⟨idx, inst, c, heapEq, valRel, found, hPartEq, push⟩ := scalar_shape st.am hRtLit valueEq part
            rw [heapEq] at stepEq
            have valid := findFVar?_lt_length found
            rw [show (st.fn.params.toList ++ st.fn.locals.toList).length =
              st.ls.params.length + st.ls.locals.length by simpa using st.image.shape] at valid
            let pushed := { st.ls with values := physicalOfLane c.toLaneValue :: st.ls.values }
            obtain ⟨out, setOk⟩ := locals_set?_exists (locals := pushed)
              (value := physicalOfLane c.toLaneValue) valid
            have pushStep : ∀ k, returnMachine (readInstance art init) (services.trap tgt)
                art.adapted.wasmModule hosts.env k
                ⟨st.store, .running st.ls (inst :: .localSet idx :: (last ++ st.outer)), st.curLabels ++ st.restWasm⟩ =
                .inr ⟨st.store, .running pushed (.localSet idx :: (last ++ st.outer)), st.curLabels ++ st.restWasm⟩ := by
              have hP := Push.step hostedAtomic (fun s => s.host.runtime.trace)
                (readReturn (readInstance art init))
                (classifyHeapTrap (viewEvents id) (services.trap tgt)) (initial := st.store) push
                (fun _ => rfl) (fun _ => rfl) art.adapted.wasmModule hosts.env st.ls
                (.localSet idx :: (last ++ st.outer)) (st.curLabels ++ st.restWasm)
              exact hP.2
            have setExec : Wasm.execOne 1 art.adapted.wasmModule st.store pushed (.localSet idx) hosts.env =
                .Fallthrough st.store { out with values := st.ls.values } := by
              simp only [Wasm.execOne.eq_def, pushed, setOk]
            have hTargetAt := st.targetAt
            rw [hProgEq, hPartEq, List.append_assoc] at hTargetAt
            have hLater : atTime (returnMachine (readInstance art init) (services.trap tgt)
                art.adapted.wasmModule hosts.env) initial (st.time + 2) =
                .inr ⟨st.store, .running { out with values := st.ls.values } (last ++ st.outer),
                  st.curLabels ++ st.restWasm⟩ := by
              rw [atTime_succ, atTime_succ, hTargetAt]
              dsimp only; simp only [List.cons_append, List.nil_append]
              rw [pushStep st.time]; dsimp only
              simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, setExec]
            have lengths := locals_lengths_of_set? setOk
            have changed := localUpdate_of_set? setOk
            let out' : Wasm.Locals := { out with values := st.ls.values }
            have imgOut : LocalImage st.am (Spec.boundScope st.sc d.fvarId v) (fun _ => True) st.fn out' := by
              let img' := st.image.assign found (.refl _) valRel changed lengths.1 lengths.2
              exact { img' with reads := fun _ get => img'.reads (.inr trivial) get }
            have hVal0 := st.validated; rw [hCodeEq, hLitValCode] at hVal0
            obtain ⟨kP, ky, flowRest, hKP, hFindY, hCompatY, hValRest, hBrSub⟩ :=
              checkInstructions_let_rest_kind_labels st.nodup (checkInstructions_literal_push_labels hRtLit) hVal0
            have hValKind : ValueMatchesKind kP v := by
              cases lit with
              | nat k => exact False.elim (hRtLit ⟨_, .nat k⟩)
              | str s => exact False.elim (hRtLit ⟨_, .str s⟩)
              | uint8 u =>
                  simp only [Spec.literal, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at valueEq
                  rw [← valueEq.2, hKP]; exact ⟨u, rfl⟩
              | uint16 u =>
                  simp only [Spec.literal, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at valueEq
                  rw [← valueEq.2, hKP]; exact ⟨u, rfl⟩
              | uint32 u =>
                  simp only [Spec.literal, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at valueEq
                  rw [← valueEq.2, hKP]; exact ⟨u, rfl⟩
              | uint64 u =>
                  simp only [Spec.literal, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at valueEq
                  rw [← valueEq.2, hKP]; exact ⟨u, rfl⟩
              | usize u =>
                  simp only [Spec.literal, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at valueEq
                  rw [← valueEq.2, hKP]; exact ⟨_, rfl⟩
            have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
                ValueMatchesKind k' v := by
              intro k' hk'; rw [hFindY] at hk'; cases hk'
              exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hValKind
            have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) =
                .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
              rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, stepEq]; rfl
            exact ⟨.next
              { st with
                n := st.n + 1, time := st.time + 2
                sc := Spec.boundScope st.sc d.fvarId v, body := tail
                ls := out', code := restCode, prog := last, curFlow := flowRest
                bodySub := .letTail (hBody ▸ st.bodySub)
                checkCode := ⟨g', hChkRest⟩, compiled := compiledRest, emitted := emittedRest
                validated := hValRest, image := imgOut, emptyStack := st.emptyStack
                kindSound := KindSound.bind st.kindSound hValKy
                hygiene := by simpa [Spec.boundScope] using hTailHyg
                labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv (hEnvExtD v)
                sourceAt := hAtNext, targetAt := hLater }
              (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
      | ctor info raw =>
          cases hRef : info.isRef with
          | false =>
              -- Immediate/enum constructor
              have hKept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void := by
                simpa only [Spec.RC.KeptProducer, hVal] using hProducer
              obtain ⟨hErDecl, hNotVoid⟩ := hKept tDecl hTyDecl
              obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv hComp
              -- Extract `raw = #[]` and `info.cidx ≤ maxTaggedPayload` directly from source progress
              have hEnumFacts : (raw = #[] ∧ info.cidx ≤ WordSize.bits32.maxTaggedPayload) ∨
                  Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                    (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
                have hProgE : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                    ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
                    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                      (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
                  apply progress_of_runCode_or_fault hSrcAt
                  simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
                  refine noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_ensure _ _) fun _ => ?_
                  simp only [hRef, Bool.false_eq_true, ↓reduceIte]
                  exact noFail_bind (noFail_tag _) fun _ => noFail_bind (noFail_pure _) fun _ =>
                    noFail_continueLet _ _ _ _ _ _
                rcases hProgE with ⟨nextE, hStepE⟩ | hFaultE
                · left
                  have hRunE : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
                      ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc (.let d tail) = .ok nextE := by
                    unfold Spec.step Spec.advance at hStepE; dsimp only at hStepE
                    cases hR : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
                        ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc (.let d tail) with
                    | error e => rw [hR] at hStepE; cases e <;> simp [bind, Except.bind] at hStepE
                    | ok m => rw [hR] at hStepE; simp [bind, Except.bind, pure, Except.pure] at hStepE; subst m; rfl
                  simp only [Spec.runCode, Spec.evalLet, hVal] at hRunE
                  obtain ⟨_, _, hRunE⟩ := bind_success hRunE
                  obtain ⟨_, hEns, _⟩ := bind_success hRunE
                  unfold Spec.ensure at hEns
                  split at hEns
                  · rename_i hCond
                    obtain ⟨hFits, hSz⟩ := Bool.and_eq_true _ _ |>.mp hCond
                    have hSz0 : raw.size = 0 := by
                      have hInfoSz0 : info.size = 0 := (no_fields hRef).1
                      have := beq_iff_eq.mp hSz; omega
                    have hEmptyRaw : raw = #[] := Array.eq_empty_of_size_eq_zero hSz0
                    have hBnd : info.cidx ≤ WordSize.bits32.maxTaggedPayload :=
                      of_decide_eq_true (by simpa [Spec.layoutFits, hRef] using hFits)
                    exact ⟨hEmptyRaw, hBnd⟩
                  · cases hEns
                · exact .inr hFaultE
              rcases hEnumFacts with ⟨rfl, hBound⟩ | hFaultE
              case inr => exact ⟨.sourceFault (st.n + 1) st.rt.trace hFaultE rfl⟩
              rcases enum_source_or_fault hVal hRef hBound hKept hSrcAt with hStepAll | hFaultE
              case inr => exact ⟨.sourceFault (st.n + 1) st.rt.trace hFaultE rfl⟩
              obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
              obtain ⟨kEnum, hValEq⟩ := enum_compiled hVal head
              have invoke := enum_call hRef hBound st.store kEnum
              rw [st.ready] at invoke; rw [hValEq] at part
              obtain ⟨idx, out, found, write, pars, locals, stackEq, _, run⟩ := call_set (args := [])
                hostedAtomic (fun s => s.host.runtime.trace)
                (readReturn (readInstance art init))
                (classifyHeapTrap (viewEvents id) (services.trap tgt))
                art.adaptedFromSource resolved part
                (hf := allocCtorFn info #[] kEnum) rfl rfl rfl invoke st.ls st.image.shape (fun _ => rfl)
                (last ++ st.outer) (st.curLabels ++ st.restWasm)
              have hTargetAt := st.targetAt; rw [hProgEq, List.append_assoc] at hTargetAt
              have hLater := run initial st.time hTargetAt
              let img' := st.image.assign found (.refl _) (.tagged info.cidx hBound) write pars locals
              have imgOut : LocalImage st.am (Spec.boundScope st.sc d.fvarId (.object (.tagged info.cidx hBound)))
                  (fun _ => True) st.fn out :=
                { img' with reads := fun _ get => img'.reads (.inr trivial) get }
              have hVal0 := st.validated; rw [hCodeEq, hValEq] at hVal0
              have hPushEnum : ∀ (s : OperandStack) (f : Flow),
                  checkInstructions (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels)
                    (some s) [.call (.runtime (.allocCtor info #[] kEnum))] = .ok f →
                  ∃ k, f.fallthrough = some (s ++ [k]) ∧ k = kEnum := by
                intro s f hOk
                have hSig := checkInstructions_runtimeCall_sig_labels hOk
                have hFall := (checkInstructions_call_exact_result_labels hSig (kRes := kEnum) (by rfl) hOk).1
                exact ⟨kEnum, by simpa [RuntimeOp.signature] using hFall, rfl⟩
              obtain ⟨kP, ky, flowRest, hKpEq, hFindY, hCompatY, hValRest, hBrSub⟩ :=
                checkInstructions_let_rest_kind_labels st.nodup hPushEnum hVal0
              subst kP
              have hLVKEnum : Fir.Wasm.checkedAbiKind d.type = .ok kEnum := by
                unfold compileLetValue at head
                obtain ⟨k', hK', head⟩ := bind_success head; rw [hVal] at head; dsimp only at head
                split at head
                · obtain ⟨⟨argsC, kindsC⟩, hCA, hEq⟩ := bind_success head
                  simp only [pure, Except.pure, Except.ok.injEq] at hEq
                  have hEmptyArgs : argsC = [] ∧ kindsC = #[] := by
                    simp [compileArgs, pure, Except.pure] at hCA; exact hCA
                  obtain ⟨rfl, rfl⟩ := hEmptyArgs
                  rw [hValEq] at hEq; cases hEq; simpa [Fir.Wasm.letValueKind, hVal] using hK'
                · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at head
              have hMatchEnum := evalLet_bound_matchesType hTyDecl ⟨hErDecl, hNotVoid⟩
                (hStepAll oracle) (.inr (.inl ⟨info, #[], hVal⟩))
              have hVMEnum := letValueKind_of_matchesType hLVKEnum hTyDecl hNotVoid hErDecl hMatchEnum
              have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
                  ValueMatchesKind k' (.object (.tagged info.cidx hBound)) := by
                intro k' hk'; rw [hFindY] at hk'; cases hk'
                exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hVMEnum
              have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                  (Spec.start mod entry input.args input.rt) (st.n + 1) =
                  .inr ⟨.code (Spec.boundScope st.sc d.fvarId (.object (.tagged info.cidx hBound))) tail,
                    st.sFrames, st.rt⟩ := by
                rw [Spec.atTime, hSrcAt]; exact hStepAll oracle
              exact ⟨.next
                { st with
                  n := st.n + 1, time := st.time + 2
                  sc := Spec.boundScope st.sc d.fvarId (.object (.tagged info.cidx hBound)), body := tail
                  ls := out, code := restCode, prog := last, curFlow := flowRest
                  bodySub := .letTail (hBody ▸ st.bodySub)
                  checkCode := ⟨g', hChkRest⟩, compiled := compiledRest, emitted := emittedRest
                  validated := hValRest, image := imgOut, emptyStack := stackEq.trans st.emptyStack
                  kindSound := KindSound.bind st.kindSound hValKy
                  hygiene := by simpa [Spec.boundScope] using hTailHyg
                  labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv (hEnvExtD _)
                  sourceAt := hAtNext, targetAt := hLater }
                (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
          | true =>
              -- Heap-allocating constructor (`refCtor`)
              have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                  ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
                  Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                    (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
                apply progress_of_runCode_or_fault hSrcAt
                simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
                refine noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_ensure _ _) fun _ => ?_
                simp only [hRef, ↓reduceIte]
                exact noFail_bind (noFail_arrayMapM (noFail_scopeArg st.sc) raw) fun _ =>
                  noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _
              rcases hProg with ⟨next, hStep⟩ | hFault
              case inr => exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
              obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv hComp
              obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
              have hTargetAt := st.targetAt; rw [hProgEq, List.append_assoc] at hTargetAt
              rcases refCtor_step_exec_frames_budget accepted admissible entryArgs owned hSrcAt hVal hRef hStep
                head part st.image art.adaptedFromSource resolved st.heapRel hTargetAt with
                ⟨v, out, mem, am', nextEq, ⟨obj, hvObj⟩, persStep, ext, postHeap, keepCharge, ⟨img'⟩, stackEq, later⟩ |
                ⟨failAt, witness, cut, noRoom, idxEq, classified, live, stopped⟩
              · obtain ⟨kinds, kResult, hCtorCode, hSzKinds⟩ := compiled_constructor hVal head
                have hVal0 := st.validated; rw [hCodeEq, hCtorCode] at hVal0
                obtain ⟨kP, ky, flowRest, hKpEq, hFindY, hCompatY, hValRest, hBrSub⟩ :=
                  checkInstructions_let_rest_kind_labels st.nodup
                    (checkInstructions_allocCtor_push_labels hSzKinds) hVal0
                subst kP
                have hLVKCtor : Fir.Wasm.checkedAbiKind d.type = .ok kResult := by
                  unfold compileLetValue at head
                  obtain ⟨k', hK', head⟩ := bind_success head; rw [hVal] at head; dsimp only at head
                  split at head
                  · obtain ⟨⟨argsC, kindsC⟩, _, hEq⟩ := bind_success head
                    simp only [pure, Except.pure, Except.ok.injEq] at hEq
                    rw [hCtorCode] at hEq
                    have hLast := congrArg List.getLast? hEq
                    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                      List.getLast?_singleton, Option.some.injEq, Instruction.call.injEq,
                      CallTarget.runtime.injEq, RuntimeOp.allocCtor.injEq] at hLast
                    rw [← hLast.2.2]; simpa [Fir.Wasm.letValueKind, hVal] using hK'
                  · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at head
                have hValKResult : ValueMatchesKind kResult v := by
                  by_cases hEr : tDecl = .erased
                  · unfold Fir.Wasm.checkedAbiKind Fir.Wasm.abiKind at hLVKCtor
                    rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type tDecl hTyDecl, hEr] at hLVKCtor
                    simp only [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Except.bind, pure, Except.pure,
                      Except.ok.injEq] at hLVKCtor
                    rw [← hLVKCtor]; exact .inl ⟨obj, hvObj⟩
                  · have hNotVoid : tDecl ≠ .void := by
                      intro hV
                      unfold Fir.Wasm.checkedAbiKind Fir.Wasm.abiKind at hLVKCtor
                      rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type tDecl hTyDecl, hV] at hLVKCtor
                      simp [Fir.Wasm.impureTypeToAbiKind?, throw, throwThe, MonadExceptOf.throw,
                        Bind.bind, Except.bind] at hLVKCtor
                    have hStepEq : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                        ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ =
                        .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames,
                          { st.rt with heap := next.rt.heap }⟩ := by rw [hStep, nextEq]
                    have hM := evalLet_bound_matchesType hTyDecl ⟨hEr, hNotVoid⟩
                      hStepEq (.inr (.inl ⟨info, raw, hVal⟩))
                    exact letValueKind_of_matchesType hLVKCtor hTyDecl hNotVoid hEr hM
                have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
                    ValueMatchesKind k' v := by
                  intro k' hk'; rw [hFindY] at hk'; cases hk'
                  exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hValKResult
                have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                    (Spec.start mod entry input.args input.rt) (st.n + 1) =
                    .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames,
                      { st.rt with heap := next.rt.heap }⟩ := by
                  rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, nextEq]
                exact ⟨.next
                  { st with
                    n := st.n + 1, time := st.time + (raw.size + 2)
                    sc := Spec.boundScope st.sc d.fvarId v, body := tail
                    rt := { st.rt with heap := next.rt.heap }
                    am := am', store := replaceHeap st.store mem, ls := out
                    code := restCode, prog := last, curFlow := flowRest
                    bodySub := .letTail (hBody ▸ st.bodySub)
                    checkCode := ⟨g', hChkRest⟩, compiled := compiledRest, emitted := emittedRest
                    validated := hValRest, image := img', emptyStack := stackEq.trans st.emptyStack
                    kindSound := KindSound.bind st.kindSound hValKy
                    hygiene := by simpa [Spec.boundScope] using hTailHyg
                    labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv (hEnvExtD v)
                    stackRel := st.stackRel.mono openObs.customFrameMono ext
                    sourceAt := hAtNext
                    cachesRel := st.cachesRel.replaceHeap ext _
                    genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans persStep hP)
                    amExt := st.amExt.trans ext, heapRel := postHeap, ready := rfl
                    chargeKeep := fun hG b => keepCharge (traceBytes st.rt.trace) (st.chargeKeep hG b)
                    targetAt := later }
                  (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
              · refine ⟨.exhaustion failAt witness cut ?_ idxEq classified live stopped⟩
                intro hG hWithin hSmall
                have hNextAtOracle : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                    (Spec.start mod entry input.args input.rt) (st.n + 1) = .inr next := by
                  rw [Spec.atTime, hSrcAt]; exact hStep
                have hSmallBound := hSmall (st.n + 1) next hNextAtOracle
                have hTrSame : next.rt.trace = st.rt.trace := by
                  have hStepRun : ∃ m, Spec.evalLet mod (Spec.stickyRcPolicy .bits32)
                      ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc d tail = .ok m ∧ m = next := by
                    cases hE : Spec.evalLet mod (Spec.stickyRcPolicy .bits32)
                        ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc d tail with
                    | error e =>
                        unfold Spec.step Spec.advance at hStep
                        simp only [Spec.runCode, hE] at hStep
                        cases e <;> simp [Bind.bind, Except.bind] at hStep
                    | ok m =>
                        unfold Spec.step Spec.advance at hStep
                        simp only [Spec.runCode, hE, Bind.bind, Except.bind, pure, Except.pure,
                          Sum.inr.injEq] at hStep
                        exact ⟨m, rfl, hStep⟩
                  obtain ⟨m, hE, rfl⟩ := hStepRun
                  unfold Spec.evalLet at hE; rw [hVal] at hE
                  obtain ⟨_, _, hE⟩ := bind_success hE; obtain ⟨_, _, hE⟩ := bind_success hE
                  simp only [hRef, ↓reduceIte] at hE
                  obtain ⟨_, _, hE⟩ := bind_success hE; obtain ⟨_, _, hE⟩ := bind_success hE
                  unfold Spec.continueLet at hE; obtain ⟨_, _, hE⟩ := bind_success hE
                  simp only [pure, Except.pure, Except.ok.injEq] at hE
                  rw [← hE]
                rw [hTrSame] at hSmallBound
                exact noRoom (traceBytes st.rt.trace) (st.chargeKeep hG hWithin)
                  (by have : heapBase + (heapBytes next.rt.heap + traceBytes st.rt.trace) ≤ heapBase + floorBytes :=
                        Nat.add_le_add_left hSmallBound heapBase
                      have hW : heapBase + floorBytes ≤ wordModulus := by decide
                      omega)
      | oproj i x =>
          have hKept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void := by
            simpa only [Spec.RC.KeptProducer, hVal] using hProducer
          obtain ⟨hErDecl, hNotVoid⟩ := hKept tDecl hTyDecl
          obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv hComp
          have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
              Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
            apply progress_of_runCode_or_fault hSrcAt
            simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
            exact noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_need _) fun _ =>
              noFail_bind (noFail_ctorAt _ _) fun _ => noFail_bind (noFail_need _) fun _ =>
              noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _
          rcases hProg with ⟨next, hStep⟩ | hFault
          case inr => exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
          obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
          have hTargetAt := st.targetAt; rw [hProgEq, List.append_assoc] at hTargetAt
          have imported : ImportedCallObservationLaw art.adapted.wasmModule hosts.env :=
            resolvedImportedCallObservationLaw art.adaptedFromSource resolved
              (FirTalos.HostedRuntimeLaws.resolvedHostReturnLaw resolved)
          have law := targetTraceStepLaw (terminal := readReturn (readInstance art init))
            (classifyTrap := classifyHeapTrap (viewEvents id) (services.trap tgt)) imported
          have seg : ∃ advance : SegmentAdvance
              (target := localMachine (readReturn (readInstance art init)) (services.trap tgt) imported)
              (ReadAfter ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc d.fvarId tail st.am
                (fun _ => True) st.fn st.store st.ls (last ++ st.outer) (st.curLabels ++ st.restWasm))
              next st.time ⟨st.store, .running st.ls (first ++ (last ++ st.outer)), st.curLabels ++ st.restWasm⟩,
              advance.segment.last = st.time + 3 :=
            object_projection_segment hVal hKept rfl hStep head part trivial
              st.heapRel st.image art.adaptedFromSource resolved
              (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law
              (last ++ st.outer) (st.curLabels ++ st.restWasm) st.time
          obtain ⟨adv, len⟩ := seg
          have atEnd : atTime (returnMachine (readInstance art init) (services.trap tgt)
              art.adapted.wasmModule hosts.env) initial adv.segment.last =
              .inr (adv.segment.states adv.segment.last) := by
            let interval := RankedAdvance.ofSegment (target := localMachine
              (readReturn (readInstance art init)) (services.trap tgt) imported)
              (st := ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩) (rank := codeRank) adv
            have go : ∀ k, st.time ≤ k → k ≤ interval.last →
                atTime (returnMachine (readInstance art init) (services.trap tgt)
                  art.adapted.wasmModule hosts.env) initial k = .inr (interval.states k) := by
              intro k le; induction le with
              | refl => intro _; rw [interval.starts, hTargetAt]
              | @step j le ihK =>
                  intro endIdx; rw [atTime_succ, ihK (Nat.le_of_succ_le endIdx)]
                  exact interval.follows j le endIdx
            exact go interval.last interval.mono (Nat.le_refl _)
          obtain ⟨v, out, nextEq, pcEq, framesEq, stackEq, storeEq, ⟨updated⟩⟩ := adv.relatedAtEnd
          have rebuild : adv.segment.states adv.segment.last =
              ⟨st.store, .running out (last ++ st.outer), st.curLabels ++ st.restWasm⟩ := by
            cases hS : adv.segment.states adv.segment.last with
            | mk s c f =>
                rw [hS] at pcEq framesEq storeEq; dsimp only at pcEq framesEq storeEq
                subst c f; rw [storeEq.trans st.ready]
          rw [rebuild, len] at atEnd
          obtain ⟨kRes, hVCode⟩ := projection_compiled hVal head
          have hVal0 := st.validated; rw [hCodeEq, hVCode] at hVal0
          obtain ⟨kP, ky, flowRest, hKpEq, hFindY, hCompatY, hValRest, hBrSub⟩ :=
            checkInstructions_let_rest_kind_labels st.nodup
              (checkInstructions_unary_runtime_push_labels (op := .objectProj i kRes) (kRes := kRes)
                (p := .tobject) rfl) hVal0
          subst kP
          have hLVK : Fir.Wasm.checkedAbiKind d.type = .ok kRes := by
            unfold compileLetValue at head
            obtain ⟨k', hK', head⟩ := bind_success head
            rw [hVal] at head; obtain ⟨⟨_, _⟩, _, hEq⟩ := bind_success head
            simp only [pure, Except.pure, Except.ok.injEq] at hEq
            rw [hVCode] at hEq; cases hEq; simpa [Fir.Wasm.letValueKind, hVal] using hK'
          have hStepEq : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ =
              .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
            rw [hStep, nextEq]
          have hM := evalLet_bound_matchesType hTyDecl ⟨hErDecl, hNotVoid⟩ hStepEq
            (.inr (.inr (.object i x hVal hKept)))
          have hVM := letValueKind_of_matchesType hLVK hTyDecl hNotVoid hErDecl hM
          have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
              ValueMatchesKind k' v := by
            intro k' hk'; rw [hFindY] at hk'; cases hk'
            exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hVM
          have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (st.n + 1) =
              .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
            rw [Spec.atTime, hSrcAt]; dsimp only; exact hStepEq
          exact ⟨.next
            { st with
              n := st.n + 1, time := st.time + 3
              sc := Spec.boundScope st.sc d.fvarId v, body := tail
              ls := out, code := restCode, prog := last, curFlow := flowRest
              bodySub := .letTail (hBody ▸ st.bodySub)
              checkCode := ⟨g', hChkRest⟩, compiled := compiledRest, emitted := emittedRest
              validated := hValRest
              image := { updated with reads := fun _ get => updated.reads (.inr trivial) get }
              emptyStack := stackEq.trans st.emptyStack
              kindSound := KindSound.bind st.kindSound hValKy
              hygiene := by simpa [Spec.boundScope] using hTailHyg
              labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv (hEnvExtD v)
              sourceAt := hAtNext, targetAt := atEnd }
            (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
      | uproj i x =>
          have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
              Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
            apply progress_of_runCode_or_fault hSrcAt
            simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
            exact noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_need _) fun _ =>
              noFail_bind (noFail_ctorAt _ _) fun _ =>
              noFail_bind (noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _) fun _ =>
              noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_need _) fun _ =>
              noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _
          rcases hProg with ⟨next, hStep⟩ | hFault
          case inr => exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
          obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv hComp
          obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
          have hTargetAt := st.targetAt; rw [hProgEq, List.append_assoc] at hTargetAt
          have imported : ImportedCallObservationLaw art.adapted.wasmModule hosts.env :=
            resolvedImportedCallObservationLaw art.adaptedFromSource resolved
              (FirTalos.HostedRuntimeLaws.resolvedHostReturnLaw resolved)
          have law := targetTraceStepLaw (terminal := readReturn (readInstance art init))
            (classifyTrap := classifyHeapTrap (viewEvents id) (services.trap tgt)) imported
          have seg : ∃ advance : SegmentAdvance
              (target := localMachine (readReturn (readInstance art init)) (services.trap tgt) imported)
              (ReadAfter ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc d.fvarId tail st.am
                (fun _ => True) st.fn st.store st.ls (last ++ st.outer) (st.curLabels ++ st.restWasm))
              next st.time ⟨st.store, .running st.ls (first ++ (last ++ st.outer)), st.curLabels ++ st.restWasm⟩,
              advance.segment.last = st.time + 3 :=
            usize_projection_segment hVal rfl hStep head part trivial
              st.heapRel st.image art.adaptedFromSource resolved
              (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law
              (last ++ st.outer) (st.curLabels ++ st.restWasm) st.time
          obtain ⟨adv, len⟩ := seg
          have atEnd : atTime (returnMachine (readInstance art init) (services.trap tgt)
              art.adapted.wasmModule hosts.env) initial adv.segment.last =
              .inr (adv.segment.states adv.segment.last) := by
            let interval := RankedAdvance.ofSegment (target := localMachine
              (readReturn (readInstance art init)) (services.trap tgt) imported)
              (st := ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩) (rank := codeRank) adv
            have go : ∀ k, st.time ≤ k → k ≤ interval.last →
                atTime (returnMachine (readInstance art init) (services.trap tgt)
                  art.adapted.wasmModule hosts.env) initial k = .inr (interval.states k) := by
              intro k le; induction le with
              | refl => intro _; rw [interval.starts, hTargetAt]
              | @step j le ihK =>
                  intro endIdx; rw [atTime_succ, ihK (Nat.le_of_succ_le endIdx)]
                  exact interval.follows j le endIdx
            exact go interval.last interval.mono (Nat.le_refl _)
          obtain ⟨v, out, nextEq, pcEq, framesEq, stackEq, storeEq, ⟨updated⟩⟩ := adv.relatedAtEnd
          have rebuild : adv.segment.states adv.segment.last =
              ⟨st.store, .running out (last ++ st.outer), st.curLabels ++ st.restWasm⟩ := by
            cases hS : adv.segment.states adv.segment.last with
            | mk s c f =>
                rw [hS] at pcEq framesEq storeEq; dsimp only at pcEq framesEq storeEq
                subst c f; rw [storeEq.trans st.ready]
          rw [rebuild, len] at atEnd
          have hVal0 := st.validated; rw [hCodeEq, usize_compiled hVal head] at hVal0
          obtain ⟨kP, ky, flowRest, rfl, hFindY, hCompatY, hValRest, hBrSub⟩ :=
            checkInstructions_let_rest_kind_labels st.nodup
              (checkInstructions_unary_runtime_push_labels (op := .usizeProj i) (kRes := .usize)
                (p := .tobject) rfl) hVal0
          have hIsUSize : tDecl = .scalar .usize := by
            unfold compileLetValue Fir.Wasm.letValueKind Fir.Wasm.checkedAbiKind Fir.Wasm.abiKind at head
            rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type tDecl hTyDecl] at head
            cases hA : Fir.Wasm.impureTypeToAbiKind? tDecl with
            | none => simp [hA, hVal, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at head
            | some k' =>
                simp only [hA, hVal, Bind.bind, Except.bind, pure, Except.pure] at head
                obtain ⟨⟨_, _⟩, _, head⟩ := bind_success head
                split at head
                · rename_i hEqU; have hKU : k' = .usize := beq_iff_eq.mp hEqU; subst k'
                  cases tDecl with
                  | scalar s => cases s <;> simp [Fir.Wasm.impureTypeToAbiKind?] at hA; rfl
                  | _ => simp [Fir.Wasm.impureTypeToAbiKind?] at hA
                · simp [throw, throwThe, MonadExceptOf.throw] at head
          subst hIsUSize
          have hStepEq : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ =
              .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
            rw [hStep, nextEq]
          have hM := evalLet_bound_matchesType hTyDecl ⟨by decide, by decide⟩ hStepEq
            (.inr (.inr (.usize i x hVal)))
          have hVM : ValueMatchesKind .usize v := valueMatchesKind_of_matchesType rfl hM
          have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
              ValueMatchesKind k' v := by
            intro k' hk'; rw [hFindY] at hk'; cases hk'
            exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hVM
          have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (st.n + 1) =
              .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
            rw [Spec.atTime, hSrcAt]; dsimp only; exact hStepEq
          exact ⟨.next
            { st with
              n := st.n + 1, time := st.time + 3
              sc := Spec.boundScope st.sc d.fvarId v, body := tail
              ls := out, code := restCode, prog := last, curFlow := flowRest
              bodySub := .letTail (hBody ▸ st.bodySub)
              checkCode := ⟨g', hChkRest⟩, compiled := compiledRest, emitted := emittedRest
              validated := hValRest
              image := { updated with reads := fun _ get => updated.reads (.inr trivial) get }
              emptyStack := stackEq.trans st.emptyStack
              kindSound := KindSound.bind st.kindSound hValKy
              hygiene := by simpa [Spec.boundScope] using hTailHyg
              labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv (hEnvExtD v)
              sourceAt := hAtNext, targetAt := atEnd }
            (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
      | sproj i off x =>
          have hScalarTy : ∃ sTy, tDecl = .scalar sTy := by
            unfold Spec.Check.letDecl at hLetChk; rw [hVal] at hLetChk
            obtain ⟨_, _, hLetChk⟩ := validator_bind_ok hLetChk
            unfold Spec.Check.requireThat at hLetChk
            split at hLetChk
            · rename_i hCond
              have hSc := (Bool.and_eq_true _ _ |>.mp hCond).1
              cases tDecl with
              | scalar sTy => exact ⟨sTy, rfl⟩
              | _ => cases hSc
            · cases hLetChk
          obtain ⟨sTy, rfl⟩ := hScalarTy
          have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
              Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
            apply progress_of_runCode_or_fault hSrcAt
            simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
            refine noFail_bind (noFail_need _) fun t => ?_
            cases t with
            | scalar _ =>
                exact noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_ctorAt _ _) fun _ =>
                  noFail_bind (noFail_scalarRead _ _ _ _) fun _ => noFail_bind (noFail_pure _) fun _ =>
                  noFail_continueLet _ _ _ _ _ _
            | _ => intro _ h; cases h
          rcases hProg with ⟨next, hStep⟩ | hFault
          case inr => exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
          obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv hComp
          obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
          have hTargetAt := st.targetAt; rw [hProgEq, List.append_assoc] at hTargetAt
          have imported : ImportedCallObservationLaw art.adapted.wasmModule hosts.env :=
            resolvedImportedCallObservationLaw art.adaptedFromSource resolved
              (FirTalos.HostedRuntimeLaws.resolvedHostReturnLaw resolved)
          have law := targetTraceStepLaw (terminal := readReturn (readInstance art init))
            (classifyTrap := classifyHeapTrap (viewEvents id) (services.trap tgt)) imported
          have seg : ∃ advance : SegmentAdvance
              (target := localMachine (readReturn (readInstance art init)) (services.trap tgt) imported)
              (ReadAfter ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc d.fvarId tail st.am
                (fun _ => True) st.fn st.store st.ls (last ++ st.outer) (st.curLabels ++ st.restWasm))
              next st.time ⟨st.store, .running st.ls (first ++ (last ++ st.outer)), st.curLabels ++ st.restWasm⟩,
              advance.segment.last = st.time + 3 :=
            scalar_projection_segment hVal rfl hStep head part trivial
              st.heapRel st.image art.adaptedFromSource resolved
              (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law
              (last ++ st.outer) (st.curLabels ++ st.restWasm) st.time
          obtain ⟨adv, len⟩ := seg
          have atEnd : atTime (returnMachine (readInstance art init) (services.trap tgt)
              art.adapted.wasmModule hosts.env) initial adv.segment.last =
              .inr (adv.segment.states adv.segment.last) := by
            let interval := RankedAdvance.ofSegment (target := localMachine
              (readReturn (readInstance art init)) (services.trap tgt) imported)
              (st := ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩) (rank := codeRank) adv
            have go : ∀ k, st.time ≤ k → k ≤ interval.last →
                atTime (returnMachine (readInstance art init) (services.trap tgt)
                  art.adapted.wasmModule hosts.env) initial k = .inr (interval.states k) := by
              intro k le; induction le with
              | refl => intro _; rw [interval.starts, hTargetAt]
              | @step j le ihK =>
                  intro endIdx; rw [atTime_succ, ihK (Nat.le_of_succ_le endIdx)]
                  exact interval.follows j le endIdx
            exact go interval.last interval.mono (Nat.le_refl _)
          obtain ⟨v, out, nextEq, pcEq, framesEq, stackEq, storeEq, ⟨updated⟩⟩ := adv.relatedAtEnd
          have rebuild : adv.segment.states adv.segment.last =
              ⟨st.store, .running out (last ++ st.outer), st.curLabels ++ st.restWasm⟩ := by
            cases hS : adv.segment.states adv.segment.last with
            | mk s c f =>
                rw [hS] at pcEq framesEq storeEq; dsimp only at pcEq framesEq storeEq
                subst c f; rw [storeEq.trans st.ready]
          rw [rebuild, len] at atEnd
          have hVal0 := st.validated; rw [hCodeEq, scalar_compiled hVal hTyDecl head] at hVal0
          obtain ⟨kP, ky, flowRest, rfl, hFindY, hCompatY, hValRest, hBrSub⟩ :=
            checkInstructions_let_rest_kind_labels st.nodup
              (checkInstructions_unary_runtime_push_labels
                (op := .scalarProj i off (scalarKind sTy).abiKind)
                (kRes := (scalarKind sTy).abiKind) (p := .tobject) rfl) hVal0
          have hStepEq : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ =
              .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
            rw [hStep, nextEq]
          have hM := evalLet_bound_matchesType hTyDecl ⟨(by intro h; cases h), (by intro h; cases h)⟩ hStepEq
            (.inr (.inr (.scalar i off x hVal ⟨sTy, hTyDecl⟩)))
          have hAbiSc : Fir.Wasm.impureTypeToAbiKind? (.scalar sTy) = some (scalarKind sTy).abiKind := by
            cases sTy <;> rfl
          have hVM := valueMatchesKind_of_matchesType hAbiSc hM
          have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
              ValueMatchesKind k' v := by
            intro k' hk'; rw [hFindY] at hk'; cases hk'
            exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hVM
          have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (st.n + 1) =
              .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
            rw [Spec.atTime, hSrcAt]; dsimp only; exact hStepEq
          exact ⟨.next
            { st with
              n := st.n + 1, time := st.time + 3
              sc := Spec.boundScope st.sc d.fvarId v, body := tail
              ls := out, code := restCode, prog := last, curFlow := flowRest
              bodySub := .letTail (hBody ▸ st.bodySub)
              checkCode := ⟨g', hChkRest⟩, compiled := compiledRest, emitted := emittedRest
              validated := hValRest
              image := { updated with reads := fun _ get => updated.reads (.inr trivial) get }
              emptyStack := stackEq.trans st.emptyStack
              kindSound := KindSound.bind st.kindSound hValKy
              hygiene := by simpa [Spec.boundScope] using hTailHyg
              labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv (hEnvExtD v)
              sourceAt := hAtNext, targetAt := atEnd }
            (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
      | unbox x =>
          have hScalarTy : ∃ sTy, tDecl = .scalar sTy := by
            unfold Spec.Check.letDecl at hLetChk; rw [hVal] at hLetChk
            obtain ⟨_, _, hLetChk⟩ := validator_bind_ok hLetChk
            unfold Spec.Check.requireThat at hLetChk
            split at hLetChk
            · rename_i hCond
              have hSc := (Bool.and_eq_true _ _ |>.mp hCond).2
              cases tDecl with
              | scalar sTy => exact ⟨sTy, rfl⟩
              | _ => cases hSc
            · cases hLetChk
          obtain ⟨sTy, rfl⟩ := hScalarTy
          have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
              Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
            apply progress_of_runCode_or_fault hSrcAt
            simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
            refine noFail_bind (noFail_need _) fun t => ?_
            cases t with
            | scalar _ =>
                exact noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_unbox _ _ _) fun _ =>
                  noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _
            | _ => intro _ h; cases h
          rcases hProg with ⟨next, hStep⟩ | hFault
          case inr => exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
          obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv hComp
          obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
          have hTargetAt := st.targetAt; rw [hProgEq, List.append_assoc] at hTargetAt
          have imported : ImportedCallObservationLaw art.adapted.wasmModule hosts.env :=
            resolvedImportedCallObservationLaw art.adaptedFromSource resolved
              (FirTalos.HostedRuntimeLaws.resolvedHostReturnLaw resolved)
          have law := targetTraceStepLaw (terminal := readReturn (readInstance art init))
            (classifyTrap := classifyHeapTrap (viewEvents id) (services.trap tgt)) imported
          have seg : ∃ advance : SegmentAdvance
              (target := localMachine (readReturn (readInstance art init)) (services.trap tgt) imported)
              (ReadAfter ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc d.fvarId tail st.am
                (fun _ => True) st.fn st.store st.ls (last ++ st.outer) (st.curLabels ++ st.restWasm))
              next st.time ⟨st.store, .running st.ls (first ++ (last ++ st.outer)), st.curLabels ++ st.restWasm⟩,
              advance.segment.last = st.time + 3 :=
            unbox_segment hVal rfl hStep head part trivial
              st.heapRel st.image art.adaptedFromSource resolved
              (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law
              (last ++ st.outer) (st.curLabels ++ st.restWasm) st.time
          obtain ⟨adv, len⟩ := seg
          have atEnd : atTime (returnMachine (readInstance art init) (services.trap tgt)
              art.adapted.wasmModule hosts.env) initial adv.segment.last =
              .inr (adv.segment.states adv.segment.last) := by
            let interval := RankedAdvance.ofSegment (target := localMachine
              (readReturn (readInstance art init)) (services.trap tgt) imported)
              (st := ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩) (rank := codeRank) adv
            have go : ∀ k, st.time ≤ k → k ≤ interval.last →
                atTime (returnMachine (readInstance art init) (services.trap tgt)
                  art.adapted.wasmModule hosts.env) initial k = .inr (interval.states k) := by
              intro k le; induction le with
              | refl => intro _; rw [interval.starts, hTargetAt]
              | @step j le ihK =>
                  intro endIdx; rw [atTime_succ, ihK (Nat.le_of_succ_le endIdx)]
                  exact interval.follows j le endIdx
            exact go interval.last interval.mono (Nat.le_refl _)
          obtain ⟨v, out, nextEq, pcEq, framesEq, stackEq, storeEq, ⟨updated⟩⟩ := adv.relatedAtEnd
          have rebuild : adv.segment.states adv.segment.last =
              ⟨st.store, .running out (last ++ st.outer), st.curLabels ++ st.restWasm⟩ := by
            cases hS : adv.segment.states adv.segment.last with
            | mk s c f =>
                rw [hS] at pcEq framesEq storeEq; dsimp only at pcEq framesEq storeEq
                subst c f; rw [storeEq.trans st.ready]
          rw [rebuild, len] at atEnd
          have hVal0 := st.validated; rw [hCodeEq, unbox_compiled hVal hTyDecl head] at hVal0
          obtain ⟨kP, ky, flowRest, rfl, hFindY, hCompatY, hValRest, hBrSub⟩ :=
            checkInstructions_let_rest_kind_labels st.nodup
              (checkInstructions_unary_runtime_push_labels
                (op := .unbox (scalarKind sTy).abiKind)
                (kRes := (scalarKind sTy).abiKind) (p := .tobject) rfl) hVal0
          have hStepEq : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ =
              .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
            rw [hStep, nextEq]
          have hM := evalLet_bound_matchesType hTyDecl ⟨(by intro h; cases h), (by intro h; cases h)⟩ hStepEq
            (.inr (.inr (.unbox x hVal ⟨sTy, hTyDecl⟩)))
          have hAbiSc : Fir.Wasm.impureTypeToAbiKind? (.scalar sTy) = some (scalarKind sTy).abiKind := by
            cases sTy <;> rfl
          have hVM := valueMatchesKind_of_matchesType hAbiSc hM
          have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
              ValueMatchesKind k' v := by
            intro k' hk'; rw [hFindY] at hk'; cases hk'
            exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hVM
          have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (st.n + 1) =
              .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
            rw [Spec.atTime, hSrcAt]; dsimp only; exact hStepEq
          exact ⟨.next
            { st with
              n := st.n + 1, time := st.time + 3
              sc := Spec.boundScope st.sc d.fvarId v, body := tail
              ls := out, code := restCode, prog := last, curFlow := flowRest
              bodySub := .letTail (hBody ▸ st.bodySub)
              checkCode := ⟨g', hChkRest⟩, compiled := compiledRest, emitted := emittedRest
              validated := hValRest
              image := { updated with reads := fun _ get => updated.reads (.inr trivial) get }
              emptyStack := stackEq.trans st.emptyStack
              kindSound := KindSound.bind st.kindSound hValKy
              hygiene := by simpa [Spec.boundScope] using hTailHyg
              labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv (hEnvExtD v)
              sourceAt := hAtNext, targetAt := atEnd }
            (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
      | isShared x =>
          have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
              Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
            apply progress_of_runCode_or_fault hSrcAt
            simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
            exact noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_need _) fun _ =>
              noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_live _ _) fun _ =>
              noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _
          rcases hProg with ⟨next, hStep⟩ | hFault
          case inr => exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
          obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv hComp
          obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
          have hTargetAt := st.targetAt; rw [hProgEq, List.append_assoc] at hTargetAt
          have imported : ImportedCallObservationLaw art.adapted.wasmModule hosts.env :=
            resolvedImportedCallObservationLaw art.adaptedFromSource resolved
              (FirTalos.HostedRuntimeLaws.resolvedHostReturnLaw resolved)
          have law := targetTraceStepLaw (terminal := readReturn (readInstance art init))
            (classifyTrap := classifyHeapTrap (viewEvents id) (services.trap tgt)) imported
          have seg : ∃ advance : SegmentAdvance
              (target := localMachine (readReturn (readInstance art init)) (services.trap tgt) imported)
              (ReadAfter ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc d.fvarId tail st.am
                (fun _ => True) st.fn st.store st.ls (last ++ st.outer) (st.curLabels ++ st.restWasm))
              next st.time ⟨st.store, .running st.ls (first ++ (last ++ st.outer)), st.curLabels ++ st.restWasm⟩,
              advance.segment.last = st.time + 3 :=
            isShared_segment hVal rfl hStep head part trivial
              st.heapRel st.image art.adaptedFromSource resolved
              (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) law
              (last ++ st.outer) (st.curLabels ++ st.restWasm) st.time
          obtain ⟨adv, len⟩ := seg
          have atEnd : atTime (returnMachine (readInstance art init) (services.trap tgt)
              art.adapted.wasmModule hosts.env) initial adv.segment.last =
              .inr (adv.segment.states adv.segment.last) := by
            let interval := RankedAdvance.ofSegment (target := localMachine
              (readReturn (readInstance art init)) (services.trap tgt) imported)
              (st := ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩) (rank := codeRank) adv
            have go : ∀ k, st.time ≤ k → k ≤ interval.last →
                atTime (returnMachine (readInstance art init) (services.trap tgt)
                  art.adapted.wasmModule hosts.env) initial k = .inr (interval.states k) := by
              intro k le; induction le with
              | refl => intro _; rw [interval.starts, hTargetAt]
              | @step j le ihK =>
                  intro endIdx; rw [atTime_succ, ihK (Nat.le_of_succ_le endIdx)]
                  exact interval.follows j le endIdx
            exact go interval.last interval.mono (Nat.le_refl _)
          obtain ⟨v, out, nextEq, pcEq, framesEq, stackEq, storeEq, ⟨updated⟩⟩ := adv.relatedAtEnd
          have rebuild : adv.segment.states adv.segment.last =
              ⟨st.store, .running out (last ++ st.outer), st.curLabels ++ st.restWasm⟩ := by
            cases hS : adv.segment.states adv.segment.last with
            | mk s c f =>
                rw [hS] at pcEq framesEq storeEq; dsimp only at pcEq framesEq storeEq
                subst c f; rw [storeEq.trans st.ready]
          rw [rebuild, len] at atEnd
          have hVal0 := st.validated; rw [hCodeEq, shared_compiled hVal head] at hVal0
          obtain ⟨kP, ky, flowRest, rfl, hFindY, hCompatY, hValRest, hBrSub⟩ :=
            checkInstructions_let_rest_kind_labels st.nodup
              (checkInstructions_unary_runtime_push_labels (op := .isShared) (kRes := .uint8)
                (p := .tobject) rfl) hVal0
          have hIsU8 : tDecl = .scalar .uint8 := by
            unfold compileLetValue Fir.Wasm.letValueKind Fir.Wasm.checkedAbiKind Fir.Wasm.abiKind at head
            rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type tDecl hTyDecl] at head
            cases hA : Fir.Wasm.impureTypeToAbiKind? tDecl with
            | none => simp [hA, hVal, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at head
            | some k' =>
                simp only [hA, hVal, Bind.bind, Except.bind, pure, Except.pure] at head
                obtain ⟨⟨_, _⟩, _, head⟩ := bind_success head
                split at head
                · rename_i hEq8; have hK8 : k' = .uint8 := beq_iff_eq.mp hEq8; subst k'
                  cases tDecl with
                  | scalar s => cases s <;> simp [Fir.Wasm.impureTypeToAbiKind?] at hA; rfl
                  | _ => simp [Fir.Wasm.impureTypeToAbiKind?] at hA
                · simp [throw, throwThe, MonadExceptOf.throw] at head
          subst hIsU8
          have hStepEq : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ =
              .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
            rw [hStep, nextEq]
          have hM := evalLet_bound_matchesType hTyDecl ⟨by decide, by decide⟩ hStepEq
            (.inr (.inr (.shared x hVal)))
          have hVM : ValueMatchesKind .uint8 v := valueMatchesKind_of_matchesType rfl hM
          have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
              ValueMatchesKind k' v := by
            intro k' hk'; rw [hFindY] at hk'; cases hk'
            exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hVM
          have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (st.n + 1) =
              .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
            rw [Spec.atTime, hSrcAt]; dsimp only; exact hStepEq
          exact ⟨.next
            { st with
              n := st.n + 1, time := st.time + 3
              sc := Spec.boundScope st.sc d.fvarId v, body := tail
              ls := out, code := restCode, prog := last, curFlow := flowRest
              bodySub := .letTail (hBody ▸ st.bodySub)
              checkCode := ⟨g', hChkRest⟩, compiled := compiledRest, emitted := emittedRest
              validated := hValRest
              image := { updated with reads := fun _ get => updated.reads (.inr trivial) get }
              emptyStack := stackEq.trans st.emptyStack
              kindSound := KindSound.bind st.kindSound hValKy
              hygiene := by simpa [Spec.boundScope] using hTailHyg
              labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv (hEnvExtD v)
              sourceAt := hAtNext, targetAt := atEnd }
            (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
      | box type x =>
          have hKept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void := by
            simpa only [Spec.RC.KeptProducer, hVal] using hProducer
          obtain ⟨hErDecl, hNotVoid⟩ := hKept tDecl hTyDecl
          obtain ⟨valueCode, restCode, head, compiledRest, hCodeEq⟩ := compileCode_let_inv hComp
          have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
              Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
            apply progress_of_runCode_or_fault hSrcAt
            simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
            refine noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_need _) fun op => ?_
            cases op with
            | scalar sv =>
                refine noFail_bind (noFail_ensure _ _) fun _ => ?_
                by_cases tag : sv.type.boxIsTagged .bits32
                · simp only [tag, ↓reduceIte]
                  exact noFail_bind (noFail_tag _) fun _ =>
                    noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _
                · simp only [tag, Bool.false_eq_true, ↓reduceIte]
                  exact noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _
            | _ => intro _ h; cases h
          rcases hProg with ⟨next, hStep⟩ | hFault
          case inr => exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl⟩
          obtain ⟨first, last, part, emittedRest, hProgEq⟩ := split_program (hCodeEq ▸ st.emitted)
          have hTargetAt := st.targetAt; rw [hProgEq, List.append_assoc] at hTargetAt
          rcases box_step_exec_frames hVal hTyDecl ⟨hErDecl, hNotVoid⟩ hStep head part st.image
            art.adaptedFromSource resolved st.heapRel hTargetAt with
            ⟨v, out, mem, am', nextEq, ⟨obj, hvObj⟩, hVMatch, persStep, ext, postHeap, keepCharge, ⟨img'⟩, stackEq, later⟩ |
            ⟨failAt, witness, cut, noRoom, idxEq, classified, live, stopped⟩
          · obtain ⟨sk, rk, _, _, _, hBoxCode⟩ := compiled_box hVal head
            have hVal0 := st.validated; rw [hCodeEq, hBoxCode] at hVal0
            obtain ⟨kP, ky, flowRest, hKpEq, hFindY, hCompatY, hValRest, hBrSub⟩ :=
              checkInstructions_let_rest_kind_labels st.nodup
                (checkInstructions_unary_runtime_push_labels (op := .box sk rk) (kRes := rk)
                  (p := sk) rfl) hVal0
            subst kP
            have hValRK : ValueMatchesKind rk v := by
              have hObjVal : (∃ o, v = .object o) ∨ v = .erased := .inl ⟨obj, hvObj⟩
              have hTObj : tDecl = .object ∨ tDecl = .tagged ∨ tDecl = .tobject := by
                rw [hvObj] at hVMatch
                cases tDecl with
                | object => exact .inl rfl
                | tagged => exact .inr (.inl rfl)
                | tobject => exact .inr (.inr rfl)
                | erased => exact False.elim (hErDecl rfl)
                | void => exact False.elim (hNotVoid rfl)
                | scalar s => cases obj <;> cases s <;> cases hVMatch
              have hLVKBox : Fir.Wasm.letValueKind d = .ok rk := by
                unfold compileLetValue at head
                obtain ⟨k', hK', head⟩ := bind_success head; rw [hVal] at head
                obtain ⟨⟨_, _⟩, _, head⟩ := bind_success head
                obtain ⟨_, _, head⟩ := bind_success head
                split at head
                · simp [throw, throwThe, MonadExceptOf.throw] at head
                · simp only [pure, Except.pure, Except.ok.injEq] at head
                  rw [hBoxCode] at head; cases head; exact hK'
              have hRkObj : rk = .object ∨ rk = .tagged ∨ rk = .tobject := by
                have hBoxObj : ∀ (t : Expr) (k : AbiKind),
                    (k = .object ∨ k = .tagged ∨ k = .tobject) →
                    Fir.Wasm.boxResultKind t k = .object ∨
                    Fir.Wasm.boxResultKind t k = .tagged ∨
                    Fir.Wasm.boxResultKind t k = .tobject := by
                  intro t k hk
                  unfold Fir.Wasm.boxResultKind
                  split
                  · exact .inr (.inl rfl)
                  · exact .inl rfl
                  · exact .inl rfl
                  · exact hk
                  · exact hk
                  · exact hk
                  · exact hk
                  · split
                    · exact .inr (.inl rfl)
                    · split
                      · exact .inl rfl
                      · exact hk
                unfold Fir.Wasm.letValueKind Fir.Wasm.checkedAbiKind Fir.Wasm.abiKind at hLVKBox
                rw [hVal, Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type tDecl hTyDecl] at hLVKBox
                rcases hTObj with rfl | rfl | rfl <;>
                  (simp [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Except.bind, pure, Except.pure] at hLVKBox;
                   rw [← hLVKBox]; exact hBoxObj _ _ (by simp))
              rcases hRkObj with rfl | rfl | rfl <;> exact hObjVal
            have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
                ValueMatchesKind k' v := by
              intro k' hk'; rw [hFindY] at hk'; cases hk'
              exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hValRK
            have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) =
                .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames,
                  { st.rt with heap := next.rt.heap }⟩ := by
              rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, nextEq]
            exact ⟨.next
              { st with
                n := st.n + 1, time := st.time + 3
                sc := Spec.boundScope st.sc d.fvarId v, body := tail
                rt := { st.rt with heap := next.rt.heap }
                am := am', store := replaceHeap st.store mem, ls := out
                code := restCode, prog := last, curFlow := flowRest
                bodySub := .letTail (hBody ▸ st.bodySub)
                checkCode := ⟨g', hChkRest⟩, compiled := compiledRest, emitted := emittedRest
                validated := hValRest, image := img', emptyStack := stackEq.trans st.emptyStack
                kindSound := KindSound.bind st.kindSound hValKy
                hygiene := by simpa [Spec.boundScope] using hTailHyg
                labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv (hEnvExtD v)
                stackRel := st.stackRel.mono openObs.customFrameMono ext
                sourceAt := hAtNext
                cachesRel := st.cachesRel.replaceHeap ext _
                genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans persStep hP)
                amExt := st.amExt.trans ext, heapRel := postHeap, ready := rfl
                chargeKeep := fun hG b => keepCharge (traceBytes st.rt.trace) (st.chargeKeep hG b)
                targetAt := later }
              (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
          · refine ⟨.exhaustion failAt witness cut ?_ idxEq classified live stopped⟩
            intro hG hWithin hSmall
            have hNextAtOracle : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 1) = .inr next := by
              rw [Spec.atTime, hSrcAt]; exact hStep
            have hSmallBound := hSmall (st.n + 1) next hNextAtOracle
            have hTrSame : next.rt.trace = st.rt.trace := by
              obtain ⟨_, _, _, _, _, _, hNextEq⟩ :=
                source_box_step_general rfl hVal hTyDecl ⟨hErDecl, hNotVoid⟩ hStep
              rw [hNextEq.2]
            rw [hTrSame] at hSmallBound
            exact noRoom (traceBytes st.rt.trace) (st.chargeKeep hG hWithin)
              (by have : heapBase + (heapBytes next.rt.heap + traceBytes st.rt.trace) ≤ heapBase + floorBytes :=
                    Nat.add_le_add_left hSmallBound heapBase
                  have hW : heapBase + floorBytes ≤ wordModulus := by decide
                  omega)
      | pap _ _ | fvar _ _ =>
          simp [Spec.RC.KeptProducer, hVal] at hProducer
      | fap callee args =>
          cases hEmptyArgs : args.isEmpty with
          | true =>
              have hNil : args = #[] := Array.eq_empty_of_size_eq_zero (by simpa [Array.isEmpty] using hEmptyArgs)
              subst hNil
              cases hit : st.rt.globals.lookup callee with
              | none => exact openObs.cachedCall st d callee tail hBody hVal hit
              | some v =>
                obtain ⟨calleeDecl, kind, slot, evalId, setId, dest, rest, last, restFlow,
                    found, nullary, result, index, evalCall, setCall, localLookup,
                    ⟨destKind, findKind, compatible⟩, restCompiled, restEmitted,
                    shape, tailValid, branches⟩ :=
                  cachedCall_validated_continuation (ctx := st.ctx) (mod := mod)
                    rfl hVal hComp st.emitted st.nodup st.validated
                obtain ⟨selected, notGround⟩ :=
                  st.cacheLayout callee calleeDecl kind slot found result index
                simp only [Spec.RC.KeptProducer, hVal] at hProducer
                obtain ⟨⟨_, _, _, _, cls⟩, kept⟩ := hProducer.2 trivial
                have hLazy := (cls.resolve_left notGround).1
                have member : calleeDecl ∈ mod.program.decls := by
                  simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
                obtain ⟨calleeTy, _, repr, _, _⟩ :=
                  (Spec.checkModule_sound hCheckedMod).typed.declarations calleeDecl member
                have call : NullaryCallFacts mod callee d calleeDecl tDecl calleeTy :=
                  ⟨hVal, hTyDecl, found,
                    Array.eq_empty_of_size_eq_zero (by simpa [Array.isEmpty] using nullary), repr⟩
                have returned := call.hit_return hSrcAt (.inl hLazy) hit
                rcases return_frame_progress_or_fault (input := input) returned (kept tDecl hTyDecl)
                  with ⟨_, resumed⟩ | fault
                case inr => exact ⟨.sourceFault (st.n + 3) st.rt.trace fault rfl⟩
                obtain ⟨matched, locals, later, empty, ⟨image⟩⟩ :=
                  st.cachesRel.loadLocal (rt := st.rt) selected hit evalCall setCall st.image
                    st.emptyStack localLookup shape st.targetAt
                have kindBound : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList)
                    d.fvarId = some k' → ValueMatchesKind k' v := by
                  intro k' hk'
                  rw [findKind] at hk'
                  cases hk'
                  exact (valueMatchesKind_of_leanCompatible_iff compatible).mp matched
                have reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                    (Spec.start mod entry input.args input.rt) (st.n + 3) =
                    .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, st.rt⟩ := by
                  rw [show st.n + 3 = (st.n + 2) + 1 by rfl, Spec.atTime, returned]
                  exact resumed oracle
                exact ⟨.next
                  { st with
                    n := st.n + 3, time := st.time + 5
                    sc := Spec.boundScope st.sc d.fvarId v, body := tail
                    ls := locals, code := rest, prog := last, curFlow := restFlow
                    bodySub := .letTail (hBody ▸ st.bodySub)
                    checkCode := ⟨g', hChkRest⟩, compiled := restCompiled, emitted := restEmitted
                    validated := tailValid, image := image, emptyStack := empty
                    kindSound := KindSound.bind st.kindSound kindBound
                    hygiene := by simpa [Spec.boundScope] using hTailHyg
                    labelStack := (st.labelStack.weakenFlow branches).extendEnv (hEnvExtD v)
                    sourceAt := reached, targetAt := later }
                  (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
          | false =>
              -- Look up callee in `mod.program`
              cases hFind : mod.program.findDecl? callee with
              | none =>
                  -- Unknown `fap` immediately goes wrong on `Spec.step` → `.sourceFault`
                  have hProgF : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                      ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
                      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                        (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
                    apply progress_of_runCode_or_fault hSrcAt
                    simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
                    exact noFail_bind (noFail_need _) fun _ =>
                      noFail_bind (noFail_arrayMapM (noFail_scopeArg st.sc) args) fun _ =>
                        noFail_pure _
                  rcases hProgF with ⟨next, hStepF⟩ | hFaultF
                  · have hWrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                        (Spec.start mod entry input.args input.rt) (st.n + 2) =
                        .inl (.goesWrong st.rt.trace) := by
                      have hRunF : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
                          ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc (.let d tail) = .ok next := by
                        unfold Spec.step Spec.advance at hStepF; dsimp only at hStepF
                        cases hR : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
                            ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ st.sc (.let d tail) with
                        | error e => rw [hR] at hStepF; cases e <;> simp [bind, Except.bind] at hStepF
                        | ok m => rw [hR] at hStepF; simp [bind, Except.bind, pure, Except.pure] at hStepF; subst m; rfl
                      simp only [Spec.runCode, Spec.evalLet, hVal] at hRunF
                      obtain ⟨w, _, hRunF⟩ := bind_success hRunF
                      obtain ⟨rvs, _, hRunF⟩ := bind_success hRunF
                      simp only [pure, Except.pure, Except.ok.injEq] at hRunF
                      subst next
                      have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                          (Spec.start mod entry input.args input.rt) (st.n + 1) =
                          .inr ⟨.call callee rvs, .bind st.sc d.fvarId w tail :: st.sFrames, st.rt⟩ := by
                        rw [Spec.atTime, hSrcAt]; exact hStepF
                      rw [Spec.atTime, hAt1]
                      simp [Spec.step, Spec.advance, Spec.invoke, hFind, Spec.need,
                        Bind.bind, Except.bind]
                    exact ⟨.sourceFault (st.n + 2) st.rt.trace hWrong rfl⟩
                  · exact ⟨.sourceFault (st.n + 1) st.rt.trace hFaultF rfl⟩
              | some calleeDecl =>
                  cases hCalleeVal : calleeDecl.value with
                  | extern attr =>
                      exact openObs.externalCall st d callee args tail calleeDecl attr
                        hBody hVal hEmptyArgs hFind hCalleeVal
                  | code calleeBody =>
                      have hCalleeMem : calleeDecl ∈ mod.program.decls := by
                        simpa [Program.findDecl?] using Array.mem_of_find?_eq_some hFind
                      have hCalleeName : calleeDecl.name = callee := by
                        have hP := Array.find?_some hFind; simpa using hP
                      -- Check if this is a directly-callable regular internal `.fap`!
                      cases hEntry? : openObs.internalFunc? calleeDecl calleeBody hCalleeMem hCalleeVal with
                      | none =>
                          exact openObs.internalCallFallback st d callee args tail calleeDecl calleeBody
                            hCalleeMem hCalleeVal hBody hVal hEmptyArgs hFind (.inl hEntry?)
                      | some hEntry =>
                          by_cases hReg : (mod.metaOf callee).initClass = .regular
                          · by_cases hLetKept : tDecl ≠ .erased ∧ tDecl ≠ .void
                            · suffices hErArgs : ∀ (i : Nat) p a,
                                calleeDecl.params[i]? = some p → args[i]? = some a →
                                ImpureType.ofExpr? p.type = some .erased → st.sc.arg a = .ok .erased by
                                rcases directCall_progress_or_fault hSrcAt hVal hFind hReg hCalleeVal with
                                  ⟨letTy, rawVals, calleeTy, calleeEnv, hLetTy, hRaw, hCalleeTy, hBind⟩ | ⟨faultN, hFaultDC⟩
                                case inr => exact ⟨.sourceFault faultN st.rt.trace hFaultDC rfl⟩
                                have hSameLet : letTy = tDecl := Option.some.inj (hLetTy.symm.trans hTyDecl)
                                subst letTy
                                by_cases hCTyKept : calleeTy ≠ .erased ∧ calleeTy ≠ .void
                                · have hUniqueCallee := checkedModule_declarationParams_nodup hCheckedMod hFind
                                  obtain ⟨argCode, restCode, argKinds, restProg, yIdx, calleeLs, callerLsAtCall,
                                    hArgsComp, hRestComp, hCodeEq, hRestEmit, hYSlot, ⟨hCallerAtCallImg⟩,
                                    ⟨hCalleeImg⟩, hCalleeEmpty, hCalleeKS, hSrcSteps, hAfterCall⟩ :=
                                    directCall_enter_general rfl hEntry hVal hEmptyArgs hFind hCalleeName
                                      hReg hCalleeVal hCalleeTy hTyDecl hUniqueCallee hComp st.emitted
                                      st.image st.emptyStack hRaw hBind hErArgs st.targetAt
                                  obtain ⟨calleeRetKind, hCalleeResEq, hCalleeRetSound⟩ :=
                                    lowerDeclWithClosureCandidates_resultKind_sound hCalleeVal hCalleeTy
                                      hCTyKept hEntry.lowered
                                  have hCalleeFnMem : hEntry.fnSym ∈ art.symbolic.functions :=
                                    Array.mem_of_getElem? hEntry.symAt
                                  have hCalleeSig : (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels).callSignature?
                                      (.declaration callee) = some hEntry.fnSym.signature := by
                                    rw [← hCalleeName]
                                    exact fnCheckContextWithLabels_callSignature?_decl hValidatedMod
                                      hEntry.noImport hCalleeFnMem hEntry.nameEq
                                  have hArgsAllInst := compileDeclarationArguments_all_declArgInst hArgsComp
                                  have hArgsLen : argCode.length = calleeDecl.params.size := by
                                    unfold compileDeclarationArguments at hArgsComp
                                    by_cases hNe : (args.size != calleeDecl.params.size) = true
                                    · simp [hNe, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hArgsComp
                                    · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hArgsComp
                                      have hRawSize : args.size = calleeDecl.params.size := by
                                        simpa [bne_iff_ne] using hNe
                                      have goLen : ∀ (prs : List (Spec.Param × Spec.Arg)) (ac oc : List Instruction)
                                          (ak ok : Array AbiKind),
                                          prs.foldlM (fun (acc : List Instruction × Array AbiKind) pair => do
                                            let expected ← checkedDeclarationParamKind st.ctx.program calleeDecl pair.fst
                                            let (argument, actual) ← compileDeclarationArgument st.ctx pair.fst pair.snd
                                            unless actual.leanCompatible expected do
                                              throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
                                            return (acc.1 ++ argument, acc.2.push actual)) (ac, ak) = .ok (oc, ok) →
                                          oc.length = ac.length + prs.length := by
                                        intro prs; induction prs with
                                        | nil => intro ac oc ak ok h; simp [pure, Except.pure] at h; obtain ⟨rfl, _⟩ := h; simp
                                        | cons pr prs' ih =>
                                            intro ac oc ak ok h; rw [List.foldlM_cons] at h
                                            obtain ⟨m, hm, hr⟩ := bind_success h
                                            obtain ⟨exp', _, hm⟩ := bind_success hm
                                            obtain ⟨⟨c1, k1⟩, hComp1, hm⟩ := bind_success hm
                                            by_cases hC' : k1.leanCompatible exp' = true
                                            · simp only [hC', ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hm; subst m
                                              have h1Len : c1.length = 1 := by
                                                obtain ⟨_, rfl, _⟩ := compileDeclarationArgument_shape hComp1; rfl
                                              have hRestL := ih _ _ _ _ hr
                                              simp [h1Len] at hRestL; simp only [List.length_cons]; omega
                                            · simp [hC', throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hm
                                      rw [← Array.foldlM_toList] at hArgsComp
                                      have hL := goLen (calleeDecl.params.zip args).toList [] argCode #[] argKinds hArgsComp
                                      simp [Array.toList_zip, hRawSize] at hL; exact hL
                                  have hPushCall : ∀ (s : OperandStack) (f : Flow),
                                      checkInstructions (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels)
                                        (some s) (argCode ++ [.call (.declaration callee)]) = .ok f →
                                      ∃ k, f.fallthrough = some (s ++ [k]) ∧ k = calleeRetKind := by
                                    intro s f hOk
                                    rw [checkInstructions_append] at hOk
                                    obtain ⟨fArgs, hFArgs, hOk⟩ := bind_success hOk
                                    obtain ⟨fCall, hFCall, hEq⟩ := bind_success hOk
                                    simp only [pure, Except.pure, Except.ok.injEq] at hEq
                                    obtain ⟨ks, hLenKs, hFallArgs⟩ := checkInstructions_declArgs_push hArgsAllInst s fArgs hFArgs
                                    rw [hFallArgs] at hFCall
                                    have hFall := (checkInstructions_call_exact_result_labels hCalleeSig
                                      (kRes := calleeRetKind) (by simp [Function.signature, hCalleeResEq]) hFCall).1
                                    have hParamsSz : hEntry.fnSym.signature.params.size = calleeDecl.params.size := by
                                      have hO := congrArg List.length hEntry.paramOrder
                                      simp [Function.signature] at hO ⊢; exact hO
                                    have hTake : (s ++ ks).take ((s ++ ks).length - hEntry.fnSym.signature.params.size) = s := by
                                      rw [hParamsSz, List.length_append, hLenKs, hArgsLen, Nat.add_sub_cancel, List.take_left]
                                    rw [hTake] at hFall
                                    exact ⟨calleeRetKind, by rw [← hEq]; exact hFall, rfl⟩
                                  have hVal0 := st.validated; rw [hCodeEq] at hVal0
                                  have hValAssoc : checkInstructions
                                      (fnCheckContextWithLabels art.symbolic st.fn st.checkLabels) (some [])
                                      ((argCode ++ [.call (.declaration callee)]) ++ [.localSet d.fvarId] ++ restCode) =
                                      .ok st.curFlow := by
                                    simpa [List.append_assoc] using hVal0
                                  obtain ⟨kP, ky, flowRest, hKpEq, hFindY, hCompatY, hValRest, hBrSub⟩ :=
                                    checkInstructions_let_rest_kind_labels st.nodup hPushCall hValAssoc
                                  subst kP
                                  have hTypedCallee := (Spec.checkModule_sound hCheckedMod).typed.declarations calleeDecl hCalleeMem
                                  obtain ⟨_, gCallee, _, _, hChkCallee⟩ := hTypedCallee
                                  rw [hCalleeVal] at hChkCallee
                                  have hCalleeNodup := validateFunction_localsNodup hValidatedMod hCalleeFnMem
                                  have hCalleeHyg : ImpureHygiene.BinderNamesUnique
                                      (calleeEnv.map Prod.fst ++ [] ++ ImpureHygiene.codeBinders calleeBody) := by
                                    have hDeclHyg := Array.all_eq_true_iff_forall_mem.mp
                                      (Spec.checkModule_sound hCheckedMod).typed.hygiene calleeDecl hCalleeMem
                                    have hBNU := ImpureHygiene.declHygienic_binderNamesUnique hDeclHyg
                                    simp only [ImpureHygiene.declBinders, hCalleeVal] at hBNU
                                    have hSzB := (Spec.RC.bindParams_typed hBind).1
                                    have hBindEq := hBind
                                    rw [bind_eq [] hSzB] at hBindEq
                                    have hEnvMap : ∃ bs, bs.length = calleeDecl.params.size ∧
                                        calleeEnv = (Spec.RC.pairs calleeDecl.params.toList bs).reverse := by
                                      have go : ∀ (ps : List Spec.Param) (rvs : List (Spec.Value .bits32))
                                          (acc : Spec.Env .bits32), ps.length = rvs.length →
                                          bindList acc ps rvs = .ok calleeEnv →
                                          ∃ bs, bs.length = ps.length ∧
                                            calleeEnv = (Spec.RC.pairs ps bs).reverse ++ acc := by
                                        intro ps; induction ps with
                                        | nil =>
                                            intro rvs acc hL hB; cases rvs with
                                            | cons _ _ => simp at hL
                                            | nil => simp [bindList] at hB; subst calleeEnv; exact ⟨[], rfl, by simp [Spec.RC.pairs]⟩
                                        | cons p ps' ih =>
                                            intro rvs acc hL hB; cases rvs with
                                            | nil => simp at hL
                                            | cons rv rvs' =>
                                                simp only [bindList] at hB
                                                obtain ⟨_, _, hB⟩ := bind_success hB
                                                obtain ⟨bv, _, hB⟩ := bind_success hB
                                                obtain ⟨bs', hL', hE'⟩ := ih rvs' ((p.fvarId, bv) :: acc) (by simpa using hL) hB
                                                exact ⟨bv :: bs', by simp [hL'], by rw [hE']; simp [Spec.RC.pairs, List.reverse_cons, List.append_assoc]⟩
                                      obtain ⟨bs, hL, hE⟩ := go calleeDecl.params.toList rawVals.toList [] (by simpa using hSzB) hBindEq
                                      exact ⟨bs, by simpa using hL, by simpa using hE⟩
                                    obtain ⟨bs, hBsL, hCEEq⟩ := hEnvMap
                                    rw [hCEEq, List.append_nil]
                                    simpa [List.append_nil] using
                                      (binderNamesUnique_jmp_step (jcEnv := []) (jcJoins := []) rfl
                                        (by rw [Array.length_toList]; exact hBsL)
                                        (by simpa [ImpureHygiene.paramIds] using hBNU)).2
                                  obtain ⟨calleeFlow, hCalleeValFlow⟩ := hEntry.validated
                                  have hStep1 := (hSrcSteps oracle).1
                                  have hStep2 := (hSrcSteps oracle).2
                                  have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                      (Spec.start mod entry input.args input.rt) (st.n + 1) =
                                      .inr ⟨.call callee rawVals, .bind st.sc d.fvarId tDecl tail :: st.sFrames, st.rt⟩ := by
                                    rw [Spec.atTime, hSrcAt]; exact hStep1
                                  have hAt2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                      (Spec.start mod entry input.args input.rt) (st.n + 2) =
                                      .inr ⟨.code { env := calleeEnv, result := some calleeTy } calleeBody,
                                        .bind st.sc d.fvarId tDecl tail :: st.sFrames, st.rt⟩ := by
                                    rw [Spec.atTime, hAt1]; exact hStep2
                                  exact ⟨.next
                                    { n := st.n + 2
                                      time := st.time + calleeDecl.params.size + 1
                                      decl := calleeDecl, declBody := calleeBody, fn := hEntry.fnSym
                                      labels := [], joinsCtx := [], checkLabels := [], curFlow := calleeFlow
                                      sc := { env := calleeEnv, result := some calleeTy }, body := calleeBody
                                      sFrames := .bind st.sc d.fvarId tDecl tail :: st.sFrames, rt := st.rt
                                      am := st.am, store := st.store, ls := calleeLs
                                      code := hEntry.fnSym.body, prog := hEntry.calleeProg
                                      outer := functionTerminal art.symbolic hEntry.fnSym
                                      curLabels := []
                                      restWasm := .call 1 [] callerLsAtCall (.localSet yIdx :: (restProg ++ st.outer)) ::
                                        (st.curLabels ++ st.restWasm)
                                      resTy := calleeTy, retKind := calleeRetKind
                                      declMem := hCalleeMem, declCode := hCalleeVal
                                      lowered := hEntry.lowered, results := hCalleeResEq
                                      bodySub := .refl calleeBody
                                      checkCode := ⟨gCallee, hChkCallee⟩
                                      declTy := hCalleeTy, resEq := rfl, retSound := hCalleeRetSound
                                      compiled := hEntry.compiled, emitted := hEntry.emitted
                                      validated := hCalleeValFlow, nodup := hCalleeNodup
                                      image := hCalleeImg, emptyStack := hCalleeEmpty, kindSound := hCalleeKS
                                      hygiene := hCalleeHyg, labelStack := .nil
                                      stackRel := .bind st.declMem st.declCode st.lowered st.results
                                        (.letTail (hBody ▸ st.bodySub))
                                        ⟨g', hChkRest⟩ st.declTy st.resEq hLetKept hRestComp hRestEmit
                                        hValRest hYSlot hFindY hCompatY st.nodup st.retSound hCallerAtCallImg
                                        st.kindSound hHyg (st.labelStack.weakenFlow hBrSub)
                                        (.refl _) st.stackRel
                                      sourceAt := hAt2
                                      traceRel := st.traceRel, worldEq := st.worldEq
                                      hiddenWorld := st.hiddenWorld
                                      cachesRel := st.cachesRel, cacheLayout := st.cacheLayout, genuineLift := st.genuineLift
                                      amExt := st.amExt, heapRel := st.heapRel
                                      descriptors := st.descriptors, ready := st.ready
                                      chargeKeep := st.chargeKeep, targetAt := hAfterCall }
                                    (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
                                · have hCTyEv : calleeTy = .erased ∨ calleeTy = .void := by
                                    by_cases h1 : calleeTy = .erased
                                    · exact .inl h1
                                    · by_cases h2 : calleeTy = .void
                                      · exact .inr h2
                                      · exact False.elim (hCTyKept ⟨h1, h2⟩)
                                  exact openObs.internalCallFallback st d callee args tail calleeDecl calleeBody
                                    hCalleeMem hCalleeVal hBody hVal hEmptyArgs hFind
                                    (.inr (.inr (.inr ⟨calleeTy, hCalleeTy, hCTyEv⟩)))
                              intro i p a hp ha he
                              simp only [Spec.RC.KeptProducer, hVal] at hProducer
                              exact named_erased_argument hProducer.1 hFind hp ha he
                            · have hLetEv : tDecl = .erased ∨ tDecl = .void := by
                                by_cases h1 : tDecl = .erased
                                · exact .inl h1
                                · by_cases h2 : tDecl = .void
                                  · exact .inr h2
                                  · exact False.elim (hLetKept ⟨h1, h2⟩)
                              exact openObs.internalCallFallback st d callee args tail calleeDecl calleeBody
                                hCalleeMem hCalleeVal hBody hVal hEmptyArgs hFind
                                (.inr (.inr (.inl ⟨tDecl, hTyDecl, hLetEv⟩)))
                          · exact openObs.internalCallFallback st d callee args tail calleeDecl calleeBody
                              hCalleeMem hCalleeVal hBody hVal hEmptyArgs hFind (.inr (.inl hReg))

/-! ## 7. Host Failure-Freedom, Valid Cuts on Target Exhaustion, & General Behavioral Correspondence -/

/-- Fallback trap handler preserves the already-recorded external trace (e.g.
`goesWrong store.host.runtime.trace` or `definedFail store.host.runtime.trace ...`). -/
def TrapPreservesTrace (fallback : Nat → Wasm.Store Host → HostedOutcome) : Prop :=
  ∀ n store b, fallback n store = b →
    match b.finiteTrace? with
    | some tr =>
        store.host.runtime.trace.size ≤ tr.size ∧
        ∀ i, i < store.host.runtime.trace.size → tr[i]? = store.host.runtime.trace[i]?
    | none => False

private def HostNoFailure (hf : Wasm.HostFn Host) : Prop :=
  (∀ {before args values after},
    hf.invoke before args = .Return values after → after.host.failure? = none) ∧
  (∀ {before args trapStore msg},
    hf.invoke before args = .Trap trapStore msg →
    trapStore.host.runtime.trace = before.host.runtime.trace)

private theorem hostFn?_noFailure {op : RuntimeOp} {hf : Wasm.HostFn Host}
    (hSel : FirTalos.Concrete.hostFn? op = some hf) : HostNoFailure hf := by
  have hClear : ∀ (s : Wasm.Store Host), (clearFailure s).host.failure? = none := fun _ => rfl
  have hHeap : ∀ (s : Wasm.Store Host) (h : MemoryState), (replaceHeap s h).host.failure? = none := fun _ _ => rfl
  have hRt : ∀ (s : Wasm.Store Host) (r : ConcreteRuntimeState), (replaceRuntime s r).host.failure? = none := fun _ _ => rfl
  cases op with
  | literal value _ =>
      cases value with
      | nat v =>
          cases hSel
          constructor
          · intro before args vals after hRet
            unfold naturalLiteralFn naturalLiteralStep at hRet; dsimp only at hRet
            repeat' split at hRet
            all_goals cases hRet
            exact hHeap _ _
          · intro before args ts msg hTrap
            unfold naturalLiteralFn naturalLiteralStep at hTrap; dsimp only at hTrap
            repeat' split at hTrap
            all_goals cases hTrap
            all_goals rfl
      | str s =>
          cases hSel
          constructor
          · intro before args vals after hRet
            unfold stringLiteralFn stringLiteralStep at hRet; dsimp only at hRet
            repeat' split at hRet
            all_goals cases hRet
            exact hHeap _ _
          · intro before args ts msg hTrap
            unfold stringLiteralFn stringLiteralStep at hTrap; dsimp only at hTrap
            repeat' split at hTrap
            all_goals cases hTrap
            all_goals rfl
      | _ => simp [FirTalos.Concrete.hostFn?] at hSel
  | allocCtor info fields result =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold allocCtorFn allocCtorStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hHeap _ _
      · intro before args ts msg hTrap
        unfold allocCtorFn allocCtorStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | objectProj index _ =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold objectProjFn objectProjStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hClear _
      · intro before args ts msg hTrap
        unfold objectProjFn objectProjStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | usizeProj index =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold usizeProjFn usizeProjStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hClear _
      · intro before args ts msg hTrap
        unfold usizeProjFn usizeProjStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | scalarProj width offset kind =>
      simp only [FirTalos.Concrete.hostFn?] at hSel
      split at hSel
      · cases hSel
        constructor
        · intro before args vals after hRet
          unfold scalarProjFn scalarProjStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          all_goals exact hClear _
        · intro before args ts msg hTrap
          unfold scalarProjFn scalarProjStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      · cases hSel
  | cacheSet declaration kind =>
      simp only [FirTalos.Concrete.hostFn?] at hSel
      split at hSel
      · cases hSel
        constructor
        · intro before args vals after hRet
          unfold cacheSetFn cacheSetStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          exact hRt _ _
        · intro before args ts msg hTrap
          unfold cacheSetFn cacheSetStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      · cases hSel
  | partialApply function arity fixed fields result =>
      simp only [FirTalos.Concrete.hostFn?] at hSel
      split at hSel
      · cases hSel
        constructor
        · intro before args vals after hRet
          unfold partialApplyFn partialApplyStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          exact hHeap _ _
        · intro before args ts msg hTrap
          unfold partialApplyFn partialApplyStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      · cases hSel
  | closureApply _ _ => simp [FirTalos.Concrete.hostFn?] at hSel
  | closureMatches function arity fixed =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold closureMatchesFn closureMatchesStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        · exact hClear _
        · rfl
      · intro before args ts msg hTrap
        unfold closureMatchesFn closureMatchesStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | closureProj function arity fixed index result =>
      simp only [FirTalos.Concrete.hostFn?] at hSel
      split at hSel
      · cases hSel
        constructor
        · intro before args vals after hRet
          unfold closureProjFn closureProjStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          exact hClear _
        · intro before args ts msg hTrap
          unfold closureProjFn closureProjStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      · cases hSel
  | reset count =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold resetFn resetStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hHeap _ _
      · intro before args ts msg hTrap
        unfold resetFn resetStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | reuse info updateHeader fields result =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold reuseFn reuseStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hHeap _ _
      · intro before args ts msg hTrap
        unfold reuseFn reuseStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | box scalar result =>
      simp only [FirTalos.Concrete.hostFn?, Option.map_eq_some_iff] at hSel
      obtain ⟨k, _, rfl⟩ := hSel
      constructor
      · intro before args vals after hRet
        unfold boxFn boxStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hHeap _ _
      · intro before args ts msg hTrap
        unfold boxFn boxStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | unbox scalar =>
      simp only [FirTalos.Concrete.hostFn?, Option.map_eq_some_iff] at hSel
      obtain ⟨k, _, rfl⟩ := hSel
      constructor
      · intro before args vals after hRet
        unfold unboxFn unboxStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hClear _
      · intro before args ts msg hTrap
        unfold unboxFn unboxStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | isShared =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold isSharedFn isSharedStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hClear _
      · intro before args ts msg hTrap
        unfold isSharedFn isSharedStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | objectSet index field =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold objectSetFn objectSetStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hHeap _ _
      · intro before args ts msg hTrap
        unfold objectSetFn objectSetStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | usizeSet index =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold usizeSetFn usizeSetStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hHeap _ _
      · intro before args ts msg hTrap
        unfold usizeSetFn usizeSetStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | scalarSet width offset kind =>
      simp only [FirTalos.Concrete.hostFn?] at hSel
      split at hSel
      · cases hSel
        constructor
        · intro before args vals after hRet
          unfold scalarSetFn scalarSetStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          all_goals exact hHeap _ _
        · intro before args ts msg hTrap
          unfold scalarSetFn scalarSetStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      · cases hSel
  | setTag tag =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold setTagFn setTagStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hHeap _ _
      · intro before args ts msg hTrap
        unfold setTagFn setTagStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | inc amount check =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold incrementFn incrementStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hHeap _ _
      · intro before args ts msg hTrap
        unfold incrementFn incrementStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | dec amount check objectFields? =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold decrementFn decrementStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hHeap _ _
      · intro before args ts msg hTrap
        unfold decrementFn decrementStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | delete =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold deleteFn deleteStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hHeap _ _
      · intro before args ts msg hTrap
        unfold deleteFn deleteStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl
  | getTag =>
      cases hSel
      constructor
      · intro before args vals after hRet
        unfold getTagFn getTagStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hClear _
      · intro before args ts msg hTrap
        unfold getTagFn getTagStep at hTrap; dsimp only at hTrap
        repeat' split at hTrap
        all_goals cases hTrap
        all_goals rfl

private theorem resolvedHosts_noFailure
    {source : Fir.Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts) :
    ∀ {idx : Nat} {hf}, hosts.env.funcs[idx]? = some hf → HostNoFailure hf := by
  intro idx hf hSel
  have hCount := FirTalos.Concrete.resolveHosts_preserves_import_count resolved
  have hIn : idx < source.imports.size := by
    have h1 := (List.getElem?_eq_some_iff.mp hSel).1
    simpa [FirTalos.Concrete.ResolvedHosts.env, hCount] using h1
  have hImpAt : source.imports[idx]? = some source.imports[idx] := Array.getElem?_eq_getElem hIn
  obtain ⟨host, hHostAt, _⟩ := FirTalos.Concrete.resolveHosts_import_key_at resolved hImpAt
  have hHfEq : hf = host.function := by
    have hMap : hosts.env.funcs[idx]? = some host.function := by
      simp [FirTalos.Concrete.ResolvedHosts.env, hHostAt]
    exact Option.some.inj (hSel.symm.trans hMap)
  subst hf
  cases hKey : source.imports[idx].key with
  | runtime op =>
      obtain ⟨host', hHostAt', hFnSel, _⟩ :=
        FirTalos.Concrete.resolveHosts_runtime_at resolved hImpAt hKey
      have hSame : host' = host := Option.some.inj (hHostAt'.symm.trans hHostAt)
      subst hSame
      exact hostFn?_noFailure hFnSel
  | external declName =>
      obtain ⟨types, resKind?, host', _, _, _, hHostAt', hEqFn⟩ :=
        FirTalos.Concrete.resolveHosts_external_at resolved hImpAt hKey
      have hSame : host' = host := Option.some.inj (hHostAt'.symm.trans hHostAt)
      subst hSame
      rw [hEqFn]
      cases resKind? with
      | none =>
          constructor
          · intro before args vals after hRet
            unfold externalVoidFn externalVoidStep at hRet; dsimp only at hRet
            repeat' split at hRet
            all_goals cases hRet
            rfl
          · intro before args ts msg hTrap
            unfold externalVoidFn externalVoidStep at hTrap; dsimp only at hTrap
            repeat' split at hTrap
            all_goals cases hTrap
            all_goals rfl
      | some rk =>
          constructor
          · intro before args vals after hRet
            unfold externalFn externalStep at hRet; dsimp only at hRet
            repeat' split at hRet
            all_goals cases hRet
            rfl
          · intro before args ts msg hTrap
            unfold externalFn externalStep at hTrap; dsimp only at hTrap
            repeat' split at hTrap
            all_goals cases hTrap
            all_goals rfl

private theorem execOne_hostedAtomic_trap_store
    {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {before trapStore : Wasm.Store Host} {locals : Wasm.Locals}
    {inst : Wasm.Instruction} {msg : String}
    (hAt : hostedAtomic inst = true)
    (hTrap : Wasm.execOne 1 mod before locals inst env = .Trap trapStore msg) :
    trapStore.host = before.host := by
  cases inst with
  | localGet idx =>
      unfold Wasm.execOne at hTrap; cases h : locals.get idx <;> rw [h] at hTrap <;> cases hTrap
  | localSet idx =>
      unfold Wasm.execOne at hTrap
      cases hv : locals.values <;> rw [hv] at hTrap
      · cases hTrap
      · dsimp only at hTrap; cases hs : locals.set? idx _ <;> rw [hs] at hTrap <;> cases hTrap
  | globalGet idx =>
      unfold Wasm.execOne at hTrap
      cases hg : before.globals.globals[idx]? <;> rw [hg] at hTrap <;> cases hTrap
  | globalSet idx =>
      unfold Wasm.execOne at hTrap
      cases hv : locals.values <;> rw [hv] at hTrap
      · cases hTrap
      · dsimp only at hTrap
        cases hg : before.globals.globals[idx]? <;> rw [hg] at hTrap <;> cases hTrap
  | const _ => unfold Wasm.execOne at hTrap; cases hTrap
  | constI64 _ => unfold Wasm.execOne at hTrap; cases hTrap
  | f64Const _ => unfold Wasm.execOne at hTrap; cases hTrap
  | f32ReinterpretI32 =>
      unfold Wasm.execOne at hTrap
      cases hv : locals.values with
      | nil => rw [hv] at hTrap; cases hTrap
      | cons v vs => rw [hv] at hTrap; cases v <;> cases hTrap
  | eq =>
      unfold Wasm.execOne at hTrap
      cases hv : locals.values <;> rw [hv] at hTrap
      · cases hTrap
      · rename_i v1 r1; cases v1 <;> try cases hTrap
        cases r1 <;> try cases hTrap
        rename_i v2 _; cases v2 <;> cases hTrap
  | eqI64 =>
      unfold Wasm.execOne at hTrap
      cases hv : locals.values <;> rw [hv] at hTrap
      · cases hTrap
      · rename_i v1 r1; cases v1 <;> try cases hTrap
        cases r1 <;> try cases hTrap
        rename_i v2 _; cases v2 <;> cases hTrap
  | unreachable => unfold Wasm.execOne at hTrap; cases hTrap; rfl
  | _ => cases hAt

private theorem returnMachine_step_preserves_noFailure
    {source : Fir.Wasm.Module} {spell : Name → String} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {cache : CacheProjection}
    {trap : Nat → Wasm.Store Host → HostedOutcome}
    (_adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    {k : Nat} {st next : StructuredWasmState Host}
    (hReady : st.store.host.failure? = none)
    (hStep : returnMachine cache trap target.wasmModule hosts.env k st = .inr next) :
    next.store.host.failure? = none := by
  rcases st with ⟨store, ctrl, frames⟩
  unfold returnMachine targetStepWithTerminal at hStep
  dsimp only at hStep
  split at hStep
  · cases hStep
  · cases hStep
  · cases hStep; exact hReady
  · cases hStep; exact hReady
  · cases hStep; exact hReady
  · cases hStep; exact hReady
  · cases hStep; exact hReady
  · cases hStep; exact hReady
  · cases hStep; exact hReady
  · cases hStep; exact hReady
  · cases hStep; exact hReady
  · cases hStep; exact hReady
  · cases hStep; exact hReady
  · cases hStep; exact hReady
  · cases hStep
  · cases hStep; exact hReady
  · cases hStep
  · cases hStep; exact hReady
  · cases hStep
  · rename_i locals p r thenBody elseBody rest
    rcases locals with ⟨ps, ls, vals⟩
    cases vals with
    | nil => cases hStep
    | cons v vs =>
        cases v with
        | i32 c =>
            dsimp only at hStep; split at hStep <;> (cases hStep; exact hReady)
        | _ => cases hStep
  · cases hStep
  · cases hStep; exact hReady
  · cases hStep; exact hReady
  · rename_i locals callId rest
    cases hImp : target.wasmModule.imports[callId]? with
    | some imp =>
        rw [hImp] at hStep
        cases hExec : Wasm.execOne 1 target.wasmModule store locals (.call callId) hosts.env with
        | Fallthrough nextStore nextLocals =>
            rw [hExec] at hStep
            cases hStep
            cases hFn : hosts.env.funcs[callId]? with
            | none => simp [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hFn] at hExec
            | some hf =>
                simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hFn] at hExec
                cases hInv : hf.invoke store (locals.values.take imp.params.length).reverse with
                | Return vs st' =>
                    rw [hInv] at hExec; dsimp only at hExec
                    cases hExec
                    exact (resolvedHosts_noFailure resolved hFn).1 hInv
                | Trap st' msg => rw [hInv] at hExec; cases hExec
                | Throw st' tag args => rw [hInv] at hExec; cases hExec
        | _ => rw [hExec] at hStep; cases hStep
    | none =>
        rw [hImp] at hStep
        cases hFn : target.wasmModule.funcs[callId - target.wasmModule.imports.length]? with
        | some fn => rw [hFn] at hStep; cases hStep; exact hReady
        | none => rw [hFn] at hStep; cases hStep
  · rename_i locals inst rest _ _ _ _ _ _ _ _ _
    split at hStep
    · rename_i hAt
      cases hExec : Wasm.execOne 1 target.wasmModule store locals inst hosts.env with
      | Fallthrough nextStore nextLocals =>
          rw [hExec] at hStep; cases hStep
          rw [execOne_hostedAtomic_preserves_host hAt hExec]
          exact hReady
      | _ => rw [hExec] at hStep; cases hStep
    · cases hStep

private theorem returnMachine_stop_extends_trace
    {source : Fir.Wasm.Module} {spell : Name → String} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {cache : CacheProjection}
    {trap : Nat → Wasm.Store Host → HostedOutcome}
    (_adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (trapTrace : TrapPreservesTrace trap)
    {k : Nat} {st : StructuredWasmState Host} {raw : HostedOutcome}
    (hStop : returnMachine cache trap target.wasmModule hosts.env k st = .inl raw) :
    match raw.finiteTrace? with
    | some tr =>
        (hostedTrace st).size ≤ tr.size ∧
        ∀ i, i < (hostedTrace st).size → tr[i]? = (hostedTrace st)[i]?
    | none => False := by
  have hClass : ∀ (ts : Wasm.Store Host),
      ts.host.runtime.trace = st.store.host.runtime.trace →
      match (classifyHeapTrap (viewEvents _root_.id) trap k ts).finiteTrace? with
      | some tr =>
          (hostedTrace st).size ≤ tr.size ∧
          ∀ i, i < (hostedTrace st).size → tr[i]? = (hostedTrace st)[i]?
      | none => False := by
    intro ts hTrEq
    have hFall : match (trap k ts).finiteTrace? with
        | some tr =>
            (hostedTrace st).size ≤ tr.size ∧
            ∀ i, i < (hostedTrace st).size → tr[i]? = (hostedTrace st)[i]?
        | none => False := by
      simpa [hostedTrace, hTrEq] using trapTrace k ts (trap k ts) rfl
    unfold classifyHeapTrap
    cases hFail : ts.host.failure? with
    | none => exact hFall
    | some fail =>
        cases fail with
        | runtime trp =>
            cases trp with
            | target tf =>
                cases tf with
                | memory me =>
                    cases me with
                    | addressSpaceExhausted requestedEnd =>
                        dsimp only
                        by_cases shortage :
                            wordModulus - ts.host.runtime.heap.heapCursor <
                              requestedEnd - ts.host.runtime.heap.heapCursor
                        · simp only [shortage, ↓reduceDIte]
                          simp [Behavior.finiteTrace?, viewEvents, hostedTrace, hTrEq]
                        · simp only [shortage, ↓reduceDIte]
                          exact hFall
                    | _ => exact hFall
                | _ => exact hFall
            | _ => exact hFall
        | _ => exact hFall
  rcases st with ⟨store, ctrl, frames⟩
  unfold returnMachine targetStepWithTerminal at hStop
  dsimp only at hStop
  split at hStop
  · cases hStop
    unfold readReturn
    cases values : ‹List Wasm.Value› with
    | nil => simp [Behavior.finiteTrace?, hostedTrace]
    | cons w ws =>
        cases ws with
        | nil =>
            cases hL : returnedLane w with
            | none => simp [Behavior.finiteTrace?, hostedTrace, hL]
            | some v => simp [Behavior.finiteTrace?, hostedTrace, hL]
        | cons _ _ => simp [Behavior.finiteTrace?, hostedTrace]
  · cases hStop; simp [Behavior.finiteTrace?, hostedTrace]
  · cases hStop
  · cases hStop
  · cases hStop
  · cases hStop
  · cases hStop
  · cases hStop
  · cases hStop
  · cases hStop
  · cases hStop
  · cases hStop
  · cases hStop
  · cases hStop
  · cases hStop; simp [Behavior.finiteTrace?, hostedTrace]
  · cases hStop
  · cases hStop; simp [Behavior.finiteTrace?, hostedTrace]
  · cases hStop
  · cases hStop; simp [Behavior.finiteTrace?, hostedTrace]
  · rename_i locals p r thenBody elseBody rest
    rcases locals with ⟨ps, ls, vals⟩
    cases vals with
    | nil => cases hStop; simp [Behavior.finiteTrace?, hostedTrace]
    | cons v vs =>
        cases v with
        | i32 c =>
            dsimp only at hStop; split at hStop <;> cases hStop
        | _ => cases hStop; simp [Behavior.finiteTrace?, hostedTrace]
  · cases hStop; simp [Behavior.finiteTrace?, hostedTrace]
  · cases hStop
  · cases hStop
  · rename_i locals callId rest
    cases hImp : target.wasmModule.imports[callId]? with
    | some imp =>
        rw [hImp] at hStop
        cases hExec : Wasm.execOne 1 target.wasmModule store locals (.call callId) hosts.env with
        | Fallthrough _ _ => rw [hExec] at hStop; cases hStop
        | Trap trapStore msg =>
            rw [hExec] at hStop
            have hEqRaw : raw = classifyHeapTrap (viewEvents _root_.id) trap k trapStore :=
              (Sum.inl.inj hStop).symm
            rw [hEqRaw]
            apply hClass trapStore
            cases hFn : hosts.env.funcs[callId]? with
            | none => simp [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hFn] at hExec
            | some hf =>
                simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hFn] at hExec
                cases hInv : hf.invoke store (locals.values.take imp.params.length).reverse with
                | Return vs st' => rw [hInv] at hExec; cases hExec
                | Trap st' m' =>
                    rw [hInv] at hExec; dsimp only at hExec
                    cases hExec
                    exact (resolvedHosts_noFailure resolved hFn).2 hInv
                | Throw st' tag args => rw [hInv] at hExec; cases hExec
        | _ =>
            rw [hExec] at hStop; cases hStop
            simp [Behavior.finiteTrace?, hostedTrace]
    | none =>
        rw [hImp] at hStop
        cases hFn : target.wasmModule.funcs[callId - target.wasmModule.imports.length]? with
        | some _ => rw [hFn] at hStop; cases hStop
        | none => rw [hFn] at hStop; cases hStop; simp [Behavior.finiteTrace?, hostedTrace]
  · rename_i locals inst rest _ _ _ _ _ _ _ _ _
    split at hStop
    · rename_i hAt
      cases hExec : Wasm.execOne 1 target.wasmModule store locals inst hosts.env with
      | Fallthrough _ _ => rw [hExec] at hStop; cases hStop
      | Trap trapStore msg =>
          rw [hExec] at hStop
          have hEqRaw : raw = classifyHeapTrap (viewEvents _root_.id) trap k trapStore :=
            (Sum.inl.inj hStop).symm
          rw [hEqRaw]
          exact hClass trapStore (congrArg (fun h : Host => h.runtime.trace)
            (execOne_hostedAtomic_trap_store hAt hExec))
      | _ =>
          rw [hExec] at hStop; cases hStop
          simp [Behavior.finiteTrace?, hostedTrace]
    · cases hStop; simp [Behavior.finiteTrace?, hostedTrace]

private theorem target_exhausted_validCut
    {hosts : FirTalos.Concrete.ResolvedHosts} {f : Wasm.Function}
    (services : HostServices) (tgt : TargetOracle)
    (art : HostedArtifact) (expSym : HostedExport) (init : TargetInit)
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    (selected : art.adapted.wasmModule.funcs[expSym.sourceIndex]? = some f)
    (hInitReady : (initializeInstance art init (services.externals tgt)).host.failure? = none)
    (ordinary : OrdinaryTraps (services.trap tgt))
    {k : Nat} {tTr : Array ConcreteExternalEvent} {tW : Nat} {wit : ExhaustionWitness}
    (hStop : atTime (returnMachine (readInstance art init) (services.trap tgt)
        art.adapted.wasmModule hosts.env)
      (entryFrame (initializeInstance art init (services.externals tgt)) f init) k =
      .inl (.exhausted tTr tW wit)) :
    (hostedModel services).ValidCut tgt art expSym init
      (tTr.filterMap (services.observe tgt)) tW wit := by
  let store0 := initializeInstance art init (services.externals tgt)
  let initFrame := entryFrame store0 f init
  let stepper := returnMachine (readInstance art init) (services.trap tgt)
    art.adapted.wasmModule hosts.env
  -- Find the exact transition step `m` where `atTime ... m = .inr s_m` and `stepper m s_m = .inl (.exhausted ...)`
  have hEx : ∃ m s_m, atTime stepper initFrame m = .inr s_m ∧
      stepper m s_m = .inl (.exhausted tTr tW wit) := by
    induction k with
    | zero => simp [atTime] at hStop
    | succ m ih =>
        rw [atTime_succ] at hStop
        cases hPrev : atTime stepper initFrame m with
        | inl b => rw [hPrev] at hStop; cases hStop; exact ih hPrev
        | inr s => rw [hPrev] at hStop; exact ⟨m, s, hPrev, hStop⟩
  obtain ⟨m, s_m, hAtM, hStepM⟩ := hEx
  -- Induction on `m`: build `FinitePath` and `s_m.store.host.failure? = none`
  have hPathAndReady : ∀ j s, atTime stepper initFrame j = .inr s →
      Nonempty (FinitePath (StructuredWasmStep art.adapted.wasmModule hosts.env) j initFrame s) ∧
      s.store.host.failure? = none := by
    intro j; induction j with
    | zero =>
        intro s h0; simp only [atTime_zero, Sum.inr.injEq] at h0; subst s
        exact ⟨⟨.refl _⟩, hInitReady⟩
    | succ j ih =>
        intro s h1
        rw [atTime_succ] at h1
        cases hP : atTime stepper initFrame j with
        | inl _ => rw [hP] at h1; cases h1
        | inr prev =>
            rw [hP] at h1
            obtain ⟨⟨p⟩, hR⟩ := ih prev hP
            exact ⟨⟨p.trans (.single (targetStepWithTerminal_sound hostedAtomic_emitted h1))⟩,
              returnMachine_step_preserves_noFailure art.adaptedFromSource resolved hR h1⟩
  obtain ⟨⟨hPath⟩, hReadyM⟩ := hPathAndReady m s_m hAtM
  -- Inspect `hStepM` to show it MUST be a failing imported `.call callId`!
  have hCutInfo : ∃ (locals : Wasm.Locals) (rest : Wasm.Program) (callId : Nat)
      (imp : Wasm.ImportDecl) (trapStore : Wasm.Store Host) (msg : String),
      s_m.control = .running locals (.call callId :: rest) ∧
      art.adapted.wasmModule.imports[callId]? = some imp ∧
      Wasm.execOne 1 art.adapted.wasmModule s_m.store locals (.call callId) hosts.env =
        .Trap trapStore msg ∧
      classifyHeapTrap (viewEvents _root_.id) (services.trap tgt) m trapStore = .exhausted tTr tW wit := by
    rcases s_m with ⟨store, ctrl, frames⟩
    unfold stepper returnMachine targetStepWithTerminal at hStepM
    dsimp only at hStepM
    split at hStepM
    · unfold readReturn at hStepM; split at hStepM
      · split at hStepM <;> cases hStepM
      · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · rename_i locals p r thenBody elseBody rest
      rcases locals with ⟨ps, ls, vals⟩
      cases vals with
      | nil => cases hStepM
      | cons v vs =>
          cases v with
          | i32 c => dsimp only at hStepM; split at hStepM <;> cases hStepM
          | _ => cases hStepM
    · cases hStepM
    · cases hStepM
    · cases hStepM
    · rename_i locals id rest
      cases hImp : art.adapted.wasmModule.imports[id]? with
      | some imp =>
          rw [hImp] at hStepM
          cases hExec : Wasm.execOne 1 art.adapted.wasmModule store locals (.call id) hosts.env with
          | Trap trapStore msg =>
              rw [hExec] at hStepM
              exact ⟨locals, rest, id, imp, trapStore, msg, rfl, hImp, hExec, Sum.inl.inj hStepM⟩
          | _ => rw [hExec] at hStepM; cases hStepM
      | none =>
          rw [hImp] at hStepM
          cases hFn : art.adapted.wasmModule.funcs[id - art.adapted.wasmModule.imports.length]? <;>
            rw [hFn] at hStepM <;> cases hStepM
    · rename_i locals inst rest _ _ _ _ _ _ _ _ _
      split at hStepM
      · rename_i hAt
        cases hExec : Wasm.execOne 1 art.adapted.wasmModule store locals inst hosts.env with
        | Trap trapStore msg =>
            rw [hExec] at hStepM
            have hCl := Sum.inl.inj hStepM
            have hTrFail : trapStore.host.failure? = none := by
              rw [execOne_hostedAtomic_trap_store hAt hExec]; exact hReadyM
            unfold classifyHeapTrap at hCl
            rw [hTrFail] at hCl
            exact False.elim (ordinary m trapStore tTr tW wit hCl)
        | _ => rw [hExec] at hStepM; cases hStepM
      · cases hStepM
  obtain ⟨locals, rest, id, imp, trapStore, msg, hCtrl, hImp, hExec, hClass⟩ := hCutInfo
  -- Show `wit.stepIndex = m` from `hClass` + `ordinary`!
  have hIdx : wit.stepIndex = m := by
    unfold classifyHeapTrap at hClass
    cases hF : trapStore.host.failure? with
    | none => rw [hF] at hClass; exact False.elim (ordinary m trapStore tTr tW wit hClass)
    | some f' =>
        rw [hF] at hClass
        cases f' with
        | runtime rf =>
            cases rf with
            | target tf =>
                cases tf with
                | memory mf =>
                    cases mf with
                    | addressSpaceExhausted reqEnd =>
                        dsimp only at hClass
                        split at hClass
                        · cases hClass; rfl
                        · exact False.elim (ordinary m trapStore tTr tW wit hClass)
                    | _ => exact False.elim (ordinary m trapStore tTr tW wit hClass)
                | _ => exact False.elim (ordinary m trapStore tTr tW wit hClass)
            | _ => exact False.elim (ordinary m trapStore tTr tW wit hClass)
        | _ => exact False.elim (ordinary m trapStore tTr tW wit hClass)
  rcases wit with ⟨res, op, stepIdx, req, room, lt⟩
  dsimp only at hIdx; subst stepIdx
  refine ⟨hInitReady, ?_, ?_⟩
  · intro hosts' f' hRes hSel
    rw [resolved] at hRes; cases hRes
    rw [selected] at hSel; cases hSel
    exact ⟨s_m, hAtM⟩
  · exact ⟨hosts, f, tTr, resolved, selected,
      ⟨s_m, locals, rest, id, imp, trapStore, msg, hPath, hCtrl, hImp, hExec⟩, hClass, rfl⟩

/-- Convenience lemma: under `resolveHosts = .ok hosts`, `selected`, and
`store0.host.failure? = none`, `(hostedModel services).Behaves` is equivalent to
a `TraceRuns` on `returnMachine (readInstance art init) (services.trap tgt)`. -/
theorem hostedModel_behaves_iff
    {hosts : FirTalos.Concrete.ResolvedHosts} {f : Wasm.Function}
    (services : HostServices) (tgt : TargetOracle)
    (art : HostedArtifact) (expSym : HostedExport)
    (init : TargetInit)
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    (selected : art.adapted.wasmModule.funcs[expSym.sourceIndex]? = some f)
    (hReady : (initializeInstance art init (services.externals tgt)).host.failure? = none)
    (out : TargetBehavior) :
    (hostedModel services).Behaves tgt art expSym init out ↔
      ∃ raw,
        TraceRuns (returnMachine (readInstance art init) (services.trap tgt)
            art.adapted.wasmModule hosts.env)
          hostedTrace hostedWorld
          (entryFrame (initializeInstance art init (services.externals tgt)) f init) raw ∧
        out = keepHost init (filterMapEvents (services.observe tgt) init.world raw) := by
  simp only [TargetModel.Behaves, hostedModel, instanceRuns, hReady, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, rawAt, resolved, selected]
  constructor
  · rintro ⟨_, ⟨raw, hRun, rfl⟩, rfl⟩; exact ⟨raw, hRun, rfl⟩
  · rintro ⟨raw, hRun, rfl⟩; exact ⟨_, ⟨raw, hRun, rfl⟩, rfl⟩

/-- Core of `general_behavior` parameterized directly over `art : HostedArtifact`,
using `WithinBudget` and `filterMapEvents` (`HostServices.observe : ... → Option Observed`),
requiring ONLY `Accepted` (ZERO `NoFault` / `checkOwnership`!). -/
private theorem general_behavior_core
    {mod : Spec.Module} {entry : Name}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    (art : HostedArtifact) (expSym : HostedExport)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    (selected : art.adapted.wasmModule.funcs[expSym.sourceIndex]? = some f)
    (hInitReady : (initializeInstance art init (services.externals tgt)).host.failure? = none)
    (hTrace : input.rt.trace = #[])
    (hArgs : Spec.EntryArgs mod entry input.args input.base)
    (hOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (st0 : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0
      (entryFrame (initializeInstance art init (services.externals tgt)) f init))
    (openObs : OpenStepObligations mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0
      (entryFrame (initializeInstance art init (services.externals tgt)) f init)) :
    (∃ (finalN : Nat) (finalRt : Spec.Runtime .bits32) (v : Spec.Value .bits32)
        (c : ConcreteValue) (am' : AddrMap) (finalStore : Wasm.Store Host),
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) finalN = .inr ⟨.ret v, [], finalRt⟩ ∧
      TraceRel Eq
        (finalStore.host.runtime.trace.filterMap (services.observe tgt))
        (publicObservedTrace mod finalRt.trace) ∧
      finalStore.host.runtime.world = finalRt.world ∧
      CacheView (instanceSlots art) am' finalRt.globals (readInstance art init finalStore) ∧
      (GenuineCaches mod oracle input.rt → GenuineCaches mod oracle finalRt) ∧
      am0.Extends am' ∧
      HeapRel tables finalRt.heap finalStore.host.runtime.heap am' ∧
      SpecValueRel am' c v ∧
      ∀ out, (hostedModel services).Behaves tgt art expSym init out ↔
        out = .terminates (finalStore.host.runtime.trace.filterMap (services.observe tgt))
          finalRt.world
          ⟨⟨⟨finalStore.host.runtime.heap, readInstance art init finalStore⟩, c⟩,
            init.hostAddrs⟩) ∨
    (∃ (finalN : Nat) (finalTr : Array (Spec.Event .bits32)) (finalWorld : Nat)
        (why : DefinedFailure) (finalTgtTr : Array ConcreteExternalEvent),
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) finalN =
        .inl (.definedFail finalTr finalWorld why) ∧
      TraceRel Eq
        (finalTgtTr.filterMap (services.observe tgt))
        (publicObservedTrace mod finalTr) ∧
      ∀ out, (hostedModel services).Behaves tgt art expSym init out ↔
        out = .definedFail (finalTgtTr.filterMap (services.observe tgt)) finalWorld why) ∨
    (∃ (srcN : Nat) (srcSt : Spec.State .bits32) (witness : ExhaustionWitness),
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) srcN = .inr srcSt ∧
      (budgetGuard → WithinBudget init.state.mem input.rt →
        (∀ n s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) n = .inr s →
          heapBytes s.rt.heap + traceBytes s.rt.trace ≤ floorBytes) → False) ∧
      (hostedModel services).ValidCut tgt art expSym init
        (publicObservedTrace mod srcSt.rt.trace) srcSt.rt.world witness ∧
      ∀ out, (hostedModel services).Behaves tgt art expSym init out ↔
        out = .exhausted (publicObservedTrace mod srcSt.rt.trace) srcSt.rt.world witness) ∨
    (∃ (faultN : Nat) (faultTr : Array (Spec.Event .bits32)),
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) faultN = .inl (.goesWrong faultTr) ∧
      (OrdinaryTraps (services.trap tgt) →
        TrapPreservesTrace (services.trap tgt) →
        ∀ out, (hostedModel services).Behaves tgt art expSym init out →
          Behavior.MatchesWrongPrefix Eq ((hostedModel services).ValidCut tgt art expSym init)
            out (publicObservedTrace mod faultTr))) ∨
    (∃ (tr : Array Observed) (w : Nat),
      SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input (.silentDiverges tr w) ∧
      ∀ out, (hostedModel services).Behaves tgt art expSym init out ↔
        out = .silentDiverges tr w) ∨
    (∃ (stream : Nat → Observed),
      SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input (.reacts stream) ∧
      ∀ out, (hostedModel services).Behaves tgt art expSym init out ↔
        out = .reacts stream) := by
  let store0 := initializeInstance art init (services.externals tgt)
  let initFrame := entryFrame store0 f init
  let stepper := returnMachine (readInstance art init) (services.trap tgt)
    art.adapted.wasmModule hosts.env
  have imported : ImportedCallObservationLaw art.adapted.wasmModule hosts.env :=
    resolvedImportedCallObservationLaw art.adaptedFromSource resolved
      (FirTalos.HostedRuntimeLaws.resolvedHostReturnLaw resolved)
  have law := targetTraceStepLaw (terminal := readReturn (readInstance art init))
    (classifyTrap := classifyHeapTrap (viewEvents id) (services.trap tgt)) imported
  let St := SimStateRel mod entry art tables hosts services oracle tgt
    caches closureCands CustomFrame budgetGuard input init am0 initFrame
  let Done :=
    Sum
      (Sum
        { p : Nat × Nat × Spec.Runtime .bits32 × Spec.Value .bits32 × ConcreteValue × AddrMap × Wasm.Store Host //
          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) p.1 = .inr ⟨.ret p.2.2.2.1, [], p.2.2.1⟩ ∧
          TraceRel Eq
            (p.2.2.2.2.2.2.host.runtime.trace.filterMap (services.observe tgt))
            (publicObservedTrace mod p.2.2.1.trace) ∧
          p.2.2.2.2.2.2.host.runtime.world = p.2.2.1.world ∧
          CacheView (instanceSlots art) p.2.2.2.2.2.1 p.2.2.1.globals (readInstance art init p.2.2.2.2.2.2) ∧
          (GenuineCaches mod oracle input.rt → GenuineCaches mod oracle p.2.2.1) ∧
          am0.Extends p.2.2.2.2.2.1 ∧
          HeapRel tables p.2.2.1.heap p.2.2.2.2.2.2.host.runtime.heap p.2.2.2.2.2.1 ∧
          SpecValueRel p.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.2.1 ∧
          atTime stepper initFrame p.2.1 =
            .inl (.terminates p.2.2.2.2.2.2.host.runtime.trace p.2.2.2.2.2.2.host.runtime.world
              ⟨⟨p.2.2.2.2.2.2.host.runtime.heap, readInstance art init p.2.2.2.2.2.2⟩,
                p.2.2.2.2.1⟩) }
        { d : Nat × Nat × Array (Spec.Event .bits32) × Nat × DefinedFailure × Array ConcreteExternalEvent //
          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) d.1 = .inl (.definedFail d.2.2.1 d.2.2.2.1 d.2.2.2.2.1) ∧
          TraceRel Eq
            (d.2.2.2.2.2.filterMap (services.observe tgt))
            (publicObservedTrace mod d.2.2.1) ∧
          atTime stepper initFrame d.2.1 =
            .inl (.definedFail d.2.2.2.2.2 d.2.2.2.1 d.2.2.2.2.1) })
      (Sum
        { q : Nat × Spec.State .bits32 × Nat × ExhaustionWitness × Array ConcreteExternalEvent × Nat //
          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) q.1 = .inr q.2.1 ∧
          TraceRel Eq
            (q.2.2.2.2.1.filterMap (services.observe tgt))
            (publicObservedTrace mod q.2.1.rt.trace) ∧
          q.2.2.2.2.2 = q.2.1.rt.world ∧
          (budgetGuard → WithinBudget init.state.mem input.rt →
            (∀ n s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) n = .inr s →
              heapBytes s.rt.heap + traceBytes s.rt.trace ≤ floorBytes) → False) ∧
          q.2.2.2.1.stepIndex = q.2.2.1 ∧
          (∃ cut : ValidCut (classifyHeapTrap (viewEvents id) (services.trap tgt))
              art.adapted.wasmModule hosts.env initFrame q.2.2.1,
            classifyHeapTrap (viewEvents id) (services.trap tgt) q.2.2.1 cut.trapStore =
              .exhausted q.2.2.2.2.1 q.2.2.2.2.2 q.2.2.2.1) ∧
          (∃ s, atTime stepper initFrame q.2.2.1 = .inr s) ∧
          atTime stepper initFrame (q.2.2.1 + 1) =
            .inl (.exhausted q.2.2.2.2.1 q.2.2.2.2.2 q.2.2.2.1) }
        { flt : Nat × Array (Spec.Event .bits32) × Nat × StructuredWasmState Host //
          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) flt.1 = .inl (.goesWrong flt.2.1) ∧
          atTime stepper initFrame flt.2.2.1 = .inr flt.2.2.2 ∧
          TraceRel Eq
            (flt.2.2.2.store.host.runtime.trace.filterMap (services.observe tgt))
            (publicObservedTrace mod flt.2.1) })
  let advance : Sum Done St → Sum Done St := fun s =>
    Sum.casesOn s (fun done => .inl done) (fun cur =>
      GeneralStepOutcome.casesOn (motive := fun _ => Sum Done St)
        (Classical.choice (general_step art accepted admissible resolved hArgs hOwned openObs cur))
        (fun fn' ft' frt fv fc fam fstore h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
          .inl (.inl (.inl ⟨(fn', ft', frt, fv, fc, fam, fstore), h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)))
        (fun fn' ft' ftr fw fwhy ftgt h1 h2 h3 =>
          .inl (.inl (.inr ⟨(fn', ft', ftr, fw, fwhy, ftgt), h1, h2, h3⟩)))
        (fun fAt wit cut hNo hIdx hCl hLv hSt =>
          .inl (.inr (.inl ⟨(cur.n, ⟨.code cur.sc cur.body, cur.sFrames, cur.rt⟩, fAt, wit,
            cur.store.host.runtime.trace, cur.store.host.runtime.world),
            cur.sourceAt, cur.traceRel, cur.worldEq, hNo, hIdx, ⟨cut, hCl⟩, hLv, hSt⟩)))
        (fun faultN faultTr hFault hTrEq =>
          .inl (.inr (.inr ⟨(faultN, faultTr, cur.time,
            ⟨cur.store, .running cur.ls (cur.prog ++ cur.outer), cur.curLabels ++ cur.restWasm⟩),
            hFault, cur.targetAt, hTrEq ▸ cur.traceRel⟩)))
        (fun faultN faultTr hFault time state atTarget trace =>
          .inl (.inr (.inr ⟨(faultN, faultTr, time, state), hFault, atTarget, trace⟩)))
        (fun cur' _ _ _ => .inr cur'))
  let seq : Nat → Sum Done St := fun k => Nat.rec (.inr st0) (fun _ acc => advance acc) k
  have hBehavesOfAtTime : ∀ {k b}, atTime stepper initFrame k = .inl b →
      ∀ out, (hostedModel services).Behaves tgt art expSym init out ↔
        out = keepHost init (filterMapEvents (services.observe tgt) init.world b) := by
    intro k b hStop out
    rw [hostedModel_behaves_iff services tgt art expSym init resolved selected hInitReady]
    constructor
    · rintro ⟨raw, hRun, rfl⟩
      have hEq : raw = b := TraceRuns.unique law hRun (.finite hStop)
      rw [hEq]
    · intro hEq; subst out; exact ⟨b, .finite hStop, rfl⟩
  rcases Classical.em (∃ (k : Nat) (done : Done), seq k = .inl done) with hStop | hNever
  · obtain ⟨_, done, _⟩ := hStop
    rcases done with
      (⟨⟨finalN, finalTime, finalRt, v, c, am', finalStore⟩,
        hSrc, hTr, hW, hC, hG, hExt, hHeap, hVal, hTerm⟩ |
       ⟨⟨finalN, finalTime, finalTr, finalW, why, finalTgtTr⟩, hSrc, hTr, hStopAt⟩) |
      (⟨⟨srcN, srcSt, failAt, witness, tgtTr, tgtW⟩, hSrcAt, hTrRel, hWEq, hNoRoom, hIdx, ⟨cut, hClass⟩, hLive, hStopAt⟩ |
       ⟨⟨faultN, faultTr, tTime, tSt⟩, hFault, hTAt, hTrRel⟩)
    · left
      refine ⟨finalN, finalRt, v, c, am', finalStore, hSrc, hTr, hW, hC, hG, hExt, hHeap, hVal, ?_⟩
      intro out
      rw [hBehavesOfAtTime hTerm out]
      simp only [filterMapEvents, keepHost]
      rw [hW]
    · right; left
      refine ⟨finalN, finalTr, finalW, why, finalTgtTr, hSrc, hTr, ?_⟩
      intro out
      rw [hBehavesOfAtTime hStopAt out]
      simp [filterMapEvents, keepHost]
    · right; right; left
      have hMapTr : tgtTr.filterMap (services.observe tgt) = publicObservedTrace mod srcSt.rt.trace :=
        Array.ext hTrRel.1 hTrRel.2
      rcases witness with ⟨res, op, stepIdx, req, room, lt⟩
      dsimp only at hIdx; subst stepIdx
      rw [hWEq] at hClass hStopAt
      refine ⟨srcN, srcSt, ⟨res, op, failAt, req, room, lt⟩, hSrcAt, hNoRoom, ?_, ?_⟩
      · refine ⟨hInitReady, ?_, ?_⟩
        · intro hosts' f' hRes hSel
          rw [resolved] at hRes; cases hRes
          rw [selected] at hSel; cases hSel
          exact hLive
        · exact ⟨hosts, f, tgtTr, resolved, selected, cut, hClass, hMapTr⟩
      · intro out
        rw [hBehavesOfAtTime hStopAt out]
        simp [filterMapEvents, keepHost, hMapTr]
    · -- Source faulted at `faultN` with trace `faultTr`: every target run extends `tSt`'s trace
      -- (which already matches `publicObservedTrace mod faultTr`), and any `.exhausted` run
      -- is a `ValidCut` under `OrdinaryTraps`!
      right; right; right; left
      refine ⟨faultN, faultTr, hFault, ?_⟩
      intro ordinary trapTrace out hBeh
      rw [hostedModel_behaves_iff services tgt art expSym init resolved selected hInitReady] at hBeh
      obtain ⟨raw, hRun, rfl⟩ := hBeh
      have hMapPre : (hostedTrace tSt).filterMap (services.observe tgt) = publicObservedTrace mod faultTr :=
        Array.ext hTrRel.1 hTrRel.2
      have mkPref : ∀ {tgtTr : Array ConcreteExternalEvent},
          (hostedTrace tSt).size ≤ tgtTr.size →
          (∀ i, i < (hostedTrace tSt).size → tgtTr[i]? = (hostedTrace tSt)[i]?) →
          TracePrefixRel (fun s e => e = s) (publicObservedTrace mod faultTr)
            (tgtTr.filterMap (services.observe tgt)) := by
        intro tgtTr hSz hAt
        rw [← hMapPre]
        exact filterMap_tracePrefix (services.observe tgt) hSz hAt
      have hAtTimeExt : ∀ {m sm}, tTime ≤ m → atTime stepper initFrame m = .inr sm →
          (hostedTrace tSt).size ≤ (hostedTrace sm).size ∧
          (∀ i, i < (hostedTrace tSt).size → (hostedTrace sm)[i]? = (hostedTrace tSt)[i]?) := by
        intro m sm hLe hAtM
        induction hLe generalizing sm with
        | refl => rw [hTAt] at hAtM; cases hAtM; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
        | @step k hLeK ih =>
            rw [atTime_succ] at hAtM
            cases hP : atTime stepper initFrame k with
            | inl _ => rw [hP] at hAtM; cases hAtM
            | inr sk =>
                rw [hP] at hAtM
                obtain ⟨hSz1, hAt1⟩ := ih hP
                obtain ⟨hSz2, hAt2, _⟩ := law k sk sm hAtM
                refine ⟨Nat.le_trans hSz1 hSz2, fun i hi => ?_⟩
                exact (hAt2 i (Nat.lt_of_lt_of_le hi hSz1)).trans (hAt1 i hi)
      cases hRun with
      | @finite k _ hStopK =>
          have hEx : ∃ m sm, atTime stepper initFrame m = .inr sm ∧ stepper m sm = .inl raw := by
            induction k with
            | zero => simp [atTime] at hStopK
            | succ m ih =>
                rw [atTime_succ] at hStopK
                cases hP : atTime stepper initFrame m with
                | inl _ => rw [hP] at hStopK; cases hStopK; exact ih hP
                | inr sm => rw [hP] at hStopK; exact ⟨m, sm, hP, hStopK⟩
          obtain ⟨m, sm, hAtM, hStepM⟩ := hEx
          have hLe : tTime ≤ m := by
            apply Nat.le_of_not_lt; intro hLt
            have hSt := stopped (by rw [atTime_succ, hAtM]; exact hStepM :
              atTime stepper initFrame (m + 1) = .inl raw) hLt
            rw [hTAt] at hSt; cases hSt
          obtain ⟨hSz1, hAt1⟩ := hAtTimeExt hLe hAtM
          have hStopExt := returnMachine_stop_extends_trace art.adaptedFromSource resolved trapTrace hStepM
          cases raw with
          | terminates tr w r =>
              simp only [Behavior.finiteTrace?] at hStopExt
              have hPref := mkPref (Nat.le_trans hSz1 hStopExt.1) fun i hi =>
                (hStopExt.2 i (Nat.lt_of_lt_of_le hi hSz1)).trans (hAt1 i hi)
              simpa [filterMapEvents, keepHost, Behavior.MatchesWrongPrefix] using hPref
          | definedFail tr w why =>
              simp only [Behavior.finiteTrace?] at hStopExt
              have hPref := mkPref (Nat.le_trans hSz1 hStopExt.1) fun i hi =>
                (hStopExt.2 i (Nat.lt_of_lt_of_le hi hSz1)).trans (hAt1 i hi)
              simpa [filterMapEvents, keepHost, Behavior.MatchesWrongPrefix] using hPref
          | silentDiverges tr w =>
              simp only [Behavior.finiteTrace?] at hStopExt
              have hPref := mkPref (Nat.le_trans hSz1 hStopExt.1) fun i hi =>
                (hStopExt.2 i (Nat.lt_of_lt_of_le hi hSz1)).trans (hAt1 i hi)
              simpa [filterMapEvents, keepHost, Behavior.MatchesWrongPrefix] using hPref
          | goesWrong tr =>
              simp only [Behavior.finiteTrace?] at hStopExt
              have hPref := mkPref (Nat.le_trans hSz1 hStopExt.1) fun i hi =>
                (hStopExt.2 i (Nat.lt_of_lt_of_le hi hSz1)).trans (hAt1 i hi)
              simpa [filterMapEvents, keepHost, Behavior.MatchesWrongPrefix] using hPref
          | exhausted tr w wit =>
              simp only [Behavior.finiteTrace?] at hStopExt
              have hPref := mkPref (Nat.le_trans hSz1 hStopExt.1) fun i hi =>
                (hStopExt.2 i (Nat.lt_of_lt_of_le hi hSz1)).trans (hAt1 i hi)
              have hVC := target_exhausted_validCut services tgt art expSym init
                resolved selected hInitReady ordinary hStopK
              simpa [filterMapEvents, keepHost, Behavior.MatchesWrongPrefix] using ⟨hVC, Or.inr hPref⟩
          | reacts _ => simp [Behavior.finiteTrace?] at hStopExt
      | @infinite states _ hPath hOut =>
          cases raw with
          | silentDiverges tr w =>
              obtain ⟨cut, hCut⟩ := hOut
              let m := max cut tTime
              obtain ⟨hTrM, _⟩ := hCut m (Nat.le_max_left _ _)
              obtain ⟨hSz1, hAt1⟩ := hAtTimeExt (Nat.le_max_right cut tTime) (hPath.atTime_eq m)
              rw [hTrM] at hSz1 hAt1
              simpa [filterMapEvents, keepHost, Behavior.MatchesWrongPrefix] using mkPref hSz1 hAt1
          | reacts events =>
              obtain ⟨hEmitsAt, _⟩ := hOut
              have hAtT : states tTime = tSt := Sum.inr.inj ((hPath.atTime_eq tTime).symm.trans hTAt)
              rw [← hMapPre]
              exact filterMapEvents_matchesPrefix init ((hostedModel services).ValidCut tgt art expSym init)
                (services.observe tgt) (fun i hi => by
                  have hEv := hEmitsAt tTime i (by rw [hAtT]; exact hi)
                  rw [hAtT] at hEv; exact hEv)
          | terminates _ _ _ => cases hOut
          | definedFail _ _ _ => cases hOut
          | goesWrong _ => cases hOut
          | exhausted _ _ _ => cases hOut
  · -- Infinite execution: classify into silent divergence vs reactive stream!
    have hAlive : ∀ k, ∃ cur : St, seq k = .inr cur := by
      intro k
      cases hK : seq k with
      | inl d => exact False.elim (hNever ⟨k, d, hK⟩)
      | inr cur => exact ⟨cur, rfl⟩
    let S : Nat → St := fun k => (hAlive k).choose
    have hSeqS : ∀ k, seq k = .inr (S k) := fun k => (hAlive k).choose_spec
    have hStepProg : ∀ k, (S k).n < (S (k + 1)).n ∧ (S k).time ≤ (S (k + 1)).time ∧
        ((S k).time < (S (k + 1)).time ∨ sizeOf (S (k + 1)).body < sizeOf (S k).body) := by
      intro k
      have hNextEq : advance (seq k) = seq (k + 1) := rfl
      rw [hSeqS k, hSeqS (k + 1)] at hNextEq
      dsimp only [advance] at hNextEq
      cases hOut : Classical.choice (general_step art accepted admissible resolved
          hArgs hOwned openObs (S k)) with
      | topReturn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hOut] at hNextEq; cases hNextEq
      | definedFail _ _ _ _ _ _ _ _ _ => rw [hOut] at hNextEq; cases hNextEq
      | exhaustion _ _ _ _ _ _ _ _ => rw [hOut] at hNextEq; cases hNextEq
      | sourceFault _ _ _ _ | sourceFaultAfter _ _ _ _ _ _ _ =>
          rw [hOut] at hNextEq; cases hNextEq
      | next cur' hN hTGe hProg =>
          rw [hOut] at hNextEq
          have hEq : cur' = S (k + 1) := Sum.inr.inj hNextEq
          subst cur'; exact ⟨hN, hTGe, hProg⟩
    have hNGe : ∀ k, k ≤ (S k).n := by
      intro k; induction k with
      | zero => omega
      | succ k ih => have := (hStepProg k).1; omega
    have hSrcLive : ∀ m, ∃ s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) m = .inr s := by
      intro m
      cases hM : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) m with
      | inr s => exact ⟨s, rfl⟩
      | inl b =>
          have hSt := spec_stopped hM (hNGe m)
          rw [(S m).sourceAt] at hSt; cases hSt
    let sStates : Nat → Spec.State .bits32 := fun m => (hSrcLive m).choose
    have hSAt : ∀ m, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) m = .inr (sStates m) :=
      fun m => (hSrcLive m).choose_spec
    have hSPath : Spec.Path mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) sStates := by
      refine ⟨(Sum.inr.inj (hSAt 0)).symm, fun m => ?_⟩
      have h1 := hSAt (m + 1); rw [Spec.atTime, hSAt m] at h1; exact h1
    have hTimeStrictlyIncreases : ∀ k, ∃ k', k < k' ∧ (S k).time < (S k').time := by
      intro k
      suffices h : ∀ (sz : Nat) (j : Nat), sizeOf (S j).body = sz →
          ∃ k', j < k' ∧ (S j).time < (S k').time from h _ k rfl
      intro sz; induction sz using Nat.strongRecOn with
      | ind sz ih =>
          intro j hSz
          rcases (hStepProg j).2.2 with hTLt | hBodyLt
          · exact ⟨j + 1, Nat.lt_succ_self j, hTLt⟩
          · obtain ⟨k', hGt, hTLt'⟩ := ih (sizeOf (S (j + 1)).body) (hSz ▸ hBodyLt) (j + 1) rfl
            exact ⟨k', by omega, Nat.lt_of_le_of_lt (hStepProg j).2.1 hTLt'⟩
    have hTimeUnbounded : ∀ t, ∃ k, t ≤ (S k).time := by
      intro t; induction t with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ t ih =>
          obtain ⟨k, hk⟩ := ih
          obtain ⟨k', _, hLt⟩ := hTimeStrictlyIncreases k
          exact ⟨k', by omega⟩
    have hTimeMono : ∀ {a b}, a ≤ b → (S a).time ≤ (S b).time := by
      intro a b hLe
      induction hLe with
      | refl => exact Nat.le_refl _
      | @step j _ ih => exact Nat.le_trans ih (hStepProg j).2.1
    have hTgtLive : ∀ t, ∃ s, atTime stepper initFrame t = .inr s := by
      intro t
      cases hT : atTime stepper initFrame t with
      | inr s => exact ⟨s, rfl⟩
      | inl b =>
          obtain ⟨k, hk⟩ := hTimeUnbounded t
          have hSt := GenericTargetMachine.stopped hT hk
          rw [(S k).targetAt] at hSt; cases hSt
    let tStates : Nat → StructuredWasmState Host := fun t => (hTgtLive t).choose
    have hTAt : ∀ t, atTime stepper initFrame t = .inr (tStates t) := fun t => (hTgtLive t).choose_spec
    have hTPath : GenericTargetMachine.Path stepper initFrame tStates := by
      refine ⟨(Sum.inr.inj (hTAt 0)).symm, fun t => ?_⟩
      have h1 := hTAt (t + 1); rw [atTime_succ, hTAt t] at h1; exact h1
    have hSAtK : ∀ k, sStates (S k).n = ⟨.code (S k).sc (S k).body, (S k).sFrames, (S k).rt⟩ :=
      fun k => Sum.inr.inj ((hSAt (S k).n).symm.trans (S k).sourceAt)
    have hTAtK : ∀ k, tStates (S k).time = ⟨(S k).store, .running (S k).ls ((S k).prog ++ (S k).outer),
        (S k).curLabels ++ (S k).restWasm⟩ :=
      fun k => Sum.inr.inj ((hTAt (S k).time).symm.trans (S k).targetAt)
    have hCheckpointTr : ∀ k,
        (hostedTrace (tStates (S k).time)).filterMap (services.observe tgt) =
          publicObservedTrace mod (sStates (S k).n).rt.trace ∧
        hostedWorld (tStates (S k).time) = (sStates (S k).n).rt.world := by
      intro k
      rw [hTAtK k, hSAtK k]
      exact ⟨Array.ext (S k).traceRel.1 (S k).traceRel.2, (S k).worldEq⟩
    obtain ⟨rawSrc, hSrcRuns⟩ := hSPath.outcome
    obtain ⟨rawTgt, hTgtOut⟩ := traceOutcome_total hTPath hostedTrace hostedWorld law
    have hTgtRuns : TraceRuns stepper hostedTrace hostedWorld initFrame rawTgt :=
      .infinite hTPath hTgtOut
    have hTgtUnique : ∀ out, (hostedModel services).Behaves tgt art expSym init out ↔
        out = keepHost init (filterMapEvents (services.observe tgt) init.world rawTgt) := by
      intro out
      rw [hostedModel_behaves_iff services tgt art expSym init resolved selected hInitReady]
      constructor
      · rintro ⟨r, hR, rfl⟩
        have hEq := TraceRuns.unique law hR hTgtRuns; rw [hEq]
      · intro hEq; subst out; exact ⟨rawTgt, hTgtRuns, rfl⟩
    -- Shared helper: whenever target's projected trace stabilizes at `obsTr` from checkpoint `k0`
    -- with `obsW = (sStates (S k0).n).rt.world`, source silently diverges at `(obsTr, obsW)`.
    have hSrcSilentOfStable : ∀ (k0 : Nat) (obsTr : Array Observed) (obsW : Nat),
        (∀ k, k0 ≤ k → (hostedTrace (tStates (S k).time)).filterMap (services.observe tgt) = obsTr) →
        obsW = (sStates (S k0).n).rt.world →
        SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input (.silentDiverges obsTr obsW) := by
      intro k0 obsTr obsW hObsStable hWEq0
      have hTrEq0 : obsTr = publicObservedTrace mod (sStates (S k0).n).rt.trace :=
        (hObsStable k0 (Nat.le_refl _)).symm.trans (hCheckpointTr k0).1
      have hPubStable : ∀ m, (S k0).n ≤ m →
          Spec.publicTrace mod (sStates m).rt.trace = Spec.publicTrace mod (sStates (S k0).n).rt.trace ∧
          (sStates m).rt.world = (sStates (S k0).n).rt.world := by
        intro m hm
        have hExK : ∃ k, k0 ≤ k ∧ m ≤ (S k).n :=
          ⟨max k0 m, Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_right _ _) (hNGe _)⟩
        obtain ⟨k, hKGe, hMLeK⟩ := hExK
        have hSamePubK : publicObservedTrace mod (sStates (S k).n).rt.trace =
            publicObservedTrace mod (sStates (S k0).n).rt.trace := by
          rw [← (hCheckpointTr k).1, hObsStable k hKGe, hTrEq0]
        have hSzEqK : (Spec.publicTrace mod (sStates (S k).n).rt.trace).size =
            (Spec.publicTrace mod (sStates (S k0).n).rt.trace).size := by
          have := congrArg Array.size hSamePubK
          simpa [publicObservedTrace] using this
        obtain ⟨_, _, hSz1, hAt1, hW1⟩ := spec_atTime_trace_prefix hm (hSAt (S k0).n) (hSAt m)
        obtain ⟨_, _, hSz2, _, _⟩ := spec_atTime_trace_prefix hMLeK (hSAt m) (hSAt (S k).n)
        have hSzM : (Spec.publicTrace mod (sStates m).rt.trace).size =
            (Spec.publicTrace mod (sStates (S k0).n).rt.trace).size := by omega
        refine ⟨Array.ext hSzM fun i hi1 hi2 => ?_, hW1 hSzM⟩
        have hEqOpt := hAt1 i hi2
        rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2] at hEqOpt
        exact Option.some.inj hEqOpt
      cases hSrcRuns with
      | finite hFin => rw [hSAt _] at hFin; cases hFin
      | @silent sStates' sTr sW hPath' hSettleS =>
          have hSameS : sStates' = sStates := funext fun m =>
            Sum.inr.inj ((hPath'.atTime_eq m).symm.trans (hSAt m))
          subst hSameS
          obtain ⟨cutS, hCutS⟩ := hSettleS
          let m := max cutS (S k0).n
          obtain ⟨hTrM, hWM⟩ := hCutS m (Nat.le_max_left _ _)
          obtain ⟨hPubM, hWorldM⟩ := hPubStable m (Nat.le_max_right _ _)
          refine ⟨hTrace, .silentDiverges sTr sW, .silent hSPath ⟨cutS, hCutS⟩, ?_⟩
          dsimp only
          congr 1
          · rw [hTrEq0, publicObservedTrace, ← hPubM, hTrM]
          · rw [← hWM, hWorldM, ← hWEq0]
      | @reactive sStates' sEvents hPath' hEmits =>
          have hSameS : sStates' = sStates := funext fun m =>
            Sum.inr.inj ((hPath'.atTime_eq m).symm.trans (hSAt m))
          subst hSameS
          have hNotInf : ¬ Spec.InfinitelyPublic mod sEvents := by
            intro hInf
            obtain ⟨j, hJGe, hJPub⟩ := hInf (sStates (S k0).n).rt.trace.size
            obtain ⟨m, hMLt⟩ := hEmits.2 j
            let m' := max m (S k0).n
            have hM'Lt : j < (sStates m').rt.trace.size := by
              obtain ⟨hLe, _⟩ := spec_atTime_trace_prefix (Nat.le_max_left m (S k0).n) (hSAt m) (hSAt m')
              omega
            obtain ⟨hTrLe, hTrAt, _, _, _⟩ := spec_atTime_trace_prefix (Nat.le_max_right m (S k0).n)
              (hSAt (S k0).n) (hSAt m')
            have hSplit : (sStates m').rt.trace =
                (sStates (S k0).n).rt.trace ++ (sStates m').rt.trace.extract (sStates (S k0).n).rt.trace.size (sStates m').rt.trace.size := by
              have hPref0 : (sStates (S k0).n).rt.trace =
                  (sStates m').rt.trace.extract 0 (sStates (S k0).n).rt.trace.size := by
                apply Array.ext
                · simp [Array.size_extract, hTrLe]
                · intro idx h1 h2
                  simp only [Array.getElem_extract, Nat.zero_add]
                  have hLtM : idx < (sStates m').rt.trace.size := by omega
                  have := hTrAt idx h1
                  rw [Array.getElem?_eq_getElem hLtM, Array.getElem?_eq_getElem h1] at this
                  exact (Option.some.inj this).symm
              conv_rhs => lhs; rw [hPref0]
              rw [Array.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
                Nat.max_eq_right hTrLe, Array.extract_size]
            have hJInSuf : sEvents j ∈ (sStates m').rt.trace.extract (sStates (S k0).n).rt.trace.size (sStates m').rt.trace.size := by
              have hAtJ := hEmits.1 m' j hM'Lt
              rw [Array.getElem?_eq_getElem hM'Lt] at hAtJ
              have hEqJ : (sStates m').rt.trace[j]'hM'Lt = sEvents j := Option.some.inj hAtJ
              refine Array.mem_iff_getElem.mpr ⟨j - (sStates (S k0).n).rt.trace.size, ?_, ?_⟩
              · simp [Array.size_extract]; omega
              · rw [Array.getElem_extract]; simp [Nat.add_sub_cancel' hJGe, hEqJ]
            have hFiltSufPos : 0 < ((sStates m').rt.trace.extract (sStates (S k0).n).rt.trace.size (sStates m').rt.trace.size |>.filter (Spec.isPublic mod)).size := by
              have hMem := Array.mem_filter.mpr ⟨hJInSuf, hJPub⟩
              cases hSz : ((sStates m').rt.trace.extract (sStates (S k0).n).rt.trace.size (sStates m').rt.trace.size |>.filter (Spec.isPublic mod)).size with
              | zero => have hEmp := Array.eq_empty_of_size_eq_zero hSz; rw [hEmp] at hMem; simp at hMem
              | succ _ => omega
            have hPubEqM' := (hPubStable m' (Nat.le_max_right _ _)).1
            have hSzEq := congrArg Array.size hPubEqM'
            unfold Spec.publicTrace at hSzEq
            rw [hSplit, Array.filter_append Array.size_append, Array.size_append] at hSzEq
            omega
          obtain ⟨cut, hNoAfter, _, hPubEq⟩ := Spec.publicBehavior_silent input.rt.world hNotInf
          have hExM : ∃ m, (S k0).n ≤ m ∧ cut ≤ (sStates m).rt.trace.size := by
            cases cut with
            | zero => exact ⟨(S k0).n, Nat.le_refl _, Nat.zero_le _⟩
            | succ c =>
                obtain ⟨m, hm⟩ := hEmits.2 c
                refine ⟨max m (S k0).n, Nat.le_max_right _ _, ?_⟩
                obtain ⟨hLe, _⟩ := spec_atTime_trace_prefix (Nat.le_max_left m (S k0).n) (hSAt m) (hSAt (max m (S k0).n))
                omega
          obtain ⟨m, hmGe, hCutLe⟩ := hExM
          have hPrefEq : Spec.publicPrefix mod sEvents cut = Spec.publicTrace mod (sStates m).rt.trace := by
            have hOfFn : Array.ofFn (fun i : Fin cut => sEvents i) = (sStates m).rt.trace.extract 0 cut := by
              apply Array.ext
              · simp [Array.size_extract, hCutLe]
              · intro i h1 h2
                simp only [Array.getElem_ofFn, Array.getElem_extract, Nat.zero_add]
                have hLtM : i < (sStates m).rt.trace.size := by simp at h1; omega
                have hE := hEmits.1 m i hLtM
                rw [Array.getElem?_eq_getElem hLtM] at hE
                exact (Option.some.inj hE).symm
            have hSplitM : (sStates m).rt.trace =
                (sStates m).rt.trace.extract 0 cut ++ (sStates m).rt.trace.extract cut (sStates m).rt.trace.size := by
              rw [Array.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
                Nat.max_eq_right hCutLe, Array.extract_size]
            have hSufNoPub : ((sStates m).rt.trace.extract cut (sStates m).rt.trace.size).filter (Spec.isPublic mod) = #[] := by
              apply Array.eq_empty_of_size_eq_zero
              by_contra hPos
              have hGt : 0 < (((sStates m).rt.trace.extract cut (sStates m).rt.trace.size).filter (Spec.isPublic mod)).size :=
                Nat.pos_of_ne_zero hPos
              obtain ⟨hIn, hPub⟩ := Array.mem_filter.mp (Array.getElem_mem hGt)
              obtain ⟨idx, hIdxLt, hIdxEq⟩ := Array.mem_iff_getElem.mp hIn
              rw [Array.getElem_extract] at hIdxEq
              have hFullLt : cut + idx < (sStates m).rt.trace.size := by simp [Array.size_extract] at hIdxLt; omega
              have hE := hEmits.1 m (cut + idx) hFullLt
              rw [Array.getElem?_eq_getElem hFullLt, hIdxEq] at hE
              have hSEq : sEvents (cut + idx) = _ := (Option.some.inj hE).symm
              rw [← hSEq] at hPub
              exact Bool.false_ne_true ((hNoAfter (cut + idx) (Nat.le_add_right _ _)).symm.trans hPub)
            unfold Spec.publicPrefix Spec.publicTrace
            rw [hOfFn]
            conv_rhs => rw [hSplitM]
            rw [Array.filter_append Array.size_append, hSufNoPub, Array.append_empty]
          have hWorldCut : Spec.worldAt input.rt.world sEvents cut = (sStates m).rt.world := by
            have hFindR : ∃ r ≤ m, (sStates r).rt.trace.size = cut := by
              have h0 : (sStates 0).rt.trace.size = 0 := by rw [hSPath.start]; exact hTrace ▸ rfl
              have go : ∀ k, cut ≤ (sStates k).rt.trace.size → ∃ r ≤ k, (sStates r).rt.trace.size = cut := by
                intro k; induction k with
                | zero => intro h; rw [h0] at h; exact ⟨0, Nat.le_refl _, by omega⟩
                | succ k' ih =>
                    intro hLe
                    rcases Spec.step_records (hSPath.follows k') with ⟨hTrEq, _⟩ | ⟨e, hPush, _⟩
                    · rw [hTrEq] at hLe
                      obtain ⟨r, hr, hEq⟩ := ih hLe
                      exact ⟨r, Nat.le_succ_of_le hr, hEq⟩
                    · rw [hPush, Array.size_push] at hLe
                      by_cases hHit : (sStates k').rt.trace.size + 1 = cut
                      · exact ⟨k' + 1, Nat.le_refl _, by rw [hPush, Array.size_push, hHit]⟩
                      · obtain ⟨r, hr, hEq⟩ := ih (by omega)
                        exact ⟨r, Nat.le_succ_of_le hr, hEq⟩
              exact go m hCutLe
            obtain ⟨r, hRLeM, hRSz⟩ := hFindR
            have hWorldAtR : Spec.worldAt input.rt.world sEvents cut = (sStates r).rt.world := by
              cases cut with
              | zero =>
                  simp only [Spec.worldAt]
                  have h0 : (sStates 0).rt.trace.size = 0 := by rw [hSPath.start]; exact hTrace ▸ rfl
                  have hPub0 : (Spec.publicTrace mod (sStates r).rt.trace).size =
                      (Spec.publicTrace mod (sStates 0).rt.trace).size := by
                    rw [Array.eq_empty_of_size_eq_zero hRSz, Array.eq_empty_of_size_eq_zero h0]
                  have hW0 := (spec_atTime_trace_prefix (Nat.zero_le r) (hSAt 0) (hSAt r)).2.2.2.2 hPub0
                  rw [hW0, hSPath.start]; rfl
              | succ c =>
                  have hLastPush : ∃ r0 < r, (sStates r0).rt.trace.size = c ∧
                      (sStates (r0 + 1)).rt.trace.size = c + 1 := by
                    have h0 : (sStates 0).rt.trace.size = 0 := by rw [hSPath.start]; exact hTrace ▸ rfl
                    have go : ∀ k, (sStates k).rt.trace.size = c + 1 →
                        ∃ r0 < k, (sStates r0).rt.trace.size = c ∧ (sStates (r0 + 1)).rt.trace.size = c + 1 := by
                      intro k; induction k with
                      | zero => omega
                      | succ k' ih =>
                          intro hSz
                          rcases Spec.step_records (hSPath.follows k') with ⟨hTrEq, _⟩ | ⟨e, hPush, _⟩
                          · rw [hTrEq] at hSz
                            obtain ⟨r0, hr0, h1, h2⟩ := ih hSz
                            exact ⟨r0, Nat.lt_succ_of_lt hr0, h1, h2⟩
                          · rw [hPush, Array.size_push] at hSz
                            exact ⟨k', Nat.lt_succ_self _, by omega, by rw [hPush, Array.size_push]; omega⟩
                    exact go r hRSz
                  obtain ⟨r0, hR0Lt, hSzR0, hSzR01⟩ := hLastPush
                  rcases Spec.step_records (hSPath.follows r0) with ⟨hTrEq, _⟩ | ⟨e, hPush, hWE⟩
                  · rw [hTrEq] at hSzR01; omega
                  · have hEvC := hEmits.1 (r0 + 1) c (by omega)
                    simp only [hPush, Array.getElem?_push, hSzR0, ↓reduceIte, Option.some.injEq] at hEvC
                    subst e
                    have hPubSame : (Spec.publicTrace mod (sStates r).rt.trace).size =
                        (Spec.publicTrace mod (sStates (r0 + 1)).rt.trace).size := by
                      obtain ⟨_, hAt, _, _, _⟩ := spec_atTime_trace_prefix hR0Lt (hSAt (r0 + 1)) (hSAt r)
                      have hSameTr : (sStates r).rt.trace = (sStates (r0 + 1)).rt.trace := by
                        apply Array.ext (by omega)
                        intro i hi1 hi2
                        have := hAt i hi2
                        rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2] at this
                        exact Option.some.inj this
                      rw [hSameTr]
                    have hWStay := (spec_atTime_trace_prefix hR0Lt (hSAt (r0 + 1)) (hSAt r)).2.2.2.2 hPubSame
                    simp only [Spec.worldAt, hWStay, hWE]
            have hPubRM : (Spec.publicTrace mod (sStates m).rt.trace).size =
                (Spec.publicTrace mod (sStates r).rt.trace).size := by
              obtain ⟨_, hAtRM, _, _, _⟩ := spec_atTime_trace_prefix hRLeM (hSAt r) (hSAt m)
              have hREqExt : (sStates r).rt.trace = (sStates m).rt.trace.extract 0 cut := by
                apply Array.ext (by simp [Array.size_extract, hRSz, hCutLe])
                intro i h1 h2
                simp only [Array.getElem_extract, Nat.zero_add]
                have hLtM : i < (sStates m).rt.trace.size := by omega
                have := hAtRM i h1
                rw [Array.getElem?_eq_getElem hLtM, Array.getElem?_eq_getElem h1] at this
                exact (Option.some.inj this).symm
              have hOfFn : Array.ofFn (fun i : Fin cut => sEvents i) = (sStates r).rt.trace := by
                rw [hREqExt]
                apply Array.ext (by simp [Array.size_extract, hCutLe])
                intro i h1 h2
                simp only [Array.getElem_ofFn, Array.getElem_extract, Nat.zero_add]
                have hLtM : i < (sStates m).rt.trace.size := by simp at h1; omega
                have hE := hEmits.1 m i hLtM
                rw [Array.getElem?_eq_getElem hLtM] at hE
                exact (Option.some.inj hE).symm
              rw [← hPrefEq]; unfold Spec.publicPrefix; rw [hOfFn]
            have hWRM := (spec_atTime_trace_prefix hRLeM (hSAt r) (hSAt m)).2.2.2.2 hPubRM
            rw [hWorldAtR, hWRM]
          obtain ⟨hPubM, hWorldM⟩ := hPubStable m hmGe
          refine ⟨hTrace, .reacts sEvents, .reactive hSPath hEmits, ?_⟩
          dsimp only
          rw [hPubEq]
          simp only [mapEvents, Behavior.silentDiverges.injEq]
          refine ⟨?_, by rw [hWorldCut, hWorldM, ← hWEq0]⟩
          rw [hTrEq0, publicObservedTrace, ← hPubM, ← hPrefEq]
    -- Compare the infinite outcomes of `tStates` and `sStates`!
    cases rawTgt with
    | terminates _ _ _ | definedFail _ _ _ | goesWrong _ | exhausted _ _ _ => cases hTgtOut
    | silentDiverges tgtTr tgtW =>
        obtain ⟨cutT, hSettleT⟩ := hTgtOut
        obtain ⟨k0, hk0⟩ := hTimeUnbounded cutT
        have hT0 := hSettleT (S k0).time hk0
        have hSrcSilent := hSrcSilentOfStable k0 (tgtTr.filterMap (services.observe tgt)) tgtW
          (fun k hKGe => by rw [(hSettleT (S k).time (Nat.le_trans hk0 (hTimeMono hKGe))).1])
          (by rw [← hT0.2]; exact (hCheckpointTr k0).2)
        right; right; right; right; left
        refine ⟨tgtTr.filterMap (services.observe tgt), tgtW, hSrcSilent, ?_⟩
        intro out
        rw [hTgtUnique out]
        simp [filterMapEvents, keepHost]
    | reacts tgtEvents =>
        by_cases hInfT : InfinitelyObserved (services.observe tgt) tgtEvents
        · -- Target emits infinitely many visible observations (`observedStream hInfT`)!
          have hObsEmits := pathEmits_observed (observe := services.observe tgt) hTgtOut hInfT
          have hSrcPubUnb : ∀ i, ∃ k, i < (Spec.publicTrace mod (sStates (S k).n).rt.trace).size := by
            intro i
            obtain ⟨t, ht⟩ := hObsEmits.2 i
            obtain ⟨k, hk⟩ := hTimeUnbounded t
            have hExt := hTPath.extendsTrace hostedTrace hostedWorld law hk
            have hPref := filterMap_tracePrefix (services.observe tgt) hExt.1 hExt.2.1
            have hSzEq : ((hostedTrace (tStates (S k).time)).filterMap (services.observe tgt)).size =
                (Spec.publicTrace mod (sStates (S k).n).rt.trace).size := by
              have := congrArg Array.size (hCheckpointTr k).1
              simpa [publicObservedTrace] using this
            have hLe := hPref.1
            dsimp only at ht
            exact ⟨k, by omega⟩
          have hSrcReacts : SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input
              (.reacts (observedStream hInfT)) := by
            cases hSrcRuns with
            | finite hFin => rw [hSAt _] at hFin; cases hFin
            | @silent sStates' sTr sW hPath' hSettleS =>
                have hSameS : sStates' = sStates := funext fun m =>
                  Sum.inr.inj ((hPath'.atTime_eq m).symm.trans (hSAt m))
                subst hSameS
                obtain ⟨cutS, hCutS⟩ := hSettleS
                obtain ⟨k, hk⟩ := hSrcPubUnb (Spec.publicTrace mod sTr).size
                let m := max cutS (S k).n
                obtain ⟨hTrM, _⟩ := hCutS m (Nat.le_max_left _ _)
                obtain ⟨_, _, hPubLe, _, _⟩ := spec_atTime_trace_prefix (Nat.le_max_right cutS (S k).n)
                  (hSAt (S k).n) (hSAt m)
                rw [hTrM] at hPubLe; omega
            | @reactive sStates' sEvents hPath' hEmits =>
                have hSameS : sStates' = sStates := funext fun m =>
                  Sum.inr.inj ((hPath'.atTime_eq m).symm.trans (hSAt m))
                subst hSameS
                have hInfS : Spec.InfinitelyPublic mod sEvents := by
                  intro bound
                  obtain ⟨k, hk⟩ := hSrcPubUnb bound
                  by_contra hNone
                  push Not at hNone
                  have hNoAfter : ∀ i, bound ≤ i → Spec.isPublic mod (sEvents i) = false := by
                    intro i hi
                    cases h : Spec.isPublic mod (sEvents i) with
                    | false => rfl
                    | true => exact False.elim (hNone i hi h)
                  have hBoundSz : (Spec.publicTrace mod (sStates (S k).n).rt.trace).size ≤ bound := by
                    let tr := (sStates (S k).n).rt.trace
                    by_cases hSmall : tr.size ≤ bound
                    · exact Nat.le_trans Array.size_filter_le hSmall
                    · have hSplit : tr = tr.extract 0 bound ++ tr.extract bound tr.size := by
                        rw [Array.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
                          Nat.max_eq_right (Nat.le_of_not_ge hSmall), Array.extract_size]
                      have hSufEmpty : (tr.extract bound tr.size).filter (Spec.isPublic mod) = #[] := by
                        apply Array.eq_empty_of_size_eq_zero
                        by_contra hPos
                        have hGt : 0 < ((tr.extract bound tr.size).filter (Spec.isPublic mod)).size := Nat.pos_of_ne_zero hPos
                        obtain ⟨hIn, hPub⟩ := Array.mem_filter.mp (Array.getElem_mem hGt)
                        obtain ⟨idx, hIdxLt, hIdxEq⟩ := Array.mem_iff_getElem.mp hIn
                        rw [Array.getElem_extract] at hIdxEq
                        have hFullLt : bound + idx < tr.size := by simp [Array.size_extract] at hIdxLt; omega
                        have hE := hEmits.1 (S k).n (bound + idx) hFullLt
                        rw [Array.getElem?_eq_getElem hFullLt, hIdxEq] at hE
                        have hSEq : sEvents (bound + idx) = _ := (Option.some.inj hE).symm
                        rw [← hSEq] at hPub
                        exact Bool.false_ne_true ((hNoAfter (bound + idx) (Nat.le_add_right _ _)).symm.trans hPub)
                      change (Array.filter (Spec.isPublic mod) tr).size ≤ bound
                      rw [hSplit, Array.filter_append Array.size_append, hSufEmpty, Array.append_empty]
                      exact Nat.le_trans Array.size_filter_le (by simp [Array.size_extract])
                  omega
                refine ⟨hTrace, .reacts sEvents, .reactive hSPath hEmits, ?_⟩
                dsimp only
                rw [Spec.publicBehavior_reacts _ hInfS]
                simp only [mapEvents, Behavior.reacts.injEq]
                funext i
                obtain ⟨k, hk⟩ := hSrcPubUnb i
                have hObsSz : i < ((hostedTrace (tStates (S k).time)).filterMap (services.observe tgt)).size := by
                  have hSzK := congrArg Array.size (hCheckpointTr k).1
                  simpa [publicObservedTrace, hSzK] using hk
                have hTgtI : ((hostedTrace (tStates (S k).time)).filterMap (services.observe tgt))[i]? =
                    some (observedStream hInfT i) :=
                  hObsEmits.1 (S k).time i hObsSz
                have hPubI : (publicObservedTrace mod (sStates (S k).n).rt.trace)[i]? =
                    some (observedStream hInfT i) := by
                  rw [← (hCheckpointTr k).1]; exact hTgtI
                have hOfFn : (sStates (S k).n).rt.trace =
                    Array.ofFn (fun j : Fin (sStates (S k).n).rt.trace.size => sEvents j) := by
                  apply Array.ext (by simp)
                  intro j h1 h2
                  simp only [Array.getElem_ofFn]
                  have hE := hEmits.1 (S k).n j h1
                  rw [Array.getElem?_eq_getElem h1] at hE
                  exact Option.some.inj hE
                have hPref : Spec.publicPrefix mod sEvents (sStates (S k).n).rt.trace.size =
                    Spec.publicTrace mod (sStates (S k).n).rt.trace := by
                  unfold Spec.publicPrefix; rw [← hOfFn]
                have hStreamAt := (publicPrefix_getElem_eq_publicIndex hInfS (sStates (S k).n).rt.trace.size).2.2 i
                  (by rw [hPref]; exact hk)
                unfold publicObservedTrace at hPubI
                rw [Array.getElem?_map, ← hPref, hStreamAt] at hPubI
                exact (Option.some.inj hPubI).symm
          right; right; right; right; right
          refine ⟨observedStream hInfT, hSrcReacts, ?_⟩
          intro out
          rw [hTgtUnique out, filterMapEvents_reacts init.world hInfT]
          simp [keepHost]
        · -- Target emits finitely many visible events followed by an infinite hidden tail!
          obtain ⟨cutT, hHiddenT, _, hSilentT⟩ := filterMapEvents_silent init.world hInfT
          obtain ⟨hTEmitsAt, hTEmitsUnb⟩ := hTgtOut
          have hExK0 : ∃ k0, cutT ≤ (hostedTrace (tStates (S k0).time)).size := by
            cases cutT with
            | zero => exact ⟨0, Nat.zero_le _⟩
            | succ c =>
                obtain ⟨t, ht⟩ := hTEmitsUnb c
                obtain ⟨k0, hk0⟩ := hTimeUnbounded t
                have hLe := (hTPath.extendsTrace hostedTrace hostedWorld law hk0).1
                exact ⟨k0, by omega⟩
          obtain ⟨k0, hCutLe0⟩ := hExK0
          have hObsStable : ∀ k, k0 ≤ k →
              (hostedTrace (tStates (S k).time)).filterMap (services.observe tgt) =
                observedPrefix (services.observe tgt) tgtEvents cutT := by
            intro k hKGe
            have hLeK : cutT ≤ (hostedTrace (tStates (S k).time)).size :=
              Nat.le_trans hCutLe0 (hTPath.extendsTrace hostedTrace hostedWorld law (hTimeMono hKGe)).1
            rw [filterMap_eq_observedPrefix (hTEmitsAt (S k).time), hHiddenT.stable hLeK]
          have hWorldEq0 : observedWorld init.world tgtEvents cutT = (sStates (S k0).n).rt.world := by
            have hK0Tr : hostedTrace (tStates (S k0).time) = (S k0).store.host.runtime.trace := by
              rw [hTAtK k0]; rfl
            have hCutLeStore : cutT ≤ (S k0).store.host.runtime.trace.size := by
              rw [← hK0Tr]; exact hCutLe0
            have hTailOnStore : ∀ j, cutT ≤ j → (hj : j < (S k0).store.host.runtime.trace.size) →
                services.observe tgt (S k0).store.host.runtime.trace[j] = none := by
              intro j hJGe hj
              have hEv := hTEmitsAt (S k0).time j (by rw [hK0Tr]; exact hj)
              rw [hK0Tr, Array.getElem?_eq_getElem hj] at hEv
              have hEqJ : (S k0).store.host.runtime.trace[j]'hj = tgtEvents j := Option.some.inj hEv
              rw [hEqJ]; exact hHiddenT j hJGe
            have hHW := (S k0).hiddenWorld cutT hCutLeStore hTailOnStore
            have hMatchEq :
                (match cutT with
                 | 0 => init.world
                 | c + 1 =>
                   match (S k0).store.host.runtime.trace[c]? with
                   | some e => e.worldAfter
                   | none => init.world) = observedWorld init.world tgtEvents cutT := by
              cases cutT with
              | zero => rfl
              | succ c =>
                  have hEv := hTEmitsAt (S k0).time c (by omega)
                  rw [hK0Tr] at hEv
                  simp [observedWorld, hEv]
            rw [← hMatchEq, hHW]
            have hW0 := (hCheckpointTr k0).2
            rw [hTAtK k0] at hW0
            exact hW0
          have hSrcSilent := hSrcSilentOfStable k0
            (observedPrefix (services.observe tgt) tgtEvents cutT)
            (observedWorld init.world tgtEvents cutT) hObsStable hWorldEq0
          right; right; right; right; left
          refine ⟨observedPrefix (services.observe tgt) tgtEvents cutT,
            observedWorld init.world tgtEvents cutT, hSrcSilent, ?_⟩
          intro out
          rw [hTgtUnique out, hSilentT]
          simp [keepHost]

/-- **Hosted Wave 5 general 6-way behavioral theorem (`general_behavior`):**
Given any starting matched `SimStateRel` `st0` and `OpenStepObligations`, under
`Accepted` alone (NO `NoFault` / `checkOwnership` and NO `OrdinaryTraps`), the
target run on `hostedModel services` matches the source run in ALL six cases:
1. Terminates with matching public trace, world, caches, `GenuineCaches`, `HeapRel`, and return value.
2. Defined failure (`definedFail`) with matching public trace, world, and failure.
3. Genuine heap exhaustion cut (`ValidCut`), ruled out under `WithinBudget` + `Hosts` + `Frugal` +
   `SmallRun`, with the exact pre-cut public trace and world of a reachable source state.
4. Source fault (`goesWrong faultTr`), satisfying `Behavior.MatchesWrongPrefix` for EVERY target
   behavior under `OrdinaryTraps (services.trap tgt)` and `TrapPreservesTrace (services.trap tgt)`.
5. Silently diverges with matching public trace and world (including infinite hidden-event tails).
6. Reactively diverges with matching infinite public event stream! -/
theorem general_behavior
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (selected : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f)
    (hInitReady : (initializeInstance art.artifact init (services.externals tgt)).host.failure? = none)
    (hTrace : input.rt.trace = #[])
    (hArgs : Spec.EntryArgs mod entry input.args input.base)
    (hOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (st0 : SimStateRel mod entry art.artifact tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0
      (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init))
    (openObs : OpenStepObligations mod entry art.artifact tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0
      (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init)) :
    (∃ (finalN : Nat) (finalRt : Spec.Runtime .bits32) (v : Spec.Value .bits32)
        (c : ConcreteValue) (am' : AddrMap) (finalStore : Wasm.Store Host),
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) finalN = .inr ⟨.ret v, [], finalRt⟩ ∧
      TraceRel Eq
        (finalStore.host.runtime.trace.filterMap (services.observe tgt))
        (publicObservedTrace mod finalRt.trace) ∧
      finalStore.host.runtime.world = finalRt.world ∧
      CacheView (instanceSlots art.artifact) am' finalRt.globals (readInstance art.artifact init finalStore) ∧
      (GenuineCaches mod oracle input.rt → GenuineCaches mod oracle finalRt) ∧
      am0.Extends am' ∧
      HeapRel tables finalRt.heap finalStore.host.runtime.heap am' ∧
      SpecValueRel am' c v ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .terminates (finalStore.host.runtime.trace.filterMap (services.observe tgt))
          finalRt.world
          ⟨⟨⟨finalStore.host.runtime.heap, readInstance art.artifact init finalStore⟩, c⟩,
            init.hostAddrs⟩) ∨
    (∃ (finalN : Nat) (finalTr : Array (Spec.Event .bits32)) (finalWorld : Nat)
        (why : DefinedFailure) (finalTgtTr : Array ConcreteExternalEvent),
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) finalN =
        .inl (.definedFail finalTr finalWorld why) ∧
      TraceRel Eq
        (finalTgtTr.filterMap (services.observe tgt))
        (publicObservedTrace mod finalTr) ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .definedFail (finalTgtTr.filterMap (services.observe tgt)) finalWorld why) ∨
    (∃ (srcN : Nat) (srcSt : Spec.State .bits32) (witness : ExhaustionWitness),
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) srcN = .inr srcSt ∧
      (budgetGuard → WithinBudget init.state.mem input.rt →
        (∀ n s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) n = .inr s →
          heapBytes s.rt.heap + traceBytes s.rt.trace ≤ floorBytes) → False) ∧
      (hostedModel services).ValidCut tgt art.artifact art.exportSymbol init
        (publicObservedTrace mod srcSt.rt.trace) srcSt.rt.world witness ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .exhausted (publicObservedTrace mod srcSt.rt.trace) srcSt.rt.world witness) ∨
    (∃ (faultN : Nat) (faultTr : Array (Spec.Event .bits32)),
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) faultN = .inl (.goesWrong faultTr) ∧
      (OrdinaryTraps (services.trap tgt) →
        TrapPreservesTrace (services.trap tgt) →
        ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out →
          Behavior.MatchesWrongPrefix Eq
            ((hostedModel services).ValidCut tgt art.artifact art.exportSymbol init)
            out (publicObservedTrace mod faultTr))) ∨
    (∃ (tr : Array Observed) (w : Nat),
      SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input (.silentDiverges tr w) ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .silentDiverges tr w) ∨
    (∃ (stream : Nat → Observed),
      SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input (.reacts stream) ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .reacts stream) :=
  general_behavior_core art.artifact art.exportSymbol accepted admissible resolved
    selected hInitReady hTrace hArgs hOwned st0 openObs

/-! ## 8. Automatic Closed-Return Ownership & Main Contract Theorems -/

private theorem checkedValue_idem {v v' : Spec.Value .bits32} {ty : ImpureType}
    (h : Spec.checkedValue v ty = .ok v') : Spec.checkedValue v' ty = .ok v' := by
  unfold Spec.checkedValue at h ⊢
  by_cases hEv : (ty == .erased || ty == .void) = true
  · simp only [hEv, ↓reduceIte] at h ⊢
    obtain ⟨_, _, hOk⟩ := bind_success h
    cases hOk
    rfl
  · simp only [hEv, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨_, hEns, hOk⟩ := bind_success h
    cases hOk
    simp [hEns]

private theorem continueLet_shape {c0 : Spec.Control .bits32} {fr0 : List (Spec.Frame .bits32)}
    {rt0 : Spec.Runtime .bits32} {next : Spec.State .bits32} {sc : Spec.Scope .bits32}
    {x : FVarId} {t : ImpureType} {k : Spec.Code} {v : Spec.Value .bits32}
    (h : Spec.continueLet ⟨c0, fr0, rt0⟩ sc x t k v = .ok next) :
    ∃ v', next = ⟨.code (Spec.boundScope sc x v') k, fr0, rt0⟩ := by
  unfold Spec.continueLet at h
  obtain ⟨v', _, h⟩ := bind_success h
  cases h
  exact ⟨v', rfl⟩

private theorem runCode_frames_and_result {mod : Spec.Module} {p : Spec.ExclusivityPolicy .bits32}
    {sc : Spec.Scope .bits32} {k : Spec.Code} {fr : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    (h : Spec.runCode mod p ⟨.code sc k, fr, rt⟩ sc k = .ok next) :
    (next.frames = fr ∧
      (∀ sc' k', next.control = .code sc' k' → sc'.result = sc.result) ∧
      (∀ v m, next.control = .ret v m → ∀ t, sc.result = some t → Spec.checkedValue v t = .ok v) ∧
      (∀ f xs, next.control ≠ .call f xs) ∧
      (∀ fn xs, next.control ≠ .apply fn xs) ∧
      (∀ ns e xs, next.control ≠ .initialize ns e xs)) ∨
    (∃ x t tail, next.frames = .bind sc x t tail :: fr) := by
  have mkCode : ∀ {sc' : Spec.Scope .bits32} {k' : Spec.Code} {rt' : Spec.Runtime .bits32},
      ({ control := .code sc' k', frames := fr, rt := rt' } : Spec.State .bits32) = next →
      sc'.result = sc.result →
      (next.frames = fr ∧
        (∀ sc'' k'', next.control = .code sc'' k'' → sc''.result = sc.result) ∧
        (∀ v m, next.control = .ret v m → ∀ t, sc.result = some t → Spec.checkedValue v t = .ok v) ∧
        (∀ f xs, next.control ≠ .call f xs) ∧
        (∀ fn xs, next.control ≠ .apply fn xs) ∧
        (∀ ns e xs, next.control ≠ .initialize ns e xs)) := by
    intro sc' k' rt' hEq hRes; subst hEq
    refine ⟨rfl, fun _ _ hc => (by cases hc; exact hRes), fun _ _ hc => (by cases hc),
      fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc), fun _ _ _ hc => (by cases hc)⟩
  cases k with
  | «fun» _ _ hF => nomatch hF
  | unreach _ => simp [Spec.runCode, throw, throwThe, MonadExceptOf.throw] at h
  | «return» x =>
      unfold Spec.runCode at h
      dsimp only at h
      obtain ⟨v0, _, h⟩ := bind_success h
      cases hRes : sc.result with
      | none =>
          simp only [hRes] at h; cases h
          exact .inl ⟨rfl, fun _ _ hc => (by cases hc), fun _ _ _ _ ht => (by cases ht),
            fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc), fun _ _ _ hc => (by cases hc)⟩
      | some t0 =>
          simp only [hRes] at h
          obtain ⟨v1, hChk, h⟩ := bind_success h; cases h
          exact .inl ⟨rfl, fun _ _ hc => (by cases hc),
            fun _ _ hc t ht => (by cases hc; cases ht; exact checkedValue_idem hChk),
            fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc), fun _ _ _ hc => (by cases hc)⟩
  | «let» d tail =>
      unfold Spec.runCode Spec.evalLet at h
      dsimp only at h
      obtain ⟨t, _, h⟩ := bind_success h
      cases hLv : d.value with
      | proj _ _ hP | const _ _ hP => nomatch hP
      | lit _ =>
          simp only [hLv] at h; obtain ⟨⟨_, _⟩, _, h⟩ := bind_success h
          obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
      | erased =>
          simp only [hLv] at h; obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
      | oproj _ _ =>
          simp only [hLv] at h
          obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h
          obtain ⟨_, _, h⟩ := bind_success h
          obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
      | uproj _ _ =>
          simp only [hLv] at h
          obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h
          obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h
          obtain ⟨_, _, h⟩ := bind_success h
          obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
      | sproj _ _ _ =>
          simp only [hLv] at h
          cases t with
          | scalar ty =>
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              simp only [pure, Except.pure, bind, Except.bind] at h
              obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
          | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | fap _ _ =>
          simp only [hLv] at h; obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h
          exact .inr ⟨d.fvarId, t, tail, rfl⟩
      | pap _ _ =>
          simp only [hLv] at h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          simp only [pure, Except.pure, bind, Except.bind] at h
          obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
      | fvar _ _ =>
          simp only [hLv] at h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h
          exact .inr ⟨d.fvarId, t, tail, rfl⟩
      | ctor info _ =>
          simp only [hLv] at h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          cases hRef : info.isRef with
          | false =>
              simp only [hRef, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              simp only [pure, Except.pure, bind, Except.bind] at h
              obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
          | true =>
              simp only [hRef, ↓reduceIte] at h
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              simp only [pure, Except.pure, bind, Except.bind] at h
              obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
      | reset _ _ | reuse _ _ _ _ =>
          simp only [hLv] at h; cases h
      | box _ _ =>
          simp only [hLv] at h; obtain ⟨v0, _, h⟩ := Spec.bind_ok h
          cases v0 with
          | scalar sv =>
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              by_cases hTag : sv.type.boxIsTagged .bits32 = true
              · simp only [hTag, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := Spec.bind_ok h
                simp only [pure, Except.pure, bind, Except.bind] at h
                obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
              · simp only [hTag, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
                obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
          | erased | object _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | unbox _ =>
          simp only [hLv] at h
          cases t with
          | scalar ty =>
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              simp only [pure, Except.pure, bind, Except.bind] at h
              obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
          | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | isShared _ =>
          simp only [hLv] at h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h
          simp only [pure, Except.pure, bind, Except.bind] at h
          obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
  | jp _ _ =>
      unfold Spec.runCode at h; dsimp only at h; cases h; exact .inl (mkCode rfl rfl)
  | jmp _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
      obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h; exact .inl (mkCode rfl rfl)
  | cases _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
      obtain ⟨alt, _, h⟩ := Spec.bind_ok h
      cases alt with
      | default _ => cases h; exact .inl (mkCode rfl rfl)
      | alt _ _ _ hImp => nomatch hImp
      | ctorAlt info _ =>
          by_cases hR : info.isRef = true
          · simp only [hR, ↓reduceIte] at h
            obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h; exact .inl (mkCode rfl rfl)
          · simp only [hR, Bool.false_eq_true, ↓reduceIte] at h
            cases h; exact .inl (mkCode rfl rfl)
  | inc _ _ _ pers _ =>
      unfold Spec.runCode at h; dsimp only at h
      cases pers with
      | true =>
          simp only [↓reduceIte] at h; cases h; exact .inl (mkCode rfl rfl)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          cases h; exact .inl (mkCode rfl rfl)
  | dec _ _ _ pers _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨_, _, h⟩ := Spec.bind_ok h
      cases pers with
      | true =>
          simp only [↓reduceIte] at h; cases h; exact .inl (mkCode rfl rfl)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          cases h; exact .inl (mkCode rfl rfl)
  | del _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨v0, _, h⟩ := Spec.bind_ok h
      cases v0 with
      | erased => cases h; exact .inl (mkCode rfl rfl)
      | scalar _ | object _ =>
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨c, _, h⟩ := Spec.bind_ok h
          cases hObj : c.object with
          | ctor _ =>
              simp only [hObj] at h
              obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h; exact .inl (mkCode rfl rfl)
          | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at h
  | oset _ _ _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨v0, _, h⟩ := Spec.bind_ok h
      cases v0 with
      | scalar _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | erased | object _ =>
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          cases h; exact .inl (mkCode rfl rfl)
  | uset _ _ _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨v0, _, h⟩ := Spec.bind_ok h
      cases v0 with
      | scalar sv =>
          cases sv with
          | usize _ =>
              obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h
              exact .inl (mkCode rfl rfl)
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
      | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
  | sset _ _ _ _ _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨v0, _, h⟩ := Spec.bind_ok h
      cases v0 with
      | scalar _ =>
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h; exact .inl (mkCode rfl rfl)
      | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
  | setTag _ _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h
      obtain ⟨_, _, h⟩ := bind_success h; cases h; exact .inl (mkCode rfl rfl)

private def TopResultTy (allowCall : Option Name) (ty : ImpureType) (s : Spec.State .bits32) : Prop :=
  match s.frames with
  | [] =>
      match s.control with
      | .call f _ => allowCall = some f
      | .code sc _ => sc.result = some ty
      | .ret v _ => Spec.checkedValue v ty = .ok v
      | _ => False
  | f :: fs =>
      match (f :: fs).getLast (List.cons_ne_nil _ _) with
      | .bind sc _ _ _ => sc.result = some ty
      | _ => False

private theorem getLast_cons_cons {α : Type} (a b : α) (xs : List α) :
    (a :: b :: xs).getLast (List.cons_ne_nil _ _) = (b :: xs).getLast (List.cons_ne_nil _ _) := rfl

private theorem topResultTy_step {mod : Spec.Module} {allowCall : Option Name}
    {ty : ImpureType} {oracle : Spec.ExternalOracle .bits32}
    (hCallInfo : ∀ entry, allowCall = some entry →
      ∃ decl, mod.program.findDecl? entry = some decl ∧
        (mod.metaOf entry).initClass = .regular ∧
        ImpureType.ofExpr? decl.type = some ty)
    {s next : Spec.State .bits32}
    (hInv : TopResultTy allowCall ty s)
    (hStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle s = .inr next) :
    TopResultTy allowCall ty next := by
  have hAdv : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle s = .ok (.inr next) := by
    unfold Spec.step at hStep; split at hStep <;> cases hStep; assumption
  rcases s with ⟨ctrl, frames, rt⟩
  cases frames with
  | nil =>
      cases ctrl with
      | «initialize» _ _ _ | apply _ _ => cases hInv
      | ret _ _ =>
          simp only [Spec.advance] at hAdv
          obtain ⟨_, _, hAdv⟩ := bind_success hAdv; cases hAdv
      | call f xs =>
          dsimp only [TopResultTy] at hInv
          obtain ⟨decl, found, regular, repr⟩ := hCallInfo f hInv
          simp only [Spec.advance] at hAdv
          obtain ⟨_, hInvk, hDone⟩ := bind_success hAdv; cases hDone
          unfold Spec.invoke at hInvk
          rw [found] at hInvk
          obtain ⟨d0, hD0, hInvk⟩ := bind_success hInvk
          cases hD0
          obtain ⟨env, _, hInvk⟩ := bind_success hInvk
          rw [repr] at hInvk
          obtain ⟨r0, hR0, hInvk⟩ := bind_success hInvk
          cases hR0
          simp only [regular] at hInvk
          obtain ⟨_, _, hInvk⟩ := bind_success hInvk
          cases hVal : decl.value with
          | code body =>
              simp only [hVal, pure, Except.pure, Except.ok.injEq] at hInvk
              cases hInvk; exact rfl
          | extern attr =>
              simp only [hVal] at hInvk
              obtain ⟨args', _, hInvk⟩ := bind_success hInvk
              obtain ⟨⟨rt', v'⟩, hExt, hDone⟩ := bind_success hInvk
              cases hDone
              unfold Spec.external at hExt
              dsimp only at hExt
              split at hExt <;>
                (obtain ⟨reply, _, hM⟩ := Spec.bind_ok hExt
                 cases reply with
                 | refuse _ | panic _ => cases hM
                 | ok v0 h0 w0 rep0 =>
                     dsimp only at hM
                     obtain ⟨v1, hChk, hM⟩ := Spec.bind_ok hM
                     obtain ⟨_, _, hM⟩ := Spec.bind_ok hM
                     split at hM
                     · obtain ⟨_, _, hM⟩ := Spec.bind_ok hM
                       obtain ⟨_, _, hM⟩ := Spec.bind_ok hM
                       obtain ⟨_, _, hM⟩ := Spec.bind_ok hM
                       cases hM; exact checkedValue_idem hChk
                     · obtain ⟨_, _, hM⟩ := Spec.bind_ok hM
                       obtain ⟨_, _, hM⟩ := Spec.bind_ok hM
                       cases hM; exact checkedValue_idem hChk)
      | code sc k =>
          dsimp only [TopResultTy] at hInv
          simp only [Spec.advance] at hAdv
          obtain ⟨_, hRun, hDone⟩ := bind_success hAdv; cases hDone
          rcases runCode_frames_and_result hRun with
            ⟨hFr, hCode, hRet, hNoCall, hNoApp, hNoInit⟩ | ⟨x, t, tail, hFr⟩
          · rcases next with ⟨cN, fN, rN⟩
            dsimp only at hFr; subst fN
            cases cN with
            | «initialize» ns e xs => exact False.elim (hNoInit ns e xs rfl)
            | call f xs => exact False.elim (hNoCall f xs rfl)
            | apply fn xs => exact False.elim (hNoApp fn xs rfl)
            | code sc' k' => exact (hCode sc' k' rfl).trans hInv
            | ret v m => exact hRet v m rfl ty hInv
          · rcases next with ⟨cN, fN, rN⟩
            dsimp only at hFr; subst fN
            exact hInv
  | cons f fs =>
      dsimp only [TopResultTy] at hInv
      have hKeepCons : ∀ {top : Spec.Frame .bits32} {c' r'},
          TopResultTy allowCall ty ⟨c', top :: f :: fs, r'⟩ :=
        fun {_ _ _} => by simpa [TopResultTy, getLast_cons_cons] using hInv
      have hKeepSame : ∀ {c' r'}, TopResultTy allowCall ty ⟨c', f :: fs, r'⟩ :=
        fun {_ _} => hInv
      cases ctrl with
      | «initialize» ns e xs =>
          simp only [Spec.advance] at hAdv
          obtain ⟨_, hInit, hDone⟩ := bind_success hAdv; cases hDone
          unfold Spec.initNext at hInit
          cases ns with
          | nil => cases hInit; exact hKeepSame
          | cons hd tl =>
              dsimp only at hInit
              cases hIC : (mod.metaOf hd).initClass with
              | regular => simp [hIC, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hInit
              | ioInit =>
                  simp only [hIC] at hInit
                  obtain ⟨_, _, hInit⟩ := bind_success hInit
                  obtain ⟨_, _, hInit⟩ := bind_success hInit
                  obtain ⟨_, _, hInit⟩ := bind_success hInit
                  cases hInit; exact hKeepCons
              | simpleGround | closedLazy | initEffect | moduleInit =>
                  simp only [hIC] at hInit
                  obtain ⟨_, _, hInit⟩ := bind_success hInit
                  obtain ⟨_, _, hInit⟩ := bind_success hInit
                  obtain ⟨_, _, hInit⟩ := bind_success hInit
                  cases hInit; exact hKeepCons
      | call fn xs =>
          simp only [Spec.advance] at hAdv
          obtain ⟨_, hInvk, hDone⟩ := bind_success hAdv; cases hDone
          unfold Spec.invoke at hInvk
          obtain ⟨d, _, hInvk⟩ := bind_success hInvk
          obtain ⟨env, _, hInvk⟩ := bind_success hInvk
          obtain ⟨res, _, hInvk⟩ := bind_success hInvk
          have hFinish : ∀ {fr' : List (Spec.Frame .bits32)},
              (fr' = f :: fs ∨ ∃ top, fr' = top :: f :: fs) →
              (match d.value with
               | .code body =>
                   (pure (Spec.State.mk (.code (Spec.Scope.mk env [] (some res)) body) fr' rt) :
                     Spec.Exec (Spec.State .bits32))
               | .extern attr => do
                 let args ← d.params.mapM fun (p : Spec.Param) => Spec.need (env.lookup p.fvarId)
                 let req := Spec.Request.mk fn d.params res args (mod.metaOf fn).publicIO attr (mod.metaOf fn).resultMode
                 let (rt', v') ← Spec.external oracle req rt
                 pure ⟨.ret v' (mod.metaOf fn).resultMode, fr', rt'⟩) = .ok next →
              TopResultTy allowCall ty next := by
            intro fr' hShape hM
            have hForCtrl : ∀ {c' r'}, TopResultTy allowCall ty ⟨c', fr', r'⟩ := by
              rcases hShape with rfl | ⟨top, rfl⟩
              · exact fun {_ _} => hKeepSame
              · exact fun {_ _} => hKeepCons
            cases hDV : d.value with
            | code _ => simp only [hDV] at hM; cases hM; exact hForCtrl
            | extern _ =>
                simp only [hDV] at hM
                obtain ⟨_, _, hM⟩ := bind_success hM
                obtain ⟨⟨_, _⟩, _, hM⟩ := bind_success hM
                cases hM; exact hForCtrl
          dsimp only at hInvk
          cases hIC : (mod.metaOf fn).initClass with
          | simpleGround =>
              simp only [hIC] at hInvk
              obtain ⟨_, _, hInvk⟩ := bind_success hInvk
              exact hFinish (.inr ⟨.ground, rfl⟩) hInvk
          | closedLazy =>
              simp only [hIC] at hInvk
              obtain ⟨_, _, hInvk⟩ := bind_success hInvk
              cases hLk : rt.globals.lookup fn with
              | some _ => simp only [hLk] at hInvk; cases hInvk; exact hKeepSame
              | none =>
                  simp only [hLk] at hInvk
                  obtain ⟨_, _, hInvk⟩ := bind_success hInvk
                  exact hFinish (.inr ⟨.cache fn, rfl⟩) hInvk
          | ioInit =>
              simp only [hIC] at hInvk
              obtain ⟨_, _, hInvk⟩ := bind_success hInvk
              cases hLk : rt.globals.lookup fn with
              | some _ => simp only [hLk] at hInvk; cases hInvk; exact hKeepSame
              | none => simp only [hLk] at hInvk; cases hInvk
          | regular | initEffect | moduleInit =>
              simp only [hIC] at hInvk
              obtain ⟨_, _, hInvk⟩ := bind_success hInvk
              exact hFinish (.inl rfl) hInvk
      | apply fn xs =>
          simp only [Spec.advance] at hAdv
          obtain ⟨_, hApp, hDone⟩ := bind_success hAdv; cases hDone
          unfold Spec.applyClosure at hApp
          obtain ⟨_, _, hApp⟩ := bind_success hApp
          obtain ⟨c, _, hApp⟩ := bind_success hApp
          cases hObj : c.object with
          | closure fn' arity fixed =>
              simp only [hObj] at hApp
              obtain ⟨_, _, hApp⟩ := bind_success hApp
              obtain ⟨_, _, hApp⟩ := bind_success hApp
              obtain ⟨_, _, hApp⟩ := bind_success hApp
              have hAfterH : ∀ (h' : Spec.Heap .bits32),
                  (if (fixed ++ xs).size < arity then
                      let pair := Spec.alloc h' (.closure fn' arity (fixed ++ xs))
                      (pure ({ control := .ret pair.2, frames := f :: fs, rt := { rt with heap := pair.1 } } : Spec.State .bits32) :
                        Spec.Exec (Spec.State .bits32))
                    else
                      let frames' := if arity < (fixed ++ xs).size then .apply ((fixed ++ xs).extract arity) :: f :: fs else f :: fs
                      pure { control := .call fn' ((fixed ++ xs).extract 0 arity), frames := frames', rt := { rt with heap := h' } }) = .ok next →
                  TopResultTy allowCall ty next := by
                intro h' hM
                split at hM
                · cases hM; exact hKeepSame
                · split at hM
                  · cases hM; exact hKeepCons
                  · cases hM; exact hKeepSame
              split at hApp
              · exact hAfterH _ hApp
              · obtain ⟨_, _, hApp⟩ := bind_success hApp
                obtain ⟨_, _, hApp⟩ := bind_success hApp
                exact hAfterH _ hApp
          | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hApp
      | code sc k =>
          simp only [Spec.advance] at hAdv
          obtain ⟨_, hRun, hDone⟩ := bind_success hAdv; cases hDone
          rcases runCode_frames_and_result hRun with ⟨hFr, _, _, _, _, _⟩ | ⟨x, t, tail, hFr⟩
          · rcases next with ⟨cN, fN, rN⟩; dsimp only at hFr; subst fN; exact hKeepSame
          · rcases next with ⟨cN, fN, rN⟩; dsimp only at hFr; subst fN; exact hKeepCons
      | ret v mode =>
          simp only [Spec.advance] at hAdv
          cases fs with
          | nil =>
              cases f with
              | bind sc x t k =>
                  obtain ⟨_, hCont, hDone⟩ := bind_success hAdv; cases hDone
                  obtain ⟨_, hEq⟩ := continueLet_shape hCont
                  rw [hEq]; exact hInv
              | apply _ | ground | cache _ | init _ _ _ _ _ => cases hInv
          | cons f2 fs2 =>
              have hTailInv : match (f2 :: fs2).getLast (List.cons_ne_nil _ _) with
                  | .bind sc _ _ _ => sc.result = some ty | _ => False := by
                simpa [getLast_cons_cons] using hInv
              cases f with
              | bind sc x t k =>
                  obtain ⟨_, hCont, hDone⟩ := bind_success hAdv; cases hDone
                  obtain ⟨_, hEq⟩ := continueLet_shape hCont
                  rw [hEq]; exact hTailInv
              | apply _ => cases hAdv; exact hTailInv
              | ground => obtain ⟨_, _, hDone⟩ := bind_success hAdv; cases hDone; exact hTailInv
              | cache _ => obtain ⟨_, _, hDone⟩ := bind_success hAdv; cases hDone; exact hTailInv
              | init _ _ _ _ _ => obtain ⟨_, _, hDone⟩ := bind_success hAdv; cases hDone; exact hTailInv

private theorem step_strip_bottom {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {fr0 : Spec.Frame .bits32}
    (hNotInit : match fr0 with | .init .. => False | _ => True)
    {c : Spec.Control .bits32} {fr : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    {next : Spec.State .bits32}
    (hNotRet : fr ≠ [] ∨ ∀ v m, c ≠ .ret v m)
    (hSt : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨c, fr ++ [fr0], rt⟩ = .inr next) :
    ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
      Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨c, fr, rt⟩ = .inr ⟨c', fr', rt'⟩ := by
  have hAdv : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨c, fr ++ [fr0], rt⟩ = .ok (.inr next) := by
    unfold Spec.step at hSt; split at hSt <;> cases hSt; assumption
  suffices hA : ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
      Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨c, fr, rt⟩ = .ok (.inr ⟨c', fr', rt'⟩) by
    obtain ⟨c', fr', rt', hEq, hAd⟩ := hA
    exact ⟨c', fr', rt', hEq, by simp [Spec.step, hAd]⟩
  cases c with
  | «initialize» ns e xs =>
      simp only [Spec.advance] at hAdv ⊢
      obtain ⟨_, hInit, hDone⟩ := bind_success hAdv; cases hDone
      unfold Spec.initNext at hInit ⊢
      cases ns with
      | nil =>
          cases hInit
          exact ⟨.call e xs, fr, rt, rfl, by simp [bind, Except.bind, pure, Except.pure]⟩
      | cons hd tl =>
          dsimp only at hInit ⊢
          cases hIC : (mod.metaOf hd).initClass with
          | regular => simp [hIC, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hInit
          | ioInit =>
              simp only [hIC] at hInit ⊢
              obtain ⟨fn, h1, hInit⟩ := bind_success hInit
              obtain ⟨d, h2, hInit⟩ := bind_success hInit
              obtain ⟨_, h3, hInit⟩ := bind_success hInit
              cases hInit
              exact ⟨_, .init hd .ioInit tl e xs :: fr, rt, rfl,
                by simp [h1, h2, h3, bind, Except.bind, pure, Except.pure]⟩
          | simpleGround | closedLazy | initEffect | moduleInit =>
              simp only [hIC, pure, Except.pure, bind, Except.bind] at hInit ⊢
              cases h2 : Spec.need (Program.findDecl? mod.program hd) with
              | error _ => simp [h2] at hInit
              | ok d =>
                  simp only [h2] at hInit ⊢
                  cases h3 : Spec.ensure Spec.Guard.fir (Spec.initSignature d) with
                  | error _ => simp [h3] at hInit
                  | ok _ =>
                      simp only [h3, Except.ok.injEq] at hInit ⊢
                      cases hInit
                      exact ⟨_, .init hd _ tl e xs :: fr, rt, rfl, rfl⟩
  | call f xs =>
      simp only [Spec.advance] at hAdv ⊢
      obtain ⟨_, hInvk, hDone⟩ := Spec.bind_ok hAdv; cases hDone
      suffices hI : ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
          Spec.invoke mod oracle ⟨.call f xs, fr, rt⟩ f xs = .ok ⟨c', fr', rt'⟩ by
        obtain ⟨c', fr', rt', hEq, hOk⟩ := hI
        exact ⟨c', fr', rt', hEq, by simp [hOk, bind, Except.bind, pure, Except.pure]⟩
      unfold Spec.invoke at hInvk ⊢
      dsimp only at hInvk ⊢
      obtain ⟨d, h1, hInvk⟩ := Spec.bind_ok hInvk
      obtain ⟨env, h2, hInvk⟩ := Spec.bind_ok hInvk
      obtain ⟨res, h3, hInvk⟩ := Spec.bind_ok hInvk
      simp only [h1, h2, h3, bind, Except.bind]
      have hFinish : ∀ (frMid : List (Spec.Frame .bits32)),
          (match d.value with
           | .code b =>
               (pure ({ control := .code { env, result := some res } b, frames := frMid ++ [fr0], rt } :
                 Spec.State .bits32) : Spec.Exec (Spec.State .bits32))
           | .extern attr => do
             let args ← d.params.mapM fun (p : Spec.Param) => Spec.need (env.lookup p.fvarId)
             let req := Spec.Request.mk f d.params res args
               (mod.metaOf f).publicIO attr (mod.metaOf f).resultMode
             let (rt', v') ← Spec.external oracle req rt
             pure ⟨.ret v' (mod.metaOf f).resultMode, frMid ++ [fr0], rt'⟩) = .ok next →
          ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
            (match d.value with
             | .code b =>
                 (pure ({ control := .code { env, result := some res } b, frames := frMid, rt } :
                   Spec.State .bits32) : Spec.Exec (Spec.State .bits32))
             | .extern attr => do
               let args ← d.params.mapM fun (p : Spec.Param) => Spec.need (env.lookup p.fvarId)
               let req := Spec.Request.mk f d.params res args
                 (mod.metaOf f).publicIO attr (mod.metaOf f).resultMode
               let (rt', v') ← Spec.external oracle req rt
               pure ⟨.ret v' (mod.metaOf f).resultMode, frMid, rt'⟩) =
              .ok ⟨c', fr', rt'⟩ := by
        intro frMid hM
        cases hDV : d.value with
        | code b =>
            simp only [hDV, pure, Except.pure, Except.ok.injEq] at hM ⊢
            cases hM; exact ⟨_, frMid, rt, rfl, rfl⟩
        | extern attr =>
            simp only [hDV] at hM ⊢
            obtain ⟨args', ha, hM⟩ := Spec.bind_ok hM
            obtain ⟨⟨rt', v'⟩, he, hM⟩ := Spec.bind_ok hM
            simp only [ha, he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hM ⊢
            cases hM; exact ⟨_, frMid, rt', rfl, rfl⟩
      cases hIC : (mod.metaOf f).initClass with
      | simpleGround =>
          simp only [hIC] at hInvk ⊢
          obtain ⟨_, he, hInvk⟩ := Spec.bind_ok hInvk
          simp only [he]
          exact hFinish (.ground :: fr) hInvk
      | closedLazy =>
          simp only [hIC] at hInvk ⊢
          obtain ⟨_, he, hInvk⟩ := Spec.bind_ok hInvk
          simp only [he]
          cases hLk : rt.globals.lookup f with
          | some v' =>
              simp only [hLk, pure, Except.pure, Except.ok.injEq] at hInvk ⊢
              cases hInvk; exact ⟨.ret v', fr, rt, rfl, rfl⟩
          | none =>
              simp only [hLk, show (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false from rfl,
                Bool.false_eq_true, ↓reduceIte] at hInvk ⊢
              cases fr with
              | nil =>
                  cases fr0 with
                  | init _ _ _ _ _ => exact False.elim hNotInit
                  | _ =>
                      obtain ⟨_, he2, hInvk⟩ := Spec.bind_ok hInvk
                      simp only [List.nil_append] at he2
                      simp only [he2]
                      exact hFinish [.cache f] hInvk
              | cons hd tl =>
                  cases hd <;> (
                    obtain ⟨_, he2, hInvk⟩ := Spec.bind_ok hInvk
                    simp only [List.cons_append] at he2
                    simp only [he2]
                    exact hFinish (.cache f :: _ :: tl) hInvk)
      | ioInit =>
          simp only [hIC] at hInvk ⊢
          obtain ⟨_, he, hInvk⟩ := Spec.bind_ok hInvk
          simp only [he]
          cases hLk : rt.globals.lookup f with
          | some v' =>
              simp only [hLk, pure, Except.pure, Except.ok.injEq] at hInvk ⊢
              cases hInvk; exact ⟨.ret v', fr, rt, rfl, rfl⟩
          | none =>
              simp [hLk, show (DeclInitClass.ioInit == DeclInitClass.ioInit) = true from rfl,
                throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hInvk
      | regular =>
          simp only [hIC] at hInvk ⊢
          obtain ⟨_, he, hInvk⟩ := Spec.bind_ok hInvk
          simp only [he]
          exact hFinish fr hInvk
      | initEffect | moduleInit =>
          simp only [hIC] at hInvk ⊢
          cases fr with
          | nil =>
              cases fr0 with
              | init _ _ _ _ _ => exact False.elim hNotInit
              | _ =>
                  obtain ⟨_, he, hInvk⟩ := Spec.bind_ok hInvk
                  simp only [List.nil_append] at he
                  simp only [he]
                  exact hFinish [] hInvk
          | cons hd tl =>
              cases hd <;> (
                obtain ⟨_, he, hInvk⟩ := Spec.bind_ok hInvk
                simp only [List.cons_append] at he
                simp only [he]
                exact hFinish (_ :: tl) hInvk)
  | apply fn xs =>
      simp only [Spec.advance] at hAdv ⊢
      obtain ⟨_, hApp, hDone⟩ := Spec.bind_ok hAdv; cases hDone
      suffices hA' : ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
          Spec.applyClosure mod ⟨.apply fn xs, fr, rt⟩ fn xs = .ok ⟨c', fr', rt'⟩ by
        obtain ⟨c', fr', rt', hEq, hOk⟩ := hA'
        exact ⟨c', fr', rt', hEq, by simp [hOk, bind, Except.bind, pure, Except.pure]⟩
      unfold Spec.applyClosure at hApp ⊢
      dsimp only at hApp ⊢
      obtain ⟨loc, h1, hApp⟩ := Spec.bind_ok hApp
      obtain ⟨cell, h2, hApp⟩ := Spec.bind_ok hApp
      simp only [h1, h2, bind, Except.bind]
      cases hObj : cell.object with
      | closure fn' arity fixed =>
          simp only [hObj] at hApp ⊢
          obtain ⟨d, h3, hApp⟩ := Spec.bind_ok hApp
          obtain ⟨_, h4, hApp⟩ := Spec.bind_ok hApp
          obtain ⟨_, h5, hApp⟩ := Spec.bind_ok hApp
          simp only [h3, h4, h5]
          have hPost : ∀ (h' : Spec.Heap .bits32),
              (if (fixed ++ xs).size < arity then
                  let pair := Spec.alloc h' (.closure fn' arity (fixed ++ xs))
                  (pure ({ control := .ret pair.2, frames := fr ++ [fr0], rt := { rt with heap := pair.1 } } :
                    Spec.State .bits32) : Spec.Exec (Spec.State .bits32))
                else
                  let frames := if arity < (fixed ++ xs).size then
                    .apply ((fixed ++ xs).extract arity) :: (fr ++ [fr0]) else fr ++ [fr0]
                  pure { control := .call fn' ((fixed ++ xs).extract 0 arity), frames, rt := { rt with heap := h' } }) =
                Except.ok next →
              ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
                (if (fixed ++ xs).size < arity then
                    let pair := Spec.alloc h' (.closure fn' arity (fixed ++ xs))
                    (pure ({ control := .ret pair.2, frames := fr, rt := { rt with heap := pair.1 } } :
                      Spec.State .bits32) : Spec.Exec (Spec.State .bits32))
                  else
                    let frames := if arity < (fixed ++ xs).size then
                      .apply ((fixed ++ xs).extract arity) :: fr else fr
                    pure { control := .call fn' ((fixed ++ xs).extract 0 arity), frames, rt := { rt with heap := h' } }) =
                  Except.ok ⟨c', fr', rt'⟩ := by
            intro h' hM
            by_cases hLt : (fixed ++ xs).size < arity
            · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hM ⊢
              cases hM; exact ⟨_, fr, _, rfl, rfl⟩
            · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hM ⊢
              by_cases hGt : arity < (fixed ++ xs).size
              · simp only [hGt, ↓reduceIte] at hM ⊢; cases hM; exact ⟨_, .apply _ :: fr, _, rfl, rfl⟩
              · simp only [hGt, ↓reduceIte] at hM ⊢; cases hM; exact ⟨_, fr, _, rfl, rfl⟩
          by_cases hEx : cell.exclusive = true
          · simp only [hEx, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hApp ⊢
            exact hPost _ hApp
          · simp only [hEx, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
            obtain ⟨h7, hF, hApp⟩ := Spec.bind_ok hApp
            obtain ⟨h8, hR, hApp⟩ := Spec.bind_ok hApp
            simp only [hF, hR]
            exact hPost h8 hApp
      | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hApp
  | code sc k =>
      simp only [Spec.advance] at hAdv ⊢
      obtain ⟨_, hRun, hDone⟩ := Spec.bind_ok hAdv; cases hDone
      suffices hR : ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
          Spec.runCode mod (Spec.stickyRcPolicy .bits32) ⟨.code sc k, fr, rt⟩ sc k =
            .ok ⟨c', fr', rt'⟩ by
        obtain ⟨c', fr', rt', hEq, hOk⟩ := hR
        exact ⟨c', fr', rt', hEq, by simp [hOk, bind, Except.bind, pure, Except.pure]⟩
      cases k with
      | «fun» _ _ h => nomatch h
      | unreach _ => simp [Spec.runCode, throw, throwThe, MonadExceptOf.throw] at hRun
      | «return» x =>
          unfold Spec.runCode at hRun ⊢
          obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
          cases hRes : sc.result with
          | none =>
              simp only [hRes, h1, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨.ret v0, fr, rt, rfl, rfl⟩
          | some _ =>
              simp only [hRes] at hRun ⊢
              obtain ⟨v1, h2, hRun⟩ := Spec.bind_ok hRun
              simp only [h1, h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨.ret v1, fr, rt, rfl, rfl⟩
      | «let» d tail =>
          unfold Spec.runCode Spec.evalLet at hRun ⊢
          obtain ⟨t, h1, hRun⟩ := Spec.bind_ok hRun
          simp only [h1] at hRun ⊢
          have hCont : ∀ h0 v0,
              Spec.continueLet { control := .code sc (.let d tail), frames := fr ++ [fr0], rt := { rt with heap := h0 } }
                sc d.fvarId t tail v0 = .ok next →
              ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
                Spec.continueLet { control := .code sc (.let d tail), frames := fr, rt := { rt with heap := h0 } }
                  sc d.fvarId t tail v0 = .ok ⟨c', fr', rt'⟩ := by
            intro h0 v0 hc
            unfold Spec.continueLet at hc ⊢
            obtain ⟨v', hChk, hc⟩ := Spec.bind_ok hc
            simp only [hChk, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hc ⊢
            cases hc; exact ⟨_, fr, _, rfl, rfl⟩
          cases hLv : d.value with
          | proj _ _ hP | const _ _ hP => nomatch hP
          | lit _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨pair, h2, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, bind, Except.bind]
              exact hCont pair.1 pair.2 hRun
          | erased =>
              simp only [hLv, bind, Except.bind, pure, Except.pure] at hRun ⊢
              exact hCont _ _ hRun
          | oproj _ _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨v0, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨obj, h3, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨w, h4, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3, h4, bind, Except.bind, pure, Except.pure] at hRun ⊢
              exact hCont _ _ hRun
          | uproj _ _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨v0, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨obj, h3, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨j, h4, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨w0, h5, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨w, h6, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3, h4, h5, h6, bind, Except.bind, pure, Except.pure] at hRun ⊢
              exact hCont _ _ hRun
          | sproj _ _ _ =>
              simp only [hLv] at hRun ⊢
              cases t with
              | scalar _ =>
                  obtain ⟨v0, h2, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨obj, h3, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨w, h4, hRun⟩ := Spec.bind_ok hRun
                  simp only [h2, h3, h4, bind, Except.bind, pure, Except.pure] at hRun ⊢
                  exact hCont _ _ hRun
              | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
          | fap _ _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨vs, h2, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨_, .bind sc d.fvarId t tail :: fr, rt, rfl, rfl⟩
          | pap _ _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨d', h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨_, h3, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨vs, h4, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨_, h5, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3, h4, h5, bind, Except.bind, pure, Except.pure] at hRun ⊢
              exact hCont _ _ hRun
          | fvar _ _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨fnv, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨vs, h3, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨_, .bind sc d.fvarId t tail :: fr, rt, rfl, rfl⟩
          | ctor info _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨_, h2, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, bind, Except.bind]
              by_cases hRef : info.isRef = true
              · simp only [hRef, ↓reduceIte] at hRun ⊢
                obtain ⟨vs, h3, hRun⟩ := Spec.bind_ok hRun
                simp only [h3, bind, Except.bind, pure, Except.pure] at hRun ⊢
                exact hCont _ _ hRun
              · simp only [hRef, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
                obtain ⟨v', h3, hRun⟩ := Spec.bind_ok hRun
                simp only [h3, bind, Except.bind, pure, Except.pure] at hRun ⊢
                exact hCont _ _ hRun
          | reset _ _ | reuse _ _ _ _ =>
              simp [hLv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
          | box _ _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨v0, h2, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, bind, Except.bind]
              cases v0 with
              | scalar sv =>
                  obtain ⟨_, h3, hRun⟩ := Spec.bind_ok hRun
                  simp only [h3]
                  by_cases hTag : sv.type.boxIsTagged .bits32 = true
                  · simp only [hTag, ↓reduceIte] at hRun ⊢
                    obtain ⟨v', h4, hRun⟩ := Spec.bind_ok hRun
                    simp only [h4, bind, Except.bind, pure, Except.pure] at hRun ⊢
                    exact hCont _ _ hRun
                  · simp only [hTag, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hRun ⊢
                    exact hCont _ _ hRun
              | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
          | unbox _ =>
              simp only [hLv] at hRun ⊢
              cases t with
              | scalar _ =>
                  obtain ⟨v0, h2, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨w, h3, hRun⟩ := Spec.bind_ok hRun
                  simp only [h2, h3, bind, Except.bind, pure, Except.pure] at hRun ⊢
                  exact hCont _ _ hRun
              | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
          | isShared _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨v0, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨loc, h3, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨cell, h4, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3, h4, bind, Except.bind, pure, Except.pure] at hRun ⊢
              exact hCont _ _ hRun
      | jp _ _ =>
          simp only [Spec.runCode, pure, Except.pure, Except.ok.injEq] at hRun ⊢
          cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
      | jmp _ _ =>
          unfold Spec.runCode at hRun ⊢
          obtain ⟨jc, h1, hRun⟩ := Spec.bind_ok hRun
          obtain ⟨vs, h2, hRun⟩ := Spec.bind_ok hRun
          obtain ⟨env', h3, hRun⟩ := Spec.bind_ok hRun
          simp only [h1, h2, h3, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
          cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
      | cases _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
          obtain ⟨tag, h2, hRun⟩ := Spec.bind_ok hRun
          obtain ⟨alt, h3, hRun⟩ := Spec.bind_ok hRun
          simp only [h1, h2, h3, bind, Except.bind]
          cases alt with
          | default _ =>
              simp only [pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
          | alt _ _ _ hImp => nomatch hImp
          | ctorAlt info _ =>
              dsimp only at hRun ⊢
              by_cases hR : info.isRef = true
              · simp only [hR, ↓reduceIte] at hRun ⊢
                obtain ⟨_, h4, hRun⟩ := Spec.bind_ok hRun
                simp only [h4, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
              · simp only [hR, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
      | inc _ _ _ pers _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          by_cases hP : pers = true
          · simp only [hP, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRun ⊢
            cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
          · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
            obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
            obtain ⟨h', h2, hRun⟩ := Spec.bind_ok hRun
            simp only [h1, h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
            cases hRun; exact ⟨_, fr, _, rfl, rfl⟩
      | dec _ _ _ pers _ _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨_, h0, hRun⟩ := Spec.bind_ok hRun
          simp only [h0, bind, Except.bind]
          by_cases hP : pers = true
          · simp only [hP, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRun ⊢
            cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
          · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
            obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
            obtain ⟨h', h2, hRun⟩ := Spec.bind_ok hRun
            simp only [h1, h2, pure, Except.pure, Except.ok.injEq] at hRun ⊢
            cases hRun; exact ⟨_, fr, _, rfl, rfl⟩
      | del _ _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
          simp only [h1, bind, Except.bind]
          cases v0 with
          | erased =>
              simp only [pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
          | _ =>
              dsimp only at hRun ⊢
              obtain ⟨l, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨c, h3, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3]
              cases hObj : c.object with
              | ctor _ =>
                  simp only [hObj] at hRun ⊢
                  obtain ⟨_, h4, hRun⟩ := Spec.bind_ok hRun
                  simp only [h4, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                  cases hRun; exact ⟨_, fr, _, rfl, rfl⟩
              | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hRun
      | oset _ _ _ _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
          simp only [h1, bind, Except.bind]
          cases v0 with
          | scalar _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
          | _ =>
              dsimp only at hRun ⊢
              obtain ⟨obj, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨h', h3, hRun⟩ := Spec.bind_ok hRun
              simp only [bind, Except.bind, pure, Except.pure] at h3
              simp only [h2, h3, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨_, fr, _, rfl, rfl⟩
      | uset _ _ _ _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
          simp only [h1, bind, Except.bind]
          cases v0 with
          | scalar sv =>
              cases sv with
              | usize _ =>
                  dsimp only at hRun ⊢
                  obtain ⟨obj, h2, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨h', h3, hRun⟩ := Spec.bind_ok hRun
                  simp only [bind, Except.bind, pure, Except.pure] at h3
                  simp only [h2, h3, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                  cases hRun; exact ⟨_, fr, _, rfl, rfl⟩
              | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
      | sset _ _ _ _ _ _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
          simp only [h1, bind, Except.bind]
          cases v0 with
          | scalar _ =>
              dsimp only at hRun ⊢
              obtain ⟨_, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨obj, h3, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨h', h4, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3, h4, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨_, fr, _, rfl, rfl⟩
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
      | setTag _ _ _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨_, h1, hRun⟩ := bind_success hRun
          obtain ⟨obj, h2, hRun⟩ := bind_success hRun
          obtain ⟨h', h3, hRun⟩ := bind_success hRun; cases hRun
          exact ⟨_, fr, _, rfl, by simp [h1, h2, h3, bind, Except.bind, pure, Except.pure]⟩
  | ret v0 m0 =>
      cases fr with
      | nil =>
          rcases hNotRet with hNe | hNRet
          · exact False.elim (hNe rfl)
          · exact False.elim (hNRet v0 m0 rfl)
      | cons top rest =>
          simp only [List.cons_append, Spec.advance] at hAdv ⊢
          cases top with
          | bind s x t k =>
              obtain ⟨_, hCont, hDone⟩ := bind_success hAdv; cases hDone
              unfold Spec.continueLet at hCont ⊢
              obtain ⟨v', h1, hCont⟩ := bind_success hCont; cases hCont
              exact ⟨_, rest, rt, rfl, by simp [h1, bind, Except.bind, pure, Except.pure]⟩
          | apply xs => cases hAdv; exact ⟨_, rest, rt, rfl, rfl⟩
          | ground =>
              obtain ⟨h', h1, hDone⟩ := bind_success hAdv; cases hDone
              exact ⟨_, rest, { rt with heap := h' }, rfl, by simp [h1, bind, Except.bind, pure, Except.pure]⟩
          | cache f =>
              obtain ⟨rt', h1, hDone⟩ := bind_success hAdv; cases hDone
              exact ⟨_, rest, rt', rfl, by simp [h1, bind, Except.bind, pure, Except.pure]⟩
          | init n kind ns e xs =>
              obtain ⟨rt', h1, hDone⟩ := bind_success hAdv; cases hDone
              exact ⟨_, rest, rt', rfl, by simp [h1, bind, Except.bind, pure, Except.pure]⟩

/-- **Unconditional closed-return ownership for EVERY Tier 1 `Accepted` entry**
(regular, `simpleGround`, AND `closedLazy` — NO `regular`, NO `hasTy` needed!). -/
theorem owned_return_of_accepted_any
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {v : Spec.Value .bits32} {rt : Spec.Runtime .bits32}
    (accepted : Accepted mod entry)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (initial : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.ret v, [], rt⟩) :
    Spec.Owned mod ⟨.ret v, [], rt⟩ [] Spec.noSlots input.base := by
  have hMod : Spec.checkModule .bits32 mod = true := (accepted_start accepted).1
  have wf : mod.WF .bits32 := Spec.checkModule_sound hMod
  have hCert : ∃ p, Spec.RC.certify true .bits32 mod entry = .ok p := by
    unfold Accepted Spec.checkTier1Ownership Spec.checkWith at accepted
    simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at accepted
    cases hC : Spec.RC.certify true .bits32 mod entry with
    | error _ => simp [hC] at accepted
    | ok p => exact ⟨p, rfl⟩
  obtain ⟨_, hCert⟩ := hCert
  unfold Spec.RC.certify at hCert
  cases hInit : Spec.RC.require (mod.initOrder = []) "initialization" with
  | error _ => simp [hInit, bind, Except.bind] at hCert
  | ok pInit =>
      simp only [hInit, bind, Except.bind] at hCert
      have hInitOrd : mod.initOrder = [] := pInit.down
      cases hGetD : Spec.RC.get (mod.program.findDecl? entry) "unknown entry" with
      | error _ => simp [hGetD] at hCert
      | ok pDecl =>
          simp only [hGetD] at hCert
          rcases pDecl with ⟨decl, found⟩
          cases hGetT : Spec.RC.get (ImpureType.ofExpr? decl.type) "entry type" with
          | error _ => simp [hGetT] at hCert
          | ok pTy =>
              simp only [hGetT] at hCert
              rcases pTy with ⟨ty, repr⟩
              obtain ⟨d', hLook, hInputs⟩ := entryArgs.params
              rw [found] at hLook; cases hLook
              have hArgsLen : input.args.size = decl.params.size := by simpa using hInputs.length.symm
              have hStartEq : Spec.start mod entry input.args input.rt =
                  ⟨.initialize [] entry input.args, [], input.rt⟩ := by
                simp [Spec.start, hInitOrd]
              have hReached0 := reached
              rw [hStartEq] at hReached0
              cases n with
              | zero => cases hReached0
              | succ k =>
                  have hShift : ∀ j, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                      ⟨.initialize [] entry input.args, [], input.rt⟩ (j + 1) =
                      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                      ⟨.call entry input.args, [], input.rt⟩ j := by
                    intro j; induction j with
                    | zero => rfl
                    | succ j ih => rw [Spec.atTime, ih, Spec.atTime]
                  rw [hShift k] at hReached0
                  cases k with
                  | zero => cases hReached0
                  | succ k' =>
                      have hShift2 : ∀ j s1,
                          Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                            ⟨.call entry input.args, [], input.rt⟩ = .inr s1 →
                          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                            ⟨.call entry input.args, [], input.rt⟩ (j + 1) =
                            Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle s1 j := by
                        intro j s1 hS1; induction j with
                        | zero => simp [Spec.atTime, hS1]
                        | succ j ih => rw [Spec.atTime, ih, Spec.atTime]
                      have hStep0 : ∃ s1, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                          ⟨.call entry input.args, [], input.rt⟩ = .inr s1 := by
                        cases hS : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                            ⟨.call entry input.args, [], input.rt⟩ with
                        | inr s1 => exact ⟨s1, rfl⟩
                        | inl b =>
                            have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                ⟨.call entry input.args, [], input.rt⟩ 1 = .inl b := by
                              simp [Spec.atTime, hS]
                            have hSt := spec_stopped hAt1 (Nat.succ_le_succ (Nat.zero_le k'))
                            rw [hReached0] at hSt; cases hSt
                      obtain ⟨s1, hS1⟩ := hStep0
                      have hOwn0 : Spec.Owned mod ⟨.call entry input.args, [], input.rt⟩
                          [] Spec.noSlots input.base := by
                        rw [hStartEq] at initial; exact ⟨rfl, initial.heap⟩
                      by_cases hEmpty : decl.params.isEmpty
                      · -- Nullary entry (`simpleGround` or `closedLazy`, hit or cold)!
                        simp only [hEmpty, ↓reduceDIte] at hCert
                        have hArgsEmpty : input.args = #[] := by
                          have h0 : decl.params.size = 0 := by simpa [Array.isEmpty] using hEmpty
                          exact Array.eq_empty_of_size_eq_zero (by omega)
                        have hParamsEmpty : decl.params = #[] :=
                          Array.eq_empty_of_size_eq_zero (by simpa [Array.isEmpty] using hEmpty)
                        rcases input with ⟨inArgs, inBase, inRt⟩
                        dsimp only at hArgsEmpty hS1 hReached0 hOwn0 hShift2 initial entryArgs reached
                        subst hArgsEmpty
                        cases hKindReq : Spec.RC.require ((mod.metaOf entry).initClass = .simpleGround ∨
                            (mod.metaOf entry).initClass = .closedLazy ∧ (mod.metaOf entry).eager = false)
                            "initializer" with
                        | error _ => simp [hKindReq] at hCert
                        | ok pKind =>
                            simp only [hKindReq] at hCert
                            have hKind := pKind.down
                            split at hCert
                            · cases hCert
                            next body hVal =>
                                let first := (Spec.RC.callees body).eraseDups
                                let names := Spec.RC.reach mod (mod.program.decls.size + 1) first first
                                cases hAll : Spec.RC.checkAll true .bits32 mod names names with
                                | error _ => simp [first, names, hAll] at hCert
                                | ok pGood =>
                                    simp only [first, names, hAll] at hCert
                                    cases hBodyProof : Spec.RC.runCodeCheck true .bits32 mod names ty [] body with
                                    | error _ => simp [first, names, hBodyProof] at hCert
                                    | ok pBody =>
                                        have hGood : ∀ f ∈ names, Spec.RC.Good true .bits32 mod names f := pGood.down
                                        have hChecked : Spec.RC.Checked true .bits32 mod names ty [] [] body := pBody.down
                                        have handleCold : ∀ (fr0 : Spec.Frame .bits32)
                                            (plan : Spec.GroundFrame mod inRt entry fr0),
                                            Spec.Owned mod ⟨.ret v, [], rt⟩ [] Spec.noSlots inBase := by
                                          intro fr0 plan
                                          have hEnterAdv := plan.enter (p := Spec.stickyRcPolicy .bits32) (o := oracle)
                                            (fr := []) found hParamsEmpty repr hVal
                                          have hS1Eq : s1 = ⟨.code { result := some ty } body, [fr0], inRt⟩ := by
                                            have hStepPlan : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                                                ⟨.call entry #[], [], inRt⟩ =
                                                .inr ⟨.code { result := some ty } body, [fr0], inRt⟩ := by
                                              simp [Spec.step, hEnterAdv]
                                            exact Sum.inr.inj (hS1.symm.trans hStepPlan)
                                          subst s1
                                          have hAt1K : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                              ⟨.code { result := some ty } body, [fr0], inRt⟩ k' =
                                              .inr ⟨.ret v, [], rt⟩ := by
                                            rw [← hShift2 k' _ hS1]; exact hReached0
                                          have hDecomp : ∀ j sJ,
                                              Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                                ⟨.code { result := some ty } body, [fr0], inRt⟩ j = .inr sJ →
                                              (∃ sBase, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                                  ⟨.code { result := some ty } body, [], inRt⟩ j = .inr sBase ∧
                                                sJ = ⟨sBase.control, sBase.frames ++ [fr0], sBase.rt⟩) ∨
                                              (∃ m vMid modeMid rtMid, j = m + 1 ∧
                                                Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                                  ⟨.code { result := some ty } body, [], inRt⟩ m =
                                                  .inr ⟨.ret vMid modeMid, [], rtMid⟩ ∧
                                                Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                                                  ⟨.ret vMid modeMid, [fr0], rtMid⟩ = .inr sJ ∧
                                                ∃ rt', sJ = ⟨.ret vMid modeMid, [], rt'⟩) := by
                                            intro j; induction j with
                                            | zero =>
                                                intro sJ h0; cases h0
                                                exact .inl ⟨⟨.code { result := some ty } body, [], inRt⟩, rfl, rfl⟩
                                            | succ j ih =>
                                                intro sJ hAtJ1
                                                rw [Spec.atTime] at hAtJ1
                                                cases hPrev : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                                    ⟨.code { result := some ty } body, [fr0], inRt⟩ j with
                                                | inl _ => rw [hPrev] at hAtJ1; cases hAtJ1
                                                | inr sPrev =>
                                                    rw [hPrev] at hAtJ1
                                                    rcases ih sPrev hPrev with ⟨sBase, hBaseAt, rfl⟩ |
                                                      ⟨_, vMid', _, _, _, _, _, rt', rfl⟩
                                                    · by_cases hIsTopRet : sBase.frames = [] ∧ ∃ vM mM, sBase.control = .ret vM mM
                                                      · obtain ⟨hFrNil, vM, mM, hCtrlRet⟩ := hIsTopRet
                                                        rcases sBase with ⟨cB, fB, rtB⟩
                                                        dsimp only at hFrNil hCtrlRet; subst hFrNil; subst hCtrlRet
                                                        dsimp only [List.nil_append] at hAtJ1
                                                        have hPop : ∃ rt', sJ = ⟨.ret vM mM, [], rt'⟩ := by
                                                          have hAdvP : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
                                                              ⟨.ret vM mM, [fr0], rtB⟩ = .ok (.inr sJ) := by
                                                            unfold Spec.step at hAtJ1; split at hAtJ1 <;> cases hAtJ1; assumption
                                                          cases plan with
                                                          | ground =>
                                                              simp only [Spec.advance] at hAdvP
                                                              obtain ⟨h', _, hDone⟩ := bind_success hAdvP; cases hDone
                                                              exact ⟨{ rtB with heap := h' }, rfl⟩
                                                          | load =>
                                                              simp only [Spec.advance] at hAdvP
                                                              obtain ⟨rt', _, hDone⟩ := bind_success hAdvP; cases hDone
                                                              exact ⟨rt', rfl⟩
                                                        exact .inr ⟨j, vM, mM, rtB, rfl, hBaseAt, hAtJ1, hPop⟩
                                                      · have hNotRet : sBase.frames ≠ [] ∨ ∀ vM mM, sBase.control ≠ .ret vM mM := by
                                                          by_cases hN : sBase.frames = []
                                                          · right; intro vM mM hC; exact hIsTopRet ⟨hN, vM, mM, hC⟩
                                                          · exact .inl hN
                                                        rcases sBase with ⟨cB, fB, rtB⟩
                                                        dsimp only at hNotRet hAtJ1
                                                        obtain ⟨c', fr', rt', rfl, hBaseStep⟩ :=
                                                          step_strip_bottom (by cases plan <;> trivial) hNotRet hAtJ1
                                                        exact .inl ⟨⟨c', fr', rt'⟩,
                                                          by rw [Spec.atTime, hBaseAt]; exact hBaseStep, rfl⟩
                                                    · unfold Spec.step Spec.advance at hAtJ1
                                                      cases hObs : Spec.observe rt'.heap vMid' with
                                                      | error e => cases e <;> simp [hObs, bind, Except.bind] at hAtJ1
                                                      | ok _ => simp [hObs, bind, Except.bind, pure, Except.pure] at hAtJ1
                                          rcases hDecomp k' ⟨.ret v, [], rt⟩ hAt1K with
                                            ⟨sBase, _, hEqS⟩ | ⟨m, vMid, modeMid, rtMid, hKEq, hBaseM, hPopStep, rt', hEqRet⟩
                                          · have hFr : ([] : List (Spec.Frame .bits32)) = sBase.frames ++ [fr0] :=
                                              congrArg Spec.State.frames hEqS
                                            simp at hFr
                                          · cases hEqRet
                                            have hHasTy : Spec.checkedValue v ty = .ok v := by
                                              have hAll : ∀ j sJ, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                                  ⟨.code { result := some ty } body, [], inRt⟩ j = .inr sJ →
                                                  TopResultTy none ty sJ := by
                                                intro j; induction j with
                                                | zero => intro sJ h0; cases h0; exact rfl
                                                | succ j ih =>
                                                    intro sJ h1; rw [Spec.atTime] at h1
                                                    cases hP : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                                        ⟨.code { result := some ty } body, [], inRt⟩ j with
                                                    | inl _ => rw [hP] at h1; cases h1
                                                    | inr sP =>
                                                        rw [hP] at h1
                                                        exact topResultTy_step (fun _ h => by cases h) (ih sP hP) h1
                                              exact hAll m ⟨.ret v, [], rtMid⟩ hBaseM
                                            let kSent : Spec.Code := .jmp ⟨`_fir_closed_return_sentinel⟩ #[]
                                            let xSent : FVarId := ⟨`_fir_ret_var⟩
                                            let frSent : Spec.Frame .bits32 :=
                                              .bind { env := [], joins := [], result := none } xSent ty kSent
                                            let R0 : Spec.RC.Assumptions .bits32 true := ⟨fun _ s c =>
                                              ∃ v' rt',
                                                s = ⟨.code { env := [(xSent, v')], joins := [], result := none } kSent, [], rt'⟩ ∧
                                                c = ⟨[⟨xSent, v', .own 0⟩], Spec.noSlots⟩⟩
                                            let Rcomb := PendingPlus (Spec.RC.Listed mod names) mod R0
                                            have hBodies : ∀ f d t, Spec.RC.Listed mod names f d t →
                                                Spec.RC.Enters (a := .bits32) Rcomb mod f d.params t :=
                                              fun f d t hp => (hGood f hp.1 d t hp.2.1 hp.2.2).2 Rcomb
                                                (Spec.RC.callRules_of_good hGood (fun _ _ _ hq => PendingPlus.assumed hq))
                                            have hRetSent : Spec.RC.Returns Rcomb mod inBase [frSent] [] ty := by
                                              intro v' rt' hV
                                              change Spec.checkedValue v' ty = .ok v' at hV
                                              refine ⟨fun s c => s = ⟨.ret v', [frSent], rt'⟩ ∧ c = Spec.RC.cut [], ?_, ⟨rfl, rfl⟩⟩
                                              intro s c hSC
                                              rcases hSC with ⟨rfl, rfl⟩
                                              intro own p
                                              let sc' : Spec.Scope .bits32 := { env := [(xSent, v')], joins := [], result := none }
                                              let dst : Spec.Cut .bits32 := ⟨[⟨xSent, v', .own 0⟩], Spec.noSlots⟩
                                              have hStepEq : ∀ o, Spec.step mod p o ⟨.ret v', [frSent], rt'⟩ =
                                                  .inr ⟨.code sc' kSent, [], rt'⟩ := by
                                                intro o
                                                simp [Spec.step, Spec.advance, frSent, Spec.continueLet, hV, sc',
                                                  bind, Except.bind, pure, Except.pure]
                                              refine ⟨dst, .inr ⟨rfl, fun o _ _ => ⟨?_, ?_⟩⟩, ?_⟩
                                              · intro nxt hStep
                                                rw [hStepEq o] at hStep; cases hStep
                                                have hRootsEq :
                                                    (⟨.code sc' kSent, [], rt'⟩ : Spec.State .bits32).roots mod (Spec.locals dst.vars inBase) =
                                                    (⟨.ret v', [frSent], rt'⟩ : Spec.State .bits32).roots mod (Spec.locals (a := .bits32) [] inBase) := by
                                                  simp only [Spec.State.roots, Spec.savedRoots, Spec.locals, dst, frSent, Spec.Roots.add]
                                                  cases hLoc : v'.loc?
                                                  · rfl
                                                  · have hMode : (Spec.ResultMode.owned == Spec.ResultMode.borrowed) = false := rfl
                                                    simp [hMode]
                                                refine ⟨rfl, ⟨Spec.noSlots, Spec.noSlots, _, _, .refl, ⟨rfl, rfl⟩, ?_⟩, ?_⟩
                                                · rw [hRootsEq]; exact .refl
                                                · rw [hRootsEq]
                                                  exact ⟨fun i hi => by
                                                      obtain ⟨c, hC, hDisj⟩ := own.heap.loans i hi
                                                      rcases hDisj with hOwn | hSlot | hPers | hFroz
                                                      · exact .inl hOwn
                                                      · exact .inr (.inl (by
                                                          have hPos : 0 < Spec.slotCount rt'.heap Spec.noSlots i := hSlot
                                                          unfold Spec.slotCount at hPos
                                                          obtain ⟨j, hj, hOutPos⟩ : ∃ j ∈ List.range rt'.heap.size,
                                                              0 < Spec.outgoing Spec.noSlots j i rt'.heap[j]? := by
                                                            by_contra hAll
                                                            have hZero : ((List.range rt'.heap.size).map fun j =>
                                                                Spec.outgoing Spec.noSlots j i rt'.heap[j]?).sum = 0 :=
                                                              List.sum_eq_zero (fun _ hm => by
                                                                obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
                                                                exact Nat.eq_zero_of_not_pos (fun hPosJ => hAll ⟨j, hj, hPosJ⟩))
                                                            omega
                                                          cases hCell : rt'.heap[j]? with
                                                          | none => simp [Spec.outgoing, hCell] at hOutPos
                                                          | some cj =>
                                                              simp only [Spec.outgoing, hCell] at hOutPos
                                                              split at hOutPos
                                                              · rename_i hLive
                                                                obtain ⟨b, hb, hPred⟩ := List.countP_pos_iff.mp hOutPos
                                                                simp only [Spec.noSlots, Bool.not_false, Bool.true_and, beq_iff_eq] at hPred
                                                                cases hFld : cj.object.fields[b]? with
                                                                | none => simp [hFld] at hPred
                                                                | some fld =>
                                                                    simp only [hFld, Option.bind_some] at hPred
                                                                    exact ⟨j, cj, b, fld, hCell, hLive, hFld, rfl, hPred⟩
                                                              · omega))
                                                      · exact .inr (.inr ⟨c, hC,
                                                          (by obtain ⟨c', hc', hl'⟩ := own.heap.rootsLive i (List.mem_append_right _ hi); rw [hC] at hc'; cases hc'; exact hl'),
                                                          .inl hPers⟩)
                                                      · exact .inr (.inr ⟨c, hC,
                                                          (by obtain ⟨c', hc', hl'⟩ := own.heap.rootsLive i (List.mem_append_right _ hi); rw [hC] at hc'; cases hc'; exact hl'),
                                                          .inr hFroz⟩),
                                                    fun _ _ h => by cases h⟩
                                              · intro tr hBad; rw [hStepEq o] at hBad; cases hBad
                                              · intro o _ nxt hStep
                                                rw [hStepEq o] at hStep; cases hStep
                                                exact .inr (PendingPlus.close (.inl ⟨v', rt', rfl, rfl⟩))
                                            have hStackSent : Spec.RC.Stack mod inBase [frSent] ([] : Spec.Locals .bits32) :=
                                              ⟨rfl, fun _ => rfl, fun _ h => by cases h⟩
                                            have hReadySent0 : Spec.RC.Ready Rcomb mod inBase
                                                ⟨.code { result := some ty } body, [frSent], inRt⟩ (Spec.RC.cut []) :=
                                              hChecked Rcomb (Spec.RC.callRules_of_good hGood (fun _ _ _ hq => PendingPlus.assumed hq))
                                                hStackSent hRetSent inRt { result := some ty } [] .nil rfl rfl .nil
                                            have hOwnSent0 : Spec.Owned mod ⟨.code { result := some ty } body, [frSent], inRt⟩
                                                [] Spec.noSlots inBase := by
                                              have hGr : Spec.GroundRule mod inRt (.call entry #[]) [] :=
                                                .enter found hParamsEmpty repr hVal plan
                                              have hProg := hGr.progress (p := Spec.stickyRcPolicy .bits32)
                                                (o := oracle) wf admissible hOwn0
                                              cases hProg with
                                              | done act => rw [act] at hS1; cases hS1
                                              | more act paid post =>
                                                  rw [act] at hS1; cases hS1
                                                  have hOwn1 : Spec.Owned mod ⟨.code { result := some ty } body, [fr0], inRt⟩
                                                      [] Spec.noSlots inBase :=
                                                    ⟨post.aligned, Spec.step_ownership wf admissible hOwn0.heap paid act⟩
                                                  have hSameRoots :
                                                      (⟨.code { result := some ty } body, [frSent], inRt⟩ : Spec.State .bits32).roots mod
                                                        (Spec.locals (a := .bits32) [] inBase) =
                                                      (⟨.code { result := some ty } body, [fr0], inRt⟩ : Spec.State .bits32).roots mod
                                                        (Spec.locals (a := .bits32) [] inBase) := by
                                                    cases plan <;> simp [Spec.State.roots, Spec.savedRoots, frSent]
                                                  exact ⟨rfl, hSameRoots.symm ▸ hOwn1.heap⟩
                                            have hWalkSent : ∀ j, j ≤ m →
                                                ∀ sOrig, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                                  ⟨.code { result := some ty } body, [], inRt⟩ j = .inr sOrig →
                                                ∃ c, Spec.Owned mod ⟨sOrig.control, sOrig.frames ++ [frSent], sOrig.rt⟩
                                                    c.vars c.slots inBase ∧
                                                  Spec.RC.Ready Rcomb mod inBase
                                                    ⟨sOrig.control, sOrig.frames ++ [frSent], sOrig.rt⟩ c := by
                                              intro j; induction j with
                                              | zero =>
                                                  intro _ sOrig h0; cases h0
                                                  exact ⟨Spec.RC.cut [], hOwnSent0, hReadySent0⟩
                                              | succ j ih =>
                                                  intro hLe sOrig hAtJ1
                                                  rw [Spec.atTime] at hAtJ1
                                                  cases hPrev : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                                      ⟨.code { result := some ty } body, [], inRt⟩ j with
                                                  | inl _ => rw [hPrev] at hAtJ1; cases hAtJ1
                                                  | inr sPrev =>
                                                      rw [hPrev] at hAtJ1
                                                      obtain ⟨cPrev, ownPrev, readyPrev⟩ := ih (Nat.le_of_succ_le hLe) sPrev hPrev
                                                      have hStepF : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                                                          ⟨sPrev.control, sPrev.frames ++ [frSent], sPrev.rt⟩ =
                                                          .inr ⟨sOrig.control, sOrig.frames ++ [frSent], sOrig.rt⟩ :=
                                                        step_append_frames trivial hAtJ1
                                                      obtain ⟨dst, rule, hNext⟩ :=
                                                        PendingPlus.step_closed hBodies readyPrev ownPrev (Spec.stickyRcPolicy .bits32)
                                                      have hUse : Spec.Aligned dst.vars sOrig.control (sOrig.frames ++ [frSent]) ∧
                                                          Spec.StepUse mod ⟨sPrev.control, sPrev.frames ++ [frSent], sPrev.rt⟩
                                                            ⟨sOrig.control, sOrig.frames ++ [frSent], sOrig.rt⟩
                                                            cPrev.slots dst.slots
                                                            (Spec.locals cPrev.vars inBase) (Spec.locals dst.vars inBase) := by
                                                        rcases rule with plain | ⟨_, soft⟩
                                                        · have run := plain.progress (policy := Spec.stickyRcPolicy .bits32) wf admissible ownPrev
                                                          cases run with
                                                          | done act => rw [act] at hStepF; cases hStepF
                                                          | more act paid post => rw [act] at hStepF; cases hStepF; exact ⟨post.aligned, paid⟩
                                                        · exact (soft oracle admissible wf).1 _ hStepF
                                                      have hOwnNext : Spec.Owned mod ⟨sOrig.control, sOrig.frames ++ [frSent], sOrig.rt⟩
                                                          dst.vars dst.slots inBase :=
                                                        ⟨hUse.1, Spec.step_ownership wf admissible ownPrev.heap hUse.2 hStepF⟩
                                                      rcases hNext oracle admissible _ hStepF with hRNext | hR0
                                                      · exact ⟨dst, hOwnNext, hRNext⟩
                                                      · obtain ⟨_, _, hEqS, _⟩ := hR0
                                                        have hFr : sOrig.frames ++ [frSent] = [] := congrArg Spec.State.frames hEqS
                                                        simp at hFr
                                            obtain ⟨cM, ownM, readyM⟩ := hWalkSent m (Nat.le_refl _) ⟨.ret v, [], rtMid⟩ hBaseM
                                            dsimp only [List.nil_append] at ownM readyM
                                            let scFinal : Spec.Scope .bits32 := { env := [(xSent, v)], joins := [], result := none }
                                            have hFinalStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                                                ⟨.ret v, [frSent], rtMid⟩ = .inr ⟨.code scFinal kSent, [], rtMid⟩ := by
                                              simp [Spec.step, Spec.advance, frSent, Spec.continueLet, hHasTy, scFinal,
                                                bind, Except.bind, pure, Except.pure]
                                            obtain ⟨dst, rule, hNext⟩ :=
                                              PendingPlus.step_closed hBodies readyM ownM (Spec.stickyRcPolicy .bits32)
                                            have hUse : Spec.Aligned dst.vars (.code scFinal kSent) [] ∧
                                                Spec.StepUse mod ⟨.ret v, [frSent], rtMid⟩ ⟨.code scFinal kSent, [], rtMid⟩
                                                  cM.slots dst.slots
                                                  (Spec.locals cM.vars inBase) (Spec.locals dst.vars inBase) := by
                                              rcases rule with plain | ⟨_, soft⟩
                                              · have run := plain.progress (policy := Spec.stickyRcPolicy .bits32) wf admissible ownM
                                                cases run with
                                                | done act => rw [act] at hFinalStep; cases hFinalStep
                                                | more act paid post => rw [act] at hFinalStep; cases hFinalStep; exact ⟨post.aligned, paid⟩
                                              · exact (soft oracle admissible wf).1 _ hFinalStep
                                            have hOwnFinal : Spec.Owned mod ⟨.code scFinal kSent, [], rtMid⟩
                                                dst.vars dst.slots inBase :=
                                              ⟨hUse.1, Spec.step_ownership wf admissible ownM.heap hUse.2 hFinalStep⟩
                                            have hOwnMid : Spec.Owned mod ⟨.ret v, [fr0], rtMid⟩ [] Spec.noSlots inBase := by
                                              rcases hNext oracle admissible _ hFinalStep with hReadyBad | hR0
                                              · obtain ⟨_, ruleBad, _⟩ :=
                                                  PendingPlus.step_closed hBodies hReadyBad hOwnFinal (Spec.stickyRcPolicy .bits32)
                                                have hGoesWrong : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                                                    ⟨.code scFinal kSent, [], rtMid⟩ = .inl (.goesWrong rtMid.trace) := by
                                                  simp [Spec.step, Spec.advance, Spec.runCode, scFinal, kSent, Spec.need,
                                                    bind, Except.bind]
                                                rcases ruleBad with plain | ⟨_, soft⟩
                                                · exact False.elim ((plain.progress (policy := Spec.stickyRcPolicy .bits32)
                                                    wf admissible hOwnFinal).safe rtMid.trace hGoesWrong)
                                                · have hSG := (soft oracle admissible wf).2 rtMid.trace hGoesWrong
                                                  dsimp only [kSent] at hSG
                                                  cases hSG with
                                                  | jump hLk _ _ => simp [scFinal] at hLk
                                              · obtain ⟨v', rt', hEqS, hEqC⟩ := hR0
                                                dsimp only [scFinal] at hEqS; cases hEqS
                                                rw [hEqC] at hOwnFinal
                                                have hRootsEq :
                                                    (⟨.code scFinal kSent, [], rtMid⟩ : Spec.State .bits32).roots mod
                                                      (Spec.locals [⟨xSent, v, .own 0⟩] inBase) =
                                                    (⟨.ret v, [fr0], rtMid⟩ : Spec.State .bits32).roots mod
                                                      (Spec.locals (a := .bits32) [] inBase) := by
                                                  cases plan <;> simp only [Spec.State.roots, Spec.savedRoots, Spec.locals, Spec.Roots.add]
                                                  all_goals
                                                    cases hLoc : v.loc?
                                                    · rfl
                                                    · have hMode : (Spec.ResultMode.owned == Spec.ResultMode.borrowed) = false := rfl
                                                      simp [hMode]
                                                cases plan <;> exact ⟨rfl, hRootsEq ▸ hOwnFinal.heap⟩
                                            have hGrPop : Spec.GroundRule mod rtMid (.ret v) [fr0] := by
                                              cases plan with
                                              | ground => exact .ground
                                              | load => exact .cache
                                            have hProgPop := hGrPop.progress (p := Spec.stickyRcPolicy .bits32)
                                              (o := oracle) wf admissible hOwnMid
                                            cases hProgPop with
                                            | done act => rw [act] at hPopStep; cases hPopStep
                                            | more act paid post =>
                                                rw [act] at hPopStep; cases hPopStep
                                                exact ⟨post.aligned, Spec.step_ownership wf admissible hOwnMid.heap paid act⟩
                                        rcases hKind with hGr | ⟨hLazy, hNotEager⟩
                                        · exact handleCold .ground (.ground hGr)
                                        · cases hCached : inRt.globals.lookup entry with
                                          | none => exact handleCold (.cache entry) (.load hLazy hNotEager hCached)
                                          | some v0 =>
                                              have hHitAdv := Spec.ground_hit (p := Spec.stickyRcPolicy .bits32)
                                                (o := oracle) (fr := []) found hParamsEmpty repr hLazy hCached
                                              have hS1Eq : s1 = ⟨.ret v0, [], inRt⟩ :=
                                                Sum.inr.inj (hS1.symm.trans (by simp [Spec.step, hHitAdv]))
                                              subst s1
                                              have hAt1K : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                                  ⟨.ret v0, [], inRt⟩ k' = .inr ⟨.ret v, [], rt⟩ := by
                                                rw [← hShift2 k' _ hS1]; exact hReached0
                                              cases k' with
                                              | succ k'' =>
                                                  have hSt1 : ∃ b, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                                                      ⟨.ret v0, [], inRt⟩ = .inl b := by
                                                    unfold Spec.step Spec.advance
                                                    cases hObs : Spec.observe inRt.heap v0 with
                                                    | error e =>
                                                        cases e with
                                                        | invalid => exact ⟨.goesWrong inRt.trace, by simp [hObs, bind, Except.bind]⟩
                                                        | failure w => exact ⟨.definedFail inRt.trace inRt.world w, by simp [hObs, bind, Except.bind]⟩
                                                    | ok ov => exact ⟨.terminates inRt.trace inRt.world ov, by simp [hObs, bind, Except.bind, pure, Except.pure]⟩
                                                  obtain ⟨b, hb⟩ := hSt1
                                                  have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                                      ⟨.ret v0, [], inRt⟩ 1 = .inl b := by
                                                    simp [Spec.atTime, hb]
                                                  have hSt := spec_stopped hAt1 (Nat.succ_le_succ (Nat.zero_le k''))
                                                  rw [hAt1K] at hSt; cases hSt
                                              | zero =>
                                                  cases hAt1K
                                                  have hHitRule : Spec.GroundRule mod rt (.call entry #[]) [] :=
                                                    .hit found hParamsEmpty repr hVal hLazy hCached
                                                  have hProg := hHitRule.progress (p := Spec.stickyRcPolicy .bits32)
                                                    (o := oracle) wf admissible hOwn0
                                                  cases hProg with
                                                  | done act => rw [act] at hS1; cases hS1
                                                  | more act paid post =>
                                                      rw [act] at hS1; cases hS1
                                                      exact ⟨post.aligned, Spec.step_ownership wf admissible hOwn0.heap paid act⟩
                      · -- Non-nullary entry (`decl.params.isEmpty = false`):
                        have hNotEmpty : decl.params.isEmpty = false := by
                          cases h : decl.params.isEmpty with
                          | false => rfl
                          | true => exact False.elim (hEmpty h)
                        have hArgsNotEmpty : input.args.isEmpty = false := by
                          simpa [Array.isEmpty, hArgsLen] using hNotEmpty
                        have hRegular : (mod.metaOf entry).initClass = .regular := by
                          have hAdv0 : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
                              ⟨.call entry input.args, [], input.rt⟩ = .ok (.inr s1) := by
                            unfold Spec.step at hS1; split at hS1 <;> cases hS1; assumption
                          simp only [Spec.advance] at hAdv0
                          obtain ⟨_, hInvk, _⟩ := bind_success hAdv0
                          unfold Spec.invoke at hInvk
                          rw [found] at hInvk
                          obtain ⟨d0, hD0, hInvk⟩ := bind_success hInvk; cases hD0
                          obtain ⟨_, _, hInvk⟩ := bind_success hInvk
                          rw [repr] at hInvk
                          obtain ⟨r0, hR0, hInvk⟩ := bind_success hInvk; cases hR0
                          cases hIC : (mod.metaOf entry).initClass with
                          | regular => rfl
                          | simpleGround | closedLazy | ioInit =>
                              simp [hIC, hArgsNotEmpty, Spec.ensure, bind, Except.bind] at hInvk
                          | initEffect | moduleInit =>
                              simp [hIC, Spec.ensure, bind, Except.bind] at hInvk
                        have hHasTy : Spec.checkedValue v ty = .ok v := by
                          have hTop : ∀ j sJ, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                              ⟨.call entry input.args, [], input.rt⟩ j = .inr sJ →
                              TopResultTy (some entry) ty sJ := by
                            intro j; induction j with
                            | zero => intro sJ hEq; cases hEq; exact rfl
                            | succ j ih =>
                                intro sJ hAtJ1
                                rw [Spec.atTime] at hAtJ1
                                cases hPrev : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                    ⟨.call entry input.args, [], input.rt⟩ j with
                                | inl _ => rw [hPrev] at hAtJ1; cases hAtJ1
                                | inr sPrev =>
                                    rw [hPrev] at hAtJ1
                                    exact topResultTy_step
                                      (fun e' he => by cases he; exact ⟨decl, found, hRegular, repr⟩)
                                      (ih sPrev hPrev) hAtJ1
                          exact hTop (k' + 1) ⟨.ret v, [], rt⟩ hReached0
                        exact owned_return_of_accepted accepted found hRegular repr entryArgs initial
                          admissible reached hHasTy

private theorem general_refines_artifact_core
    {mod : Spec.Module} {entry : Name}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {oracle : Spec.ExternalOracle .bits32} {f : Wasm.Function}
    (art : HostedArtifact) (expSym : HostedExport) (abi : HostedAbi)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    (selected : art.adapted.wasmModule.funcs[expSym.sourceIndex]? = some f)
    (services : HostServices) (tgt : TargetOracle)
    {src : SourceInput} {dst : TargetInit} {am0 : AddrMap}
    (onSourceFault :
      (∃ faultN faultTr, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry src.args src.rt) faultN = .inl (.goesWrong faultTr)) →
      OrdinaryTraps (services.trap tgt) ∧ TrapPreservesTrace (services.trap tgt))
    (legal : LegalInput mod entry (instanceSlots art) oracle
      (HeapRel (ClosureTables.ofModule art.symbolic)) HostedAbiMatches abi src)
    (related : StateRel (HeapRel (ClosureTables.ofModule art.symbolic))
      am0 src.rt dst.state src.base dst.hostAddrs)
    (hInitReady : (initializeInstance art dst (services.externals tgt)).host.failure? = none)
    (st0 : SimStateRel mod entry art (ClosureTables.ofModule art.symbolic)
      hosts services oracle tgt caches closureCands CustomFrame budgetGuard src dst am0
      (entryFrame (initializeInstance art dst (services.externals tgt)) f dst))
    (openObs : OpenStepObligations mod entry art (ClosureTables.ofModule art.symbolic)
      hosts services oracle tgt caches closureCands CustomFrame budgetGuard src dst am0
      (entryFrame (initializeInstance art dst (services.externals tgt)) f dst))
    {out : TargetBehavior}
    (run : (hostedModel services).Behaves tgt art expSym dst out) :
    ∃ sBeh,
      SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry src sBeh ∧
      Behavior.Refines Eq
        (ResultRel mod oracle (HeapRel (ClosureTables.ofModule art.symbolic)))
        ((hostedModel services).ValidCut tgt art expSym dst) out sBeh := by
  rcases general_behavior_core art expSym accepted admissible resolved
      selected hInitReady legal.trace legal.args legal.owned st0 openObs with
    ⟨finalN, finalRt, v, c, am', finalStore, final, hTr, hW, hCaches, hGenuine, hExt, fHeap, fVal, runs⟩ |
    ⟨finalN, finalTr, finalW, why, finalTgtTr, hSrcFail, hTr, runs⟩ |
    ⟨srcN, srcSt, witness, hSrcAt, _, validCut, runs⟩ |
    ⟨faultN, faultTr, hFault, hWrongPrefix⟩ |
    ⟨tr, w, hSrcSilent, runs⟩ |
    ⟨stream, hSrcReacts, runs⟩
  · rw [(runs out).mp run]
    have ownedFinal := owned_return_of_accepted_any accepted legal.args legal.owned admissible final
    refine ⟨_, source_of_owned_return legal.trace final ownedFinal, hTr, rfl, ?_⟩
    exact CacheView.result (input := src) (init := dst)
      (out := ⟨finalStore.host.runtime.heap, readInstance art dst finalStore⟩)
      hCaches related.host (fun _ _ _ h => hExt _ _ h) fHeap (hGenuine legal.caches) ownedFinal fVal
  · rw [(runs out).mp run]
    have hSrcBeh : SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry src
        (.definedFail (publicObservedTrace mod finalTr) finalW why) :=
      ⟨legal.trace, .definedFail finalTr finalW why, .finite hSrcFail, rfl⟩
    exact ⟨_, hSrcBeh, hTr, rfl, rfl⟩
  · rw [(runs out).mp run]
    obtain ⟨sBeh, hSB, _⟩ := sourceBehaves_unique mod (Spec.stickyRcPolicy .bits32) oracle entry src legal.trace
    have ⟨_, raw, hRawRuns, hRawMatch⟩ := hSB
    refine ⟨sBeh, hSB, ?_⟩
    cases hRawRuns with
    | @finite k _ hStop =>
        have hEx : ∃ m s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry src.args src.rt) m = .inr s ∧
            Spec.step mod (Spec.stickyRcPolicy .bits32) oracle s = .inl raw := by
          induction k with
          | zero => simp [Spec.atTime] at hStop
          | succ m ih =>
              rw [Spec.atTime] at hStop
              cases hP : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                  (Spec.start mod entry src.args src.rt) m with
              | inl b => rw [hP] at hStop; cases hStop; exact ih hP
              | inr s => rw [hP] at hStop; exact ⟨m, s, hP, hStop⟩
        obtain ⟨m, s, hAtS, hStepOut⟩ := hEx
        have hLe : srcN ≤ m := by
          apply Nat.le_of_not_lt; intro hLt
          have hSt := spec_stopped (by rw [Spec.atTime, hAtS]; exact hStepOut :
            Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry src.args src.rt) (m + 1) = .inl raw) hLt
          rw [hSrcAt] at hSt; cases hSt
        obtain ⟨_, _, hPubLe, hPubAt, hPubW⟩ := spec_atTime_trace_prefix hLe hSrcAt hAtS
        have hStepSW : match raw with
            | .terminates tr w _ | .definedFail tr w _ | .silentDiverges tr w => tr = s.rt.trace ∧ w = s.rt.world
            | .goesWrong tr => tr = s.rt.trace
            | .exhausted _ _ e => False
            | .reacts _ => False := by
          unfold Spec.step at hStepOut
          cases hAdv : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle s with
          | error err =>
              rw [hAdv] at hStepOut
              cases err with
              | invalid => cases hStepOut; rfl
              | failure _ => cases hStepOut; exact ⟨rfl, rfl⟩
          | ok res =>
              rw [hAdv] at hStepOut
              cases res with
              | inr _ => cases hStepOut
              | inl b' =>
                  cases hStepOut
                  unfold Spec.advance at hAdv
                  cases hCtrl : s.control <;> simp only [hCtrl] at hAdv
                  case code => obtain ⟨_, _, hAdv⟩ := bind_success hAdv; cases hAdv
                  case apply => obtain ⟨_, _, hAdv⟩ := bind_success hAdv; cases hAdv
                  case call => obtain ⟨_, _, hAdv⟩ := bind_success hAdv; cases hAdv
                  case «initialize» => obtain ⟨_, _, hAdv⟩ := bind_success hAdv; cases hAdv
                  case ret =>
                    cases hFr : s.frames with
                    | nil =>
                        simp only [hFr] at hAdv; obtain ⟨_, _, hAdv⟩ := bind_success hAdv
                        cases hAdv; exact ⟨rfl, rfl⟩
                    | cons top rest =>
                        simp only [hFr] at hAdv
                        cases top <;> dsimp only at hAdv <;>
                          first | cases hAdv | (obtain ⟨_, _, hAdv⟩ := bind_success hAdv; cases hAdv)
        have hPrefFin : ∀ {tr : Array (Spec.Event .bits32)} {w : Nat},
            tr = s.rt.trace → w = s.rt.world →
            TracePrefixRel Eq (publicObservedTrace mod srcSt.rt.trace) (publicObservedTrace mod tr) ∧
            ((publicObservedTrace mod srcSt.rt.trace).size = (publicObservedTrace mod tr).size →
              srcSt.rt.world = w) := by
          intro tr w rfl rfl
          refine ⟨⟨by simpa [publicObservedTrace] using hPubLe, fun i hi h2 => ?_⟩, fun hSz => ?_⟩
          · simp only [publicObservedTrace, Array.getElem_map]
            have hEqOpt := hPubAt i (by simpa [publicObservedTrace] using hi)
            rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by simpa [publicObservedTrace] using hi) hPubLe),
              Array.getElem?_eq_getElem (by simpa [publicObservedTrace] using hi)] at hEqOpt
            exact congrArg (observed mod) (Option.some.inj hEqOpt).symm
          · exact (hPubW (by simpa [publicObservedTrace] using hSz.symm)).symm
        cases raw with
        | terminates tr w obs =>
            obtain ⟨_, _, _, _, _, _, rfl⟩ := hRawMatch
            obtain ⟨hP, hW⟩ := hPrefFin hStepSW.1 hStepSW.2
            exact ⟨validCut, hP, hW⟩
        | definedFail tr w f =>
            subst sBeh
            obtain ⟨hP, hW⟩ := hPrefFin hStepSW.1 hStepSW.2
            exact ⟨validCut, hP, hW⟩
        | silentDiverges tr w =>
            subst sBeh
            obtain ⟨hP, hW⟩ := hPrefFin hStepSW.1 hStepSW.2
            exact ⟨validCut, hP, hW⟩
        | goesWrong tr =>
            subst sBeh
            obtain ⟨hP, _⟩ := hPrefFin hStepSW rfl
            exact ⟨validCut, .inl hP⟩
        | exhausted _ _ e => exact Empty.elim e
        | reacts _ => exact False.elim hStepSW
    | @silent sStates tr w hPath hSettles =>
        subst sBeh
        obtain ⟨cut, hCut⟩ := hSettles
        let m := max cut srcN
        obtain ⟨hTrM, hWM⟩ := hCut m (Nat.le_max_left _ _)
        obtain ⟨_, _, hPubLe, hPubAt, hPubW⟩ :=
          spec_atTime_trace_prefix (Nat.le_max_right cut srcN) hSrcAt (hPath.atTime_eq m)
        rw [hTrM] at hPubLe hPubAt hPubW
        rw [hWM] at hPubW
        refine ⟨validCut, ⟨by simpa [publicObservedTrace] using hPubLe, fun i hi h2 => ?_⟩, fun hSz => ?_⟩
        · simp only [publicObservedTrace, Array.getElem_map]
          have hEqOpt := hPubAt i (by simpa [publicObservedTrace] using hi)
          rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by simpa [publicObservedTrace] using hi) hPubLe),
            Array.getElem?_eq_getElem (by simpa [publicObservedTrace] using hi)] at hEqOpt
          exact congrArg (observed mod) (Option.some.inj hEqOpt).symm
        · exact (hPubW (by simpa [publicObservedTrace] using hSz.symm)).symm
    | @reactive sStates sEvents hPath hEmits =>
        subst sBeh
        have hAtN : sStates srcN = srcSt := Sum.inr.inj ((hPath.atTime_eq srcN).symm.trans hSrcAt)
        have hOfFn : srcSt.rt.trace = Array.ofFn (fun j : Fin srcSt.rt.trace.size => sEvents j) := by
          apply Array.ext (by simp)
          intro j h1 h2
          simp only [Array.getElem_ofFn]
          have hE := hEmits.1 srcN j (by rw [hAtN]; exact h1)
          rw [hAtN, Array.getElem?_eq_getElem h1] at hE
          exact Option.some.inj hE
        have hPrefN : Spec.publicPrefix mod sEvents srcSt.rt.trace.size =
            Spec.publicTrace mod srcSt.rt.trace := by
          unfold Spec.publicPrefix; rw [← hOfFn]
        by_cases hInf : Spec.InfinitelyPublic mod sEvents
        · rw [Spec.publicBehavior_reacts _ hInf]
          refine ⟨validCut, fun i hi => ?_⟩
          have hi' : i < (Spec.publicPrefix mod sEvents srcSt.rt.trace.size).size := by
            rw [hPrefN]; simpa [publicObservedTrace] using hi
          have hSt := (publicPrefix_getElem_eq_publicIndex hInf srcSt.rt.trace.size).2.2 i hi'
          simp only [publicObservedTrace, Array.getElem_map]
          rw [hPrefN, Array.getElem?_eq_getElem (by simpa [publicObservedTrace] using hi)] at hSt
          exact congrArg (observed mod) (Option.some.inj hSt)
        · obtain ⟨cut, hNoAfter, _, hPubEq⟩ := Spec.publicBehavior_silent src.rt.world hInf
          rw [hPubEq]
          have hExM : ∃ m, srcN ≤ m ∧ cut ≤ (sStates m).rt.trace.size := by
            cases cut with
            | zero => exact ⟨srcN, Nat.le_refl _, Nat.zero_le _⟩
            | succ c =>
                obtain ⟨m, hm⟩ := hEmits.2 c
                refine ⟨max m srcN, Nat.le_max_right _ _, ?_⟩
                obtain ⟨hLe, _⟩ := spec_atTime_trace_prefix (Nat.le_max_left m srcN)
                  (hPath.atTime_eq m) (hPath.atTime_eq (max m srcN))
                omega
          obtain ⟨m, hmGe, hCutLe⟩ := hExM
          obtain ⟨_, _, hPubLe, hPubAt, hPubW⟩ :=
            spec_atTime_trace_prefix hmGe hSrcAt (hPath.atTime_eq m)
          have hPrefM : Spec.publicPrefix mod sEvents cut = Spec.publicTrace mod (sStates m).rt.trace := by
            have hOfFnM : Array.ofFn (fun i : Fin cut => sEvents i) = (sStates m).rt.trace.extract 0 cut := by
              apply Array.ext (by simp [Array.size_extract, hCutLe])
              intro i h1 h2
              simp only [Array.getElem_ofFn, Array.getElem_extract, Nat.zero_add]
              have hLtM : i < (sStates m).rt.trace.size := by simp at h1; omega
              have hE := hEmits.1 m i hLtM
              rw [Array.getElem?_eq_getElem hLtM] at hE
              exact (Option.some.inj hE).symm
            have hSplitM : (sStates m).rt.trace =
                (sStates m).rt.trace.extract 0 cut ++ (sStates m).rt.trace.extract cut (sStates m).rt.trace.size := by
              rw [Array.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
                Nat.max_eq_right hCutLe, Array.extract_size]
            have hSufNoPub : ((sStates m).rt.trace.extract cut (sStates m).rt.trace.size).filter (Spec.isPublic mod) = #[] := by
              apply Array.eq_empty_of_size_eq_zero
              by_contra hPos
              have hGt : 0 < (((sStates m).rt.trace.extract cut (sStates m).rt.trace.size).filter (Spec.isPublic mod)).size :=
                Nat.pos_of_ne_zero hPos
              obtain ⟨hIn, hPub⟩ := Array.mem_filter.mp (Array.getElem_mem hGt)
              obtain ⟨idx, hIdxLt, hIdxEq⟩ := Array.mem_iff_getElem.mp hIn
              rw [Array.getElem_extract] at hIdxEq
              have hFullLt : cut + idx < (sStates m).rt.trace.size := by simp [Array.size_extract] at hIdxLt; omega
              have hE := hEmits.1 m (cut + idx) hFullLt
              rw [Array.getElem?_eq_getElem hFullLt, hIdxEq] at hE
              have hSEq : sEvents (cut + idx) = _ := (Option.some.inj hE).symm
              rw [← hSEq] at hPub
              exact Bool.false_ne_true ((hNoAfter (cut + idx) (Nat.le_add_right _ _)).symm.trans hPub)
            unfold Spec.publicPrefix Spec.publicTrace
            rw [hOfFnM]
            conv_rhs => rw [hSplitM]
            rw [Array.filter_append Array.size_append, hSufNoPub, Array.append_empty]
          refine ⟨validCut, ⟨by simpa [publicObservedTrace, hPrefM] using hPubLe, fun i hi h2 => ?_⟩, fun hSz => ?_⟩
          · simp only [publicObservedTrace, hPrefM, Array.getElem_map]
            have hEqOpt := hPubAt i (by simpa [publicObservedTrace] using hi)
            rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by simpa [publicObservedTrace] using hi) hPubLe),
              Array.getElem?_eq_getElem (by simpa [publicObservedTrace] using hi)] at hEqOpt
            exact congrArg (observed mod) (Option.some.inj hEqOpt).symm
          · have hWorldCut : Spec.worldAt src.rt.world sEvents cut = (sStates m).rt.world := by
              have hFindR : ∃ r ≤ m, (sStates r).rt.trace.size = cut := by
                have h0 : (sStates 0).rt.trace.size = 0 := by rw [hPath.start]; exact legal.trace ▸ rfl
                have go : ∀ k, cut ≤ (sStates k).rt.trace.size → ∃ r ≤ k, (sStates r).rt.trace.size = cut := by
                  intro k; induction k with
                  | zero => intro h; rw [h0] at h; exact ⟨0, Nat.le_refl _, by omega⟩
                  | succ k' ih =>
                      intro hLe
                      rcases Spec.step_records (hPath.follows k') with ⟨hTrEq, _⟩ | ⟨e, hPush, _⟩
                      · rw [hTrEq] at hLe; obtain ⟨r, hr, hEq⟩ := ih hLe; exact ⟨r, Nat.le_succ_of_le hr, hEq⟩
                      · rw [hPush, Array.size_push] at hLe
                        by_cases hHit : (sStates k').rt.trace.size + 1 = cut
                        · exact ⟨k' + 1, Nat.le_refl _, by rw [hPush, Array.size_push, hHit]⟩
                        · obtain ⟨r, hr, hEq⟩ := ih (by omega); exact ⟨r, Nat.le_succ_of_le hr, hEq⟩
                exact go m hCutLe
              obtain ⟨r, hRLeM, hRSz⟩ := hFindR
              have hWorldAtR : Spec.worldAt src.rt.world sEvents cut = (sStates r).rt.world := by
                cases cut with
                | zero =>
                    simp only [Spec.worldAt]
                    have h0 : (sStates 0).rt.trace.size = 0 := by rw [hPath.start]; exact legal.trace ▸ rfl
                    have hPub0 : (Spec.publicTrace mod (sStates r).rt.trace).size =
                        (Spec.publicTrace mod (sStates 0).rt.trace).size := by
                      rw [Array.eq_empty_of_size_eq_zero hRSz, Array.eq_empty_of_size_eq_zero h0]
                    have hW0 := (spec_atTime_trace_prefix (Nat.zero_le r) (hPath.atTime_eq 0) (hPath.atTime_eq r)).2.2.2.2 hPub0
                    rw [hW0, hPath.start]; rfl
                | succ c =>
                    have hLastPush : ∃ r0 < r, (sStates r0).rt.trace.size = c ∧
                        (sStates (r0 + 1)).rt.trace.size = c + 1 := by
                      have h0 : (sStates 0).rt.trace.size = 0 := by rw [hPath.start]; exact legal.trace ▸ rfl
                      have go : ∀ k, (sStates k).rt.trace.size = c + 1 →
                          ∃ r0 < k, (sStates r0).rt.trace.size = c ∧ (sStates (r0 + 1)).rt.trace.size = c + 1 := by
                        intro k; induction k with
                        | zero => omega
                        | succ k' ih =>
                            intro hSz
                            rcases Spec.step_records (hPath.follows k') with ⟨hTrEq, _⟩ | ⟨e, hPush, _⟩
                            · rw [hTrEq] at hSz; obtain ⟨r0, hr0, h1, h2⟩ := ih hSz; exact ⟨r0, Nat.lt_succ_of_lt hr0, h1, h2⟩
                            · rw [hPush, Array.size_push] at hSz
                              exact ⟨k', Nat.lt_succ_self _, by omega, by rw [hPush, Array.size_push]; omega⟩
                      exact go r hRSz
                    obtain ⟨r0, hR0Lt, hSzR0, hSzR01⟩ := hLastPush
                    rcases Spec.step_records (hPath.follows r0) with ⟨hTrEq, _⟩ | ⟨e, hPush, hWE⟩
                    · rw [hTrEq] at hSzR01; omega
                    · have hEvC := hEmits.1 (r0 + 1) c (by omega)
                      simp only [hPush, Array.getElem?_push, hSzR0, ↓reduceIte, Option.some.injEq] at hEvC
                      subst e
                      have hPubSame : (Spec.publicTrace mod (sStates r).rt.trace).size =
                          (Spec.publicTrace mod (sStates (r0 + 1)).rt.trace).size := by
                        obtain ⟨_, hAt, _, _, _⟩ := spec_atTime_trace_prefix hR0Lt (hPath.atTime_eq (r0 + 1)) (hPath.atTime_eq r)
                        have hSameTr : (sStates r).rt.trace = (sStates (r0 + 1)).rt.trace := by
                          apply Array.ext (by omega)
                          intro i hi1 hi2
                          have := hAt i hi2
                          rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2] at this
                          exact Option.some.inj this
                        rw [hSameTr]
                      have hWStay := (spec_atTime_trace_prefix hR0Lt (hPath.atTime_eq (r0 + 1)) (hPath.atTime_eq r)).2.2.2.2 hPubSame
                      simp only [Spec.worldAt, hWStay, hWE]
              have hPubRM : (Spec.publicTrace mod (sStates m).rt.trace).size =
                  (Spec.publicTrace mod (sStates r).rt.trace).size := by
                obtain ⟨_, hAtRM, _, _, _⟩ := spec_atTime_trace_prefix hRLeM (hPath.atTime_eq r) (hPath.atTime_eq m)
                have hREqExt : (sStates r).rt.trace = (sStates m).rt.trace.extract 0 cut := by
                  apply Array.ext (by simp [Array.size_extract, hRSz, hCutLe])
                  intro i h1 h2
                  simp only [Array.getElem_extract, Nat.zero_add]
                  have hLtM : i < (sStates m).rt.trace.size := by omega
                  have := hAtRM i h1
                  rw [Array.getElem?_eq_getElem hLtM, Array.getElem?_eq_getElem h1] at this
                  exact (Option.some.inj this).symm
                have hOfFnR : Array.ofFn (fun i : Fin cut => sEvents i) = (sStates r).rt.trace := by
                  rw [hREqExt]
                  apply Array.ext (by simp [Array.size_extract, hCutLe])
                  intro i h1 h2
                  simp only [Array.getElem_ofFn, Array.getElem_extract, Nat.zero_add]
                  have hLtM : i < (sStates m).rt.trace.size := by simp at h1; omega
                  have hE := hEmits.1 m i hLtM
                  rw [Array.getElem?_eq_getElem hLtM] at hE
                  exact (Option.some.inj hE).symm
                rw [← hPrefM]; unfold Spec.publicPrefix; rw [hOfFnR]
              have hWRM := (spec_atTime_trace_prefix hRLeM (hPath.atTime_eq r) (hPath.atTime_eq m)).2.2.2.2 hPubRM
              rw [hWorldAtR, hWRM]
            rw [hWorldCut]
            exact (hPubW (by simpa [publicObservedTrace, hPrefM] using hSz.symm)).symm
  · have hSrcWrong : SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry src
        (.goesWrong (publicObservedTrace mod faultTr)) :=
      ⟨legal.trace, .goesWrong faultTr, .finite hFault, rfl⟩
    obtain ⟨hOrd, hTrP⟩ := onSourceFault ⟨faultN, faultTr, hFault⟩
    exact ⟨_, hSrcWrong, hWrongPrefix hOrd hTrP out run⟩
  · rw [(runs out).mp run]
    exact ⟨.silentDiverges tr w, hSrcSilent, ⟨rfl, fun _ _ _ => rfl⟩, rfl⟩
  · rw [(runs out).mp run]
    exact ⟨.reacts stream, hSrcReacts, fun _ => rfl⟩

/-- **Pre-tail-call base artifact refinement (`general_refines_artifact`):**
THE real base theorem of Part 1! Proves per-input refinement on raw pre-tail-call
`(art : HostedArtifact) (expSym : HostedExport) (abi : HostedAbi)` under `Accepted`
alone (NO `checkOwnership`/`NoFault`, NO `Frugal`, NO `ownedReturn`, and NO assumption
that a second `CompiledArtifact` exists!). Composes directly with `TailCallRefinement`
and `ExportRoutingRefinement`. -/
theorem general_refines_artifact
    {mod : Spec.Module} {entry : Name}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {oracle : Spec.ExternalOracle .bits32} {f : Wasm.Function}
    (art : HostedArtifact) (expSym : HostedExport) (abi : HostedAbi)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    (selected : art.adapted.wasmModule.funcs[expSym.sourceIndex]? = some f)
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt))
    (trapTrace : TrapPreservesTrace (services.trap tgt))
    {src : SourceInput} {dst : TargetInit} {am0 : AddrMap}
    (legal : LegalInput mod entry (instanceSlots art) oracle
      (HeapRel (ClosureTables.ofModule art.symbolic)) HostedAbiMatches abi src)
    (related : StateRel (HeapRel (ClosureTables.ofModule art.symbolic))
      am0 src.rt dst.state src.base dst.hostAddrs)
    (hInitReady : (initializeInstance art dst (services.externals tgt)).host.failure? = none)
    (st0 : SimStateRel mod entry art (ClosureTables.ofModule art.symbolic)
      hosts services oracle tgt caches closureCands CustomFrame budgetGuard src dst am0
      (entryFrame (initializeInstance art dst (services.externals tgt)) f dst))
    (openObs : OpenStepObligations mod entry art (ClosureTables.ofModule art.symbolic)
      hosts services oracle tgt caches closureCands CustomFrame budgetGuard src dst am0
      (entryFrame (initializeInstance art dst (services.externals tgt)) f dst))
    {out : TargetBehavior}
    (run : (hostedModel services).Behaves tgt art expSym dst out) :
    ∃ sBeh,
      SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry src sBeh ∧
      Behavior.Refines Eq
        (ResultRel mod oracle (HeapRel (ClosureTables.ofModule art.symbolic)))
        ((hostedModel services).ValidCut tgt art expSym dst) out sBeh :=
  general_refines_artifact_core art expSym abi accepted admissible resolved selected
    services tgt (fun _ => ⟨ordinary, trapTrace⟩) legal related hInitReady st0 openObs run

/-- **Art-scoped frugal non-exhaustion theorem (`general_noExhaustion`):**
Proves absence of heap exhaustion on a raw `(art : HostedArtifact) (expSym : HostedExport)`
for ANY frugal admissible source oracle `frugalOracle` at `ClosureTables.ofModule art.symbolic`
(requires NO `GenuineCaches mod frugalOracle src.rt`!). Used as Run 2 in two-run
`general_meetsContract`, tied to Run 1 by target determinism. -/
theorem general_noExhaustion
    {mod : Spec.Module} {entry : Name}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {frugalOracle : Spec.ExternalOracle .bits32} {f : Wasm.Function}
    (art : HostedArtifact) (expSym : HostedExport)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod frugalOracle)
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    (selected : art.adapted.wasmModule.funcs[expSym.sourceIndex]? = some f)
    (services : HostServices) (tgt : TargetOracle)
    {src : SourceInput} {dst : TargetInit} {am0 : AddrMap}
    (hTrace : src.rt.trace = #[])
    (hArgs : Spec.EntryArgs mod entry src.args src.base)
    (hOwned : Spec.Owned mod (Spec.start mod entry src.args src.rt) [] Spec.noSlots src.base)
    (hGuard : budgetGuard)
    (hWithin : WithinCharge dst.state.mem src.rt.heap)
    (hSmall : SmallRun mod frugalOracle entry src)
    (hInitReady : (initializeInstance art dst (services.externals tgt)).host.failure? = none)
    (st0 : SimStateRel mod entry art (ClosureTables.ofModule art.symbolic)
      hosts services frugalOracle tgt caches closureCands CustomFrame budgetGuard src dst am0
      (entryFrame (initializeInstance art dst (services.externals tgt)) f dst))
    (openObs : OpenStepObligations mod entry art (ClosureTables.ofModule art.symbolic)
      hosts services frugalOracle tgt caches closureCands CustomFrame budgetGuard src dst am0
      (entryFrame (initializeInstance art dst (services.externals tgt)) f dst))
    {tr : Array Observed} {w : Nat} {ev : ExhaustionWitness}
    (noExhaustOnSourceFault :
      ∀ {faultN : Nat} {faultTr : Array (Spec.Event .bits32)},
        Spec.atTime mod (Spec.stickyRcPolicy .bits32) frugalOracle
          (Spec.start mod entry src.args src.rt) faultN = .inl (.goesWrong faultTr) →
        ¬ (hostedModel services).Behaves tgt art expSym dst (.exhausted tr w ev))
    (exhausted : (hostedModel services).Behaves tgt art expSym dst (.exhausted tr w ev)) :
    False := by
  rcases general_behavior_core art expSym accepted admissible resolved selected
      hInitReady hTrace hArgs hOwned st0 openObs with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, runs⟩ |
    ⟨_, _, _, _, _, _, _, runs⟩ |
    ⟨_, _, _, _, noRoom, _, _⟩ |
    ⟨faultN, faultTr, hFault, _⟩ |
    ⟨_, _, _, runs⟩ |
    ⟨_, _, runs⟩
  · cases (runs _).mp exhausted
  · cases (runs _).mp exhausted
  · exact noRoom hGuard (WithinCharge.budget hWithin) (fun n s hAt => (hSmall n s hAt).1)
  · exact noExhaustOnSourceFault hFault exhausted
  · cases (runs _).mp exhausted
  · cases (runs _).mp exhausted

/-- **Tier-1 `ArtifactRefines` (`general_artifactRefines`):**
Proves the `ArtifactRefines` component of `MeetsContract (hostedModel services) art oracle tgt`
for a Tier-1 accepted entry, given the entry relation, open cases, host resolution and trap laws. -/
theorem general_artifactRefines
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {oracle : Spec.ExternalOracle .bits32}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt))
    (trapTrace : TrapPreservesTrace (services.trap tgt))
    (initAndObs :
      ∀ (input : SourceInput) (init : TargetInit) (am0 : AddrMap) (f : Wasm.Function),
        art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f →
        input.rt.trace = #[] →
        Spec.EntryArgs mod entry input.args input.base →
        Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base →
        init.world = input.rt.world →
        StateRel (HeapRel (ClosureTables.ofModule art.artifact.symbolic))
          am0 input.rt init.state input.base init.hostAddrs →
        TraceRel (SpecValueRel am0) init.args input.args →
        (initializeInstance art.artifact init (services.externals tgt)).host.failure? = none ∧
        Nonempty (SimStateRel mod entry art.artifact (ClosureTables.ofModule art.artifact.symbolic)
          hosts services oracle tgt caches closureCands CustomFrame budgetGuard input init am0
          (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init)) ∧
        Nonempty (OpenStepObligations mod entry art.artifact (ClosureTables.ofModule art.artifact.symbolic)
          hosts services oracle tgt caches closureCands CustomFrame budgetGuard input init am0
          (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init))) :
    ArtifactRefines art Eq
      (ResultRel mod oracle ((hostedModel services).HeapRel art.artifact))
      ((hostedModel services).ValidCut tgt art.artifact art.exportSymbol)
      (LegalInput mod entry ((hostedModel services).slots art.artifact) oracle
        ((hostedModel services).HeapRel art.artifact) (hostedModel services).AbiMatches)
      (RelatedStart ((hostedModel services).HeapRel art.artifact))
      (SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry)
      ((hostedModel services).Behaves tgt) := by
  let tables := ClosureTables.ofModule art.artifact.symbolic
  change ArtifactRefines art Eq (ResultRel mod oracle (LiveMappedHeapRel tables)) _
    (LegalInput mod entry ((hostedModel services).slots art.artifact) oracle
      (LiveMappedHeapRel tables) (hostedModel services).AbiMatches)
    (RelatedStart (LiveMappedHeapRel tables)) _ _
  rw [live_artifact_iff]
  obtain ⟨_, _, f, selected, _⟩ := compiled_function art
  refine ⟨?_, ?_, ?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨b, runs⟩ := (hostedModel services).total tgt art.artifact art.exportSymbol dst
    exact ⟨_, b, runs, rfl⟩
  · intro src dst legal start out run
    obtain ⟨hWorld, am0, related, hArgs⟩ := start
    obtain ⟨hInitReady, ⟨st0⟩, ⟨openObs⟩⟩ :=
      initAndObs src dst am0 f selected legal.trace legal.args legal.owned hWorld related hArgs
    exact general_refines_artifact art.artifact art.exportSymbol art.abi
      accepted admissible resolved selected services tgt ordinary trapTrace
      legal related hInitReady st0 openObs run

/-- Unconditional `ValidCutIsReal` for any hosted compiled artifact. -/
theorem general_validCutIsReal
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (services : HostServices) (oracle : Spec.ExternalOracle .bits32) (tgt : TargetOracle) :
    ValidCutIsReal art
      ((hostedModel services).ValidCut tgt art.artifact art.exportSymbol)
      (LegalInput mod entry ((hostedModel services).slots art.artifact) oracle
        ((hostedModel services).HeapRel art.artifact) (hostedModel services).AbiMatches)
      (RelatedStart ((hostedModel services).HeapRel art.artifact))
      ((hostedModel services).Behaves tgt) := by
  intro _ _ _ _ _ _ _ cut
  exact hostedModel.cut_real cut

/-- **Hosted Wave 5 v3 general two-run contract theorem (`general_meetsContract`):**
Universally quantified `MeetsContract (hostedModel services) art oracle tgt`
with `Accepted`, the open cases and the additional hypotheses below.
- **Run 1** runs the simulation on the caller's `oracle` (possibly non-frugal) to prove
  `ArtifactRefines` (using `CacheView.result` + `legal.caches`).
- **Run 2** runs the simulation on the frugal oracle from `headroom` (without needing
  `GenuineCaches` for that oracle) with `budgetGuard := Frugal mod (LiveMappedHeapRel tables) srcOracle tgt`
  to prove `NoExhaustionWithinHeadroom`; target determinism ties both runs to the same behavior.

The checked compilation supplies the resolver and its exact result to `initAndObs`.
The six remaining hypotheses beyond `Contract.Correct` are
1. `noGround`: `NoSimpleGround mod` (repeated evaluation may be observable)
2. `ordinary`: `OrdinaryTraps (services.trap tgt)` (only needed on source fault)
3. `trapTrace`: `TrapPreservesTrace (services.trap tgt)` (only needed on source fault)
4. `headroomFrugal`: bridges `chargedBudget`'s existential `tables₂` to `art`'s own
   `ClosureTables.ofModule art.artifact.symbolic` (becomes `rfl` once `TargetModel.FitsHeadroom` takes `art`)
5. `noExhaustOnSourceFault`: isolates the `ShapeGuard.argument` Tier-1 counterexample
6. `initAndObs`: entry-frame `SimStateRel` + `OpenStepObligations` + `initializeInstance` readiness
   for any admissible source oracle. -/
theorem general_meetsContract
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {oracle : Spec.ExternalOracle .bits32}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt))
    (trapTrace : TrapPreservesTrace (services.trap tgt))
    (headroomFrugal :
      ∀ {src : SourceInput} {dst : TargetInit},
        (hostedModel services).FitsHeadroom tgt mod entry src dst →
        ∃ frugalOracle,
          Spec.ExternalOracle.Admissible mod frugalOracle ∧
          Frugal mod (LiveMappedHeapRel (ClosureTables.ofModule art.artifact.symbolic)) frugalOracle tgt ∧
          SmallRun mod frugalOracle entry src)
    (noExhaustOnSourceFault :
      ∀ {srcOracle : Spec.ExternalOracle .bits32} {src : SourceInput} {dst : TargetInit}
        {faultN : Nat} {faultTr : Array (Spec.Event .bits32)}
        {tr : Array Observed} {w : Nat} {ev : ExhaustionWitness},
        Spec.ExternalOracle.Admissible mod srcOracle →
        Frugal mod (LiveMappedHeapRel (ClosureTables.ofModule art.artifact.symbolic)) srcOracle tgt →
        WithinCharge dst.state.mem src.rt.heap →
        SmallRun mod srcOracle entry src →
        Spec.atTime mod (Spec.stickyRcPolicy .bits32) srcOracle
          (Spec.start mod entry src.args src.rt) faultN = .inl (.goesWrong faultTr) →
        ¬ (hostedModel services).Behaves tgt art.artifact art.exportSymbol dst (.exhausted tr w ev))
    (initAndObs :
      ∀ {hosts : FirTalos.Concrete.ResolvedHosts},
      FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts →
      ∀ (srcOracle : Spec.ExternalOracle .bits32)
        (input : SourceInput) (init : TargetInit) (am0 : AddrMap) (f : Wasm.Function),
        NoSimpleGround mod →
        Spec.ExternalOracle.Admissible mod srcOracle →
        art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f →
        input.rt.trace = #[] →
        Spec.EntryArgs mod entry input.args input.base →
        Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base →
        init.world = input.rt.world →
        StateRel (HeapRel (ClosureTables.ofModule art.artifact.symbolic))
          am0 input.rt init.state input.base init.hostAddrs →
        TraceRel (SpecValueRel am0) init.args input.args →
        (initializeInstance art.artifact init (services.externals tgt)).host.failure? = none ∧
        Nonempty (SimStateRel mod entry art.artifact (ClosureTables.ofModule art.artifact.symbolic)
          hosts services srcOracle tgt caches closureCands CustomFrame
          (Frugal mod (LiveMappedHeapRel (ClosureTables.ofModule art.artifact.symbolic)) srcOracle tgt)
          input init am0
          (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init)) ∧
        Nonempty (OpenStepObligations mod entry art.artifact (ClosureTables.ofModule art.artifact.symbolic)
          hosts services srcOracle tgt caches closureCands CustomFrame
          (Frugal mod (LiveMappedHeapRel (ClosureTables.ofModule art.artifact.symbolic)) srcOracle tgt)
          input init am0
          (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init))) :
    MeetsContract (hostedModel services) art oracle tgt := by
  obtain ⟨hosts, resolved⟩ :=
    FirTalos.HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted art
  let tables := ClosureTables.ofModule art.artifact.symbolic
  obtain ⟨_, _, f, selected, _⟩ := compiled_function art
  refine ⟨general_artifactRefines art accepted admissible resolved services tgt ordinary trapTrace
      (fun input init am0 f' hSel hTr hArgs hOwn hW hRel hAR =>
        initAndObs resolved oracle input init am0 f' noGround admissible hSel hTr hArgs hOwn hW hRel hAR),
    ?_, general_validCutIsReal art services oracle tgt⟩
  -- Run 2: frugal oracle from `headroom`, tied to the target behavior via determinism!
  intro src dst legal start headroom tr w ev exhausted
  have legal' : LegalInput mod entry (instanceSlots art.artifact) oracle
      (HeapRel tables) HostedAbiMatches art.abi src := live_legal_iff.mp legal
  have start' : RelatedStart (HeapRel tables) art src dst := (live_start_iff legal').mp start
  obtain ⟨hWorld, am0, related, hArgs⟩ := start'
  have hWithin : WithinCharge dst.state.mem src.rt.heap := headroom.1
  obtain ⟨frugalOracle, hAdm2, hFrugal2, hSmall2⟩ := headroomFrugal headroom
  obtain ⟨hInitReady, ⟨st0⟩, ⟨openObs⟩⟩ :=
    initAndObs resolved frugalOracle src dst am0 f noGround hAdm2 selected
      legal'.trace legal'.args legal'.owned hWorld related hArgs
  exact general_noExhaustion art.artifact art.exportSymbol accepted hAdm2 resolved selected
    services tgt legal'.trace legal'.args legal'.owned hFrugal2 hWithin hSmall2
    hInitReady st0 openObs (noExhaustOnSourceFault hAdm2 hFrugal2 hWithin hSmall2) exhausted

/-- Convenience two-run corollary for `Spec.checkOwnership`-checked programs with
no external-call headroom dependence (`budgetGuard := True`): discharges
`noExhaustOnSourceFault`, `ordinary`, `trapTrace`, `headroomFrugal`, AND `noGround`! -/
theorem general_meetsContract_of_checkOwnership
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {oracle : Spec.ExternalOracle .bits32}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (strict : Spec.checkOwnership .bits32 mod entry = .ok ())
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (services : HostServices) (tgt : TargetOracle)
    (initAndObs :
      ∀ (srcOracle : Spec.ExternalOracle .bits32)
        (input : SourceInput) (init : TargetInit) (am0 : AddrMap) (f : Wasm.Function),
        Spec.ExternalOracle.Admissible mod srcOracle →
        art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f →
        input.rt.trace = #[] →
        Spec.EntryArgs mod entry input.args input.base →
        Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base →
        init.world = input.rt.world →
        StateRel (HeapRel (ClosureTables.ofModule art.artifact.symbolic))
          am0 input.rt init.state input.base init.hostAddrs →
        TraceRel (SpecValueRel am0) init.args input.args →
        (initializeInstance art.artifact init (services.externals tgt)).host.failure? = none ∧
        Nonempty (SimStateRel mod entry art.artifact (ClosureTables.ofModule art.artifact.symbolic)
          hosts services srcOracle tgt caches closureCands CustomFrame True input init am0
          (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init)) ∧
        Nonempty (OpenStepObligations mod entry art.artifact (ClosureTables.ofModule art.artifact.symbolic)
          hosts services srcOracle tgt caches closureCands CustomFrame True input init am0
          (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init))) :
    MeetsContract (hostedModel services) art oracle tgt := by
  let tables := ClosureTables.ofModule art.artifact.symbolic
  apply (live_meets_contract_iff (tables := tables) (hostedModel services) art rfl oracle tgt).mpr
  obtain ⟨_, _, f, selected, _⟩ := compiled_function art
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨b, runs⟩ := (hostedModel services).total tgt art.artifact art.exportSymbol dst
    exact ⟨_, b, runs, rfl⟩
  · intro src dst legal start out run
    have safe := noFault_of_checkOwnership strict legal.args legal.owned legal.trace admissible
    obtain ⟨hWorld, am0, related, hArgs⟩ := start
    obtain ⟨hInitReady, ⟨st0⟩, ⟨openObs⟩⟩ :=
      initAndObs oracle src dst am0 f admissible selected legal.trace legal.args legal.owned hWorld related hArgs
    exact general_refines_artifact_core art.artifact art.exportSymbol art.abi
      accepted admissible resolved selected services tgt
      (fun ⟨n, tr, hF⟩ => False.elim (safe n tr hF))
      legal related hInitReady st0 openObs run
  · intro src dst legal start headroom tr w ev exhausted
    obtain ⟨withinCharge, _, _, srcOracle, hHosts2, _, small2⟩ := headroom
    have safe2 := noFault_of_checkOwnership strict legal.args legal.owned legal.trace hHosts2.admissible
    obtain ⟨hWorld, am0, related, hArgs⟩ := start
    obtain ⟨hInitReady, ⟨st0⟩, ⟨openObs⟩⟩ :=
      initAndObs srcOracle src dst am0 f hHosts2.admissible selected
        legal.trace legal.args legal.owned hWorld related hArgs
    exact general_noExhaustion art.artifact art.exportSymbol accepted hHosts2.admissible resolved selected
      services tgt legal.trace legal.args legal.owned trivial withinCharge small2
      hInitReady st0 openObs (fun hF _ => False.elim (safe2 _ _ hF)) exhausted
  · intro src dst legal start tr w ev cut
    exact hostedModel.cut_real cut

end FirTalos.HostedSteps
