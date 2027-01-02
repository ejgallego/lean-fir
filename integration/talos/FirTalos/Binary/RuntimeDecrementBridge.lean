module

public import FirTalos.Binary.RuntimeLayout
public import FirTalos.Binary.DecrementTagged
import all Fir.Wasm.Emit.ResidentLinker
import all Fir.Wasm.Emit.TailCall
import all FirTalos.HostedTrace
import all FirTalos.TailCallRefinementStatic
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentBigNumeric
import all Fir.Wasm.Emit.ResidentCallSite
import all Fir.Wasm.Emit.ResidentNatArithmetic
import all Fir.Wasm.Emit.ResidentNatShift
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Emit.ResidentRuntime
import all Fir.Wasm.Emit.ResidentUSize
import all FirTalos.HostedBackend
import all FirTalos.Binary.HostedStoreStart
import all FirTalos.Binary.HostedInstanceRuns

/-!
# Bridging `prepare art.source` across `DecrementPass` and optional second self-tail elimination

`RuntimeLayout.layout_of_runtime_front_shape` gives `Linker.Layout s₁ art.linked code ρ`
for any `RuntimeOnly` compiled binary artifact, where `s₁` is the post-`Front` user
sub-module obtained from `BinaryNames.prepare art.source` by:
1. `ResidentCallSite.refineFunctionLocals`,
2. `ResidentRelease.specializeCheckedDecrements` (when `.releases` is in `policy.steps`), and
3. an optional second `TailCall.rewriteFunction` pass (which `RuntimeLayout` proved can
   genuinely be exposed by checked-decrement specialization).

This module bridges `art.source` (original compiled hosted artifact) through all three
front-end stages to `s₁` and composes with `hostedEntry_binaryRuns` and
`ClosedSource.binaryArtifactRefines_regular_runtime`:

1. **Section 1 (`RuntimeOnly` call-site refinement collapse):** Every `.runtime` rewrite
   registered by `ResidentLinker` has `conditionalResultRefinement? = none`, so on any
   `RuntimeOnly` module `refineFunctionLocals` is the exact identity and
   `DecrementPass.RulesHold` holds vacuously.
2. **Section 2 (Renaming commutation & post-front `Linker.Rows`):**
   `specializeCheckedDecrements` commutes with `BinaryNames.prepare` (`renMod`), and
   after an optional second `TailCall.rewriteFunction` pass, `s₁` and its original-name
   counterpart `src₁` adapt to the exact same `Wasm.Module`, yielding `Linker.Rows s₁`
   and `Renaming.Tables src₁ s₁` directly.
3. **Section 3 (`DecrementPass` under `.lists CallGuard.strict`):** Lifts
   `DecrementPass.adapted_linked`, `marker_empty`, `pass_resolves`, and `sim_runs` to
   arbitrary `Hosting` (including `.lists CallGuard.strict`). On any safe run of `pre`
   under an `UnsafeTrapFallback`, the strict guard cannot trap at any reached drop site,
   so `TaggedKinds` alone discharges `DropsHold` for `decrementReuse` under
   `CallGuard.strict.wrap`.
4. **Section 4 (Optional second `TailCall` transfer under `.lists CallGuard.strict`):**
   Combines `TailCall.eliminateDirectSelfCalls_total`,
   `TailCallRefinement.resolvedHosts_aritySound_of_imports`, and
   `TailCallRefinement.tailCall_traceRuns_match`.
5. **Section 5 (End-to-end composed binary refinement):** Connects
   `RuntimeLayout.layout_of_runtime_front_shape` and `HostedEntryRuns.hostedEntry_binaryRuns`
   into `binaryArtifactRefines_regular_runtime_front`, dropping the `unchanged` /
   `NoCheckedDec` restriction from `RuntimeLayout.binaryArtifactRefines_regular_runtime_of_shape`.
-/

@[expose] public section

set_option autoImplicit false

open Fir.Wasm.Emit.TailCall (zeroValue)

private theorem tcZeroValue_def (kind : Fir.Wasm.AbiKind) :
    tcZeroValue kind = match kind with
      | .object => [.i32Const .object 0]
      | .tagged => [.i32Const .tagged 0]
      | .tobject => [.i32Const .tobject 0]
      | .erased => [.i32Const .erased 0]
      | .reuseToken => [.i32Const .reuseToken 0]
      | .uint8 => [.i32Const .uint8 0]
      | .uint16 => [.i32Const .uint16 0]
      | .uint32 => [.i32Const .uint32 0]
      | .uint64 => [.i64Const .uint64 0]
      | .usize => [.i32Const .usize 0]
      | .float32 => [.i32Const .uint32 0, .f32ReinterpretI32 .float32]
      | .float => [.f64Const 0] := by
  cases kind <;> rfl

namespace FirTalos.Binary.RuntimeDecrementBridge

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm (CallTarget Function Instruction RuntimeOp AbiKind Import validateModule
  validateFunction collectRuntimeOps addUnique)
open Fir.Wasm.Emit Fir.Wasm.Symbol Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.SilentRuns FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.BinaryPureBridge FirTalos.Binary.CompiledAbi
open FirTalos.Linker FirTalos.Linking FirTalos.DecrementPass FirTalos.Renaming
open FirTalos.TailCallRefinement


open Fir.Wasm.Emit.BinaryNames (operation)
open private callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (callSiteRewritesForStep availableCallSiteRewrites)
open Fir.Wasm.Emit.ResidentRuntime (getTagCallSiteRewrite)
open Fir.Wasm.Emit.ResidentCallSite (RefinementState.function RefinementState.facts)
open Fir.Wasm.Emit.ResidentCallSite (RefinementState refineFunctionLocalsOnce)
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrementInstructions)
open private maxLabelOrdinal freshLoopLabel_not_contains from Fir.Wasm.Emit.TailCall
open Fir.Wasm.Emit.TailCall (boundLabels)
open Fir.Wasm.Emit.TailCall (containsLabel)
open Fir.Wasm.Emit.TailCall (isFunctionLocal)
open Fir.Wasm.Emit.TailCall (parameterAssignments functionLocalNames containsFVar insertFVar
  intersectFVars mergeAssigned AssignmentFlow AssignmentFlow.fallthrough AssignmentFlow.branches
  AssignmentFlow.needsInitialization analyzeInstructions analyzeInstruction
  localsNeedingInitialization localInitializations)
open Fir.Wasm.Emit.TailCall (sameFVar)
open Fir.Wasm.Emit.TailCall (functionBodyFallsThrough freshLoopLabel rewriteInstructions
  rewriteInstruction containsDirectSelfTailCall instructionContainsDirectSelfTailCall)
open Fir.Wasm.Emit.TailCall (restartInstructions)
open private execOne_hostedAtomic_preserves_host from FirTalos.HostedTrace
open private list_mapM_length list_mapM_getElem? from FirTalos.TailCallRefinementStatic
open FirTalos.Binary.LowerStorage (lowerWithTailCalls_empty_storage)
open private hostedLookupExport_source_fields adapted_export_lookup_source from FirTalos.HostedBackend
open private linkedReportFinish_fits_of_empty_data from FirTalos.Binary.HostedStoreStart
open private service_unused replay_closed from FirTalos.Binary.HostedInstanceRuns

/-! ## Section 1: `RuntimeOnly` collapses `refineFunctionLocals` to identity -/

private theorem runtime_rewrite_no_refinement_step (step : ResidentLinker.Step)
    (w : ResidentCallSite.Rewrite) (mem : w ∈ callSiteRewritesForStep step)
    (hRt : ∃ op, w.target = .runtime op) :
    w.conditionalResultRefinement? = none := by
  obtain ⟨op, hOp⟩ := hRt
  cases step <;> simp only [callSiteRewritesForStep, callSitePolicyForStep] at mem
  all_goals try simp at mem
  · simp only [ResidentRuntime.callSiteRewrites, List.mem_toArray, List.mem_singleton] at mem
    subst mem; rfl
  · simp only [ResidentBigNumeric.callSiteRewrites, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> cases hOp
  · simp only [ResidentNatArithmetic.callSiteRewrites, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> cases hOp
  · simp only [ResidentArray.trustedCallSiteRewrites, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> cases hOp
  · simp only [ResidentArray.trustedCallSiteRewrites, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> cases hOp
  · simp only [ResidentNatShift.callSiteRewrites, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    subst mem; cases hOp
  · simp only [ResidentUSize.callSiteRewrites, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> cases hOp

/-- On any `RuntimeOnly` module, no call-site rewrite selected by
`availableCallSiteRewrites` carries a `conditionalResultRefinement?`. -/
theorem availableCallSiteRewrites_no_refinement_of_runtimeOnly
    {pMod : Linker.Mod} (rt : RuntimeOnly pMod) (steps : Array ResidentLinker.Step)
    (w : ResidentCallSite.Rewrite) (mem : w ∈ availableCallSiteRewrites steps pMod) :
    w.conditionalResultRefinement? = none := by
  unfold availableCallSiteRewrites at mem
  obtain ⟨memFlat, pass⟩ := Array.mem_filter.mp mem
  obtain ⟨step, _, memStep⟩ := Array.mem_flatMap.mp memFlat
  cases hTgt : w.target with
  | runtime op =>
    exact runtime_rewrite_no_refinement_step step w memStep ⟨op, hTgt⟩
  | declaration d =>
    rw [hTgt] at pass
    have hIn : d ∈ pMod.imports.filterMap (·.declaration?) := by
      simpa using pass
    obtain ⟨imp, memImp, hDecl⟩ := Array.mem_filterMap.mp hIn
    obtain ⟨op, hKey⟩ := rt imp memImp
    simp [Import.declaration?, hKey] at hDecl

private theorem filterMap_eq_empty_of_forall_none {α β : Type} (xs : Array α)
    (f : α → Option β) (h : ∀ x ∈ xs, f x = none) :
    xs.filterMap f = #[] := by
  apply Array.ext_getElem?
  intro i
  cases hAt : (xs.filterMap f)[i]? with
  | none => simp
  | some y =>
    have mem := Array.mem_of_getElem? hAt
    obtain ⟨x, memX, fx⟩ := Array.mem_filterMap.mp mem
    rw [h x memX] at fx
    cases fx

private theorem refineFunctionLocalsOnce_eq_function_of_no_refinement
    (rewrites : Array ResidentCallSite.Rewrite)
    (hNone : ∀ w ∈ rewrites, w.conditionalResultRefinement? = none)
    (s : RefinementState) :
    RefinementState.function (refineFunctionLocalsOnce rewrites s) =
      RefinementState.function s := by
  unfold refineFunctionLocalsOnce
  dsimp only
  rw [filterMap_eq_empty_of_forall_none rewrites _ (fun w hw => by rw [hNone w hw]; rfl)]
  cases hF : RefinementState.function s with
  | mk name params results locals body =>
    simp only [Array.filterMap_empty, Array.getElem?_empty, Array.map_id']

/-- When no rewrite has a `conditionalResultRefinement?`, `refineFunctionLocals`
returns the function unchanged. -/
theorem refineFunctionLocals_eq_self_of_no_refinement
    (rewrites : Array ResidentCallSite.Rewrite)
    (hNone : ∀ w ∈ rewrites, w.conditionalResultRefinement? = none)
    (f : Function) :
    ResidentCallSite.refineFunctionLocals rewrites f = f := by
  have hLoop : ∀ (n : Nat) (s : RefinementState),
      RefinementState.function (ResidentCallSite.refineFunctionLocals.loop rewrites n s) =
        RefinementState.function s := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      rw [ResidentCallSite.refineFunctionLocals.loop.eq_def]
      dsimp only
      split
      · exact refineFunctionLocalsOnce_eq_function_of_no_refinement rewrites hNone s
      · exact (ih _).trans (refineFunctionLocalsOnce_eq_function_of_no_refinement rewrites hNone s)
  unfold ResidentCallSite.refineFunctionLocals
  exact hLoop _ _

/-- On any `RuntimeOnly` module `pMod`, `frontUserBase` collapses to pure
`specializeCheckedDecrements` (when `.releases` is in `policy.steps`) or identity. -/
theorem frontUserBase_of_runtimeOnly {policy : ResidentLinker.Policy} {pMod m : Linker.Mod}
    (rtP : RuntimeOnly pMod) :
    frontUserBase policy pMod m =
      if policy.steps.contains .releases then
        ResidentRelease.specializeCheckedDecrements m
      else
        m := by
  have hId : ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps pMod) = id := by
    funext f
    exact refineFunctionLocals_eq_self_of_no_refinement _
      (availableCallSiteRewrites_no_refinement_of_runtimeOnly rtP policy.steps) f
  unfold frontUserBase
  dsimp only
  rw [hId]
  split
  · simp [DecrementPass.pass, Array.map_id]
  · simp [Array.map_id]

/-- When no rewrite carries a `conditionalResultRefinement?`, `DecrementPass.RulesHold`
is vacuously satisfied for any module, host environment, and invariant. -/
theorem rulesHold_of_no_refinement {σ : Type} {rewrites : Array ResidentCallSite.Rewrite}
    (hNone : ∀ w ∈ rewrites, w.conditionalResultRefinement? = none)
    (m : Linker.Mod) (mod : Wasm.Module) (env : Wasm.HostEnv σ) (I : Wasm.Store σ → Prop) :
    DecrementPass.RulesHold rewrites m mod env I where
  none := fun w hw r hr => by rw [hNone w hw] at hr; cases hr
  named := fun w hw r hr => by rw [hNone w hw] at hr; cases hr
  sound := fun w hw r hr => by rw [hNone w hw] at hr; cases hr
  words := fun w hw r hr => by rw [hNone w hw] at hr; cases hr

/-! ## Section 2: Renaming commutation across `specializeCheckedDecrements` and `TailCall` -/

private theorem renInstr_eq_checkedDec {ρ : Name → Name} {i : Instruction}
    {a : Nat} {o : Option Nat} (h : renInstr ρ i = .call (.runtime (.dec a true o))) :
    i = .call (.runtime (.dec a true o)) := by
  cases i <;> simp only [renInstr] at h
  case call t =>
    cases t with
    | declaration _ => simp [renTarget] at h
    | runtime op =>
      cases op <;> simp [renTarget, renOp, operation] at h
      case dec a0 c0 o0 => rcases h with ⟨rfl, rfl, rfl⟩; rfl
  all_goals cases h

private theorem specializeCheckedDecrementInstructions_cons_other
    (locals : Fir.Wasm.LocalKinds) (i : Instruction) (rest : List Instruction) :
    (∀ v a o rest0, i = .localGet v →
      rest = .call (.runtime (.dec a true o)) :: rest0 → False) →
    specializeCheckedDecrementInstructions locals (i :: rest) =
      (match i with
        | .block label body => .block label (specializeCheckedDecrementInstructions locals body)
        | .loop label body => .loop label (specializeCheckedDecrementInstructions locals body)
        | .ifElse thenBody elseBody =>
          .ifElse (specializeCheckedDecrementInstructions locals thenBody)
            (specializeCheckedDecrementInstructions locals elseBody)
        | instruction => instruction) :: specializeCheckedDecrementInstructions locals rest := by
  rw [specializeCheckedDecrementInstructions.eq_def]
  split
  · next hN => cases hN
  · next v a o rest0 hP =>
    intro hNot
    injection hP with h1 h2
    exact False.elim (hNot v a o rest0 h1 h2)
  · next i0 rest0 _ hC =>
    intro _
    injection hC with hi0 hrest0
    subst hi0; subst hrest0
    rfl

theorem specializeCheckedDecrementInstructions_ren (ρ : Name → Name)
    (locals : Fir.Wasm.LocalKinds) (body : List Instruction) :
    specializeCheckedDecrementInstructions (locals.map renLocalBind) (renCode ρ body) =
      renCode ρ (specializeCheckedDecrementInstructions locals body) := by
  induction hSz : sizeOf body using Nat.strongRecOn generalizing body with
  | _ sz ih =>
  subst hSz
  cases body with
  | nil =>
    rw [renCode_nil, specializeCheckedDecrementInstructions.eq_def,
      specializeCheckedDecrementInstructions.eq_def, renCode_nil]
  | cons i rest =>
    by_cases hPat : ∃ v a o rest0, i = .localGet v ∧
        rest = .call (.runtime (.dec a true o)) :: rest0
    · obtain ⟨v, a, o, rest0, rfl, rfl⟩ := hPat
      have hRec := ih (sizeOf rest0) (by simp +arith) rest0 rfl
      rw [renCode_cons, renCode_cons]
      change specializeCheckedDecrementInstructions (locals.map renLocalBind)
          (.localGet (binaryLocalName v) :: .call (.runtime (.dec a true o)) :: renCode ρ rest0) = _
      rw [specializeCheckedDecrementInstructions.eq_def, specializeCheckedDecrementInstructions.eq_def]
      dsimp only
      rw [findLocalKind?_ren]
      split
      · exact hRec
      · rw [renCode_cons, renCode_cons, hRec]; rfl
    · have hNotOrig : ∀ v a o rest0, i = .localGet v →
          rest = .call (.runtime (.dec a true o)) :: rest0 → False :=
        fun v a o rest0 h1 h2 => hPat ⟨v, a, o, rest0, h1, h2⟩
      have hNotRen : ∀ v a o rest0, renInstr ρ i = .localGet v →
          renCode ρ rest = .call (.runtime (.dec a true o)) :: rest0 → False := by
        intro v a o rest0 h1 h2
        obtain ⟨v0, hI⟩ : ∃ v0, i = .localGet v0 := by
          cases i <;> simp only [renInstr] at h1
          case localGet v0 => exact ⟨v0, rfl⟩
          all_goals cases h1
        cases rest with
        | nil => rw [renCode_nil] at h2; cases h2
        | cons j rest' =>
          rw [renCode_cons] at h2
          injection h2 with hj _
          exact hNotOrig v0 a o rest' hI (by rw [renInstr_eq_checkedDec hj])
      rw [renCode_cons,
          specializeCheckedDecrementInstructions_cons_other (locals.map renLocalBind) (renInstr ρ i) (renCode ρ rest) hNotRen,
          specializeCheckedDecrementInstructions_cons_other locals i rest hNotOrig]
      have hRecRest := ih (sizeOf rest) (by simp +arith) rest rfl
      rw [renCode_cons, hRecRest]
      cases i with
      | block l b =>
        have hRecB := ih (sizeOf b) (by simp +arith) b rfl
        simp only [renInstr, hRecB]
      | loop l b =>
        have hRecB := ih (sizeOf b) (by simp +arith) b rfl
        simp only [renInstr, hRecB]
      | ifElse a b =>
        have hRecA := ih (sizeOf a) (by simp +arith) a rfl
        have hRecB := ih (sizeOf b) (by simp +arith) b rfl
        simp only [renInstr, hRecA, hRecB]
      | call t => cases t <;> rfl
      | _ => rfl

theorem specializeCheckedDecrementFunction_ren (ρ : Name → Name) (f : Function) :
    ResidentRelease.specializeCheckedDecrementFunction (renFun ρ f) =
      renFun ρ (ResidentRelease.specializeCheckedDecrementFunction f) := by
  have hLoc : ResidentRelease.droppableKinds (renFun ρ f) =
      (ResidentRelease.droppableKinds f).map renLocalBind := rfl
  have hBody : (renFun ρ f).body = renCode ρ f.body := rfl
  unfold ResidentRelease.specializeCheckedDecrementFunction
  rw [hLoc, hBody, specializeCheckedDecrementInstructions_ren]
  rfl

private theorem operations_specialize_sub (locals : Fir.Wasm.LocalKinds) (body : List Instruction) :
    ∀ op ∈ operations (specializeCheckedDecrementInstructions locals body), op ∈ operations body := by
  induction hSz : sizeOf body using Nat.strongRecOn generalizing body with
  | _ sz ih =>
  subst hSz
  cases body with
  | nil => rw [specializeCheckedDecrementInstructions.eq_def]; exact fun _ h => h
  | cons i rest =>
    by_cases hPat : ∃ v a o rest0, i = .localGet v ∧
        rest = .call (.runtime (.dec a true o)) :: rest0
    · obtain ⟨v, a, o, rest0, rfl, rfl⟩ := hPat
      have hRec := ih (sizeOf rest0) (by simp +arith) rest0 rfl
      rw [specializeCheckedDecrementInstructions.eq_def]
      dsimp only
      split
      · intro op h
        simp only [operations, callees, List.filterMap_cons, List.mem_cons]
        exact .inr (hRec op h)
      · intro op h
        simp only [operations, callees, List.filterMap_cons, List.mem_cons] at h ⊢
        rcases h with rfl | h
        · exact .inl rfl
        · exact .inr (hRec op h)
    · have hNotOrig : ∀ v a o rest0, i = .localGet v →
          rest = .call (.runtime (.dec a true o)) :: rest0 → False :=
        fun v a o rest0 h1 h2 => hPat ⟨v, a, o, rest0, h1, h2⟩
      rw [specializeCheckedDecrementInstructions_cons_other locals i rest hNotOrig]
      have hRecRest := ih (sizeOf rest) (by simp +arith) rest rfl
      intro op h
      cases i with
      | block l b =>
        have hRecB := ih (sizeOf b) (by simp +arith) b rfl
        simp only [operations, callees, List.filterMap_append, List.mem_append] at h ⊢
        rcases h with h | h
        · exact .inl (hRecB op h)
        · exact .inr (hRecRest op h)
      | loop l b =>
        have hRecB := ih (sizeOf b) (by simp +arith) b rfl
        simp only [operations, callees, List.filterMap_append, List.mem_append] at h ⊢
        rcases h with h | h
        · exact .inl (hRecB op h)
        · exact .inr (hRecRest op h)
      | ifElse a b =>
        have hRecA := ih (sizeOf a) (by simp +arith) a rfl
        have hRecB := ih (sizeOf b) (by simp +arith) b rfl
        simp only [operations, callees, List.append_assoc,
          List.filterMap_append, List.mem_append] at h ⊢
        rcases h with h | h | h
        · exact .inl (hRecA op h)
        · exact .inr (.inl (hRecB op h))
        · exact .inr (.inr (hRecRest op h))
      | call t =>
        cases t with
        | declaration d =>
          simp only [operations, callees, List.filterMap_cons] at h ⊢
          exact hRecRest op h
        | runtime op' =>
          simp only [operations, callees, List.filterMap_cons, List.mem_cons] at h ⊢
          rcases h with rfl | h
          · exact .inl rfl
          · exact .inr (hRecRest op h)
      | _ =>
        simp only [operations, callees] at h ⊢
        exact hRecRest op h

private theorem collectRuntimeOps_specialize_sub {m : Linker.Mod}
    (valid : validateModule m = .ok ()) :
    ∀ op ∈ collectRuntimeOps (m.functions.map ResidentRelease.specializeCheckedDecrementFunction),
      op ∈ m.runtimeOperations := by
  intro op mem
  rw [Renaming.collect_eq] at mem
  have memFlat : op ∈ (m.functions.map ResidentRelease.specializeCheckedDecrementFunction).toList.flatMap
      (fun f => operations f.body) := by
    have hSub : ∀ (l : List RuntimeOp) (acc : Array RuntimeOp) (P : RuntimeOp → Prop),
        (∀ y ∈ acc, P y) → (∀ y ∈ l, P y) → ∀ y ∈ l.foldl addUnique acc, P y := by
      intro l
      induction l with
      | nil => intro acc P hA _ y hy; exact hA y hy
      | cons a rest ih =>
        intro acc P hA hL y hy
        rw [List.foldl_cons] at hy
        refine ih _ P ?_ (fun z hz => hL z (List.mem_cons_of_mem _ hz)) y hy
        intro z hz
        unfold addUnique at hz
        split at hz
        · exact hA z hz
        · rcases Array.mem_push.mp hz with hz | rfl
          · exact hA z hz
          · exact hL z List.mem_cons_self
    exact hSub _ #[] (· ∈ _) (fun _ hx => by simp at hx) (fun _ hx => hx) op mem
  rw [Array.toList_map, List.flatMap_map, List.mem_flatMap] at memFlat
  obtain ⟨f, memF, memOp⟩ := memFlat
  have inOrig : op ∈ operations f.body := operations_specialize_sub _ _ op memOp
  have inColl : op ∈ collectRuntimeOps m.functions := by
    rw [Renaming.collect_eq]
    have hIn : op ∈ m.functions.toList.flatMap (fun f => operations f.body) :=
      List.mem_flatMap.mpr ⟨f, memF, inOrig⟩
    have hAdd : ∀ (l : List RuntimeOp) (acc : Array RuntimeOp),
        op ∈ acc ∨ op ∈ l → op ∈ l.foldl addUnique acc := by
      intro l
      induction l with
      | nil => intro acc h; rcases h with h | h; exact h; cases h
      | cons a rest ih =>
        intro acc h
        rw [List.foldl_cons]
        apply ih
        rcases h with hAcc | hCons
        · left
          unfold addUnique
          split
          · exact hAcc
          · exact Array.mem_push.mpr (.inl hAcc)
        · rcases List.mem_cons.mp hCons with rfl | hRest
          · left
            unfold addUnique
            split
            · rename_i hC; simpa using hC
            · exact Array.mem_push.mpr (.inr rfl)
          · exact .inr hRest
    exact hAdd _ #[] (.inr hIn)
  have hShape := Renaming.valid_shape valid
  have hOps := (Renaming.imports_iff m).mp hShape.2.1
  exact hOps.1.1 op inColl

private theorem specialize_ops_ren_nodup {m : Linker.Mod} {ρ : Name → Name}
    (S : Separate m ρ) (valid : validateModule m = .ok ()) :
    ((collectRuntimeOps (m.functions.map ResidentRelease.specializeCheckedDecrementFunction)).toList.map
      (renOp ρ)).Nodup :=
  Renaming.collected_apart S.toApart valid (collectRuntimeOps_specialize_sub valid)

/-- On any validated `RuntimeOnly` module with `Separate m ρ`,
`specializeCheckedDecrements` commutes strictly with `renMod · ρ`. -/
theorem specializeCheckedDecrements_renMod {m : Linker.Mod} {ρ : Name → Name}
    (rt : RuntimeOnly m) (S : Separate m ρ) (valid : validateModule m = .ok ()) :
    ResidentRelease.specializeCheckedDecrements (renMod m ρ) =
      renMod (ResidentRelease.specializeCheckedDecrements m) ρ := by
  have hExtM : m.imports.filter (·.operation?.isNone) = #[] := by
    apply Array.ext_getElem?
    intro i
    cases hAt : (m.imports.filter (·.operation?.isNone))[i]? with
    | none => simp
    | some imp =>
      have ⟨memImp, hNone⟩ := Array.mem_filter.mp (Array.mem_of_getElem? hAt)
      obtain ⟨op, hKey⟩ := rt imp memImp
      simp [Import.operation?, hKey] at hNone
  have hExtRen : (renMod m ρ).imports.filter (·.operation?.isNone) = #[] := by
    apply Array.ext_getElem?
    intro i
    cases hAt : ((renMod m ρ).imports.filter (·.operation?.isNone))[i]? with
    | none => simp
    | some imp =>
      have ⟨memImp, hNone⟩ := Array.mem_filter.mp (Array.mem_of_getElem? hAt)
      rw [renMod_eq] at memImp
      obtain ⟨j, memJ, rfl⟩ := Array.mem_map.mp memImp
      obtain ⟨op, hKey⟩ := rt j memJ
      simp [Import.operation?, renImport_key, hKey] at hNone
  have hFns : (renMod m ρ).functions.map ResidentRelease.specializeCheckedDecrementFunction =
      (m.functions.map ResidentRelease.specializeCheckedDecrementFunction).map (renFun ρ) := by
    rw [renMod_eq]; dsimp only
    rw [Array.map_map, Array.map_map]
    congr 1; funext f
    exact specializeCheckedDecrementFunction_ren ρ f
  have hOps := Renaming.collect_ren (ρ := ρ)
    (m.functions.map ResidentRelease.specializeCheckedDecrementFunction)
    (specialize_ops_ren_nodup S valid)
  have hMapIdx : ((collectRuntimeOps (m.functions.map ResidentRelease.specializeCheckedDecrementFunction)).map (renOp ρ)).mapIdx
      Fir.Wasm.runtimeImport =
      ((collectRuntimeOps (m.functions.map ResidentRelease.specializeCheckedDecrementFunction)).mapIdx
        Fir.Wasm.runtimeImport).map (renImport ρ) := by
    apply Array.ext
    · simp
    · intro i hi hj
      simp only [Array.getElem_mapIdx, Array.getElem_map]
      exact Renaming.runtimeImport_ren i _
  unfold ResidentRelease.specializeCheckedDecrements
  dsimp only
  rw [hExtM, hExtRen, Array.append_empty, Array.append_empty, hFns, hOps, hMapIdx]
  rw [renMod_eq]
  rfl

theorem separate_specializeCheckedDecrements {m : Linker.Mod} {ρ : Name → Name}
    (rt : RuntimeOnly m) (S : Separate m ρ) (valid : validateModule m = .ok ()) :
    Separate (ResidentRelease.specializeCheckedDecrements m) ρ := by
  have hExtEmpty : externals (ResidentRelease.specializeCheckedDecrements m) = [] := by
    unfold externals ResidentRelease.specializeCheckedDecrements
    dsimp only
    rw [Array.toList_append, List.filterMap_append]
    have h1 : (((collectRuntimeOps (m.functions.map ResidentRelease.specializeCheckedDecrementFunction)).mapIdx
        Fir.Wasm.runtimeImport).toList.filterMap (·.declaration?)) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro i hi
      obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hi
      rw [← hEq]
      simp [Fir.Wasm.runtimeImport, Import.declaration?]
    have h2 : ((m.imports.filter (·.operation?.isNone)).toList.filterMap (·.declaration?)) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro i hi
      have hMemF : i ∈ m.imports ∧ i.operation? = none := by simpa using hi
      obtain ⟨op, hKey⟩ := rt i hMemF.1
      simp [Import.operation?, hKey] at hMemF
    rw [h1, h2]; rfl
  have hDefEq : defined (ResidentRelease.specializeCheckedDecrements m) = defined m := by
    unfold defined ResidentRelease.specializeCheckedDecrements
    simp only [Array.toList_map, List.map_map]
    rfl
  have hExtM : externals m = [] := by
    unfold externals
    rw [List.filterMap_eq_nil_iff]
    intro i hi
    obtain ⟨op, hKey⟩ := rt i (by simpa using hi)
    simp [Import.declaration?, hKey]
  refine ⟨⟨(fun n hn => by rw [hExtEmpty] at hn; cases hn), ?_, ?_⟩, S.dispatch, S.memory⟩
  · rw [hExtEmpty, hDefEq]
    have := S.names
    rwa [hExtM] at this
  · unfold ResidentRelease.specializeCheckedDecrements
    dsimp only
    have hExtF : m.imports.filter (·.operation?.isNone) = #[] := by
      apply Array.ext_getElem?
      intro i
      cases hAt : (m.imports.filter (·.operation?.isNone))[i]? with
      | none => simp
      | some imp =>
        have ⟨memImp, hNone⟩ := Array.mem_filter.mp (Array.mem_of_getElem? hAt)
        obtain ⟨op, hKey⟩ := rt imp memImp
        simp [Import.operation?, hKey] at hNone
    rw [hExtF, Array.append_empty]
    have hMap : (((collectRuntimeOps (m.functions.map ResidentRelease.specializeCheckedDecrementFunction)).mapIdx
        Fir.Wasm.runtimeImport).toList.map fun i => (renImport ρ i).key) =
        ((collectRuntimeOps (m.functions.map ResidentRelease.specializeCheckedDecrementFunction)).toList.map
          (renOp ρ)).map Fir.Wasm.ImportKey.runtime := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp [Fir.Wasm.runtimeImport, renImport_key]
    rw [hMap]
    exact Renaming.nodup_map (specialize_ops_ren_nodup S valid) fun _ _ _ _ h => Fir.Wasm.ImportKey.runtime.inj h

/-- The original-name counterpart of `frontUserBase` on a `RuntimeOnly` module. -/
def srcFrontBase (policy : ResidentLinker.Policy) (m : Linker.Mod) : Linker.Mod :=
  if policy.steps.contains .releases then
    ResidentRelease.specializeCheckedDecrements m
  else
    m

theorem srcFrontBase_runtimeOnly {policy : ResidentLinker.Policy} {m : Linker.Mod}
    (rt : RuntimeOnly m) : RuntimeOnly (srcFrontBase policy m) := by
  unfold srcFrontBase
  split
  · intro i mem
    simp only [ResidentRelease.specializeCheckedDecrements] at mem
    rcases Array.mem_append.mp mem with hRt | hExt
    · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hRt
      rw [Array.getElem_mapIdx]
      exact ⟨_, rfl⟩
    · obtain ⟨memM, hNone⟩ := Array.mem_filter.mp hExt
      obtain ⟨op, hKey⟩ := rt i memM
      simp [Import.operation?, hKey] at hNone
  · exact rt

theorem frontUserBase_eq_renMod_srcFrontBase {policy : ResidentLinker.Policy} {pMod m : Linker.Mod}
    {ρ : Name → Name} (rtP : RuntimeOnly pMod) (rtM : RuntimeOnly m)
    (S : Separate m ρ) (valid : validateModule m = .ok ()) :
    frontUserBase policy pMod (renMod m ρ) = renMod (srcFrontBase policy m) ρ := by
  rw [frontUserBase_of_runtimeOnly rtP]
  unfold srcFrontBase
  split
  · exact specializeCheckedDecrements_renMod rtM S valid
  · rfl

theorem separate_srcFrontBase {policy : ResidentLinker.Policy} {m : Linker.Mod} {ρ : Name → Name}
    (rtM : RuntimeOnly m) (S : Separate m ρ) (valid : validateModule m = .ok ()) :
    Separate (srcFrontBase policy m) ρ := by
  unfold srcFrontBase
  split
  · exact separate_specializeCheckedDecrements rtM S valid
  · exact S

/-! ### Alignment of `TailCall.rewriteFunction` across `renMod` for `Linker.Rows` -/

private def SetRel (s₁ s₂ : Std.HashSet Name) : Prop :=
  ∀ v : FVarId, s₁.contains (binaryLocalName v).name = s₂.contains v.name

private def OptSetRel : Option (Std.HashSet Name) → Option (Std.HashSet Name) → Prop
  | none, none => True
  | some s₁, some s₂ => SetRel s₁ s₂
  | _, _ => False

private def FlowRel (f₁ f₂ : AssignmentFlow) : Prop :=
  OptSetRel (AssignmentFlow.fallthrough f₁) (AssignmentFlow.fallthrough f₂) ∧
  List.Forall₂ (fun a b => a.1 = b.1 ∧ SetRel a.2 b.2)
    (AssignmentFlow.branches f₁) (AssignmentFlow.branches f₂) ∧
  SetRel (AssignmentFlow.needsInitialization f₁) (AssignmentFlow.needsInitialization f₂)

private theorem setRel_empty (n₁ n₂ : Nat) :
    SetRel (Std.HashSet.emptyWithCapacity n₁) (Std.HashSet.emptyWithCapacity n₂) := by
  intro v; simp

private theorem setRel_insert {s₁ s₂ : Std.HashSet Name} (h : SetRel s₁ s₂) (v : FVarId) :
    SetRel (insertFVar s₁ (binaryLocalName v)) (insertFVar s₂ v) := by
  intro u
  simp only [insertFVar, Std.HashSet.contains_insert, binaryLocalName_name_beq, h u]

private theorem intersectFVars_contains (a b : Std.HashSet Name) (k : Name) :
    (intersectFVars a b).contains k = (a.contains k && b.contains k) := by
  unfold intersectFVars
  rw [Std.HashSet.fold_eq_foldl_toList]
  have go : ∀ (xs : List Name) (acc : Std.HashSet Name),
      (xs.foldl (fun common name => if b.contains name then common.insert name else common) acc).contains k =
        (acc.contains k || (xs.contains k && b.contains k)) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, ih]
      by_cases hB : b.contains x = true
      · simp only [hB, ↓reduceIte, Std.HashSet.contains_insert]
        by_cases hEq : k = x
        · subst hEq
          simp [hB]
        · have hBeq : (x == k) = false := beq_false_of_ne (Ne.symm hEq)
          simp [hEq, hBeq]
      · simp only [hB, Bool.false_eq_true, ↓reduceIte]
        by_cases hEq : k = x
        · subst hEq
          have hBf : b.contains k = false := Bool.eq_false_iff.mpr hB
          simp [hBf]
        · simp [hEq]
  rw [go]
  simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or]
  have hMem : a.toList.contains k = a.contains k := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains]
  rw [hMem]

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

private theorem setRel_intersect {a₁ a₂ b₁ b₂ : Std.HashSet Name}
    (ha : SetRel a₁ a₂) (hb : SetRel b₁ b₂) :
    SetRel (intersectFVars a₁ b₁) (intersectFVars a₂ b₂) := by
  intro v
  rw [intersectFVars_contains, intersectFVars_contains, ha v, hb v]

private theorem optSetRel_merge {o₁ o₂ : Option (Std.HashSet Name)} {s₁ s₂ : Std.HashSet Name}
    (ho : OptSetRel o₁ o₂) (hs : SetRel s₁ s₂) :
    OptSetRel (mergeAssigned o₁ s₁) (mergeAssigned o₂ s₂) := by
  cases o₁ <;> cases o₂
  · exact hs
  · cases ho
  · cases ho
  · exact setRel_intersect ho hs

private theorem forall₂_filter {α : Type} {R : α → α → Prop} {p₁ p₂ : α → Bool}
    {xs ys : List α} (h : List.Forall₂ R xs ys) (hp : ∀ x y, R x y → p₁ x = p₂ y) :
    List.Forall₂ R (xs.filter p₁) (ys.filter p₂) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    simp only [List.filter_cons, hp _ _ hab]
    split
    · exact .cons hab ih
    · exact ih

private theorem foldl_mergeAssigned_rel
    {xs ys : List (FVarId × Std.HashSet Name)}
    (h : List.Forall₂ (fun a b => a.1 = b.1 ∧ SetRel a.2 b.2) xs ys)
    {o₁ o₂ : Option (Std.HashSet Name)} (ho : OptSetRel o₁ o₂) :
    OptSetRel
      (xs.foldl (fun ft (_, ba) => mergeAssigned ft ba) o₁)
      (ys.foldl (fun ft (_, ba) => mergeAssigned ft ba) o₂) := by
  induction h generalizing o₁ o₂ with
  | nil => exact ho
  | cons hab _ ih => exact ih (optSetRel_merge ho hab.2)

mutual
private theorem analyzeInstruction_ren (ρ : Name → Name)
    {localNames₁ localNames₂ assigned₁ assigned₂ needs₁ needs₂ : Std.HashSet Name}
    (hLoc : SetRel localNames₁ localNames₂)
    (hAss : SetRel assigned₁ assigned₂)
    (hNeed : SetRel needs₁ needs₂)
    (i : Instruction) :
    FlowRel
      (analyzeInstruction localNames₁ assigned₁ needs₁ (renInstr ρ i))
      (analyzeInstruction localNames₂ assigned₂ needs₂ i) := by
  cases i with
  | localGet v | localGetObject v =>
    simp only [renInstr, analyzeInstruction, isFunctionLocal, containsFVar, hLoc v, hAss v]
    by_cases hC : (localNames₂.contains v.name && !assigned₂.contains v.name) = true
    · simp only [hC, ↓reduceIte]
      exact ⟨hAss, .nil, setRel_insert hNeed v⟩
    · simp only [hC]
      exact ⟨hAss, .nil, hNeed⟩
  | localSet v =>
    simp only [renInstr, analyzeInstruction, isFunctionLocal, hLoc v]
    by_cases hC : localNames₂.contains v.name = true
    · simp only [hC, ↓reduceIte]
      exact ⟨setRel_insert hAss v, .nil, hNeed⟩
    · simp only [hC]
      exact ⟨hAss, .nil, hNeed⟩
  | block l b =>
    simp only [renInstr, analyzeInstruction]
    have hb := analyzeInstructions_ren ρ hLoc hAss hNeed b
    refine ⟨?_, ?_, hb.2.2⟩
    · exact foldl_mergeAssigned_rel
        (forall₂_filter hb.2.1 (fun x y hxy => by rw [hxy.1])) hb.1
    · exact forall₂_filter hb.2.1 (fun x y hxy => by rw [hxy.1])
  | loop l b =>
    simp only [renInstr, analyzeInstruction]
    have hb := analyzeInstructions_ren ρ hLoc hAss hNeed b
    exact ⟨hb.1, forall₂_filter hb.2.1 (fun x y hxy => by rw [hxy.1]), hb.2.2⟩
  | ifElse a b =>
    simp only [renInstr, analyzeInstruction]
    have ha := analyzeInstructions_ren ρ hLoc hAss hNeed a
    have hb := analyzeInstructions_ren ρ hLoc hAss ha.2.2 b
    refine ⟨?_, forall₂_append ha.2.1 hb.2.1, hb.2.2⟩
    cases h1 : AssignmentFlow.fallthrough (analyzeInstructions localNames₁ assigned₁ needs₁ (renCode ρ a)) <;>
      cases h2 : AssignmentFlow.fallthrough (analyzeInstructions localNames₂ assigned₂ needs₂ a) <;>
      cases h3 : AssignmentFlow.fallthrough (analyzeInstructions localNames₁ assigned₁ (AssignmentFlow.needsInitialization (analyzeInstructions localNames₁ assigned₁ needs₁ (renCode ρ a))) (renCode ρ b)) <;>
      cases h4 : AssignmentFlow.fallthrough (analyzeInstructions localNames₂ assigned₂ (AssignmentFlow.needsInitialization (analyzeInstructions localNames₂ assigned₂ needs₂ a)) b)
    all_goals have ha1 := ha.1; have hb1 := hb.1; rw [h1, h2] at ha1; rw [h3, h4] at hb1; dsimp only [OptSetRel] at ha1 hb1
    all_goals first | exact trivial | exact ha1 | exact hb1 | exact setRel_intersect ha1 hb1
  | br l =>
    simp only [renInstr, analyzeInstruction]
    exact ⟨trivial, .cons ⟨rfl, hAss⟩ .nil, hNeed⟩
  | ret | unreachable =>
    simp only [renInstr, analyzeInstruction]
    exact ⟨trivial, .nil, hNeed⟩
  | call t =>
    simp only [renInstr, analyzeInstruction]
    exact ⟨hAss, .nil, hNeed⟩
  | _ =>
    simp only [renInstr, analyzeInstruction]
    exact ⟨hAss, .nil, hNeed⟩
termination_by sizeOf i
decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)

private theorem analyzeInstructions_ren (ρ : Name → Name)
    {localNames₁ localNames₂ assigned₁ assigned₂ needs₁ needs₂ : Std.HashSet Name}
    (hLoc : SetRel localNames₁ localNames₂)
    (hAss : SetRel assigned₁ assigned₂)
    (hNeed : SetRel needs₁ needs₂)
    (body : List Instruction) :
    FlowRel
      (analyzeInstructions localNames₁ assigned₁ needs₁ (renCode ρ body))
      (analyzeInstructions localNames₂ assigned₂ needs₂ body) := by
  cases body with
  | nil =>
    rw [renCode_nil]
    simp only [analyzeInstructions]
    exact ⟨hAss, .nil, hNeed⟩
  | cons i rest =>
    rw [renCode_cons]
    simp only [analyzeInstructions]
    have hi := analyzeInstruction_ren ρ hLoc hAss hNeed i
    cases h1 : AssignmentFlow.fallthrough (analyzeInstruction localNames₁ assigned₁ needs₁ (renInstr ρ i)) with
    | none =>
      cases h2 : AssignmentFlow.fallthrough (analyzeInstruction localNames₂ assigned₂ needs₂ i) with
      | none => exact hi
      | some a2 => have := hi.1; rw [h1, h2] at this; cases this
    | some a1 =>
      cases h2 : AssignmentFlow.fallthrough (analyzeInstruction localNames₂ assigned₂ needs₂ i) with
      | none => have := hi.1; rw [h1, h2] at this; cases this
      | some a2 =>
        have hAss' : SetRel a1 a2 := by have := hi.1; rw [h1, h2] at this; exact this
        have hr := analyzeInstructions_ren ρ hLoc hAss' hi.2.2 rest
        exact ⟨hr.1, forall₂_append hi.2.1 hr.2.1, hr.2.2⟩
termination_by sizeOf body
decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)
end

private theorem functionLocalNames_ren (ρ : Name → Name) (f : Function) :
    SetRel (functionLocalNames (renFun ρ f)) (functionLocalNames f) := by
  have go : ∀ (xs : List (FVarId × AbiKind)) (s₁ s₂ : Std.HashSet Name),
      SetRel s₁ s₂ →
      SetRel
        ((xs.map renLocalBind).foldl (fun names (fv, _) => names.insert fv.name) s₁)
        (xs.foldl (fun names (fv, _) => names.insert fv.name) s₂) := by
    intro xs
    induction xs with
    | nil => intro _ _ h; exact h
    | cons p rest ih =>
      intro s₁ s₂ h
      simp only [List.map_cons, List.foldl_cons, renLocalBind]
      exact ih _ _ (setRel_insert h p.1)
  unfold functionLocalNames
  simp only [renFun, ← Array.foldl_toList, Array.toList_map]
  exact go f.locals.toList _ _ (setRel_empty _ _)

private theorem functionBodyFallsThrough_ren (ρ : Name → Name) (f : Function) :
    functionBodyFallsThrough (renFun ρ f) = functionBodyFallsThrough f := by
  unfold functionBodyFallsThrough
  have hFlow := analyzeInstructions_ren ρ (functionLocalNames_ren ρ f)
    (setRel_empty (renFun ρ f).locals.size f.locals.size)
    (setRel_empty (renFun ρ f).locals.size f.locals.size) f.body
  have h1 := hFlow.1
  change (AssignmentFlow.fallthrough (analyzeInstructions (functionLocalNames (renFun ρ f))
      (Std.HashSet.emptyWithCapacity (renFun ρ f).locals.size)
      (Std.HashSet.emptyWithCapacity (renFun ρ f).locals.size) (renCode ρ f.body))).isSome =
    (AssignmentFlow.fallthrough (analyzeInstructions (functionLocalNames f)
      (Std.HashSet.emptyWithCapacity f.locals.size)
      (Std.HashSet.emptyWithCapacity f.locals.size) f.body)).isSome
  cases hf1 : AssignmentFlow.fallthrough (analyzeInstructions (functionLocalNames (renFun ρ f))
      (Std.HashSet.emptyWithCapacity (renFun ρ f).locals.size)
      (Std.HashSet.emptyWithCapacity (renFun ρ f).locals.size) (renCode ρ f.body)) <;>
    cases hf2 : AssignmentFlow.fallthrough (analyzeInstructions (functionLocalNames f)
      (Std.HashSet.emptyWithCapacity f.locals.size)
      (Std.HashSet.emptyWithCapacity f.locals.size) f.body)
  · rfl
  · rw [hf1, hf2] at h1; cases h1
  · rw [hf1, hf2] at h1; cases h1
  · rfl

private theorem localsNeedingInitialization_ren (ρ : Name → Name) (f : Function) :
    SetRel (localsNeedingInitialization (renFun ρ f)) (localsNeedingInitialization f) := by
  unfold localsNeedingInitialization
  exact (analyzeInstructions_ren ρ (functionLocalNames_ren ρ f)
    (setRel_empty (renFun ρ f).locals.size f.locals.size)
    (setRel_empty (renFun ρ f).locals.size f.locals.size) f.body).2.2

private theorem renCode_append (ρ : Name → Name) (a b : List Instruction) :
    renCode ρ (a ++ b) = renCode ρ a ++ renCode ρ b := by
  induction a with
  | nil => simp [renCode_nil]
  | cons i rest ih => simp [renCode_cons, ih]

private theorem renCode_tcZeroValue (ρ : Name → Name) (k : AbiKind) :
    renCode ρ (tcZeroValue k) = tcZeroValue k := by
  rw [tcZeroValue_def]
  cases k <;> simp [renCode_cons, renCode_nil, renInstr]

private theorem localInitializations_ren (ρ : Name → Name) (f : Function) :
    localInitializations (renFun ρ f) = renCode ρ (localInitializations f) := by
  have hNeed := localsNeedingInitialization_ren ρ f
  have hGo : ∀ (ls : List (FVarId × AbiKind)),
      (ls.map renLocalBind).flatMap (fun (fv, k) =>
        if containsFVar (localsNeedingInitialization (renFun ρ f)) fv then
          tcZeroValue k ++ [.localSet fv]
        else []) =
      renCode ρ (ls.flatMap fun (fv, k) =>
        if containsFVar (localsNeedingInitialization f) fv then
          tcZeroValue k ++ [.localSet fv]
        else []) := by
    intro ls
    induction ls with
    | nil => simp [renCode_nil]
    | cons p rest ih =>
      simp only [List.map_cons, List.flatMap_cons, renLocalBind]
      rw [renCode_append, ← ih]
      congr 1
      have hC : containsFVar (localsNeedingInitialization (renFun ρ f)) (binaryLocalName p.1) =
          containsFVar (localsNeedingInitialization f) p.1 := hNeed p.1
      rw [hC]
      cases containsFVar (localsNeedingInitialization f) p.1 with
      | false => simp [renCode_nil]
      | true => simp [renCode_append, renCode_cons, renCode_nil, renCode_tcZeroValue, renInstr]
  unfold localInitializations
  have hLocs : (renFun ρ f).locals.toList = f.locals.toList.map renLocalBind := by
    simp [renFun, Array.toList_map]
  rw [hLocs]
  exact hGo f.locals.toList

private theorem parameterAssignments_ren (ρ : Name → Name) (f : Function) :
    parameterAssignments (renFun ρ f) = renCode ρ (parameterAssignments f) := by
  unfold parameterAssignments
  simp only [renFun, Array.toList_map, ← List.map_reverse]
  generalize f.params.toList.reverse = ps
  induction ps with
  | nil => simp [renCode_nil]
  | cons p rest ih =>
    simp only [List.map_cons, renCode_cons, renInstr, renLocalBind, ih]

private theorem boundLabels_ren (ρ : Name → Name) (body : List Instruction) :
    boundLabels (renCode ρ body) = boundLabels body := by
  induction hSz : sizeOf body using Nat.strongRecOn generalizing body with
  | _ sz ih =>
  subst hSz
  cases body with
  | nil => rw [renCode_nil]
  | cons i rest =>
    rw [renCode_cons]
    have hR := ih (sizeOf rest) (by simp +arith) rest rfl
    cases i with
    | block l b =>
      have hB := ih (sizeOf b) (by simp +arith) b rfl
      simp only [renInstr, boundLabels, hB, hR]
    | loop l b =>
      have hB := ih (sizeOf b) (by simp +arith) b rfl
      simp only [renInstr, boundLabels, hB, hR]
    | ifElse a b =>
      have hA := ih (sizeOf a) (by simp +arith) a rfl
      have hB := ih (sizeOf b) (by simp +arith) b rfl
      simp only [renInstr, boundLabels, hA, hB, hR]
    | call t =>
      simp only [renInstr, boundLabels, hR]
    | _ => simp only [renInstr, boundLabels, hR]

private theorem renInstr_eq_call_decl {ρ : Name → Name} {i : Instruction} {c : Name}
    (h : renInstr ρ i = .call (.declaration c)) :
    ∃ c0, i = .call (.declaration c0) ∧ ρ c0 = c := by
  cases i <;> simp only [renInstr] at h
  case call t =>
    cases t with
    | declaration c0 =>
      simp only [renTarget, Instruction.call.injEq, CallTarget.declaration.injEq] at h
      exact ⟨c0, rfl, h⟩
    | runtime op => simp [renTarget] at h
  all_goals cases h

private theorem renInstr_eq_ret {ρ : Name → Name} {i : Instruction} (h : renInstr ρ i = .ret) :
    i = .ret := by
  cases i <;> simp only [renInstr] at h
  case ret => rfl
  all_goals cases h

private theorem renInstr_eq_localSet {ρ : Name → Name} {i : Instruction} {v : FVarId}
    (h : renInstr ρ i = .localSet v) : ∃ v0, i = .localSet v0 ∧ binaryLocalName v0 = v := by
  cases i <;> simp only [renInstr] at h
  case localSet v0 => cases h; exact ⟨v0, rfl, rfl⟩
  all_goals cases h

private theorem renInstr_eq_localGet {ρ : Name → Name} {i : Instruction} {v : FVarId}
    (h : renInstr ρ i = .localGet v) : ∃ v0, i = .localGet v0 ∧ binaryLocalName v0 = v := by
  cases i <;> simp only [renInstr] at h
  case localGet v0 => cases h; exact ⟨v0, rfl, rfl⟩
  all_goals cases h

private theorem renCode_eq_nil_iff {ρ : Name → Name} {xs : List Instruction} :
    renCode ρ xs = [] ↔ xs = [] := by
  cases xs with
  | nil => simp [renCode_nil]
  | cons i rest => simp [renCode_cons]

private theorem renCode_eq_pair_call_ret {ρ : Name → Name} {xs : List Instruction} {c : Name}
    (h : renCode ρ xs = [.call (.declaration c), .ret]) :
    ∃ c0, xs = [.call (.declaration c0), .ret] ∧ ρ c0 = c := by
  cases xs with
  | nil => rw [renCode_nil] at h; cases h
  | cons i rest =>
    rw [renCode_cons] at h
    injection h with h1 h2
    obtain ⟨c0, rfl, rfl⟩ := renInstr_eq_call_decl h1
    cases rest with
    | nil => rw [renCode_nil] at h2; cases h2
    | cons j rest' =>
      rw [renCode_cons] at h2
      injection h2 with h3 h4
      obtain rfl := renInstr_eq_ret h3
      obtain rfl := renCode_eq_nil_iff.mp h4
      exact ⟨c0, rfl, rfl⟩

private theorem renCode_eq_quad_call_ret {ρ : Name → Name} {xs : List Instruction}
    {c : Name} {r1 r2 : FVarId}
    (h : renCode ρ xs = [.call (.declaration c), .localSet r1, .localGet r2, .ret]) :
    ∃ c0 v1 v2, xs = [.call (.declaration c0), .localSet v1, .localGet v2, .ret] ∧
      ρ c0 = c ∧ binaryLocalName v1 = r1 ∧ binaryLocalName v2 = r2 := by
  cases xs with
  | nil => rw [renCode_nil] at h; cases h
  | cons i rest =>
    rw [renCode_cons] at h
    injection h with h1 h2
    obtain ⟨c0, rfl, rfl⟩ := renInstr_eq_call_decl h1
    cases rest with
    | nil => rw [renCode_nil] at h2; cases h2
    | cons j rest2 =>
      rw [renCode_cons] at h2
      injection h2 with h3 h4
      obtain ⟨v1, rfl, rfl⟩ := renInstr_eq_localSet h3
      cases rest2 with
      | nil => rw [renCode_nil] at h4; cases h4
      | cons k rest3 =>
        rw [renCode_cons] at h4
        injection h4 with h5 h6
        obtain ⟨v2, rfl, rfl⟩ := renInstr_eq_localGet h5
        cases rest3 with
        | nil => rw [renCode_nil] at h6; cases h6
        | cons l rest4 =>
          rw [renCode_cons] at h6
          injection h6 with h7 h8
          obtain rfl := renInstr_eq_ret h7
          obtain rfl := renCode_eq_nil_iff.mp h8
          exact ⟨c0, v1, v2, rfl, rfl, rfl, rfl⟩

private def SelfInj (ρ : Name → Name) (fnName : Name) (body : List Instruction) : Prop :=
  ∀ n, CallTarget.declaration n ∈ callees body → (ρ n == ρ fnName) = (n == fnName)

private theorem selfInj_of_valid_runtimeOnly {m : Linker.Mod} {ρ : Name → Name}
    (rt : RuntimeOnly m) (S : Separate m ρ) (valid : validateModule m = .ok ())
    {f : Function} (mem : f ∈ m.functions) : SelfInj ρ f.name f.body := by
  have ok := Fir.Wasm.validateFunction_ok_of_validateModule m f valid (by simpa using mem)
  obtain ⟨_, _, _, checked, _⟩ := Fir.Wasm.validateFunction_facts ok
  have hExtM : externals m = [] := by
    unfold externals
    rw [List.filterMap_eq_nil_iff]
    intro i hi
    obtain ⟨op, hKey⟩ := rt i (by simpa using hi)
    simp [Import.declaration?, hKey]
  have hDefNodup : ((defined m).map ρ).Nodup := by
    have := S.names
    rwa [hExtM, List.nil_append] at this
  have hfDef : f.name ∈ defined m := List.mem_map.mpr ⟨f, by simpa using mem, rfl⟩
  intro n hIn
  obtain ⟨_, sig⟩ := Renaming.checked_calls checked _ hIn
  obtain ⟨_, idx⟩ := resolved_of_signature ((checkIndex_signature m (.declaration n)).symm.trans sig)
  obtain ⟨i, lt, nameEq, _⟩ := defined_target idx (callIndex_declaration_ge_of_runtimeOnly rt idx)
  have hnDef : n ∈ defined m :=
    List.mem_map.mpr ⟨m.functions[i], by simp, (CallTarget.declaration.inj nameEq).symm⟩
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun eq => Renaming.inj_of_nodup hDefNodup hnDef hfDef eq, congrArg ρ⟩

private theorem callees_cons_sub (i : Instruction) (rest : List Instruction) :
    (∀ t ∈ callees rest, t ∈ callees (i :: rest)) ∧
    (∀ l b, i = .block l b → ∀ t ∈ callees b, t ∈ callees (i :: rest)) ∧
    (∀ l b, i = .loop l b → ∀ t ∈ callees b, t ∈ callees (i :: rest)) ∧
    (∀ a b, i = .ifElse a b → (∀ t ∈ callees a, t ∈ callees (i :: rest)) ∧
      (∀ t ∈ callees b, t ∈ callees (i :: rest))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht; cases i <;> simp [callees, ht]
  · rintro l b rfl t ht; simp [callees, ht]
  · rintro l b rfl t ht; simp [callees, ht]
  · rintro a b rfl; exact ⟨fun t ht => by simp [callees, ht], fun t ht => by simp [callees, ht]⟩

private theorem containsDirectSelfTailCall_cons_other (f : Function) (i : Instruction)
    (rest : List Instruction)
    (hNot1 : ∀ c, i :: rest ≠ [.call (.declaration c), .ret])
    (hNot2 : ∀ c r1 r2, i :: rest ≠ [.call (.declaration c), .localSet r1, .localGet r2, .ret]) :
    containsDirectSelfTailCall f (i :: rest) =
      (instructionContainsDirectSelfTailCall f i || containsDirectSelfTailCall f rest) := by
  rw [containsDirectSelfTailCall.eq_def]
  split
  · next c hC => exact absurd hC (hNot1 c)
  · next c r1 r2 hC => exact absurd hC (hNot2 c r1 r2)
  · next i0 rest0 _ _ hC =>
    injection hC with hi0 hrest0
    subst hi0; subst hrest0
    rfl
  · next hN => cases hN

private theorem containsDirectSelfTailCall_ren {ρ : Name → Name} {f : Function}
    (body : List Instruction) (inj : SelfInj ρ f.name body) :
    containsDirectSelfTailCall (renFun ρ f) (renCode ρ body) =
      containsDirectSelfTailCall f body := by
  induction hSz : sizeOf body using Nat.strongRecOn generalizing body with
  | _ sz ih =>
  subst hSz
  cases body with
  | nil => rw [renCode_nil]; rfl
  | cons i rest =>
    by_cases hP1 : ∃ c, i :: rest = [.call (.declaration c), .ret]
    · obtain ⟨c, hC⟩ := hP1
      rw [hC, renCode_cons, renCode_cons, renCode_nil]
      have hInj := inj c (by rw [hC]; simp [callees])
      simpa [renInstr, renTarget, renFun, containsDirectSelfTailCall] using hInj
    · by_cases hP2 : ∃ c r1 r2, i :: rest = [.call (.declaration c), .localSet r1, .localGet r2, .ret]
      · obtain ⟨c, r1, r2, hC⟩ := hP2
        rw [hC, renCode_cons, renCode_cons, renCode_cons, renCode_cons, renCode_nil]
        have hInj := inj c (by rw [hC]; simp [callees])
        simp [renInstr, renTarget, renFun, containsDirectSelfTailCall, hInj, sameFVar,
          binaryLocalName_name_beq]
      · have hNot1 : ∀ c, i :: rest ≠ [.call (.declaration c), .ret] := fun c h => hP1 ⟨c, h⟩
        have hNot2 : ∀ c r1 r2, i :: rest ≠ [.call (.declaration c), .localSet r1, .localGet r2, .ret] :=
          fun c r1 r2 h => hP2 ⟨c, r1, r2, h⟩
        have hNotRen1 : ∀ c, renInstr ρ i :: renCode ρ rest ≠ [.call (.declaration c), .ret] := by
          intro c h
          rw [← renCode_cons] at h
          obtain ⟨c0, h0, _⟩ := renCode_eq_pair_call_ret h
          exact hNot1 c0 h0
        have hNotRen2 : ∀ c r1 r2, renInstr ρ i :: renCode ρ rest ≠
            [.call (.declaration c), .localSet r1, .localGet r2, .ret] := by
          intro c r1 r2 h
          rw [← renCode_cons] at h
          obtain ⟨c0, v1, v2, h0, _⟩ := renCode_eq_quad_call_ret h
          exact hNot2 c0 v1 v2 h0
        rw [renCode_cons,
            containsDirectSelfTailCall_cons_other _ _ _ hNotRen1 hNotRen2,
            containsDirectSelfTailCall_cons_other _ _ _ hNot1 hNot2]
        have hSub := callees_cons_sub i rest
        have hTail := ih (sizeOf rest) (by simp +arith) rest (fun n hn => inj n (hSub.1 _ hn)) rfl
        have hHead : instructionContainsDirectSelfTailCall (renFun ρ f) (renInstr ρ i) =
            instructionContainsDirectSelfTailCall f i := by
          cases i with
          | block l b =>
            simp only [renInstr, instructionContainsDirectSelfTailCall]
            exact ih (sizeOf b) (by simp +arith) b (fun n hn => inj n (hSub.2.1 l b rfl _ hn)) rfl
          | loop l b =>
            simp only [renInstr, instructionContainsDirectSelfTailCall]
            exact ih (sizeOf b) (by simp +arith) b (fun n hn => inj n (hSub.2.2.1 l b rfl _ hn)) rfl
          | ifElse a b =>
            simp only [renInstr, instructionContainsDirectSelfTailCall]
            rw [ih (sizeOf a) (by simp +arith) a (fun n hn => inj n ((hSub.2.2.2 a b rfl).1 _ hn)) rfl,
                ih (sizeOf b) (by simp +arith) b (fun n hn => inj n ((hSub.2.2.2 a b rfl).2 _ hn)) rfl]
          | call t => cases t <;> rfl
          | _ => rfl
        rw [hHead, hTail]

private theorem instructions_restart_eq {m m' : Linker.Mod} {f : Function} {ρ : Name → Name}
    {lbl₁ lbl₂ : FVarId} {labels : LabelContext}
    (hFresh₁ : LabelFreshIn lbl₁ labels) (hFresh₂ : LabelFreshIn lbl₂ labels) :
    FirTalos.instructions m' (renFun ρ f) (labels ++ [some lbl₁])
        (restartInstructions (renFun ρ f) lbl₁) =
      FirTalos.instructions m f (labels ++ [some lbl₂])
        (restartInstructions f lbl₂) := by
  have hFindMem : ∀ (xs : List (FVarId × AbiKind)) (p : FVarId × AbiKind),
      p ∈ xs → ∃ idx, FirTalos.findFVar? xs p.1 = some idx := by
    intro xs p hp
    induction xs with
    | nil => cases hp
    | cons hd tl ih =>
      simp only [FirTalos.findFVar?]
      by_cases hEq : (hd.1.name == p.1.name) = true
      · exact ⟨0, by simp [hEq]⟩
      · rcases List.mem_cons.mp hp with rfl | hTl
        · simp at hEq
        · obtain ⟨idx, hIdx⟩ := ih hTl
          exact ⟨idx + 1, by simp [hEq, hIdx]⟩
  have hNoCall : ∀ (ops : List Instruction),
      (∀ op ∈ ops, (∀ t, op ≠ .call t) ∧ (∀ l b, op ≠ .block l b) ∧
        (∀ l b, op ≠ .loop l b) ∧ (∀ a b, op ≠ .ifElse a b) ∧ (∀ l, op ≠ .br l) ∧
        (∀ v, (op = .localGet v ∨ op = .localGetObject v ∨ op = .localSet v) →
          ∃ idx, FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v = some idx)) →
      FirTalos.instructions m' (renFun ρ f) (labels ++ [some lbl₁]) (renCode ρ ops) =
        FirTalos.instructions m f (labels ++ [some lbl₂]) ops := by
    intro ops
    have hLoc : (renFun ρ f).params.toList ++ (renFun ρ f).locals.toList =
        (f.params.toList ++ f.locals.toList).map fun p => (binaryLocalName p.1, p.2) := by
      simp only [renFun, Array.toList_map, List.map_append]; rfl
    induction ops with
    | nil => intro _; simp [renCode_nil, FirTalos.instructions]
    | cons op rest ih =>
      intro hAll
      have hOp := hAll op List.mem_cons_self
      have hOne : FirTalos.instruction m' (renFun ρ f) (labels ++ [some lbl₁]) (renInstr ρ op) =
          FirTalos.instruction m f (labels ++ [some lbl₂]) op := by
        cases op with
        | call t => exact absurd rfl (hOp.1 t)
        | block l b => exact absurd rfl (hOp.2.1 l b)
        | loop l b => exact absurd rfl (hOp.2.2.1 l b)
        | ifElse a b => exact absurd rfl (hOp.2.2.2.1 a b)
        | br l => exact absurd rfl (hOp.2.2.2.2.1 l)
        | localGet v =>
          obtain ⟨idx, hIdx⟩ := hOp.2.2.2.2.2 v (Or.inl rfl)
          simp only [renInstr, FirTalos.instruction, hLoc, findFVar?_ren, hIdx]
        | localGetObject v =>
          obtain ⟨idx, hIdx⟩ := hOp.2.2.2.2.2 v (Or.inr (Or.inl rfl))
          simp only [renInstr, FirTalos.instruction, hLoc, findFVar?_ren, hIdx]
        | localSet v =>
          obtain ⟨idx, hIdx⟩ := hOp.2.2.2.2.2 v (Or.inr (Or.inr rfl))
          simp only [renInstr, FirTalos.instruction, hLoc, findFVar?_ren, hIdx]
        | _ => simp only [renInstr, FirTalos.instruction]
      simp only [renCode_cons, FirTalos.instructions, hOne,
        ih (fun x hx => hAll x (List.mem_cons_of_mem _ hx))]
  unfold restartInstructions
  rw [parameterAssignments_ren, localInitializations_ren,
    FirTalos.Correctness.instructions_append, FirTalos.Correctness.instructions_append,
    FirTalos.Correctness.instructions_append, FirTalos.Correctness.instructions_append]
  have hParamOps : ∀ op ∈ parameterAssignments f,
      (∀ t, op ≠ .call t) ∧ (∀ l b, op ≠ .block l b) ∧
      (∀ l b, op ≠ .loop l b) ∧ (∀ a b, op ≠ .ifElse a b) ∧ (∀ l, op ≠ .br l) ∧
      (∀ v, (op = .localGet v ∨ op = .localGetObject v ∨ op = .localSet v) →
        ∃ idx, FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v = some idx) := by
    intro op hMem
    unfold parameterAssignments at hMem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hMem
    refine ⟨fun _ => nofun, fun _ _ => nofun, fun _ _ => nofun, fun _ _ => nofun, fun _ => nofun,
      fun v hv => ?_⟩
    rcases hv with h | h | h
    · cases h
    · cases h
    · injection h with hv'; subst hv'
      exact hFindMem _ p (List.mem_append_left _ (List.mem_reverse.mp hp))
  have hZeroOps : ∀ (k : AbiKind) (op : Instruction), op ∈ tcZeroValue k →
      (∀ t, op ≠ .call t) ∧ (∀ l b, op ≠ .block l b) ∧
      (∀ l b, op ≠ .loop l b) ∧ (∀ a b, op ≠ .ifElse a b) ∧ (∀ l, op ≠ .br l) ∧
      (∀ v, (op = .localGet v ∨ op = .localGetObject v ∨ op = .localSet v) →
        ∃ idx, FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v = some idx) := by
    intro k op hMem
    rw [tcZeroValue_def] at hMem
    cases k <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    all_goals rcases hMem with rfl | rfl <;>
      exact ⟨fun _ => nofun, fun _ _ => nofun, fun _ _ => nofun, fun _ _ => nofun, fun _ => nofun,
        fun _ h => by rcases h with h | h | h <;> cases h⟩
  have hLocalOps : ∀ op ∈ localInitializations f,
      (∀ t, op ≠ .call t) ∧ (∀ l b, op ≠ .block l b) ∧
      (∀ l b, op ≠ .loop l b) ∧ (∀ a b, op ≠ .ifElse a b) ∧ (∀ l, op ≠ .br l) ∧
      (∀ v, (op = .localGet v ∨ op = .localGetObject v ∨ op = .localSet v) →
        ∃ idx, FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v = some idx) := by
    intro op hMem
    unfold localInitializations at hMem
    obtain ⟨⟨v, k⟩, hvk, hIn⟩ := List.mem_flatMap.mp hMem
    dsimp only at hIn
    split at hIn
    · rcases List.mem_append.mp hIn with hZ | hSet
      · exact hZeroOps k op hZ
      · rw [List.mem_singleton.mp hSet]
        refine ⟨fun _ => nofun, fun _ _ => nofun, fun _ _ => nofun, fun _ _ => nofun, fun _ => nofun,
          fun v' hv' => ?_⟩
        rcases hv' with h | h | h
        · cases h
        · cases h
        · injection h with hv0; subst hv0
          exact hFindMem _ (v, k) (List.mem_append_right _ hvk)
    · cases hIn
  rw [hNoCall _ hParamOps, hNoCall _ hLocalOps]
  have hBr : FirTalos.instructions m' (renFun ρ f) (labels ++ [some lbl₁]) [.br lbl₁] =
      FirTalos.instructions m f (labels ++ [some lbl₂]) [.br lbl₂] := by
    simp only [FirTalos.instructions, FirTalos.instruction,
      findLabel?_append_fresh hFresh₁, findLabel?_append_fresh hFresh₂]
  rw [hBr]

private theorem rewriteInstructions_cons_other (f : Function) (lbl : FVarId)
    (restart : List Instruction) (i : Instruction) (rest : List Instruction)
    (hNot1 : ∀ c, i :: rest ≠ [.call (.declaration c), .ret])
    (hNot2 : ∀ c r1 r2, i :: rest ≠ [.call (.declaration c), .localSet r1, .localGet r2, .ret]) :
    (rewriteInstructions f lbl restart (i :: rest)).1 =
      (rewriteInstruction f lbl restart i).1 :: (rewriteInstructions f lbl restart rest).1 := by
  rw [rewriteInstructions.eq_def]
  revert hNot1 hNot2
  split
  · next c hC => intro hNot1 _; exact absurd hC (hNot1 c)
  · next c r1 r2 hC => intro _ hNot2; exact absurd hC (hNot2 c r1 r2)
  · next i0 rest0 _ _ hC =>
    intro _ _
    injection hC with hi0 hrest0
    subst hi0; subst hrest0
    rfl
  · next hN => cases hN

private theorem instructions_rewrite_ren {m m' : Linker.Mod} {f : Function} {ρ : Name → Name}
    (hCall : ∀ t k, callIndex? m t = some k → callIndex? m' (renTarget ρ t) = some k)
    {lbl₁ lbl₂ : FVarId} (body : List Instruction)
    (inj : SelfInj ρ f.name body)
    (hFreshBody₁ : ∀ l ∈ boundLabels body, l.name ≠ lbl₁.name)
    (hFreshBody₂ : ∀ l ∈ boundLabels body, l.name ≠ lbl₂.name)
    (labels : LabelContext)
    (hFresh₁ : LabelFreshIn lbl₁ labels) (hFresh₂ : LabelFreshIn lbl₂ labels)
    {wsOrig : Wasm.Program} (hOrig : FirTalos.instructions m f labels body = .ok wsOrig) :
    FirTalos.instructions m' (renFun ρ f) (labels ++ [some lbl₁])
        (rewriteInstructions (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁) (renCode ρ body)).1 =
      FirTalos.instructions m f (labels ++ [some lbl₂])
        (rewriteInstructions f lbl₂ (restartInstructions f lbl₂) body).1 := by
  induction hSz : sizeOf body using Nat.strongRecOn generalizing body labels wsOrig with
  | _ sz ih =>
  subst hSz
  cases body with
  | nil =>
    rw [renCode_nil, rewriteInstructions.eq_def, rewriteInstructions.eq_def]
    simp [FirTalos.instructions]
  | cons i rest =>
    by_cases hP1 : ∃ c, i :: rest = [.call (.declaration c), .ret]
    · obtain ⟨c0, hC⟩ := hP1
      rw [hC] at hOrig inj ⊢
      rw [renCode_cons, renCode_cons, renCode_nil]
      change FirTalos.instructions m' (renFun ρ f) (labels ++ [some lbl₁])
          (rewriteInstructions (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁)
            [.call (.declaration (ρ c0)), .ret]).1 = _
      rw [rewriteInstructions.eq_def, rewriteInstructions.eq_def]
      have hInj := inj c0 (by simp [callees])
      dsimp only [renFun]
      by_cases hY : (c0 == f.name) = true
      · have hY' : (ρ c0 == ρ f.name) = true := hInj.trans hY
        simp only [hY, hY', ↓reduceIte]
        exact instructions_restart_eq hFresh₁ hFresh₂
      · have hN' : ¬ (ρ c0 == ρ f.name) = true := by rw [hInj]; exact hY
        simp only [hY, hN']
        obtain ⟨_, _, _, hCallI, _⟩ := DecrementPass.adapt_cons hOrig
        obtain ⟨k, hIdx, _⟩ := DecrementPass.adapt_call hCallI
        have hIdx' : callIndex? m' (.declaration (ρ c0)) = some k := hCall (.declaration c0) k hIdx
        simp [FirTalos.instructions, FirTalos.instruction, hIdx, hIdx']
    · by_cases hP2 : ∃ c r1 r2, i :: rest = [.call (.declaration c), .localSet r1, .localGet r2, .ret]
      · obtain ⟨c0, r1, r2, hC⟩ := hP2
        rw [hC] at hOrig inj ⊢
        rw [renCode_cons, renCode_cons, renCode_cons, renCode_cons, renCode_nil]
        change FirTalos.instructions m' (renFun ρ f) (labels ++ [some lbl₁])
            (rewriteInstructions (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁)
              [.call (.declaration (ρ c0)), .localSet (binaryLocalName r1),
                .localGet (binaryLocalName r2), .ret]).1 = _
        rw [rewriteInstructions.eq_def, rewriteInstructions.eq_def]
        have hInj := inj c0 (by simp [callees])
        have hSame : sameFVar (binaryLocalName r1) (binaryLocalName r2) = sameFVar r1 r2 :=
          binaryLocalName_name_beq r1 r2
        dsimp only [renFun]
        by_cases hY : ((c0 == f.name && sameFVar r1 r2) && (f.results.size == 1)) = true
        · have hY' : ((ρ c0 == ρ f.name && sameFVar (binaryLocalName r1) (binaryLocalName r2)) &&
              (f.results.size == 1)) = true := by
            rw [hInj, hSame]; exact hY
          simp only [hY, hY', ↓reduceIte]
          exact instructions_restart_eq hFresh₁ hFresh₂
        · have hN' : ¬ ((ρ c0 == ρ f.name && sameFVar (binaryLocalName r1) (binaryLocalName r2)) &&
              (f.results.size == 1)) = true := by
            rw [hInj, hSame]; exact hY
          simp only [hY, hN']
          obtain ⟨_, _, _, hCallI, hRest1⟩ := DecrementPass.adapt_cons hOrig
          obtain ⟨_, _, _, hSetI, hRest2⟩ := DecrementPass.adapt_cons hRest1
          obtain ⟨_, _, _, hGetI, _⟩ := DecrementPass.adapt_cons hRest2
          obtain ⟨k, hIdx, _⟩ := DecrementPass.adapt_call hCallI
          have hIdx' : callIndex? m' (.declaration (ρ c0)) = some k := hCall (.declaration c0) k hIdx
          have hLoc : f.params.toList.map renLocalBind ++ f.locals.toList.map renLocalBind =
              (f.params.toList ++ f.locals.toList).map fun p => (binaryLocalName p.1, p.2) := by
            rw [← List.map_append]; rfl
          cases hF1 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) r1 with
          | none => simp [FirTalos.instruction, hF1] at hSetI
          | some idx1 =>
            cases hF2 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) r2 with
            | none => simp [FirTalos.instruction, hF2] at hGetI
            | some idx2 =>
              simp [FirTalos.instructions, FirTalos.instruction, hIdx, hIdx', hF1, hF2]
              rw [hLoc, findFVar?_ren, findFVar?_ren, hF1, hF2]; rfl
      · have hNot1 : ∀ c, i :: rest ≠ [.call (.declaration c), .ret] := fun c h => hP1 ⟨c, h⟩
        have hNot2 : ∀ c r1 r2, i :: rest ≠ [.call (.declaration c), .localSet r1, .localGet r2, .ret] :=
          fun c r1 r2 h => hP2 ⟨c, r1, r2, h⟩
        have hNotRen1 : ∀ c, renInstr ρ i :: renCode ρ rest ≠ [.call (.declaration c), .ret] := by
          intro c h; rw [← renCode_cons] at h
          obtain ⟨c0, h0, _⟩ := renCode_eq_pair_call_ret h; exact hNot1 c0 h0
        have hNotRen2 : ∀ c r1 r2, renInstr ρ i :: renCode ρ rest ≠
            [.call (.declaration c), .localSet r1, .localGet r2, .ret] := by
          intro c r1 r2 h; rw [← renCode_cons] at h
          obtain ⟨c0, v1, v2, h0, _⟩ := renCode_eq_quad_call_ret h; exact hNot2 c0 v1 v2 h0
        rw [renCode_cons,
            rewriteInstructions_cons_other _ _ _ _ _ hNotRen1 hNotRen2,
            rewriteInstructions_cons_other _ _ _ _ _ hNot1 hNot2]
        obtain ⟨wI, wsR, _, hOrigI, hOrigR⟩ := DecrementPass.adapt_cons hOrig
        have hSub := callees_cons_sub i rest
        have hFB1R : ∀ l ∈ boundLabels rest, l.name ≠ lbl₁.name := by
          intro l hl; cases i <;> exact hFreshBody₁ l (by simp [boundLabels, hl])
        have hFB2R : ∀ l ∈ boundLabels rest, l.name ≠ lbl₂.name := by
          intro l hl; cases i <;> exact hFreshBody₂ l (by simp [boundLabels, hl])
        have hRecRest := ih (sizeOf rest) (by simp +arith) rest
          (fun n hn => inj n (hSub.1 _ hn)) hFB1R hFB2R labels hFresh₁ hFresh₂ hOrigR rfl
        have hOne : FirTalos.instruction m' (renFun ρ f) (labels ++ [some lbl₁])
            (rewriteInstruction (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁) (renInstr ρ i)).1 =
            FirTalos.instruction m f (labels ++ [some lbl₂])
              (rewriteInstruction f lbl₂ (restartInstructions f lbl₂) i).1 := by
          cases i with
          | block l b =>
            obtain ⟨qb, hB, _⟩ := DecrementPass.adapt_block hOrigI
            have hL1 : l.name ≠ lbl₁.name := hFreshBody₁ l (by simp [boundLabels])
            have hL2 : l.name ≠ lbl₂.name := hFreshBody₂ l (by simp [boundLabels])
            have hRecB := ih (sizeOf b) (by simp +arith) b
              (fun n hn => inj n (hSub.2.1 l b rfl _ hn))
              (fun x hx => hFreshBody₁ x (by simp [boundLabels, hx]))
              (fun x hx => hFreshBody₂ x (by simp [boundLabels, hx]))
              (some l :: labels)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC; exact hL1
                · exact hFresh₁ c hM)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC; exact hL2
                · exact hFresh₂ c hM) hB rfl
            simp only [renInstr, rewriteInstruction, FirTalos.instruction]
            simp only [List.cons_append] at hRecB
            rw [hRecB]
          | loop l b =>
            obtain ⟨qb, hB, _⟩ := DecrementPass.adapt_loop hOrigI
            have hL1 : l.name ≠ lbl₁.name := hFreshBody₁ l (by simp [boundLabels])
            have hL2 : l.name ≠ lbl₂.name := hFreshBody₂ l (by simp [boundLabels])
            have hRecB := ih (sizeOf b) (by simp +arith) b
              (fun n hn => inj n (hSub.2.2.1 l b rfl _ hn))
              (fun x hx => hFreshBody₁ x (by simp [boundLabels, hx]))
              (fun x hx => hFreshBody₂ x (by simp [boundLabels, hx]))
              (some l :: labels)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC; exact hL1
                · exact hFresh₁ c hM)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC; exact hL2
                · exact hFresh₂ c hM) hB rfl
            simp only [renInstr, rewriteInstruction, FirTalos.instruction]
            simp only [List.cons_append] at hRecB
            rw [hRecB]
          | ifElse a b =>
            obtain ⟨qa, qb, hA, hB, _⟩ := DecrementPass.adapt_if hOrigI
            have hRecA := ih (sizeOf a) (by simp +arith) a
              (fun n hn => inj n ((hSub.2.2.2 a b rfl).1 _ hn))
              (fun x hx => hFreshBody₁ x (by simp [boundLabels, hx]))
              (fun x hx => hFreshBody₂ x (by simp [boundLabels, hx]))
              (none :: labels)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC
                · exact hFresh₁ c hM)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC
                · exact hFresh₂ c hM) hA rfl
            have hRecB := ih (sizeOf b) (by simp +arith) b
              (fun n hn => inj n ((hSub.2.2.2 a b rfl).2 _ hn))
              (fun x hx => hFreshBody₁ x (by simp [boundLabels, hx]))
              (fun x hx => hFreshBody₂ x (by simp [boundLabels, hx]))
              (none :: labels)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC
                · exact hFresh₁ c hM)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC
                · exact hFresh₂ c hM) hB rfl
            simp only [renInstr, rewriteInstruction, FirTalos.instruction]
            simp only [List.cons_append] at hRecA hRecB
            rw [hRecA, hRecB]
          | call t =>
            obtain ⟨k, hIdx, _⟩ := DecrementPass.adapt_call hOrigI
            have hIdx' := hCall t k hIdx
            simp only [renInstr, rewriteInstruction, FirTalos.instruction, hIdx, hIdx']
          | br l =>
            obtain ⟨d, hFind, _⟩ := DecrementPass.adapt_br hOrigI
            simp only [renInstr, rewriteInstruction, FirTalos.instruction,
              findLabel?_append_of_some hFind]
          | localGet v =>
            have hLoc : (renFun ρ f).params.toList ++ (renFun ρ f).locals.toList =
                (f.params.toList ++ f.locals.toList).map fun p => (binaryLocalName p.1, p.2) := by
              simp only [renFun, Array.toList_map, List.map_append]; rfl
            cases hF : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v with
            | none => simp [FirTalos.instruction, hF] at hOrigI
            | some idx =>
              simp only [renInstr, rewriteInstruction, FirTalos.instruction, hLoc, findFVar?_ren, hF]
          | localGetObject v =>
            have hLoc : (renFun ρ f).params.toList ++ (renFun ρ f).locals.toList =
                (f.params.toList ++ f.locals.toList).map fun p => (binaryLocalName p.1, p.2) := by
              simp only [renFun, Array.toList_map, List.map_append]; rfl
            cases hF : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v with
            | none => simp [FirTalos.instruction, hF] at hOrigI
            | some idx =>
              simp only [renInstr, rewriteInstruction, FirTalos.instruction, hLoc, findFVar?_ren, hF]
          | localSet v =>
            have hLoc : (renFun ρ f).params.toList ++ (renFun ρ f).locals.toList =
                (f.params.toList ++ f.locals.toList).map fun p => (binaryLocalName p.1, p.2) := by
              simp only [renFun, Array.toList_map, List.map_append]; rfl
            cases hF : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) v with
            | none => simp [FirTalos.instruction, hF] at hOrigI
            | some idx =>
              simp only [renInstr, rewriteInstruction, FirTalos.instruction, hLoc, findFVar?_ren, hF]
          | _ =>
            simp only [renInstr, rewriteInstruction, FirTalos.instruction]
        simp only [FirTalos.instructions, hOne, hRecRest]

private theorem flows_restart_fst (f : Function) (lbl : FVarId) (r : Bool) :
    (Linker.flows r (restartInstructions f lbl)).1 = false := by
  have hApp : ∀ (r : Bool) (p q : List Instruction),
      Linker.flows r (p ++ q) =
        let a := Linker.flows r p
        let b := Linker.flows a.1 q
        (b.1, a.2 ++ b.2) := by
    intro r p q
    induction p generalizing r with
    | nil => simp [Linker.flows]
    | cons i p ih =>
      simp only [List.cons_append, Linker.flows, ih, List.append_assoc]
  unfold restartInstructions
  rw [hApp]
  simp [Linker.flows, Linker.flowsOne]

private theorem findLabel?_mem_labels {labels : LabelContext} {l : FVarId} {d : Nat}
    (h : findLabel? labels l = some d) : ∃ c, some c ∈ labels ∧ c.name = l.name := by
  induction labels generalizing d with
  | nil => simp [findLabel?] at h
  | cons head tail ih =>
    cases head with
    | none =>
      simp only [findLabel?] at h
      cases hTail : findLabel? tail l with
      | none => simp [hTail] at h
      | some d' =>
        obtain ⟨c, hMem, hEq⟩ := ih hTail
        exact ⟨c, List.mem_cons_of_mem _ hMem, hEq⟩
    | some c =>
      simp only [findLabel?] at h
      split at h
      · rename_i hBeq
        exact ⟨c, List.mem_cons_self, (beq_iff_eq.mp hBeq)⟩
      · cases hTail : findLabel? tail l with
        | none => simp [hTail] at h
        | some d' =>
          obtain ⟨c', hMem, hEq⟩ := ih hTail
          exact ⟨c', List.mem_cons_of_mem _ hMem, hEq⟩

private theorem flows_rewrite_fst_eq {m : Linker.Mod} {ρ : Name → Name} {f : Function}
    {lbl₁ lbl₂ : FVarId} (r : Bool) (body : List Instruction)
    (inj : SelfInj ρ f.name body)
    (hFB1 : ∀ l ∈ boundLabels body, l.name ≠ lbl₁.name)
    (hFB2 : ∀ l ∈ boundLabels body, l.name ≠ lbl₂.name)
    (labels : LabelContext)
    (hFresh₁ : LabelFreshIn lbl₁ labels) (hFresh₂ : LabelFreshIn lbl₂ labels)
    {wsOrig : Wasm.Program} (hOrig : FirTalos.instructions m f labels body = .ok wsOrig) :
    let a := Linker.flows r (rewriteInstructions (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁) (renCode ρ body)).1
    let b := Linker.flows r (rewriteInstructions f lbl₂ (restartInstructions f lbl₂) body).1
    a.1 = b.1 ∧ a.2.filter (· != lbl₁.name) = b.2.filter (· != lbl₂.name) := by
  have hApp : ∀ (r : Bool) (p q : List Instruction),
      Linker.flows r (p ++ q) =
        let a := Linker.flows r p
        let b := Linker.flows a.1 q
        (b.1, a.2 ++ b.2) := by
    intro r p q
    induction p generalizing r with
    | nil => simp [Linker.flows]
    | cons i p ih =>
      simp only [List.cons_append, Linker.flows, ih, List.append_assoc]
  have hRestartFilter : ∀ (g : Function) (lbl : FVarId) (r : Bool),
      (Linker.flows r (restartInstructions g lbl)).2.filter (· != lbl.name) = [] := by
    intro g lbl r
    have hSimpleList : ∀ (ops : List Instruction) (r : Bool),
        (∀ op ∈ ops, op.hasSimpleFallthrough) → Linker.flows r ops = (r, []) := by
      intro ops
      induction ops with
      | nil => intro r _; simp [Linker.flows]
      | cons op rest ih =>
        intro r hAll
        simp only [Linker.flows, Linker.flowsOne_simple (hAll op List.mem_cons_self),
          ih r (fun x hx => hAll x (List.mem_cons_of_mem _ hx)), List.nil_append]
    have hSimpleParam : ∀ op ∈ parameterAssignments g, op.hasSimpleFallthrough := by
      intro op hMem
      unfold parameterAssignments at hMem
      obtain ⟨⟨v, k⟩, _, rfl⟩ := List.mem_map.mp hMem; trivial
    have hSimpleZero : ∀ (k : AbiKind) (op : Instruction), op ∈ tcZeroValue k → op.hasSimpleFallthrough := by
      intro k op hMem
      rw [tcZeroValue_def] at hMem
      cases k <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      all_goals rcases hMem with rfl | rfl <;> trivial
    have hSimpleLocal : ∀ op ∈ localInitializations g, op.hasSimpleFallthrough := by
      intro op hMem
      unfold localInitializations at hMem
      obtain ⟨⟨v, k⟩, _, hIn⟩ := List.mem_flatMap.mp hMem
      dsimp only at hIn
      split at hIn
      · rcases List.mem_append.mp hIn with hZ | hSet
        · exact hSimpleZero k op hZ
        · rw [List.mem_singleton.mp hSet]; trivial
      · cases hIn
    unfold restartInstructions
    rw [hApp, hApp, hSimpleList _ r hSimpleParam]
    dsimp only
    rw [hSimpleList _ r hSimpleLocal]
    cases r <;> simp [Linker.flows, Linker.flowsOne]
  induction hSz : sizeOf body using Nat.strongRecOn generalizing r body labels wsOrig with
  | _ sz ih =>
  subst hSz
  cases body with
  | nil =>
    rw [renCode_nil, rewriteInstructions.eq_def, rewriteInstructions.eq_def]
    simp [Linker.flows]
  | cons i rest =>
    by_cases hP1 : ∃ c, i :: rest = [.call (.declaration c), .ret]
    · obtain ⟨c0, hC⟩ := hP1
      rw [hC] at inj ⊢
      rw [renCode_cons, renCode_cons, renCode_nil]
      dsimp only [renInstr, renTarget]
      rw [rewriteInstructions.eq_def, rewriteInstructions.eq_def]
      have hInj := inj c0 (by simp [callees])
      dsimp only [renFun]
      by_cases hY : (c0 == f.name) = true
      · have hY' : (ρ c0 == ρ f.name) = true := hInj.trans hY
        simp only [hY, hY', ↓reduceIte]
        exact ⟨by rw [flows_restart_fst, flows_restart_fst],
          by rw [hRestartFilter, hRestartFilter]⟩
      · have hN' : ¬ (ρ c0 == ρ f.name) = true := by rw [hInj]; exact hY
        simp only [hY, hN']
        simp [Linker.flows, Linker.flowsOne]
    · by_cases hP2 : ∃ c r1 r2, i :: rest = [.call (.declaration c), .localSet r1, .localGet r2, .ret]
      · obtain ⟨c0, r1, r2, hC⟩ := hP2
        rw [hC] at inj ⊢
        rw [renCode_cons, renCode_cons, renCode_cons, renCode_cons, renCode_nil]
        dsimp only [renInstr, renTarget]
        rw [rewriteInstructions.eq_def, rewriteInstructions.eq_def]
        have hInj := inj c0 (by simp [callees])
        have hSame : sameFVar (binaryLocalName r1) (binaryLocalName r2) = sameFVar r1 r2 :=
          binaryLocalName_name_beq r1 r2
        dsimp only [renFun]
        by_cases hY : ((c0 == f.name && sameFVar r1 r2) && (f.results.size == 1)) = true
        · have hY' : ((ρ c0 == ρ f.name && sameFVar (binaryLocalName r1) (binaryLocalName r2)) &&
              (f.results.size == 1)) = true := by
            rw [hInj, hSame]; exact hY
          simp only [hY, hY', ↓reduceIte]
          exact ⟨by rw [flows_restart_fst, flows_restart_fst],
            by rw [hRestartFilter, hRestartFilter]⟩
        · have hN' : ¬ ((ρ c0 == ρ f.name && sameFVar (binaryLocalName r1) (binaryLocalName r2)) &&
              (f.results.size == 1)) = true := by
            rw [hInj, hSame]; exact hY
          simp only [hY, hN']
          simp [Linker.flows, Linker.flowsOne]
      · have hNot1 : ∀ c, i :: rest ≠ [.call (.declaration c), .ret] := fun c h => hP1 ⟨c, h⟩
        have hNot2 : ∀ c r1 r2, i :: rest ≠ [.call (.declaration c), .localSet r1, .localGet r2, .ret] :=
          fun c r1 r2 h => hP2 ⟨c, r1, r2, h⟩
        have hNotRen1 : ∀ c, renInstr ρ i :: renCode ρ rest ≠ [.call (.declaration c), .ret] := by
          intro c h; rw [← renCode_cons] at h
          obtain ⟨c0, h0, _⟩ := renCode_eq_pair_call_ret h; exact hNot1 c0 h0
        have hNotRen2 : ∀ c r1 r2, renInstr ρ i :: renCode ρ rest ≠
            [.call (.declaration c), .localSet r1, .localGet r2, .ret] := by
          intro c r1 r2 h; rw [← renCode_cons] at h
          obtain ⟨c0, v1, v2, h0, _⟩ := renCode_eq_quad_call_ret h; exact hNot2 c0 v1 v2 h0
        rw [renCode_cons,
            rewriteInstructions_cons_other _ _ _ _ _ hNotRen1 hNotRen2,
            rewriteInstructions_cons_other _ _ _ _ _ hNot1 hNot2]
        obtain ⟨wI, wsR, _, hOrigI, hOrigR⟩ := DecrementPass.adapt_cons hOrig
        have hSub := callees_cons_sub i rest
        have hFB1R : ∀ l ∈ boundLabels rest, l.name ≠ lbl₁.name := by
          intro l hl; cases i <;> exact hFB1 l (by simp [boundLabels, hl])
        have hFB2R : ∀ l ∈ boundLabels rest, l.name ≠ lbl₂.name := by
          intro l hl; cases i <;> exact hFB2 l (by simp [boundLabels, hl])
        have hHead :
            let a := Linker.flowsOne r (rewriteInstruction (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁) (renInstr ρ i)).1
            let b := Linker.flowsOne r (rewriteInstruction f lbl₂ (restartInstructions f lbl₂) i).1
            a.1 = b.1 ∧ a.2.filter (· != lbl₁.name) = b.2.filter (· != lbl₂.name) := by
          cases i with
          | block l b =>
            obtain ⟨qb, hB, _⟩ := DecrementPass.adapt_block hOrigI
            have hL1 : l.name ≠ lbl₁.name := hFB1 l (by simp [boundLabels])
            have hL2 : l.name ≠ lbl₂.name := hFB2 l (by simp [boundLabels])
            have hRec := ih (sizeOf b) (by simp +arith) r b
              (fun n hn => inj n (hSub.2.1 l b rfl _ hn))
              (fun x hx => hFB1 x (by simp [boundLabels, hx]))
              (fun x hx => hFB2 x (by simp [boundLabels, hx]))
              (some l :: labels)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC; exact hL1
                · exact hFresh₁ c hM)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC; exact hL2
                · exact hFresh₂ c hM) hB rfl
            simp only [renInstr, rewriteInstruction.eq_def, Linker.flowsOne]
            have hContains : ∀ (xs : List Name) (lbl : FVarId), l.name ≠ lbl.name →
                xs.contains l.name = (xs.filter (· != lbl.name)).contains l.name := by
              intro xs lbl hNe
              rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_filter]
              exact ⟨fun hm => ⟨hm, bne_iff_ne.mpr hNe⟩, fun hm => hm.1⟩
            have hFiltComm : ∀ (xs : List Name) (a b : Name),
                (xs.filter (· != a)).filter (· != b) = (xs.filter (· != b)).filter (· != a) := by
              intro xs a b; simp only [List.filter_filter, Bool.and_comm]
            constructor
            · rw [hRec.1, hContains _ lbl₁ hL1, hRec.2, ← hContains _ lbl₂ hL2]
            · rw [hFiltComm _ l.name lbl₁.name, hFiltComm _ l.name lbl₂.name, hRec.2]
          | loop l b =>
            obtain ⟨qb, hB, _⟩ := DecrementPass.adapt_loop hOrigI
            have hL1 : l.name ≠ lbl₁.name := hFB1 l (by simp [boundLabels])
            have hL2 : l.name ≠ lbl₂.name := hFB2 l (by simp [boundLabels])
            have hRec := ih (sizeOf b) (by simp +arith) r b
              (fun n hn => inj n (hSub.2.2.1 l b rfl _ hn))
              (fun x hx => hFB1 x (by simp [boundLabels, hx]))
              (fun x hx => hFB2 x (by simp [boundLabels, hx]))
              (some l :: labels)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC; exact hL1
                · exact hFresh₁ c hM)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC; exact hL2
                · exact hFresh₂ c hM) hB rfl
            simp only [renInstr, rewriteInstruction.eq_def, Linker.flowsOne]
            have hFiltComm : ∀ (xs : List Name) (a b : Name),
                (xs.filter (· != a)).filter (· != b) = (xs.filter (· != b)).filter (· != a) := by
              intro xs a b; simp only [List.filter_filter, Bool.and_comm]
            exact ⟨by rw [hRec.1], by rw [hFiltComm _ l.name lbl₁.name, hFiltComm _ l.name lbl₂.name, hRec.2]⟩
          | ifElse a b =>
            obtain ⟨qa, qb, hA, hB, _⟩ := DecrementPass.adapt_if hOrigI
            have hRecA := ih (sizeOf a) (by simp +arith) r a
              (fun n hn => inj n ((hSub.2.2.2 a b rfl).1 _ hn))
              (fun x hx => hFB1 x (by simp [boundLabels, hx]))
              (fun x hx => hFB2 x (by simp [boundLabels, hx]))
              (none :: labels)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC
                · exact hFresh₁ c hM)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC
                · exact hFresh₂ c hM) hA rfl
            have hRecB := ih (sizeOf b) (by simp +arith) r b
              (fun n hn => inj n ((hSub.2.2.2 a b rfl).2 _ hn))
              (fun x hx => hFB1 x (by simp [boundLabels, hx]))
              (fun x hx => hFB2 x (by simp [boundLabels, hx]))
              (none :: labels)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC
                · exact hFresh₁ c hM)
              (fun c hc => by
                rcases List.mem_cons.mp hc with hC | hM
                · cases hC
                · exact hFresh₂ c hM) hB rfl
            simp only [renInstr, rewriteInstruction.eq_def, Linker.flowsOne]
            exact ⟨by rw [hRecA.1, hRecB.1], by simp only [List.filter_append, hRecA.2, hRecB.2]⟩
          | br l =>
            obtain ⟨d, hFind, _⟩ := DecrementPass.adapt_br hOrigI
            obtain ⟨c, hMemC, hEqC⟩ := findLabel?_mem_labels hFind
            have hNe1 : l.name ≠ lbl₁.name := hEqC ▸ hFresh₁ c hMemC
            have hNe2 : l.name ≠ lbl₂.name := hEqC ▸ hFresh₂ c hMemC
            cases r <;> simp [renInstr, rewriteInstruction.eq_def, Linker.flowsOne,
              bne_iff_ne.mpr hNe1, bne_iff_ne.mpr hNe2]
          | call t => cases t <;> simp [renInstr, rewriteInstruction.eq_def, Linker.flowsOne]
          | _ => simp [renInstr, rewriteInstruction.eq_def, Linker.flowsOne]
        simp only [Linker.flows]
        have hRecRest := ih (sizeOf rest) (by simp +arith)
          (Linker.flowsOne r (rewriteInstruction f lbl₂ (restartInstructions f lbl₂) i).1).1
          rest (fun n hn => inj n (hSub.1 _ hn)) hFB1R hFB2R labels hFresh₁ hFresh₂ hOrigR rfl
        rw [hHead.1]
        exact ⟨hRecRest.1, by simp only [List.filter_append, hHead.2, hRecRest.2]⟩

/-! ## Section 3: `DecrementPass` lifted to arbitrary `Hosting` (`.lists CallGuard.strict`) -/

private theorem allocStep_clears {op : MemoryState → Except ConcreteError (MemoryState × Word32)} :
    ∀ {before : Wasm.Store Host} {values : List Wasm.Value} {after : Wasm.Store Host},
      allocStep op (clearFailure before) = .Return values after →
      after.host.failure? = none ∧ after.host.externals = before.host.externals := by
  intro before values after h
  unfold allocStep at h
  split at h
  · simp only [setHeap, replaceHeap, clearFailure] at h
    cases h
    exact ⟨rfl, rfl⟩
  · simp [FirTalos.Concrete.trap] at h

private theorem releaseStep_clears
    {op : MemoryState × ReleasedBlockIndex → Except ConcreteError (MemoryState × ReleasedBlockIndex)} :
    ∀ {before : Wasm.Store Host} {values : List Wasm.Value} {after : Wasm.Store Host},
      releaseStep op (clearFailure before) = .Return values after →
      after.host.failure? = none ∧ after.host.externals = before.host.externals := by
  intro before values after h
  unfold releaseStep at h
  split at h
  · simp only [setHeap, replaceHeap, clearFailure] at h
    cases h
    exact ⟨rfl, rfl⟩
  · simp [FirTalos.Concrete.trap] at h

private theorem reuseStep_clears {op : RuntimeOp}
    {invoke : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    (hStep : reuseStep? op = some invoke) :
    ∀ {before : Wasm.Store Host} {args values : List Wasm.Value} {after : Wasm.Store Host},
      invoke before args = .Return values after →
      after.host.failure? = none ∧ after.host.externals = before.host.externals := by
  cases op with
  | literal lit res =>
    cases lit with
    | nat v =>
      have hEq : naturalLiteralReuse v = invoke := by simpa [reuseStep?] using hStep
      subst invoke
      intro before args values after h
      cases args with
      | nil => exact allocStep_clears (by simpa [naturalLiteralReuse] using h)
      | cons _ _ => simp [naturalLiteralReuse, FirTalos.Concrete.trap] at h
    | str s =>
      have hEq : stringLiteralReuse s = invoke := by simpa [reuseStep?] using hStep
      subst invoke
      intro before args values after h
      cases args with
      | nil => exact allocStep_clears (by simpa [stringLiteralReuse] using h)
      | cons _ _ => simp [stringLiteralReuse, FirTalos.Concrete.trap] at h
    | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ => simp [reuseStep?] at hStep
  | allocCtor info fields res =>
    have hEq : allocCtorReuse info fields = invoke := by simpa [reuseStep?] using hStep
    subst invoke
    intro before args values after h
    unfold allocCtorReuse at h; dsimp only at h
    split at h
    · split at h
      · exact allocStep_clears h
      · simp [FirTalos.Concrete.trap] at h
    · simp [FirTalos.Concrete.trap] at h
  | partialApply fn arity fixed fields res =>
    have hEq : partialApplyReuse fn arity fixed fields = invoke := by simpa [reuseStep?] using hStep
    subst invoke
    intro before args values after h
    unfold partialApplyReuse at h; dsimp only at h
    split at h
    · split at h
      · exact allocStep_clears h
      · simp [FirTalos.Concrete.trap] at h
    · simp [FirTalos.Concrete.trap] at h
  | box scalar res =>
    change Option.map boxReuse _ = some invoke at hStep
    obtain ⟨boxed, _, rfl⟩ := Option.map_eq_some_iff.mp hStep
    intro before args values after h
    unfold boxReuse at h; dsimp only at h
    cases args with
    | nil => simp [FirTalos.Concrete.trap] at h
    | cons p rest =>
      cases rest with
      | cons _ _ => simp [FirTalos.Concrete.trap] at h
      | nil =>
        cases hDec : decodeBoxedScalar boxed p with
        | error _ => simp [hDec, FirTalos.Concrete.trap] at h
        | ok scalar =>
          simp only [hDec] at h
          exact allocStep_clears h
  | dec amount check _ =>
    have hEq : decrementReuse amount check = invoke := by simpa [reuseStep?] using hStep
    subst invoke
    intro before args values after h
    unfold decrementReuse at h; dsimp only at h
    cases args with
    | nil => simp [FirTalos.Concrete.trap] at h
    | cons a rest =>
      cases rest with
      | cons _ _ => simp [FirTalos.Concrete.trap] at h
      | nil =>
        cases a with
        | i32 w => exact releaseStep_clears h
        | _ => simp [FirTalos.Concrete.trap] at h
  | delete =>
    have hEq : deleteReuse = invoke := by simpa [reuseStep?] using hStep
    subst invoke
    intro before args values after h
    unfold deleteReuse at h; dsimp only at h
    cases args with
    | nil => simp [FirTalos.Concrete.trap] at h
    | cons a rest =>
      cases rest with
      | cons _ _ => simp [FirTalos.Concrete.trap] at h
      | nil =>
        cases a with
        | i32 w => exact releaseStep_clears h
        | _ => simp [FirTalos.Concrete.trap] at h
  | closureMatches =>
    cases hStep
    exact fun h => ⟨(closureMatchesReuse_return h).marker, (closureMatchesReuse_return h).externals⟩
  | closureProj =>
    cases hStep
    exact fun h => ⟨(closureProjReuse_return h).marker, (closureProjReuse_return h).externals⟩
  | _ => simp [reuseStep?] at hStep

/-- Generalization of `DecrementPass.runtime_clears` to arbitrary `Hosting`. -/
theorem runtime_clears_in {reuse : Hosting} {op : RuntimeOp} {h : Wasm.HostFn Host}
    (selected : FirTalos.Concrete.hostFnIn? reuse op = some h) : Clears h := by
  cases reuse with
  | frontier => exact DecrementPass.runtime_clears (by simpa [hostFnIn?] using selected)
  | lists guard =>
    obtain ⟨raw, hRaw, rfl⟩ := Option.map_eq_some_iff.mp selected
    intro before args values after hRet
    have hRawRet := (Hosting.wrap_returns hRet).2
    cases hStep : reuseStep? op with
    | none =>
      have hBase : hostFn? op = some raw := by simpa [reusingFn?, hStep] using hRaw
      exact DecrementPass.runtime_clears hBase hRawRet
    | some invoke =>
      have hSel : (hostFn? op).map (fun f => { f with invoke := invoke }) = some raw := by
        simpa [reusingFn?, hStep] using hRaw
      obtain ⟨base, _, rfl⟩ := Option.map_eq_some_iff.mp hSel
      exact reuseStep_clears hStep hRawRet

/-- Generalization of `DecrementPass.resolved_clears` to arbitrary `Hosting`. -/
theorem resolved_clears_in {reuse : Hosting} {m : Linker.Mod} {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : resolveHostsIn reuse m = .ok hosts) {k : Nat} {i : Fir.Wasm.Import} {h : Wasm.HostFn Host}
    (at_ : m.imports[k]? = some i) (found : hosts.env.funcs[k]? = some h) : Clears h := by
  cases key : i.key with
  | runtime op =>
    obtain ⟨x, a, b, _⟩ := resolveHostsIn_runtime_at resolved at_ key
    rw [DecrementPass.host_at a] at found
    cases found
    exact runtime_clears_in b
  | external name =>
    obtain ⟨types, kind, x, _, _, _, a, b⟩ := resolveHostsIn_external_at resolved at_ key
    rw [DecrementPass.host_at a] at found
    cases found
    rw [b]
    cases kind with
    | none => exact DecrementPass.externalVoidFn_clears _
    | some kind => exact DecrementPass.externalFn_clears _ kind

/-- Generalization of `DecrementPass.step_marker` to arbitrary `Hosting`. -/
theorem step_marker_in {R : Type} {reuse : Hosting} {m : Linker.Mod} {spell : Name → String}
    {pre : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {trace : Wasm.Store Host → Array ConcreteExternalEvent}
    {terminal : Wasm.Store Host → List Wasm.Value → Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classify : Nat → Wasm.Store Host → Behavior ConcreteExternalEvent R ExhaustionWitness}
    (adapted : FirTalos.adapt m spell = .ok pre)
    (resolved : resolveHostsIn reuse m = .ok hosts) {t : Nat} {a b : StructuredWasmState Host}
    (step : targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule hosts.env t a = .inr b)
    (empty : a.store.host.failure? = none) :
    b.store.host.failure? = none ∧ b.store.host.externals = a.store.host.externals := by
  obtain ⟨st, control, fr⟩ := a
  dsimp only at empty
  cases control with
  | halted | returning =>
    cases fr <;> (try rename_i f _; cases f) <;>
      simp only [targetStepWithTerminal] at step <;> cases step <;> exact ⟨empty, rfl⟩
  | breaking l =>
    cases l <;> cases fr <;> (try rename_i f _; cases f) <;>
      simp only [targetStepWithTerminal] at step <;> cases step <;> exact ⟨empty, rfl⟩
  | running ls p =>
    cases p with
    | nil =>
      cases fr <;> (try rename_i f _; cases f) <;>
        simp only [targetStepWithTerminal] at step <;> cases step <;> exact ⟨empty, rfl⟩
    | cons i p =>
      by_cases flat : DecrementPass.Flat i
      · rw [DecrementPass.step_atomic flat] at step
        split at step
        · next yes =>
          cases e : Wasm.execOne 1 pre.wasmModule st ls i hosts.env <;> rw [e] at step <;>
            simp only [DecrementPass.settle] at step <;> cases step
          have same := execOne_hostedAtomic_preserves_host yes e
          dsimp only
          rw [same]
          exact ⟨empty, rfl⟩
        · cases step
      · cases i <;> try exact absurd trivial flat
        case call k =>
          cases imp : pre.wasmModule.imports[k]? with
          | none =>
            simp only [targetStepWithTerminal, imp] at step
            split at step <;> cases step
            exact ⟨empty, rfl⟩
          | some x =>
            rw [DecrementPass.step_import imp] at step
            cases host : hosts.env.funcs[k]? with
            | none =>
              obtain ⟨msg, e⟩ := DecrementPass.host_call_none (st := st) (ls := ls) imp host
              rw [e] at step
              cases step
            | some h =>
              rw [DecrementPass.host_call imp host] at step
              rw [DecrementPass.import_at adapted] at imp
              obtain ⟨i, at_, _⟩ := Option.map_eq_some_iff.mp imp
              cases r : h.invoke st (ls.values.take x.params.length).reverse <;> rw [r] at step <;>
                simp only [DecrementPass.settle] at step <;> cases step
              exact resolved_clears_in resolved at_ host r
        case ret => cases step; exact ⟨empty, rfl⟩
        case br => cases step; exact ⟨empty, rfl⟩
        case block ps rs =>
          cases ps <;> cases rs <;> cases step
          exact ⟨empty, rfl⟩
        case loop ps rs =>
          cases ps <;> cases rs <;> cases step
          exact ⟨empty, rfl⟩
        case iff ps rs =>
          cases ps <;> cases rs <;> simp only [targetStepWithTerminal] at step <;> (repeat' split at step) <;>
            cases step <;> exact ⟨empty, rfl⟩

/-- Generalization of `DecrementPass.marker_empty` to arbitrary `Hosting`. -/
theorem marker_empty_in {R : Type} {reuse : Hosting} {m : Linker.Mod} {spell : Name → String}
    {pre : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {trace : Wasm.Store Host → Array ConcreteExternalEvent}
    {terminal : Wasm.Store Host → List Wasm.Value → Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classify : Nat → Wasm.Store Host → Behavior ConcreteExternalEvent R ExhaustionWitness}
    (adapted : FirTalos.adapt m spell = .ok pre)
    (resolved : resolveHostsIn reuse m = .ok hosts) {start : StructuredWasmState Host}
    (empty : start.store.host.failure? = none) (t : Nat) :
    ∀ {a}, atTime (targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule hosts.env) start t =
      .inr a → a.store.host.failure? = none ∧ a.store.host.externals = start.store.host.externals := by
  induction t with
  | zero => intro a h; cases h; exact ⟨empty, rfl⟩
  | succ t ih =>
    intro a h
    rw [atTime_succ] at h
    split at h
    · cases h
    · next s before =>
      obtain ⟨a1, b1⟩ := ih before
      obtain ⟨c1, d1⟩ := step_marker_in adapted resolved h a1
      exact ⟨c1, d1.trans b1⟩

theorem runtime_host_in {reuse : Hosting} {m : Linker.Mod} {spell : Name → String}
    {pre : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : FirTalos.adapt m spell = .ok pre) (resolved : resolveHostsIn reuse m = .ok hosts)
    {op : RuntimeOp} {k : Nat} (index : callIndex? m (.runtime op) = some k) :
    ∃ imp h, pre.wasmModule.imports[k]? = some imp ∧ hosts.env.funcs[k]? = some h ∧
      FirTalos.Concrete.hostFnIn? reuse op = some h ∧
      imp.params.length = op.signature.params.size ∧ imp.results.length = op.signature.results.size := by
  simp only [callIndex?, findImportTarget?, DecrementPass.array_index] at index
  obtain ⟨i, at_, key, _⟩ := DecrementPass.first_index index
  have hKey : i.key = .runtime op := by
    cases e : i.key <;> simp [Import.operation?, e] at key
    rw [key]
  rw [Array.getElem?_toList] at at_
  obtain ⟨h, found, fn, sig⟩ := resolveHostsIn_runtime_at resolved at_ hKey
  exact ⟨importDecl i, h.function, by rw [DecrementPass.import_at adapted, at_]; rfl,
    DecrementPass.host_at found, fn, by simp [importDecl, sig], by simp [importDecl, sig]⟩

theorem external_host_in {reuse : Hosting} {m m' : Linker.Mod}
    {hosts hosts' : FirTalos.Concrete.ResolvedHosts}
    (resolved : resolveHostsIn reuse m = .ok hosts)
    (resolved' : resolveHostsIn reuse m' = .ok hosts') {i : Fir.Wasm.Import} {name : Name} {k k' : Nat}
    (key : i.key = .external name) (at_ : m.imports[k]? = some i) (at' : m'.imports[k']? = some i) :
    hosts'.env.funcs[k']? = hosts.env.funcs[k]? := by
  obtain ⟨types, kind, h, a1, a2, _, a3, a4⟩ := resolveHostsIn_external_at resolved at_ key
  obtain ⟨types', kind', h', b1, b2, _, b3, b4⟩ := resolveHostsIn_external_at resolved' at' key
  rw [DecrementPass.host_at a3, DecrementPass.host_at b3, a4, b4]
  rw [a1] at b1
  cases b1
  rw [a2] at b2
  cases kind <;> cases kind' <;> simp at b2
  · rfl
  · subst b2; rfl

theorem callee_in {reuse : Hosting} {g : Function → Function} {m : Linker.Mod} {spell : Name → String}
    {pre post : AdaptedModule} {hosts hosts' : FirTalos.Concrete.ResolvedHosts}
    (names : ∀ f, (g f).name = f.name)
    (adapted : FirTalos.adapt m spell = .ok pre)
    (adapted' : FirTalos.adapt (DecrementPass.pass g m) spell = .ok post)
    (resolved : resolveHostsIn reuse m = .ok hosts)
    (resolved' : resolveHostsIn reuse (DecrementPass.pass g m) = .ok hosts')
    {target : CallTarget} {k k' : Nat} (index : callIndex? m target = some k)
    (index' : callIndex? (DecrementPass.pass g m) target = some k') :
    DecrementPass.Callee pre.wasmModule post.wasmModule hosts.env hosts'.env k k' := by
  cases target with
  | runtime op =>
    obtain ⟨imp, h, a1, a2, a3, a4, a5⟩ := runtime_host_in adapted resolved index
    obtain ⟨imp', h', b1, b2, b3, b4, b5⟩ := runtime_host_in adapted' resolved' index'
    rw [a3] at b3
    cases b3
    exact .host a1 b1 (by rw [a4, b4]) (by rw [a5, b5]) (by rw [a2, b2])
  | declaration name =>
    have same := DecrementPass.external_same (g := g) (m := m) (name := name)
    simp only [callIndex?, findImportTarget?, findFunctionTarget?,
      DecrementPass.array_index (Fir.Wasm.Module.imports _)] at index index'
    cases e : m.imports.toList.findIdx? fun i => i.declaration? == some name with
    | some j =>
      cases e' : (DecrementPass.pass g m).imports.toList.findIdx? fun i => i.declaration? == some name with
      | none =>
        obtain ⟨i, _, yes, found⟩ := DecrementPass.first_index e
        rw [found] at same
        rw [List.findIdx?_eq_none_iff] at e'
        have := List.mem_of_find?_eq_some same
        exact absurd yes (by simpa using e' i this)
      | some j' =>
        obtain ⟨i, at_, yes, found⟩ := DecrementPass.first_index e
        obtain ⟨i', at', _, found'⟩ := DecrementPass.first_index e'
        rw [found, found'] at same
        cases same
        rw [e] at index
        rw [e'] at index'
        cases index
        cases index'
        have key : i.key = .external name := by
          cases e : i.key <;> simp [Import.declaration?, e] at yes
          rw [yes]
        rw [Array.getElem?_toList] at at_ at'
        exact .host (by rw [DecrementPass.import_at adapted, at_]; rfl)
          (by rw [DecrementPass.import_at adapted', at']; rfl) rfl rfl
          (external_host_in resolved resolved' key at_ at')
    | none =>
      cases e' : (DecrementPass.pass g m).imports.toList.findIdx? fun i => i.declaration? == some name with
      | some j' =>
        obtain ⟨i, _, yes, found⟩ := DecrementPass.first_index e'
        rw [found] at same
        rw [List.findIdx?_eq_none_iff] at e
        have := List.mem_of_find?_eq_some same.symm
        exact absurd yes (by simpa using e i this)
      | none =>
        rw [e] at index
        rw [e', DecrementPass.names_same names] at index'
        cases found : m.functions.findIdx? (·.name == name) with
        | none => rw [found] at index; cases index
        | some j =>
          rw [found] at index index'
          cases index
          cases index'
          refine .func ?_ ?_ ?_
          · rw [DecrementPass.import_at adapted, Array.getElem?_eq_none (by dsimp only; omega)]; rfl
          · rw [DecrementPass.import_at adapted', Array.getElem?_eq_none (by dsimp only; omega)]; rfl
          · rw [DecrementPass.imports_length adapted, DecrementPass.imports_length adapted']; dsimp only; omega

/-- Generalization of `DecrementPass.adapted_linked` to arbitrary `Hosting`
(including `.lists CallGuard.strict`). -/
theorem adapted_linked_in {reuse : Hosting} {g : Function → Function} {m : Linker.Mod}
    {spell : Name → String} {pre post : AdaptedModule}
    {hosts hosts' : FirTalos.Concrete.ResolvedHosts}
    (refined : ∀ f, DecrementPass.Refined f (g f))
    (adapted : FirTalos.adapt m spell = .ok pre)
    (adapted' : FirTalos.adapt (DecrementPass.pass g m) spell = .ok post)
    (resolved : resolveHostsIn reuse m = .ok hosts)
    (resolved' : resolveHostsIn reuse (DecrementPass.pass g m) = .ok hosts') :
    DecrementPass.Linked (DecrementPass.rules m (DecrementPass.pass g m))
      (DecrementPass.source g m) hostedAtomic pre.wasmModule post.wasmModule
      hosts.env hosts'.env where
  same yes _ st ls := DecrementPass.hosted_same yes st ls
  get _ := rfl
  callee := fun ⟨_, index, index'⟩ =>
    callee_in (fun f => (refined f).name) adapted adapted' resolved resolved' index index'
  body := by
    intro j f₁ found
    obtain ⟨f, at_, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨w, a1, a2, a3⟩ := (DecrementPass.functions_at adapted).2 at_
    have at' : (DecrementPass.pass g m).functions[j]? =
        some (ResidentRelease.specializeCheckedDecrementFunction (g f)) := by
      rw [DecrementPass.pass_functions, Array.getElem?_map, at_]; rfl
    obtain ⟨w', b1, b2, b3⟩ := (DecrementPass.functions_at adapted').2 at'
    refine ⟨w, w', a1, b1, ?_, ?_, ?_, ?_⟩
    · rw [(function_preserves_signature a2).1, (function_preserves_signature b2).1]
      simp only [ResidentRelease.specializeCheckedDecrementFunction, (refined f).params]
    · rw [(function_preserves_signature a2).2.1, (function_preserves_signature b2).2.1]
      have hV := congrArg (List.map (FirTalos.valueType ∘ Prod.snd)) (refined f).locals
      simpa only [List.map_map, Function.comp_def, ResidentRelease.specializeCheckedDecrementFunction,
        FirTalos.abiKind] using hV
    · rw [(function_preserves_signature a2).2.2, (function_preserves_signature b2).2.2]
      simp only [ResidentRelease.specializeCheckedDecrementFunction, (refined f).results]
    · obtain ⟨body, a4, a5⟩ := function_preserves_body a2
      obtain ⟨body', b4, b5⟩ := function_preserves_body b2
      rw [a5, b5]
      refine DecrementPass.body_code (refined f).names (refined f).names ?_ a3 b3 a4 b4
      rw [← (refined f).body]
      exact DecrementPass.spec_function _
  missing := by
    intro j none_
    have none_ : m.functions[j]? = none := by simpa [DecrementPass.source] using none_
    have size := Array.getElem?_eq_none_iff.mp none_
    refine ⟨List.getElem?_eq_none (by rw [(DecrementPass.functions_at adapted).1]; exact size),
      List.getElem?_eq_none (by rw [(DecrementPass.functions_at adapted').1,
        DecrementPass.pass_functions, Array.size_map]; exact size)⟩
  drops := by
    rintro f i k ⟨_, a, o, index⟩
    obtain ⟨imp, _, a1, _, _, a2, a3⟩ := runtime_host_in adapted resolved index
    exact ⟨imp, a1, a2, a3⟩

/-- Generalization of `DecrementPass.pass_resolves` to arbitrary `Hosting`. -/
theorem pass_resolves_in {reuse : Hosting} {g : Function → Function} {m : Linker.Mod}
    {spell : Name → String} {pre post : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (bodies : ∀ f, (g f).body = f.body)
    (adapted : FirTalos.adapt m spell = .ok pre)
    (adapted' : FirTalos.adapt (DecrementPass.pass g m) spell = .ok post)
    (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts) :
    ∃ hosts', resolveHostsIn reuse (DecrementPass.pass g m) = .ok hosts' := by
  obtain ⟨hostsF, hF⟩ := DecrementPass.pass_resolves bodies adapted adapted' resolved
  exact FirTalos.Concrete.resolveHosts_reuse hF

/-- For any `Uncounted` word, `releaseOnce` leaves both the memory state and the
released-block list unchanged. -/
theorem uncounted_releaseOnce {heap : MemoryState} {blocks : ReleasedBlockIndex} {w : Word32}
    (h : DecrementPass.Uncounted heap w) (ds : ClosureDescriptorTable) :
    releaseOnce (heap, blocks) w true ds = .ok (heap, blocks) := by
  have hOnce := DecrementPass.Uncounted.once h ds
  unfold decrementReferenceOnce at hOnce
  unfold releaseOnce
  rw [releaseFuel]
  dsimp only
  obtain hImm | hSent | ⟨hHeap, hdr, hRead, hTag⟩ := h
  · simp [hImm, hOnce, Except.map]
  · simp [hSent, hOnce, Except.map]
  · simp [hHeap, hRead, hTag, hOnce, Except.map]

theorem uncounted_releaseMany {heap : MemoryState} {blocks : ReleasedBlockIndex} {w : Word32}
    (h : DecrementPass.Uncounted heap w) (amount : Nat) (ds : ClosureDescriptorTable) :
    releaseMany (heap, blocks) w amount true ds = .ok (heap, blocks) := by
  unfold releaseMany
  induction amount with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldlM_cons, uncounted_releaseOnce h ds]
    exact ih

/-- On an `Uncounted` word and clean failure marker, `decrementReuse` returns
`[]` and leaves the entire store (including released blocks) unchanged. -/
theorem uncounted_call_reuse {st : Wasm.Store Host} {w : UInt32}
    (empty : st.host.failure? = none)
    (h : DecrementPass.Uncounted st.host.runtime.heap (Word32.ofUInt32 w)) (amount : Nat) :
    decrementReuse amount true st [.i32 w] = .Return [] st := by
  have hClear : clearFailure st = st := by
    obtain ⟨⟩ := st
    simp only [clearFailure]
    congr 1
    rw [← empty]
  have hSet : setHeap st st.host.runtime.heap st.host.runtime.heap.released = st := by
    rw [setHeap, replaceHeap, hClear]
  simp only [decrementReuse, releaseStep, hClear, uncounted_releaseMany h amount, hSet]

private theorem atTime_inl_mono {σ E R : Type}
    {step : Nat → StructuredWasmState σ → Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {start : StructuredWasmState σ} {b : Behavior E R ExhaustionWitness} {n : Nat}
    (h : atTime step start n = .inl b) (k : Nat) :
    atTime step start (n + k) = .inl b := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc, atTime_succ, ih]

private theorem traceRuns_eq_of_atTime_inl {σ E R : Type}
    {step : Nat → StructuredWasmState σ → Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {tr : StructuredWasmState σ → Array E} {w : StructuredWasmState σ → Nat}
    {start : StructuredWasmState σ} {c b : Behavior E R ExhaustionWitness} {m : Nat}
    (run : TraceRuns step tr w start c) (hit : atTime step start m = .inl b) :
    c = b := by
  cases run with
  | @finite n _ hN =>
    by_cases hLe : n ≤ m
    · have h1 := atTime_inl_mono hN (m - n)
      rw [Nat.add_sub_cancel' hLe, hit] at h1
      exact (Sum.inl.inj h1).symm
    · have h1 := atTime_inl_mono hit (n - m)
      rw [Nat.add_sub_cancel' (by omega), hN] at h1
      exact Sum.inl.inj h1
  | @infinite states _ path _ =>
    have hR := path.atTime_eq m
    rw [hit] at hR
    cases hR

/-- Along ANY safe hosted run under `.lists CallGuard.strict` and an
`UnsafeTrapFallback`, the strict guard cannot refuse a reached drop site
(refusal would produce a non-OOM `"unjustified call"` trap handled by
`fallback`, contradicting `c.isSafe`). Hence `TaggedKinds` alone discharges
`DropsHold` for `decrementReuse` under `CallGuard.strict.wrap`. -/
theorem tagged_drops_of_safe_strict {g : Function → Function} {m : Linker.Mod} {spell : Name → String}
    {pre : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {start : StructuredWasmState Host} {f₀ : Function} {c : HostedOutcome}
    (adapted : FirTalos.adapt m spell = .ok pre)
    (resolved : resolveHostsIn (.lists CallGuard.strict) m = .ok hosts)
    (empty : start.store.host.failure? = none)
    (bad : UnsafeTrapFallback fallback)
    (run : TraceRuns (returnMachine cache fallback pre.wasmModule hosts.env)
      hostedTrace hostedWorld start c)
    (safe : c.isSafe)
    (kinds : TaggedKinds g m pre.wasmModule
      (returnMachine cache fallback pre.wasmModule hosts.env) start f₀) :
    DropsHold (DecrementPass.rules m (DecrementPass.pass g m)) (DecrementPass.source g m)
      pre.wasmModule hosts.env
      (returnMachine cache fallback pre.wasmModule hosts.env) start f₀ := by
  intro t s f fs ls i k p now active at_ ⟨kind, a, o, index⟩
  obtain ⟨w, local_, free⟩ := kinds now active at_ kind ⟨a, o, index⟩
  obtain ⟨imp, h, hImpAt, hHostAt, hSel, hP, hR⟩ := runtime_host_in adapted resolved index
  have hOp : FirTalos.Concrete.hostFnIn? (.lists CallGuard.strict) (.dec a true o) =
      some (CallGuard.strict.wrap (.dec a true o)
        { decrementFn a true o with invoke := decrementReuse a true }) := by
    simp [hostFnIn?, reusingFn?, reuseStep?, hostFn?]
  rw [hOp] at hSel
  cases hSel
  refine ⟨w, _, local_, hHostAt, ?_⟩
  have hClearS : s.store.host.failure? = none :=
    (marker_empty_in adapted resolved empty t now).1
  unfold CallGuard.wrap
  dsimp only
  cases hTest : CallGuard.strict.test (.dec a true o) s.store [.i32 w] with
  | true =>
    exact uncounted_call_reuse hClearS free a
  | false =>
    -- If the strict guard refused this reached call, `returnMachine` would take a
    -- non-OOM `"unjustified call"` trap at step `t + 1`, contradicting `c.isSafe`!
    have hStep1 : returnMachine cache fallback pre.wasmModule hosts.env t s =
        .inr ⟨s.store, .running { ls with values := .i32 w :: ls.values } (.call k :: p), s.frames⟩ := by
      cases s with
      | mk st ctrl fr =>
        dsimp only at at_
        subst at_
        unfold returnMachine
        rw [DecrementPass.step_atomic (by trivial)]
        simp only [hostedAtomic, ↓reduceIte, Wasm.execOne.eq_def, local_, DecrementPass.settle]
    have hAt1 : atTime (returnMachine cache fallback pre.wasmModule hosts.env) start (t + 1) =
        .inr ⟨s.store, .running { ls with values := .i32 w :: ls.values } (.call k :: p), s.frames⟩ := by
      rw [atTime_succ, now]
      exact hStep1
    let badFail : HostFailure := .runtime (ConcreteError.source (.malformed "unjustified call")).toTrap
    let stBad : Wasm.Store Host := { s.store with host := { s.store.host with failure? := some badFail } }
    have hInvTrap :
        (CallGuard.strict.wrap (.dec a true o)
          { decrementFn a true o with invoke := decrementReuse a true }).invoke s.store [.i32 w] =
        FirTalos.Concrete.trap s.store badFail := by
      simp [CallGuard.wrap, hTest, badFail]
    have hP1 : imp.params.length = 1 := by simpa [RuntimeOp.signature] using hP
    have hStep2 : returnMachine cache fallback pre.wasmModule hosts.env (t + 1)
        ⟨s.store, .running { ls with values := .i32 w :: ls.values } (.call k :: p), s.frames⟩ =
        .inl (classifyHeapTrap (viewEvents id) fallback (t + 1) stBad) := by
      unfold returnMachine
      rw [DecrementPass.step_import hImpAt, DecrementPass.host_call hImpAt hHostAt, hP1]
      simp only [List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, hInvTrap, FirTalos.Concrete.trap, DecrementPass.settle, stBad]
    have hFailNotOom :
        classifyHeapTrap (viewEvents id) fallback (t + 1) stBad = fallback (t + 1) stBad := by
      simp [classifyHeapTrap, stBad, badFail, ConcreteError.toTrap]
    have hAt2 : atTime (returnMachine cache fallback pre.wasmModule hosts.env) start (t + 2) =
        .inl (fallback (t + 1) stBad) := by
      rw [show t + 2 = (t + 1) + 1 by omega, atTime_succ, hAt1]
      exact hStep2.trans (congrArg Sum.inl hFailNotOom)
    have hEqC := traceRuns_eq_of_atTime_inl run hAt2
    rw [hEqC] at safe
    exact False.elim (bad _ _ safe)

/-- Transfer safety and `Behavior.Refines` backwards across a `BehaviorMatch`
produced by `DecrementPass.sim_runs` or `TailCallRefinement.tailCall_traceRuns_match`. -/
theorem behaviorMatch_safe_and_refines
    {fallback : Nat → Wasm.Store Host → HostedOutcome}
    (bad : UnsafeTrapFallback fallback)
    {c₁ c₀ : HostedOutcome}
    (hMatch : BehaviorMatch (classifyHeapTrap (viewEvents id) fallback) c₁ c₀)
    (safe₀ : c₀.isSafe) :
    c₁.isSafe ∧
    ∀ {R X : Type} {res : R → RawTargetResult → Prop}
      {observe : ConcreteExternalEvent → Option Observed} {world : Nat}
      {cut : Array Observed → Nat → X → Prop} {out : Behavior Observed R X},
      Behavior.Refines Eq res cut out (projectOutcome observe world c₁) →
      Behavior.Refines Eq res cut out (projectOutcome observe world c₀) := by
  rcases hMatch with rfl | ⟨n₁, n₀, st, rfl, rfl⟩
  · exact ⟨safe₀, fun h => h⟩
  · rcases classifyHeapTrap_cases (viewEvents id) fallback st with hFall | ⟨w, hLim⟩
    · rw [hFall] at safe₀
      exact False.elim (bad _ _ safe₀)
    · rw [hLim n₁, hLim n₀]
      refine ⟨trivial, fun {R X res observe world cut out} hRef => ?_⟩
      cases out <;> exact hRef

/-- Transfer a safe hosted run across `DecrementPass.pass g` under
`.lists CallGuard.strict`! -/
theorem decrementPass_traceRuns_strict
    {g : Function → Function} {m : Linker.Mod} {spell : Name → String}
    {pre post : AdaptedModule} {hosts hosts' : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {j : Nat} {f : Function} {w w' : Wasm.Function}
    {store : Wasm.Store Host} {init : TargetInit} {c : HostedOutcome}
    (refined : ∀ fn, DecrementPass.Refined fn (g fn))
    (adapted : FirTalos.adapt m spell = .ok pre)
    (adapted' : FirTalos.adapt (DecrementPass.pass g m) spell = .ok post)
    (resolved : resolveHostsIn (.lists CallGuard.strict) m = .ok hosts)
    (resolved' : resolveHostsIn (.lists CallGuard.strict) (DecrementPass.pass g m) = .ok hosts')
    (empty : store.host.failure? = none)
    (bad : UnsafeTrapFallback fallback)
    (hFnAt : m.functions[j]? = some f)
    (hWAt : pre.wasmModule.funcs[j]? = some w)
    (hW'At : post.wasmModule.funcs[j]? = some w')
    (run : TraceRuns (returnMachine cache fallback pre.wasmModule hosts.env)
      hostedTrace hostedWorld (entryFrame store w init) c)
    (safe : c.isSafe)
    (kinds : TaggedKinds g m pre.wasmModule
      (returnMachine cache fallback pre.wasmModule hosts.env) (entryFrame store w init) (g f)) :
    ∃ c',
      TraceRuns (returnMachine cache fallback post.wasmModule hosts'.env)
        hostedTrace hostedWorld (entryFrame store w' init) c' ∧
      BehaviorMatch (classifyHeapTrap (viewEvents id) fallback) c' c ∧
      c'.isSafe := by
  have L := adapted_linked_in refined adapted adapted' resolved resolved'
  have hSrc : DecrementPass.source g m j = some (g f) := by
    simp [DecrementPass.source, hFnAt]
  obtain ⟨w0, w0', h0, h0', F⟩ := L.body hSrc
  rw [hWAt] at h0; cases h0
  rw [hW'At] at h0'; cases h0'
  have hDrops : DropsHold (DecrementPass.rules m (DecrementPass.pass g m)) (DecrementPass.source g m)
      pre.wasmModule hosts.env
      (returnMachine cache fallback pre.wasmModule hosts.env) (entryFrame store w init) (g f) :=
    tagged_drops_of_safe_strict adapted resolved empty bad run safe kinds
  have hLocals : entryLocals w' init = entryLocals w init := by
    simp only [entryLocals, Wasm.Function.toLocals, F.locals]
  obtain ⟨c', run', hMatch⟩ :=
    (DecrementPass.sim_runs L (fun st => st.host.runtime.world) F.body hDrops).2 c run
  refine ⟨c', ?_, hMatch, (behaviorMatch_safe_and_refines bad hMatch safe).1⟩
  rw [entryFrame, hLocals]
  exact run'

/-! ## Section 4: Optional second `TailCall` transfer under `.lists CallGuard.strict` -/

/-- Build `TailCall.eliminateDirectSelfCalls m true = .ok res` from `validateModule m = .ok ()`
via `TailCall.eliminateDirectSelfCalls_total`. -/
theorem eliminateDirectSelfCalls_of_valid {m : Linker.Mod} (valid : validateModule m = .ok ()) :
    ∃ res : TailCall.Result,
      TailCall.eliminateDirectSelfCalls m true = .ok res ∧
      res.module = { m with functions := m.functions.map fun f => (TailCall.rewriteFunction f).1 } ∧
      validateModule res.module = .ok () := by
  obtain ⟨res, hElimT, _, hValOut⟩ := TailCall.eliminateDirectSelfCalls_total m valid
  obtain ⟨_, _, hModEq⟩ := TailCallRefinement.eliminateDirectSelfCalls_module_eq hElimT
  exact ⟨res, hElimT, hModEq, hValOut⟩

/-- Transfer a safe hosted run across an optional second `TailCall.rewriteFunction`
pass under `.lists CallGuard.strict`. -/
theorem tailCall_traceRuns_strict
    {m : Linker.Mod} {spell : Name → String} {pre post : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {j : Nat} {f : Function} {w w' : Wasm.Function}
    {store : Wasm.Store Host} {init : TargetInit} {c : HostedOutcome}
    (adapted : FirTalos.adapt m spell = .ok pre)
    (adapted' : FirTalos.adapt { m with functions := m.functions.map fun fn => (TailCall.rewriteFunction fn).1 } spell = .ok post)
    (resolved : resolveHostsIn (.lists CallGuard.strict) m = .ok hosts)
    (bad : UnsafeTrapFallback fallback)
    (hFnAt : m.functions[j]? = some f)
    (hWAt : pre.wasmModule.funcs[j]? = some w)
    (hW'At : post.wasmModule.funcs[j]? = some w')
    (hArgsLen : init.args.size = f.params.size)
    (run : TraceRuns (returnMachine cache fallback pre.wasmModule hosts.env)
      hostedTrace hostedWorld (entryFrame store w init) c)
    (safe : c.isSafe) :
    ∃ c',
      TraceRuns (returnMachine cache fallback post.wasmModule hosts.env)
        hostedTrace hostedWorld (entryFrame store w' init) c' ∧
      BehaviorMatch (classifyHeapTrap (viewEvents id) fallback) c' c ∧
      c'.isSafe := by
  have hValid := DecrementPass.valid_of_adapt adapted
  obtain ⟨res, hElim, hModEq, _⟩ := eliminateDirectSelfCalls_of_valid hValid
  have adaptedRes : FirTalos.adapt res.module spell = .ok post := by
    rw [hModEq]; exact adapted'
  have hPreImports : pre.wasmModule.imports = m.imports.toList.map importDecl := by
    obtain ⟨_, _, hLay⟩ := adapt_preserves_module_layout adapted
    rw [hLay]
  have hArity : HostAritySound pre.wasmModule hosts.env :=
    TailCallRefinement.resolvedHosts_aritySound_of_imports hPreImports resolved
  have hArgListLen : (init.args.toList.map fun cv => physicalOfLane cv.toLaneValue).length = f.params.size := by
    simp [hArgsLen]
  obtain ⟨_, hBwd, _⟩ := TailCallRefinement.tailCall_traceRuns_match hElim adapted adaptedRes
    hFnAt hWAt hW'At hosts.env hArity hostedAtomic (hostedRestartAtomic m)
    (fun s => s.host.runtime.trace) (fun s => s.host.runtime.world)
    (readReturn cache) (classifyHeapTrap (viewEvents id) fallback)
    store (init.args.toList.map fun cv => physicalOfLane cv.toLaneValue) hArgListLen
  obtain ⟨c', run', hMatch⟩ := hBwd c run
  exact ⟨c', run', hMatch, (behaviorMatch_safe_and_refines bad hMatch safe).1⟩

/-! ## Section 5: Composed end-to-end bridge (`art.source → srcBase → src₁ → art.linked`) -/

/-- Generalization of `Linking.ResidentOperations` parameterized by the
post-front symbolic user module `before` (which may differ from
`prepare art.source` after `DecrementPass` and optional second self-tail
elimination). -/
def ResidentOperationsAt (before : Linker.Mod) (art : BinaryArtifact) (hosted : HostedArtifact)
    (code : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (tgt : TargetOracle) (init : TargetInit) : Prop :=
  let n := translated art.linked rows
  let m := hosted.adapted.wasmModule
  let T := Linker.table before art.linked code ρ
  let start := linkedReportFinish art.linked
  let R := fun g => HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
    (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt))
  ∀ g, Linker.HeapStart art.linked g →
    Reading (R g) HostedExhausted start g →
    Writing (R g) HostedExhausted start g →
    Allocating n (R g) (shows (observer n [] init)) (ReadableMarked n g) HostedExhausted start g →
    ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
      Operation m n hosts.env (R g) (shows (observer n [] init)) (ReadableMarked n g)
        HostedExhausted (T.shape j) l q

private theorem no_slots_of_empty {hosted : HostedArtifact}
    (hInit : hosted.symbolic.initializers = #[]) (hGlob : hosted.symbolic.globals = #[]) :
    (hosted.adapted.wasmModule.initialStore : Wasm.Store Host).globals.globals = [] := by
  obtain ⟨_, _, layout⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
  rw [layout]
  simp [Wasm.Module.initialStore, globalDecls, hGlob, Fir.Wasm.Module.cacheGlobalKinds, hInit]

private theorem requested_entry_at {program : ImpureProgram} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact} {before : Linker.Mod}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {code : Linker.Code} {ρ : Nat → Nat}
    {exp : Nat} {binaryAbi : HostedAbi} {srcIdx : Nat} {symFn : Function}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (member : entry ∈ entries)
    (beforeRows : Linker.Rows before hosted.adapted.wasmModule)
    (hBeforeAt : ∃ f, before.functions[srcIdx]? = some f ∧
      f.name = binaryName entry ∧ f.params.map Prod.snd = symFn.params.map Prod.snd ∧ f.results = symFn.results)
    (hHostedAt : ∃ f, hosted.symbolic.functions[srcIdx]? = some f ∧
      f.params = symFn.params ∧ f.results = symFn.results)
    (binary : typedExportLookup art.bytes (binaryName entry) = some (exp, binaryAbi)) :
    let m := hosted.adapted.wasmModule
    let k := m.imports.length + srcIdx
    let T := Linker.table before art.linked code ρ
    T.kept k ∧ T.func k = exp ∧
    m.imports[k]? = none ∧
    k - m.imports.length = srcIdx ∧
    ∃ f, m.funcs[srcIdx]? = some f ∧
      f.numParams = symFn.params.size ∧
      f.results.length = symFn.results.size := by
  intro m k T
  have exports := Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ compiled
  obtain ⟨i, g, atG, named, lookup⟩ := entry_resolves_in d exports.2.2.1 member
  cases Option.some.inj (binary.symm.trans lookup)
  obtain ⟨fB, atB, nameB, _, _⟩ := hBeforeAt
  obtain ⟨fH, atH, paramsH, resultsH⟩ := hHostedAt
  have hImpSize : m.imports.length = before.imports.size := by
    simp [m, beforeRows.imports]
  have hOff : k - before.imports.size = srcIdx := by
    dsimp only [k]; omega
  have hOffM : k - m.imports.length = srcIdx := by
    dsimp only [k]; omega
  have mem := Array.mem_of_getElem? atG
  have same := named.trans nameB.symm
  obtain ⟨fW, atRow, adapted⟩ := (Linker.rows hosted.adaptedFromSource).row _ _ atH
  obtain ⟨paramsW, _, resultsW⟩ := function_preserves_signature adapted
  refine ⟨⟨fB, hOff.symm ▸ atB, g, mem, same⟩, ?_, ?_, hOffM, fW, atRow, ?_, ?_⟩
  · obtain ⟨kIdx, find, atK, _⟩ := Linker.find_name d.valid mem
    have eq : kIdx = exp := by
      have hk := Array.getElem?_eq_some_iff.mp atK
      have hi := Array.getElem?_eq_some_iff.mp atG
      have nd := validateModule_functionsNodup d.valid
      apply (List.Nodup.getElem_inj_iff nd (i := kIdx) (j := exp)).mp
      all_goals simp [hk.1, hi.1, hk.2, hi.2]
    simp [T, Linker.table, hOff, atB, ← same, find, eq]
  · rw [List.getElem?_eq_none_iff]
    dsimp only [k]; omega
  · simp [Wasm.Function.numParams, paramsW, paramsH]
  · simp [resultsW, resultsH]

private theorem freshLoopLabel_ne_bound (f : Function) :
    ∀ l ∈ boundLabels f.body, l.name ≠ (freshLoopLabel f).name := by
  intro l hl hEq
  have hNot := freshLoopLabel_not_contains f
  simp only [containsLabel, List.any_eq_false] at hNot
  have := hNot l hl
  simp [sameFVar, hEq] at this

private theorem flows_append_fst (r : Bool) (p q : List Instruction) :
    (Linker.flows r (p ++ q)).1 = (Linker.flows (Linker.flows r p).1 q).1 := by
  induction p generalizing r with
  | nil => simp [Linker.flows]
  | cons i p ih =>
    simp only [List.cons_append, Linker.flows]
    exact ih _

/-- Post-front `Linker.Rows` for the rewritten user module `s₁` against the
adapted `Wasm.Module` of its original-name counterpart `src₁`.

Handles BOTH disjuncts of `RuntimeLayout.layout_of_runtime_front_shape`:
- when `rewritten = false`, `s₁ = renMod srcBase ρ` directly via `Renaming.function_ren`;
- when `rewritten = true`, `s₁ = rewriteModule (renMod srcBase ρ)` and
  `src₁ = rewriteModule srcBase` adapt to identical `Wasm.Function`s (modulo
  outer loop label name erasure). -/
theorem rows_postFront_of_src
    {srcBase : Linker.Mod} {ρ : Name → Name} {aBase a₁ : AdaptedModule}
    (rtBase : RuntimeOnly srcBase)
    (S : Separate srcBase ρ)
    (hAdaptBase : FirTalos.adapt srcBase Fir.Wasm.Symbol.spelling = .ok aBase)
    (rewritten : Bool)
    (hAdapt₁ : FirTalos.adapt
      (if rewritten then
        { srcBase with functions := srcBase.functions.map fun f => (TailCall.rewriteFunction f).1 }
       else srcBase)
      Fir.Wasm.Symbol.spelling = .ok a₁) :
    let base := renMod srcBase ρ
    let s₁ := if rewritten then
        { base with functions := base.functions.map fun f => (TailCall.rewriteFunction f).1 }
      else base
    Linker.Rows s₁ a₁.wasmModule := by
  intro base s₁
  have hValidBase := DecrementPass.valid_of_adapt hAdaptBase
  have hValidRen : validateModule base = .ok () := Renaming.valid_ren S hValidBase
  have hBaseImp : base.imports.toList.map importDecl = srcBase.imports.toList.map importDecl := by
    change (renMod srcBase ρ).imports.toList.map importDecl = _
    rw [renMod_eq]; dsimp only
    rw [Array.toList_map, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    have w := Renaming.renImport_wire ρ i
    simp [importDecl, w.2.1, w.2.2.2.1, w.2.2.2.2]
  cases rewritten with
  | false =>
    dsimp only [s₁] at *
    have hEqA : a₁ = aBase := Except.ok.inj (hAdapt₁.symm.trans hAdaptBase)
    subst hEqA
    have hRowsBase := Linker.rows hAdaptBase
    refine ⟨hValidRen, hRowsBase.imports.trans hBaseImp.symm, ?_, ?_⟩
    · intro i g atG
      have hG : (srcBase.functions.map (renFun ρ))[i]? = some g := by
        simpa [base, renMod_eq] using atG
      rw [Array.getElem?_map] at hG
      obtain ⟨f, atF, rfl⟩ := Option.map_eq_some_iff.mp hG
      obtain ⟨f', atW, okF⟩ := hRowsBase.row i f atF
      exact ⟨f', atW, Renaming.function_ren S.toApart hValidBase okF⟩
    · rw [hRowsBase.size]
      simp [base, renMod_eq]
  | true =>
    simp only [↓reduceIte] at hAdapt₁ ⊢
    let s₁' : Linker.Mod :=
      { base with functions := base.functions.map fun f => (TailCall.rewriteFunction f).1 }
    let src₁ : Linker.Mod :=
      { srcBase with functions := srcBase.functions.map fun f => (TailCall.rewriteFunction f).1 }
    change Linker.Rows s₁' a₁.wasmModule
    have hAdapt₁' : FirTalos.adapt src₁ Fir.Wasm.Symbol.spelling = .ok a₁ := hAdapt₁
    obtain ⟨resRen, _, hModRen, hValidS₁⟩ := eliminateDirectSelfCalls_of_valid hValidRen
    have hValidS₁' : validateModule s₁' = .ok () := by rwa [hModRen] at hValidS₁
    have hRowsSrc₁ := Linker.rows hAdapt₁'
    have hRowsBase := Linker.rows hAdaptBase
    have hValidSrc₁ : validateModule src₁ = .ok () := DecrementPass.valid_of_adapt hAdapt₁'
    have hCallEq : ∀ t k, callIndex? src₁ t = some k → callIndex? s₁' (renTarget ρ t) = some k := by
      intro t k hIdx
      change callIndex? { base with functions := base.functions.map fun f => (TailCall.rewriteFunction f).1 }
          (renTarget ρ t) = some k
      change callIndex? { srcBase with functions := srcBase.functions.map fun f => (TailCall.rewriteFunction f).1 } t = some k at hIdx
      rw [TailCallRefinement.callIndex_rewriteModule base]
      rw [TailCallRefinement.callIndex_rewriteModule srcBase] at hIdx
      exact Renaming.callIndex_ren S.toApart hIdx
    refine ⟨hValidS₁', hRowsSrc₁.imports.trans hBaseImp.symm, ?_, ?_⟩
    · intro i g atG
      have hG : ((srcBase.functions.map (renFun ρ)).map fun f => (TailCall.rewriteFunction f).1)[i]? = some g := by
        simpa [s₁', base, renMod_eq] using atG
      rw [Array.getElem?_map, Array.getElem?_map] at hG
      cases hAtF : srcBase.functions[i]? with
      | none => simp [hAtF] at hG
      | some f =>
        simp only [hAtF, Option.map_some, Option.some.injEq] at hG
        subst g
        have hAtSrc₁ : src₁.functions[i]? = some (TailCall.rewriteFunction f).1 := by
          simp [src₁, Array.getElem?_map, hAtF]
        obtain ⟨fW, atW, okSrc₁⟩ := hRowsSrc₁.row i _ hAtSrc₁
        obtain ⟨fBaseW, _, okBase⟩ := hRowsBase.row i f hAtF
        obtain ⟨wsOrig, hOrig, _⟩ := function_preserves_body okBase
        have hMemF : f ∈ srcBase.functions := Array.mem_of_getElem? hAtF
        have hInj := selfInj_of_valid_runtimeOnly rtBase S hValidBase hMemF
        have hHasEq := containsDirectSelfTailCall_ren f.body hInj
        refine ⟨fW, atW, ?_⟩
        cases hHas : containsDirectSelfTailCall f f.body with
        | false =>
          have hUnch1 : (TailCall.rewriteFunction f).1 = f := by
            simp [TailCall.rewriteFunction, hHas]
          have hHasRen : containsDirectSelfTailCall (renFun ρ f) (renFun ρ f).body = false :=
            hHasEq.trans hHas
          have hUnch2 : (TailCall.rewriteFunction (renFun ρ f)).1 = renFun ρ f := by
            simp [TailCall.rewriteFunction, hHasRen]
          rw [hUnch1] at okSrc₁
          rw [hUnch2]
          obtain ⟨resSrc, hElimSrc, hModSrc, _⟩ := eliminateDirectSelfCalls_of_valid hValidBase
          obtain ⟨resR, hElimR, hModR, _⟩ := eliminateDirectSelfCalls_of_valid hValidRen
          have hSrcEq : FirTalos.function src₁ f = FirTalos.function srcBase f := by
            rw [show src₁ = resSrc.module from hModSrc.symm]
            exact TailCallRefinement.function_rewriteModule_unchanged hElimSrc f
          have hRenEq : FirTalos.function s₁' (renFun ρ f) = FirTalos.function base (renFun ρ f) := by
            rw [show s₁' = resR.module from hModR.symm]
            exact TailCallRefinement.function_rewriteModule_unchanged hElimR (renFun ρ f)
          rw [hSrcEq] at okSrc₁
          rw [hRenEq]
          exact Renaming.function_ren S.toApart hValidBase okSrc₁
        | true =>
          have hHasRen : containsDirectSelfTailCall (renFun ρ f) (renFun ρ f).body = true :=
            hHasEq.trans hHas
          let lbl₁ := freshLoopLabel (renFun ρ f)
          let lbl₂ := freshLoopLabel f
          have hFB1 : ∀ l ∈ boundLabels f.body, l.name ≠ lbl₁.name := by
            intro l hl
            have := freshLoopLabel_ne_bound (renFun ρ f) l
            rw [renFun, boundLabels_ren] at this
            exact this hl
          have hFB2 : ∀ l ∈ boundLabels f.body, l.name ≠ lbl₂.name :=
            freshLoopLabel_ne_bound f
          have hRewSrc : (TailCall.rewriteFunction f).1 =
              { f with body := [.loop lbl₂
                  (if functionBodyFallsThrough f then
                    (rewriteInstructions f lbl₂ (restartInstructions f lbl₂) f.body).1 ++ [.ret]
                   else
                    (rewriteInstructions f lbl₂ (restartInstructions f lbl₂) f.body).1)] } := by
            simp [TailCall.rewriteFunction, hHas, lbl₂]
          have hRewRen : (TailCall.rewriteFunction (renFun ρ f)).1 =
              { renFun ρ f with body := [.loop lbl₁
                  (if functionBodyFallsThrough (renFun ρ f) then
                    (rewriteInstructions (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁) (renFun ρ f).body).1 ++ [.ret]
                   else
                    (rewriteInstructions (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁) (renFun ρ f).body).1)] } := by
            simp [TailCall.rewriteFunction, hHasRen, lbl₁]
          have hOrigSrc₁ : FirTalos.instructions src₁ f [] f.body = .ok wsOrig := by
            rw [TailCallRefinement.instructions_eq_of_same_tables
              (TailCallRefinement.callIndex_rewriteModule srcBase) rfl rfl [] f.body]
            exact hOrig
          have hInstInner :
              FirTalos.instructions s₁' (renFun ρ f) [some lbl₁]
                (rewriteInstructions (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁) (renFun ρ f).body).1 =
              FirTalos.instructions src₁ f [some lbl₂]
                (rewriteInstructions f lbl₂ (restartInstructions f lbl₂) f.body).1 := by
            exact instructions_rewrite_ren hCallEq f.body hInj hFB1 hFB2 []
              (fun _ h => by cases h) (fun _ h => by cases h) hOrigSrc₁
          have hInstBody :
              FirTalos.instructions s₁' (TailCall.rewriteFunction (renFun ρ f)).1 []
                (TailCall.rewriteFunction (renFun ρ f)).1.body =
              FirTalos.instructions src₁ (TailCall.rewriteFunction f).1 []
                (TailCall.rewriteFunction f).1.body := by
            rw [hRewRen, hRewSrc]
            dsimp only
            simp only [FirTalos.instructions, FirTalos.instruction,
              functionBodyFallsThrough_ren]
            let fnL : Function :=
              { name := (renFun ρ f).name, params := (renFun ρ f).params,
                results := (renFun ρ f).results, locals := (renFun ρ f).locals,
                body := [Instruction.loop lbl₁
                  (if functionBodyFallsThrough f = true then
                    (rewriteInstructions (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁) (renFun ρ f).body).1 ++ [Instruction.ret]
                   else
                    (rewriteInstructions (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁) (renFun ρ f).body).1)] }
            let fnR : Function :=
              { name := f.name, params := f.params, results := f.results, locals := f.locals,
                body := [Instruction.loop lbl₂
                  (if functionBodyFallsThrough f = true then
                    (rewriteInstructions f lbl₂ (restartInstructions f lbl₂) f.body).1 ++ [Instruction.ret]
                   else
                    (rewriteInstructions f lbl₂ (restartInstructions f lbl₂) f.body).1)] }
            have hSubL : ∀ ops,
                FirTalos.instructions s₁' fnL [some lbl₁] ops =
                FirTalos.instructions s₁' (renFun ρ f) [some lbl₁] ops :=
              fun ops => TailCallRefinement.instructions_eq_of_same_tables
                (m₁ := s₁') (m₂ := s₁') (f₁ := fnL) (f₂ := renFun ρ f) (fun _ => rfl) rfl rfl [some lbl₁] ops
            have hSubR : ∀ ops,
                FirTalos.instructions src₁ fnR [some lbl₂] ops =
                FirTalos.instructions src₁ f [some lbl₂] ops :=
              fun ops => TailCallRefinement.instructions_eq_of_same_tables
                (m₁ := src₁) (m₂ := src₁) (f₁ := fnR) (f₂ := f) (fun _ => rfl) rfl rfl [some lbl₂] ops
            have hBodyInner :
                FirTalos.instructions s₁' fnL [some lbl₁]
                  (if functionBodyFallsThrough f = true then
                    (rewriteInstructions (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁) (renFun ρ f).body).1 ++ [Instruction.ret]
                   else
                    (rewriteInstructions (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁) (renFun ρ f).body).1) =
                FirTalos.instructions src₁ fnR [some lbl₂]
                  (if functionBodyFallsThrough f = true then
                    (rewriteInstructions f lbl₂ (restartInstructions f lbl₂) f.body).1 ++ [Instruction.ret]
                   else
                    (rewriteInstructions f lbl₂ (restartInstructions f lbl₂) f.body).1) := by
              rw [hSubL, hSubR]
              cases functionBodyFallsThrough f with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, hInstInner]
              | true =>
                simp only [↓reduceIte, FirTalos.Correctness.instructions_append, hInstInner]
                simp [FirTalos.instructions, FirTalos.instruction]
            dsimp only [fnL, fnR] at hBodyInner
            rw [hBodyInner]
          have hTermEq :
              functionTerminal s₁' (TailCall.rewriteFunction (renFun ρ f)).1 =
                functionTerminal src₁ (TailCall.rewriteFunction f).1 := by
            have hMemS₁ : (TailCall.rewriteFunction (renFun ρ f)).1 ∈ s₁'.functions := by
              exact Array.mem_map.mpr ⟨renFun ρ f,
                by rw [show base.functions = srcBase.functions.map (renFun ρ) from rfl];
                   exact Array.mem_map.mpr ⟨f, hMemF, rfl⟩, rfl⟩
            have hMemSrc₁ : (TailCall.rewriteFunction f).1 ∈ src₁.functions :=
              Array.mem_map.mpr ⟨f, hMemF, rfl⟩
            rw [Linker.terminal_checked hValidS₁' hMemS₁, Linker.terminal_checked hValidSrc₁ hMemSrc₁,
                hRewRen, hRewSrc]
            dsimp only
            have hFlowCore :
                (Linker.flows true
                  (rewriteInstructions (renFun ρ f) lbl₁ (restartInstructions (renFun ρ f) lbl₁) (renFun ρ f).body).1).1 =
                (Linker.flows true
                  (rewriteInstructions f lbl₂ (restartInstructions f lbl₂) f.body).1).1 :=
              (flows_rewrite_fst_eq (lbl₁ := lbl₁) (lbl₂ := lbl₂) true f.body
                hInj hFB1 hFB2 [] (fun _ h => by cases h) (fun _ h => by cases h) hOrig).1
            unfold Linker.terminal
            rw [functionBodyFallsThrough_ren]
            cases functionBodyFallsThrough f with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Linker.flows, Linker.flowsOne,
                List.getLast?_singleton, hFlowCore]
            | true =>
              simp only [↓reduceIte, Linker.flows, Linker.flowsOne, flows_append_fst,
                List.getLast?_singleton, hFlowCore]
          unfold FirTalos.function at okSrc₁ ⊢
          rw [hInstBody, hTermEq]
          have hHdr1 := TailCall.rewriteFunction_preservesHeader f
          have hHdr2 := TailCall.rewriteFunction_preservesHeader (renFun ρ f)
          have hP : (TailCall.rewriteFunction (renFun ρ f)).1.params.toList.map (fun e => FirTalos.abiKind e.2) =
              (TailCall.rewriteFunction f).1.params.toList.map (fun e => FirTalos.abiKind e.2) := by
            rw [hHdr2.2.1, hHdr1.2.1]
            simp [renFun, renLocalBind, Array.toList_map, List.map_map, Function.comp_def]
          have hL : (TailCall.rewriteFunction (renFun ρ f)).1.locals.toList.map (fun e => FirTalos.abiKind e.2) =
              (TailCall.rewriteFunction f).1.locals.toList.map (fun e => FirTalos.abiKind e.2) := by
            rw [hHdr2.2.2.2, hHdr1.2.2.2]
            simp [renFun, renLocalBind, Array.toList_map, List.map_map, Function.comp_def]
          have hR : (TailCall.rewriteFunction (renFun ρ f)).1.results = (TailCall.rewriteFunction f).1.results := by
            rw [hHdr2.2.2.1, hHdr1.2.2.1]; rfl
          rw [hP, hL, hR]
          exact okSrc₁
    · rw [hRowsSrc₁.size]
      simp [s₁', src₁, base, renMod_eq]

/-- `Renaming.Tables` holds between `src₁` and `s₁` for both post-front cases. -/
theorem tables_postFront {srcBase : Linker.Mod} {ρ : Name → Name}
    (S : Separate srcBase ρ) (valid : validateModule srcBase = .ok ()) (rewritten : Bool) :
    let base := renMod srcBase ρ
    let src₁ := if rewritten then
        { srcBase with functions := srcBase.functions.map fun f => (TailCall.rewriteFunction f).1 }
      else srcBase
    let s₁ := if rewritten then
        { base with functions := base.functions.map fun f => (TailCall.rewriteFunction f).1 }
      else base
    Renaming.Tables src₁ s₁ ρ := by
  have hBase := Renaming.tables_ren S valid
  cases rewritten with
  | false => exact hBase
  | true => exact ⟨hBase.imports, hBase.signatures, hBase.targets, hBase.descriptors, hBase.slots⟩

private theorem srcFrontBase_eq_pass (policy : ResidentLinker.Policy) (m : Linker.Mod)
    (hRel : policy.steps.contains .releases = true) :
    srcFrontBase policy m = DecrementPass.pass id m := by
  unfold srcFrontBase DecrementPass.pass
  simp [hRel, Array.map_id]

private theorem srcFrontBase_eq_self (policy : ResidentLinker.Policy) (m : Linker.Mod)
    (hRel : policy.steps.contains .releases = false) :
    srcFrontBase policy m = m := by
  unfold srcFrontBase
  simp [hRel]

private theorem srcFrontBase_metadata (policy : ResidentLinker.Policy) (m : Linker.Mod) :
    (srcFrontBase policy m).initializers = m.initializers ∧
    (srcFrontBase policy m).globals = m.globals ∧
    (srcFrontBase policy m).closureDispatch = m.closureDispatch ∧
    (srcFrontBase policy m).closureDescriptors = m.closureDescriptors ∧
    (srcFrontBase policy m).memory = m.memory ∧
    (srcFrontBase policy m).dataSegments = m.dataSegments := by
  unfold srcFrontBase
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem srcFrontBase_func_at (policy : ResidentLinker.Policy) (m : Linker.Mod)
    {idx : Nat} {f : Function} (hAt : m.functions[idx]? = some f) :
    ∃ fB, (srcFrontBase policy m).functions[idx]? = some fB ∧
      fB.name = f.name ∧ fB.params = f.params ∧ fB.results = f.results := by
  unfold srcFrontBase
  split
  · refine ⟨ResidentRelease.specializeCheckedDecrementFunction f, ?_, rfl, rfl, rfl⟩
    simp [ResidentRelease.specializeCheckedDecrements, Array.getElem?_map, hAt]
  · exact ⟨f, hAt, rfl, rfl, rfl⟩

private theorem binaryArtifactRefines_regular_runtime_front_core
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {policy : ResidentLinker.Policy} {s₁ : Linker.Mod}
    {code : Linker.Code} {ρLoc : Nat → Nat}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (runtime : RuntimeOnly artifact.artifact.source)
    (hS₁Cases :
      s₁ = renMod (srcFrontBase policy artifact.artifact.source)
            (BinaryNames.reference artifact.artifact.source) ∨
      s₁ = { renMod (srcFrontBase policy artifact.artifact.source)
               (BinaryNames.reference artifact.artifact.source) with
             functions := (renMod (srcFrontBase policy artifact.artifact.source)
               (BinaryNames.reference artifact.artifact.source)).functions.map
               fun f => (TailCall.rewriteFunction f).1 })
    (hLayout : Linker.Layout s₁ artifact.artifact.linked code ρLoc)
    (regular : (mod.metaOf entry).initClass = .regular) :
    let art := artifact.artifact
    let srcBase := srcFrontBase policy art.source
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    (∃ aBase, FirTalos.adapt srcBase Fir.Wasm.Symbol.spelling = .ok aBase) →
    (∀ rewritten : Bool,
      ∃ a₁, FirTalos.adapt
        (if rewritten then
          { srcBase with functions := srcBase.functions.map fun f => (TailCall.rewriteFunction f).1 }
         else srcBase)
        Fir.Wasm.Symbol.spelling = .ok a₁) →
    (policy.steps.contains .releases = true →
      ∀ (hostsSrc : FirTalos.Concrete.ResolvedHosts),
        resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hostsSrc →
        ∀ rows decoded, Decoded art.linked art.bytes rows decoded →
        ∀ input init, legal artifact.abi input → starts input init →
        ∀ blocks, RelatedStart (BinaryBlocks art blocks) artifact input init →
        let initial := binaryHostedInit art rows blocks init
        ∀ f w, h.artifact.symbolic.functions[h.exportSymbol.sourceIndex]? = some f →
          h.artifact.adapted.wasmModule.funcs[h.exportSymbol.sourceIndex]? = some w →
          TaggedKinds id h.artifact.symbolic h.artifact.adapted.wasmModule
            (returnMachine (readInstance h.artifact initial)
              (fun _ a => .goesWrong a.host.runtime.trace)
              h.artifact.adapted.wasmModule hostsSrc.env)
            (entryFrame (entryStore h.artifact initial (hostedServices.externals tgt)) w initial) f) →
    (∀ (rewritten : Bool) (hosted₁ : HostedArtifact) (hosts₁ : FirTalos.Concrete.ResolvedHosts),
      let base := renMod srcBase (BinaryNames.reference art.source)
      let src₁ := if rewritten then
          { srcBase with functions := srcBase.functions.map fun f => (TailCall.rewriteFunction f).1 }
        else srcBase
      let s₁' := if rewritten then
          { base with functions := base.functions.map fun f => (TailCall.rewriteFunction f).1 }
        else base
      hosted₁.symbolic = src₁ →
      Renaming.Tables src₁ s₁' (BinaryNames.reference art.source) →
      resolveHostsIn (.lists CallGuard.strict) hosted₁.symbolic = .ok hosts₁ →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded →
      ∀ input init, legal artifact.abi input → starts input init →
      ResidentOperationsAt s₁' art hosted₁ code ρLoc rows hosts₁ tgt init) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  intro art srcBase legal starts source hAdaptBaseEx hAdapt₁Ex hTagged hOps
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨link, same, _⟩ := EntryLink.compiled compiled h empty
  have decls := RuntimeOnly.internal h (by rw [same]; exact runtime)
  have hostedSim := (decls.regular_entry_contract h src tgt accepted
    (by rw [same, empty]) regular).1
  obtain ⟨rs, decoded, dDec⟩ := compileBinaryArtifact_decodes compiled
  obtain ⟨low, hLow, _, hSep⟩ := Renaming.compiled_separate compiled
  have hLowEq : low = art.source := Except.ok.inj (hLow.symm.trans (compileBinaryArtifact_source compiled))
  subst hLowEq
  have hValidSrc : validateModule art.source = .ok () := by
    rw [← same]; exact DecrementPass.valid_of_adapt h.artifact.adaptedFromSource
  obtain ⟨rewritten, hS₁Eq⟩ : ∃ rewritten : Bool,
      s₁ = if rewritten then
        { renMod srcBase (BinaryNames.reference art.source) with
          functions := (renMod srcBase (BinaryNames.reference art.source)).functions.map
            fun f => (TailCall.rewriteFunction f).1 }
      else renMod srcBase (BinaryNames.reference art.source) := by
    rcases hS₁Cases with h1 | h2
    · exact ⟨false, h1⟩
    · exact ⟨true, h2⟩
  obtain ⟨aBase, hAdaptBase⟩ := hAdaptBaseEx
  obtain ⟨a₁, hAdapt₁⟩ := hAdapt₁Ex rewritten
  let src₁ : Linker.Mod := if rewritten then
      { srcBase with functions := srcBase.functions.map fun f => (TailCall.rewriteFunction f).1 }
    else srcBase
  let hostedBase : HostedArtifact := ⟨srcBase, aBase, hAdaptBase⟩
  let hosted₁ : HostedArtifact := ⟨src₁, a₁, hAdapt₁⟩
  have rtBase : RuntimeOnly srcBase := srcFrontBase_runtimeOnly runtime
  have hSepBase : Separate srcBase (BinaryNames.reference art.source) :=
    separate_srcFrontBase runtime hSep hValidSrc
  have hValidBase : validateModule srcBase = .ok () := DecrementPass.valid_of_adapt hAdaptBase
  have hRows₁ : Linker.Rows s₁ hosted₁.adapted.wasmModule := by
    rw [hS₁Eq]
    exact rows_postFront_of_src rtBase hSepBase hAdaptBase rewritten hAdapt₁
  have hTables₁ : Renaming.Tables src₁ s₁ (BinaryNames.reference art.source) := by
    rw [hS₁Eq]
    exact tables_postFront hSepBase hValidBase rewritten
  obtain ⟨hostsF, hResF⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
  obtain ⟨hostsSrc, hResSrc⟩ := FirTalos.Concrete.resolveHosts_reuse (reuse := .lists CallGuard.strict) hResF
  have hResBaseEx : ∃ hostsBase, resolveHostsIn (.lists CallGuard.strict) srcBase = .ok hostsBase := by
    cases hRel : policy.steps.contains .releases with
    | true =>
      have hSrcBaseEq : srcBase = DecrementPass.pass id art.source :=
        srcFrontBase_eq_pass policy art.source hRel
      have hAdaptSrc : FirTalos.adapt art.source Fir.Wasm.Symbol.spelling = .ok h.artifact.adapted := by
        rw [← same]; exact h.artifact.adaptedFromSource
      have hAdaptPass : FirTalos.adapt (DecrementPass.pass id art.source) Fir.Wasm.Symbol.spelling = .ok aBase := by
        rw [← hSrcBaseEq]; exact hAdaptBase
      have hResF' : FirTalos.Concrete.resolveHosts art.source = .ok hostsF := by rw [← same]; exact hResF
      obtain ⟨hb, hHb⟩ := pass_resolves_in (reuse := .lists CallGuard.strict) (g := id)
        (fun _ => rfl) hAdaptSrc hAdaptPass hResF'
      rw [← hSrcBaseEq] at hHb
      exact ⟨hb, hHb⟩
    | false =>
      have hSrcBaseEq : srcBase = art.source := srcFrontBase_eq_self policy art.source hRel
      rw [hSrcBaseEq, ← same]
      exact ⟨hostsSrc, hResSrc⟩
  obtain ⟨hostsBase, hResBase⟩ := hResBaseEx
  have hRes₁ : resolveHostsIn (.lists CallGuard.strict) src₁ = .ok hostsBase := by
    cases rewritten with
    | false => exact hResBase
    | true =>
      obtain ⟨res, hElim, hModEq, _⟩ := eliminateDirectSelfCalls_of_valid hValidBase
      have hEq : src₁ = res.module := hModEq.symm
      rw [hEq, TailCallRefinement.resolveHostsIn_eliminateDirectSelfCalls (.lists CallGuard.strict) hElim]
      exact hResBase
  have hGlSrc : art.source.globals = #[] :=
    (lowerWithTailCalls_empty_storage (compileBinaryArtifact_source compiled)).2.1
  have hSrcBaseMeta :
      srcBase.initializers = #[] ∧ srcBase.globals = #[] ∧
      srcBase.closureDispatch = art.source.closureDispatch ∧
      srcBase.closureDescriptors = art.source.closureDescriptors ∧
      srcBase.memory = art.source.memory ∧ srcBase.dataSegments = art.source.dataSegments := by
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := srcFrontBase_metadata policy art.source
    exact ⟨m1.trans empty, m2.trans hGlSrc, m3, m4, m5, m6⟩
  have hSrc₁Meta :
      src₁.initializers = #[] ∧ src₁.globals = #[] ∧
      src₁.closureDispatch = art.source.closureDispatch ∧
      src₁.closureDescriptors = art.source.closureDescriptors ∧
      src₁.memory = art.source.memory ∧ src₁.dataSegments = art.source.dataSegments := by
    cases rewritten <;> exact hSrcBaseMeta
  have hSelected := h.exported
  obtain ⟨_, _, atSrcH, _, _, hNameH⟩ := hostedLookupExport_source_fields hSelected
  rw [same] at atSrcH
  obtain ⟨fBase, hAtBaseFn, hNameBase0, hParamsBase, hResultsBase⟩ :=
    srcFrontBase_func_at policy art.source atSrcH
  have hNameBase : fBase.name = entry := hNameBase0.trans hNameH
  have hAtSrc₁ : ∃ f₁, src₁.functions[h.exportSymbol.sourceIndex]? = some f₁ ∧
      f₁.params = h.exportSymbol.symbolicFunction.params ∧
      f₁.results = h.exportSymbol.symbolicFunction.results := by
    cases rewritten with
    | false => exact ⟨fBase, hAtBaseFn, hParamsBase, hResultsBase⟩
    | true =>
      have hHdr := TailCall.rewriteFunction_preservesHeader fBase
      refine ⟨(TailCall.rewriteFunction fBase).1, ?_, hHdr.2.1.trans hParamsBase, hHdr.2.2.1.trans hResultsBase⟩
      change (srcBase.functions.map fun f => (TailCall.rewriteFunction f).1)[h.exportSymbol.sourceIndex]? = _
      rw [Array.getElem?_map, hAtBaseFn]; rfl
  have hAtS₁ : ∃ g₁, s₁.functions[h.exportSymbol.sourceIndex]? = some g₁ ∧
      g₁.name = binaryName entry ∧
      g₁.params.map Prod.snd = h.exportSymbol.symbolicFunction.params.map Prod.snd ∧
      g₁.results = h.exportSymbol.symbolicFunction.results := by
    have hRefEntry : BinaryNames.reference art.source entry = binaryName entry := by
      apply Renaming.reference_defined
      exact List.mem_map.mpr ⟨h.exportSymbol.symbolicFunction,
        by simpa using Array.mem_of_getElem? atSrcH, hNameH⟩
    have hRenParams : (renFun (BinaryNames.reference art.source) fBase).params.map Prod.snd =
        h.exportSymbol.symbolicFunction.params.map Prod.snd := by
      simp [renFun, renLocalBind, Array.map_map, Function.comp_def, hParamsBase]
    rw [hS₁Eq]
    cases rewritten with
    | false =>
      refine ⟨renFun (BinaryNames.reference art.source) fBase, ?_, ?_, hRenParams, hResultsBase⟩
      · change (renMod srcBase (BinaryNames.reference art.source)).functions[h.exportSymbol.sourceIndex]? = _
        rw [renMod_eq]; dsimp only
        rw [Array.getElem?_map, hAtBaseFn]; rfl
      · simp [renFun, hNameBase, hRefEntry]
    | true =>
      have hHdr := TailCall.rewriteFunction_preservesHeader (renFun (BinaryNames.reference art.source) fBase)
      refine ⟨(TailCall.rewriteFunction (renFun (BinaryNames.reference art.source) fBase)).1, ?_, ?_,
        by rw [hHdr.2.1]; exact hRenParams, hHdr.2.2.1.trans hResultsBase⟩
      · change ((renMod srcBase (BinaryNames.reference art.source)).functions.map
          fun f => (TailCall.rewriteFunction f).1)[h.exportSymbol.sourceIndex]? = _
        rw [renMod_eq]; dsimp only
        rw [Array.getElem?_map, Array.getElem?_map, hAtBaseFn]; rfl
      · rw [hHdr.1]; simp [renFun, hNameBase, hRefEntry]
  refine ⟨fun input ok => binaryModel.startExists artifact input ok, ?_, ?_⟩
  · intro input init _ _
    obtain ⟨out, run⟩ := binaryRuns_total tgt art artifact.exportSymbol init
    exact ⟨_, out, run, rfl⟩
  intro input init ok start b behaves
  obtain ⟨out, binary, rfl⟩ := behaves
  obtain ⟨world, am, state, args⟩ := start
  obtain ⟨blocks, related⟩ := state.heap
  let initial := binaryHostedInit art rs blocks init
  obtain ⟨raw, run⟩ := (hostedModelIn (.lists CallGuard.strict) hostedServices).total
    tgt h.artifact h.exportSymbol initial
  have hostedStart := binaryHostedInit_related artifact h same dDec
    ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩
  have checked : Spec.checkModule .bits32 mod = true := accepted.start.1
  have validInput : LegalInput mod entry (instanceSlots h.artifact) src
      (Fir.Compiler.Primitives.MemRel true (ClosureTables.ofModule h.artifact.symbolic)) HostedAbiMatches h.abi input := by
    obtain ⟨_, am', state', _⟩ := hostedStart
    refine ⟨hostedBackend_abi h checked, ok.trace, ok.args, ok.owned, ok.caches, ?_, _, am', state'.heap⟩
    unfold FirTalos.HostedSteps.instanceSlots
    rw [same]
    exact ok.entrySlot.imp id binarySlots_declared
  obtain ⟨u, behavior, resultRef⟩ := hostedSim.allRelatedRefine input initial validInput hostedStart
    (keepHost initial raw) ⟨raw, run, rfl⟩
  have hClosed : ClosedOutcome input.rt.world u ∨ u = .goesWrong #[] := by
    cases ClosedSource.outcome decls (accepted_start accepted).2 behavior with
    | returns | diverges => exact .inl rfl
    | fault => exact .inr rfl
  rcases hClosed with closed | eq
  case inr =>
    subst u
    exact ⟨_, behavior, binary_refines_initial_fault binary⟩
  rw [← world] at closed
  obtain ⟨safeRaw, noFailRaw, replay⟩ := replay_closed closed resultRef
  have bareH : h.artifact.symbolic.initializers = #[] := by rw [same, empty]
  dsimp only [hostedModelIn] at run
  unfold instanceRunsIn at run
  dsimp only at run
  rw [initializeInstance_empty bareH] at run
  let store₀ := entryStore h.artifact initial (hostedServices.externals tgt)
  have readyH : store₀.host.failure? = none := rfl
  rw [readyH] at run
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, rawAtIn, hResSrc] at run
  obtain ⟨fSrcW, hRowSrcW, _⟩ := (Linker.rows h.artifact.adaptedFromSource).row _ _ (same ▸ atSrcH)
  rw [hRowSrcW] at run
  obtain ⟨c0, trace0, rfl⟩ := run
  have safe0 : c0.isSafe := by cases c0 <;> trivial
  let fb : Nat → Wasm.Store Host → HostedOutcome := fun _ a => .goesWrong a.host.runtime.trace
  have trace0' := run_without_fallback (fallback' := fb) trace0
    (service_unused (tgt := tgt) safeRaw noFailRaw)
  have hReadEqBase : readInstance h.artifact initial = readInstance hostedBase initial := by
    funext st; rw [readInstance_empty bareH, readInstance_empty hSrcBaseMeta.1]
  have hReadEq₁ : readInstance hostedBase initial = readInstance hosted₁ initial := by
    funext st; rw [readInstance_empty hSrcBaseMeta.1, readInstance_empty hSrc₁Meta.1]
  obtain ⟨fBaseW, hRowBaseW, _⟩ := (Linker.rows hostedBase.adaptedFromSource).row _ _ hAtBaseFn
  -- Step 1: transfer `trace0'` across `DecrementPass` (`art.source → srcBase`) on the same `store₀`
  have hStepBase : ∃ c1,
      TraceRuns (returnMachine (readInstance hostedBase initial) fb hostedBase.adapted.wasmModule hostsBase.env)
        hostedTrace hostedWorld (entryFrame store₀ fBaseW initial) c1 ∧
      BehaviorMatch (classifyHeapTrap (viewEvents id) fb) c1 c0 ∧
      c1.isSafe := by
    cases hRel : policy.steps.contains .releases with
    | false =>
      have hSrcBaseEq : srcBase = h.artifact.symbolic :=
        (srcFrontBase_eq_self policy art.source hRel).trans same.symm
      have hAdaptEq : hostedBase.adapted = h.artifact.adapted := by
        have h1 : FirTalos.adapt srcBase Fir.Wasm.Symbol.spelling = .ok hostedBase.adapted := hAdaptBase
        rw [hSrcBaseEq] at h1
        exact Except.ok.inj (h1.symm.trans h.artifact.adaptedFromSource)
      have hHostsEq : hostsBase = hostsSrc := by
        have h1 := hResBase
        rw [hSrcBaseEq] at h1
        exact Except.ok.inj (h1.symm.trans hResSrc)
      have hFnWEq : fBaseW = fSrcW := by
        have h1 := hRowBaseW
        rw [hAdaptEq, hRowSrcW] at h1
        exact Option.some.inj h1.symm
      rw [← hReadEqBase, hAdaptEq, hHostsEq, hFnWEq]
      exact ⟨c0, trace0', BehaviorMatch.refl _ _, safe0⟩
    | true =>
      have hPassEq : DecrementPass.pass id h.artifact.symbolic = srcBase := by
        rw [same]; exact (srcFrontBase_eq_pass policy art.source hRel).symm
      have hAdaptPass : FirTalos.adapt (DecrementPass.pass id h.artifact.symbolic) Fir.Wasm.Symbol.spelling =
          .ok hostedBase.adapted := by
        rw [hPassEq]; exact hostedBase.adaptedFromSource
      have hResPass : resolveHostsIn (.lists CallGuard.strict) (DecrementPass.pass id h.artifact.symbolic) =
          .ok hostsBase := by
        rw [hPassEq]; exact hResBase
      obtain ⟨c1, run1, match1, safe1⟩ := decrementPass_traceRuns_strict (g := id)
        (fun f => DecrementPass.Refined.refl f) h.artifact.adaptedFromSource hAdaptPass
        hResSrc hResPass readyH unsafeTrapFallback_goesWrong (same ▸ atSrcH) hRowSrcW hRowBaseW
        trace0' safe0
        (hTagged hRel hostsSrc hResSrc rs decoded dDec input init ok
          ⟨world, am, state, args⟩ blocks ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩
          h.exportSymbol.symbolicFunction fSrcW (same ▸ atSrcH) hRowSrcW)
      rw [hReadEqBase] at run1
      exact ⟨c1, run1, match1, safe1⟩
  obtain ⟨c1, trace1, match1, safe1⟩ := hStepBase
  -- Step 2: transfer `trace1` across optional second `TailCall` (`srcBase → src₁`) on `store₀`
  obtain ⟨f₁, hAtSrc₁Fn, hParams₁, hResults₁⟩ := hAtSrc₁
  obtain ⟨f₁W, hRow₁W, _⟩ := (Linker.rows hosted₁.adaptedFromSource).row _ _ hAtSrc₁Fn
  have hArity : init.args.size = h.exportSymbol.symbolicFunction.params.size :=
    args.1.trans (binary_entry_arity compiled link artifact.exported ok)
  have hStep₁ : ∃ c2,
      TraceRuns (returnMachine (readInstance hosted₁ initial) fb hosted₁.adapted.wasmModule hostsBase.env)
        hostedTrace hostedWorld (entryFrame store₀ f₁W initial) c2 ∧
      BehaviorMatch (classifyHeapTrap (viewEvents id) fb) c2 c1 ∧
      c2.isSafe := by
    cases rewritten with
    | false =>
      have hAdaptEq : hosted₁.adapted = hostedBase.adapted :=
        Except.ok.inj (hosted₁.adaptedFromSource.symm.trans hostedBase.adaptedFromSource)
      have hFnWEq : f₁W = fBaseW := by
        have h1 := hRow₁W
        rw [hAdaptEq, hRowBaseW] at h1
        exact Option.some.inj h1.symm
      rw [← hReadEq₁, hAdaptEq, hFnWEq]
      exact ⟨c1, trace1, BehaviorMatch.refl _ _, safe1⟩
    | true =>
      obtain ⟨c2, run2, match2, safe2⟩ := tailCall_traceRuns_strict
        hostedBase.adaptedFromSource hosted₁.adaptedFromSource hResBase
        unsafeTrapFallback_goesWrong hAtBaseFn hRowBaseW hRow₁W
        (hArity.trans (congrArg Array.size hParamsBase.symm)) trace1 safe1
      rw [hReadEq₁] at run2
      exact ⟨c2, run2, match2, safe2⟩
  obtain ⟨c2, trace2, match2, safe2⟩ := hStep₁
  -- Step 3: link `hosted₁` (starting from `store₀`) to `art.linked` via `hostedStore_binaryRuns`
  have compiledBytes : compileBinary mod.program entries = .ok art.bytes :=
    compileBinary_eq_ok_iff.mpr ⟨art, compiled, rfl⟩
  have requested := Binary.CompiledAbi.requested_of_resolved compiledBytes artifact.exported
  obtain ⟨keptK, targetK, localFnK, offsetK, fK, rowK, paramsK, resultsK⟩ :=
    requested_entry_at (code := code) (ρ := ρLoc) compiled dDec requested hRows₁ hAtS₁
      ⟨f₁, hAtSrc₁Fn, hParams₁, hResults₁⟩ artifact.exported
  have hFkEq : fK = f₁W := Option.some.inj (rowK.symm.trans hRow₁W)
  subst hFkEq
  have hSlots0 : store₀.globals.globals = [] := by
    unfold store₀ entryStore FirTalos.Concrete.initialStore
    exact no_slots_of_empty bareH (by rw [same]; exact hGlSrc)
  have hDispEq : store₀.host.closureDispatch = closureDispatch hosted₁.symbolic := by
    unfold store₀ entryStore FirTalos.Concrete.initialStore FirTalos.Concrete.initialHost
    dsimp only
    unfold FirTalos.Concrete.closureDispatch
    rw [same, ← hSrc₁Meta.2.2.1]
  have hDescEq : store₀.host.closureDescriptors = closureDescriptors hosted₁.symbolic := by
    unfold store₀ entryStore FirTalos.Concrete.initialStore FirTalos.Concrete.initialHost
    dsimp only
    unfold FirTalos.Concrete.closureDescriptors
    rw [same, ← hSrc₁Meta.2.2.2.1]
  let T := Linker.table s₁ art.linked code ρLoc
  obtain ⟨g, hStart, hRel0⟩ := compiled_hostedStoreRel_start (a₀ := store₀)
    (dispatch := closureDispatch hosted₁.symbolic) (descriptors := closureDescriptors hosted₁.symbolic)
    (observe := hostedServices.observe tgt) (T := T) (init := init) compiled dDec related
    rfl rfl rfl hDispEq hDescEq rfl
    (by simp [hSlots0]) (by simp [hSlots0]) (by simp [hSlots0])
  have hEnough := supplied_of_hosted_topCall_run (store := store₀) (args := binaryEntryArgs init)
    (cache := readInstance hosted₁ initial) (fallback := fb) (art := hosted₁) hRes₁ localFnK
    (offsetK.symm ▸ rowK) (by simp [binaryEntryArgs, hArity.trans paramsK.symm])
  have hOps₁ : ResidentOperationsAt s₁ art hosted₁ code ρLoc rs hostsBase tgt init := by
    have hRaw := hOps rewritten hosted₁ hostsBase rfl (by rwa [← hS₁Eq]) hRes₁
      rs decoded dDec input init ok ⟨world, am, state, args⟩
    rwa [← hS₁Eq] at hRaw
  have lifted : Behavior.Refines Eq (LinkedResult (linkedReportFinish art.linked))
      (binaryValidCut tgt art (T.func (hosted₁.adapted.wasmModule.imports.length + h.exportSymbol.sourceIndex)) init)
      out (projectOutcome (hostedServices.observe tgt) init.world c2) := by
    apply afterEntryCall_refines
    exact hostedStore_binaryRuns_empty (hosted := hosted₁) dDec hRows₁ hLayout hRes₁
      unsafeTrapFallback_goesWrong (binarySlots_empty empty) (FrontierExport.compiled compiled dDec hStart)
      (hOps₁ g hStart)
      (fun _ _ => by rw [readInstance_empty hSrc₁Meta.1]; rfl)
      (hostedCall_related localFnK keptK hRel0 init) hEnough
      (hostedCall_runs_adapted (hosted := hosted₁) hRes₁ localFnK
        (offsetK.symm ▸ rowK) (hArity.trans paramsK.symm)
        unsafeTrapFallback_goesWrong trace2 safe2)
      (afterEntryCall_safe safe2) (targetK.symm ▸ binary)
  rw [targetK] at lifted
  -- Step 4: transfer `Behavior.Refines` backwards `c2 → c1 → c0` and compose with `replay`
  have refC1 := (behaviorMatch_safe_and_refines unsafeTrapFallback_goesWrong match2 safe1).2 lifted
  have refC0 := (behaviorMatch_safe_and_refines unsafeTrapFallback_goesWrong match1 safe0).2 refC1
  have hProjEq : projectOutcome (hostedServices.observe tgt) init.world c0 =
      atWorld init.world (filterMapEvents (hostedServices.observe tgt) init.world c0) := by
    cases c0 <;> rfl
  rw [hProjEq] at refC0
  have hRefFinal := linked_refines_source (art := art) rfl refC0 (by rw [← same]; exact replay)
  exact ⟨u, behavior, hRefFinal⟩

/-- End-to-end composed binary refinement for `RuntimeOnly` regular non-void
compiled binary artifacts WITH checked-decrement specialization (`DecrementPass`)
and optional second direct self-tail elimination (`TailCall.rewriteFunction`).

Composes:
1. `RuntimeLayout.layout_of_runtime_front_shape` (`Layout s₁ art.linked code ρLoc`),
2. `frontUserBase_eq_renMod_srcFrontBase` (`base = renMod srcBase ρ`),
3. `decrementPass_traceRuns_strict` (`art.source → srcBase` under `.lists CallGuard.strict`),
4. `tailCall_traceRuns_strict` (`srcBase → src₁` under `.lists CallGuard.strict`),
5. `rows_postFront_of_src` (`Linker.Rows s₁ a₁.wasmModule`) and `tables_postFront`
   (`Renaming.Tables src₁ s₁ ρ`),
6. `hostedStore_binaryRuns` + `HostedInstanceRuns.linked_refines_source`,
7. `ClosedSource.RuntimeOnly.internal` + `decls.regular_contract`.

Eliminates the `unchanged` / `NoCheckedDec` restriction from
`RuntimeLayout.binaryArtifactRefines_regular_runtime_of_shape`! -/
theorem binaryArtifactRefines_regular_runtime_front
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {d : ResidentPanicReport.Descriptor} {pMod s : Linker.Mod}
    {code : Linker.Code} {ρLoc : Nat → Nat}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (runtime : RuntimeOnly artifact.artifact.source)
    (install : ResidentPanicReport.installFunctions
      { capacity := floorReportBytes }
      (BinaryNames.prepare artifact.artifact.source) = .ok (pMod, d))
    (front : Linker.Front (Linker.artifactFrontPolicy artifact.artifact entries) pMod s)
    (shape : ∀ f ∈ s.functions, Linker.Free f.name →
      code (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ artifact.artifact.linked.functions, g.name = f.name) →
        ∃ g ∈ artifact.artifact.linked.functions, Linker.Placed code ρLoc f g))
    (falls : ∀ op,
      (∃ i ∈ (Linker.frontUserBase (Linker.artifactFrontPolicy artifact.artifact entries) pMod
        (BinaryNames.prepare artifact.artifact.source)).imports, i.key = .runtime op) →
      Linker.Falls (code (.runtime op)) ∧ code (.runtime op) ≠ [])
    (regular : (mod.metaOf entry).initClass = .regular) :
    let art := artifact.artifact
    let policy := Linker.artifactFrontPolicy art entries
    let srcBase := srcFrontBase policy art.source
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    let source := SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry
    -- Post-front adaptation of `srcBase` (and `src₁` if a second tail rewrite occurs)
    (∃ aBase, FirTalos.adapt srcBase Fir.Wasm.Symbol.spelling = .ok aBase) →
    (∀ rewritten : Bool,
      ∃ a₁, FirTalos.adapt
        (if rewritten then
          { srcBase with functions := srcBase.functions.map fun f => (TailCall.rewriteFunction f).1 }
         else srcBase)
        Fir.Wasm.Symbol.spelling = .ok a₁) →
    -- Checked-decrement safety on compiler-declared `.tagged` locals (needed only when `.releases` is enabled)
    (policy.steps.contains .releases = true →
      ∀ (hostsSrc : FirTalos.Concrete.ResolvedHosts),
        resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hostsSrc →
        ∀ rows decoded, Decoded art.linked art.bytes rows decoded →
        ∀ input init, legal artifact.abi input → starts input init →
        ∀ blocks, RelatedStart (BinaryBlocks art blocks) artifact input init →
        let initial := binaryHostedInit art rows blocks init
        ∀ f w, h.artifact.symbolic.functions[h.exportSymbol.sourceIndex]? = some f →
          h.artifact.adapted.wasmModule.funcs[h.exportSymbol.sourceIndex]? = some w →
          TaggedKinds id h.artifact.symbolic h.artifact.adapted.wasmModule
            (returnMachine (readInstance h.artifact initial)
              (fun _ a => .goesWrong a.host.runtime.trace)
              h.artifact.adapted.wasmModule hostsSrc.env)
            (entryFrame (entryStore h.artifact initial (hostedServices.externals tgt)) w initial) f) →
    -- Resident operation implementations for the post-front user module `s₁` / `hosted₁`
    (∀ (rewritten : Bool) (hosted₁ : HostedArtifact) (hosts₁ : FirTalos.Concrete.ResolvedHosts),
      let base := renMod srcBase (BinaryNames.reference art.source)
      let src₁ := if rewritten then
          { srcBase with functions := srcBase.functions.map fun f => (TailCall.rewriteFunction f).1 }
        else srcBase
      let s₁ := if rewritten then
          { base with functions := base.functions.map fun f => (TailCall.rewriteFunction f).1 }
        else base
      hosted₁.symbolic = src₁ →
      Renaming.Tables src₁ s₁ (BinaryNames.reference art.source) →
      resolveHostsIn (.lists CallGuard.strict) hosted₁.symbolic = .ok hosts₁ →
      ∀ rows decoded, Decoded art.linked art.bytes rows decoded →
      ∀ input init, legal artifact.abi input → starts input init →
      ResidentOperationsAt s₁ art hosted₁ code ρLoc rows hosts₁ tgt init) →
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol) legal (RelatedStart (binaryHeapRel art))
      source (binaryModel.Behaves tgt) := by
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨_, same, _⟩ := EntryLink.compiled compiled h empty
  have rtPrep : RuntimeOnly (BinaryNames.prepare artifact.artifact.source) :=
    prepare_runtimeOnly runtime
  obtain ⟨_, _, _, rtP⟩ := installed_of_runtimeOnly rtPrep install
  obtain ⟨low, hLow, _, hSep⟩ := Renaming.compiled_separate compiled
  have hLowEq : low = artifact.artifact.source :=
    Except.ok.inj (hLow.symm.trans (compileBinaryArtifact_source compiled))
  subst hLowEq
  have hValidSrc : validateModule artifact.artifact.source = .ok () := by
    rw [← same]; exact DecrementPass.valid_of_adapt h.artifact.adaptedFromSource
  obtain ⟨s₁, hS₁Cases, _, _, hLayout⟩ :=
    Linker.layout_of_runtime_front_shape compiled empty runtime install front shape falls
  have hBaseEq : Linker.frontUserBase (Linker.artifactFrontPolicy artifact.artifact entries) pMod
      (BinaryNames.prepare artifact.artifact.source) =
      renMod (srcFrontBase (Linker.artifactFrontPolicy artifact.artifact entries) artifact.artifact.source)
        (BinaryNames.reference artifact.artifact.source) := by
    rw [Renaming.prepare_eq]
    exact frontUserBase_eq_renMod_srcFrontBase rtP runtime hSep hValidSrc
  rw [hBaseEq] at hS₁Cases
  exact binaryArtifactRefines_regular_runtime_front_core
    (policy := Linker.artifactFrontPolicy artifact.artifact entries)
    artifact h accepted empty runtime hS₁Cases hLayout regular

end FirTalos.Binary.RuntimeDecrementBridge
