module

public import Fir.LeanIR.CoreBodies
public import Fir.Compiler.RuntimeOps
public import FirTalos.Binary.RuntimeDecrementBridge
import all Fir.Wasm.Emit.ResidentCallSite
import all Fir.Wasm.Emit.ResidentLinker
import all Fir.Wasm.Emit.ResidentPanicReport
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Emit.ResidentRuntime
import all FirTalos.Binary.RuntimeDecrementBridge
import all FirTalos.HostedBackend

/-!
# Scratch locals for actual callers of the inline tag reader

The first persistent plan reserves the two scratch names before rewriting
a call to `.getTag`. We trace that check back to the function used by the
linking table. A function with no such call may use either name.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linker

open Lean Fir.Compiler.Contract Fir.Wasm.Emit
open FirTalos.Renaming
open Fir.Wasm (CallTarget Function Instruction AbiKind validateModule)
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Binary.BinaryPureBridge (prepare_preserves_metadata)
open FirTalos.Binary.CompiledAbi (mapError_ok mapM_at)
open FirTalos.Linking (RuntimeOnly)
open Fir.Compiler.Coverage (Fragment collectRuntimeOps_indexed)
open private list_mapM_getElem? from FirTalos.HostedBackend
open private validateInput from Fir.Wasm.Emit.ResidentPanicReport
open private callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (isTailCallStep requiresMaterializedBodies rewriteFunctionBatch
  callSiteRewritesForStep)
open Fir.Wasm.Emit.ResidentRuntime (getTagCallSiteRewrite inlineGetTagObjectLocal
  inlineGetTagResultLocal)
open Fir.Wasm.Emit.ResidentCallSite (instructionCalls)
open Fir.Wasm.Emit.ResidentLinker (availableCallSiteRewrites applyStepsPlanned applyPersistentPlan)
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrementInstructions)
open private operations_specialize_sub specializeCheckedDecrementInstructions_cons_other
  from FirTalos.Binary.RuntimeDecrementBridge

/-- The two scratch names are absent from the original frame. -/
def GetTagLocalsDisjoint (f : Fn) : Prop :=
  (∀ e ∈ f.params, e.1 ≠ inlineGetTagObjectLocal ∧ e.1 ≠ inlineGetTagResultLocal) ∧
  (∀ e ∈ f.locals, e.1 ≠ inlineGetTagObjectLocal ∧ e.1 ≠ inlineGetTagResultLocal)

/-- The local reservation check is needed exactly at calls of the tag reader. -/
def GetTagCallersClean (m : Mod) : Prop :=
  ∀ f ∈ m.functions, .runtime .getTag ∈ targets f.body → GetTagLocalsDisjoint f

theorem Kept.disjoint {f g : Fn} (k : Kept keep f g)
    (clean : GetTagLocalsDisjoint g) : GetTagLocalsDisjoint f := by
  obtain ⟨extra, eq⟩ := k.locals
  refine ⟨by rw [← k.params]; exact clean.1, ?_⟩
  intro e mem
  have slot : (e.1, e.2.valueType) ∈ slots g.locals := by
    rw [eq]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨e, Array.mem_toList_iff.mpr mem, rfl⟩)
  obtain ⟨v, atV, same⟩ := List.mem_map.mp slot
  have idEq : v.1 = e.1 := (Prod.mk.inj same).1
  rw [← idEq]
  exact clean.2 _ (Array.mem_toList_iff.mp atV)

/-- A table target is seen by both the local-reservation scan and the
runtime-operation collector. The prefix tracks the position of a call in
a sequence, and each structured instruction starts a new sequence. -/
private theorem target_occurs (t : CallTarget) (p : List Ins) (hit : t ∈ targets p) :
    p.any (instructionCalls t) = true ∧ ∀ before, Fragment [.call t] (before ++ p) := by
  cases p with
  | nil => simp [targets] at hit
  | cons i is =>
    rw [targets, List.mem_append] at hit
    rw [List.any_cons, Bool.or_eq_true]
    rcases hit with one | rest
    · have here (before : List Ins) : i ∈ before ++ i :: is :=
        List.mem_append_right _ List.mem_cons_self
      cases i with
      | call u =>
        rw [targetsOne, List.mem_singleton] at one
        subst u
        exact ⟨.inl (by simp [instructionCalls]), fun before => by
          simpa only [List.append_assoc, List.singleton_append] using
            (Fragment.here (code := [Instruction.call t]) before is)⟩
      | block l b =>
        rw [targetsOne] at one
        obtain ⟨yes, frag⟩ := target_occurs t b one
        exact ⟨.inl (by rwa [instructionCalls]), fun pre => .block (here pre) (frag [])⟩
      | loop l b =>
        rw [targetsOne] at one
        obtain ⟨yes, frag⟩ := target_occurs t b one
        exact ⟨.inl (by rwa [instructionCalls]), fun pre => .loop (here pre) (frag [])⟩
      | ifElse a b =>
        rw [targetsOne, List.mem_append] at one
        rw [instructionCalls, Bool.or_eq_true]
        rcases one with left | right
        · obtain ⟨yes, frag⟩ := target_occurs t a left
          exact ⟨.inl (.inl yes), fun pre => .yes (here pre) (frag [])⟩
        · obtain ⟨yes, frag⟩ := target_occurs t b right
          exact ⟨.inl (.inr yes), fun pre => .no (here pre) (frag [])⟩
      | _ => simp [targetsOne] at one
    · obtain ⟨yes, frag⟩ := target_occurs t is rest
      exact ⟨.inr yes, fun pre => by simpa using frag (pre ++ [i])⟩
termination_by sizeOf p

private theorem getTag_target_operation (body : List Instruction) :
    .runtime .getTag ∈ targets body ↔ .getTag ∈ Renaming.operations body := by
  induction hSize : sizeOf body using Nat.strongRecOn generalizing body with
  | _ size ih =>
    subst hSize
    cases body with
    | nil => simp [targets, Renaming.operations, Renaming.callees]
    | cons instruction rest =>
      have hRest := ih (sizeOf rest) (by simp +arith) rest rfl
      cases instruction with
      | block label nested | loop label nested =>
        have hNested := ih (sizeOf nested) (by simp +arith) nested rfl
        simp [targets, targetsOne, Renaming.operations, Renaming.callees, hNested, hRest]
      | ifElse yes no =>
        have hYes := ih (sizeOf yes) (by simp +arith) yes rfl
        have hNo := ih (sizeOf no) (by simp +arith) no rfl
        simp [targets, targetsOne, Renaming.operations, Renaming.callees, hYes, hNo, hRest]
      | call targetCall =>
        cases targetCall <;>
          simp [targets, targetsOne, Renaming.operations, Renaming.callees, hRest]
      | _ => simp [targets, targetsOne, Renaming.operations, Renaming.callees, hRest]

private theorem mem_foldl_addUnique {α : Type} [BEq α] {xs : List α}
    {acc : Array α} {value : α}
    (hit : value ∈ xs.foldl Fir.Wasm.addUnique acc) :
    value ∈ acc ∨ value ∈ xs := by
  induction xs generalizing acc with
  | nil => exact Or.inl hit
  | cons head tail ih =>
    rw [List.foldl_cons] at hit
    unfold Fir.Wasm.addUnique at hit
    split at hit
    · rcases ih hit with old | rest
      · exact Or.inl old
      · exact Or.inr (List.mem_cons_of_mem _ rest)
    · rcases ih hit with old | rest
      · rcases Array.mem_push.mp old with inAcc | isHead
        · exact Or.inl inAcc
        · exact Or.inr (by simp [isHead])
      · exact Or.inr (List.mem_cons_of_mem _ rest)

/-- Checked-decrement specialization changes only bodies and only removes its
own checked `.dec` calls. Every remaining `.getTag` caller therefore retains
the original parameter and local names. -/
theorem getTagCallersClean_afterSpecialize {m : Mod}
    (clean : GetTagCallersClean m) :
    GetTagCallersClean { m with
      functions := m.functions.map ResidentRelease.specializeCheckedDecrementFunction } := by
  intro f mem calls
  obtain ⟨g, memG, rfl⟩ := Array.mem_map.mp mem
  have operation : .getTag ∈ Renaming.operations
      (ResidentRelease.specializeCheckedDecrementFunction g).body :=
    (getTag_target_operation _).mp calls
  have originalOperation := operations_specialize_sub
    (ResidentRelease.droppableKinds g) g.body .getTag operation
  have originalCall := (getTag_target_operation _).mpr originalOperation
  have originalClean := clean g memG originalCall
  simpa [GetTagLocalsDisjoint, ResidentRelease.specializeCheckedDecrementFunction] using originalClean

private theorem tag_target_iff_collected (f : Function) :
    .runtime .getTag ∈ targets f.body ↔ .getTag ∈ Fir.Wasm.collectRuntimeOps #[f] := by
  constructor
  · intro calls
    exact collectRuntimeOps_indexed (Array.mem_singleton_self _)
      ((target_occurs (.runtime .getTag) _ calls).2 []) (by simp)
  · intro hit
    rw [Renaming.collect_eq] at hit
    apply (getTag_target_operation _).mpr
    rcases mem_foldl_addUnique hit with old | operation
    · simp at old
    · simpa using operation

private theorem tag_target_tail (f : Function) :
    .runtime .getTag ∈ targets (TailCall.rewriteFunction f).1.body ↔
    .runtime .getTag ∈ targets f.body := by
  have same : Fir.Wasm.collectRuntimeOps #[(TailCall.rewriteFunction f).1] =
      Fir.Wasm.collectRuntimeOps #[f] := by
    simpa using TailCall.collectRuntimeOps_rewriteFunctions #[f]
  rw [tag_target_iff_collected, tag_target_iff_collected, same]

/-- Tail-call rewriting preserves runtime operations, and rewrites only the
body. Hence it preserves the local-scratch condition for all tag callers. -/
theorem getTagCallersClean_afterTailCall {m : Mod}
    (clean : GetTagCallersClean m) :
    GetTagCallersClean { m with
      functions := m.functions.map fun f => (TailCall.rewriteFunction f).1 } := by
  intro f mem calls
  obtain ⟨g, memG, rfl⟩ := Array.mem_map.mp mem
  have originalClean := clean g memG ((tag_target_tail g).mp calls)
  obtain ⟨_, params, _, locals⟩ := TailCall.rewriteFunction_preservesHeader g
  rw [GetTagLocalsDisjoint, params, locals]
  exact originalClean

private theorem getTag_mem_of_target {m : Mod} {f : Fn} (valid : validateModule m = .ok ())
    (mem : f ∈ m.functions) (hit : .runtime .getTag ∈ targets f.body) :
    .getTag ∈ m.runtimeOperations := by
  have imports := (Renaming.imports_iff m).mp (Renaming.valid_shape valid).2.1
  exact imports.1.1 .getTag (collectRuntimeOps_indexed mem ((target_occurs _ _ hit).2 []) (by simp))

/-- A pending tag rewrite stays at the head until the next plan is applied,
including when the remaining list of steps is empty. -/
private theorem first_getTag_plan {m out : Mod} {sources : Nat} {steps : List ResidentLinker.Step}
    (run : applyStepsPlanned sources (.getTag :: steps) #[] m = .ok out) :
    ∃ (xs : Array ResidentLinker.Step), ∃ rest n,
      xs.toList = .getTag :: rest ∧ applyPersistentPlan xs m = .ok n := by
  have pending : ∀ (ss : List ResidentLinker.Step) (xs : Array ResidentLinker.Step)
      (tail : List ResidentLinker.Step), xs.toList = .getTag :: tail →
      applyStepsPlanned sources ss xs m = .ok out →
      ∃ (ys : Array ResidentLinker.Step), ∃ rest n,
        ys.toList = .getTag :: rest ∧ applyPersistentPlan ys m = .ok n := by
    intro ss
    induction ss with
    | nil =>
      intro xs tail head ok
      rw [applyStepsPlanned] at ok
      exact ⟨xs, tail, out, head, ok⟩
    | cons step ss ih =>
      intro xs tail head ok
      rw [applyStepsPlanned] at ok
      split at ok
      · obtain ⟨n, plan, _⟩ := bind_ok ok
        exact ⟨xs, tail, n, head, plan⟩
      · split at ok
        · obtain ⟨n, plan, _⟩ := bind_ok ok
          exact ⟨xs, tail, n, head, plan⟩
        · exact ih (xs.push step) (tail ++ [step]) (by simp [head]) ok
  exact pending steps #[.getTag] [] rfl (by
    simpa [applyStepsPlanned, isTailCallStep, requiresMaterializedBodies] using run)

private theorem plan_reserves {xs : Array ResidentLinker.Step} {m n : Mod}
    (ok : applyPersistentPlan xs m = .ok n) {rest}
    (head : xs.toList = .getTag :: rest) {f : Function} (mem : f ∈ m.functions) :
    ∃ g, ResidentCallSite.reserveLocals (availableCallSiteRewrites xs m)
      (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites xs m) f) = .ok g := by
  rcases persistentPlan xs m n ok with ⟨empty, _⟩ | ⟨p, plan, result⟩
  · simp [Array.isEmpty_iff.mp empty] at head
  obtain ⟨fs, mapped, _⟩ := result.functions
  obtain ⟨i, at_⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨_, _, rewritten⟩ :=
    list_mapM_getElem? (mapM_at mapped) (index := i) (x := f) (by simpa using at_)
  unfold rewriteFunctionBatch at rewritten
  obtain ⟨g, reserved, _⟩ := bind_ok rewritten
  rw [← result.sites]
  exact ⟨g, mapError_ok reserved⟩

private theorem getTag_first_rewrite {m : Mod} {xs : Array ResidentLinker.Step} {rest}
    (head : xs.toList = .getTag :: rest) (has : .getTag ∈ m.runtimeOperations) :
    ∃ rs, (availableCallSiteRewrites xs m).toList = getTagCallSiteRewrite :: rs := by
  unfold availableCallSiteRewrites
  rw [Array.toList_filter, Array.toList_flatMap, head, List.flatMap_cons]
  simp only [callSiteRewritesForStep, callSitePolicyForStep, ResidentRuntime.callSiteRewrites,
    List.toList_toArray, List.cons_append, List.nil_append, List.filter_cons]
  simp [getTagCallSiteRewrite, has]

/-- When the first rewrite is the inline tag reader, a successful
reservation checks both names before processing the remaining rewrites. -/
theorem reserveLocals_getTag_disjoint_first {f g : Function} {rs : Array ResidentCallSite.Rewrite} {tail}
    (head : rs.toList = getTagCallSiteRewrite :: tail)
    (hRes : ResidentCallSite.reserveLocals rs f = .ok g)
    (hCalls : f.body.any (instructionCalls (.runtime .getTag)) = true) :
    GetTagLocalsDisjoint f := by
  unfold ResidentCallSite.reserveLocals at hRes
  obtain ⟨_, hRes, _⟩ := bind_ok hRes
  rw [← Array.forIn_toList, head] at hRes
  simp only [getTagCallSiteRewrite,
    List.forIn_toArray, List.forIn_cons, List.forIn_nil, hCalls, ↓reduceIte,
    pure, Except.pure, Bind.bind, Except.bind] at hRes
  by_cases h1 : (f.params.any (·.1 == inlineGetTagObjectLocal) ||
      f.locals.any (·.1 == inlineGetTagObjectLocal)) = true
  · simp [h1, throw, throwThe, MonadExceptOf.throw] at hRes
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, Array.find?_empty] at hRes
    by_cases h2 : (f.params.any (·.1 == inlineGetTagResultLocal) ||
        f.locals.any (·.1 == inlineGetTagResultLocal)) = true
    · simp [h2, throw, throwThe, MonadExceptOf.throw] at hRes
    · rw [Bool.or_eq_true, not_or] at h1 h2
      have hNotIn : ∀ (xs : Array (FVarId × AbiKind)) (v : FVarId),
          ¬(xs.any (·.1 == v) = true) → ∀ e ∈ xs, e.1 ≠ v := by
        intro xs v hA e he hEq
        exact hA (Array.any_eq_true'.mpr ⟨e, he, by
          rw [hEq]; haveI := Fir.LeanIR.CoreBodies.fvarId_lawfulBEq; exact beq_self_eq_true v⟩)
      exact ⟨fun e he => ⟨hNotIn _ _ h1.1 e he, hNotIn _ _ h2.1 e he⟩,
             fun e he => ⟨hNotIn _ _ h1.2 e he, hNotIn _ _ h2.2 e he⟩⟩

private theorem valid_of_install {m p : Mod} {d : ResidentPanicReport.Descriptor}
    {cfg : ResidentPanicReport.Config}
    (install : ResidentPanicReport.installFunctions cfg m = .ok (p, d)) :
    validateModule m = .ok () := by
  unfold ResidentPanicReport.installFunctions at install
  obtain ⟨⟨⟩, valid, _⟩ := bind_ok install
  exact mapError_ok valid

private theorem availableCommonSteps_getTag {m : Mod}
    (has : .getTag ∈ m.runtimeOperations) :
    ∃ rest, (ResidentLinker.availableCommonSteps m).toList = .getTag :: rest := by
  unfold ResidentLinker.availableCommonSteps
  rw [Array.toList_filter, ResidentLinker.commonSteps, List.filter_cons]
  simp only [Array.contains_iff_mem.mpr has, ↓reduceIte]
  exact ⟨_, rfl⟩

private theorem getTag_first {art : BinaryArtifact} (entries : Array Name)
    (has : .getTag ∈ (prepare art.source).runtimeOperations) :
    ∃ rest, (artifactFrontPolicy art entries).steps.toList = .getTag :: rest := by
  obtain ⟨rest, first⟩ := availableCommonSteps_getTag has
  simp only [artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy,
    Array.toList_append, first, List.cons_append]
  exact ⟨_, rfl⟩

private theorem compiled_plan {p : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (ok : compileBinaryArtifact p entries = .ok art) :
    ∃ pMod d s out, ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (prepare art.source) = .ok (pMod, d) ∧
      Front (artifactFrontPolicy art entries) pMod s ∧
      applyStepsPlanned s.functions.size (artifactFrontPolicy art entries).steps.toList #[] s = .ok out := by
  obtain ⟨d, link⟩ := compiled_link ok
  unfold ResidentPanicReport.link at link
  obtain ⟨⟨pMod, d'⟩, install, link⟩ := bind_ok link
  dsimp only at link
  obtain ⟨m, linked, _⟩ := bind_ok link
  have run : ResidentLinker.linkModule (artifactFrontPolicy art entries) pMod = .ok m :=
    mapError_ok linked
  obtain ⟨s, out, front, plan, _⟩ := linkModule_runs rfl run
  exact ⟨pMod, d', s, out, install, front, plan⟩

/-- Actual callers in the module presented to the first plan passed its
local reservation check, even if decrement specialization changed their bodies. -/
theorem getTagCallersClean_of_plan {m out : Mod} {steps : List ResidentLinker.Step}
    (valid : validateModule m = .ok ())
    (planned : applyStepsPlanned m.functions.size (.getTag :: steps) #[] m = .ok out) :
    GetTagCallersClean m := by
  obtain ⟨xs, rest, n, head, plan⟩ := first_getTag_plan planned
  intro f mem calls
  obtain ⟨tail, registered⟩ := getTag_first_rewrite head (getTag_mem_of_target valid mem calls)
  obtain ⟨g, reserved⟩ := plan_reserves plan head mem
  have k := refineLocals_keeps (availableCallSiteRewrites xs m) f
  apply k.disjoint
  apply reserveLocals_getTag_disjoint_first registered reserved
  rw [k.body, subst_keep]
  exact (target_occurs _ _ calls).1

private theorem clean_before_tail {m before : Mod}
    (choice : before = m ∨ before =
      { m with functions := m.functions.map fun f => (TailCall.rewriteFunction f).1 })
    (clean : GetTagCallersClean before) : GetTagCallersClean m := by
  rcases choice with eq | eq <;> rw [eq] at clean
  · exact clean
  intro g atG hit
  have after := clean (TailCall.rewriteFunction g).1
    (Array.mem_map.mpr ⟨g, atG, rfl⟩) ((tag_target_tail g).mpr hit)
  obtain ⟨_, params, _, locals⟩ := TailCall.rewriteFunction_preservesHeader g
  rw [GetTagLocalsDisjoint, params, locals] at after
  exact after

private theorem getTag_operation_survives_specialize
    (locals : Fir.Wasm.LocalKinds) (body : List Instruction) :
    .getTag ∈ operations body →
    .getTag ∈ operations (specializeCheckedDecrementInstructions locals body) := by
  induction hSz : sizeOf body using Nat.strongRecOn generalizing body with
  | _ sz ih =>
  subst hSz
  cases body with
  | nil => rw [specializeCheckedDecrementInstructions.eq_def]; exact id
  | cons i rest =>
    by_cases pattern : ∃ v a o tail, i = .localGet v ∧
        rest = .call (.runtime (.dec a true o)) :: tail
    · obtain ⟨v, a, o, tail, rfl, rfl⟩ := pattern
      have recTail := ih (sizeOf tail) (by simp +arith) tail rfl
      rw [specializeCheckedDecrementInstructions.eq_def]
      dsimp only
      intro hit
      simp only [operations, callees, List.filterMap_cons, List.mem_cons] at hit
      rcases hit with impossible | hit
      · cases impossible
      split
      · exact recTail hit
      · simp only [operations, callees, List.filterMap_cons, List.mem_cons]
        exact .inr (recTail hit)
    · have other : ∀ v a o tail, i = .localGet v →
          rest = .call (.runtime (.dec a true o)) :: tail → False :=
        fun v a o tail h1 h2 => pattern ⟨v, a, o, tail, h1, h2⟩
      rw [specializeCheckedDecrementInstructions_cons_other locals i rest other]
      have recRest := ih (sizeOf rest) (by simp +arith) rest rfl
      intro hit
      cases i with
      | block l b | loop l b =>
        have recBody := ih (sizeOf b) (by simp +arith) b rfl
        simp only [operations, callees, List.filterMap_append, List.mem_append] at hit ⊢
        exact hit.imp recBody recRest
      | ifElse a b =>
        have recA := ih (sizeOf a) (by simp +arith) a rfl
        have recB := ih (sizeOf b) (by simp +arith) b rfl
        simp only [operations, callees, List.append_assoc, List.filterMap_append, List.mem_append] at hit ⊢
        exact hit.imp recA (Or.imp recB recRest)
      | call t =>
        cases t with
        | declaration d =>
          simp only [operations, callees, List.filterMap_cons] at hit ⊢
          exact recRest hit
        | runtime op =>
          simp only [operations, callees, List.filterMap_cons, List.mem_cons] at hit ⊢
          exact hit.imp id recRest
      | _ =>
        simp only [operations, callees] at hit ⊢
        exact recRest hit

private theorem clean_before_specialize {m : Mod}
    (clean : GetTagCallersClean (ResidentRelease.specializeCheckedDecrements m)) :
    GetTagCallersClean m := by
  intro f mem calls
  have preserved : .runtime .getTag ∈ targets
      (ResidentRelease.specializeCheckedDecrementFunction f).body :=
    (getTag_target_operation _).mpr (getTag_operation_survives_specialize
      (ResidentRelease.droppableKinds f) f.body ((getTag_target_operation _).mp calls))
  exact clean (ResidentRelease.specializeCheckedDecrementFunction f)
    (Array.mem_map.mpr ⟨f, mem, rfl⟩) preserved

/-- A tag call survives both front passes. Successful reservation in the
first persistent plan therefore bounds the original caller's locals. -/
theorem getTagCallersClean_of_compiled
    {p : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (ok : compileBinaryArtifact p entries = .ok art)
    (empty : art.source.initializers = #[])
    (rt : RuntimeOnly art.source) :
    GetTagCallersClean (prepare art.source) := by
  obtain ⟨pMod, d, s, out, install, front, plan⟩ := compiled_plan ok
  have runtime := prepare_runtimeOnly rt
  obtain ⟨pInit, sub, _, rtP⟩ := installed_of_runtimeOnly runtime install
  obtain ⟨_, _, _, _, _, _, init, _⟩ := prepare_preserves_metadata art.source
  obtain ⟨before, choice, incl, _⟩ :=
    front.runtime_general (pInit.trans (init empty)) runtime sub
  obtain ⟨_, _, _, valid⟩ := front
  intro f mem calls
  obtain ⟨rest, first⟩ := getTag_first (art := art) entries
    (getTag_mem_of_target (valid_of_install install) mem calls)
  rw [first] at plan
  have clean : GetTagCallersClean before :=
    fun g atG hit => getTagCallersClean_of_plan valid plan g (incl g atG) hit
  have base := clean_before_tail choice clean
  rw [Binary.RuntimeDecrementBridge.frontUserBase_of_runtimeOnly rtP] at base
  split at base
  · exact clean_before_specialize base f mem calls
  · exact base f mem calls

end FirTalos.Linker
