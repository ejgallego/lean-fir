import Fir.Compiler.RuntimeOps
import FirTalos.Binary.RuntimeDecrementBridge

/-!
# Scratch locals for actual callers of the inline tag reader

The first persistent plan reserves the two scratch names before rewriting
a call to `.getTag`. We trace that check back to the function used by the
linking table. A function with no such call may use either name.
-/

set_option autoImplicit false
namespace FirTalos.Linker

open Lean Fir.Compiler.Contract Fir.Wasm.Emit
open Fir.Wasm (CallTarget Function Instruction AbiKind validateModule)
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Binary.BinaryPureBridge (prepare_preserves_metadata)
open FirTalos.Binary.CompiledAbi (mapError_ok mapM_at)
open FirTalos.Linking (RuntimeOnly)
open Fir.Compiler.Coverage (Fragment collectRuntimeOps_indexed)
open private list_mapM_getElem? from FirTalos.HostedBackend
open private validateInput from Fir.Wasm.Emit.ResidentPanicReport
open private isTailCallStep requiresMaterializedBodies rewriteFunctionBatch
  callSiteRewritesForStep callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open private getTagCallSiteRewrite inlineGetTagObjectLocal inlineGetTagResultLocal
  from Fir.Wasm.Emit.ResidentRuntime
open private instructionCalls from Fir.Wasm.Emit.ResidentCallSite
open private availableCallSiteRewrites applyStepsPlanned applyPersistentPlan
  from Fir.Wasm.Emit.ResidentLinker

/-- The two scratch names are absent from the original frame. -/
def GetTagLocalsDisjoint (f : Fn) : Prop :=
  (∀ e ∈ f.params, e.1 ≠ inlineGetTagObjectLocal ∧ e.1 ≠ inlineGetTagResultLocal) ∧
  (∀ e ∈ f.locals, e.1 ≠ inlineGetTagObjectLocal ∧ e.1 ≠ inlineGetTagResultLocal)

/-- The local reservation check is needed exactly at calls of the tag reader. -/
def GetTagCallersClean (m : Mod) : Prop :=
  ∀ f ∈ m.functions, .runtime .getTag ∈ targets f.body → GetTagLocalsDisjoint f

private theorem Kept.disjoint {f g : Fn} (k : Kept keep f g)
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

private theorem getTag_mem_of_target {m : Mod} {f : Fn} (valid : validateModule m = .ok ())
    (mem : f ∈ m.functions) (hit : .runtime .getTag ∈ targets f.body) :
    .getTag ∈ m.runtimeOperations := by
  have imports := (Renaming.imports_iff m).mp (Renaming.valid_shape valid).2.1
  rw [eq_of_beq imports.1]
  exact collectRuntimeOps_indexed mem ((target_occurs _ _ hit).2 []) (by simp)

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
          rw [hEq]; cases v with | mk nm => exact beq_self_eq_true nm⟩)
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

/-- Successful compilation supplies the scratch-local bounds at tag calls
in the prepared program. Only the last transfer from the front of the
linker back to the prepared body needs the unchanged-decrement condition. -/
theorem getTagCallersClean_of_compiled
    {p : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (ok : compileBinaryArtifact p entries = .ok art)
    (empty : art.source.initializers = #[])
    (rt : RuntimeOnly art.source)
    (unchanged : ∀ f ∈ (prepare art.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction f = f) :
    GetTagCallersClean (prepare art.source) := by
  obtain ⟨pMod, d, s, out, install, front, plan⟩ := compiled_plan ok
  obtain ⟨pInit, sub, _, rtP⟩ := installed_of_runtimeOnly (prepare_runtimeOnly rt) install
  obtain ⟨_, _, _, _, _, _, init, _⟩ := prepare_preserves_metadata art.source
  intro f mem calls
  obtain ⟨rest, first⟩ := getTag_first (art := art) entries
    (getTag_mem_of_target (valid_of_install install) mem calls)
  rw [first] at plan
  obtain ⟨g, atG, k⟩ := front.runtime_unchanged (pInit.trans (init empty)) (sub f mem)
    (Stability.prepared_stable_of_runtimeOnly (compileBinaryArtifact_source ok) rt mem) (by
      rw [Binary.RuntimeDecrementBridge.refineFunctionLocals_eq_self_of_no_refinement _
        (Binary.RuntimeDecrementBridge.availableCallSiteRewrites_no_refinement_of_runtimeOnly rtP _)]
      exact unchanged f mem)
  obtain ⟨_, _, _, valid⟩ := front
  apply k.disjoint
  apply getTagCallersClean_of_plan valid plan g atG
  rwa [k.body, subst_keep]

end FirTalos.Linker
