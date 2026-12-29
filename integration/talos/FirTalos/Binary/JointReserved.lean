import FirTalos.Binary.JointLink
import FirTalos.Binary.NatDecisionContract

/-!
# The callers of a table

Inline code uses scratch locals, and the linker refuses a caller that has one of their names. It asks this when it
runs the batch of the rewrite, so a call has to reach that batch. `late_calls_stay` is this fact: no earlier batch
replaces a call that a later one rewrites. `callers_apart` is the result for the source of the hosted module, and
`table_layout` puts the callers into the linking table.

Nothing here knows a family. The steps are those of the policy, and the rewrites are those that the steps have.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit
open Fir.Wasm.Symbol (binaryName)
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.NatDecisionContract
open FirTalos.Linker (subst subst_keep substOne keep andThen planCode persistentPlan bind_ok artifactFrontPolicy Front Free
  Kept Placed RoutedOf targets targetsOne)
open private applyStep applySteps applyPersistentPlan applyStepsPlanned isTailCallStep availableCallSiteRewrites
  rewriteFunctionBatch callSiteRewritesForStep callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open private preCacheSteps preCacheSteps_subset batch2Steps postBigNumericSteps artifactFrontPolicy_steps_split
  artifactFrontPolicy_phases preCache_steps_keeps planCode_of_codeSlots applyPersistentPlan_keeps_extImport
  cacheSets_keeps_extImport HasExtImport hasExtImport_of_install hasExtImport_of_front target_in_subst
  any_instructionCalls_of_mem_targets reserveLocals_disjoint_of_mem from FirTalos.Binary.NatDecisionContract
open private instructionCalls from Fir.Wasm.Emit.ResidentCallSite
open private list_mapM_getElem? from FirTalos.HostedBackend
open private compiled_plan getTag_first getTag_mem_of_target from FirTalos.Binary.GetTagPlacement
open private kept_disjoint from FirTalos.Binary.ExternalResolve

variable {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact} {R : FwModule}
  {Ext : Name → Prop}

/-! ## 1. The calls that the last batch rewrites -/

/-- The declaration `n` is not one of the two that the first batch replaces, and no part of a panic. -/
def Late (n : Name) : Prop :=
  n ≠ ResidentRuntime.getObjTagNatDeclaration ∧ n ≠ `UInt32.decEq ∧ n ≠ ResidentPanicReport.panicFunction.name

/-- A rewrite with scratch locals is that of the tag reader, which comes first of all, or it is in the last batch and
its call is late. -/
theorem rewrite_late {s : ResidentLinker.Step} (step : s ∈ (artifactFrontPolicy art entries).steps)
    {r : ResidentCallSite.Rewrite} (mem : r ∈ callSiteRewritesForStep s) :
    r.target = .runtime .getTag ∨ s ∈ batch2Steps ∧ ∃ n, r.target = .declaration n ∧ Late n := by
  have at_ : s ∈ (artifactFrontPolicy art entries).steps.toList := Array.mem_toList_iff.mpr step
  rw [artifactFrontPolicy_steps_split, List.mem_append, List.mem_append, List.mem_append] at at_
  have none (h : callSiteRewritesForStep s = #[]) : False := by rw [h] at mem; simp at mem
  rcases at_ with ((early | caches) | late) | tail
  · have which := preCacheSteps_subset _ s early
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left
      simp only [callSiteRewritesForStep, callSitePolicyForStep, ResidentRuntime.callSiteRewrites, List.mem_toArray,
        List.mem_singleton] at mem
      subst mem; rfl
    all_goals exact (none rfl).elim
  · cases List.mem_singleton.mp caches; exact (none rfl).elim
  · refine .inr ⟨Array.mem_toList_iff.mp late, ?_⟩
    simp only [batch2Steps, postBigNumericSteps, Array.toList_append, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at late
    rcases late with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact (none rfl).elim
      | simp only [callSiteRewritesForStep, callSitePolicyForStep, ResidentBigNumeric.callSiteRewrites,
          ResidentNatArithmetic.callSiteRewrites, ResidentArray.trustedCallSiteRewrites, ResidentNatShift.callSiteRewrites,
          ResidentUSize.callSiteRewrites, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at mem
    all_goals rcases mem with rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨_, rfl, by decide, by decide, by decide⟩
  · cases List.mem_singleton.mp tail; exact (none rfl).elim

/-- **The first batch and the step for the caches leave the late calls and their imports.** -/
theorem late_calls_stay {s a1 a2 : FwModule} {src : FwModule}
    (first : applyPersistentPlan (preCacheSteps src) s = .ok a1) (second : applyStep false .cacheSets a1 = .ok a2) :
    ∃ c : Linker.Code, (∀ f ∈ s.functions, Free f.name → ∃ g ∈ a2.functions, Kept c f g) ∧
      ∀ n, Late n → c (.declaration n) = [.call (.declaration n)] ∧ (HasExtImport s n → HasExtImport a2 n) := by
  let G : Maker := fun _ _ _ => False
  let D : RuntimeOp → Prop := fun _ => False
  have light : ∀ t ∈ preCacheSteps src, isTailCallStep t = false := by
    intro t mem
    have which := preCacheSteps_subset src t (Array.mem_toList_iff.mpr mem)
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨c1, one, stay1⟩ : ∃ c1, Stage G D s.functions.size s.functions a1.functions c1 ∧
      ∀ n, Late n → c1 (.declaration n) = [.call (.declaration n)] ∧ (HasExtImport s n → HasExtImport a1 n) := by
    rcases persistentPlan (preCacheSteps src) s a1 first with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact ⟨keep, .refl _ _, fun _ _ => ⟨rfl, id⟩⟩
    · refine ⟨planCode plan, plan_stage_of PlanInvariant.any [] (fun t mem => ⟨light t mem, fun _ h => h.elim⟩) trivial r _,
        fun n late => ⟨?_, fun there => applyPersistentPlan_keeps_extImport
          (fun p' run => (preCache_steps_keeps late.1 late.2.1 _ _ _ (preCacheSteps_subset src) run).2 there) there first⟩⟩
      rcases r.code (.declaration n) with same | ⟨i, l, target, block⟩
      · exact same
      · exact planCode_of_codeSlots r i l target block
          (preCache_steps_keeps late.1 late.2.1 _ _ _ (preCacheSteps_subset src) r.steps).1
  obtain ⟨c2, two, decl, _⟩ := cache_stage_marked (G := G) (D := D) (m := a1) (fun _ h => h.elim) second s.functions.size
  refine ⟨andThen c1 c2, fun f mem free => ?_, fun n late => ⟨?_, fun there =>
    cacheSets_keeps_extImport second ((stay1 n late).2 there)⟩⟩
  · obtain ⟨i, at_⟩ := Array.mem_iff_getElem?.mp mem
    obtain ⟨g, there, kept⟩ := (one.trans two).keeps i f (Array.getElem?_eq_some_iff.mp at_).1 at_ free.1
    exact ⟨g, Array.mem_of_getElem? there, kept⟩
  · rw [andThen, (stay1 n late).1, FirTalos.Linker.subst_single, substOne, decl n]

/-! ## 2. The functions of the routed source -/

/-- The linker starts with the functions of the routed source. The only thing to know of the imports is that no
function has the name of an external one. -/
theorem routed_keeps (ok : compileBinaryArtifact program entries = .ok art)
    (external : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → Ext n)
    (hier : ∀ n ∈ Renaming.externals art.source, ¬ ExternalNames.Flat n)
    (fresh : ∀ n, Ext n → ∀ f ∈ art.source.functions, n ≠ BinaryNames.reference art.source f.name)
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R)
    (unchanged : WarmUnchanged art entries) {p s : FwModule} {d : ResidentPanicReport.Descriptor}
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare art.source) = .ok (p, d))
    (front : Front (artifactFrontPolicy art entries) p s) :
    ∀ f ∈ R.functions, ∃ g ∈ s.functions, Kept keep f g := by
  obtain ⟨m, low, valid, _⟩ := Renaming.compiled_separate ok
  cases Except.ok.inj ((compileBinaryArtifact_source ok).symm.trans low)
  obtain ⟨p', d', _, Rp, install', _, routedOf, sub, _⟩ := Linker.compiled_routed_hier ok hier routed
  cases Except.ok.inj (install.symm.trans install')
  have rows := Routed.prepared_rows routed
  obtain ⟨Rp', routedOf', through⟩ := front.routed_unchanged
  cases routedOf.unique routedOf'
  intro f mem
  exact through f (sub f mem)
    (rows.stable valid (fun _ h => ExternalStability.prepared_stable_for low
      (fun i mem n key => external i mem n key) fresh h) f mem)
    (unchanged R routed p d install Rp routedOf f mem)

private theorem apart_kept {c : Linker.Code} {f g : FwFunction} {v : FVarId} (kept : Kept c f g)
    (clean : (∀ e ∈ g.params, e.1 ≠ v) ∧ ∀ e ∈ g.locals, e.1 ≠ v) :
    (∀ e ∈ f.params, e.1 ≠ v) ∧ ∀ e ∈ f.locals, e.1 ≠ v := by
  obtain ⟨extra, eq⟩ := kept.locals
  refine ⟨by rw [← kept.params]; exact clean.1, fun e mem => ?_⟩
  have slot : (e.1, e.2.valueType) ∈ FirTalos.Linker.slots g.locals := by
    rw [eq]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨e, Array.mem_toList_iff.mpr mem, rfl⟩)
  obtain ⟨w, at_, same⟩ := List.mem_map.mp slot
  rw [← (Prod.mk.inj same).1]
  exact clean.2 _ (Array.mem_toList_iff.mp at_)

/-- **A caller does not have the names of the scratch locals**, for every rewrite of the policy. -/
theorem callers_apart (ok : compileBinaryArtifact program entries = .ok art)
    (external : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → Ext n)
    (hier : ∀ n ∈ Renaming.externals art.source, ¬ ExternalNames.Flat n)
    (fresh : ∀ n, Ext n → ∀ f ∈ art.source.functions, n ≠ BinaryNames.reference art.source f.name)
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R)
    (unchanged : WarmUnchanged art entries) {n : Name} (row : ∃ i ∈ art.source.imports, i.key = .external n)
    {t : ResidentLinker.Step} (step : t ∈ (artifactFrontPolicy art entries).steps) {r : ResidentCallSite.Rewrite}
    (mem : r ∈ callSiteRewritesForStep t) (target : r.target = .declaration n) {v : FVarId}
    (local_ : v ∈ r.locals.map (·.1)) {f : FwFunction} (inside : f ∈ R.functions)
    (calls : .declaration n ∈ targets f.body) : (∀ e ∈ f.params, e.1 ≠ v) ∧ ∀ e ∈ f.locals, e.1 ≠ v := by
  obtain ⟨which, late⟩ : t ∈ batch2Steps ∧ Late n := by
    rcases rewrite_late step mem with tag | ⟨which, _, same, late⟩
    · rw [target] at tag; cases tag
    · rw [target] at same; cases same; exact ⟨which, late⟩
  obtain ⟨p, d, s, x, install, front, plan⟩ := compiled_plan ok
  obtain ⟨a1, a2, a3, first, second, third, _⟩ := artifactFrontPolicy_phases plan
  obtain ⟨c, through, stays⟩ := late_calls_stay first second
  obtain ⟨g, atG, one⟩ := routed_keeps ok external hier fresh routed unchanged install front f inside
  have rows := FirTalos.Routed.prepared_rows routed
  obtain ⟨h, atH, two⟩ := through g atG (by rw [one.name]; exact rows.free f inside)
  have callsH : .declaration n ∈ targets h.body := by
    rw [two.body]
    exact target_in_subst (stays n late).1 _ (by rw [one.body, subst_keep]; exact calls)
  have prepared : HasExtImport (BinaryNames.prepare art.source) n := by
    obtain ⟨i, at_, key⟩ := row
    rw [Renaming.prepare_eq, Renaming.renMod_eq]
    exact Array.any_eq_true'.mpr ⟨_, Array.mem_map.mpr ⟨i, at_, rfl⟩, by
      simp [Fir.Wasm.Import.declaration?, Renaming.renImport_key, key]⟩
  have imported := (stays n late).2 (hasExtImport_of_front front (hasExtImport_of_install late.2.2 install prepared))
  rcases persistentPlan batch2Steps a2 a3 third with ⟨empty, _⟩ | ⟨_, _, plan2⟩
  · simp [batch2Steps] at empty
  obtain ⟨_, mapped, _⟩ := plan2.functions
  obtain ⟨i, at_⟩ := Array.mem_iff_getElem?.mp atH
  obtain ⟨_, _, rewritten⟩ :=
    list_mapM_getElem? (CompiledAbi.mapM_at mapped) (index := i) (x := h) (by simpa using at_)
  unfold rewriteFunctionBatch at rewritten
  obtain ⟨_, reserved, _⟩ := bind_ok rewritten
  rw [plan2.sites] at reserved
  have known : r ∈ availableCallSiteRewrites batch2Steps a2 := by
    unfold availableCallSiteRewrites
    refine Array.mem_filter.mpr ⟨Array.mem_flatMap.mpr ⟨t, which, mem⟩, ?_⟩
    obtain ⟨i, at_, name⟩ := Array.any_eq_true'.mp imported
    rw [target]
    exact Array.contains_iff_mem.mpr (Array.mem_filterMap.mpr ⟨i, at_, beq_iff_eq.mp name⟩)
  have three := FirTalos.Linker.refineLocals_keeps (availableCallSiteRewrites batch2Steps a2) h
  obtain ⟨q, atQ, rfl⟩ := Array.mem_map.mp local_
  refine apart_kept one (apart_kept two (apart_kept three
    (reserveLocals_disjoint_of_mem (CompiledAbi.mapError_ok reserved) known ?_ q atQ)))
  rw [three.body, subst_keep, target]
  exact any_instructionCalls_of_mem_targets _ _ callsH

/-! ## 3. The linking table -/

/-- `WarmImports.layout` for a table: the callers, and that the code of every import falls through. -/
theorem table_layout {p s : FwModule} {d : ResidentPanicReport.Descriptor} {c : Linker.Code} {ρ : Nat → Nat} {g₀ : Nat}
    (ok : compileBinaryArtifact program entries = .ok art)
    (external : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → Ext n)
    (hier : ∀ n ∈ Renaming.externals art.source, ¬ ExternalNames.Flat n)
    (fresh : ∀ n, Ext n → ∀ f ∈ art.source.functions, n ≠ BinaryNames.reference art.source f.name)
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R)
    (unchanged : WarmUnchanged art entries) (placed : CoreCachePlaced entries art p s d c ρ g₀)
    (falls : ∀ f ∈ R.functions, ∀ t ∈ targets f.body, ∀ k, FirTalos.callIndex? R t = some k → k < R.imports.size → Linker.Falls (c t) ∧ c t ≠ []) :
    Linker.Layout R art.linked c ρ ∧ Linker.GetTagCallersClean R := by
  obtain ⟨m, low, valid, _⟩ := Renaming.compiled_separate ok
  cases Except.ok.inj ((compileBinaryArtifact_source ok).symm.trans low)
  have rows := Routed.prepared_rows routed
  constructor
  · have through := routed_keeps ok external hier fresh routed unchanged placed.install placed.front
    have step (f : FwFunction) (mem : f ∈ R.functions) : c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ art.linked.functions, g.name = f.name) → ∃ g ∈ art.linked.functions, Placed c ρ f g) := by
      obtain ⟨g, at_, kept⟩ := through f mem
      obtain ⟨stays, there⟩ := placed.shape g at_ (by rw [kept.name]; exact rows.free f mem)
      rw [kept.name] at stays there
      refine ⟨stays, fun found => ?_⟩
      obtain ⟨h, atH, hPlaced⟩ := there found
      exact ⟨h, atH, hPlaced.afterKeep kept⟩
    exact ⟨fun f mem => (step f mem).2, fun f mem => (step f mem).1,
      rows.emitted fun _ mem => FirTalos.Linker.Stability.prepared_emitted low mem, falls,
      (CompilerImports.compileBinaryArtifact_success_has_closed_encoded_module _ _ _ ok).1⟩
  obtain ⟨p', d', s', out, install, front, plan⟩ := compiled_plan ok
  have through := routed_keeps ok external hier fresh routed unchanged install front
  obtain ⟨_, _, _, validS⟩ := front
  intro f mem calls
  have has : .getTag ∈ (BinaryNames.prepare art.source).runtimeOperations := by
    cases rows.kind f mem with
    | base m0 => exact getTag_mem_of_target valid m0 calls
    | load name slot kind e body =>
      rw [body] at calls
      simp [CachedExport.loadBody, targets, targetsOne] at calls
    | evaluator f0 m0 y _ eq =>
      rw [eq] at calls
      exact getTag_mem_of_target valid m0 calls
  obtain ⟨g, gMem, kept⟩ := through f mem
  have hit : .runtime .getTag ∈ targets g.body := by
    rw [kept.body, subst_keep]
    exact calls
  obtain ⟨rest, first⟩ := getTag_first (art := art) entries has
  rw [first] at plan
  exact kept_disjoint kept (Linker.getTagCallersClean_of_plan validS plan g gMem hit)

end FirTalos.Linking.Joint
