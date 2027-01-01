import Fir.Compiler.LinkCoverage.ExtRuntimeSteps
import Fir.Compiler.LinkCoverage.BuilderChecks

/-! # The external-import frame preserves the first failed size check

The stand-in declarations change which bodies and imports are present.
The generated names, filtered rows, and operands of the size checks agree.
-/

namespace Fir.Compiler.LinkCoverageGeneral.FirstFailure

open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

open Lean Elab Command in
run_cmd do
  for (mod, decl) in [(`LiteralRefusal, `bindError), (`LiteralRefusal, `foldErrorAt),
                      (`ClosureRefusal, `internalSafe), (`FirstFailure,`step_iff)] do
    let ns ← getCurrNamespace
    let priv := mkPrivateNameCore (`Fir.Compiler.LinkCoverage ++ mod) (ns ++ decl)
    modifyEnv fun e => addAlias e (ns ++ decl) priv

private theorem pass {α β ε : Type} {x y : Except ε α} {f g : α → Except ε β} {e : ε}
    (fail : (x >>= f) = .error e)
    (same : y = x) (next : ∀ a, f a = .error e → g a = .error e) :
    (y >>= g) = .error e := by
  subst y
  cases x with
  | error => exact fail
  | ok a => exact next a fail

variable {fr : TagCoverage.Frame}
  {extImps : Array Fir.Wasm.Import} {skelSrc skelStubs : Array Function} {extBlocks : List Instruction}
  {pmA pmB : Fir.Wasm.Module} {k : TargetSizeLimit} {n : Nat}
  (hCtx : ExtPlan1Context extImps skelSrc skelStubs extBlocks)
  (hRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr pmA pmB)

include hCtx hRel

private theorem moveProjection (bad : NativeRejection .closureProjections pmB k n) :
    NativeRejection .closureProjections pmA k n := by
  obtain ⟨e,fail,hk⟩ := bad
  refine ⟨e,?_,hk⟩
  have recEq := extRel_any_fn_eq hCtx hRel (nm := ResidentRuntime.releasedBlockRecyclerName)
    (by decide +kernel)
  unfold ResidentRuntime.internalizeClosureProjections at fail ⊢
  have start {α β : Type} {f : Unit → Except α β} : (pure () >>= f) = f () := rfl
  simp only [rrValidateInput,rrValidateOutput,Bool.false_eq_true,↓reduceIte,start,
    hRel.rtEq,rrInstallClosureAppGlobals,Module.cacheGlobalCount,hRel.globEq,hRel.initEq] at fail ⊢
  cases sel : pmB.runtimeOperations.any rrIsClosureAppOp <;>
    simp only [sel,Bool.false_eq_true,↓reduceIte,recEq,hRel.rtEq] at fail ⊢
  all_goals
    refine pass fail rfl ?_
    intro bs h
    rcases bindError h with h | ⟨_,_,h⟩
    · exact (internalSafe _ _ hk h).elim
    cases h


private theorem moveMatch (bad : NativeRejection .closureMatches pmB k n) :
    NativeRejection .closureMatches pmA k n := by
  obtain ⟨e,fail,hk⟩ := bad
  refine ⟨e,?_,hk⟩
  have recEq := extRel_any_fn_eq hCtx hRel (nm := ResidentRuntime.releasedBlockRecyclerName)
    (by decide +kernel)
  have glob : rrExistingClosureAppGlobals pmA = rrExistingClosureAppGlobals pmB := by
    unfold rrExistingClosureAppGlobals Module.cacheGlobalCount
    simp only [hRel.globEq,hRel.initEq]
  obtain ⟨ia,ib⟩ := extRel_any_imp_eq hCtx hRel (nm := rrTakeClosureAppName) (by decide +kernel)
  have fn := extRel_any_fn_eq hCtx hRel (nm := rrTakeClosureAppName) (by decide +kernel)
  unfold ResidentRuntime.internalizeClosureMatches at fail ⊢
  have start {α β : Type} {f : Unit → Except α β} : (pure () >>= f) = f () := rfl
  simp only [rrValidateInput,rrValidateOutput,Bool.false_eq_true,↓reduceIte,start,
    hRel.rtEq,hRel.cdEq,hRel.cdescEq,hRel.expEq,glob,recEq,ia,ib,fn] at fail ⊢
  split at fail <;> rename_i empty
  · cases fail
  simp only [empty]
  refine pass fail rfl ?_
  intro g h
  split at h <;> rename_i fresh
  · cases h; simp [runtimeCheck] at hk
  simp only [fresh]
  refine pass h rfl ?_
  intro app bad
  refine pass bad rfl ?_
  intro bs err
  rcases bindError err with err | ⟨_,_,err⟩
  · exact (internalSafe _ _ hk err).elim
  cases err

private theorem moveNat (bad : NativeRejection .immediateNaturals pmB k n) :
    NativeRejection .immediateNaturals pmA k n := by
  obtain ⟨e,fail,hk⟩ := bad
  refine ⟨e,?_,hk⟩
  have alloc := extRel_any_fn_eq hCtx hRel (nm := ResidentAllocator.allocateName) (by decide +kernel)
  unfold ResidentLiteral.internalizeImmediateNaturals rlitInternalizeMatching at fail ⊢
  simp only [Bool.false_eq_true,↓reduceIte,hRel.memEq,hRel.rtEq,hRel.expEq,alloc] at fail ⊢
  split at fail
  case isFalse => cases fail; simp [literalCheck] at hk
  rename_i ha
  split at fail
  case isFalse => cases fail; simp [literalCheck] at hk
  rename_i hm
  simp only [ha,hm,↓reduceIte]
  refine pass fail (array_mapM_congr_except ?_) ?_
  · rintro ⟨op,ord⟩ hp
    have mem := mem_fst_of_mem_zipIdx (by simpa using hp)
    rw [List.mem_filter] at mem
    have pos : 1 ≤ coreFamilyOfName (rlitOpName ord op) := by
      cases op with
      | literal lit =>
        cases lit with
        | nat _ =>
          change 1 ≤ coreFamilyOfName (ResidentLiteral.naturalName ord)
          rw [coreFamilyOfName_natLit]; decide
        | _ => cases mem.2
      | _ => cases mem.2
    obtain ⟨ia,ib⟩ := extRel_any_imp_eq hCtx hRel pos
    have fn := extRel_any_fn_eq hCtx hRel pos
    dsimp only
    rw [ia,ib,fn]
  intro bs err
  rcases bindError err with err | ⟨_,_,err⟩
  · obtain ⟨b,_,fs,h⟩ := foldErrorAt err
    unfold rlitInstallBinding at h
    split at h
    · cases h; simp [literalCheck] at hk
    cases h
  cases err

private theorem movePartial (bad : NativeRejection .partialApplications pmB k n) :
    NativeRejection .partialApplications pmA k n := by
  obtain ⟨e,fail,hk⟩ := bad
  refine ⟨e,?_,hk⟩
  have alloc := extRel_any_fn_eq hCtx hRel (nm := ResidentAllocator.allocateName) (by decide +kernel)
  unfold ResidentClosureAllocation.internalizePartialApplications at fail ⊢
  simp only [Bool.false_eq_true,↓reduceIte,hRel.memEq,hRel.rtEq,hRel.cdEq,hRel.cdescEq,
    hRel.expEq,alloc] at fail ⊢
  split at fail
  case isFalse => cases fail; simp [closureCheck] at hk
  rename_i ha
  split at fail
  case isFalse => cases fail; simp [closureCheck] at hk
  rename_i hm
  simp only [ha,hm,↓reduceIte]
  refine pass fail (array_mapIdxM_congr_except ?_) ?_
  · intro ord _
    have pos : 1 ≤ coreFamilyOfName (ResidentClosureAllocation.partialApplicationName ord) := by
      rw [coreFamilyOfName_pap]; decide
    have fn := extRel_fnSet_contains_eq hCtx hRel
      (pmA.functions.size + (pmB.runtimeOperations.filter ResidentClosureAllocation.isPartialApplication).size)
      (pmB.functions.size + (pmB.runtimeOperations.filter ResidentClosureAllocation.isPartialApplication).size) pos
    rw [extRel_impSet_contains_false_left hCtx hRel pmA.imports.size pos,
      extRel_impSet_contains_false_right hCtx hRel pmB.imports.size pos,fn]
    · intro s imp; cases imp.declaration? <;> rfl
    · intro s imp; cases imp.declaration? <;> rfl
  intro bs err
  exact pass err rfl (fun _ h => nomatch h)


private theorem moveRelease (bad : NativeRejection .releases pmB k n) :
    NativeRejection .releases pmA k n := by
  obtain ⟨e,fail,hk⟩ := bad
  refine ⟨e,?_,hk⟩
  unfold ResidentRelease.internalizeReleases at fail ⊢
  simp only [Bool.false_eq_true,↓reduceIte,hRel.memEq,hRel.expEq,hRel.cdescEq] at fail ⊢
  split at fail
  case isFalse => cases fail; simp [releaseCheck] at hk
  rename_i hm
  simp only [hm,↓reduceIte]
  have hSpecId : ∀ (fs : Array Function), fs.map ResidentRelease.specializeCheckedDecrementFunction = fs := by
    intro fs; apply Array.ext (by simp)
    intro i _ _; simp [ResidentRelease.specializeCheckedDecrementFunction_eq]
  have hSpecCol : collectRuntimeOps pmA.functions = collectRuntimeOps pmB.functions := by
    rw [hRel.fnsA, hRel.fnsB]; exact extRel_collectRuntimeOps_eq fr hCtx hRel.probeB hRel.newFns
  have ⟨hExtA, hExtB⟩ := extRel_filter_ext_imps hCtx hRel
  have hSpecRel : ExtPlan1Rel extImps skelSrc skelStubs extBlocks fr
      (ResidentRelease.specializeCheckedDecrements pmA)
      (ResidentRelease.specializeCheckedDecrements pmB) :=
    ⟨hRel.probeB, hRel.newFns, (collectRuntimeOps pmB.functions).mapIdx runtimeImport,
      rtImpsAllRt_mapIdx _, hRel.probeName,
      hRel.probeSafe,
      by simp only [ResidentRelease.specializeCheckedDecrements, hSpecId, hRel.fnsB],
      by simp only [ResidentRelease.specializeCheckedDecrements, hSpecId, hRel.fnsA],
      by simp only [ResidentRelease.specializeCheckedDecrements, hSpecId, hExtB, Array.append_empty],
      by simp only [ResidentRelease.specializeCheckedDecrements, hSpecId, hSpecCol, hExtA],
      by simp only [ResidentRelease.specializeCheckedDecrements, hSpecId, hSpecCol],
      hRel.expEq, hRel.globEq, hRel.initEq, hRel.memEq, hRel.dataEq, hRel.cdEq, hRel.cdescEq⟩
  let sA := ResidentRelease.specializeCheckedDecrements pmA
  let sB := ResidentRelease.specializeCheckedDecrements pmB
  -- Compare reservedNames check on `pmA` vs `pmB` (`internalizeReleases` checks `reserved module`!)
  have hResEq : ∀ nm, 1 ≤ coreFamilyOfName nm → rrelReserved pmA nm = rrelReserved pmB nm := by
    intro nm hPos
    unfold rrelReserved
    have ⟨hIA, hIB⟩ := extRel_any_imp_eq hCtx hRel hPos
    have hFA := extRel_any_fn_eq hCtx hRel hPos
    rw [hIA, hIB, hFA, hRel.expEq]
  have hFindRes : ∀ (ls : List Name), (∀ nm ∈ ls, 1 ≤ coreFamilyOfName nm) →
      ls.find? (rrelReserved pmA) = ls.find? (rrelReserved pmB) := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons a tl ih =>
        intro hP; rw [List.find?_cons, List.find?_cons, hResEq a (hP a List.mem_cons_self)]
        cases rrelReserved pmB a with
        | true => rfl
        | false => exact ih fun x hx => hP x (List.mem_cons_of_mem _ hx)
  have hRecEq := extRel_any_fn_eq hCtx hSpecRel (nm := ResidentAllocator.recycleName) (by decide +kernel)
  rw [hSpecRel.rtEq]
  rw [hFindRes _ (fun nm hnm => by
    rcases List.mem_cons.mp hnm with rfl | hnm
    · have h12 : coreFamilyOfName ResidentRelease.releaseHeaderName = 12 := by decide +kernel
      omega
    · rcases List.mem_cons.mp hnm with rfl | hnm
      · have h12 : coreFamilyOfName ResidentRelease.decrementOnceName = 12 := by decide +kernel
        omega
      · rw [List.map_map] at hnm; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hnm
        dsimp only [Function.comp_def]; have := coreFamilyOfName_release p.2; omega), hRecEq]

  cases hF : ((ResidentRelease.releaseHeaderName :: ResidentRelease.decrementOnceName :: _).find? (rrelReserved pmB)) with
  | some nm => rw [hF] at fail; cases fail; simp [releaseCheck] at hk
  | none =>
    rw [hF] at fail; dsimp only at fail ⊢
    refine pass fail rfl ?_
    intro dec err
    exact pass err rfl (fun _ h => nomatch h)

theorem moveRejection {step : ResidentLinker.Step}
    (which : step ∈ #[ResidentLinker.Step.getTag, .isShared, .getObjTagNatAvailable,
      .readProjections, .allocator, .closureProjections, .closureMatches, .constructors,
      .immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters].toList)
    (bad : NativeRejection step pmB k n) : NativeRejection step pmA k n := by
  cases step with
  | closureProjections => exact moveProjection hCtx hRel bad
  | closureMatches => exact moveMatch hCtx hRel bad
  | immediateNaturals => exact moveNat hCtx hRel bad
  | partialApplications => exact movePartial hCtx hRel bad
  | releases => exact moveRelease hCtx hRel bad
  | cacheSets | stringLiterals => simp at which
  | _ => exact False.elim bad


omit hCtx hRel in
theorem checks_of_run {m out : Fir.Wasm.Module}
    (run : rlApplySteps false (coreSteps m) (runtimeSkeleton m) = .ok out) :
    FirstPlanChecks m := by
  intro before step after mid stage eq preOK _
  right
  intro k n bad
  have early : k ≠ .binaryBytes := by
    rintro rfl
    cases step <;> simp [NativeRejection, runtimeCheck,literalCheck,closureCheck,cacheCheck,releaseCheck] at bad
  rw [eq, TagCoverage.steps_append, preOK] at run
  change rlApplySteps false (step :: after) mid = .ok out at run
  rw [rlApplySteps,(step_iff (early := early)).mpr bad] at run
  cases run

end Fir.Compiler.LinkCoverageGeneral.FirstFailure
