import Fir.Compiler.LinkCoverage.ExtScalarBox
import Fir.Compiler.LinkCoverage.ExtBigNumeric

/-!
# Execution of the external steps on the rewrite probe

The scalar and numeric prefixes resolve declarations before the modular
family slots run. Each slot sees the remaining imports and a probe carrying
all the previously selected replacements.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage Internal

namespace Early

def remaining (xs : Array Fir.Wasm.Import) := afterNumeric (afterBox xs)

theorem later {s : ResidentLinker.Step} (hs : s ∈ plan2AllExtSteps) :
    SiteTable.rank .bigNumeric < SiteTable.rank s :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    (plan2AllExtSteps.all fun t => decide (SiteTable.rank .bigNumeric < SiteTable.rank t)) = true) s hs)

theorem lookup_noBox {d : Name} (h : lookup d = none) : d ≠ `UInt32.decEq := by
  rintro rfl
  unfold lookup at h
  split at h <;> simp [box] at h

variable {xs : Array Fir.Wasm.Import} {i : Fir.Wasm.Import} {d : Name}
  {suite : ExtFamilySuite} {s : ResidentLinker.Step} {f : OutOfLineExternalFamily}

theorem mem_box (hi : i ∈ xs.toList) (he : i.declaration? = some d) (hd : d ≠ `UInt32.decEq) :
    i ∈ (afterBox xs).toList := by
  simp [afterBox, hi, he, hd]

theorem keep (hi : i ∈ xs.toList) (he : i.declaration? = some d)
    (hs : s ∈ plan2AllExtSteps) (hf : suite.familyFor s = some f) (ho : f.ownsDecl d = true) :
    i ∈ (remaining xs).toList := by
  obtain ⟨nb, off, _⟩ := ExtFamilySuite.late_off hs hf ho
  rw [remaining, afterNumeric, Array.toList_filter, List.mem_filter]
  exact ⟨mem_box hi he nb, by simp only [he, off, Bool.not_false]⟩

theorem subset (hi : i ∈ (remaining xs).toList) : i ∈ xs.toList := by
  simp only [remaining, afterNumeric, afterBox, Array.toList_filter, List.mem_filter] at hi
  exact hi.1.1

theorem pending (r : ∀ imp ∈ xs.toList, ∀ n, imp.declaration? = some n → suite.Routed n imp.signature)
    (hi : i ∈ (remaining xs).toList) (he : i.declaration? = some d) :
    ∃ t ∈ plan2AllExtSteps, ∃ fam, suite.familyFor t = some fam ∧
        fam.ownsDecl d = true ∧ fam.expectedSig d = some i.signature := by
  have p := r i (subset hi) d he
  simp only [remaining, afterNumeric, afterBox, Array.toList_filter, List.mem_filter,
    he, bne_iff_ne, ne_eq, Option.some.injEq, Bool.not_eq_true'] at hi
  obtain ⟨t, ht, fam, hf, ho, eq, _⟩ := p.late hi.1.2 hi.2
  exact ⟨t, ht, fam, hf, ho, eq⟩

end Early

/-- Only string literals remain when step 16 runs. Each selected literal
still occurs in the source. -/
def StringPrefixChecks (m : Fir.Wasm.Module) (ext : Array Fir.Wasm.Import) : Prop :=
  let decls := ext.filterMap (·.declaration?)
  let probe := plan2ExtProbe m.runtimeOperations decls (fun _ => none) (fun _ => none)
  let initial := { m with functions := (m.functions.map fun f => { f with body := [] }).push probe }
  ∃ p, (∀ v kind, RuntimeOp.literal v kind ∈ m.runtimeOperations → BinarySource.HasLiteral p v) ∧
    FirstFailure.NoEarlyFailure p plan2Batch.toList initial

private theorem stringReady {m : Fir.Wasm.Module}
    (imps : m.imports = m.runtimeOperations.mapIdx runtimeImport)
    (mem : m.memory = some ResidentRuntime.residentMemory)
    (fns : ∀ f ∈ m.functions.toList, coreFamilyOfName f.name ≤ 18)
    (exps : ∀ e ∈ m.exports.toList, coreFamilyOfName e ≤ 18)
    (alloc : m.functions.any (·.name == ResidentAllocator.allocateName) = true) :
    FirstFailure.LiteralReady m ResidentLiteral.stringName := by
  refine ⟨alloc,mem,fun i => ⟨?_,?_,?_⟩⟩
  · rw [imps,Array.any_eq_false]
    intro j hj
    simp [runtimeImport,Import.declaration?]
  · rw [Array.any_eq_false]
    intro j hj eq
    have le := fns _ (Array.getElem_mem_toList hj)
    rw [beq_iff_eq.mp eq,coreFamilyOfName_strLit] at le
    omega
  · apply Bool.eq_false_iff.mpr
    intro hit
    have le := exps _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hit))
    rw [coreFamilyOfName_strLit] at le
    omega

/-- Run all 17 steps of `plan2Batch` on the probe module `pm0` for a post-Phase-B module `m3`
carrying routed external imports `extImps`. -/
theorem plan2_steps_ok_of_ext_suite
    (suite : ExtFamilySuite) (m3 : Fir.Wasm.Module) (extImps : Array Fir.Wasm.Import)
    (hMem : m3.memory = some ResidentRuntime.residentMemory)
    (hImps : m3.imports = m3.runtimeOperations.mapIdx runtimeImport ++ extImps)
    (hExtValid : ValidExtImps extImps)
    (hExtOwned : ∀ imp ∈ extImps.toList, ∀ d, imp.declaration? = some d →
      suite.Routed d imp.signature)
    (hRtNd : m3.runtimeOperations.toList.Nodup)
    (hFamFns : ∀ fn ∈ m3.functions.toList, coreFamilyOfName fn.name ≤ 14)
    (hNoSuiteHelpFn : ∀ fn ∈ m3.functions.toList, suite.reserved fn.name = false)
    (hFamExps : ∀ e ∈ m3.exports.toList, coreFamilyOfName e ≤ 14)
    (hNoSuiteHelpExp : ∀ e ∈ m3.exports.toList, suite.reserved e = false)
    (hExpsNd : m3.exports.toList.Nodup)
    (hAllOps : ∀ op ∈ m3.runtimeOperations.toList,
      (rsbRuntimeName? op).isSome = true ∨
      ((rfRuntimeName? op).isSome = true ∧ ∀ w o k, op ≠ .scalarProj w o k) ∨
      (ResidentLiteral.isStringLiteral op = true ∧
        ((ResidentLiteral.literalFunction 0 op).isOk = true ∨ StringPrefixChecks m3 extImps)))
    (hAllocIn : ∃ af ∈ m3.functions.toList, af.name = ResidentAllocator.allocateName)
    (hRecIn : ∃ rf ∈ m3.functions.toList, rf.name = ResidentAllocator.recycleName)
    (hOomIn : ∃ of_ ∈ m3.functions.toList, of_.name = ResidentAllocator.oomTrapName)
    (hIncIn : ∃ if_ ∈ m3.functions.toList, if_.name = ResidentReferenceCount.incrementOnceName)
    (hDecIn : ∃ df ∈ m3.functions.toList, df.name = ResidentRelease.decrementOnceName) :
    let skeletons3 := m3.functions.map fun f => { f with body := [] }
    let extDecls := extImps.filterMap (·.declaration?)
    let pm0 : Fir.Wasm.Module := {
      m3 with functions := skeletons3.push (plan2ExtProbe m3.runtimeOperations extDecls (fun _ => none) (fun _ => none)) }
    ∃ (pmEnd : Fir.Wasm.Module) (newFns : Array Function),
      rlApplySteps false plan2Batch.toList pm0 = .ok pmEnd ∧
      pmEnd.functions = skeletons3 ++ #[plan2ExtProbe m3.runtimeOperations extDecls (plan2Lookup m3.runtimeOperations) suite.dispatch] ++ newFns ∧
      pmEnd.runtimeOperations = #[] ∧
      pmEnd.imports = #[] ∧
      pmEnd.memory = some ResidentRuntime.residentMemory ∧
      pmEnd.globals = m3.globals ∧
      pmEnd.initializers = m3.initializers ∧
      pmEnd.closureDispatch = m3.closureDispatch ∧
      pmEnd.closureDescriptors = m3.closureDescriptors ∧
      pmEnd.dataSegments = m3.dataSegments ∧
      pmEnd.exports.toList.Nodup ∧
      (∀ e ∈ m3.exports.toList, e ∈ pmEnd.exports.toList) ∧
      (∀ e ∈ pmEnd.exports.toList, e ∈ m3.exports.toList ∨ e ∈ (newFns.map (·.name)).toList) ∧
      (newFns.map (·.name)).toList.Nodup ∧
      (∀ f ∈ newFns.toList, ∀ g ∈ m3.functions.toList, f.name ≠ g.name) ∧
      (∀ f ∈ newFns.toList,
        (1 ≤ coreFamilyOfName f.name ∨ (suite.reserved f.name = true ∧ BoundsOrigin f)) ∧
        coreFamilyOfName f.name ≤ 19 ∧
        (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧
        NoCacheGlobalAccessInInstrs m3.cacheGlobalCount f.body) ∧
      (∀ f ∈ plan2BigHelpers.toList, f ∈ newFns.toList) ∧
      (∀ op ∈ m3.runtimeOperations.toList,
        ∃ nm, plan2Lookup m3.runtimeOperations op = some nm ∧
          ∃ f ∈ newFns.toList, f.name = nm ∧ f.signature = op.signature) ∧
      (∀ imp ∈ extImps.toList, ∀ d, imp.declaration? = some d →
        ∃ nm, suite.dispatch d = some nm ∧
          ∃ f ∈ newFns.toList, f.name = nm ∧ f.signature = imp.signature) ∧
      (∀ (mFinal : Fir.Wasm.Module),
        CoreHelpersInModule mFinal →
        (∀ f ∈ mFinal.functions.toList, mFinal.checkIndex.callSignature? (.declaration f.name) = some f.signature) →
        (∀ f ∈ newFns.toList, f ∈ mFinal.functions.toList) →
        ∀ f ∈ newFns.toList, validateFunctionWithIndex mFinal.checkIndex mFinal f = .ok ()) := by
  intro skeletons3 extDecls pm0
  have hSkelEmpty : ∀ f ∈ skeletons3.toList, f.body = [] := by
    intro f hf; rw [Array.toList_map] at hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  have hSkelFam : ∀ f ∈ skeletons3.toList, coreFamilyOfName f.name ≤ 14 := by
    intro f hf; rw [Array.toList_map] at hf; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf; exact hFamFns g hg
  have hSkelNoHelp : ∀ f ∈ skeletons3.toList, suite.ownsHelper f.name = false := by
    intro f hf; rw [Array.toList_map] at hf; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf; exact (suite.unreserved (hNoSuiteHelpFn g hg)).1
  have hAnyFromSkel : ∀ (arr : Array Function) (nm : Name),
      (∃ f ∈ m3.functions.toList, f.name = nm) → (skeletons3 ++ arr).any (·.name == nm) = true := by
    intro arr nm ⟨f, hf, hEq⟩
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    have hi' : i < skeletons3.size := by simp [skeletons3]; exact hi
    exact Array.any_eq_true.mpr ⟨i, by simp; omega, by simp [Array.getElem_append_left hi', skeletons3, hAt, hEq]⟩
  have hProbeFam0 : coreFamilyOfName rlRewriteProbeName = 0 := by decide +kernel
  have hZero : ∀ d ∈ extDecls.toList, coreFamilyOfName d = 0 := by
    intro d hd
    rw [Array.toList_filterMap] at hd
    obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp hd
    exact (hExtOwned i hi _ he).safe.1
  let rem := Early.remaining extImps
  have hBoxValid : ValidExtImps (Early.afterBox extImps) := hExtValid.filter_subset _
  have hRemValid : ValidExtImps rem := hBoxValid.filter_subset _
  have hLate : ∀ i ∈ rem.toList, ∀ d, i.declaration? = some d →
      ∃ s ∈ plan2AllExtSteps, ∃ fam, suite.familyFor s = some fam ∧
        fam.ownsDecl d = true ∧ fam.expectedSig d = some i.signature :=
    fun _ hi _ he => Early.pending hExtOwned hi he
  have hLateInfo : ∀ i ∈ rem.toList, ∀ d, i.declaration? = some d →
      d ∈ extDecls.toList ∧ Early.lookup d = none ∧
      ∃ s ∈ plan2AllExtSteps, ∃ fam, suite.familyFor s = some fam ∧
        fam.ownsDecl d = true ∧ fam.expectedSig d = some i.signature := by
    intro i hi d he
    obtain ⟨s,hs,f,hf,ho,_⟩ := hLate i hi d he
    refine ⟨?_, (ExtFamilySuite.late_off hs hf ho).2.2, hLate i hi d he⟩
    rw [Array.toList_filterMap]; exact List.mem_filterMap.mpr ⟨i,Early.subset hi,he⟩
  have hAddNd : ∀ {α : Type} (xs : List α) (g : α → Name) (acc : Array Name),
      acc.toList.Nodup → (xs.foldl (fun es x => Fir.Wasm.addUnique es (g x)) acc).toList.Nodup := by
    intro α xs g; induction xs with
    | nil => intro acc h; exact h
    | cons hd tl ih =>
        intro acc h; rw [List.foldl_cons]; apply ih
        unfold Fir.Wasm.addUnique; split
        · exact h
        · rename_i hNC
          rw [Array.toList_push, List.nodup_append]
          refine ⟨h, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy hEq => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy; subst hEq
          exact hNC (Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hx))
  have hAddMem : ∀ {α : Type} (xs : List α) (g : α → Name) (acc : Array Name) (x : Name),
      x ∈ (xs.foldl (fun es a => Fir.Wasm.addUnique es (g a)) acc).toList →
      x ∈ acc.toList ∨ x ∈ xs.map g := by
    intro α xs g; induction xs with
    | nil => intro acc x hx; exact Or.inl hx
    | cons hd tl ih =>
        intro acc x hx; rw [List.foldl_cons] at hx
        rcases ih _ x hx with hA | hT
        · unfold Fir.Wasm.addUnique at hA; split at hA
          · exact Or.inl hA
          · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hA
            rcases hA with hA | rfl
            · exact Or.inl hA
            · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ hT)
  -- Step 1: `.scalarBoxesAvailable`
  obtain ⟨pm1, sbFns, hS1, hFns1, hRt1, hImp1, hMem1, hG1, hIn1, hCD1, hCDe1, hDS1,
      hExpEq1, hExpSub1, hExp15_1, hSbNd, hSbSpec, hSbBox, hSbHas⟩ :=
    Early.install_box suite m3 extImps hMem hImps hExtValid hExtOwned hNoSuiteHelpFn hNoSuiteHelpExp
      hRtNd hFamFns hFamExps
  have hSbFam : ∀ f ∈ sbFns.toList, coreFamilyOfName f.name ≤ 15 := fun f hf => (hSbSpec f hf).limit
  have hSbId : ∀ f ∈ sbFns.toList, rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f :=
    fun f hf => let h := (hSbSpec f hf).rewrites 0; ⟨h.1, h.2.1⟩
  have hSbNR : ∀ f ∈ sbFns.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x :=
    fun f hf => ((hSbSpec f hf).rewrites 0).2.2.1
  have hSbNC : ∀ f ∈ sbFns.toList, NoCacheGlobalAccessInInstrs m3.cacheGlobalCount f.body :=
    fun f hf => ((hSbSpec f hf).rewrites _).2.2.2
  have hSbFree : ∀ f ∈ sbFns.toList, ∀ s ∈ plan2AllExtSteps, ∀ fam, suite.familyFor s = some fam →
      fam.ownsHelper f.name ≠ true := by
    intro f hf s hs fam hF own
    have h := (suite.ownsHelper_iff _).mpr ⟨s, hs, fam, hF, own⟩
    rw [(hSbSpec f hf).free] at h; cases h
  have hFamFns1 : ∀ f ∈ pm1.functions.toList, coreFamilyOfName f.name ≤ 15 := by
    intro f hf; rw [hFns1] at hf
    simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hf
    rcases hf with (hSk | rfl) | hSb
    · exact Nat.le_succ_of_le (hSkelFam f hSk)
    · simp only [plan2ExtProbe]; omega
    · exact hSbFam f hSb
  -- Steps 2 & 3: `.numericAvailable`, `.bigNumeric`
  obtain ⟨pm2, pm3, hS2, hS3, hFns3, hRt3, hImp3, hMem3, hG3, hIn3, hCD3, hCDe3, hDS3,
      hExpEq3, hExpSub3, hExp17_3⟩ :=
    Early.install pm1 skeletons3 sbFns m3.runtimeOperations extDecls (Early.afterBox extImps)
      hFns1 hSkelEmpty hSbNR (fun f hf => (hSbSpec f hf).calls) hSbId hMem1 hImp1 hBoxValid
      (fun i hi d he => by
        rw [Early.afterBox, Array.toList_filter, List.mem_filter] at hi
        refine ⟨?_, (hExtOwned i hi.1 _ he).numeric⟩
        rw [Array.toList_filterMap]; exact List.mem_filterMap.mpr ⟨i, hi.1, he⟩)
      (fun d hd hn => by
        rw [Array.toList_filterMap] at hd
        obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp hd
        exact ⟨i, Early.mem_box hi he (Early.facts hn).noBox, he⟩) hZero
      hFamFns1 hExp15_1
      (by rw [hFns1, Array.append_assoc]; exact hAnyFromSkel _ _ hAllocIn)
      (by rw [hFns1, Array.append_assoc]; exact hAnyFromSkel _ _ hOomIn)
      (by rw [hFns1, Array.append_assoc]; exact hAnyFromSkel _ _ hDecIn)
  have hBigFacts := plan2BigHelpers_facts
  have hBigNR : ∀ f ∈ plan2BigHelpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := fun f hf x hx =>
    noRuntimeOp_of_bool x (List.all_eq_true.mp (List.all_eq_true.mp hBigFacts.2.2.2.1 f hf) x hx)
  have hBigNC : ∀ f ∈ plan2BigHelpers.toList, NoCacheGlobalAccessInInstrs m3.cacheGlobalCount f.body := fun f hf =>
    noCacheGlobal_of_noGlobalAccess m3.cacheGlobalCount f.body (List.all_eq_true.mp hBigFacts.2.2.2.2.1 f hf)
  have hBigFam : ∀ f ∈ plan2BigHelpers.toList, coreFamilyOfName f.name = 16 ∨ coreFamilyOfName f.name = 17 := fun f hf => by
    have hB := of_decide_eq_true (List.all_eq_true.mp hBigFacts.2.2.2.2.2.2.1 f hf); omega
  have hHasBigIn : ∀ (pre : Array Function) (p : Function),
      (∀ f ∈ plan2BigHelpers.toList, f ∈ pre.toList) →
      ∀ nm ∈ ResidentNumeric.helperNames.toList ++ ResidentBigNumeric.helperNames.toList,
        (skeletons3 ++ #[p] ++ pre).any (·.name == nm) = true := by
    intro pre p hSub nm hnm
    have hAnyBig : plan2BigHelpers.any (·.name == nm) = true := by
      rw [List.mem_append] at hnm
      rcases hnm with h1 | h2
      · rw [lcRnumHelperNamesEqLit] at h1; exact List.all_eq_true.mp hBigFacts.2.2.2.2.2.2.2.2.1 nm h1
      · rw [lcRbnHelperNamesEqLit] at h2; exact List.all_eq_true.mp hBigFacts.2.2.2.2.2.2.2.2.2.1 nm h2
    obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hAnyBig
    have hInPre := hSub _ (Array.getElem_mem_toList hi)
    obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hInPre)
    refine Array.any_eq_true.mpr ⟨(skeletons3 ++ #[p]).size + j, by simp; omega, ?_⟩
    simp only [Array.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hAt, hEq]
  have hNoUnbox8 : ∀ op ∈ (m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome)).toList, op ≠ .unbox .uint8 := by
    intro op hop hEq; subst hEq
    rw [Array.toList_filter, List.mem_filter] at hop; simp [rsbRuntimeName?] at hop
  have hUnboxSb : ∀ u, DemandUnbox u → ∀ f ∈ (sbFns ++ plan2BigHelpers).toList,
      f.name = u.name → f = u := by
    intro u hu f hf hNm
    rw [Array.toList_append, List.mem_append] at hf
    rcases hf with hSb | hBig
    · rcases hSbSpec f hSb with ⟨op, _, hOpNm, hFnOk, _⟩ | ⟨rfl, _⟩
      case inr =>
        have h := Early.box_zero
        rw [hNm, hu.family] at h; cases h
      rw [hNm] at hOpNm
      rcases hu with rfl | rfl
      · have he := rsbRuntimeName?_inj op (.unbox .uint8) _ hOpNm rfl
        subst op; exact (Except.ok.inj hFnOk).symm
      · have he := rsbRuntimeName?_inj op (.unbox .uint32) _ hOpNm rfl
        subst op; exact (Except.ok.inj hFnOk).symm
    · rcases hBigFam f hBig with h | h <;> rw [hNm, hu.family] at h <;> omega
  have hExpsNd3 : pm3.exports.toList.Nodup := by
    rw [hExpEq3, hExpEq1, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
    exact hAddNd _ id _ (hAddNd _ id _ (hAddNd _ Function.name _ hExpsNd))
  have hNoHelp3Fn : ∀ s ∈ plan2AllExtSteps, ∀ fam, suite.familyFor s = some fam →
      ∀ f ∈ pm3.functions.toList, fam.ownsHelper f.name = false := by
    intro s hs fam hF f hf
    rw [hFns3] at hf; simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hf
    cases hO : fam.ownsHelper f.name with
    | false => rfl
    | true =>
        exfalso
        have hD := fam.helperDisjoint f.name hO
        rcases hf with ((hSk | rfl) | hSb) | hBig
        · have hNS := hSkelNoHelp f hSk
          have hT : suite.ownsHelper f.name = true := (suite.ownsHelper_iff f.name).mpr ⟨s, hs, fam, hF, hO⟩
          rw [hT] at hNS; cases hNS
        · exact hD.2.1 rfl
        · exact hSbFree f hSb s hs fam hF hO
        · rcases hBigFam f hBig with h | h <;> omega
  have hNoHelp3Exp : ∀ s ∈ plan2AllExtSteps, ∀ fam, suite.familyFor s = some fam →
      ∀ e ∈ pm3.exports.toList, fam.ownsHelper e = false := by
    intro s hs fam hF e he
    cases hO : fam.ownsHelper e with
    | false => rfl
    | true =>
        exfalso
        have hZ := (fam.helperDisjoint e hO).1
        rw [hExpEq3, hExpEq1, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList] at he
        rcases hAddMem _ id _ e he with h2 | hRbn
        · rcases hAddMem _ id _ e h2 with h1 | hRnum
          · rcases hAddMem _ Function.name _ e h1 with h0 | hSb
            · have hNS := (suite.unreserved (hNoSuiteHelpExp e h0)).1
              have hT : suite.ownsHelper e = true := (suite.ownsHelper_iff e).mpr ⟨s, hs, fam, hF, hO⟩
              rw [hT] at hNS; cases hNS
            · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hSb; exact hSbFree f hf s hs fam hF hO
          · rw [List.map_id] at hRnum
            have hLit : e ∈ lcRnumHelperNamesLit := by rw [lcRnumHelperNamesEqLit] at hRnum; exact hRnum
            have h16 := of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
              (lcRnumHelperNamesLit.all fun n => decide (coreFamilyOfName n = 16)) = true) e hLit)
            omega
        · rw [List.map_id] at hRbn
          have hLit : e ∈ lcRbnHelperNamesLit := by rw [lcRbnHelperNamesEqLit] at hRbn; exact hRbn
          have h17 := of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
            (lcRbnHelperNamesLit.all fun n => decide (coreFamilyOfName n = 17)) = true) e hLit)
          omega
  -- Steps 4–5: `plan2PreFloatExtSteps`
  obtain ⟨pm5pre, extPreFns, hSPre, hFnsPre, hRtPre, hImpPre, hMemPre, hGPre, hInPre, hCDPre, hCDePre, hDSPre,
      hExpNdPre, hExpSubPre, hExpOrPre, hExtPreNd, hExtPreDisj, hExtPreSpec, hExtPreCov, hExtPreVal⟩ :=
    plan2_ext_steps_run suite plan2PreFloatExtSteps
      (fun s hs => List.mem_append_left _ hs) plan2PreFloatExtSteps_nodup
      (by simp [plan2PreFloatExtSteps, List.pairwise_cons, StringOrder]) (by decide +kernel)
      skeletons3 m3.runtimeOperations extDecls rsbRuntimeName? hSkelEmpty hRtNd hNoUnbox8
      (fun op hop hEq => by subst hEq; rw [Array.toList_filter, List.mem_filter] at hop; simp [rsbRuntimeName?] at hop)
      (fun hin => by simp [plan2PreFloatExtSteps] at hin)
      pm3 Early.lookup (sbFns ++ plan2BigHelpers) rem
      (fun s hs => Early.before_later _ (Early.later (List.mem_append_left _ hs)))
      (by simp [plan2PreFloatExtSteps])
      (by rw [hFns3, Array.append_assoc])
      (fun f hf => by rw [Array.toList_append, List.mem_append] at hf; exact hf.elim (hSbNR f) (hBigNR f))
      (fun f hf => by
        rw [Array.toList_append, List.mem_append] at hf
        rcases hf with hSb | hBig
        · exact (hSbSpec f hSb).calls
        · exact sb_big_flt_callsAllFir.2.1 f hBig)
      (hRt3.trans hRt1) hImp3 hMem3 hRemValid hLateInfo
      (fun d hd s hs fam hf ho => by
        rw [Array.toList_filterMap] at hd
        obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp hd
        have hall : s ∈ plan2AllExtSteps := List.mem_append_left _ hs
        exact ⟨(ExtFamilySuite.late_off hall hf ho).2.2, i, Early.keep hi he hall hf ho, he⟩)
      (fun s hs fam h f hf => SlotClear.fresh (hNoHelp3Fn s (List.mem_append_left _ hs) fam h f hf))
      (fun s hs fam h e he => SlotClear.fresh (hNoHelp3Exp s (List.mem_append_left _ hs) fam h e he))
      (by rw [hFns3, Array.append_assoc, Array.append_assoc]; exact hAnyFromSkel _ _ hAllocIn)
      (by rw [hFns3, Array.append_assoc, Array.append_assoc]; exact hAnyFromSkel _ _ hRecIn)
      (by rw [hFns3, Array.append_assoc, Array.append_assoc]; exact hAnyFromSkel _ _ hOomIn)
      (by rw [hFns3, Array.append_assoc, Array.append_assoc]; exact hAnyFromSkel _ _ hIncIn)
      (by rw [hFns3, Array.append_assoc, Array.append_assoc]; exact hAnyFromSkel _ _ hDecIn)
      (fun nm hnm => by
        rw [hFns3, Array.append_assoc]
        exact hHasBigIn (sbFns ++ plan2BigHelpers) _ (fun f hf => by rw [Array.toList_append, List.mem_append]; exact Or.inr hf)
          nm (List.mem_append_left _ hnm))
      (fun nm hnm => by
        rw [hFns3, Array.append_assoc]
        exact hHasBigIn (sbFns ++ plan2BigHelpers) _ (fun f hf => by rw [Array.toList_append, List.mem_append]; exact Or.inr hf)
          nm (List.mem_append_right _ hnm))
      hUnboxSb
      (fun u hu f hf hEq => by
        have h14 := hSkelFam f hf
        rw [hEq, hu.family] at h14; omega)
      sb_big_flt_callsAllFir.2.2.2.1 Early.fir (fun _ _ h => Early.lookup_noBox h)
  let preSlot (d : Name) : Option Name :=
    plan2PreFloatExtSteps.findSome? fun s => match suite.familyFor s with
      | some fam => if fam.ownsDecl d then some (fam.helperNameOf d) else none | none => none
  let preExtLookup (d : Name) : Option Name :=
    match preSlot d with | some n => some n | none => Early.lookup d
  let ownedPre (d : Name) : Bool :=
    plan2PreFloatExtSteps.any fun s => match suite.familyFor s with | some fam => fam.ownsDecl d | none => false
  let remExtAfterPre := rem.filter (fun imp => match imp.declaration? with | some d => !ownedPre d | none => true)
  have hFnsPre' : pm5pre.functions = skeletons3 ++ #[plan2ExtProbe m3.runtimeOperations extDecls rsbRuntimeName? preExtLookup] ++
      (sbFns ++ plan2BigHelpers ++ extPreFns) := by
    rw [hFnsPre, Array.append_assoc]; rfl
  have hExtPreFam17 : ∀ f ∈ extPreFns.toList, coreFamilyOfName f.name ≤ 17 := by
    intro f hf
    rcases (hExtPreSpec f hf).1 with ⟨_, _, fam, _, hO⟩ | hU
    · have := (fam.helperDisjoint f.name hO).1; omega
    · rw [hU.family]; decide
  have hFamFnsPre : ∀ f ∈ pm5pre.functions.toList, coreFamilyOfName f.name ≤ 17 := by
    intro f hf; rw [hFnsPre'] at hf
    simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hf
    rcases hf with (hSk | rfl) | ((hSb | hBig) | hEP)
    · have := hSkelFam f hSk; omega
    · simp only [plan2ExtProbe]; omega
    · have := hSbFam f hSb; omega
    · rcases hBigFam f hBig with h | h <;> omega
    · exact hExtPreFam17 f hEP
  have hFamExpsPre : ∀ e ∈ pm5pre.exports.toList, coreFamilyOfName e ≤ 17 := by
    intro e he; rcases hExpOrPre e he with hOld | hNew
    · exact hExp17_3 e hOld
    · rw [Array.toList_map] at hNew; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hNew; exact hExtPreFam17 f hf
  -- Step 6: `.floatAvailable`
  have hNoSproj3 : ∀ op ∈ m3.runtimeOperations.toList, ∀ w o k, op ≠ .scalarProj w o k := by
    intro op hop w o k hEq
    rcases hAllOps op hop with h1 | h2 | h3
    · rw [hEq] at h1; simp [rsbRuntimeName?] at h1
    · exact h2.2 w o k hEq
    · rw [hEq] at h3; simp [ResidentLiteral.isStringLiteral] at h3
  obtain ⟨pm6, fltFns, hS6, hFns6, hRt6, hImp6, hMem6, hG6, hIn6, hCD6, hCDe6, hDS6,
      hExpEq6, hExpSub6, hExp18_6, hFltNd, hFltSpec, hFltHas⟩ :=
    plan2_step_float_ext pm5pre skeletons3 (sbFns ++ plan2BigHelpers ++ extPreFns)
      m3.runtimeOperations extDecls preExtLookup remExtAfterPre hRtNd hFnsPre' hSkelEmpty
      (fun f hf => by
        simp only [Array.toList_append, List.mem_append] at hf
        rcases hf with (hSb | hBig) | hEP
        · exact hSbNR f hSb
        · exact hBigNR f hBig
        · exact (hExtPreSpec f hEP).2.1)
      (hRtPre.trans (hRt3.trans hRt1)) (hRtPre ▸ hImpPre) (hRemValid.filter_subset _)
      (fun imp himp d hD => by
        rw [Array.toList_filter, List.mem_filter] at himp
        exact hZero d (hLateInfo imp himp.1 d hD).1)
      hMemPre hFamFnsPre hFamExpsPre
      (by rw [hFnsPre', Array.append_assoc]; exact hAnyFromSkel _ _ hAllocIn)
      (by rw [hFnsPre']
          exact hHasBigIn (sbFns ++ plan2BigHelpers ++ extPreFns) _
            (fun f hf => by simp only [Array.toList_append, List.mem_append]; exact Or.inl (Or.inr hf))
            _ (List.mem_append_left _ (by decide +kernel)))
      (fun op hop => hNoSproj3 op (by rw [hRtPre, hRt3, hRt1, Array.toList_filter, List.mem_filter] at hop; exact hop.1))
  let rtLookup4 : RuntimeOp → Option Name := fun op =>
    match rsbRuntimeName? op with | some nm => some nm | none => rfRuntimeName? op
  have hFltFam : ∀ f ∈ fltFns.toList, coreFamilyOfName f.name = 18 := fun f hf => by
    obtain ⟨_, _, _, _, hFam, _, _⟩ := hFltSpec f hf; exact hFam
  have hFltNR : ∀ f ∈ fltFns.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := fun f hf => by
    obtain ⟨_, _, _, _, _, hNR, _⟩ := hFltSpec f hf; exact hNR
  have hFltNC : ∀ f ∈ fltFns.toList, NoCacheGlobalAccessInInstrs m3.cacheGlobalCount f.body := fun f hf => by
    have hCG : pm5pre.cacheGlobalCount = m3.cacheGlobalCount := by simp [Module.cacheGlobalCount, hInPre, hIn3, hIn1]
    obtain ⟨_, _, _, _, _, _, hNC⟩ := hFltSpec f hf
    rw [← hCG]; exact hNC
  have hExpsNd6 : pm6.exports.toList.Nodup := by
    rw [hExpEq6, ← Array.foldl_toList]; exact hAddNd _ Function.name _ (hExpNdPre hExpsNd3)
  have hRt6EqFilt : pm6.runtimeOperations = m3.runtimeOperations.filter (fun op => !(rtLookup4 op).isSome) := by
    rw [hRt6]; apply Array.ext'; rw [Array.toList_filter, Array.toList_filter]
    congr 1; funext op; simp only [rtLookup4]
    cases rsbRuntimeName? op <;> cases rfRuntimeName? op <;> rfl
  -- Steps 7–15: `plan2PostFloatExtSteps`
  obtain ⟨pm15, extPostFns, hSPost, hFnsPost, hRtPost, hImpPost, hMemPost, hGPost, hInPost, hCDPost, hCDePost, hDSPost,
      hExpNdPost, hExpSubPost, hExpOrPost, hExtPostNd, hExtPostDisj, hExtPostSpec, hExtPostCov, hExtPostVal⟩ :=
    plan2_ext_steps_run suite plan2PostFloatExtSteps
      (fun s hs => List.mem_append_right _ hs) plan2PostFloatExtSteps_nodup
      (by simp [plan2PostFloatExtSteps, List.pairwise_cons, StringOrder]) (by decide +kernel)
      skeletons3 m3.runtimeOperations extDecls rtLookup4 hSkelEmpty hRtNd
      (fun op hop hEq => by subst hEq; rw [Array.toList_filter, List.mem_filter] at hop; simp [rtLookup4, rsbRuntimeName?] at hop)
      (fun op hop hEq => by subst hEq; rw [Array.toList_filter, List.mem_filter] at hop; simp [rtLookup4, rsbRuntimeName?] at hop)
      (fun _ op hop => by
        rw [Array.toList_filter, List.mem_filter] at hop
        cases hs : rsbRuntimeName? op <;> cases hf : rfRuntimeName? op <;> simp [rtLookup4, hs, hf] at hop ⊢)
      pm6 preExtLookup (sbFns ++ plan2BigHelpers ++ extPreFns ++ fltFns) remExtAfterPre
      (by
        intro u hu t ht r hr active
        obtain ⟨d, eq⟩ := SiteTable.all_decl _ (SiteTable.group_sub ht hr)
        have on := ((SiteTable.enabled_iff eq).mp active).2
        cases slot : preSlot d with
        | none =>
          have known := Early.before_later extDecls (Early.later (List.mem_append_right _ hu)) t ht r hr
          apply known
          apply (SiteTable.enabled_iff eq).mpr
          exact ⟨((SiteTable.enabled_iff eq).mp active).1, by simpa [preExtLookup, slot] using on⟩
        | some n =>
          obtain ⟨s, hs, gate⟩ := list_findSome?_eq_some_mem slot
          cases hf : suite.familyFor s with
          | none => rw [hf] at gate; cases gate
          | some fam =>
            rw [hf] at gate
            cases ho : fam.ownsDecl d with
            | false => simp [ho] at gate
            | true =>
              have same := ((suite.declClean s fam (List.mem_append_left _ hs) hf d ho).2.2.2.2.2.2.2.2.2
                t (SiteTable.stages_sub ht) r hr eq).1.trans (suite.stepMatches _ _ hf)
              rw [same]
              have ord : plan2AllExtSteps.Pairwise (fun a b => SiteTable.rank a < SiteTable.rank b) :=
                by decide +kernel
              exact (List.pairwise_append.mp ord).2.2 s hs u hu)
      (by
        intro _ imp hi eq
        simp only [remExtAfterPre, Array.toList_filter, List.mem_filter, eq] at hi
        obtain ⟨s, hs, fam, hf, ho, _⟩ := hLate imp hi.1 _ eq
        have atArithmetic : ResidentLinker.Step.natArithmeticAvailable = s := by
          have cert := (suite.declClean s fam hs hf _ ho).2.2.2.2.2.2.2.2.2
          have mem : InlineProof.modRewrite ∈
              (rlCallSiteRewritesForStep .natArithmeticAvailable).toList := by
            change InlineProof.modRewrite ∈ [InlineProof.landRewrite, InlineProof.modRewrite, InlineProof.mulRewrite]
            simp
          exact (cert .natArithmeticAvailable (by decide +kernel) _ mem rfl).1.trans
            (suite.stepMatches _ _ hf)
        have used : ownedPre ResidentNatMod.declaration = true :=
          List.any_eq_true.mpr ⟨s, by rw [← atArithmetic]; decide +kernel, by rw [hf]; exact ho⟩
        simp [used] at hi)
      (by rw [hFns6, Array.append_assoc]; rfl)
      (fun f hf => by
        simp only [Array.toList_append, List.mem_append] at hf
        rcases hf with ((hSb | hBig) | hEP) | hFlt
        · exact hSbNR f hSb
        · exact hBigNR f hBig
        · exact (hExtPreSpec f hEP).2.1
        · exact hFltNR f hFlt)
      (fun f hf => by
        simp only [Array.toList_append, List.mem_append] at hf
        rcases hf with ((hSb | hBig) | hEP) | hFlt
        · exact (hSbSpec f hSb).calls
        · exact sb_big_flt_callsAllFir.2.1 f hBig
        · exact (hExtPreSpec f hEP).2.2.2.1
        · obtain ⟨op, hop, _, hFnOk, _, _, _⟩ := hFltSpec f hFlt
          exact sb_big_flt_callsAllFir.2.2.1 op f (hNoSproj3 op (by rw [hRtPre, hRt3, hRt1, Array.toList_filter, List.mem_filter] at hop; exact hop.1)) hFnOk)
      hRt6EqFilt hImp6 hMem6 (hRemValid.filter_subset _)
      (fun imp himp d hD => by
        simp only [remExtAfterPre, Array.toList_filter, List.mem_filter, hD] at himp
        have hNotPre : ownedPre d = false := Bool.not_eq_true _ |>.mp (by simpa using himp.2)
        have hPreNone : preSlot d = none := by
          rw [List.findSome?_eq_none_iff]; intro u hu
          cases hFU : suite.familyFor u with
          | none => rfl
          | some fU =>
              have hF : fU.ownsDecl d = false := by
                cases hB : fU.ownsDecl d with
                | false => rfl
                | true =>
                    have hT : ownedPre d = true := List.any_eq_true.mpr ⟨u, hu, by rw [hFU]; exact hB⟩
                    rw [hT] at hNotPre; cases hNotPre
              simp [hF]
        obtain ⟨hd, early, rest⟩ := hLateInfo imp himp.1 d hD
        exact ⟨hd, by simp only [preExtLookup, hPreNone, early], rest⟩)
      (fun d hd s hs fam hF hO => by
        rw [Array.toList_filterMap] at hd; obtain ⟨imp, himp, hD⟩ := List.mem_filterMap.mp hd
        have hNotPre : ownedPre d = false := by
          cases hB : ownedPre d with
          | false => rfl
          | true =>
              obtain ⟨u, hu, hU⟩ := List.any_eq_true.mp hB
              cases hFU : suite.familyFor u with
              | none => rw [hFU] at hU; cases hU
              | some fU =>
                  rw [hFU] at hU
                  have hNe : u ≠ s := plan2Pre_disj_post hu hs
                  have hFalse := suite.disjDecls u s fU fam (List.mem_append_left _ hu) (List.mem_append_right _ hs) hNe hFU hF d hU
                  rw [hFalse] at hO; cases hO
        have hPreNone : preSlot d = none := by
          rw [List.findSome?_eq_none_iff]; intro u hu
          cases hFU : suite.familyFor u with
          | none => rfl
          | some fU =>
              have hNe : u ≠ s := plan2Pre_disj_post hu hs
              have hFalse := suite.disjDecls s u fam fU (List.mem_append_right _ hs) (List.mem_append_left _ hu) (Ne.symm hNe) hF hFU d hO
              simp [hFalse]
        have hall : s ∈ plan2AllExtSteps := List.mem_append_right _ hs
        refine ⟨by simp only [preExtLookup, hPreNone, (ExtFamilySuite.late_off hall hF hO).2.2],
          imp, ?_, hD⟩
        simp only [remExtAfterPre, Array.toList_filter, List.mem_filter, hD, hNotPre]
        exact ⟨Early.keep himp hD hall hF hO, rfl⟩)
      (fun s hs fam hF f hf => by
        apply SlotClear.fresh
        rw [hFns6] at hf; simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hf
        cases hO : fam.ownsHelper f.name with
        | false => rfl
        | true =>
            exfalso; have hD := fam.helperDisjoint f.name hO
            rcases hf with ((hSk | rfl) | ((hSb | hBig) | hEP)) | hFlt
            · have hNS := hSkelNoHelp f hSk
              have hT : suite.ownsHelper f.name = true := (suite.ownsHelper_iff f.name).mpr ⟨s, List.mem_append_right _ hs, fam, hF, hO⟩
              rw [hT] at hNS; cases hNS
            · exact hD.2.1 rfl
            · exact hSbFree f hSb s (List.mem_append_right _ hs) fam hF hO
            · rcases hBigFam f hBig with h | h <;> omega
            · rcases (hExtPreSpec f hEP).1 with ⟨u, hu, fU, hFU, hOU⟩ | hU
              · have hNe : u ≠ s := plan2Pre_disj_post hu hs
                have hFalse := suite.disjHelpers u s fU fam (List.mem_append_left _ hu) (List.mem_append_right _ hs) hNe hFU hF f.name hOU |>.resolve_right (fun o => o.not_pre hu)
                rw [hFalse] at hO; cases hO
              · have hZ := hD.1; rw [hU.family] at hZ; cases hZ
            · have := hFltFam f hFlt; omega)
      (fun s hs fam hF e he => by
        apply SlotClear.fresh
        cases hO : fam.ownsHelper e with
        | false => rfl
        | true =>
            exfalso; have hZ := (fam.helperDisjoint e hO).1
            rw [hExpEq6, ← Array.foldl_toList] at he
            rcases hAddMem _ Function.name _ e he with hPre | hFlt
            · rcases hExpOrPre e hPre with h3 | hEP
              · have hF3 := hNoHelp3Exp s (List.mem_append_right _ hs) fam hF e h3
                rw [hF3] at hO; cases hO
              · rw [Array.toList_map] at hEP; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hEP
                rcases (hExtPreSpec f hf).1 with ⟨u, hu, fU, hFU, hOU⟩ | hU
                · have hNe : u ≠ s := plan2Pre_disj_post hu hs
                  have hFalse := suite.disjHelpers u s fU fam (List.mem_append_left _ hu) (List.mem_append_right _ hs) hNe hFU hF f.name hOU |>.resolve_right (fun o => o.not_pre hu)
                  rw [hFalse] at hO; cases hO
                · rw [hU.family] at hZ; cases hZ
            · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hFlt; have := hFltFam f hf; omega)
      (by rw [hFns6, Array.append_assoc, Array.append_assoc]; exact hAnyFromSkel _ _ hAllocIn)
      (by rw [hFns6, Array.append_assoc, Array.append_assoc]; exact hAnyFromSkel _ _ hRecIn)
      (by rw [hFns6, Array.append_assoc, Array.append_assoc]; exact hAnyFromSkel _ _ hOomIn)
      (by rw [hFns6, Array.append_assoc, Array.append_assoc]; exact hAnyFromSkel _ _ hIncIn)
      (by rw [hFns6, Array.append_assoc, Array.append_assoc]; exact hAnyFromSkel _ _ hDecIn)
      (fun nm hnm => by
        rw [hFns6, Array.append_assoc]
        exact hHasBigIn (sbFns ++ plan2BigHelpers ++ extPreFns ++ fltFns) _
          (fun f hf => by simp only [Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inr hf)))
          nm (List.mem_append_left _ hnm))
      (fun nm hnm => by
        rw [hFns6, Array.append_assoc]
        exact hHasBigIn (sbFns ++ plan2BigHelpers ++ extPreFns ++ fltFns) _
          (fun f hf => by simp only [Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inr hf)))
          nm (List.mem_append_right _ hnm))
      (fun u hu f hf hNm => by
        simp only [Array.toList_append, List.mem_append] at hf
        rcases hf with (hCore | hEP) | hFlt
        · exact hUnboxSb u hu f (by simpa only [Array.toList_append, List.mem_append] using hCore) hNm
        · rcases (hExtPreSpec f hEP).1 with ⟨_, _, fam, _, hO⟩ | hU
          · have hZ := (fam.helperDisjoint f.name hO).1
            rw [hNm, hu.family] at hZ; cases hZ
          · exact hU.unique hu hNm
        · have h18 := hFltFam f hFlt
          rw [hNm, hu.family] at h18; omega)
      (fun u hu f hf hEq => by
        have h14 := hSkelFam f hf
        rw [hEq, hu.family] at h14; omega)
      (fun op nm hL => by
        dsimp only [rtLookup4] at hL
        cases hRsb : rsbRuntimeName? op with
        | some v => rw [hRsb] at hL; exact sb_big_flt_callsAllFir.2.2.2.1 op nm (hRsb.trans hL)
        | none =>
            rw [hRsb] at hL
            by_cases hSp : ∃ w o k, op = .scalarProj w o k
            · obtain ⟨w, o, k, rfl⟩ := hSp
              unfold rfRuntimeName? at hL
              cases k <;> simp at hL
              subst hL
              simp only [ResidentFloat.scalarProjectionName, ResidentRuntime.scalarReadName,
                isFirSimpleName, hasPrefix, Name.mkSimple, String.toList_append, toString,
                List.isPrefixOf_iff_prefix]
              exact ⟨"sproj_".toList ++ _, rfl⟩
            · exact sb_big_flt_callsAllFir.2.2.2.2 op nm (fun w o k hEq => hSp ⟨w, o, k, hEq⟩) hL)
      (fun d nm hL => by
        cases slot : preSlot d with
        | none =>
          exact Early.fir d nm (by simpa only [preExtLookup, slot] using hL)
        | some name =>
          have eq : name = nm := by simpa only [preExtLookup, slot, Option.some.injEq] using hL
          subst nm
          obtain ⟨s, hs, hFS⟩ := list_findSome?_eq_some_mem slot
          cases hF : suite.familyFor s with
          | none => rw [hF] at hFS; cases hFS
          | some fam =>
              rw [hF] at hFS
              cases hO : fam.ownsDecl d with
              | false => simp [hO] at hFS
              | true =>
                  simp only [hO, ↓reduceIte, Option.some.injEq] at hFS; subst hFS
                  exact (fam.helperDisjoint _ (fam.helperOfOwned d hO).1).2.2.2.2.2.2.2.2.2.2)
      (fun d _ he => by
        apply Early.lookup_noBox
        cases slot : preSlot d <;> simp only [preExtLookup, slot] at he
        · exact he
        · cases he)
  -- The remaining slots have now consumed their whole import slice.
  have hPostLookupEq : (fun d => match plan2PostFloatExtSteps.findSome? (fun s => match suite.familyFor s with
        | some fam => if fam.ownsDecl d then some (fam.helperNameOf d) else none | none => none) with
      | some nm => some nm | none => preExtLookup d) = suite.dispatch := by
    funext d; unfold ExtFamilySuite.dispatch ExtFamilySuite.helperNameOf? plan2AllExtSteps
    rw [List.findSome?_append]
    cases hPre : preSlot d with
    | some nm =>
        have hPostNone : plan2PostFloatExtSteps.findSome? (fun s => match suite.familyFor s with
            | some fam => if fam.ownsDecl d then some (fam.helperNameOf d) else none | none => none) = none := by
          rw [List.findSome?_eq_none_iff]; intro s2 hs2
          obtain ⟨s1, hs1, hS1⟩ := list_findSome?_eq_some_mem hPre
          cases hF1 : suite.familyFor s1 with
          | none => rw [hF1] at hS1; cases hS1
          | some fam1 =>
              rw [hF1] at hS1
              cases hO1 : fam1.ownsDecl d with
              | false => simp [hO1] at hS1
              | true =>
                  cases hF2 : suite.familyFor s2 with
                  | none => rfl
                  | some fam2 =>
                      have hNe : s1 ≠ s2 := plan2Pre_disj_post hs1 hs2
                      have hFalse := suite.disjDecls s1 s2 fam1 fam2 (List.mem_append_left _ hs1) (List.mem_append_right _ hs2) hNe hF1 hF2 d hO1
                      simp [hFalse]
        have hp := hPre
        dsimp only [preSlot] at hp
        erw [hPostNone, hp, Option.some_or]
        simp only [preExtLookup, hPre]
    | none =>
        have hp := hPre
        dsimp only [preSlot] at hp
        erw [hp, Option.none_or]
        simp only [preExtLookup, hPre]
        cases plan2PostFloatExtSteps.findSome? (fun s => match suite.familyFor s with
            | some fam => if fam.ownsDecl d then some (fam.helperNameOf d) else none | none => none) <;> rfl
  have hRemEmpty : remExtAfterPre.filter (fun imp => match imp.declaration? with
      | some d => !(plan2PostFloatExtSteps.any fun s => match suite.familyFor s with | some fam => fam.ownsDecl d | none => false)
      | none => true) = #[] := by
    rw [Array.filter_eq_empty_iff]; intro imp himp
    simp only [remExtAfterPre, Array.mem_filter] at himp
    obtain ⟨d, _, hK, _, _, _⟩ := hRemValid.allExternal imp (Array.mem_toList_iff.mpr himp.1)
    have hD : imp.declaration? = some d := by simp [Import.declaration?, hK]
    obtain ⟨s, hs, fam, hF, hO, _⟩ := hLate imp (Array.mem_toList_iff.mpr himp.1) d hD
    simp only [hD] at himp ⊢
    rcases List.mem_append.mp hs with hPre | hPost
    · have hT : ownedPre d = true := List.any_eq_true.mpr ⟨s, hPre, by rw [hF]; exact hO⟩
      rw [hT] at himp; simp at himp
    · have hT : (plan2PostFloatExtSteps.any fun s => match suite.familyFor s with | some fam => fam.ownsDecl d | none => false) = true :=
        List.any_eq_true.mpr ⟨s, hPost, by rw [hF]; exact hO⟩
      simp [hT]
  have hImpPostClean : pm15.imports = pm15.runtimeOperations.mapIdx runtimeImport := by
    erw [hImpPost, hRemEmpty, Array.append_empty, hRtPost]
  have hFnsPost' : pm15.functions = skeletons3 ++ #[plan2ExtProbe m3.runtimeOperations extDecls rtLookup4 suite.dispatch] ++
      (sbFns ++ plan2BigHelpers ++ extPreFns ++ fltFns ++ extPostFns) := by
    erw [hFnsPost, hPostLookupEq, Array.append_assoc]
  have hExtPostFam18 : ∀ f ∈ extPostFns.toList, coreFamilyOfName f.name ≤ 18 := by
    intro f hf
    rcases (hExtPostSpec f hf).1 with ⟨_, _, fam, _, hO⟩ | hU
    · have := (fam.helperDisjoint f.name hO).1; omega
    · rw [hU.family]; decide
  have hFamFns15 : ∀ f ∈ pm15.functions.toList, coreFamilyOfName f.name ≤ 18 := by
    intro f hf; rw [hFnsPost'] at hf
    simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hf
    rcases hf with (hSk | rfl) | (((hSb | hBig) | hEP) | hFlt) | hEPost
    · have := hSkelFam f hSk; omega
    · simp only [plan2ExtProbe]; omega
    · have := hSbFam f hSb; omega
    · rcases hBigFam f hBig with h | h <;> omega
    · have := hExtPreFam17 f hEP; omega
    · have := hFltFam f hFlt; omega
    · exact hExtPostFam18 f hEPost
  have hFamExps15 : ∀ e ∈ pm15.exports.toList, coreFamilyOfName e ≤ 18 := by
    intro e he; rcases hExpOrPost e he with hOld | hNew
    · exact hExp18_6 e hOld
    · rw [Array.toList_map] at hNew; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hNew; exact hExtPostFam18 f hf
  have hRt15Str : pm15.runtimeOperations = m3.runtimeOperations.filter ResidentLiteral.isStringLiteral := by
    rw [hRtPost, hRt6]; apply Array.ext'; rw [Array.toList_filter, Array.toList_filter]
    have go : ∀ (xs : List RuntimeOp), (∀ op ∈ xs, op ∈ m3.runtimeOperations.toList) →
        xs.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome) =
        xs.filter ResidentLiteral.isStringLiteral := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons a tl ih =>
          intro hSub; simp only [List.filter_cons]
          have hP : (!(rsbRuntimeName? a).isSome && !(rfRuntimeName? a).isSome) = ResidentLiteral.isStringLiteral a := by
            rcases hAllOps a (hSub a List.mem_cons_self) with h1 | h2 | h3
            · cases a with
              | box sk rk => cases sk <;> cases rk <;> simp [rsbRuntimeName?, ResidentLiteral.isStringLiteral] at h1 ⊢
              | unbox sk => cases sk <;> simp [rsbRuntimeName?, ResidentLiteral.isStringLiteral] at h1 ⊢
              | _ => simp [rsbRuntimeName?] at h1
            · cases a with
              | box sk rk => cases sk <;> cases rk <;> simp [rsbRuntimeName?, rfRuntimeName?, ResidentLiteral.isStringLiteral] at h2 ⊢
              | unbox sk => cases sk <;> simp [rsbRuntimeName?, rfRuntimeName?, ResidentLiteral.isStringLiteral] at h2 ⊢
              | scalarProj w o k => exact absurd rfl (h2.2 w o k)
              | _ => simp [rfRuntimeName?] at h2
            · cases a with
              | literal l r => simp only [h3.1]; cases l <;> simp [rsbRuntimeName?, rfRuntimeName?]
              | _ => simp [ResidentLiteral.isStringLiteral] at h3
          rw [hP, ih fun x hx => hSub x (List.mem_cons_of_mem _ hx)]
    exact go m3.runtimeOperations.toList (fun _ h => h)
  have hSplit : plan2Batch.toList =
      [.scalarBoxesAvailable, .numericAvailable, .bigNumeric] ++
      plan2PreFloatExtSteps ++
      plan2PostFloatExtSteps ++ [.stringLiterals, .fallbacksAvailable] := rfl
  have hApp : ∀ (l1 l2 : List ResidentLinker.Step) (a b c : Fir.Wasm.Module),
      rlApplySteps false l1 a = .ok b → rlApplySteps false l2 b = .ok c →
      rlApplySteps false (l1 ++ l2) a = .ok c := by
    intro l1; induction l1 with
    | nil => intro l2 a b c h1 h2; simp [rlApplySteps, pure, Except.pure] at h1; subst h1; exact h2
    | cons hd tl ih =>
        intro l2 a b c h1 h2; rw [List.cons_append]
        simp only [rlApplySteps] at h1 ⊢
        obtain ⟨m', hHd, hTl⟩ := except_bind_eq_ok h1
        rw [hHd]; simp only [Bind.bind, Except.bind]; exact ih l2 m' b c hTl h2
  have h123 : rlApplySteps false [.scalarBoxesAvailable, .numericAvailable, .bigNumeric] pm0 = .ok pm3 := by
    unfold rlApplySteps; rw [hS1]; dsimp only [Bind.bind, Except.bind]
    unfold rlApplySteps; rw [hS2]; dsimp only [Bind.bind, Except.bind]
    unfold rlApplySteps; rw [hS3]; dsimp only [Bind.bind, Except.bind]
    unfold rlApplySteps; rfl
  have h6post : rlApplySteps false plan2PostFloatExtSteps pm5pre = .ok pm15 := by
    unfold plan2PostFloatExtSteps at hSPost ⊢
    rw [rlApplySteps, hS6, ← rlApplySteps]
    exact hSPost
  have ready := stringReady hImpPostClean hMemPost hFamFns15 hFamExps15
    (by rw [hFnsPost', Array.append_assoc]; exact hAnyFromSkel _ _ hAllocIn)
  have noRefusal (checks : StringPrefixChecks m3 extImps) :
      FirstFailure.NoRefusal .stringLiterals pm15 := by
    obtain ⟨p,src,no⟩ := checks
    intro k n bad
    have hit := FirstFailure.literalExceeds (p := p) (.inr rfl) (by
      intro v kind mem
      rw [hRt15Str] at mem
      exact src v kind (Array.mem_filter.mp mem).1) bad
    exact no k n ⟨_,_,_,pm15,hSplit,hApp _ _ _ _ _ (hApp _ _ _ _ _ h123 hSPre) h6post,bad⟩ hit
  -- Step 16: `.stringLiterals`
  obtain ⟨pm16, strFns, hS16, hFns16, hRt16, hImp16, hMem16, hG16, hIn16, hCD16, hCDe16, hDS16,
      hExpEq16, hExpSub16, hExp19_16, hStrNd, hStrSpec, hStrHas⟩ :=
    plan2_step_stringLiterals_ext pm15 skeletons3 (sbFns ++ plan2BigHelpers ++ extPreFns ++ fltFns ++ extPostFns)
      m3.runtimeOperations extDecls suite.dispatch hRtNd hFnsPost' hSkelEmpty
      (fun f hf => by
        simp only [Array.toList_append, List.mem_append] at hf
        rcases hf with (((hSb | hBig) | hEP) | hFlt) | hEPost
        · exact hSbNR f hSb
        · exact hBigNR f hBig
        · exact (hExtPreSpec f hEP).2.1
        · exact hFltNR f hFlt
        · exact (hExtPostSpec f hEPost).2.1)
      hRt15Str
      (fun op hop => by
        rcases hAllOps op hop with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2.1)
        · refine .inr (.inr ⟨h3.1,?_⟩)
          rcases h3.2 with good | checks
          · exact good
          apply FirstFailure.stringBound ready (noRefusal checks) _ h3.1
          rw [hRt15Str]
          exact Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp hop,h3.1⟩)
      hImpPostClean hMemPost hFamFns15 hFamExps15
      (by rw [hFnsPost', Array.append_assoc]; exact hAnyFromSkel _ _ hAllocIn)
  have hStrFam : ∀ f ∈ strFns.toList, coreFamilyOfName f.name = 19 := fun f hf => by
    obtain ⟨_, _, _, _, _, _, hFam, _, _⟩ := hStrSpec f hf; exact hFam
  have hStrNR : ∀ f ∈ strFns.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := fun f hf => by
    obtain ⟨_, _, _, _, _, _, _, hNR, _⟩ := hStrSpec f hf; exact hNR
  have hStrNC : ∀ f ∈ strFns.toList, NoCacheGlobalAccessInInstrs m3.cacheGlobalCount f.body := fun f hf => by
    have hCG : pm15.cacheGlobalCount = m3.cacheGlobalCount := by simp [Module.cacheGlobalCount, hInPost, hIn6, hInPre, hIn3, hIn1]
    obtain ⟨_, _, _, _, _, _, _, _, hNC⟩ := hStrSpec f hf
    rw [← hCG]; exact hNC
  -- Step 17: `.fallbacksAvailable` (no-op since `pm16.imports = #[]`)
  have hS17 : rlApplyStep false .fallbacksAvailable pm16 = .ok pm16 := by
    unfold rlApplyStep rlTransform ResidentFallback.internalizeAvailable
    have hF : ResidentFallback.externalDeclarations.filter (fun d => pm16.imports.any (·.declaration? == some d)) = #[] := by
      rw [hImp16]; simp
    simp [hF, pure, Except.pure, Except.mapError]
  -- Combine all 17 steps!
  have hStepsAll : rlApplySteps false plan2Batch.toList pm0 = .ok pm16 := by
    rw [hSplit]
    have h1617 : rlApplySteps false [.stringLiterals, .fallbacksAvailable] pm15 = .ok pm16 := by
      unfold rlApplySteps; rw [hS16]; dsimp only [Bind.bind, Except.bind]
      unfold rlApplySteps; rw [hS17]; dsimp only [Bind.bind, Except.bind]
      unfold rlApplySteps; rfl
    exact hApp _ _ _ _ _ (hApp _ _ _ _ _ (hApp _ _ _ _ _ h123 hSPre) h6post) h1617
  let newFns : Array Function := sbFns ++ plan2BigHelpers ++ extPreFns ++ fltFns ++ extPostFns ++ strFns
  -- Nodup & disjointness of `newFns`
  have hDisjHelp : ∀ (a b : Array Function), (∀ x ∈ a.toList, ∀ y ∈ b.toList, x.name ≠ y.name) →
      ∀ x ∈ (a.map (·.name)).toList, ∀ y ∈ (b.map (·.name)).toList, x ≠ y := by
    intro a b h x hx y hy; rw [Array.toList_map] at hx hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
    exact h f hf g hg
  have hNewFnsNd : (newFns.map (·.name)).toList.Nodup := by
    have h12 : ((sbFns ++ plan2BigHelpers).map (·.name)).toList.Nodup := by
      rw [Array.map_append, Array.toList_append, List.nodup_append]
      exact ⟨hSbNd, hBigFacts.2.2.2.2.2.1, hDisjHelp sbFns plan2BigHelpers fun f hf g hg hEq => by
        have h15 := hSbFam f hf; rcases hBigFam g hg with h | h <;> rw [← hEq] at h <;> omega⟩
    have h123 : ((sbFns ++ plan2BigHelpers ++ extPreFns).map (·.name)).toList.Nodup := by
      rw [Array.map_append, Array.toList_append, List.nodup_append]
      refine ⟨h12, hExtPreNd, hDisjHelp _ extPreFns fun f hf g hg hEq => ?_⟩
      have hIn3 : f ∈ pm3.functions.toList := by
        rw [hFns3, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append]
        rw [Array.toList_append, List.mem_append] at hf
        rcases hf with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
      exact hExtPreDisj g hg f hIn3 hEq.symm
    have h1234 : ((sbFns ++ plan2BigHelpers ++ extPreFns ++ fltFns).map (·.name)).toList.Nodup := by
      rw [Array.map_append, Array.toList_append, List.nodup_append]
      refine ⟨h123, hFltNd, hDisjHelp _ fltFns fun f hf g hg hEq => ?_⟩
      have h18 := hFltFam g hg
      have h17 := hFamFnsPre f (by rw [hFnsPre', Array.toList_append, List.mem_append]; exact Or.inr hf)
      rw [hEq, h18] at h17; omega
    have h12345 : ((sbFns ++ plan2BigHelpers ++ extPreFns ++ fltFns ++ extPostFns).map (·.name)).toList.Nodup := by
      rw [Array.map_append, Array.toList_append, List.nodup_append]
      refine ⟨h1234, hExtPostNd, hDisjHelp _ extPostFns fun f hf g hg hEq => ?_⟩
      have hIn6 : f ∈ pm6.functions.toList := by
        rw [hFns6, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append]
        rw [Array.toList_append, List.mem_append] at hf
        rcases hf with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
      exact hExtPostDisj g hg f hIn6 hEq.symm
    show ((sbFns ++ plan2BigHelpers ++ extPreFns ++ fltFns ++ extPostFns ++ strFns).map (·.name)).toList.Nodup
    rw [Array.map_append, Array.toList_append, List.nodup_append]
    refine ⟨h12345, hStrNd, hDisjHelp _ strFns fun f hf g hg hEq => ?_⟩
    have h19 := hStrFam g hg
    have h18 := hFamFns15 f (by rw [hFnsPost', Array.toList_append, List.mem_append]; exact Or.inr hf)
    rw [hEq, h19] at h18; omega
  have hNewDisjM3 : ∀ f ∈ newFns.toList, ∀ g ∈ m3.functions.toList, f.name ≠ g.name := by
    intro f hf g hg hEq
    have hG14 := hFamFns g hg
    simp only [newFns, Array.toList_append, List.mem_append] at hf
    rcases hf with ((((hSb | hBig) | hEP) | hFlt) | hEPost) | hStr
    · rcases hSbSpec f hSb with ⟨_,_,_,_,h⟩ | ⟨rfl,_⟩
      · rw [hEq] at h; omega
      · exact (suite.unreserved (hNoSuiteHelpFn g hg)).2 hEq.symm
    · rcases hBigFam f hBig with h | h <;> (rw [hEq] at h; omega)
    · exact hExtPreDisj f hEP { g with body := [] }
        (by rw [hFns3]; simp only [Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨g, hg, rfl⟩)))) hEq
    · have := hFltFam f hFlt; rw [hEq] at this; omega
    · exact hExtPostDisj f hEPost { g with body := [] }
        (by rw [hFns6]; simp only [Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inl (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨g, hg, rfl⟩)))) hEq
    · have := hStrFam f hStr; rw [hEq] at this; omega
  refine ⟨pm16, newFns, hStepsAll, by rw [hFns16]; simp [newFns, Array.append_assoc], hRt16, hImp16, hMem16,
    by rw [hG16, hGPost, hG6, hGPre, hG3, hG1],
    by rw [hIn16, hInPost, hIn6, hInPre, hIn3, hIn1],
    by rw [hCD16, hCDPost, hCD6, hCDPre, hCD3, hCD1],
    by rw [hCDe16, hCDePost, hCDe6, hCDePre, hCDe3, hCDe1],
    by rw [hDS16, hDSPost, hDS6, hDSPre, hDS3, hDS1],
    by rw [hExpEq16, ← Array.foldl_toList]; exact hAddNd _ Function.name _ (hExpNdPost hExpsNd6),
    fun e he => hExpSub16 e (hExpSubPost e (hExpSub6 e (hExpSubPre e (hExpSub3 e (hExpSub1 e he))))),
    ?_, hNewFnsNd, hNewDisjM3, ?_, ?_, ?_, ?_, ?_⟩
  · -- Export origins: `m3.exports` or `newFns.map (·.name)`
    intro e he
    have hOfNew : ∀ f ∈ newFns.toList, f.name = e → e ∈ (newFns.map (·.name)).toList := fun f hf hNm => by
      rw [Array.toList_map]; exact List.mem_map.mpr ⟨f, hf, hNm⟩
    rw [hExpEq16, ← Array.foldl_toList] at he
    rcases hAddMem _ Function.name _ e he with h15 | hStr
    · rcases hExpOrPost e h15 with h6 | hEPost
      · rw [hExpEq6, ← Array.foldl_toList] at h6
        rcases hAddMem _ Function.name _ e h6 with hPre | hFlt
        · rcases hExpOrPre e hPre with h3 | hEP
          · rw [hExpEq3, hExpEq1, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList] at h3
            rcases hAddMem _ id _ e h3 with h2 | hRbn
            · rcases hAddMem _ id _ e h2 with h1 | hRnum
              · rcases hAddMem _ Function.name _ e h1 with h0 | hSb
                · exact Or.inl h0
                · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hSb
                  exact Or.inr (hOfNew f (by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hf))))) rfl)
              · rw [List.map_id] at hRnum
                have hLit : e ∈ lcRnumHelperNamesLit := by rw [lcRnumHelperNamesEqLit] at hRnum; exact hRnum
                obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp (List.all_eq_true.mp hBigFacts.2.2.2.2.2.2.2.2.1 e hLit)
                exact Or.inr (hOfNew plan2BigHelpers[i] (by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Array.getElem_mem_toList hi)))))) (beq_iff_eq.mp hEq))
            · rw [List.map_id] at hRbn
              have hLit : e ∈ lcRbnHelperNamesLit := by rw [lcRbnHelperNamesEqLit] at hRbn; exact hRbn
              obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp (List.all_eq_true.mp hBigFacts.2.2.2.2.2.2.2.2.2.1 e hLit)
              exact Or.inr (hOfNew plan2BigHelpers[i] (by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Array.getElem_mem_toList hi)))))) (beq_iff_eq.mp hEq))
          · rw [Array.toList_map] at hEP; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hEP
            exact Or.inr (hOfNew f (by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hf)))) rfl)
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hFlt
          exact Or.inr (hOfNew f (by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inr hf))) rfl)
      · rw [Array.toList_map] at hEPost; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hEPost
        exact Or.inr (hOfNew f (by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inr hf)) rfl)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hStr
      exact Or.inr (hOfNew f (by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inr hf) rfl)
  · -- Per-helper invariants
    intro f hf; simp only [newFns, Array.toList_append, List.mem_append] at hf
    rcases hf with ((((hSb | hBig) | hEP) | hFlt) | hEPost) | hStr
    · refine ⟨?_, Nat.le_trans (hSbFam f hSb) (by decide), hSbNR f hSb, hSbNC f hSb⟩
      rcases hSbSpec f hSb with ⟨_,_,_,_,h⟩ | ⟨rfl,_⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by simp [ExtFamilySuite.reserved, ResidentScalarBox.uint32DecEqFunction], Early.box_bounds⟩
    · rcases hBigFam f hBig with h | h <;> exact ⟨Or.inl (by omega), by omega, hBigNR f hBig, hBigNC f hBig⟩
    · obtain ⟨hK, hNR, hNG, _, hBounds⟩ := hExtPreSpec f hEP
      refine ⟨?_, by have := hExtPreFam17 f hEP; omega, hNR, noCacheGlobal_of_noGlobalAccess _ _ hNG⟩
      rcases hK with ⟨u, hu, fam, hFU, hOU⟩ | hU
      · exact Or.inr ⟨by rw [ExtFamilySuite.reserved, Bool.or_eq_true]; exact .inl ((suite.ownsHelper_iff f.name).mpr ⟨u, List.mem_append_left _ hu, fam, hFU, hOU⟩), hBounds⟩
      · exact Or.inl (by rw [hU.family]; decide)
    · have h18 := hFltFam f hFlt; exact ⟨Or.inl (by omega), by omega, hFltNR f hFlt, hFltNC f hFlt⟩
    · obtain ⟨hK, hNR, hNG, _, hBounds⟩ := hExtPostSpec f hEPost
      refine ⟨?_, by have := hExtPostFam18 f hEPost; omega, hNR, noCacheGlobal_of_noGlobalAccess _ _ hNG⟩
      rcases hK with ⟨u, hu, fam, hFU, hOU⟩ | hU
      · exact Or.inr ⟨by rw [ExtFamilySuite.reserved, Bool.or_eq_true]; exact .inl ((suite.ownsHelper_iff f.name).mpr ⟨u, List.mem_append_right _ hu, fam, hFU, hOU⟩), hBounds⟩
      · exact Or.inl (by rw [hU.family]; decide)
    · have h19 := hStrFam f hStr; exact ⟨Or.inl (by omega), by omega, hStrNR f hStr, hStrNC f hStr⟩
  · -- `plan2BigHelpers ⊆ newFns`
    intro f hf; simp only [newFns, Array.toList_append, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf))))
  · -- Runtime op coverage
    intro op hop; unfold plan2Lookup
    cases hRsb : rsbRuntimeName? op with
    | some nm =>
        obtain ⟨fn, hFn, hNm, hSig⟩ := hSbHas op hop nm hRsb
        exact ⟨nm, rfl, fn, by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hFn)))), hNm, hSig⟩
    | none =>
        cases hRf : rfRuntimeName? op with
        | some nm =>
            have hInPre : op ∈ pm5pre.runtimeOperations.toList := by
              rw [hRtPre, hRt3, hRt1, Array.toList_filter, List.mem_filter]; exact ⟨hop, by simp [hRsb]⟩
            obtain ⟨fn, hFn, hNm, hSig⟩ := hFltHas op hInPre nm hRf
            exact ⟨nm, rfl, fn, by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inr hFn)), hNm, hSig⟩
        | none =>
            have hInS : op ∈ (m3.runtimeOperations.filter ResidentLiteral.isStringLiteral).toList := by
              rw [← hRt15Str, hRtPost, hRt6, Array.toList_filter, List.mem_filter]; exact ⟨hop, by simp [hRsb, hRf]⟩
            obtain ⟨fn, hFn, hNm, hSig⟩ := hStrHas op (hRt15Str.symm ▸ hInS)
            have hIdxEq : pm15.runtimeOperations.toList.idxOf op =
                (m3.runtimeOperations.filter ResidentLiteral.isStringLiteral).toList.idxOf op := by rw [hRt15Str]
            refine ⟨ResidentLiteral.stringName ((m3.runtimeOperations.filter ResidentLiteral.isStringLiteral).toList.idxOf op),
              ?_, fn, by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inr hFn, hIdxEq ▸ hNm, hSig⟩
            have hInS' : op ∈ m3.runtimeOperations ∧ ResidentLiteral.isStringLiteral op = true := by simpa [Array.toList_filter] using hInS
            simp [hInS']
  · -- External import coverage
    intro imp himp d hD
    rcases hExtOwned imp himp d hD with ⟨s, hs, fam, hF, hO, _⟩ | ⟨num, sig⟩ | ⟨rfl, _, sig⟩
    case inr.inl =>
      obtain ⟨fn,hf,hn,hsig⟩ := ((Early.facts num).provider _ sig).2
      refine ⟨_, suite.dispatch_numeric num, fn, ?_, hn, hsig⟩
      simp only [newFns, Array.toList_append, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf))))
    case inr.inr =>
      refine ⟨_, suite.dispatch_box, ResidentScalarBox.uint32DecEqFunction, ?_, rfl, Early.box_signature.trans sig⟩
      simp only [newFns, Array.toList_append, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hSbBox imp himp hD)))))
    have inRem := Early.keep himp hD hs hF hO
    rcases List.mem_append.mp hs with hPre | hPost
    · have hOwnPre : ownedPre d = true := List.any_eq_true.mpr ⟨s, hPre, by rw [hF]; exact hO⟩
      obtain ⟨nm, hNmPre, fn, hFn, hFnNm, hFnSig⟩ := hExtPreCov imp inRem d hD hOwnPre
      have hNmEq : suite.dispatch d = some nm := by
        unfold ExtFamilySuite.dispatch ExtFamilySuite.helperNameOf? plan2AllExtSteps
        dsimp only at hNmPre
        rw [List.findSome?_append, hNmPre]; rfl
      exact ⟨nm, hNmEq, fn, by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hFn))), hFnNm, hFnSig⟩
    · have hNotPre : ownedPre d = false := by
        cases hB : ownedPre d with
        | false => rfl
        | true =>
            obtain ⟨u, hu, hU⟩ := List.any_eq_true.mp hB
            cases hFU : suite.familyFor u with
            | none => rw [hFU] at hU; cases hU
            | some fU =>
                rw [hFU] at hU
                have hNe : u ≠ s := plan2Pre_disj_post hu hPost
                have hFalse := suite.disjDecls u s fU fam (List.mem_append_left _ hu) (List.mem_append_right _ hPost) hNe hFU hF d hU
                rw [hFalse] at hO; cases hO
      have himpPre : imp ∈ remExtAfterPre.toList := by
        simp only [remExtAfterPre, Array.toList_filter, List.mem_filter, hD, hNotPre]; exact ⟨inRem, rfl⟩
      have hOwnPost : (plan2PostFloatExtSteps.any fun st => match suite.familyFor st with | some f => f.ownsDecl d | none => false) = true :=
        List.any_eq_true.mpr ⟨s, hPost, by rw [hF]; exact hO⟩
      obtain ⟨nm, hNmPost, fn, hFn, hFnNm, hFnSig⟩ := hExtPostCov imp himpPre d hD hOwnPost
      have hNmEq : suite.dispatch d = some nm := by
        dsimp only at hNmPost
        erw [← congrFun hPostLookupEq d, hNmPost]
      exact ⟨nm, hNmEq, fn, by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inr hFn), hFnNm, hFnSig⟩
  · -- Validation of every helper in `newFns`
    intro mFinal hCore hIdxF hNewIn f hf
    simp only [newFns, Array.toList_append, List.mem_append] at hf
    rcases hf with ((((hSb | hBig) | hEP) | hFlt) | hEPost) | hStr
    · rcases hSbSpec f hSb with ⟨op, _, _, hFnOk, _⟩ | ⟨rfl,_⟩
      · exact validateFunction_scalarBox mFinal op f (by simp [hCore.mem]) hCore.alloc hFnOk
      · exact Early.box_checked mFinal hCore.mem
    · exact validateFunction_plan2BigHelper mFinal f hBig (by simp [hCore.mem]) hCore.alloc hCore.oom hCore.decOnce hCore.bigHelpers
    · exact hExtPreVal mFinal hCore hIdxF
        (fun g hg => hNewIn g (by simp only [newFns, Array.toList_append, List.mem_append]; rw [Array.toList_append, List.mem_append] at hg; exact hg.elim (fun h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))) (fun h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
        (fun g hg => hNewIn g (by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hg))))) f hEP
    · obtain ⟨op, hop, _, hFnOk, _, _, _⟩ := hFltSpec f hFlt
      have hInAll : op ∈ m3.runtimeOperations.toList := by
        rw [hRtPre, hRt3, hRt1, Array.toList_filter, List.mem_filter] at hop; exact hop.1
      exact validateFunction_floatBoxUnbox mFinal op f (by simp [hCore.mem]) hCore.alloc (hNoSproj3 op hInAll) hFnOk
    · exact hExtPostVal mFinal hCore hIdxF
        (fun g hg => hNewIn g (by
          simp only [newFns, Array.toList_append, List.mem_append] at hg ⊢
          rcases hg with ((h1 | h2) | h3) | h4
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
          · exact Or.inl (Or.inl (Or.inr h4))))
        (fun g hg => hNewIn g (by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inr hg))) f hEPost
    · obtain ⟨ord, op, _, _, hFnOk, _, _, _, _⟩ := hStrSpec f hStr
      exact validateFunction_literal mFinal ord op f (by simp [hCore.mem]) hCore.alloc hFnOk

end Fir.Compiler.LinkCoverageGeneral
