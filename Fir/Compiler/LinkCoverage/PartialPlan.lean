import Fir.Compiler.LinkCoverage.PartialSteps
import Fir.Compiler.LinkCoverage.LiteralFailure
import Fir.Compiler.LinkCoverage.ExtNatRefinement

/-!
# Necessary closure checks through resident planning

Before dead functions are pruned the linker tries a rewrite plan on a probe
that carries the operation table. These implications run backwards from a
successful plan to each original partial application.
-/

namespace Fir.Compiler.LinkCoverageGeneral.PartialRequirements
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal
open CoreCoverage TableLimit

variable {m out prep : Fir.Wasm.Module} {entries : Array Name}

/-- Neither of the two optional prefix rewrites is selected by this policy. -/
structure Plain (m : Fir.Wasm.Module) : Prop where
  noTag : m.runtimeOperations.contains .getTag = false
  noShared : m.runtimeOperations.contains .isShared = false

theorem Plain.of_ops {m : Fir.Wasm.Module}
    (ops : ∀ o ∈ m.runtimeOperations, o ≠ .getTag ∧ o ≠ .isShared) : Plain m := by
  constructor
  · exact Bool.eq_false_iff.mpr fun h => (ops _ (Array.contains_iff_mem.mp h)).1 rfl
  · exact Bool.eq_false_iff.mpr fun h => (ops _ (Array.contains_iff_mem.mp h)).2 rfl

theorem steps (ok : rlApplySteps false LiteralFailure.first.toList m = .ok out) :
    Ready m := by
  simp only [LiteralFailure.first, List.toList_toArray, rlApplySteps] at ok
  obtain ⟨_,t,h⟩ := bindSuccess ok
  obtain ⟨_,r,h⟩ := bindSuccess h
  obtain ⟨_,a,h⟩ := bindSuccess h
  obtain ⟨_,p,h⟩ := bindSuccess h
  obtain ⟨_,ma,h⟩ := bindSuccess h
  obtain ⟨_,c,h⟩ := bindSuccess h
  obtain ⟨_,n,h⟩ := bindSuccess h
  obtain ⟨_,apply,_⟩ := bindSuccess h
  exact (tag t).ready ((read r).ready ((allocator a).ready ((projection p).ready
    ((matches_ ma).ready ((constructors c).ready ((naturals n).ready (step apply)))))))

theorem plan {sources : Nat} (plain : Plain prep)
    (ok : rlApplyStepsPlanned sources (closedReportPolicy prep entries).steps.toList #[] m =
      .ok out) : Ready m := by
  rw [applyStepsPlanned_closedApp_split] at ok
  simp only [plain.noTag, plain.noShared, Bool.false_eq_true, ↓reduceIte, Array.empty_append] at ok
  obtain ⟨p,h,_⟩ := bindSuccess ok
  change rlApplyPersistentPlan LiteralFailure.first m = .ok p at h
  unfold rlApplyPersistentPlan at h
  simp only [show LiteralFailure.first.isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  obtain ⟨_,run,_⟩ := bindSuccess h
  have ready := steps run
  exact ready

/-- The runtime frontier recomputed by the release pass. -/
def inventory (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  { m with runtimeOperations := collectRuntimeOps m.functions }

theorem bodies (targets : out.closureDispatch = m.closureDispatch)
    (descs : out.closureDescriptors = m.closureDescriptors)
    (retained : ∀ f ∈ m.functions, ∃ g ∈ out.functions, g.body = f.body) :
    Keeps (inventory m) (inventory out) := by
  refine ⟨targets,descs,?_⟩
  intro name arity fixed fields k mem
  obtain ⟨f,hf,i,hi,has⟩ := ((collectRuntimeOps_nodup_and_mem m.functions).2 _).mp
    (Array.mem_toList_iff.mpr mem)
  obtain ⟨g,hg,eq⟩ := retained f (Array.mem_toList_iff.mp hf)
  apply Array.mem_toList_iff.mp
  apply ((collectRuntimeOps_nodup_and_mem out.functions).2 _).mpr
  exact ⟨g, Array.mem_toList_iff.mpr hg, i, eq.symm ▸ hi, has⟩

private theorem cached {idx : Nat} (hi : idx < m.functions.size)
    (load : Function) (fresh : Name) :
    Keeps (inventory m) (inventory { m with
      functions := (m.functions.set! idx load).push { m.functions[idx]! with name := fresh } }) := by
  refine bodies rfl rfl ?_
  intro f hf
  obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp hf
  by_cases same : idx = j
  · subst j
    refine ⟨_,Array.mem_push_self,?_⟩
    simp only [getElem!_pos m.functions idx hi]
  · have valid : j < (m.functions.set! idx load).size := by simpa using hj
    refine ⟨_,Array.mem_push_of_mem _ (Array.getElem_mem valid),?_⟩
    simp [Array.set!, Array.setIfInBounds, hi, Array.getElem_set, same]

private theorem routeOne {nm : Name} (ok : ceRouteOne m nm = .ok out) :
    Keeps (inventory m) (inventory out) := by
  unfold ceRouteOne at ok
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  cases hs : m.initializers.findIdx? (· == nm) with
  | none => rw [hs] at ok; cases ok; exact Keeps.same _
  | some slot =>
    rw [hs] at ok
    dsimp only at ok
    cases hi : m.functions.findIdx? (·.name == nm) with
    | none => rw [hi] at ok; cases ok; exact Keeps.same _
    | some idx =>
      rw [hi] at ok
      dsimp only at ok
      cases hk : ceSingletonResult? m.functions[idx]!.results with
      | none => rw [hk] at ok; cases ok
      | some kind =>
        have lt := (Array.findIdx?_eq_some_iff_getElem.mp hi).1
        rw [hk] at ok
        dsimp only at ok
        split at ok
        case isFalse => cases ok
        split at ok
        · split at ok
          · cases ok; exact Keeps.same _
          · cases ok; exact cached lt _ _
        · cases ok; exact cached lt _ _

theorem route (ok : CachedExport.route m entries = .ok out) :
    Keeps (inventory m) (inventory out) := by
  have go : ∀ (names : List Name) (s : Fir.Wasm.Module), names.foldlM ceRouteOne s = .ok out →
      Keeps (inventory s) (inventory out) := by
    intro names
    induction names with
    | nil =>
      intro s h
      cases h
      exact Keeps.same _
    | cons hd tl ih =>
      intro s h
      rw [List.foldlM_cons] at h
      obtain ⟨next,h1,h2⟩ := bindSuccess h
      exact (routeOne h1).trans (ih next h2)
  unfold CachedExport.route at ok
  rw [← Array.foldlM_toList] at ok
  exact go _ _ ok

private theorem refined (m : Fir.Wasm.Module) (rws : Array ResidentCallSite.Rewrite) :
    Keeps (inventory m) (ResidentRelease.specializeCheckedDecrements
      { m with functions := m.functions.map (ResidentCallSite.refineFunctionLocals rws) }) := by
  let fs := (m.functions.map (ResidentCallSite.refineFunctionLocals rws)).map
    ResidentRelease.specializeCheckedDecrementFunction
  have inv : Keeps (inventory m) (inventory {m with functions := fs}) := by
    refine bodies rfl rfl ?_
    intro f hf
    let r := ResidentCallSite.refineFunctionLocals rws f
    refine ⟨ResidentRelease.specializeCheckedDecrementFunction r,?_,?_⟩
    · exact Array.mem_map.mpr ⟨r,Array.mem_map.mpr ⟨f,hf,rfl⟩,rfl⟩
    · rw [ResidentRelease.specializeCheckedDecrementFunction_eq]
      exact (NumericRefinement.change rws f).body
  exact ⟨inv.dispatch,inv.descriptors,inv.pap⟩

theorem linked (plain : Plain prep)
    (ok : ResidentLinker.linkModule (closedReportPolicy prep entries) m = .ok out) :
    Ready (inventory m) ∧ m.closureDispatch.toList.Nodup ∧ m.closureDescriptors.toList.Nodup := by
  let policy := closedReportPolicy prep entries
  have pub : policy.publicExports = some (LiteralFailure.publicNames entries) := rfl
  have each : policy.validateEachStep = false := rfl
  have rel : policy.steps.contains .releases = true := closedReportPolicy_hasReleases _ _
  change ResidentLinker.linkModule policy m = .ok out at ok
  unfold ResidentLinker.linkModule at ok
  obtain ⟨_,_,ok⟩ := bindSuccess ok
  cases vm : validateModule m with
  | error e => rw [vm] at ok; cases ok
  | ok u =>
    rw [vm] at ok
    simp only [pub, rel, each, ↓reduceIte, Bool.false_eq_true] at ok
    obtain ⟨r,hr,ok⟩ := bindSuccess ok
    obtain ⟨_,_,ok⟩ := bindSuccess ok
    obtain ⟨t,ht,ok⟩ := bindSuccess ok
    cases vt : validateModule t with
    | error => rw [vt] at ok; cases ok
    | ok =>
      rw [vt] at ok
      obtain ⟨_,hp,_⟩ := bindSuccess ok
      have ready := plan plain hp
      have rm := route (except_mapError_eq_ok hr)
      have facts := (moduleShapeFacts_iff m).mp (ecValidateModuleParts vm).1
      refine ⟨rm.ready ?_,firstDuplicateIndexed?_none_nodup _ facts.closureDispatchNodup,
        firstDuplicateIndexed?_none_nodup _ facts.closureDescriptorsNodup⟩
      apply (refined r (rlAvailableCallSiteRewrites policy.steps r)).ready
      unfold policy at ht
      rw [sourceTailCalls_closedApplicationAvailable_ok] at ht
      cases ht
      exact ready

private theorem panic (h : rprInstallPanic m = .ok out) :
    Keeps (inventory m) (inventory out) := by
  unfold rprInstallPanic at h
  dsimp only at h
  by_cases hEmp : (m.imports.filter ResidentPanicReport.isPanicImport).isEmpty = true
  · simp only [hEmp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    cases h
    exact Keeps.same _
  · simp only [hEmp, Bind.bind, Except.bind] at h
    cases hM : Array.mapM (m := Except ResidentPanicReport.Error) _ (m.imports.filter ResidentPanicReport.isPanicImport) with
    | error _ => rw [hM] at h; cases h
    | ok added =>
      rw [hM] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      cases h
      refine bodies rfl rfl ?_
      exact fun f hf => ⟨f, Array.mem_append_left _ hf, rfl⟩

private theorem output (h : rprValidateOutput m = .ok out) : out = m := by
  unfold rprValidateOutput at h
  cases v : validateModule m <;> rw [v] at h <;> cases h
  rfl

theorem installed {desc : ResidentPanicReport.Descriptor}
    (h : ResidentPanicReport.installFunctions {capacity := floorReportBytes} m = .ok (out,desc)) :
    Keeps (inventory m) (inventory out) := by
  unfold ResidentPanicReport.installFunctions at h
  obtain ⟨_,_,h⟩ := bindSuccess h
  split at h
  case isFalse => cases h
  obtain ⟨_,_,h⟩ := bindSuccess h
  obtain ⟨_,_,h⟩ := bindSuccess h
  obtain ⟨p,hp,h⟩ := bindSuccess h
  obtain ⟨_,ho,h⟩ := bindSuccess h
  rw [output ho] at h
  cases h
  refine (panic hp).trans (bodies rfl rfl ?_)
  exact fun f hf => ⟨f,Array.mem_append.mpr (.inl hf),rfl⟩

structure CheckedTables (src : Fir.Wasm.Module) : Prop where
  ready : Ready (inventory src)
  dispatch : src.closureDispatch.toList.Nodup
  descriptors : src.closureDescriptors.toList.Nodup

theorem checked (plain : Plain prep)
    (inst : ResidentPanicReport.installFunctions {capacity := floorReportBytes} prep =
      .ok (m, floorReportDescriptor))
    (ok : ResidentLinker.linkModule (closedReportPolicy prep entries) m = .ok out) :
    CheckedTables prep := by
  have kept := installed inst
  obtain ⟨good,dispatch,descs⟩ := linked plain ok
  have d : m.closureDispatch = prep.closureDispatch := kept.dispatch
  have f : m.closureDescriptors = prep.closureDescriptors := kept.descriptors
  exact ⟨kept.ready good,d ▸ dispatch,f ▸ descs⟩

/-- The compiler gets past lowering and report installation. The same
failure of the resident linker reaches the caller before encoding. -/
def LinkFailure (p : ImpureProgram) (entries : Array Name) : Prop :=
  ∃ (e : Source.CompileError) (src base : Fir.Wasm.Module),
    lowerWithTailCalls p = .ok src ∧
    ResidentPanicReport.installFunctions {capacity := floorReportBytes}
      (BinaryNames.prepare src) = .ok (base,floorReportDescriptor) ∧
    ResidentLinker.linkModule (closedReportPolicy (BinaryNames.prepare src) entries) base = .error e ∧
    compileBinaryArtifact p entries = .error (binaryReportError (ResidentPanicReport.Error.linker e))

theorem reject {p : ImpureProgram} {src : Fir.Wasm.Module}
    (tail : lowerWithTailCalls p = .ok src)
    (inst : ResidentPanicReport.installFunctions {capacity := floorReportBytes}
      (BinaryNames.prepare src) = .ok (m, floorReportDescriptor))
    (plain : Plain (BinaryNames.prepare src))
    (bad : ¬ CheckedTables (BinaryNames.prepare src)) : LinkFailure p entries := by
  let prep := BinaryNames.prepare src
  cases link : ResidentLinker.linkModule (closedReportPolicy prep entries) m with
  | ok final => exact (bad (checked plain inst link)).elim
  | error e =>
    refine ⟨e,src,m,tail,inst,link,?_⟩
    have report : ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy prep (entries.map binaryName))
        prep = .error (.linker e) := by
      unfold ResidentPanicReport.link
      rw [inst]
      simp only [Bind.bind, Except.bind]
      unfold closedReportPolicy at link
      rw [link]
      rfl
    unfold compileBinaryArtifact
    simp only [tail, Except.mapError, Bind.bind, Except.bind]
    unfold prep at report
    rw [report]

theorem LinkFailure.both {Export Abi : Type} {p : ImpureProgram}
    {entries : Array Name} (f : LinkFailure p entries)
    (lookup : ByteArray → Name → Option (Export × Abi)) :
    ∃ e : Source.CompileError,
      compileBinaryArtifact p entries = .error (binaryReportError (ResidentPanicReport.Error.linker e)) ∧
      (binaryBackend lookup).compile p entries = .error (binaryReportError (ResidentPanicReport.Error.linker e)) := by
  obtain ⟨e,_,_,_,_,_,failed⟩ := f
  exact ⟨e,failed,by simp only [binaryBackend, failed, Bind.bind, Except.bind]⟩

end Fir.Compiler.LinkCoverageGeneral.PartialRequirements
