import Fir.Compiler.LinkCoverage.Batch2

/-!
# Failure of a resident literal builder

These lemmas track a singleton literal operation through the actual probe
plan, report installation, and binary compilation. The error remains a
structured linker error until the production call to `reprStr`.
-/

namespace Fir.Compiler.LinkCoverageGeneral.LiteralFailure
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal


open Lean Elab Command in
local elab "limit_priv " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let full := mkPrivateNameCore mod.getId decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

limit_priv Fir.Compiler.LinkCoverage.FieldOffsets Fir.Compiler.LinkCoverage.main_toString as mainString
limit_priv Fir.Compiler.LinkCoverage.FieldOffsets Fir.Compiler.LinkCoverage.simple_binaryLocalPlain as plainLocal
limit_priv Fir.Compiler.LinkCoverage.FieldOffsets Fir.Compiler.LinkCoverage.u_binaryLocalPlain as uPlain

theorem xPlain : binaryLocalPlain `x = true :=
  plainLocal "x" (Fir.Compiler.LinkCoverage.simple_id_toString "x" (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)

def first : Array ResidentLinker.Step :=
  #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
    .closureMatches, .constructors, .immediateNaturals, .partialApplications,
    .setters, .increments, .releases, .tagSetters]

def publicNames (entries : Array Name) : Array Name :=
  (entries.map binaryName ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName

def reports : Array Function :=
  #[ResidentPanicReport.appendFunction floorReportDescriptor,
    ResidentPanicReport.resetFunction floorReportDescriptor]

theorem actual (m : Fir.Wasm.Module) (r : RuntimeOp) (valid : validateModule m = .ok ())
    (ops : m.runtimeOperations = #[r]) (noInit : m.initializers = #[]) (fs : Array Function)
    (closed : fs.toList.all (fun f => f.body.all noRuntimeOpBool) = true) :
    collectRuntimeOps (m.functions ++ fs) = #[r] := by
  have parts := (moduleShapeFacts_iff _).mp (ecValidateModuleParts valid).1
  have covV := (runtimeOperationsValid_iff _ _ _ _).mp parts.rtOpsCover
  have cov : ∀ op, op ∈ collectRuntimeOps m.functions ↔ op ∈ m.runtimeOperations := by
    intro op
    refine ⟨covV.1 op, fun h => (covV.2 op h).resolve_right fun hDC => ?_⟩
    cases op with
    | cacheSet n k =>
      simp [isDeclaredInitializerCacheSet, noInit] at hDC
    | _ => simp [isDeclaredInitializerCacheSet] at hDC
  obtain ⟨nd, eq⟩ := collectRuntimeOps_nodup_and_mem (m.functions ++ fs)
  have mem : ∀ i, i ∈ (collectRuntimeOps (m.functions ++ fs)).toList ↔ i = r := by
    intro i
    have old := (collectRuntimeOps_nodup_and_mem m.functions).2 i
    rw [Array.mem_toList_iff, cov] at old
    have solo : i ∈ m.runtimeOperations ↔ i = r := by simp [ops]
    rw [eq, ← solo, old, Array.toList_append]
    constructor
    · rintro ⟨f, hf, x, hx, live⟩
      rcases List.mem_append.mp hf with h | h
      · exact ⟨f, h, x, hx, live⟩
      · exact (noRuntimeOp_not_hasRuntimeOp x
          (noRuntimeOp_of_bool x (List.all_eq_true.mp (List.all_eq_true.mp closed f h) x hx)) i live).elim
    · rintro ⟨f, hf, h⟩
      exact ⟨f, List.mem_append_left _ hf, h⟩
  generalize collectRuntimeOps (m.functions ++ fs) = arr at mem nd ⊢
  have m := (mem (r)).mpr rfl
  apply Array.toList_inj.mp
  generalize arr.toList = xs at mem nd m ⊢
  cases xs with
  | nil => cases m
  | cons x xs =>
    have hx := (mem x).mp List.mem_cons_self
    subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy : y = r := (mem y).mp (by simp)
      subst y
      simp at nd

theorem propagate {p : ImpureProgram} {entries : Array Name} {src m : Fir.Wasm.Module}
    {e : Source.CompileError}
    (nd : entries.toList.Nodup)
    (lowered : lowerWithTailCalls p = .ok src)
    (prepared : BinaryNames.prepare src = src)
    (install : ResidentPanicReport.installFunctions {capacity := floorReportBytes} src =
      .ok (m, floorReportDescriptor))
    (valid : validateModule m = .ok ())
    (route : CachedExport.route m (publicNames entries) = .ok m)
    (noExt : m.imports.filterMap (·.declaration?) = #[])
    (noTag : m.runtimeOperations.contains .getTag = false)
    (same : m.runtimeOperations = src.runtimeOperations)
    (specialized : ResidentRelease.specializeCheckedDecrements m = m)
    (appended : m.functions = src.functions ++ reports)
    (fixed : src.functions.map (fun f => (TailCall.rewriteFunction f).1) = src.functions)
    (bad : rlApplyStepsPlanned m.functions.size (closedReportPolicy src entries).steps.toList #[] m =
      .error e) :
    compileBinaryArtifact p entries = .error (binaryReportError (ResidentPanicReport.Error.linker e)) := by
  let policy := closedReportPolicy src entries
  have pv : rlValidatePolicy policy = .ok () := validatePolicy_closedApplicationAvailable_ok _ nd
  have pub : policy.publicExports = some (publicNames entries) := rfl
  have each : policy.validateEachStep = false := rfl
  have cs : rlAvailableCallSiteRewrites policy.steps m = #[] := by
    have eq := closedReportPolicy_availableCallSiteRewrites src m entries noExt (by rw [same])
    exact eq.trans (by rw [noTag]; rfl)
  have cv : ResidentCallSite.validateRewrites
      (rlAvailableCallSiteRewrites policy.steps m) m = .ok () := by
    rw [cs]; rfl
  have cid : ({ m with
      functions := m.functions.map (ResidentCallSite.refineFunctionLocals
        (rlAvailableCallSiteRewrites policy.steps m)) } :
      Fir.Wasm.Module) = m := by
    rw [cs]
    have eq : ResidentCallSite.refineFunctionLocals #[] = id :=
      funext fun f => refineFunctionLocals_eq_self_of_no_refinement #[] f (by simp)
    simp [eq]
  have rel : policy.steps.contains .releases = true := closedReportPolicy_hasReleases _ _
  have tailId : m.functions.map (fun f => (TailCall.rewriteFunction f).1) =
      m.functions := by
    have app : (TailCall.rewriteFunction (ResidentPanicReport.appendFunction floorReportDescriptor)).1 =
        ResidentPanicReport.appendFunction floorReportDescriptor := by
      unfold TailCall.rewriteFunction
      have neq : tcContainsDirectSelf (ResidentPanicReport.appendFunction floorReportDescriptor)
          (ResidentPanicReport.appendFunction floorReportDescriptor).body = false := by decide +kernel
      simp [neq]
    have reset : (TailCall.rewriteFunction (ResidentPanicReport.resetFunction floorReportDescriptor)).1 =
        ResidentPanicReport.resetFunction floorReportDescriptor := by
      unfold TailCall.rewriteFunction
      have neq : tcContainsDirectSelf (ResidentPanicReport.resetFunction floorReportDescriptor)
          (ResidentPanicReport.resetFunction floorReportDescriptor).body = false := by decide +kernel
      simp [neq]
    simp [appended, reports, app, reset, fixed]
  have tails : rlSourceTailCalls policy.steps m = .ok m :=
    (sourceTailCalls_closedApplicationAvailable_ok src m entries).trans (by rw [tailId])
  have link : ResidentLinker.linkModule policy m = .error e := by
    unfold ResidentLinker.linkModule
    simp only [pv, valid, pub, Bind.bind, Except.bind, pure, Except.pure]
    rw [route]; simp only [Except.mapError]
    rw [cv]; dsimp only
    rw [cid]
    change rlApplyStepsPlanned m.functions.size policy.steps.toList #[] m = .error e at bad
    simp only [rel, ↓reduceIte, specialized, tails, valid, each, Bool.false_eq_true, bad]
  have report : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy src (entries.map binaryName))
      src = .error (.linker e) := by
    unfold ResidentPanicReport.link
    rw [install]
    simp only [Bind.bind, Except.bind]
    unfold policy closedReportPolicy at link
    rw [link]
    rfl
  unfold compileBinaryArtifact
  rw [lowered]
  simp only [Except.mapError, Bind.bind, Except.bind, prepared, report]

theorem reject {m : Fir.Wasm.Module} {r : RuntimeOp} {e : ResidentLiteral.LinkError}
    (pred : RuntimeOp → Bool) (ops : m.runtimeOperations.filter pred = #[r])
    (mem : m.memory = some ResidentRuntime.residentMemory)
    (alloc : m.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (hi : m.imports.any (·.declaration? == some (rlitOpName 0 r)) = false)
    (hf : m.functions.any (·.name == rlitOpName 0 r) = false)
    (he : m.exports.contains (rlitOpName 0 r) = false)
    (ovr : ResidentLiteral.literalFunction 0 r = .error e) :
    rlitInternalizeMatching pred m false = .error e := by
  let mkBind : RuntimeOp × Nat → Except ResidentLiteral.LinkError rlitBinding := fun (op, ord) => do
    let name := rlitOpName ord op
    if m.imports.any (·.declaration? == some name) ||
        m.functions.any (·.name == name) || m.exports.contains name then
      throw (ResidentLiteral.LinkError.reservedDeclaration name)
    let fn ← ResidentLiteral.literalFunction ord op
    return rlitBindingMk op name fn
  have fail : ((#[r]).toList.zipIdx.toArray.mapM mkBind) = .error e := by
    rw [Array.mapM_eq_mapM_toList]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, mkBind,
      hi, hf, he, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      ovr, Bind.bind, Except.bind, Functor.map, Except.map]
  unfold rlitInternalizeMatching
  have memory : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) =
      true := by decide
  simp only [Bool.false_eq_true, ↓reduceIte, alloc, mem, memory, ops]
  change (do let bindings ← (#[r]).toList.zipIdx.toArray.mapM mkBind; _) = _
  rw [fail]
  rfl

def probe (r : RuntimeOp) : Function :=
  { name := rlRewriteProbeName
    params := #[], locals := #[], results := #[]
    body := [.block (rlRewriteProbeLabel 0) [.call (.runtime r)]] }

def skeletons (m : Fir.Wasm.Module) : Array Function :=
  m.functions.map fun f => { f with body := [] }

def probeInput (r : RuntimeOp) (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  { m with functions := (skeletons m).push (probe r) }

structure Single (r : RuntimeOp) (m : Fir.Wasm.Module) : Prop where
  ops : m.runtimeOperations = #[r]
  imps : m.imports = m.runtimeOperations.mapIdx runtimeImport
  mem : m.memory = some ResidentRuntime.residentMemory
  noProbe : m.functions.any (·.name == rlRewriteProbeName) = false

theorem Single.probe_eq {m : Fir.Wasm.Module} {r : RuntimeOp} (h : Single r m) :
    let externals := (m.imports.filterMap (·.declaration?)).filter fun name =>
      !m.functions.any (·.name == name)
    let targets := m.runtimeOperations.map CallTarget.runtime ++ externals.map CallTarget.declaration
    ({ name := rlRewriteProbeName, params := #[], locals := #[], results := #[],
       body := targets.toList.zipIdx.map fun (target,index) =>
         .block (rlRewriteProbeLabel index) [.call target] } : Function) = probe r := by
  dsimp only
  rw [h.imps, runtimeImports_filterMap_decl, h.ops]
  rfl'

theorem Single.fail {m : Fir.Wasm.Module} {r : RuntimeOp} (h : Single r m)
    {e : Source.CompileError} (steps : Array ResidentLinker.Step) (ne : steps.isEmpty = false)
    (bad : rlApplySteps false steps.toList (probeInput r m) = .error e) :
    rlApplyPersistentPlan steps m = .error e := by
  unfold rlApplyPersistentPlan
  simp only [ne, h.noProbe, Bool.false_eq_true, ↓reduceIte]
  unfold probeInput skeletons at bad
  rw [h.probe_eq, bad]
  rfl

theorem probeCollect (r : RuntimeOp) :
    collectRuntimeOps #[probe r] = #[r] :=
  collectRuntimeOps_probe_blocks rlRewriteProbeName [(.runtime r, 0)]
    (by simp)

theorem emptyCalls (names : Std.HashMap RuntimeOp Name)
    (noneFound : ∀ o, names.get? o = none) (f : Function) :
    { f with body := f.body.map (Instruction.mapCalls id names.get?) } = f := by
  rw [map_runtimeCallMap_id_of_lookup_none _ _ (instruction_mapCalls_isRuntimeCallMap _)
    f.body (fun o _ => noneFound o)]


end Fir.Compiler.LinkCoverageGeneral.LiteralFailure
