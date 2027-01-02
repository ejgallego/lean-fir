module

public import FirTalos.Binary.AllocOpsPlaced
public import FirTalos.Binary.RuntimeLayout
public import FirTalos.Binary.GetTagPlacement
import all FirTalos.Binary.GetTagPlacement

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalResolve

open Lean Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Compiler.Contract
open FirTalos.Binary.HelperStays
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Linking
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Renaming (renOp)
open Fir.Wasm.Emit.ResidentLinker (applyStepsPlanned availableCallSiteRewrites)
open private compiled_plan getTag_mem_of_target getTag_first
  from FirTalos.Binary.GetTagPlacement

/-- Resolve a runtime operation hit at an arbitrary table site. This covers
both resident non-allocating and allocating operation families without
assuming the module has no external imports. -/
theorem runtimeCoreSpecAt
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {before : Fir.Wasm.Module}
    {code : Linker.Code} {ρ : Nat → Nat} {op : RuntimeOp}
    {j l : Nat} {q : Wasm.Program}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (non : Resolved NonAllocatingRecycledMaker NonAllocatingOps art.linked code ρ)
    (alloc : Resolved (AllocatingMaker (prepare art.source)) AllocatingOps
      art.linked code ρ)
    (one : NonAllocatingOps op ∨ AllocatingOps op)
    (hit : (Linker.table before art.linked code ρ).code j l q)
    (target : FirTalos.callIndex? before
      (.runtime (renOp (reference art.source) op)) = some l)
    (clean : Linker.GetTagCallersClean before) :
    CoreOpSpec art ((Linker.table before art.linked code ρ).shape j) op q := by
  rcases one with plain | allocating
  · have fixed : renOp (reference art.source) op = op :=
      nonAllocating_operation_fixed _ plain
    rw [fixed] at target
    obtain ⟨rows, decoded, d⟩ := BinaryModel.compileBinaryArtifact_decodes compiled
    exact coreOpSpec_of_nonAllocating_hit_at d non hit target plain clean
  · exact allocating_coreOpSpec_at compiled alloc allocating target hit

/-- At the prepared source, a runtime import’s source slot supplies the call
index needed by `runtimeCoreSpecAt`. External imports may coexist at other
slots outside this dispatcher. -/
theorem preparedRuntimeCoreSpec
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {srcImp : Fir.Wasm.Import}
    {code : Linker.Code} {ρ : Nat → Nat} {op : RuntimeOp}
    {j l : Nat} {q : Wasm.Program}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (non : Resolved NonAllocatingRecycledMaker NonAllocatingOps art.linked code ρ)
    (alloc : Resolved (AllocatingMaker (prepare art.source)) AllocatingOps
      art.linked code ρ)
    (one : NonAllocatingOps op ∨ AllocatingOps op)
    (found : art.source.imports[l]? = some srcImp)
    (key : srcImp.key = .runtime op)
    (hit : (Linker.table (prepare art.source) art.linked code ρ).code j l q)
    (clean : Linker.GetTagCallersClean (prepare art.source)) :
    CoreOpSpec art ((Linker.table (prepare art.source) art.linked code ρ).shape j)
      op q := by
  exact runtimeCoreSpecAt compiled non alloc one hit
    (compiled_prepared_runtime_import_index compiled found key) clean

private theorem kept_disjoint {f g : Fir.Wasm.Function}
    (kept : FirTalos.Linker.Kept FirTalos.Linker.keep f g)
    (clean : FirTalos.Linker.GetTagLocalsDisjoint g) :
    FirTalos.Linker.GetTagLocalsDisjoint f := by
  obtain ⟨extra, slotsEq⟩ := kept.locals
  refine ⟨by rw [← kept.params]; exact clean.1, ?_⟩
  intro e mem
  have slot : (e.1, e.2.valueType) ∈ FirTalos.Linker.slots g.locals := by
    rw [slotsEq]
    exact List.mem_append_left _
      (List.mem_map.mpr ⟨e, Array.mem_toList_iff.mpr mem, rfl⟩)
  obtain ⟨v, atV, same⟩ := List.mem_map.mp slot
  have idEq : v.1 = e.1 := (Prod.mk.inj same).1
  rw [← idEq]
  exact clean.2 _ (Array.mem_toList_iff.mp atV)

/-- Derive scratch-local cleanliness from a successful first plan. This is
independent of the import classifier: only the actual `.getTag` callers need
to survive the front-end transformation. -/
private theorem getTagCallersClean_of_frontPlan
    {p : Fir.LeanIR.ImpureProgram}
    {entries : Array Name} {art : Fir.Compiler.Contract.BinaryArtifact}
    {pInit s out : Fir.Wasm.Module}
    (compiled : Fir.Compiler.Contract.compileBinaryArtifact p entries = .ok art)
    (empty : pInit.initializers = #[])
    (sub : ∀ f ∈ (prepare art.source).functions, f ∈ pInit.functions)
    (front : FirTalos.Linker.Front
      (FirTalos.Linker.artifactFrontPolicy art entries) pInit s)
    (plan : applyStepsPlanned s.functions.size
      (FirTalos.Linker.artifactFrontPolicy art entries).steps.toList #[] s = .ok out)
    (stable : ∀ f ∈ (prepare art.source).functions, FirTalos.Linker.TailStable f)
    (unchanged : ∀ f ∈ (prepare art.source).functions,
      Fir.Wasm.Emit.ResidentRelease.specializeCheckedDecrementFunction
        (Fir.Wasm.Emit.ResidentCallSite.refineFunctionLocals
          (availableCallSiteRewrites
            (FirTalos.Linker.artifactFrontPolicy art entries).steps pInit) f) =
      Fir.Wasm.Emit.ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites
          (FirTalos.Linker.artifactFrontPolicy art entries).steps pInit) f) :
    FirTalos.Linker.GetTagCallersClean (prepare art.source) := by
  have validS : Fir.Wasm.validateModule s = .ok () := by
    rcases front with ⟨_, _, _, validS⟩
    exact validS
  intro f mem hit
  obtain ⟨g, gMem, kept⟩ := FirTalos.Linker.Front.runtime_unchanged
    front empty (sub f mem)
    (stable f mem) (unchanged f mem)
  have gHit : .runtime .getTag ∈ FirTalos.Linker.targets g.body := by
    rw [kept.body, FirTalos.Linker.subst_keep]
    exact hit
  obtain ⟨low, hLow, preparedValid, _⟩ :=
    FirTalos.Renaming.compiled_separate compiled
  have hLowEq : low = art.source :=
    Except.ok.inj (hLow.symm.trans
      (Fir.Compiler.Contract.compileBinaryArtifact_source compiled))
  subst hLowEq
  obtain ⟨rest, first⟩ := getTag_first (art := art) entries
    (getTag_mem_of_target preparedValid mem hit)
  rw [first] at plan
  have cleanS := FirTalos.Linker.getTagCallersClean_of_plan validS plan
  exact kept_disjoint kept (cleanS g gMem gHit)

/-- Successful compilation supplies the actual plan. The install result is
also exposed so callers with a mixed import classifier can provide the
prepared-function inclusion from their installation theorem. -/
theorem getTagCallersClean_of_install
    {p : Fir.LeanIR.ImpureProgram}
    {entries : Array Name} {art : Fir.Compiler.Contract.BinaryArtifact}
    {pInit : Fir.Wasm.Module} {d : Fir.Wasm.Emit.ResidentPanicReport.Descriptor}
    (compiled : Fir.Compiler.Contract.compileBinaryArtifact p entries = .ok art)
    (install : Fir.Wasm.Emit.ResidentPanicReport.installFunctions
      { capacity := Fir.Compiler.Contract.floorReportBytes } (prepare art.source) =
        .ok (pInit, d))
    (empty : pInit.initializers = #[])
    (sub : ∀ f ∈ (prepare art.source).functions, f ∈ pInit.functions)
    (stable : ∀ f ∈ (prepare art.source).functions, FirTalos.Linker.TailStable f)
    (unchanged : ∀ f ∈ (prepare art.source).functions,
      Fir.Wasm.Emit.ResidentRelease.specializeCheckedDecrementFunction
        (Fir.Wasm.Emit.ResidentCallSite.refineFunctionLocals
          (availableCallSiteRewrites
            (FirTalos.Linker.artifactFrontPolicy art entries).steps pInit) f) =
      Fir.Wasm.Emit.ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites
          (FirTalos.Linker.artifactFrontPolicy art entries).steps pInit) f) :
    FirTalos.Linker.GetTagCallersClean (prepare art.source) := by
  obtain ⟨pMod, d', s, out, install', front, plan⟩ := compiled_plan compiled
  have outputs : (pInit, d) = (pMod, d') :=
    Except.ok.inj (install.symm.trans install')
  cases outputs
  exact getTagCallersClean_of_frontPlan compiled empty sub front plan stable unchanged

end FirTalos.Binary.ExternalResolve
