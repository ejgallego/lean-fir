module

public import FirTalos.Binary.ClosureRoute
public import FirTalos.Binary.ClosureImports
public import FirTalos.Binary.ClosureCachedPlacement
import all Fir.Wasm.Emit.ResidentRelease
import all FirTalos.Binary.HostedClosureStart

/-! A match or projection in a compiled import reaches the projection pass,
including when export routing adds cached wrappers. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking
open Fir.Wasm Fir.Wasm.Emit Fir.Compiler.Contract Fir.Compiler.Coverage
open FirTalos.Linker FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.ResidentRuntime (isClosureApplicationOperation)
open Fir.Wasm.Emit.BinaryNames (rewrite operation)
open Fir.Wasm.Emit.ResidentLinker (availableCallSiteRewrites)
open private installFunctions_init_globals refineFunctionLocals_body
  specializeCheckedDecrementInstructions_preserves_application
  from FirTalos.Binary.HostedClosureStart

/-- Renaming preserves the test that installs the globals. -/
private theorem prepared_application {source : Fir.Wasm.Module} {op : RuntimeOp}
    (mem : op ∈ source.runtimeOperations)
    (app : isClosureApplicationOperation op = true) :
    ∃ t ∈ (BinaryNames.prepare source).runtimeOperations, isClosureApplicationOperation t = true := by
  unfold BinaryNames.prepare
  dsimp only
  split
  · exact ⟨op, mem, app⟩
  · unfold rewrite
    dsimp only
    refine ⟨operation _ op, Array.mem_map.mpr ⟨_, mem, rfl⟩, ?_⟩
    cases op <;> first | rfl | cases app

private theorem front_application {policy : ResidentLinker.Policy} {p s : Fir.Wasm.Module}
    {op : RuntimeOp} (valid : validateModule p = .ok ()) (mem : op ∈ p.runtimeOperations)
    (app : isClosureApplicationOperation op = true) (front : Front policy p s) :
    op ∈ s.runtimeOperations := by
  obtain ⟨routed, route, tails, _⟩ := front
  have keep : op ∈ routed.runtimeOperations ∧
      ∃ f ∈ routed.functions, Fragment [.call (.runtime op)] f.body := by
    cases e : policy.publicExports with
    | some exports =>
      rw [e] at route
      exact closure_route_op valid mem (by intro _ _ h; subst h; cases app) route
    | none =>
      rw [e] at route
      change routed = p at route
      subst routed
      exact closure_route_op (exports := #[]) valid mem (by intro _ _ h; subst h; cases app) rfl
  obtain ⟨live, f, hf, frag⟩ := keep
  have has : op ∈ (ResidentRelease.specializeCheckedDecrements (typed policy routed)).runtimeOperations := by
    unfold ResidentRelease.specializeCheckedDecrements
    dsimp only
    let rs := availableCallSiteRewrites policy.steps routed
    have mapped : ResidentCallSite.refineFunctionLocals rs f ∈ (typed policy routed).functions :=
      Array.mem_map.mpr ⟨_, hf, rfl⟩
    exact collectRuntimeOps_indexed (Array.mem_map.mpr ⟨_, mapped, rfl⟩)
      (specializeCheckedDecrementInstructions_preserves_application _ app _
        ((refineFunctionLocals_body rs f) ▸ frag)) (List.mem_singleton_self _)
  split at tails <;> rcases ResidentLinker.sourceTailCalls_ok tails with rfl | rfl <;>
    first | exact has | exact live

theorem closure_front_op {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    {art : BinaryArtifact} {p s : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    {row : Fir.Wasm.Import} {op : RuntimeOp}
    (ok : compileBinaryArtifact program entries = .ok art)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare art.source) = .ok (p, d))
    (front : Front (artifactFrontPolicy art entries) p s)
    (mem : row ∈ art.source.imports) (key : row.key = .runtime op)
    (covers : ClosureOps (Renaming.renOp (BinaryNames.reference art.source) op)) :
    ∃ t ∈ s.runtimeOperations, isClosureApplicationOperation t = true := by
  have app : isClosureApplicationOperation op = true := by
    have test : isClosureApplicationOperation (Renaming.renOp (BinaryNames.reference art.source) op) = true := by
      rcases covers with proj | matcher
      · obtain ⟨_, _, _, _, _, eq, _⟩ := isClosureProj_iff.mp proj
        rw [eq]; rfl
      · obtain ⟨_, _, _, eq⟩ := isClosureMatch_iff.mp matcher
        rw [eq]; rfl
    cases op <;> exact test
  have valid := validateModule_of_lowerWithTailCalls_success (compileBinaryArtifact_source ok)
  obtain ⟨t, used, what⟩ := prepared_application (validated_runtime_import_mem valid mem key) app
  obtain ⟨_, _, ops, checked⟩ := installFunctions_init_globals install
  exact ⟨t, front_application checked (ops t used) what front, what⟩

end FirTalos.Linking
