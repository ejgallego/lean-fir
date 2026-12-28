import Batteries.Tactic.OpenPrivate
import FirTalos.HostedGeneralClosureApply
import FirTalos.HostedGeneralInternalFallback
import FirTalos.HostedClosureShapes

/-!
# The facts about the apply functions of a lowered module

`applyModule_of_lower` gives `ApplyModule` for every checked program that `lower`
accepts. The premises that stay are about the module (`ClosuresResolve`), the hosts and the
contract (no initializers, no refined parameters), not about the apply functions.
-/

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open private bind_success from FirTalos.HostedEntry
open private list_mapM_getElem? from FirTalos.HostedBackend

/-- **The entry of an apply function** in a lowered module, if no declaration has a name of these functions. -/
theorem applyEntry_of_lower {mod : Spec.Module} {art : HostedArtifact}
    (lowered : lower mod.program = .ok art.symbolic)
    (noApply : ∀ d ∈ mod.program.decls, applyArity? d.name = none) {n i : Nat}
    (called : callIndex? art.symbolic (.declaration (applyName n)) = some i) :
    ∃ e : ApplyEntry mod art mod.program.decls n, i = art.symbolic.imports.size + e.idx := by
  obtain ⟨declared, externals, rows, extRows, _, _, eq⟩ := lowerWithClosureTargetFilter_ok_iff.mp lowered
  have noImport : findImportTarget? art.symbolic (.declaration (applyName n)) = none := by
    rw [eq]
    unfold findImportTarget? loweredModule
    dsimp only
    rw [Array.findIdx?_eq_none_iff]
    intro imp mem
    rcases Array.mem_append.mp mem with mem | mem
    · obtain ⟨j, _, rfl⟩ := Array.mem_mapIdx.mp mem
      simp [Fir.Wasm.runtimeImport, Fir.Wasm.Import.declaration?]
    · obtain ⟨d, inside, row⟩ := Fir.Compiler.Coverage.filterMapM_source_of_mem extRows mem
      unfold externalDeclarationRow at row
      split at row
      · split at row
        · next made =>
          cases row
          have key := (externalImport_names made).1
          have other := noApply d inside
          simp only [Fir.Wasm.Import.declaration?, key, beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
          intro same
          rw [same] at other
          cases other
        · cases row
      · cases row
  obtain ⟨idx, found, rfl⟩ : ∃ idx, art.symbolic.functions.findIdx? (·.name == applyName n) = some idx ∧
      art.symbolic.imports.size + idx = i := by
    simpa [callIndex?, noImport, findFunctionTarget?, Option.orElse] using called
  obtain ⟨inside, name, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  have name : art.symbolic.functions[idx].name = applyName n := by simpa using name
  have at_ : art.symbolic.functions[idx]? = some art.symbolic.functions[idx] := Array.getElem?_eq_getElem inside
  have same : art.symbolic.functions[idx] = applyFunction mod.program mod.program.decls n := by
    have mem : art.symbolic.functions[idx] ∈ art.symbolic.functions := Array.getElem_mem inside
    generalize art.symbolic.functions[idx] = f at mem name
    rw [eq] at mem
    rcases Array.mem_append.mp mem with mem | mem
    · obtain ⟨d, mem, row⟩ := Fir.Compiler.Coverage.filterMapM_source_of_mem rows mem
      have other := noApply d mem
      rw [← (Fir.Compiler.Coverage.lowerDecl_success_name row).1, name] at other
      cases other
    · obtain ⟨k, rfl⟩ := mem_applyFunctions mem
      have := congrArg applyArity? name
      simp only [applyFunction, applyArity?_applyName, Option.some.injEq] at this
      rw [this]; rfl
  rw [same] at at_
  have adapted := art.adaptedFromSource
  obtain ⟨wasmFns, mapped, layout⟩ := adapt_preserves_module_layout adapted
  obtain ⟨fWasm, wasmAt, adaptFn⟩ := list_mapM_getElem? mapped
    (show art.symbolic.functions.toList[idx]? = some _ by simpa using at_)
  have unfolded := adaptFn
  unfold FirTalos.function at unfolded
  obtain ⟨prog, emitted, made⟩ := bind_success unfolded
  simp only [pure, Except.pure, Except.ok.injEq] at made
  exact ⟨{
    idx, fWasm, prog, symAt := at_, noImport
    callId := by simp [callIndex?, noImport, findFunctionTarget?, found, Option.orElse]
    noWasmImport := List.getElem?_eq_none (by rw [adapt_preserves_import_count adapted]; omega)
    funcAt := by rw [layout]; exact wasmAt
    adaptedFn := adaptFn, emitted, bodyEq := by rw [← made] }, rfl⟩

/-- **A lowered module has everything that the calls of apply functions need.** -/
theorem applyModule_of_lower {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {hosts : FirTalos.Concrete.ResolvedHosts} {reuse : FirTalos.Concrete.Hosting}
    (checked : Spec.checkModule .bits32 mod = true) (noInit : mod.initOrder = [])
    (unrefined : Unrefined.unrefined mod entry = true) (lowered : lower mod.program = .ok art.symbolic)
    (noApply : ∀ d ∈ mod.program.decls, applyArity? d.name = none)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (known : ClosuresResolve art.symbolic) :
    ApplyModule mod entry art (.ofModule art.symbolic) hosts (cachedDeclarationNames mod.program) none
      (ApplyFrames mod art (cachedDeclarationNames mod.program) none) reuse mod.program.decls where
  checked := checked
  noInit := noInit
  unrefined := unrefined
  resolved := resolved
  tablesEq := rfl
  known := known
  fits := ClosureShapes.shape_fits lowered rfl (Spec.checkModule_sound checked).typed.names
  covers found _ := Array.mem_of_find?_eq_some found
  inProgram _ mem := mem
  callee decl body found boxed isCode := by
    have mem := Array.mem_of_find?_eq_some found
    obtain ⟨ty, _, type, _⟩ := (Spec.checkModule_sound checked).typed.declarations decl mem
    refine internalFuncEntry_of_lower (closureTargets? := none) checked lowered
      (adapt_source_valid art.adaptedFromSource) mem isCode type ?_
    rintro rfl
    unfold Spec.boxedABI at boxed
    simp [type, ImpureType.isObjectField] at boxed
  applies := applyEntry_of_lower lowered noApply
  framed := .intro
  mono := ApplyFrames.mono

end FirTalos.HostedSteps
