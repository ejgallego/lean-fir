import FirBlueprint.Contracts.BinaryImportReturn
import FirBlueprint.Targets.NatAddAdapted
import FirTalos.ConcreteResolver

/-!
# Executable return of the actual captured Nat-add target

Production lowering and adaptation determine the imported call, its ordered
operands, the result local and selected export. The sole dynamic premise is a
single successful invocation of the installed primitive on `[left, right]`.
-/

open Lean Lean.Compiler Fir.Wasm
open FirTalos.Concrete
open private resolveImports from FirTalos.ConcreteResolver

namespace FirBlueprint.Targets

/-- The source types and semantic signature selected by the actual retained
Nat-add external. This is metadata for the production resolver, independent
of any implementation of the external operation. -/
def natAddExternalOperation : FirTalos.ExternalOperation := {
  name := ``Nat.add
  paramTypes := #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject]
  resultType := LCNF.ImpureType.tobject
  signature := { params := #[.tobject, .tobject], results := #[.tobject] } }

/-- Every successful production resolution of this capture installs exactly
the concrete external host selected by its retained source metadata at slot
zero. The host still dispatches through the actual store's external provider. -/
theorem natAddResolvedHostOfCanonicalAbi
    {source : Fir.Wasm.Module} {hosts : ResolvedHosts}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (resolved : resolveHosts source = .ok hosts) :
    hosts.env.funcs[0]? = some (externalFn natAddExternalOperation .tobject) := by
  obtain ⟨_, imp, _, _, _, imported, imports, key, _⟩ :=
    natAddGeneratedModuleOfLowerSupported lowered
  have impEq := Except.ok.inj
    (imported.symm.trans (natAddExternalImportOfCanonicalAbi canonical))
  obtain ⟨types, kind, host, typesEq, signature, _, found, selected⟩ :=
    resolveHosts_external_at (index := 0) (sourceImport := imp)
      resolved (by simp [imports]) key
  simp only [impEq, Option.some.injEq] at typesEq
  subst types
  simp only [impEq, Array.singleton_inj] at signature
  subst kind
  simp [ResolvedHosts.env, List.getElem?_map, found, selected,
    impEq, natAddExternalOperation]

/-- Once source validation succeeds, the actual singleton import resolves;
all resolver metadata guards close on the captured external row. -/
theorem natAddResolvedHostsOfCanonicalAbiAndValidation
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (validated : validateModule source = .ok ()) :
    ∃ hosts, resolveHosts source = .ok hosts ∧
      hosts.env.funcs[0]? = some (externalFn natAddExternalOperation .tobject) := by
  obtain ⟨_, imp, _, _, _, imported, imports, _, _⟩ :=
    natAddGeneratedModuleOfLowerSupported lowered
  have impEq := Except.ok.inj
    (imported.symm.trans (natAddExternalImportOfCanonicalAbi canonical))
  refine ⟨{
    hosts := [{
      key := .external ``Nat.add
      function := externalFn natAddExternalOperation .tobject }] }, ?_, rfl⟩
  simp [resolveHosts, validated, imports, impEq, resolveImports,
    natAddExternalOperation, Bind.bind, Except.bind, pure, Except.pure]

/-- The capture's explicit remaining cache equation suffices for both
production resolution and the installed external-function identity. -/
theorem natAddResolvedHostsOfCanonicalAbiAndCacheEmpty
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (cacheEmpty : cachedDeclarationNames natAddProgram = #[]) :
    ∃ hosts, resolveHosts source = .ok hosts ∧
      hosts.env.funcs[0]? = some (externalFn natAddExternalOperation .tobject) :=
  natAddResolvedHostsOfCanonicalAbiAndValidation lowered canonical
    ((natAddValidateModuleIffCacheEmptyOfCanonicalAbi lowered canonical).2 cacheEmpty)

/-- The actual captured target export returns exactly the installed binary
primitive's value and full final store. Talos's public invocation accepts the
operand stack `[right, left]`; the primitive receives `[left, right]`.
Neither the target body nor an execution of the enclosing export is assumed. -/
theorem natAddTargetExportOfPrimitiveCall
    {host : Type} {source : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    {env : Wasm.HostEnv host} {primitive : Wasm.HostFn host}
    {initial final : Wasm.Store host} {left right result : Wasm.Value}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (adapted : FirTalos.adapt source = .ok target)
    (installed : env.funcs[0]? = some primitive)
    (called : primitive.invoke initial [left, right] = .Return [result] final) :
    ∃ index, target.wasmModule.findExport natAddDeclaration.name.toString = some index ∧
      Wasm.TerminatesWith env target.wasmModule index initial [right, left]
        (fun reached values => reached = final ∧ values = [result]) := by
  rw [natAddAdaptedModuleShape lowered canonical adapted]
  exact Contracts.BinaryImportReturn.export_terminatesWith
      (functionIndex := 1) (importIndex := 0)
      (function := {
        params := [.i32, .i32]
        locals := [.i32]
        results := [.i32]
        body := [.localGet 0, .localGet 1, .call 0, .localSet 2, .localGet 2, .ret] })
      (imp := {
        module := "lean.extern"
        name := (``Nat.add).toString
        params := [.i32, .i32]
        results := [.i32] })
      []
      (by simp [Wasm.Module.findExport])
      (by simp)
      (by simp)
      rfl (by decide) rfl rfl
      (by simp) installed rfl rfl called

end FirBlueprint.Targets
