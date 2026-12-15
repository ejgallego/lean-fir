import FirTalos.Adapter
import FirTalos.ConcreteResolver

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Lean Fir.Wasm FirTalos

/-- Unpack all structural and validation facts from a successful
`FirTalos.adapt source = .ok target` for an arbitrary symbolic module `source`. -/
theorem adapt_ok_bridge
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    (hAdapt : FirTalos.adapt source = .ok target) :
    validateModule source = .ok () ∧
    target.wasmModule.validate = .ok () ∧
    target.wasmModule.imports = source.imports.toList.map FirTalos.importDecl ∧
    target.wasmModule.exports =
      (source.exports.toList.filterMap fun name =>
        (source.functions.findIdx? (·.name == name)).map fun index =>
          { name := name.toString, funcIdx := source.imports.size + index : Wasm.Export }) ∧
    target.wasmModule.globals = FirTalos.globalDecls source ∧
    target.wasmModule.memory =
      (source.memory.map fun memory =>
        { pagesMin := memory.pagesMin
          pagesMax := memory.pagesMax
          data := source.dataSegments.toList.map FirTalos.dataSegment }) ∧
    target.wasmModule.memoryExports =
      (source.memory.toList.filterMap fun memory =>
        memory.exportName.map fun name => (name, 0)) ∧
    ∃ funcs,
      source.functions.toList.mapM (FirTalos.function source) = .ok funcs ∧
      target.wasmModule.funcs = funcs := by
  unfold FirTalos.adapt at hAdapt
  cases hVal : validateModule source with
  | error err =>
      simp only [hVal, Bind.bind, Except.bind, throw] at hAdapt
      cases hAdapt
  | ok u =>
      cases u
      simp only [hVal, pure, Except.pure, Bind.bind, Except.bind] at hAdapt
      cases hFuncs : source.functions.toList.mapM (FirTalos.function source) with
      | error err =>
          simp only [hFuncs] at hAdapt
          cases hAdapt
      | ok funcs =>
          simp only [hFuncs] at hAdapt
          let exports := source.exports.toList.filterMap fun name =>
            (source.functions.findIdx? (·.name == name)).map fun index =>
              { name := name.toString, funcIdx := source.imports.size + index : Wasm.Export }
          let wasmModule : Wasm.Module := {
            funcs := funcs
            imports := source.imports.toList.map FirTalos.importDecl
            exports
            memory := source.memory.map fun memory =>
              { pagesMin := memory.pagesMin
                pagesMax := memory.pagesMax
                data := source.dataSegments.toList.map FirTalos.dataSegment }
            memoryExports := source.memory.toList.filterMap fun memory =>
              memory.exportName.map fun name => (name, 0)
            globals := FirTalos.globalDecls source }
          change (match wasmModule.validate with
            | .ok _ => Except.ok ({
                wasmModule
                sourceMap := {
                  functionOrigins :=
                    source.imports.map (fun imp : Fir.Wasm.Import => FunctionOrigin.import imp.key) ++
                    source.functions.map (fun fn : Fir.Wasm.Function => FunctionOrigin.definition fn.name) } } : AdaptedModule)
            | .error message => Except.error (AdapterError.targetValidation message)) =
              .ok target at hAdapt
          cases hWasmVal : wasmModule.validate with
          | error msg =>
              simp only [hWasmVal] at hAdapt
              cases hAdapt
          | ok w =>
              cases w
              simp only [hWasmVal, Except.ok.injEq] at hAdapt
              subst hAdapt
              exact ⟨rfl, hWasmVal, rfl, rfl, rfl, rfl, rfl, ⟨funcs, rfl, rfl⟩⟩

/-- Any two validated symbolic modules with identical `imports` produce the
exact same concrete host resolution result. -/
theorem resolveHosts_eq_of_imports_eq
    {source₁ source₂ : Fir.Wasm.Module}
    (hValid₁ : validateModule source₁ = .ok ())
    (hValid₂ : validateModule source₂ = .ok ())
    (hImports : source₁.imports = source₂.imports) :
    FirTalos.Concrete.resolveHosts source₁ = FirTalos.Concrete.resolveHosts source₂ := by
  unfold FirTalos.Concrete.resolveHosts
  rw [hValid₁, hValid₂, hImports]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
