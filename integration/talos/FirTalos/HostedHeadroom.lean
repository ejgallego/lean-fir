import FirTalos.ExportRoutingRefinementRoute
import FirTalos.HostedExecution
import Fir.Compiler.Coverage
import Batteries.Tactic.OpenPrivate

/-!
# Closure tables of two compilations

Two compilations of the same program can differ in the requested exports.
Both tables used to encode closures are independent of those requests.
-/

set_option autoImplicit false

open Lean Fir.Wasm Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete.SpecHeap
open private hostedCompile_lower_and_route from FirTalos.HostedBackend

namespace FirTalos

theorem compiled_closureTables_eq {program : Fir.LeanIR.ImpureProgram}
    {a b : Array Lean.Name} {ea eb : Lean.Name}
    (art : CompiledArtifact FirTalos.hostedBackend program a ea)
    (other : CompiledArtifact FirTalos.hostedBackend program b eb) :
    ClosureTables.ofModule art.artifact.symbolic =
      ClosureTables.ofModule other.artifact.symbolic := by
  obtain ⟨loweredA, lowerA, routeA⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨loweredB, lowerB, routeB⟩ := hostedCompile_lower_and_route other.compiled
  have sameLowered : loweredA = loweredB := Except.ok.inj (lowerA.symm.trans lowerB)
  have imageA := (ExportRoutingRefinement.route_image
    (Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success lowerA)
    routeA).1
  have imageB := (ExportRoutingRefinement.route_image
    (Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success lowerB)
    routeB).1
  have dispatchA : art.artifact.symbolic.closureDispatch = loweredA.closureDispatch := by
    have h := congrArg (fun m : Fir.Wasm.Module => m.closureDispatch) imageA.data
    simpa using h
  have dispatchB : other.artifact.symbolic.closureDispatch = loweredB.closureDispatch := by
    have h := congrArg (fun m : Fir.Wasm.Module => m.closureDispatch) imageB.data
    simpa using h
  have descriptorsA : art.artifact.symbolic.closureDescriptors = loweredA.closureDescriptors := by
    have h := congrArg (fun m : Fir.Wasm.Module => m.closureDescriptors) imageA.data
    simpa using h
  have descriptorsB : other.artifact.symbolic.closureDescriptors = loweredB.closureDescriptors := by
    have h := congrArg (fun m : Fir.Wasm.Module => m.closureDescriptors) imageB.data
    simpa using h
  have opsA : art.artifact.symbolic.runtimeOperations = loweredA.runtimeOperations := by
    have h := congrArg (fun m : Fir.Wasm.Module => m.runtimeOperations) imageA.data
    simpa using h
  have opsB : other.artifact.symbolic.runtimeOperations = loweredB.runtimeOperations := by
    have h := congrArg (fun m : Fir.Wasm.Module => m.runtimeOperations) imageB.data
    simpa using h
  unfold ClosureTables.ofModule
  rw [dispatchA, dispatchB, descriptorsA, descriptorsB, opsA, opsB, sameLowered]

end FirTalos
