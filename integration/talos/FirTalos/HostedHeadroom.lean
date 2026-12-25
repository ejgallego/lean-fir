import FirTalos.ExportRoutingRefinementRoute
import FirTalos.HostedExecution
import Fir.Compiler.Coverage
import Batteries.Tactic.OpenPrivate

/-!
# Host resource evidence for the compiled program

A budget is witnessed by a compilation of the same source program and
entry. Only the export requests might differ. Both tables used to encode
closures are independent of those requests.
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
  unfold ClosureTables.ofModule
  rw [dispatchA, dispatchB, descriptorsA, descriptorsB, sameLowered]

namespace HostedSteps

/-- Recover both host laws for the artifact whose execution is being
simulated. The initial cache contents may have been justified by another
source oracle. -/
theorem chargedBudgetIn.for_artifact {reuse : FirTalos.Concrete.Hosting}
    {m : Fir.LeanIR.Spec.Module} {entries : Array Name} {entry : Name}
    {input : SourceInput} {init : TargetInit} {tgt : TargetOracle}
    (art : CompiledArtifact FirTalos.hostedBackend m.program entries entry)
    (budget : chargedBudgetIn reuse tgt m entry input init) :
    let tables := ClosureTables.ofModule art.artifact.symbolic
    ∃ prims source, Hosts m prims (hostHeapRel reuse tables) source tgt ∧
      Frugal m (hostHeapRel reuse tables) source tgt ∧ SmallRun m source entry input := by
  obtain ⟨_, ⟨_, other⟩, prims, source, hosts, frugal, small⟩ := budget
  dsimp only
  rw [compiled_closureTables_eq art other]
  exact ⟨prims, source, hosts, frugal, small⟩

end HostedSteps

end FirTalos
