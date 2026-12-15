import FirBlueprint.Targets.ObjectNumericHost
import FirBlueprint.Targets.ObjectUsedSlots
import FirBlueprint.Targets.ObjectHostPath
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

variable (captured : Wasm.Value)

/-- Resolve the four operations individually. An import does not consume
any of the fuel supplied by the enclosing call instruction. -/
theorem numeric_path {hosts : ResolvedHosts} {start live final : Wasm.Store Host}
    {addr x : Wasm.Value} (resolved : resolveHosts s.symbolic = .ok hosts)
    (path : HostPath captured start live final addr x) :
    s.Calls captured hosts.env start live final addr x := by
  constructor
  · obtain ⟨slot, host, ins, outs⟩ := s.partialOp_slot
    exact fun f => s.run_unary_host resolved f slot host ins outs path.capture
  · obtain ⟨slot, host, ins, outs⟩ := s.closureMatchesZero_slot
    exact fun f => s.run_unary_host resolved f slot host ins outs path.miss
  · obtain ⟨slot, host, ins, outs⟩ := s.closureMatchesOne_slot
    exact fun f => s.run_unary_host resolved f slot host ins outs path.hit
  · obtain ⟨slot, host, ins, outs⟩ := s.fieldOp_slot
    exact fun f => s.run_unary_host resolved f slot host ins outs path.field

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
