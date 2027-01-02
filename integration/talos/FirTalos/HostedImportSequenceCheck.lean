import FirTalos.HostedImportSequence

/-! Executable regression for the state passed between public imports. -/

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.GenericTargetMachine FirTalos.HostedTrace

/- Regression for state threading. Run the real import from a supported
module three times without resetting the store or the operand stack. -/
private def threeCalls (world : Nat) : Bool :=
  let ls : Wasm.Locals := { params := [], locals := [], values := [.i64 90, .i32 13] }
  let start : FirTalos.Correctness.StructuredWasmState Host :=
    ⟨collisionExternalStore world, .running ls [.call 1, .call 1, .call 1, .ret], []⟩
  let wrong : Behavior ConcreteExternalEvent RawTargetResult ExhaustionWitness := .goesWrong #[]
  match atTime (targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
      (fun _ _ => wrong) (fun _ _ => wrong) collisionExternalTarget
      collisionExternalHosts.env) start 3 with
  | .inr ⟨store, .running { values := [.i64 out, .i32 lower], .. } [.ret], []⟩ =>
    let rt := store.host.runtime
    out == 90 && lower == 13 && rt.world == world + 3 &&
      rt.trace.map (·.worldAfter) == #[world + 1, world + 2, world + 3] &&
      rt.trace.all (·.name == `external)
  | _ => false

#guard threeCalls 0
#guard threeCalls 117

end FirTalos.HostedSteps
