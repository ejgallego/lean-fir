import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.TailCall
import FirTalos.HostedTrace

/-! Regression for the floating-point local reset in a rewritten self call. -/
namespace FirTalos.FloatRestart
open Lean Fir.Wasm Fir.Wasm.Emit.TailCall FirTalos.HostedTrace
open private localInitializations from Fir.Wasm.Emit.TailCall

def row (kind : AbiKind) : Fir.Wasm.Function := {
  name := `restart
  params := #[(⟨`index⟩, .uint32)]
  locals := #[(⟨`scratch⟩, kind)]
  results := #[kind]
  body := [
    .localGet ⟨`index⟩, .i32Const .uint32 0, .i32Eq,
    .ifElse [.localGet ⟨`scratch⟩, .ret]
      [.i32Const .uint32 0, .call (.declaration `restart), .ret]] }

def source (kind : AbiKind) : Fir.Wasm.Module := {
  imports := #[]
  functions := #[row kind]
  exports := #[`restart]
  initializers := #[]
  runtimeOperations := #[] }

def restarts (kind : AbiKind) : Bool :=
  match eliminateDirectSelfCalls (source kind) true with
  | .error _ => false
  | .ok after =>
    after.rewrittenCalls == 1 &&
    (adapt (source kind)).isOk && (adapt after.module).isOk

def supported (kind : AbiKind) : Bool :=
  match instructions (source kind) (row kind) [] (localInitializations (row kind)) with
  | .error _ => false
  | .ok code => !code.isEmpty && code.all hostedAtomic

#guard restarts .float32
#guard restarts .float
#guard supported .float32
#guard supported .float
#guard supported .uint32
#guard supported .uint64

theorem supported_ops : hostedAtomic .f32ReinterpretI32 = true ∧
    hostedAtomic (.f64Const 0) = true := ⟨rfl, rfl⟩

#print axioms supported_ops
end FirTalos.FloatRestart
