import FirBlueprint.Targets.ObjectPhysicalErasure
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

variable (a b : UInt64)

/-- The four host calls actually visited on the saturated path. The failed
test keeps the live closure and the projection reads the snapshot saved
by the successful test, after the closure has been consumed. -/
structure HostPath (start live final : Wasm.Store Host) (addr x : Wasm.Value) : Prop where
  /-- Allocate the closure containing the first tag. -/
  capture : partialApplyStep `project 2 1 #[.tobject] .tobject start
    [.i32 (UInt32.ofNat (a.toNat * 2 + 1))] = .Return [addr] live
  /-- The zero-capture test fails without consuming the closure. -/
  miss : closureMatchesStep `project 2 0 live [addr] = .Return [.i32 0] live
  /-- The one-capture test transfers ownership of the captured field. -/
  hit : closureMatchesStep `project 2 1 live [addr] = .Return [.i32 1] final
  /-- Retrieve the field from the saved application. -/
  field : closureProjStep `project 2 1 0 .tobject final [addr] = .Return [x] final

/-- Only four concrete indices are used by a run of the exported function.
The extra partial application, when present, occurs in the skipped branch. -/
structure Calls (env : Wasm.HostEnv Host) (start live final : Wasm.Store Host)
    (addr x : Wasm.Value) : Prop where
  /-- The first import installs the closure. -/
  capture : ∀ f, Wasm.run f (s.physical s.symbolic) 0 start
    [.i32 (UInt32.ofNat (a.toNat * 2 + 1))] env = .Success [addr] live
  /-- The first match fails. -/
  miss : ∀ f, Wasm.run f (s.physical s.symbolic) 1 live [addr] env = .Success [.i32 0] live
  /-- The second match succeeds. -/
  hit : ∀ f, Wasm.run f (s.physical s.symbolic) (if s.taggedBinder then 3 else 2)
    live [addr] env = .Success [.i32 1] final
  /-- The last import reads the saved field. -/
  field : ∀ f, Wasm.run f (s.physical s.symbolic) (if s.taggedBinder then 4 else 3)
    final [addr] env = .Success [x] final

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
