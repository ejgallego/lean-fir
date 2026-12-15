import FirBlueprint.Targets.ObjectPhysicalErasure
import FirBlueprint.Targets.ObjectDispatchRun

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- Factor `s.entryTape` into the capture prefix, the `project` dispatch branch
tape on the actual numeric slots, the remaining `main` dispatch alternatives,
and the return suffix, matching the shape consumed by `dispatch_run`. -/
theorem entryTape_eq (s : Shape) :
    s.entryTape =
      [.localGet 0, .call 0, .localSet 2] ++
        Invocation.dispatchBranchTape 1
          (if s.taggedBinder then 2 else 0)
          (if s.taggedBinder then 3 else 2)
          (if s.taggedBinder then 4 else 3)
          s.symbolic.imports.size
          (Invocation.dispatchBranchTape
            (if s.taggedBinder then 5 else 4)
            (if s.taggedBinder then 6 else 5)
            (if s.taggedBinder then 7 else 6)
            (if s.taggedBinder then 8 else 7)
            (s.symbolic.imports.size + 1)
            [.unreachable]) ++
        [.localGet 3, .localSet 3, .localGet 3, .ret] := by
  have hSize := s.symbolic_imports_size
  rcases s with ⟨_, tb⟩
  cases tb <;>
    simp only [entryTape, Invocation.dispatchTape, hSize,
      Bool.false_eq_true, ↓reduceIte, List.append_assoc] <;>
    rfl

/-- Specialize `dispatch_run` to `s.physical s.symbolic` and `s.entryTape` on
the actual numeric call slots for `s`, returning the second input `b`
with fuel `f + 4`. -/
theorem entryTape_run (s : Shape)
    {env : Wasm.HostEnv Host}
    {start live tested next final : Wasm.Store Host}
    {a b addr x : Wasm.Value} (f : Nat)
    (allocated :
      Wasm.run (f + 3) (s.physical s.symbolic) 0 start [a] env = .Success [addr] live)
    (matchesZero :
      Wasm.run (f + 3) (s.physical s.symbolic) 1 live [addr] env = .Success [.i32 0] tested)
    (matchesOne :
      Wasm.run (f + 2) (s.physical s.symbolic) (if s.taggedBinder then 3 else 2) tested [addr] env =
        .Success [.i32 1] next)
    (project :
      Wasm.run (f + 1) (s.physical s.symbolic) (if s.taggedBinder then 4 else 3) next [addr] env =
        .Success [x] final)
    (returned :
      Wasm.run (f + 1) (s.physical s.symbolic) s.symbolic.imports.size final [b, x] env =
        .Success [b] final) :
    Wasm.exec (f + 4) (s.physical s.symbolic) start ⟨[a, b], [.i32 0, .i32 0], []⟩
      s.entryTape env = .Return final [b] := by
  rw [s.entryTape_eq]
  exact dispatch_run f (if s.taggedBinder then 2 else 0) _
    allocated matchesZero matchesOne project returned

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
