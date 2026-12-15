import FirBlueprint.Targets.ObjectIndex
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)


private def index := s.symbolic.checkIndex

private theorem runtime (op : RuntimeOp) :
    s.index.callSignature? (.runtime op) =
      if s.operations.contains op then some op.signature else none :=
  s.checkIndex_callSignature?_runtime op

private theorem declaration (name : Name) :
    s.index.callSignature? (.declaration name) = s.symbolic.callSignature? (.declaration name) :=
  s.checkIndex_callSignature?_declaration name

attribute [local cbv_opaque] index
attribute [local cbv_eval] runtime declaration

open private validateFunctionWithIndex from Fir.Wasm.Validate

set_option maxHeartbeats 1500000 in
/-- Check the capture and both candidate blocks against the same indexed
signatures used by the whole-module validator. -/
theorem caller_valid : validateFunction s.symbolic s.callerRow = .ok () := by
  change validateFunctionWithIndex s.index s.symbolic s.callerRow = .ok ()
  rcases s with ⟨tp,tb⟩
  cases tp <;> cases tb <;> cbv

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
