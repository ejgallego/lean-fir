import FirBlueprint.Targets.ExportResult
import FirTalos.ConcreteStructuredValidation

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Read the projected parameter's kind from the validator's parameter
table, before the call result is stored in the caller's local. -/
def projectedKind? (program : Fir.LeanIR.ImpureProgram) (d : LCNF.Decl .impure)
    (id : FVarId) : Option AbiKind := do
  let locals ← addSupportedDeclarationParams? program d
  findLocalKind? locals id

/-- A projection identifies both the selected argument and the kind at
which the callee received it. -/
structure ProjectedValue (program : Fir.LeanIR.ImpureProgram) (d : LCNF.Decl .impure)
    (id : FVarId) (args : Array Value) (value : Value) : Prop where
  /-- The formal parameter and the selected argument share an index. -/
  position : ∃ (i : Nat) (param : LCNF.Param .impure), d.params[i]? = some param ∧
    param.fvarId = id ∧ args[i]? = some value
  /-- Validation assigns the parameter a kind inhabited by the selected value. -/
  typed : ∃ kind, projectedKind? program d id = some kind ∧ SemanticValueAtAbi kind value

/-- A successful comparison on the source parameter suffices even when the
call slot is too broad for the export. The original word and stack persist. -/
theorem ProjectedValue.exported
    {program : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure} {id : FVarId}
    {args : Array Value} {value : Value} {slot expected : AbiKind}
    {env : Wasm.HostEnv Host} {m : Wasm.Module} {name : String}
    {initial next : Wasm.Store Host} {inputs tail : List Wasm.Value} {word : Wasm.Value}
    {rt : RuntimeState} {w : RefinementWitness}
    (selected : ProjectedValue program d id args value)
    (precise : (projectedKind? program d id).any (·.refines expected) = true)
    (related : ConcreteRuntimeRel next.host.runtime w rt)
    (clear : next.host.failure? = none)
    (represented : PhysicalValueRel w slot word value)
    (done : ConcreteExportTerminatesWith env m name initial inputs (ExactReturnPost next word tail)) :
    ConcreteExportTerminatesWith env m name initial inputs (RefinedReturnPost rt value expected tail) := by
  obtain ⟨_, found, typed⟩ := selected.typed
  rw [found] at precise
  exact (exact_export_post_iff done).mpr
    ((represented_return_iff related clear represented).mpr (typed.ofRefines precise))

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
