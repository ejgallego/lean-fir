import FirBlueprint.Targets.OriginValidationHost

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- The state invariant is available at the end of any prefix run by
the validation host, before inspecting the instruction at that point. -/
theorem validation_prefix_origin
    {filter : Option (Array Name)} {entry : Name} {args : Array Value}
    {n : Nat} {s : MachineState}
    {p : Fir.LeanIR.ImpureProgram}
    (accepted : WasmSupported p)
    (covered : PapCoverage p filter)
    (enough : ∀ d, p.findDecl? entry = some d → d.params.size ≤ args.size)
    (path : ExecSteps validationExternals n (initialState p entry args) s) :
    StateOrigin p (originNames p filter) s := by
  refine execSteps_origin validation_noInjection (initial_origin ?_ enough)
    (fun _ => coreStep_origin (programOrigin_of_coverage accepted covered))
    (fun _ _ _ state ok => resume_origin_noInjection state ok) path
  intro l c f a vs empty
  cases empty

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
