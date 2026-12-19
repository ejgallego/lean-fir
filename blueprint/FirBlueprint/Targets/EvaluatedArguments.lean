import Fir.LeanIR.Runtime
import Batteries.Data.List.Lemmas

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets

/-- A successful source evaluation pairs every operand with its own value,
in order, including erased slots and repeated variables. -/
theorem evaluatedArguments {env : Env} {args : Array (LCNF.Arg .impure)} {vs : Array Value}
    (read : evalArgs env args = .ok vs) :
    List.Forall₂ (fun a v => evalArg env a = .ok v) args.toList vs.toList := by
  apply List.mapM_eq_ok_iff_forall₂.mp
  unfold evalArgs at read
  rw [Array.mapM_eq_mapM_toList] at read
  cases h : args.toList.mapM (evalArg env) with
  | error _ => simp [h, Functor.map, Except.map] at read
  | ok vals =>
    have eq : vals.toArray = vs := by simpa [h, Functor.map, Except.map] using read
    simp [← eq]

end FirBlueprint.Targets
