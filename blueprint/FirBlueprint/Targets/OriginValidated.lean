import FirBlueprint.Targets.OriginReachable
import FirBlueprint.Targets.OriginCoverage

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {context : Fir.Wasm.Context} {filter : Option (Array Name)}
  {impl : ExternalImpl} {entry : Name} {args : Array Value}
  {n : Nat} {t : MachineState} {location : Location} {cell : HeapCell}
  {fn : Name} {arity : Nat} {fixed : Array Value}

/-- At any state reached from an empty heap, the stored closure
selects a real source declaration with the right arity and a strict
capture prefix. Filtering requires coverage only at syntactic PAP
sites. No call-specific candidate or reachability evidence is assumed
beyond the executed source prefix. -/
theorem validated_closure_candidate
    (accepted : Fir.Wasm.WasmSupported context.program)
    (selection : context.closureCandidates? = filter.map fun ns =>
      context.program.decls.filter fun d => ns.contains d.name)
    (covered : PapCoverage context.program filter)
    (host : impl.Implements NoClosureInjection)
    (saturated : ∀ d, context.program.findDecl? entry = some d → d.params.size ≤ args.size)
    (path : ExecSteps impl n (initialState context.program entry args) t)
    (found : findCell? t.runtime.heap location = some cell)
    (live : cell.live = true)
    (obj : cell.object = .closure fn arity fixed) :
    ∃ target, context.program.findDecl? fn = some target ∧
      arity = target.params.size ∧ fixed.size < arity ∧
      target ∈ (context.closureCandidates?.getD context.program.decls).toList := by
  apply reachable_closure_candidate (context := context)
    (programOrigin_of_coverage accepted covered) _ host _ saturated path found live obj
  · cases filter with
    | none => exact .inl selection
    | some names => exact .inr selection
  · intro l c f a vs empty
    cases empty

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
