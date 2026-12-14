import FirBlueprint.Targets.ClosureOrigin
import FirBlueprint.Targets.ClosureSelection

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A live closure with the source origin invariant resolves to a
candidate in the full or filtered declaration array, with its precise
arity and a strict prefix of captured arguments. -/
theorem closureOrigin_candidate_of_optional
    {context : Fir.Wasm.Context} {names : Array Name}
    {rt : RuntimeState} {loc : Location} {cell : HeapCell}
    {fn : Name} {arity : Nat} {fixed : Array Value}
    (valid : ClosureHeap (ClosureOrigin context.program names) rt.heap)
    (found : findCell? rt.heap loc = some cell)
    (live : cell.live = true)
    (payload : cell.object = .closure fn arity fixed)
    (candidates : context.closureCandidates? = none ∨
      context.closureCandidates? =
        some (context.program.decls.filter fun d => names.contains d.name)) :
    ∃ target, context.program.findDecl? fn = some target ∧
      arity = target.params.size ∧ fixed.size < arity ∧
      target ∈ (context.closureCandidates?.getD context.program.decls).toList := by
  obtain ⟨allowed, target, declFound, arityEq, under⟩ :=
    valid loc cell fn arity fixed found live payload
  refine ⟨target, declFound, arityEq, under, ?_⟩
  rcases candidates with unfiltered | filtered
  · exact (closureSelection_of_lookup (names? := none) unfiltered declFound trivial).1
  · exact (closureSelection_of_lookup (names? := some names) filtered declFound allowed).1

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
