module

/-!
# Evidence of exhausted resources

The target semantics and the concrete external-call boundary use the same
evidence. The outer machine records its own instruction index when a host
reports a limit.
-/

@[expose] public section

namespace Fir.Compiler

/-- Machine resource categories for evidenced target exhaustion.
Notice 32-bit RC overflow is absent under Lean's sticky-RC profile (`ObjectLayoutLimits.leanC`). -/
inductive ResourceKind where
  | heapMemory
  | callStack
  | tableOrCode
  | other (detail : String)
  deriving DecidableEq, BEq, Repr

/-- Concrete evidence of a reached target capacity limit at a specific step.
Prevents an arbitrary compiler from claiming OOM without failing a real limit check. -/
structure ExhaustionWitness where
  kind : ResourceKind
  operation : String
  stepIndex : Nat
  requested : Nat
  available : Nat
  exceeded : available < requested
  deriving BEq, Repr

end Fir.Compiler
