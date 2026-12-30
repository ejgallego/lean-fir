module

public import Fir.LeanIR.Runtime.Model

/-!
# Specification and implementation interface for external calls
-/

@[expose] public section

namespace Fir.LeanIR.Impure

open Lean

/-- Relational semantics for runtime and foreign calls. -/
abbrev ExternalSpec := ExternalRequest → RuntimeState → ExternalResponse → Prop

/-- Deterministic implementation used by the fuelled interpreter and tests. -/
structure ExternalImpl where
  call : ExternalRequest → RuntimeState → Except RuntimeFault ExternalResponse

def ExternalImpl.Implements (implementation : ExternalImpl) (specification : ExternalSpec) : Prop :=
  ∀ request before response,
    implementation.call request before = .ok response → specification request before response

end Fir.LeanIR.Impure
