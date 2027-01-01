module

public import FirTalos.Binary.LinkerCall
public import FirTalos.ResidentIncrement

/-!
# The increment as an operation of the linking theorem

The helper that the linker emits for an increment does what the hosted model
does, in the form that the linking theorem asks for. The relation `R` between the two stores
is a parameter: `Increments` says what the increment needs of it.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.ExecSteps

/-- What the increment needs of the relation between the hosted store and the linked store. -/
structure Increments (R : Store Host → Store Unit → Prop) (ends : Store Host → Prop) (amount : Nat) (check : Bool) : Prop where
  memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem
  canonical : ∀ {a b}, R a b → ∀ o hdr, a.host.runtime.heap.readLiveHeader o = .ok hdr →
    hdr.ExactWords a.host.runtime.heap.memory o
  keep : ∀ {a b o t mem}, R a b → incrementReference a.host.runtime.heap o amount check = .ok t →
    ResidentMemoryRel t mem → R (replaceHeap a t) { b with mem := mem }
  /-- An increment allocates nothing, so its failure is not a lack of memory. -/
  fault : ∀ {a b args a' msg}, R a b → incrementStep amount check a args = .Trap a' msg → ¬ ends a'

end FirTalos.Linking
