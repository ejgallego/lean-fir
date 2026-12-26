import FirTalos.Binary.ExternalWordWitness

/-!
# Heap effects of a scalar request

The frame of a scalar request contains all previous heap cells. An
admissible host may still extend the heap with unreachable cells.
-/

set_option autoImplicit false
namespace FirTalos.Binary.ExternalWords

open Fir.LeanIR

variable {m : Spec.Module} {other : Spec.ExternalOracle .bits32}

/-- A successful scalar call cannot change a cell already in the heap.
This uses ownership of the current state, without requiring a representation
for it in any target memory. -/
theorem scalar_frame {q : Spec.Request .bits32} {rt : Spec.Runtime .bits32}
    {roots : Spec.Roots} {o : Spec.OpenSlots} {v : Spec.Value .bits32}
    {a : Spec.Heap .bits32} {w : Nat} {report : Option String}
    (adm : Spec.ExternalOracle.Admissible m other)
    (own : Spec.Ownership m rt roots o)
    (wf : q.wellFormed m) (scalars : ∀ u ∈ q.args, ∃ x, u = .scalar x)
    (ok : other q rt.heap rt.world = .ok v a w report) :
    rt.heap.size ≤ a.size ∧ ∀ i, i < rt.heap.size → a[i]? = rt.heap[i]? := by
  obtain ⟨closed, sameRoots, _⟩ := scalar_arguments scalars (fun _ => none)
  have post := adm.preserves rt roots q o wf (by rw [sameRoots]; exact own)
    (fun l hit => (closed _ l hit).elim) v a w report ok
  exact ⟨post.monotone, fun i lt => post.frame i lt (closed _ i)⟩

end FirTalos.Binary.ExternalWords
