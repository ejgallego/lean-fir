import Fir.Wasm.Concrete.GlobalCorrectness

open Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment

/-- Every live cell represented by a concrete heap has a 32-bit count.
This uses only the heap relation, independently of globals or the call. -/
theorem liveCount_fits {heap w s l c} (related : LiveHeapRel heap w s)
    (found : findCell? s.heap l = some c) (live : c.live = true) : c.rc < UInt32.size := by
  obtain ⟨_, _, cell⟩ := related.semanticToConcrete _ _ found
  have bounded (header : Header) (eq : header.refCount.toNat = c.rc) : c.rc < UInt32.size :=
    eq ▸ UInt32.toNat_lt_size header.refCount
  cases cell.live_of_eq_true live with
  | constructor _ _ _ _ _ eq | boxed _ _ _ eq | natural _ _ _ eq
  | integer _ _ _ eq | string _ _ _ eq | array _ _ _ eq => exact bounded _ eq
  | closure rel => cases rel with | closure _ _ _ _ _ _ _ eq => exact bounded _ eq

end FirBlueprint.Targets.UnifiedFragment
