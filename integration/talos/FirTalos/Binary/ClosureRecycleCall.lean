module

public import FirTalos.Binary.ClosureRegion

/-! The recycler reads the heap frontier. An application may change the object
and remaining-count globals before it calls the recycler. -/

@[expose] public section
set_option autoImplicit false
namespace FirTalos.Linking
open Wasm FirTalos.Concrete.ResidentRelease
open Fir.Wasm.Emit.ResidentAllocator (recycleName)

/-- Execution at any intermediate set of globals preserving the frontier. -/
def ClosureRecycleCall (sm : Fir.Wasm.Module) (n : Wasm.Module) (g : Nat)
    (b : Store Unit) (bits : UInt32) (mem : Mem) : Prop :=
  ∀ {i}, FirTalos.callIndex? sm (.declaration recycleName) = some i →
    ∀ gs : List Value, gs[g]? = b.globals.globals[g]? →
      TerminatesWith {} n i
        { b with globals := { globals := gs }, mem := releaseHeaderMemory b.mem bits }
        [.i32 bits] (fun st out => st = { b with globals := { globals := gs }, mem := mem } ∧ out = [])

end FirTalos.Linking
