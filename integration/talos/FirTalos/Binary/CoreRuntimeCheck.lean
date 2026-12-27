import FirTalos.Binary.AllocOpsPlaced
import FirTalos.Binary.CachePlaced

/-! Executable membership for the runtime imports of the constants theorem.
The same placement check underlies the word contract, which additionally
excludes checked decrements. -/
set_option autoImplicit false

namespace FirTalos.Linking
open Fir.Wasm FirTalos.Binary.HelperStays

/-- Only one-step decrements have a placement in the core theorem. -/
def coreOrCache : RuntimeOp → Bool
  | .dec amount .. => amount == 1
  | .cacheSet .. => true
  | op => FirTalos.Linker.coreRuntimeFamily op

theorem coreOrCache_iff (op : RuntimeOp) :
    coreOrCache op = true ↔ (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op := by
  cases op <;> simp [coreOrCache, FirTalos.Linker.coreRuntimeFamily,
    NonAllocatingOps, ReadWriteDelete9Ops, IsGetTag, IsShared, IsObjectProj,
    IsScalarProj, IsUnbox, IsObjectSet, IsScalarSet, IsSetTag, IsDelete, IsIncrement,
    IsDecrement, IsUSizeProj, IsUSizeSet, AllocatingOps, IsDirectAlloc, IsCtorAlloc,
    IsLiteralAlloc, IsBoxAlloc, IsPapAlloc, IsCacheSet]

#guard coreOrCache (.usizeProj 1)
#guard coreOrCache (.usizeSet 1)
#guard coreOrCache (.dec 1 true none)
#guard !coreOrCache (.dec 2 false none)
#guard !coreOrCache (.reset 0)

end FirTalos.Linking
