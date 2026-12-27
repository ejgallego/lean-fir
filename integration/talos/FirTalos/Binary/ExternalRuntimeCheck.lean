import FirTalos.Binary.ExternalImportContract

set_option autoImplicit false
namespace FirTalos.Linking

open Fir.Wasm
open FirTalos.Binary.HelperStays

/-- Executable support predicate for the runtime families used by the word
contract. The check accepts unchecked one-step decrements
and cache writes. It rejects checked decrements. -/
def wordRuntimeOp : RuntimeOp → Bool
  | .literal .. => true
  | .allocCtor .. => true
  | .objectProj .. => true
  | .usizeProj .. => true
  | .scalarProj .. => true
  | .cacheSet .. => true
  | .partialApply .. => true
  | .box .. => true
  | .unbox .. => true
  | .isShared => true
  | .objectSet .. => true
  | .usizeSet .. => true
  | .scalarSet .. => true
  | .setTag .. => true
  | .inc .. => true
  | .dec 1 false _ => true
  | .delete => true
  | .getTag => true
  | _ => false

def wordRuntimeImport (i : Import) : Bool :=
  match i.key with
  | .runtime op => wordRuntimeOp op
  | .external _ => true

def wordRuntimeImports (s : Module) : Bool :=
  s.imports.all wordRuntimeImport

theorem wordRuntimeOp_iff (op : RuntimeOp) :
    wordRuntimeOp op = true ↔
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op) ∧
        (∀ a o, op ≠ .dec a true o) := by
  cases op <;> simp [wordRuntimeOp, NonAllocatingOps, ReadWriteDelete9Ops,
    IsGetTag, IsShared, IsObjectProj, IsScalarProj, IsUnbox,
    IsObjectSet, IsScalarSet, IsSetTag, IsDelete, IsIncrement,
    IsDecrement, IsUSizeProj, IsUSizeSet, AllocatingOps, IsDirectAlloc, IsCtorAlloc,
    IsLiteralAlloc, IsBoxAlloc, IsPapAlloc, IsCacheSet]
  case dec amount check known =>
    match amount, check with
    | 0, _ | 1, false | 1, true | _+2, _ => simp

theorem wordRuntimeImport_iff (i : Import) :
    wordRuntimeImport i = true ↔
      ∀ op, i.key = .runtime op →
        ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op) ∧
          (∀ a o, op ≠ .dec a true o) := by
  cases key : i.key <;> simp [wordRuntimeImport, key, wordRuntimeOp_iff]

theorem wordRuntimeImports_iff (s : Module) :
    wordRuntimeImports s = true ↔ WordRuntimeImports s := by
  simp only [wordRuntimeImports, Array.all_eq_true_iff_forall_mem,
    WordRuntimeImports]
  constructor
  · intro h i mem op key
    exact (wordRuntimeImport_iff i).mp (h i mem) op key
  · intro h i mem
    exact (wordRuntimeImport_iff i).mpr (h i mem)

private def oneRuntime (op : RuntimeOp) : Module where
  imports := #[runtimeImport 0 op]
  functions := #[]
  exports := #[]
  initializers := #[]
  runtimeOperations := #[]

#guard wordRuntimeImports (oneRuntime (.dec 1 false none))
#guard !wordRuntimeImports (oneRuntime (.dec 1 true none))
#guard wordRuntimeImports (oneRuntime (.cacheSet `cached .uint32))

end FirTalos.Linking
