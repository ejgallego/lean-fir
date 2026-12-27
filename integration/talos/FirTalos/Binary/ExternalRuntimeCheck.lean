import FirTalos.Binary.CoreRuntimeCheck
import FirTalos.Binary.ExternalImportContract

set_option autoImplicit false
namespace FirTalos.Linking

open Fir.Wasm
open FirTalos.Binary.HelperStays

/-- Executable support predicate for the runtime families used by the word
contract. The check accepts unchecked one-step decrements
and cache writes. It rejects checked decrements. -/
def wordRuntimeOp : RuntimeOp → Bool
  | .dec _ true _ => false
  | op => coreOrCache op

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
  rw [← coreOrCache_iff]
  cases op <;> simp [wordRuntimeOp]
  case dec amount check known => cases check <;> simp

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

#guard wordRuntimeImports (oneRuntime (.usizeProj 1))
#guard wordRuntimeImports (oneRuntime (.usizeSet 1))
#guard wordRuntimeImports (oneRuntime (.dec 1 false none))
#guard !wordRuntimeImports (oneRuntime (.dec 1 true none))
#guard wordRuntimeImports (oneRuntime (.cacheSet `cached .uint32))

end FirTalos.Linking
