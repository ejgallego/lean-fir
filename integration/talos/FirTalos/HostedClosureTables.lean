import Batteries.Tactic.OpenPrivate
import Fir.Compiler.HeapClosures
import FirTalos.Binary.BinaryNamesTyping
import FirTalos.ConcreteRuntimeAlignment
import FirTalos.ExportRoutingRefinementExports
import FirTalos.HostedReadResolver

/-!
# The tables of a validated module serve its partial applications

An emitted `partialApply` call is an import of the module, and the validation
puts its function and its descriptor into the two closure tables. So the
lookups of the allocator succeed as soon as the positions in the tables fit
the 32-bit fields of the header. Nothing is assumed about the pass that built
the module, so the lemma also covers a module with routed exports.
-/

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Lean Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness
open private hashSetOfArray from Fir.Wasm.Validate
open private hashSetOfArray_contains_mem from FirTalos.ExportRoutingRefinementExports
open private checked_lookup from Fir.Compiler.HeapClosures
open private validateImportPrefix_ok_of_validateModule validateImportPrefix_runtime_decompose
  from FirTalos.HostedReadResolver

/-- The positions in the closure tables fit the fields of a closure header. -/
structure TablesFit (m : Fir.Wasm.Module) : Prop where
  dispatch : m.closureDispatch.size ≤ UInt32.size
  descriptors : m.closureDescriptors.size ≤ UInt32.size

/-- A runtime operation that has an index is in the table of operations. -/
theorem runtimeOperation_of_callIndex {m : Fir.Wasm.Module} {op : RuntimeOp} {i : Nat}
    (valid : validateModule m = .ok ()) (called : callIndex? m (.runtime op) = some i) :
    op ∈ m.runtimeOperations := by
  obtain ⟨imp, at_, key⟩ := runtimeImport_at_of_callIndex called
  have expected : ∀ e ∈ (m.runtimeOperations.mapIdx runtimeImport).toList,
      ∃ op, e.key = .runtime op ∧ e.signature = op.signature := by
    intro e mem
    obtain ⟨j, lt, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
    have lt' : j < m.runtimeOperations.size := by simpa using lt
    exact ⟨m.runtimeOperations[j], by simp [runtimeImport], by simp [runtimeImport]⟩
  obtain ⟨rows, suffix, split, same, keys, externals⟩ :=
    validateImportPrefix_runtime_decompose expected (validateImportPrefix_ok_of_validateModule valid)
  have mem := Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_)
  rw [split] at mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp mem
    have eq := (keys row rowMem).1
    rw [key] at eq
    cases eq
    have hit : some row.1 ∈ rows.map (fun row => some row.1) := List.mem_map_of_mem rowMem
    rw [← same] at hit
    obtain ⟨e, eMem, eOp⟩ := List.mem_map.mp hit
    obtain ⟨j, lt, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp eMem)
    have lt' : j < m.runtimeOperations.size := by simpa using lt
    have eq : m.runtimeOperations[j] = row.1 := by simpa [runtimeImport, Import.operation?] using eOp
    exact eq ▸ Array.getElem_mem lt'
  · obtain ⟨_, _, eq, _⟩ := externals imp mem
    rw [key] at eq
    cases eq

/-- The allocator finds the function and the descriptor of every partial application of the module.
A successful resolution of the hosts does not give this, because the hosts look up the tables only when
they run. The linker of the binary checks the same positions for the same operations. -/
def ClosuresResolve (m : Fir.Wasm.Module) : Prop :=
  ∀ f arity fixed ks result, RuntimeOp.partialApply f arity fixed ks result ∈ m.runtimeOperations →
    (ClosureTables.ofModule m).resolves f ks = true

/-- Tables that fit as a whole are enough. -/
theorem TablesFit.resolve {m : Fir.Wasm.Module} (valid : validateModule m = .ok ()) (fit : TablesFit m) :
    ClosuresResolve m := by
  intro f arity fixed ks result used
  obtain ⟨target, layout⟩ := ((Renaming.names_iff m).mp (Renaming.valid_shape valid).1).2.2.2 _
    (Array.mem_toList_iff.mpr used)
  obtain ⟨a, left, alt⟩ := checked_lookup (Array.mem_toList_iff.mp (target f rfl)) fit.dispatch
  obtain ⟨b, right, blt⟩ := checked_lookup (hashSetOfArray_contains_mem _ _ (layout ks rfl)) fit.descriptors
  simp [ClosureTables.ofModule, ClosureTables.resolves, closureTargetId, closureDescriptorId,
    ClosureDispatchTable.resolve?, ClosureDescriptorTable.resolve?, left, right, uint32Field, alt, blt,
    Except.isOk, Except.toBool, mem_packedShapes.mpr ⟨_, _, _, used⟩]

/-- The pair of an emitted partial application is one that the module packs. -/
theorem moduleClosures_of_callIndex {m : Fir.Wasm.Module} {f : Name} {arity fixed i : Nat}
    {ks : Array AbiKind} {result : AbiKind} (valid : validateModule m = .ok ()) (known : ClosuresResolve m)
    (called : callIndex? m (.runtime (.partialApply f arity fixed ks result)) = some i) :
    (f, ks) ∈ moduleClosures m :=
  have used := runtimeOperation_of_callIndex valid called
  mem_moduleClosures.mpr ⟨⟨_, _, _, used⟩, known _ _ _ _ _ used⟩

end FirTalos.HostedSteps
