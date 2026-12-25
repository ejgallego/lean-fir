import FirTalos.Binary.BinaryModel

/-!
Regression for `bugs/FIR-BUG-wasm-none-binary-model-closures-empty.md`.
Linking removes runtime operations. The model still knows every resolved
partial application in the original lowering.
-/

open Fir.LeanIR Fir.Compiler.Contract FirTalos.Binary.BinaryModel

open Fir.Wasm Fir.Wasm.Concrete.SpecHeap

namespace BinaryModelClosuresEmpty

theorem linked_shapes_nil {program : ImpureProgram} {entries : Array Lean.Name}
    {art : BinaryArtifact} (h : compileBinaryArtifact program entries = .ok art) :
    moduleClosures art.linked = [] := by
  have hEmpty := (compileBinaryArtifact_invariants h).2.1
  unfold moduleClosures
  have hList : art.linked.runtimeOperations.toList = [] := by
    cases hArr : art.linked.runtimeOperations with
    | mk l =>
      simp [Array.isEmpty, hArr] at hEmpty
      simp [hEmpty]
  simp [hList]

theorem resolved_shape_survives {art : BinaryArtifact} {f : Lean.Name}
    {ks : Array AbiKind} {arity fixed : Nat} {result : AbiKind}
    (op : RuntimeOp.partialApply f arity fixed ks result ∈ art.source.runtimeOperations)
    (resolved : (ClosureTables.ofModule art.source).resolves f ks = true) :
    (f, ks) ∈ binaryClosures art :=
  mem_moduleClosures.mpr ⟨⟨arity, fixed, result, op⟩, resolved⟩

#print axioms linked_shapes_nil
#print axioms resolved_shape_survives

end BinaryModelClosuresEmpty
