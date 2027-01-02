module

public import FirTalos.Binary.AllocOpsPlaced
public import FirTalos.HostedClosureTables
import all Fir.Wasm.Emit.ResidentClosureAllocation
import all FirTalos.Binary.AllocOpsPlaced

/-!
# A linked binary has all positions of its closures

The linker writes the position of a function and the position of a descriptor into the code that builds a closure. It
refuses a position that does not fit 32 bits. So the closure tables of a compiled binary resolve.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.HelperStays
open Lean Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler.Contract
open FirTalos.Binary.CoreHelperStays FirTalos.HostedSteps
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Linker (bind_ok)
open Fir.Wasm.Emit.ResidentLinker (applyStep)
open private helperKey? partialApplicationFunctionForKey checkedWord
  from Fir.Wasm.Emit.ResidentClosureAllocation
open Fir.Wasm.Emit.ResidentClosureAllocation (HelperKey HelperKey.fields HelperKey.result Binding
  Binding.key Binding.function RewriteBinding)
open private papOperations papRewrites papRewriteStep papRewriteStep_entry pap_success helper_key_of papBinding_metadata
  checkedWord_entry index_lookup from FirTalos.Binary.AllocOpsPlaced

private theorem foldlM_step {ε α β : Type} {f : β → α → Except ε β} :
    ∀ {xs : List α} {b out : β}, xs.foldlM f b = .ok out → ∀ x ∈ xs, ∃ a c, f a x = .ok c
  | [], _, _, _, _, mem => nomatch mem
  | y :: ys, b, out, ok, x, mem => by
    rw [List.foldlM_cons] at ok
    obtain ⟨c, one, rest⟩ := bind_ok ok
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨b, c, one⟩
    · exact foldlM_step rest x mem

private theorem descriptor_fits {indices : Std.HashMap (Array AbiKind) Nat} {ordinal : Nat}
    {fields : Array AbiKind} {result : AbiKind} {f : Function}
    (ok : ResidentClosureAllocation.partialApplicationFunction indices ordinal fields result = .ok f) :
    ∃ i, indices.get? fields = some i ∧ i < UInt32.size := by
  unfold ResidentClosureAllocation.partialApplicationFunction partialApplicationFunctionForKey at ok
  dsimp only at ok
  split at ok
  · cases found : indices.get? fields with
    | none => rw [found] at ok; cases ok
    | some i =>
      rw [found] at ok
      obtain ⟨_, word, _⟩ := bind_ok ok
      exact ⟨i, rfl, (checkedWord_entry word).1⟩
  · cases ok

/-- The step refuses a partial application whose function or descriptor has no position of 32 bits. -/
theorem partialApplications_positions :
    CoreStepSpec .partialApplications (fun m _ => ∀ fn arity fixed fields result,
      .partialApply fn arity fixed fields result ∈ m.runtimeOperations →
      (∃ i, (papTargetIndices m.closureDispatch).get? fn = some i ∧ i < UInt32.size) ∧
        ∃ i, (papDescriptorIndices m.closureDescriptors).get? fields = some i ∧ i < UInt32.size) where
  notTail := rfl
  notMat := rfl
  install m out ok := by
    refine ⟨[], fun fn arity fixed fields result used => ?_, (fun _ mem => nomatch mem), (fun _ mem => nomatch mem)⟩
    unfold applyStep at ok
    obtain ⟨bs, rewrites, built, table, _, _⟩ := pap_success (CompiledAbi.transform_ok ok)
    unfold papRewrites at table
    rw [← Array.foldlM_toList] at table
    obtain ⟨_, _, one⟩ := foldlM_step table (.partialApply fn arity fixed fields result)
      (Array.mem_toList_iff.mpr (Array.mem_filter.mpr ⟨used, rfl⟩))
    obtain ⟨_, _, _, _, _, _, _, i, same, target, fits, name, _, _⟩ := papRewriteStep_entry one
    cases same
    obtain ⟨b, mem, key, _⟩ := helper_key_of name
    obtain ⟨_, _, _, emit, _⟩ := papBinding_metadata built mem
    rw [key] at emit
    exact ⟨⟨i, target, fits⟩, descriptor_fits emit⟩

/-- **The closure tables of a compiled binary resolve.** -/
theorem closuresResolve_of_binary {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (compiled : compileBinaryArtifact program entries = .ok art) : ClosuresResolve art.source := by
  intro f arity fixed ks result used
  obtain ⟨m, _, tables, there, positions, _⟩ :=
    compiled_at_partialApplications partialApplications_positions compiled used
  obtain ⟨⟨i, target, ilt⟩, j, descriptor, jlt⟩ := positions _ _ _ _ _ there
  obtain ⟨targets, descriptors⟩ := compiled_prepared_tables_nodup compiled
  rw [show m.closureDispatch = _ from congrArg Prod.fst tables] at target
  rw [show m.closureDescriptors = _ from congrArg Prod.snd tables] at descriptor
  obtain ⟨_, produced, renamed, _⟩ := Renaming.compiled_same compiled
  cases Except.ok.inj ((compileBinaryArtifact_source compiled).symm.trans produced)
  have valid := Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success produced
  have mem : f ∈ art.source.closureDispatch := Array.mem_toList_iff.mp
    ((((Renaming.names_iff _).mp (Renaming.valid_shape valid).1).2.2.2 _ (Array.mem_toList_iff.mpr used)).1 f rfl)
  have one : closureTargetId art.source.closureDispatch f = .ok (UInt32.ofNat i) := by
    rw [← renamed.targets f mem]
    simp [closureTargetId, ClosureDispatchTable.resolve?, index_lookup targets target, uint32Field, ilt]
  have two : closureDescriptorId art.source.closureDescriptors ks = .ok (UInt32.ofNat j) := by
    rw [← renamed.descriptors]
    simp [closureDescriptorId, ClosureDescriptorTable.resolve?, index_lookup descriptors descriptor, uint32Field, jlt]
  simp [ClosureTables.ofModule, ClosureTables.resolves, one, two, Except.isOk, Except.toBool,
    mem_packedShapes.mpr ⟨_, _, _, used⟩]

end FirTalos.Binary.HelperStays
