import FirTalos.Correctness.ABI
import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Lower
import Fir.Wasm.Validate
import FirBlueprint.Targets.PairInvariant

/-! Generic closure-table coverage for symbolic module shape validation.

For any `ops : Array RuntimeOp`, `collectClosureDispatch ops` covers every
`closureTarget?` and `collectClosureDescriptors ops` covers every
`closureDescriptor?` occurring in `ops`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open private hashSetOfArray from Fir.Wasm.Validate

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem mem_foldl_collectUnique {α β : Type} [BEq β] [LawfulBEq β]
    (extract : α → Option β) (xs : List α) (acc : Array β) {b : β}
    (found : b ∈ acc ∨ ∃ a ∈ xs, extract a = some b) :
    b ∈ xs.foldl (init := acc) fun seen a =>
      match extract a with
      | none => seen
      | some x => if seen.contains x then seen else seen.push x := by
  induction xs generalizing acc with
  | nil =>
    rcases found with mem | ⟨_, hMem, _⟩
    · exact mem
    · cases hMem
  | cons a rest ih =>
    simp only [List.foldl_cons]
    apply ih
    cases hExtract : extract a with
    | none =>
      rcases found with mem | ⟨a', hMem, hEq⟩
      · exact Or.inl mem
      · rcases List.mem_cons.mp hMem with rfl | hRest
        · rw [hExtract] at hEq
          cases hEq
        · exact Or.inr ⟨a', hRest, hEq⟩
    | some x =>
      have memNext : ∀ y ∈ acc, y ∈ (if acc.contains x then acc else acc.push x) := by
        intro y hy
        split
        · exact hy
        · exact Array.mem_push_of_mem x hy
      have xMemNext : x ∈ (if acc.contains x then acc else acc.push x) := by
        split
        · rename_i hContains
          exact Array.mem_of_contains_eq_true hContains
        · exact Array.mem_push_self
      rcases found with mem | ⟨a', hMem, hEq⟩
      · exact Or.inl (memNext b mem)
      · rcases List.mem_cons.mp hMem with rfl | hRest
        · rw [hExtract] at hEq
          cases Option.some.inj hEq
          exact Or.inl xMemNext
        · exact Or.inr ⟨a', hRest, hEq⟩

private theorem hashSetOfArray_contains_of_mem {α : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] (values : Array α) {x : α} (mem : x ∈ values) :
    (hashSetOfArray values).contains x = true := by
  unfold hashSetOfArray
  rw [← Array.foldl_toList]
  have go (xs : List α) (seen : Std.HashSet α)
      (found : x ∈ xs ∨ seen.contains x = true) :
      (xs.foldl (fun seen value => seen.insert value) seen).contains x = true := by
    induction xs generalizing seen with
    | nil => simpa using found
    | cons hd tail ih =>
      apply ih
      rcases found with member | present
      · rcases List.mem_cons.mp member with rfl | tailMember
        · exact Or.inr (by simp)
        · exact Or.inl tailMember
      · exact Or.inr (by simp [Std.HashSet.contains_insert, present])
  exact go _ _ (Or.inl (Array.mem_toList_iff.mpr mem))

private theorem transport_fold {α β : Type} {xs : List α} {x : β}
    {f g : Array β → α → Array β}
    (mem : x ∈ xs.foldl f #[]) (same : ∀ a b, f a b = g a b) :
    x ∈ xs.foldl g #[] := by
  rw [← show f = g from funext fun a => funext (same a)]
  exact mem

/-- Every `closureTarget?` occurring in `ops` belongs to `collectClosureDispatch ops`. -/
theorem mem_collectClosureDispatch_of_closureTarget?
    (ops : Array RuntimeOp) {op : RuntimeOp} {name : Name}
    (mem : op ∈ ops) (target : op.closureTarget? = some name) :
    name ∈ collectClosureDispatch ops := by
  unfold collectClosureDispatch
  rw [← Array.foldl_toList]
  have found := mem_foldl_collectUnique RuntimeOp.closureTarget? ops.toList #[]
    (Or.inr ⟨op, Array.mem_toList_iff.mpr mem, target⟩)
  refine transport_fold found ?_
  intro seen o
  cases h : RuntimeOp.closureTarget? o <;> rfl

/-- Every `closureDescriptor?` occurring in `ops` belongs to `collectClosureDescriptors ops`. -/
theorem mem_collectClosureDescriptors_of_closureDescriptor?
    (ops : Array RuntimeOp) {op : RuntimeOp} {descriptor : Array AbiKind}
    (mem : op ∈ ops) (desc : op.closureDescriptor? = some descriptor) :
    descriptor ∈ collectClosureDescriptors ops := by
  unfold collectClosureDescriptors
  rw [← Array.foldl_toList]
  have found := mem_foldl_collectUnique RuntimeOp.closureDescriptor? ops.toList #[]
    (Or.inr ⟨op, Array.mem_toList_iff.mpr mem, desc⟩)
  refine transport_fold found ?_
  intro seen o
  cases h : RuntimeOp.closureDescriptor? o <;> rfl

/-- Hash-set lookup for `collectClosureDispatch ops` succeeds on every `closureTarget?` in `ops`. -/
theorem hashSetOfArray_collectClosureDispatch_contains
    (ops : Array RuntimeOp) {op : RuntimeOp} {name : Name}
    (mem : op ∈ ops) (target : op.closureTarget? = some name) :
    (hashSetOfArray (collectClosureDispatch ops)).contains name = true :=
  hashSetOfArray_contains_of_mem (collectClosureDispatch ops)
    (mem_collectClosureDispatch_of_closureTarget? ops mem target)

/-- Hash-set lookup for `collectClosureDescriptors ops` succeeds on every `closureDescriptor?` in `ops`. -/
theorem hashSetOfArray_collectClosureDescriptors_contains
    (ops : Array RuntimeOp) {op : RuntimeOp} {descriptor : Array AbiKind}
    (mem : op ∈ ops) (desc : op.closureDescriptor? = some descriptor) :
    (hashSetOfArray (collectClosureDescriptors ops)).contains descriptor = true :=
  hashSetOfArray_contains_of_mem (collectClosureDescriptors ops)
    (mem_collectClosureDescriptors_of_closureDescriptor? ops mem desc)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
