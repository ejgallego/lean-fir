import Fir.Wasm.ABI

open Lean Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem mem_firstUseStep_iff {α β : Type} [BEq β] [LawfulBEq β]
    (extract : α → Option β) (acc : Array β) (x : α) (y : β) :
    y ∈ (match extract x with
      | none => acc
      | some v => if acc.contains v then acc else acc.push v) ↔
    y ∈ acc ∨ extract x = some y := by
  cases h : extract x with
  | none =>
    simp
  | some v =>
    dsimp only
    split
    · rename_i hContains
      have hv : v ∈ acc := by simpa using hContains
      constructor
      · intro hy
        exact Or.inl hy
      · rintro (hy | hEq)
        · exact hy
        · cases hEq
          exact hv
    · simp [Array.mem_push, eq_comm]

private theorem mem_collectFirstUse_foldl {α β : Type} [BEq β] [LawfulBEq β]
    (extract : α → Option β) (step : Array β → α → Array β)
    (hstep : ∀ acc x, step acc x =
      match extract x with
      | none => acc
      | some v => if acc.contains v then acc else acc.push v)
    (xs : List α) (init : Array β) (y : β) :
    y ∈ xs.foldl (init := init) step ↔
    y ∈ init ∨ ∃ x ∈ xs, extract x = some y := by
  induction xs generalizing init with
  | nil =>
    simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, hstep, mem_firstUseStep_iff, List.mem_cons,
      exists_eq_or_imp, or_assoc]

private theorem mem_collectFirstUse_iff {α β : Type} [BEq β] [LawfulBEq β]
    (extract : α → Option β) (step : Array β → α → Array β)
    (hstep : ∀ acc x, step acc x =
      match extract x with
      | none => acc
      | some v => if acc.contains v then acc else acc.push v)
    (xs : Array α) (y : β) :
    y ∈ xs.foldl (init := #[]) step ↔
    ∃ x ∈ xs, extract x = some y := by
  rw [← Array.foldl_toList, mem_collectFirstUse_foldl extract step hstep]
  simp

/-- Any `partialApply` operation in `operations` records both its target function
name in `collectClosureDispatch operations` and its capture-kind descriptor in
`collectClosureDescriptors operations`. -/
theorem partialApply_mem_tables
    {operations : Array RuntimeOp} {fn : Name} {arity fixed : Nat}
    {fields : Array AbiKind} {kind : AbiKind}
    (mem : .partialApply fn arity fixed fields kind ∈ operations) :
    fn ∈ collectClosureDispatch operations ∧
      fields ∈ collectClosureDescriptors operations := by
  let : LawfulBEq AbiKind := {
    eq_of_beq := by
      intro a b h
      cases a <;> cases b <;> first | rfl | contradiction
    rfl := by intro a; cases a <;> rfl }
  constructor
  · unfold collectClosureDispatch
    exact (mem_collectFirstUse_iff RuntimeOp.closureTarget? _
      (fun _ x => by cases x.closureTarget? <;> rfl) operations fn).mpr
      ⟨.partialApply fn arity fixed fields kind, mem, rfl⟩
  · unfold collectClosureDescriptors
    exact (mem_collectFirstUse_iff RuntimeOp.closureDescriptor? _
      (fun _ x => by cases x.closureDescriptor? <;> rfl) operations fields).mpr
      ⟨.partialApply fn arity fixed fields kind, mem, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
