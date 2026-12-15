import FirBlueprint.Targets.PapScanChain

/-! Exact ordered filtering of closure-dispatch candidate rows.

These results strengthen the sublist and membership facts in `PapScanChain` to
exact list equality (preserving both row order and multiplicity) between
filtering `p.decls` before `compileClosureCandidatesForTarget` and filtering the
resulting flattened candidate rows with `keepRow`. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Predicate selecting closure-dispatch candidate rows whose `.closureMatches`
guard targets a declaration name in `names`. -/
def keepRow (names : Array Name)
    (row : List Fir.Wasm.Instruction × List Fir.Wasm.Instruction) : Bool :=
  match row.1 with
  | [_, .call (.runtime (.closureMatches fn _ _))] => names.contains fn
  | _ => false

/-- On any candidate row with a `.closureMatches` guard, `keepRow` evaluates to
`names.contains fn`. -/
theorem keepRow_matcher (names : Array Name) (closureId : FVarId)
    (fn : Name) (arity fixed : Nat) (branch : List Fir.Wasm.Instruction) :
    keepRow names
      ([.localGet closureId, .call (.runtime (.closureMatches fn arity fixed))], branch) =
      names.contains fn :=
  rfl

/-- Every candidate row emitted for `target` is classified by `keepRow names`
according to whether `target.name` is in `names`. -/
theorem keepRow_of_mem_compileClosureCandidatesForTarget
    {program : ImpureProgram}
    {declId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Fir.Wasm.Instruction} {argumentKinds : Array AbiKind}
    (names : Array Name)
    {target : LCNF.Decl .impure}
    {row : List Fir.Wasm.Instruction × List Fir.Wasm.Instruction}
    (hMem : row ∈ compileClosureCandidatesForTarget program declId closureId resultKind
      argumentCode argumentKinds target) :
    keepRow names row = names.contains target.name := by
  obtain ⟨_, _, _, _, _, hMatcher⟩ := closureCandidateRow_matcher_of_mem_target hMem
  unfold keepRow
  rw [hMatcher]

private theorem list_filter_flatMap_eq_flatMap_filter
    {α β : Type _} (p : α → Bool) (q : β → Bool) (f : α → List β)
    (hCompat : ∀ a, ∀ b ∈ f a, q b = p a) :
    ∀ xs : List α, (xs.filter p).flatMap f = (xs.flatMap f).filter q
  | [] => rfl
  | a :: xs => by
      have ih := list_filter_flatMap_eq_flatMap_filter p q f hCompat xs
      simp only [List.flatMap_cons, List.filter_append]
      cases hp : p a with
      | true =>
          have hAll : ∀ b ∈ f a, q b = true := fun b hb => by
            rw [hCompat a b hb, hp]
          have hKeep : (f a).filter q = f a :=
            List.filter_eq_self.mpr hAll
          simp only [List.filter_cons, hp, ↓reduceIte, List.flatMap_cons, hKeep, ih]
      | false =>
          have hNone : ∀ b ∈ f a, q b = false := fun b hb => by
            rw [hCompat a b hb, hp]
          have hDrop : (f a).filter q = [] :=
            List.filter_eq_nil_iff.mpr fun b hb => by simp [hNone b hb]
          simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, hDrop,
            List.nil_append, ih]

/-- Filtering `p.decls` by `names` before emitting closure-dispatch candidate
rows produces the exact same ordered list (including multiplicity) as emitting
candidate rows for all of `p.decls` and filtering by `keepRow names`. -/
theorem closureCandidateRows_filtered_eq_filter_keepRow
    (p : ImpureProgram) (names : Array Name)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Fir.Wasm.Instruction) (argumentKinds : Array AbiKind) :
    (p.decls.filter (fun d => names.contains d.name)).toList.flatMap
        (compileClosureCandidatesForTarget p declId closureId resultKind
          argumentCode argumentKinds) =
      (p.decls.toList.flatMap
        (compileClosureCandidatesForTarget p declId closureId resultKind
          argumentCode argumentKinds)).filter (keepRow names) := by
  rw [Array.toList_filter]
  exact list_filter_flatMap_eq_flatMap_filter
    (fun d => names.contains d.name)
    (keepRow names)
    (compileClosureCandidatesForTarget p declId closureId resultKind
      argumentCode argumentKinds)
    (fun target _ hMem => keepRow_of_mem_compileClosureCandidatesForTarget names hMem)
    p.decls.toList

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
