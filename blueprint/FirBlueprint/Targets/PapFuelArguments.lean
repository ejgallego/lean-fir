import FirTalos.ConcreteCompilerCorrectness

/-!
Exact instruction-shape characterization for adapted constructor argument rows.

Under the premises of `ConstructorArgsCompiled.structuredFlatProgram` (with no
existential physical argument list), every adapted instruction is either
`Wasm.Instruction.const 0` or `Wasm.Instruction.localGet j`, and more strongly
there is exactly one adapted instruction per source argument in source order,
aligned position-by-position with `.erased` or `findFVar?` lookup in
`functionBindings sourceFunction`.
-/

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.LeanIR.Impure
open FirTalos
open FirTalos.Concrete
open FirTalos.Correctness

/-- Per-position relation matching one source LCNF argument to its adapted Talos
instruction under `sourceFunction`'s local bindings: `.erased` maps to
`Wasm.Instruction.const 0`, and `.fvar fvarId` maps to
`Wasm.Instruction.localGet j` where
`findFVar? (functionBindings sourceFunction) fvarId = some j`. -/
inductive TargetArgInstruction (sourceFunction : Fir.Wasm.Function) :
    LCNF.Arg .impure → Wasm.Instruction → Prop where
  /-- Erasure still occupies one operand position. -/
  | erased :
      TargetArgInstruction sourceFunction .erased (Wasm.Instruction.const 0)
  /-- The caller's binding order determines the local read. -/
  | fvar {fvarId : FVarId} {j : Nat}
      (found : findFVar? (functionBindings sourceFunction) fvarId = some j) :
      TargetArgInstruction sourceFunction (.fvar fvarId) (Wasm.Instruction.localGet j)

/-- Exact source-order, one-instruction-per-argument alignment for adapted
`ConstructorArgsCompiled` rows. -/
theorem constructorArgs_target_forall₂
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {args : List (LCNF.Arg .impure)}
    {argumentCode : List Fir.Wasm.Instruction}
    {fieldKinds : List AbiKind}
    {targetArguments : Wasm.Program}
    (compiled : ConstructorArgsCompiled context args argumentCode fieldKinds)
    (adapted :
      instructions sourceModule sourceFunction labels argumentCode =
        .ok targetArguments) :
    List.Forall₂ (TargetArgInstruction sourceFunction) args targetArguments := by
  induction compiled generalizing targetArguments with
  | nil =>
      have targetEq : targetArguments = [] := by
        have adaptedEq :
            (Except.ok [] : Except AdapterError Wasm.Program) =
              .ok targetArguments := by
          simpa [instructions, pure, Except.pure] using adapted
        exact (Except.ok.inj adaptedEq).symm
      subst targetArguments
      exact .nil
  | erased rest ih =>
      obtain ⟨targetHead, targetRest, headAdapted, restAdapted, targetEq⟩ :=
        instructions_cons_eq_ok adapted
      have targetHeadEq : targetHead = Wasm.Instruction.const 0 := by
        have adaptedEq :
            (Except.ok (Wasm.Instruction.const 0) :
                Except AdapterError Wasm.Instruction) =
              .ok targetHead := by
          simpa [instruction, pure, Except.pure] using headAdapted
        exact (Except.ok.inj adaptedEq).symm
      subst targetHead
      subst targetArguments
      exact .cons .erased (ih restAdapted)
  | @fvar fvarId kind args argumentCode fieldKinds kindFound rest ih =>
      obtain ⟨targetHead, targetRest, headAdapted, restAdapted, targetEq⟩ :=
        instructions_cons_eq_ok adapted
      cases sourceFound :
          findFVar? (functionBindings sourceFunction) fvarId with
      | none =>
          have sourceFound' :
              findFVar?
                (sourceFunction.params.toList ++ sourceFunction.locals.toList)
                fvarId = none := sourceFound
          simp [instruction, sourceFound'] at headAdapted
      | some sourceIndex =>
          have sourceFound' :
              findFVar?
                (sourceFunction.params.toList ++ sourceFunction.locals.toList)
                fvarId = some sourceIndex := sourceFound
          have targetHeadEq :
              targetHead = Wasm.Instruction.localGet sourceIndex := by
            have adaptedEq :
                (Except.ok (Wasm.Instruction.localGet sourceIndex) :
                    Except AdapterError Wasm.Instruction) =
                  .ok targetHead := by
              simpa [instruction, sourceFound', pure, Except.pure] using
                headAdapted
            exact (Except.ok.inj adaptedEq).symm
          subst targetHead
          subst targetArguments
          exact .cons (.fvar sourceFound) (ih restAdapted)

private theorem constructorArgs_lengths
    {context : Fir.Wasm.Context}
    {args : List (LCNF.Arg .impure)}
    {argumentCode : List Fir.Wasm.Instruction}
    {fieldKinds : List AbiKind}
    (compiled : ConstructorArgsCompiled context args argumentCode fieldKinds) :
    argumentCode.length = args.length ∧ fieldKinds.length = args.length := by
  induction compiled with
  | nil => exact ⟨rfl, rfl⟩
  | erased _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩
  | fvar _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

private theorem forall₂_targetArgInstruction_mem
    {sourceFunction : Fir.Wasm.Function}
    {args : List (LCNF.Arg .impure)} {targetArguments : Wasm.Program}
    (aligned : List.Forall₂ (TargetArgInstruction sourceFunction) args targetArguments) :
    ∀ i ∈ targetArguments,
      i = Wasm.Instruction.const 0 ∨ ∃ j, i = Wasm.Instruction.localGet j := by
  induction aligned with
  | nil =>
      intro i hi
      cases hi
  | cons head _ ih =>
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hTail
      · cases head with
        | erased => exact .inl rfl
        | fvar _ => exact .inr ⟨_, rfl⟩
      · exact ih i hTail

/-- Every instruction emitted and adapted from `ConstructorArgsCompiled` is
either `Wasm.Instruction.const 0` or `Wasm.Instruction.localGet j`. -/
theorem constructorArgs_target_mem_shape
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {args : List (LCNF.Arg .impure)}
    {argumentCode : List Fir.Wasm.Instruction}
    {fieldKinds : List AbiKind}
    {targetArguments : Wasm.Program}
    (compiled : ConstructorArgsCompiled context args argumentCode fieldKinds)
    (adapted :
      instructions sourceModule sourceFunction labels argumentCode =
        .ok targetArguments) :
    ∀ i ∈ targetArguments,
      i = Wasm.Instruction.const 0 ∨ ∃ j, i = Wasm.Instruction.localGet j :=
  forall₂_targetArgInstruction_mem (constructorArgs_target_forall₂ compiled adapted)

/-- Length equality between adapted target instructions and source arguments. -/
theorem constructorArgs_target_length
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {args : List (LCNF.Arg .impure)}
    {argumentCode : List Fir.Wasm.Instruction}
    {fieldKinds : List AbiKind}
    {targetArguments : Wasm.Program}
    (compiled : ConstructorArgsCompiled context args argumentCode fieldKinds)
    (adapted :
      instructions sourceModule sourceFunction labels argumentCode =
        .ok targetArguments) :
    targetArguments.length = args.length :=
  (constructorArgs_target_forall₂ compiled adapted).length_eq.symm

private theorem forall₂_targetArgInstruction_getElem?
    {sourceFunction : Fir.Wasm.Function}
    {args : List (LCNF.Arg .impure)} {targetArguments : Wasm.Program}
    (aligned : List.Forall₂ (TargetArgInstruction sourceFunction) args targetArguments) :
    ∀ (k : Nat),
      (args[k]? = some .erased →
        targetArguments[k]? = some (Wasm.Instruction.const 0)) ∧
      (∀ fvarId, args[k]? = some (.fvar fvarId) →
        ∃ j, findFVar? (functionBindings sourceFunction) fvarId = some j ∧
          targetArguments[k]? = some (Wasm.Instruction.localGet j)) := by
  induction aligned with
  | nil =>
      intro k
      exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
  | cons head _ ih =>
      intro k
      cases k with
      | zero =>
          constructor
          · intro h
            cases head with
            | erased => rfl
            | fvar _ => cases h
          · intro fvarId h
            cases head with
            | erased => cases h
            | fvar found =>
                cases h
                exact ⟨_, found, rfl⟩
      | succ k =>
          simpa using ih k

/-- Strengthened per-position characterization of adapted constructor arguments:
exact length equality with `args`, `argumentCode`, and `fieldKinds`, together
with source-order per-position alignment to `Wasm.Instruction.const 0` (for
`.erased`) or `Wasm.Instruction.localGet j` (for `.fvar fvarId` resolved by
`findFVar?` in `functionBindings sourceFunction`). -/
theorem constructorArgs_target_per_position
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {args : List (LCNF.Arg .impure)}
    {argumentCode : List Fir.Wasm.Instruction}
    {fieldKinds : List AbiKind}
    {targetArguments : Wasm.Program}
    (compiled : ConstructorArgsCompiled context args argumentCode fieldKinds)
    (adapted :
      instructions sourceModule sourceFunction labels argumentCode =
        .ok targetArguments) :
    targetArguments.length = args.length ∧
      argumentCode.length = args.length ∧
      fieldKinds.length = args.length ∧
      ∀ (k : Nat),
        (args[k]? = some .erased →
          targetArguments[k]? = some (Wasm.Instruction.const 0)) ∧
        (∀ fvarId, args[k]? = some (.fvar fvarId) →
          ∃ j, findFVar? (functionBindings sourceFunction) fvarId = some j ∧
            targetArguments[k]? = some (Wasm.Instruction.localGet j)) := by
  have aligned := constructorArgs_target_forall₂ compiled adapted
  have ⟨codeLen, kindsLen⟩ := constructorArgs_lengths compiled
  exact ⟨aligned.length_eq.symm, codeLen, kindsLen,
    forall₂_targetArgInstruction_getElem? aligned⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
