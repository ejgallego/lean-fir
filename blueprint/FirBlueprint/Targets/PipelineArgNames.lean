import FirTalos.ConcreteFinalLcnfTyping
import FirBlueprint.Targets.ReturnKindAt

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem fvarId_eq_of_name_eq {a b : FVarId} (h : a.name = b.name) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem list_mapM_option_mem {α β : Type} {f : α → Option β}
    {xs : List α} {ys : List β} {a : α}
    (h : xs.mapM f = some ys) (hmem : a ∈ xs) :
    ∃ b, f a = some b := by
  induction xs generalizing ys with
  | nil => simp at hmem
  | cons head tail ih =>
      cases hhead : f head with
      | none => simp [hhead] at h
      | some headVal =>
          cases htail : tail.mapM f with
          | none => simp [hhead, htail] at h
          | some tailVals =>
              rcases List.mem_cons.mp hmem with rfl | htailMem
              · exact ⟨headVal, hhead⟩
              · exact ih htail htailMem

private theorem findLocalKind?_of_mapM_supportedArgKind?
    {locals : LocalKinds} {args : Array (LCNF.Arg .impure)} {ks : Array AbiKind}
    {id : FVarId}
    (h : args.mapM (supportedArgKind? locals) = some ks)
    (hmem : LCNF.Arg.fvar id ∈ args) :
    ∃ k, findLocalKind? locals id = some k := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hlist : args.toList.mapM (supportedArgKind? locals) with
  | none => simp [hlist] at h
  | some ksList =>
      have hlistMem : LCNF.Arg.fvar id ∈ args.toList := Array.mem_def.mp hmem
      obtain ⟨k, harg⟩ := list_mapM_option_mem hlist hlistMem
      exact ⟨k, harg⟩

/-- Every `.fvar id` argument accepted under `semanticParameterLocalKinds`
refers to some parameter in `ps`. -/
theorem fvar_arg_mem_params_of_mapM_supportedArgKind?
    {locals : LocalKinds} {ps : Array (LCNF.Param .impure)}
    {kinds : Array AbiKind} {args : Array (LCNF.Arg .impure)}
    {ks : Array AbiKind} {id : FVarId}
    (h : args.mapM (supportedArgKind? locals) = some ks)
    (hlocals : locals = semanticParameterLocalKinds ps.toList kinds.toList)
    (hmem : LCNF.Arg.fvar id ∈ args) :
    ∃ param ∈ ps, param.fvarId = id := by
  subst hlocals
  obtain ⟨k, hfound⟩ := findLocalKind?_of_mapM_supportedArgKind? h hmem
  obtain ⟨i, param, hparamAt, hnameEq, _⟩ :=
    findLocalKind?_semanticParameterLocalKinds_inv hfound
  exact ⟨param, Array.mem_of_getElem? hparamAt, fvarId_eq_of_name_eq hnameEq⟩

/-- Every `.fvar id` argument accepted under a single-binding extension of
`semanticParameterLocalKinds` either refers to some parameter in `ps` or equals
the inserted binder `x`. -/
theorem fvar_arg_mem_params_or_eq_of_mapM_supportedArgKind?
    {locals : LocalKinds} {ps : Array (LCNF.Param .impure)}
    {kinds : Array AbiKind} {x : FVarId} {kind : AbiKind}
    {args : Array (LCNF.Arg .impure)} {ks : Array AbiKind} {id : FVarId}
    (h : args.mapM (supportedArgKind? locals) = some ks)
    (hlocals :
      locals = insertLocal (semanticParameterLocalKinds ps.toList kinds.toList) x kind)
    (hmem : LCNF.Arg.fvar id ∈ args) :
    (∃ param ∈ ps, param.fvarId = id) ∨ id = x := by
  subst hlocals
  obtain ⟨k, hfound⟩ := findLocalKind?_of_mapM_supportedArgKind? h hmem
  rw [Fir.Wasm.findLocalKind?_insertLocal] at hfound
  by_cases hsame : x.name = id.name
  · exact Or.inr (fvarId_eq_of_name_eq hsame.symm)
  · rw [ite_eq_right hsame] at hfound
    obtain ⟨i, param, hparamAt, hnameEq, _⟩ :=
      findLocalKind?_semanticParameterLocalKinds_inv hfound
    exact Or.inl ⟨param, Array.mem_of_getElem? hparamAt, fvarId_eq_of_name_eq hnameEq⟩

/-- A validated partial application establishes `args.mapM (supportedArgKind? locals)`. -/
theorem supportedPartialApply_mapM_supportedArgKind?
    {program : Fir.LeanIR.ImpureProgram} {locals : LocalKinds}
    {declared : AbiKind} {name : Name} {args : Array (LCNF.Arg .impure)}
    (h : supportedPartialApply program locals declared name args = true) :
    ∃ ks, args.mapM (supportedArgKind? locals) = some ks := by
  unfold supportedPartialApply at h
  cases hdecl : program.findDecl? name <;>
    cases hargs : args.mapM (supportedArgKind? locals) <;>
    simp [hdecl, hargs] at h
  exact ⟨_, rfl⟩

/-- A validated closure call establishes `args.mapM (supportedArgKind? locals)`. -/
theorem supportedClosureCall_mapM_supportedArgKind?
    {program : Fir.LeanIR.ImpureProgram} {locals : LocalKinds}
    {declared : AbiKind} {closureId : FVarId} {args : Array (LCNF.Arg .impure)}
    (h : supportedClosureCall program locals declared closureId args = true) :
    ∃ ks, args.mapM (supportedArgKind? locals) = some ks := by
  unfold supportedClosureCall at h
  cases hclos : findLocalKind? locals closureId <;>
    cases hargs : args.mapM (supportedArgKind? locals) <;>
    simp [hclos, hargs] at h
  exact ⟨_, rfl⟩

/-- Specialization of `fvar_arg_mem_params_of_mapM_supportedArgKind?` to
`supportedPartialApply`. -/
theorem fvar_arg_mem_params_of_supportedPartialApply
    {program : Fir.LeanIR.ImpureProgram} {locals : LocalKinds}
    {declared : AbiKind} {name : Name}
    {ps : Array (LCNF.Param .impure)} {kinds : Array AbiKind}
    {args : Array (LCNF.Arg .impure)} {id : FVarId}
    (h : supportedPartialApply program locals declared name args = true)
    (hlocals : locals = semanticParameterLocalKinds ps.toList kinds.toList)
    (hmem : LCNF.Arg.fvar id ∈ args) :
    ∃ param ∈ ps, param.fvarId = id := by
  obtain ⟨ks, hmap⟩ := supportedPartialApply_mapM_supportedArgKind? h
  exact fvar_arg_mem_params_of_mapM_supportedArgKind? hmap hlocals hmem

/-- Specialization of `fvar_arg_mem_params_or_eq_of_mapM_supportedArgKind?` to
`supportedClosureCall`. -/
theorem fvar_arg_mem_params_or_eq_of_supportedClosureCall
    {program : Fir.LeanIR.ImpureProgram} {locals : LocalKinds}
    {declared : AbiKind} {closureId : FVarId}
    {ps : Array (LCNF.Param .impure)} {kinds : Array AbiKind}
    {x : FVarId} {kind : AbiKind}
    {args : Array (LCNF.Arg .impure)} {id : FVarId}
    (h : supportedClosureCall program locals declared closureId args = true)
    (hlocals :
      locals = insertLocal (semanticParameterLocalKinds ps.toList kinds.toList) x kind)
    (hmem : LCNF.Arg.fvar id ∈ args) :
    (∃ param ∈ ps, param.fvarId = id) ∨ id = x := by
  obtain ⟨ks, hmap⟩ := supportedClosureCall_mapM_supportedArgKind? h
  exact fvar_arg_mem_params_or_eq_of_mapM_supportedArgKind? hmap hlocals hmem

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
