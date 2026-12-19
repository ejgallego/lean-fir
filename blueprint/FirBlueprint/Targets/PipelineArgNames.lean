import FirTalos.ConcreteFinalLcnfTyping
import Batteries.Data.List.Lemmas

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Successful classification supplies a local kind for each free
variable in the row. The variable may occur more than once. -/
theorem findLocalKind?_of_mapM_supportedArgKind?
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
      exact List.exists_mapM_eq_some_iff.mp ⟨ksList, hlist⟩ (.fvar id) hlistMem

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

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
