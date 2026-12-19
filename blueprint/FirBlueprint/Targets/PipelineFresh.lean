import FirTalos.ConcreteSupportedExportCorrectness
import FirBlueprint.Targets.RcFlowTail
import FirBlueprint.Targets.ApplyArgumentEnv

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem codeBinders_rcPrefix
    (x : FVarId) (steps : List (Bool × Nat)) (tail : LCNF.Code .impure) :
    Fir.LeanIR.ImpureHygiene.codeBinders (rcPrefix x steps tail) =
      Fir.LeanIR.ImpureHygiene.codeBinders tail := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨isInc, count⟩
      cases isInc with
      | true =>
          change Fir.LeanIR.ImpureHygiene.codeBinders
            (.inc x count true false (rcPrefix x rest tail)) =
            Fir.LeanIR.ImpureHygiene.codeBinders tail
          rw [Fir.LeanIR.ImpureHygiene.codeBinders]
          exact ih
      | false =>
          change Fir.LeanIR.ImpureHygiene.codeBinders
            (.dec x count true false none (rcPrefix x rest tail)) =
            Fir.LeanIR.ImpureHygiene.codeBinders tail
          rw [Fir.LeanIR.ImpureHygiene.codeBinders]
          exact ih

private theorem pipeline_entry_hygiene
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {pap decl : LCNF.LetDecl .impure} {steps : List (Bool × Nat)} {k : LCNF.Code .impure}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program ctx
      (.let pap (rcPrefix pap.fvarId steps (.let decl k))) sm sf target hosts) :
    (∀ p ∈ spec.sourceDeclaration.params.toList, p.fvarId.name ≠ pap.fvarId.name) ∧
      (∀ p ∈ spec.sourceDeclaration.params.toList, p.fvarId.name ≠ decl.fvarId.name) ∧
      pap.fvarId.name ≠ decl.fvarId.name := by
  have hMem : spec.sourceDeclaration ∈ program.decls := by
    obtain ⟨_, i, hi, hEq, _⟩ :=
      Array.find?_eq_some_iff_getElem.mp spec.sourceDeclarationFound
    rw [← hEq]
    exact Array.getElem_mem hi
  have hDeclHyg : Fir.LeanIR.ImpureHygiene.declHygienic spec.sourceDeclaration = true :=
    (Array.all_eq_true'.mp spec.programSupported.impureHygienic) _ hMem
  have hUnique := Fir.LeanIR.ImpureHygiene.declHygienic_binderNamesUnique hDeclHyg
  unfold Fir.LeanIR.ImpureHygiene.BinderNamesUnique Fir.LeanIR.ImpureHygiene.declBinders at hUnique
  rw [spec.sourceDeclarationBody] at hUnique
  dsimp only at hUnique
  have hCode :
      Fir.LeanIR.ImpureHygiene.codeBinders
          (.let pap (rcPrefix pap.fvarId steps (.let decl k))) =
        pap.fvarId :: decl.fvarId :: Fir.LeanIR.ImpureHygiene.codeBinders k := by
    rw [Fir.LeanIR.ImpureHygiene.codeBinders, codeBinders_rcPrefix,
      Fir.LeanIR.ImpureHygiene.codeBinders]
  rw [hCode] at hUnique
  obtain ⟨_, hBody, hCross⟩ := List.pairwise_append.mp hUnique
  have hPapNeDecl : pap.fvarId.name ≠ decl.fvarId.name :=
    (List.pairwise_cons.mp hBody).1 decl.fvarId (List.mem_cons_self ..)
  refine ⟨?_, ?_, hPapNeDecl⟩
  · intro p hp
    exact hCross p.fvarId
      (List.mem_map_of_mem (f := fun param : LCNF.Param .impure => param.fvarId) hp)
      pap.fvarId (List.mem_cons_self ..)
  · intro p hp
    exact hCross p.fvarId
      (List.mem_map_of_mem (f := fun param : LCNF.Param .impure => param.fvarId) hp)
      decl.fvarId (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- From actual program hygiene, the entry PAP binder `pap.fvarId` is unbound
in the initial environment produced by `bindParams`. -/
theorem pipeline_entry_pap_fresh
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
    {pap decl : LCNF.LetDecl .impure} {steps : List (Bool × Nat)} {k : LCNF.Code .impure}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program ctx
      (.let pap (rcPrefix pap.fvarId steps (.let decl k))) sm sf target hosts)
    {actuals : Array Value} {env : Env}
    (bound : bindParams spec.sourceDeclaration.params actuals = .ok env) :
    lookup env pap.fvarId = none :=
  lookup_none_of_bindParams bound (pipeline_entry_hygiene spec).1


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
