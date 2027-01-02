module

public import FirTalos.Binary.RoutedOperationSet
public import FirTalos.Binary.RuntimeLayout

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalSlots

open Fir.Wasm

mutual

private theorem noCheckedDec_of_noTargets (p : List Instruction)
    (noDec : ∀ a o, CallTarget.runtime (.dec a true o) ∉ FirTalos.Linker.targets p) :
    FirTalos.Linker.NoCheckedDec p := by
  cases p with
  | nil => rw [FirTalos.Linker.NoCheckedDec.eq_def]; trivial
  | cons i rest =>
      rw [FirTalos.Linker.NoCheckedDec.eq_def]
      constructor
      · apply noCheckedDecInst_of_noTargetsOne
        intro a o hit
        apply noDec a o
        simp only [FirTalos.Linker.targets, List.mem_append]
        exact Or.inl hit
      · apply noCheckedDec_of_noTargets
        intro a o hit
        apply noDec a o
        simp only [FirTalos.Linker.targets, List.mem_append]
        exact Or.inr hit
termination_by sizeOf p
decreasing_by
  all_goals subst p
  all_goals simp_wf
  omega

private theorem noCheckedDecInst_of_noTargetsOne (i : Instruction)
    (noDec : ∀ a o, CallTarget.runtime (.dec a true o) ∉ FirTalos.Linker.targetsOne i) :
    FirTalos.Linker.NoCheckedDecInst i := by
  cases i with
  | call target =>
      cases target with
      | declaration name => simp [FirTalos.Linker.NoCheckedDecInst]
      | runtime op =>
          cases op with
          | dec amount checked owned =>
              cases checked with
              | false => simp [FirTalos.Linker.NoCheckedDecInst]
              | true =>
                  have missing := noDec amount owned
                  have hit : CallTarget.runtime (.dec amount true owned) ∈
                      FirTalos.Linker.targetsOne (.call (.runtime (.dec amount true owned))) := by
                    simp [FirTalos.Linker.targetsOne]
                  exact (missing hit).elim
          | _ => simp [FirTalos.Linker.NoCheckedDecInst]
  | block label body =>
      rw [FirTalos.Linker.NoCheckedDecInst.eq_def]
      apply noCheckedDec_of_noTargets
      intro a o hit
      apply noDec a o
      simpa [FirTalos.Linker.targetsOne] using hit
  | loop label body =>
      rw [FirTalos.Linker.NoCheckedDecInst.eq_def]
      apply noCheckedDec_of_noTargets
      intro a o hit
      apply noDec a o
      simpa [FirTalos.Linker.targetsOne] using hit
  | ifElse yes no =>
      rw [FirTalos.Linker.NoCheckedDecInst.eq_def]
      constructor
      · apply noCheckedDec_of_noTargets
        intro a o hit
        apply noDec a o
        simp only [FirTalos.Linker.targetsOne, List.mem_append]
        exact Or.inl hit
      · apply noCheckedDec_of_noTargets
        intro a o hit
        apply noDec a o
        simp only [FirTalos.Linker.targetsOne, List.mem_append]
        exact Or.inr hit
  | _ => rw [FirTalos.Linker.NoCheckedDecInst.eq_def]; trivial
termination_by sizeOf i
decreasing_by
  all_goals subst i
  all_goals simp_wf
  omega

end

theorem noCheckedDec_of_table {fs : Array Function}
    (absent : ∀ a o, RuntimeOp.dec a true o ∉ collectRuntimeOps fs) :
    ∀ f ∈ fs, FirTalos.Linker.NoCheckedDec f.body := by
  intro f member
  apply noCheckedDec_of_noTargets
  intro a o callMember
  apply absent a o
  exact (FirTalos.RoutedOps.mem_collectRuntimeOps (functions := fs)
    (op := .dec a true o)).2 ⟨f, member, callMember⟩

end FirTalos.Binary.ExternalSlots
