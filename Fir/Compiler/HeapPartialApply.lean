import Fir.Compiler.HeapClosureCall
import Fir.LeanIR.Spec.OwnershipParams

/-!
# Partial applications from checked source and compiled arguments

The original values captured by `Spec.evalLet` can differ from the
environment produced by binding erased parameters. The closure proof needs
the original values and the descriptor emitted by `compilePartialArguments`.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

private theorem fold_capture_kinds {α β : Type} {as : Array α}
    {run : β → α → Except CompileError β} {init out : β}
    (field : β → Array AbiKind)
    (ok : as.foldlM run init = .ok out)
    (empty : field init = #[])
    (push : ∀ item ∈ as, ∀ before after, run before item = .ok after →
      ∃ k, field after = (field before).push k ∧ k.isObjectField = true) :
    (field out).size = as.size ∧ ∀ k ∈ field out, k.isObjectField = true := by
  suffices aux : ∀ (items : List α) (acc : β),
      (∀ x ∈ items, x ∈ as) → (∀ k ∈ field acc, k.isObjectField = true) →
      items.foldlM run acc = .ok out →
      (field out).size = (field acc).size + items.length ∧
        ∀ k ∈ field out, k.isObjectField = true by
    rw [← Array.foldlM_toList] at ok
    simpa [empty] using aux as.toList init (by simp) (by simp [empty]) ok
  intro items
  induction items with
  | nil =>
    intro acc _ prev done
    cases done
    exact ⟨rfl, prev⟩
  | cons x rest ih =>
    intro acc mem prev done
    rw [List.foldlM_cons] at done
    cases step : run acc x with
    | error => simp [step, bind, Except.bind] at done
    | ok mid =>
      simp only [step, bind, Except.bind] at done
      obtain ⟨k, new, obj⟩ := push x (mem x List.mem_cons_self) acc mid step
      have good : ∀ a ∈ field mid, a.isObjectField = true := by
        intro a ha
        rw [new, Array.mem_push] at ha
        exact ha.elim (prev a) (fun e => e.symm ▸ obj)
      obtain ⟨n, each⟩ := ih mid (fun y hy => mem y (by simp [hy])) good done
      refine ⟨?_, each⟩
      rw [n, new, Array.size_push, List.length_cons]
      omega

private theorem param_kind {prog : Fir.LeanIR.ImpureProgram} {d : Spec.Decl}
    {p : Spec.Param} {k : AbiKind}
    (obj : (ImpureType.ofExpr? p.type).any (·.isObjectField) = true)
    (ok : checkedDeclarationParamKind prog d p = .ok k) :
    k.isObjectField = true := by
  have typ : ∃ expected, checkedAbiKind? p.type = .ok (some expected) ∧
      expected.isObjectField = true := by
    generalize p.type = ty at obj ⊢
    unfold ImpureType.ofExpr? at obj
    split at obj <;> first
      | contradiction
      | exact ⟨.object, rfl, rfl⟩
      | exact ⟨.tagged, rfl, rfl⟩
      | exact ⟨.tobject, rfl, rfl⟩
      | exact ⟨.erased, rfl, rfl⟩
  obtain ⟨expected, get, field⟩ := typ
  simp only [checkedDeclarationParamKind, get, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at ok
  rw [← ok]
  split <;> first | rfl | assumption

theorem boxed_param_kinds {prog : Fir.LeanIR.ImpureProgram} {d : Spec.Decl}
    {ks : Array AbiKind} (boxed : Spec.boxedABI d = true)
    (ok : checkedDeclarationParameterKinds prog d = .ok ks) :
    ks.size = d.params.size ∧ ∀ k ∈ ks, k.isObjectField = true := by
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp boxed).1).2
  rw [checkedDeclarationParameterKinds, Array.mapM_eq_foldlM_push] at ok
  refine fold_capture_kinds id ok rfl ?_
  intro p mem before after step
  cases kind : checkedDeclarationParamKind prog d p with
  | error => simp [kind, bind, Except.bind] at step
  | ok k =>
    have field := (Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp all p mem)).2
    simp [kind, bind, Except.bind, pure, Except.pure] at step
    exact ⟨k, step.symm, param_kind field kind⟩

private theorem partial_field {ctx : Fir.Wasm.Context} {p : Spec.Param} {expected k : AbiKind}
    {arg : Spec.Arg} {code : List Instruction} (field : expected.isObjectField = true)
    (ok : compilePartialArgument ctx p expected arg = .ok (code, k)) :
    k.isObjectField = true := by
  unfold compilePartialArgument at ok
  cases actual : compileDeclarationArgument ctx p arg with
  | error => simp [actual, bind, Except.bind] at ok
  | ok pair =>
    obtain ⟨instructions, kind⟩ := pair
    simp only [actual, bind, Except.bind] at ok
    split at ok
    · contradiction
    next compatible =>
      cases ok
      have fits : k.leanCompatible expected = true := by simpa using compatible
      cases expected <;> cases k <;> first | rfl | contradiction

theorem compiled_capture_kinds {ctx : Fir.Wasm.Context} {d : Spec.Decl}
    {raw : Array Spec.Arg} {code : List Instruction} {ks : Array AbiKind}
    (boxed : Spec.boxedABI d = true) (lt : raw.size < d.params.size)
    (ok : compilePartialArguments ctx d raw = .ok (code, ks)) :
    ks.size = raw.size ∧ ∀ k ∈ ks, k.isObjectField = true := by
  unfold compilePartialArguments at ok
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt lt))] at ok
  cases params : checkedDeclarationParameterKinds ctx.program d with
  | error => simp [params, bind, Except.bind] at ok
  | ok kinds =>
    obtain ⟨count, all⟩ := boxed_param_kinds boxed params
    simp only [params, bind, Except.bind] at ok
    have good := fold_capture_kinds Prod.snd ok rfl (by
      rintro ⟨⟨p, arg⟩, expected⟩ mem ⟨before, initial⟩ after step
      have field := all expected (by
        obtain ⟨i, _, eq⟩ := Array.mem_extract_iff_getElem.mp (Array.of_mem_zip mem).2
        rw [← eq]
        exact Array.getElem_mem _)
      cases compiled : compilePartialArgument ctx p expected arg with
      | error => simp [compiled] at step
      | ok pair =>
        obtain ⟨part, kind⟩ := pair
        simp only [compiled, pure, Except.pure, Except.ok.injEq] at step
        subst after
        exact ⟨kind, rfl, partial_field field compiled⟩)
    simpa [count, Nat.min_eq_right (Nat.le_of_lt lt), Nat.min_eq_left (Nat.le_of_lt lt)] using good

end Fir.Wasm.Concrete.SpecHeap
