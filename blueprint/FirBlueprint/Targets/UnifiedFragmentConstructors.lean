import FirBlueprint.Targets.UnifiedFragmentValues

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Contracts.CoreFragment (ObjectConstructor)

namespace FirBlueprint.Targets.UnifiedFragment

open private abiOfUnified from FirBlueprint.Targets.UnifiedFragmentLowering
open private operandKind? from FirBlueprint.Contracts.UnifiedFragment
open private FirBlueprint.Targets.ScalarFragment.scalarObjectOperand from FirBlueprint.Targets.ScalarFragmentUniversalPreservation

private theorem fieldKinds {scope args kinds}
    (known : List.mapM (supportedArgKind? scope) args = some kinds)
    (fields : ∀ a ∈ args, (operandKind? scope a).any AbiKind.isObjectLike = true) :
    ∀ k ∈ kinds, k.isObjectLike = true := by
  induction args generalizing kinds with
  | nil => simp at known; subst kinds; simp
  | cons a xs ih =>
    have h := fields a (.head _)
    cases a with
    | erased => simp [operandKind?] at h
    | type _ h => nomatch h
    | fvar id =>
      cases read : findLocalKind? scope id <;> simp [operandKind?, read] at h
      cases rest : xs.mapM (supportedArgKind? scope) <;>
        simp [List.mapM_cons, supportedArgKind?, read, rest] at known
      subst kinds
      exact List.forall_mem_cons.mpr ⟨h, ih rest (fun a mem => fields _ (List.mem_cons_of_mem _ mem))⟩

private theorem fieldWords {w kinds physicals values}
    (prs : ConstructorArgumentsRelated w kinds physicals values)
    (objects : ∀ k ∈ kinds, k.isObjectLike = true) :
    ∃ words, physicals = words.map (fun v => physicalOfLane (.word32 v)) ∧
      List.Forall₂ (fun v s => ValueRel w .tobject (.word32 v) s) words values := by
  induction prs with
  | nil => exact ⟨[], rfl, .nil⟩
  | @cons k p x ks ps xs h t ih =>
    obtain ⟨o, rem⟩ := List.forall_mem_cons.mp objects
    have r : k.refines .tobject = true := by cases k <;> first | rfl | contradiction
    obtain ⟨v, rfl, repr⟩ := FirBlueprint.Targets.ScalarFragment.scalarObjectOperand (h.toTObject r)
    obtain ⟨vs, rfl, tail⟩ := ih rem
    exact ⟨v::vs, rfl, .cons repr tail⟩

private theorem ctorKind {runtime info fields middle value}
    (size : fields.size = info.size) (alloc : allocCtor runtime info fields = .ok (middle, value)) :
    SemanticValueAtAbi (constructorKind info) value := by
  unfold constructorKind
  split <;> rename_i test <;> simp only [allocCtor, size, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, pure, Except.pure, test, Except.ok.injEq, Prod.mk.injEq] at alloc
  · rw [← alloc.2]; exact .tagged
  · rw [← alloc.2]; exact .object

theorem ValueRun.constructor {ctx scope declared kind decl raw symbolic fn labels code wasm hosts w runtime st ls reserve
    env info args fields value middle}
    (ann : unifiedAbi? decl.type = some declared)
    (source : decl.value = .ctor info args) (admit : checkLet ctx.program scope declared decl.value = true)
    (selected : supportedLetDeclKind? ctx.program scope decl = some kind)
    (compiled : compileLetValue ctx decl = .ok raw) (adapted : instructions symbolic fn labels raw = .ok code)
    (layout : LocalLayoutAligned ctx fn) (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (calls : ConcreteRuntimeCallsAligned symbolic wasm hosts) (valid : hosts.env.Satisfies wasm.wasmModule hosts.spec)
    (state : ExecutionState unifiedProvider runtime st w (constructorAllocationBytes info + reserve))
    (frame : LocalFrame fn w env ls) (evaluated : evalArgs env args = .ok fields)
    (allocated : allocCtor runtime info fields = .ok (middle, value)) :
    ValueRun wasm.wasmModule hosts code st ls w middle kind value reserve := by
  simp only [source, checkLet, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at admit
  cases known : args.mapM (supportedArgKind? scope) with
  | none => simp [supportedLetDeclKind?, abiValueKind?, abiOfUnified ann, source, known] at selected
  | some kinds =>
    simp [supportedLetDeclKind?, abiValueKind?, abiOfUnified ann, source, known] at selected
    obtain ⟨⟨⟨⟨tag, _⟩, _⟩, fits⟩, rfl⟩ := selected
    obtain ⟨argCode, argCompiled⟩ := align.compileArgs_of_supported known
    have rawEq : raw = argCode ++ [.call (.runtime (.allocCtor info kinds declared))] := by
      have abi := FirTalos.Concrete.checkedAbiKind_of_abiValueKind? (by simp [abiValueKind?, abiOfUnified ann] :
        abiValueKind? decl.type = some declared)
      simpa [compileLetValue, letValueKind, source, abi, tag, argCompiled, Bind.bind, Except.bind, pure, Except.pure] using compiled.symm
    subst raw
    obtain ⟨argTarget, idx, argAdapted, call, rfl⟩ := instructions_append_call_eq adapted
    obtain ⟨argsPhys, ready, size, prs⟩ := constructorArgsReady_of_compileArgs layout argCompiled argAdapted evaluated
      ⟨state.related, state.clear, frame.related⟩
    have fromList : args.toList.mapM (supportedArgKind? scope) = some kinds.toList := by
      rw [Array.mapM_eq_mapM_toList] at known
      cases hh : args.toList.mapM (supportedArgKind? scope) with
      | none => simp [hh] at known
      | some ks =>
        have eq : ks.toArray = kinds := by simpa [hh] using known
        simp [← eq]
    obtain ⟨words, rfl, pairs⟩ := fieldWords prs (fieldKinds fromList fun a m => admit.2 _ (Array.mem_toList_iff.mp m))
    have same := FirTalos.Concrete.evalArgs_size_of_ok evaluated
    have object : ObjectConstructor info fields.size := by simpa [same] using admit.1.1
    have arity : kinds.size = fields.size := by simpa using prs.semanticLength.symm
    obtain ⟨after, word, next, ext, ran, post, repr⟩ := state.constructor object arity pairs allocated
    obtain ⟨imp, row, hi, contract, params, count⟩ := calls call
    exact ValueRun.host ready frame.empty row valid hi contract (params.trans size.symm) count ran ext post
      (repr.ofSemanticValueAtAbi ((ctorKind object.2.1.symm allocated).ofRefines fits))

end FirBlueprint.Targets.UnifiedFragment
