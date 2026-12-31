module

public import Fir.Compiler.HeapArguments
public import Fir.Compiler.RuntimeOps

/-!
# Partial applications from checked source and compiled arguments

The original values captured by `Spec.evalLet` can differ from the
environment produced by binding erased parameters. The closure proof needs
the original values and the descriptor emitted by `compilePartialArguments`.
-/

@[expose] public section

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
  obtain ⟨expected, get, field⟩ := checked_boxed_param obj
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

theorem compiled_capture_operands {ctx : Fir.Wasm.Context} {d : Spec.Decl}
    {raw : Array Spec.Arg} {code : List Instruction} {ks : Array AbiKind}
    (boxed : Spec.boxedABI d = true) (lt : raw.size < d.params.size)
    (ok : compilePartialArguments ctx d raw = .ok (code, ks)) :
    code = (raw.map operand).toList := by
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp boxed).1).2
  unfold compilePartialArguments at ok
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt lt))] at ok
  cases params : checkedDeclarationParameterKinds ctx.program d with
  | error => simp [params, bind, Except.bind] at ok
  | ok kinds =>
    have count := (boxed_param_kinds boxed params).1
    simp only [params, bind, Except.bind] at ok
    have emitted := fold_operands Prod.fst (Prod.snd ∘ Prod.fst) ok rfl (by
      rintro ⟨⟨p, arg⟩, expected⟩ mem ⟨before, initial⟩ after step
      have full : p ∈ d.params := by
        obtain ⟨i, _, eq⟩ := Array.mem_extract_iff_getElem.mp (Array.of_mem_zip
          (Array.of_mem_zip mem).1).1
        rw [← eq]
        exact Array.getElem_mem _
      have obj := (Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp all p full)).2
      cases compiled : compilePartialArgument ctx p expected arg with
      | error => simp [compiled] at step
      | ok pair =>
        obtain ⟨part, kind⟩ := pair
        simp only [compiled, pure, Except.pure, Except.ok.injEq] at step
        subst after
        rw [partial_operand obj compiled]
        rfl)
    have plen : (d.params.extract 0 raw.size).size = raw.size := by simp [Nat.le_of_lt lt]
    have klen : (kinds.extract 0 raw.size).size = raw.size := by simp [count, Nat.le_of_lt lt]
    rw [← Array.map_map, Array.map_fst_zip (by simp [plen, klen]),
      Array.map_snd_zip (by simp [plen])] at emitted
    exact emitted

variable {m : AddrMap} {ks : Array AbiKind} {xs : Array (Spec.Value .bits32)}
  {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {f : Name} {raw : Array Spec.Arg}
  {sc : Spec.Scope .bits32} {st next : Spec.State .bits32} {mod : Spec.Module}
  {policy : Spec.ExclusivityPolicy .bits32} {oracle : Spec.ExternalOracle .bits32}
  {tail : Spec.Code} {args : Array ConcreteValue}

/-- The descriptor is allowed to refine the parameter ABI. The mixed
relation only needs object-shaped slots and object-shaped source values. -/
theorem Captures.of_fields (count : ks.size = xs.size)
    (fields : ∀ k ∈ ks, k.isObjectField = true)
    (objects : ∀ v ∈ xs, v.matchesType .tobject = true)
    (values : TraceRel (SpecValueRel m) args xs) :
    Captures m ks xs (args.map ConcreteValue.toLaneValue) := by
  refine ⟨count, by rw [Array.size_map, values.1], ?_⟩
  intro i k v hk hv
  have ix := (Array.getElem?_eq_some_iff.mp hv).1
  have ia : i < args.size := by rw [values.1]; exact ix
  have value := values.2 i ia ix
  rw [(Array.getElem?_eq_some_iff.mp hv).2] at value
  have obj := objects v (Array.mem_of_getElem? hv)
  refine ⟨fields k (Array.mem_of_getElem? hk), ?_⟩
  rw [Array.getElem?_map, Array.getElem?_eq_getElem ia]
  generalize args[i] = lane at value ⊢
  cases value with
  | tagged p b => exact ⟨_, rfl, .inl (.tagged p b)⟩
  | erased => exact ⟨_, rfl, .inl .erased⟩
  | heap l a map heap => exact ⟨_, rfl, .inl (.heap l a map heap)⟩
  | _ => contradiction

/-- Extract the exact call at the end of the production let lowering. -/
private theorem compiled_pap {d : Spec.Decl} {code : List Instruction}
    (pap : decl.value = .pap f raw) (found : ctx.program.findDecl? f = some d)
    (lt : raw.size < d.params.size) (boxed : Spec.boxedABI d = true)
    (ok : compileLetValue ctx decl = .ok code) :
    ∃ inst ks result, code = inst ++
        [.call (.runtime (.partialApply f d.params.size raw.size ks result))] ∧
      compilePartialArguments ctx d raw = .ok (inst, ks) ∧
      ks.size = raw.size ∧ ∀ k ∈ ks, k.isObjectField = true := by
  unfold compileLetValue at ok
  rw [pap] at ok
  cases res : letValueKind decl with
  | error => simp [res, bind, Except.bind] at ok
  | ok result =>
    simp only [res, bind, Except.bind, found, ite_eq_right (Nat.not_le_of_lt lt)] at ok
    cases call : compilePartialArguments ctx d raw with
    | error => simp [call] at ok
    | ok pair =>
      obtain ⟨inst, kinds⟩ := pair
      simp only [call, pure, Except.pure, Except.ok.injEq] at ok
      exact ⟨inst, kinds, result, ok.symm, rfl, compiled_capture_kinds boxed lt call⟩

/-- A successful PAP transition binds the new heap reference to this let
variable. Discarding a heap reference through an erased binder would have
failed the actual checked binding. -/
private theorem source_pap
    (pap : decl.value = .pap f raw) (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next) :
    ∃ (d : Spec.Decl) (xs : Array (Spec.Value .bits32)),
      mod.program.findDecl? f = some d ∧ Spec.boxedABI d = true ∧
      raw.size < d.params.size ∧ raw.mapM sc.arg = .ok xs ∧
      xs.size = raw.size ∧ (∀ x ∈ xs, x.matchesType .tobject = true) ∧
      let result := Spec.alloc st.rt.heap (.closure f d.params.size xs)
      next = { st with
        rt.heap := result.1
        control := .code {sc with env := (decl.fvarId, result.2) :: sc.env} tail } := by
  have run : Spec.advance mod policy oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp only [Spec.advance, ctrl, Spec.runCode] at run
  obtain ⟨_, eval, run⟩ := Spec.bind_ok run
  cases run
  unfold Spec.evalLet at eval
  obtain ⟨ty, _, eval⟩ := Spec.bind_ok eval
  dsimp only at eval
  rw [pap] at eval
  dsimp only at eval
  obtain ⟨d, find, eval⟩ := Spec.bind_ok eval
  obtain ⟨_, guard, eval⟩ := Spec.bind_ok eval
  have sig := Spec.ensure_ok guard
  simp only [Bool.and_eq_true, decide_eq_true_eq] at sig
  obtain ⟨⟨_, boxed⟩, lt⟩ := sig
  obtain ⟨xs, mapped, eval⟩ := Spec.bind_ok eval
  obtain ⟨env, bound, eval⟩ := Spec.bind_ok eval
  obtain ⟨size, obj⟩ := Spec.RC.boxed_prefix_fields boxed bound
  have len : xs.size = raw.size := by
    rw [← size]
    simp [Nat.min_eq_left (Nat.le_of_lt lt)]
  refine ⟨d, xs, Spec.need_ok find, boxed, lt, mapped, len, obj, ?_⟩
  simp only [pure_bind, Spec.continueLet, Spec.alloc] at eval
  obtain ⟨v, checked, eval⟩ := Spec.bind_ok eval
  have loc := Spec.checkedValue_loc checked
  cases eval
  cases v with
  | object ref =>
    cases ref with
    | tagged => contradiction
    | heap l =>
      simp [Spec.Value.loc?] at loc
      subst l
      rfl
  | _ => contradiction

/-- All represented partial applications use the paired identifiers from
the real tail-call output. Table indexing is a static module bound. -/
theorem lowered_closure_shape {program : ImpureProgram} {out : Fir.Wasm.Module}
    {arity fixed result} (lowered : lowerWithTailCalls program = .ok out)
    (small : out.runtimeOperations.size ≤ UInt32.size)
    (used : RuntimeOp.partialApply f arity fixed ks result ∈ out.runtimeOperations) :
    (f, ks) ∈ moduleClosures out := by
  obtain ⟨dispatch, descriptors⟩ := Coverage.lowerWithTailCalls_closure_tables lowered
  refine mem_moduleClosures.mpr ⟨⟨_, _, _, used⟩, ?_⟩
  unfold ClosureTables.ofModule
  rw [dispatch, descriptors]
  exact ClosureTables.collected_resolves used small

/-- The successful source transition binds the newly allocated reference.
The allocation in the emitted code uses the actual compiled argument
descriptor, with no extra capture-fit, lookup or closure-arity premise.
The caller locates the let in a statically lowered body. The nested
collector and the tail-call pass supply runtime-operation membership.
Each argument read follows from the local correspondence and the emitted
loads. Index space and heap bounds remain explicit. -/
theorem HeapRel.step_pap {out : Fir.Wasm.Module} {s : MemoryState} {code : List Instruction}
    (rel : HeapRel (.ofModule out) st.rt.heap s m) (budget : WithinCharge s st.rt.heap)
    (pap : decl.value = .pap f raw) (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next)
    (lowered : lowerWithTailCalls mod.program = .ok out) (program : ctx.program = mod.program)
    (compiled : compileLetValue ctx decl = .ok code)
    (body : ∃ src : Fir.Wasm.Module, Fir.Wasm.lower mod.program = .ok src ∧
      ∃ fn ∈ src.functions, Coverage.Fragment code fn.body)
    (small : out.runtimeOperations.size ≤ UInt32.size)
    {locals : FVarId → Option ConcreteValue} (read : ReadsLocals m sc locals raw)
    (room : heapBase + heapBytes next.rt.heap ≤ wordModulus) :
    ∃ d xs args ks result t a m' v, mod.program.findDecl? f = some d ∧
      raw.mapM sc.arg = .ok xs ∧
      code = (raw.map operand).toList ++
        [.call (.runtime (.partialApply f d.params.size raw.size ks result))] ∧
      TraceRel (Loads locals) (raw.map operand) args ∧ TraceRel (SpecValueRel m) args xs ∧
      (f, ks) ∈ moduleClosures out ∧
      allocateClosure s out.closureDispatch out.closureDescriptors f d.params.size ks
        (args.map ConcreteValue.toLaneValue) = .ok (t, a) ∧
      m.Extends m' ∧ HeapRel (.ofModule out) next.rt.heap t m' ∧
      WithinCharge t next.rt.heap ∧ SpecValueRel m' (.word32 a) v ∧
      next.control = .code { sc with env := (decl.fvarId, v) :: sc.env } tail := by
  obtain ⟨d, xs, found, boxed, lt, mapped, len, objects, shape⟩ := source_pap pap ctrl step
  have target : ctx.program.findDecl? f = some d := by rw [program, found]
  obtain ⟨inst, kinds, result, eq, prefixRun, count, fields⟩ :=
    compiled_pap pap target lt boxed compiled
  rw [compiled_capture_operands boxed lt prefixRun] at eq
  obtain ⟨args, loads, evaluated⟩ := read.arguments mapped
  obtain ⟨src, before, fn, func, inside⟩ := body
  have indexed := Coverage.lowerWithTailCalls_indexed before lowered func inside
  have member : RuntimeOp.partialApply f d.params.size raw.size kinds result ∈
      out.runtimeOperations := indexed _ (by rw [eq]; simp)
  have used := lowered_closure_shape lowered small member
  have caps := Captures.of_fields (count.trans len.symm) fields objects evaluated
  have arityBound : d.params.size < 65536 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp boxed).1).1).2
  subst next
  obtain ⟨t, a, nextMap, alloc, ext, image, val, bound⟩ := rel.closure_of_captures budget caps
    (mem_moduleClosures.mp used).2 (by rw [len]; exact lt)
    (Nat.lt_trans arityBound (by decide : 65536 < UInt32.size)) room
  exact ⟨d, xs, args, kinds, result, t, a, nextMap, _, found, mapped, eq, loads,
    evaluated, used, alloc, ext, image, bound, val, rfl⟩

end Fir.Wasm.Concrete.SpecHeap
