import FirBlueprint.Targets.CallSaturation
import FirBlueprint.Targets.CallInvokeInversion
import FirBlueprint.Targets.NamedAlias
import FirBlueprint.Targets.PapPathIngress
import FirBlueprint.Targets.PapPathGap
import FirTalos.ConcreteFinalLcnfTyping
import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-!
# A live dispatch row from source parameter binding

Two source environments give independent views of the same arguments. The
caller reads them from locals or explicit erased operands. The callee binds
them after the closure captures. A common semantic value implies calling
compatibility, even when one kind is more precise than the other.
-/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem shared_value {a b : AbiKind} {v : Value}
    (left : SemanticValueAtAbi a v) (right : SemanticValueAtAbi b v) :
    a.leanCompatible b = true := by
  cases left <;> cases right <;> rfl

private theorem typed_args {ctx : Fir.Wasm.Context} {env : Env}
    {args : List (LCNF.Arg .impure)} {code : List Instruction}
    {kinds : List AbiKind} {vs : List Value}
    (typed : SemanticEnvAtLocalKinds ctx.localKinds env)
    (compiled : ConstructorArgsCompiled ctx args code kinds)
    (read : args.mapM (evalArg env) = .ok vs) :
    SemanticValuesAtAbi kinds vs := by
  induction compiled generalizing vs with
  | nil =>
    cases Except.ok.inj (show (Except.ok [] : Except RuntimeFault (List Value)) = .ok vs from read)
    exact .nil
  | @erased args _ _ _ ih =>
    cases tail : args.mapM (evalArg env) with
    | error _ => simp [List.mapM_cons, evalArg, tail, Bind.bind, Except.bind] at read
    | ok rest =>
      have eq : vs = .erased :: rest := by
        simpa [List.mapM_cons, evalArg, tail, Bind.bind, Except.bind, pure, Except.pure] using read.symm
      exact eq.symm ▸ SemanticValuesAtAbi.cons .erased (ih tail)
  | @fvar x kind args _ _ found _ ih =>
    cases value : lookup env x with
    | none => simp [List.mapM_cons, evalArg, value, Bind.bind, Except.bind] at read
    | some v =>
      cases tail : args.mapM (evalArg env) with
      | error _ => simp [List.mapM_cons, evalArg, value, tail, Bind.bind, Except.bind] at read
      | ok rest =>
        have eq : vs = v :: rest := by
          simpa [List.mapM_cons, evalArg, value, tail, Bind.bind, Except.bind, pure, Except.pure]
            using read.symm
        subst vs
        exact .cons (typed.binding found value) (ih tail)

private theorem typed_index {ks : List AbiKind} {vs : List Value}
    (types : SemanticValuesAtAbi ks vs) (i : Nat) (hi : i < ks.length) :
    SemanticValueAtAbi ks[i] (vs[i]'(types.length ▸ hi)) := by
  induction types generalizing i with
  | nil => simp at hi
  | cons head _ ih =>
    cases i with
    | zero => exact head
    | succ i => exact ih i (by simpa using hi)

variable {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}

/-- Semantic types at both ends of a parameter bind imply compatibility at
the exact suffix. Captured fields need no homogeneous representation. -/
theorem arguments_of_typed_entry (site : SaturatedClosureCallSite ctx decl env)
    {d : LCNF.Decl .impure} {ks : Array AbiKind} {caps : Array Value} {entry : Env}
    (caller : SemanticEnvAtLocalKinds ctx.localKinds env)
    (distinct : (d.params.map (·.fvarId)).toList.Nodup)
    (params : declarationParameterKinds? ctx.program d = some ks)
    (bind : bindParams d.params (caps ++ site.semanticArgs) = .ok entry)
    (callee : ∀ (i : Nat) (hi : i < d.params.size) (hk : i < ks.size),
      SemanticBindingAtAbi entry d.params[i].fvarId ks[i]) :
    caps.size + site.argumentKinds.size = ks.size ∧
    kindsLeanCompatible site.argumentKinds (ks.extract caps.size ks.size) = true := by
  have read := site.argumentsEvaluated
  unfold evalArgs at read
  rw [Array.mapM_eq_mapM_toList] at read
  have evaluated : site.args.toList.mapM (evalArg env) = .ok site.semanticArgs.toList := by
    cases h : site.args.toList.mapM (evalArg env) with
    | error e => simp [h] at read
    | ok vs =>
      have arr : vs.toArray = site.semanticArgs := by simpa [h] using read
      simp [← arr]
  have types := typed_args caller (ConstructorArgsCompiled.ofCompileArgs site.argumentsCompiled) evaluated
  have count := declarationParameterKinds?_size_of_some params
  have bound := NamedEntry.bindParams_size_eq bind
  rw [Array.size_append] at bound
  have len : site.argumentKinds.size = site.semanticArgs.size := by simpa using types.length
  have sat : caps.size + site.argumentKinds.size = ks.size := by omega
  refine ⟨sat, ?_⟩
  simp only [kindsLeanCompatible, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true]
  refine ⟨by simp [Array.size_extract]; omega, ?_⟩
  intro i hi
  have lt : i < site.argumentKinds.size := by simp only [Array.size_zip] at hi; omega
  have hp : caps.size + i < d.params.size := by omega
  have hk : caps.size + i < ks.size := by omega
  have arg : SemanticValueAtAbi site.argumentKinds[i] (site.semanticArgs[i]'(by omega)) := by
    have h := typed_index types i (by simpa using lt)
    rw [Array.getElem_toList, Array.getElem_toList] at h
    exact h
  have param := (callee _ hp hk) (NamedEntry.lookup_bindParams_getElem distinct bind _ hp)
  rw [Array.getElem_append_right (by omega)] at param
  simp only [Nat.add_sub_cancel_left] at param
  simpa only [Array.getElem_zip, Array.getElem_extract] using shared_value arg param

/-- The precise symbolic row. The body projects the saved fields, reads
the supplied arguments, calls the original declaration, and stores the result. -/
def directRow (site : SaturatedClosureCallSite ctx decl env)
    (d : LCNF.Decl .impure) (ks : Array AbiKind) (fixed : Nat) :
    List Instruction × List Instruction :=
  ([.localGet site.closureId, .call (.runtime (.closureMatches d.name ks.size fixed))],
   compileFixedClosureFields site.closureId d ks.size fixed ks ++ site.argumentCode ++
     [.call (.declaration d.name), .localSet decl.fvarId])

/-- A source closure entering code without an extra frame gives the
actual capture split. Check the parameter bindings in the environment
that entry produced. The two result annotations use Lean's object family.

No requirement that all parameters are objects, or that a matcher,
resolution, numeric target index, or target execution already exists. -/
theorem typed_saturated_branch (site : SaturatedClosureCallSite ctx decl env)
    {s t : MachineState} {body : LCNF.Code .impure} {loc : Location}
    {consumed : RuntimeState} {fn : Name} {arity : Nat} {caps : Array Value}
    {d : LCNF.Decl .impure} {ks : Array AbiKind} {result : AbiKind}
    (program : s.program = ctx.program)
    (closure : site.sourceClosure = .object (.heap loc))
    (take : takeClosureApplication s.runtime loc = .ok (consumed, fn, arity, caps))
    (source : invokeClosure s site.sourceClosure site.semanticArgs = .next t)
    (entered : t.control = .code body) (same : t.frames = s.frames)
    (origin : ClosureOrigin ctx.program (targets ctx.program) fn arity caps)
    (found : ctx.program.findDecl? fn = some d)
    (distinct : (d.params.map (·.fvarId)).toList.Nodup)
    (params : declarationParameterKinds? ctx.program d = some ks)
    (caller : SemanticEnvAtLocalKinds ctx.localKinds env)
    (callee : ∀ (i : Nat) (hi : i < d.params.size) (hk : i < ks.size),
      SemanticBindingAtAbi t.env d.params[i].fvarId ks[i])
    (output : effectiveDeclarationResultKind? d = some result)
    (produces : result.isObjectLike = true)
    (expects : site.resultKind.isObjectLike = true) :
    d.name = fn ∧ d.value = .code body ∧ ks.size = arity ∧
    caps.size + site.argumentKinds.size = arity ∧
    d ∈ candidates ctx.program ∧
    directRow site d ks caps.size ∈ compileClosureCandidatesForTarget
      ctx.program decl.fvarId site.closureId site.resultKind site.argumentCode
        site.argumentKinds d := by
  rw [closure, invokeClosure, take] at source
  obtain ⟨d', actual, internal, _, bind⟩ := invokeDecl_saturated_invert source entered same
  change s.program.findDecl? fn = some d' at actual
  rw [program, found] at actual
  cases actual
  obtain ⟨mem, target, lookup, arityEq, strict⟩ := origin
  cases Option.some.inj (found.symm.trans lookup)
  have name : d.name = fn := beq_iff_eq.mp
    (Array.find?_some (p := fun a : LCNF.Decl .impure => a.name == fn) found)
  have selected : d ∈ candidates ctx.program := by
    apply Array.mem_toList_iff.mp
    apply (mem_filteredDecls_iff _ _ _).mpr
    exact ⟨Array.mem_of_find?_eq_some found, name.symm ▸ Array.contains_iff_mem.mp mem⟩
  have count := (declarationParameterKinds?_size_of_some params).trans arityEq.symm
  obtain ⟨sat, compatible⟩ := arguments_of_typed_entry site caller distinct params bind callee
  have lt := lt_of_lt_of_eq strict count.symm
  refine ⟨name, internal, count, sat.trans count, selected, ?_⟩
  apply (mem_compileClosureCandidatesForTarget_iff _ _ _ _ _ _ _ _).mpr
  exact ⟨ks, caps.size, params, site.argumentKinds_nonempty, lt, sat.le,
    saturated_matcher_eq_some _ _ _ _ _ _ _ _ lt sat compatible result output
      (by simp [AbiKind.leanCompatible, produces, expects])⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
