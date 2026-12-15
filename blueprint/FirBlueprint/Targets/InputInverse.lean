import FirBlueprint.Targets.InputTyped
import FirBlueprint.Targets.NamedAlias

/-! Entry converse for arbitrary generated internal declarations:
given a bound source entry environment and an arity-matching physical input row
whose concrete local frame satisfies `EnvLocalsRelated`, recover pointwise
`ConstructorArgumentsRelated` at the declaration's checked ABI kinds. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem findFVar?_append_eq_some_of_getElem?
    {α : Type} {bindings suffix : List (FVarId × α)}
    {fvar candidate : FVarId} {kind : α} {index : Nat}
    (namesNodup : (bindings.map (·.fst.name)).Nodup)
    (bindingFound : bindings[index]? = some (candidate, kind))
    (names : candidate.name = fvar.name) :
    findFVar? (bindings ++ suffix) fvar = some index := by
  induction bindings generalizing index with
  | nil => simp at bindingFound
  | cons head tail ih =>
      simp only [List.map_cons, List.nodup_cons] at namesNodup
      rcases namesNodup with ⟨headFresh, tailNodup⟩
      cases index with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at bindingFound
          have headNames : head.fst.name = fvar.name := by
            rw [bindingFound]
            exact names
          have sameName : (head.fst.name == fvar.name) = true :=
            beq_iff_eq.mpr headNames
          simp [findFVar?, sameName]
      | succ index =>
          simp only [List.getElem?_cons_succ] at bindingFound
          have candidateMem : candidate.name ∈ tail.map (·.fst.name) := by
            have bindingMem : (candidate, kind) ∈ tail :=
              List.mem_iff_getElem?.mpr ⟨index, bindingFound⟩
            exact List.mem_map.mpr ⟨(candidate, kind), bindingMem, rfl⟩
          have headNames : head.fst.name ≠ fvar.name := by
            intro sameName
            apply headFresh
            rw [sameName, ← names]
            exact candidateMem
          have different : (head.fst.name == fvar.name) = false :=
            beq_eq_false_iff_ne.mpr headNames
          have tailFound := ih tailNodup bindingFound
          simp [findFVar?, different, tailFound]

private theorem constructorArgumentsRelated_of_getElem
    {w : RefinementWitness} {ks : List AbiKind} {ps : List Wasm.Value}
    {vs : List Value}
    (hkp : ks.length = ps.length)
    (hkv : ks.length = vs.length)
    (hpoint : ∀ (i : Nat) (hk : i < ks.length),
      PhysicalValueRel w ks[i] (ps[i]'(hkp ▸ hk)) (vs[i]'(hkv ▸ hk))) :
    ConstructorArgumentsRelated w ks ps vs := by
  induction ks generalizing ps vs with
  | nil =>
      cases ps with
      | nil =>
          cases vs with
          | nil => exact .nil
          | cons _ _ => simp at hkv
      | cons _ _ => simp at hkp
  | cons k ks ih =>
      cases ps with
      | nil => simp at hkp
      | cons p ps =>
          cases vs with
          | nil => simp at hkv
          | cons v vs =>
              simp only [List.length_cons, Nat.succ.injEq] at hkp hkv
              refine .cons (hpoint 0 (Nat.zero_lt_succ _)) ?_
              exact ih hkp hkv fun i hi => hpoint (i + 1) (Nat.succ_lt_succ hi)

/-- Converse of `ConcreteGeneratedInternalDeclaration.entryEnvLocalsRelatedOfBoundParameters`:
at any generated internal declaration row, an entry-frame `EnvLocalsRelated`
witness for an arity-matching physical input list and bound source environment
recovers pointwise `ConstructorArgumentsRelated` at the declaration's checked
ABI kinds, without any prior representation premise or `WasmSupported` side
condition (`row.parameterIdsUnique` already guarantees distinct parameter
names). -/
theorem constructorArgumentsRelated_of_entryEnvLocalsRelated
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : AdaptedModule}
    {w : RefinementWitness} {kinds : Array AbiKind}
    {inputs : List Wasm.Value} {args : Array Value} {env : Env}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (known : declarationParameterKinds? p d = some kinds)
    (bound : bindParams d.params args = .ok env)
    (arity : inputs.length = row.targetFunction.numParams)
    (related :
      EnvLocalsRelated w (functionBindings fn) env
        (row.targetFunction.toLocals inputs.reverse)) :
    ConstructorArgumentsRelated w kinds.toList inputs.reverse args.toList := by
  have kindsSize : kinds.size = d.params.size := row.parameterKindsSize known
  have argsSize : args.size = d.params.size := bindParams_size_eq bound
  have paramBindings := row.sourceParameterBindings known
  have fnParamsSize : fn.params.size = d.params.size := by
    have hlen := congrArg List.length paramBindings
    simp only [Array.length_toList, List.length_map, List.length_zip] at hlen
    rw [kindsSize] at hlen
    simpa using hlen
  obtain ⟨targetParamsEq, _, _⟩ := function_preserves_signature row.functionAdapted
  have inputsLen : inputs.reverse.length = d.params.size := by
    have hnum : row.targetFunction.numParams = fn.params.size := by
      simp [Wasm.Function.numParams, targetParamsEq]
    simpa [List.length_reverse] using arity.trans (hnum.trans fnParamsSize)
  have hkp : kinds.toList.length = inputs.reverse.length := by
    simpa [Array.length_toList] using kindsSize.trans inputsLen.symm
  have hkv : kinds.toList.length = args.toList.length := by
    simpa [Array.length_toList] using kindsSize.trans argsSize.symm
  have fnParamNamesNodup : (fn.params.toList.map (·.fst.name)).Nodup :=
    row.sourceParameterNamesNodup known
  apply constructorArgumentsRelated_of_getElem hkp hkv
  intro i hk
  have hiParam : i < d.params.size := by
    have : i < kinds.size := by simpa [Array.length_toList] using hk
    omega
  have hiArg : i < args.size := argsSize.symm ▸ hiParam
  have hiFnParam : i < fn.params.toList.length := by
    simpa [Array.length_toList] using fnParamsSize.symm ▸ hiParam
  have hiInputs : i < inputs.reverse.length := inputsLen.symm ▸ hiParam
  have hLookup : lookup env d.params[i].fvarId = some (args[i]'hiArg) :=
    lookup_bindParams_of_parameterIdsUnique row.parameterIdsUnique bound i hiParam
  obtain ⟨idx, kind, physical, hFind, hKindAt, hGet, hRel⟩ := related hLookup
  have hParamRowAt :
      fn.params.toList[i]? = some (d.params[i].fvarId, kinds.toList[i]'hk) := by
    rw [paramBindings]
    apply List.getElem?_eq_some_iff.mpr
    refine ⟨?_, ?_⟩
    · simp only [List.length_map, List.length_zip, Array.length_toList]
      omega
    · rw [List.getElem_map, List.getElem_zip]
      rfl
  have hFindExpected :
      findFVar? (functionBindings fn) d.params[i].fvarId = some i := by
    unfold functionBindings
    exact findFVar?_append_eq_some_of_getElem? fnParamNamesNodup hParamRowAt rfl
  have hIdxEq : idx = i := Option.some.inj (hFind.symm.trans hFindExpected)
  subst idx
  have hKindExpected :
      (functionBindings fn)[i]?.map Prod.snd = some (kinds.toList[i]'hk) := by
    unfold functionBindings
    rw [List.getElem?_append_left hiFnParam, hParamRowAt]
    rfl
  have hKindEq : kind = kinds.toList[i]'hk :=
    Option.some.inj (hKindAt.symm.trans hKindExpected)
  subst kind
  have hGetExpected :
      (row.targetFunction.toLocals inputs.reverse).get i =
        some (inputs.reverse[i]'hiInputs) := by
    unfold Wasm.Locals.get
    rw [ite_eq_left (by simpa [Wasm.Function.toLocals] using hiInputs)]
    simp [Wasm.Function.toLocals, List.getElem?_eq_getElem hiInputs]
  have hPhysEq : physical = inputs.reverse[i]'hiInputs :=
    Option.some.inj (hGet.symm.trans hGetExpected)
  subst physical
  simpa using hRel

/-- Exact entry-frame equivalence at any generated internal declaration row:
for a bound source environment and arity-matching physical input row,
`EnvLocalsRelated` on the concrete entry frame holds if and only if the
physical inputs refine the source arguments at the checked parameter ABI kinds. -/
theorem entryEnvLocalsRelated_iff_constructorArgumentsRelated
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : AdaptedModule}
    {w : RefinementWitness} {kinds : Array AbiKind}
    {inputs : List Wasm.Value} {args : Array Value} {env : Env}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (known : declarationParameterKinds? p d = some kinds)
    (bound : bindParams d.params args = .ok env)
    (arity : inputs.length = row.targetFunction.numParams) :
    EnvLocalsRelated w (functionBindings fn) env
        (row.targetFunction.toLocals inputs.reverse) ↔
      ConstructorArgumentsRelated w kinds.toList inputs.reverse args.toList :=
  ⟨constructorArgumentsRelated_of_entryEnvLocalsRelated row known bound arity,
    row.entryEnvLocalsRelatedOfBoundParameters known bound⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
