import FirBlueprint.Targets.NamedActuals
import FirBlueprint.Targets.NamedAlias

/-! Purely semantic equivalence between argument-row ABI typing
(`SemanticValuesAtAbi`) and per-parameter environment-binding typing
(`SemanticBindingAtAbi`) at the entry of an arbitrary generated internal
declaration, with no physical inputs or extra environment assumptions. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem nodup_of_map {α β : Type} (f : α → β) {xs : List α}
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at h
      refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
      intro hmem
      exact h.1 (List.mem_map.mpr ⟨x, hmem, rfl⟩)

private theorem paramFVarIds_nodup_of_namesNodup
    {params : Array (LCNF.Param .impure)}
    (hnames : (params.toList.map (·.fvarId.name)).Nodup) :
    (params.map (·.fvarId)).toList.Nodup := by
  rw [Array.toList_map]
  have hcomp :
      (params.toList.map (·.fvarId)).map FVarId.name =
        params.toList.map (·.fvarId.name) := by
    simp [List.map_map, Function.comp_def]
  rw [← hcomp] at hnames
  exact nodup_of_map FVarId.name hnames

private theorem semanticValuesAtAbi_iff_forall_getElem
    {ks : List AbiKind} {vs : List Value} (hlen : ks.length = vs.length) :
    SemanticValuesAtAbi ks vs ↔
      ∀ (i : Nat) (hi : i < ks.length),
        SemanticValueAtAbi ks[i] (vs[i]'(hlen ▸ hi)) := by
  induction ks generalizing vs with
  | nil =>
      cases vs with
      | nil =>
          constructor
          · intro _ i hi
            cases hi
          · intro _
            exact .nil
      | cons _ _ => simp at hlen
  | cons k ks ih =>
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          constructor
          · intro h i hi
            cases h with
            | cons hhead hrest =>
                cases i with
                | zero => exact hhead
                | succ j =>
                    exact (ih hlen).mp hrest j (Nat.lt_of_succ_lt_succ hi)
          · intro h
            refine .cons (h 0 (Nat.zero_lt_succ _)) ?_
            exact (ih hlen).mpr fun j hj => h (j + 1) (Nat.succ_lt_succ hj)

/-- Exact positional argument readback for `bindParams` from the parameter-ID
uniqueness witness carried by every generated internal declaration. -/
theorem lookup_bindParams_of_parameterIdsUnique
    {d : LCNF.Decl .impure} {args : Array Value} {env : Env}
    (huniq : declarationParameterIdsUnique d = true)
    (hbind : bindParams d.params args = .ok env)
    (i : Nat) (hi : i < d.params.size) :
    lookup env d.params[i].fvarId =
      some (args[i]'((bindParams_size_eq hbind).symm ▸ hi)) :=
  lookup_bindParams_getElem (paramFVarIds_nodup_of_namesNodup
    (declarationParameterNamesNodup huniq)) hbind i hi

/-- Purely semantic entry typing equivalence for any generated internal
declaration: the argument array is pointwise ABI-typed at `kinds` if and only
if every generated function parameter entry `(fvarId, kind)` in `fn.params` is
semantically typed at `kind` in the bound entry environment `env`.

Lookup existence and exact index alignment (even under duplicate argument
values) are recovered from `bindParams` and `row.parameterIdsUnique`, with no
physical inputs or extra environment assumptions. -/
theorem semanticValuesAtAbi_iff_paramBindings
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : AdaptedModule}
    {kinds : Array AbiKind} {args : Array Value} {env : Env}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (known : declarationParameterKinds? p d = some kinds)
    (bound : bindParams d.params args = .ok env) :
    SemanticValuesAtAbi kinds.toList args.toList ↔
      ∀ entry ∈ fn.params.toList, SemanticBindingAtAbi env entry.1 entry.2 := by
  have hkinds : kinds.size = d.params.size := row.parameterKindsSize known
  have hargs : args.size = d.params.size := bindParams_size_eq bound
  have hlen : kinds.toList.length = args.toList.length := by
    simp [hkinds, hargs]
  have hbindings :
      fn.params.toList =
        (d.params.toList.zip kinds.toList).map
          (fun pair => (pair.fst.fvarId, pair.snd)) :=
    row.sourceParameterBindings known
  rw [semanticValuesAtAbi_iff_forall_getElem hlen]
  constructor
  · intro hvals entry hmem
    rw [hbindings] at hmem
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    have hiParams : i < d.params.size := by
      simpa [hkinds] using hi
    have hiKinds : i < kinds.toList.length := by
      simpa [hkinds] using hiParams
    have hlookup :=
      lookup_bindParams_of_parameterIdsUnique row.parameterIdsUnique bound i hiParams
    have hval := hvals i hiKinds
    have hentry : entry = (d.params[i].fvarId, kinds[i]'(hkinds.symm ▸ hiParams)) := by
      simpa [List.getElem_map, List.getElem_zip] using hget.symm
    rw [hentry]
    intro _ hfound
    exact SemanticBindingAtAbi.of_lookup hlookup (by simpa using hval) hfound
  · intro htyped i hiKinds
    have hiParams : i < d.params.size := by
      simpa [hkinds] using hiKinds
    have hiZip :
        i < ((d.params.toList.zip kinds.toList).map
          (fun pair => (pair.fst.fvarId, pair.snd))).length := by
      simpa [hkinds] using hiParams
    have hmem :
        (d.params[i].fvarId, kinds[i]'(hkinds.symm ▸ hiParams)) ∈ fn.params.toList := by
      rw [hbindings]
      have hgetMem := List.getElem_mem hiZip
      simpa [List.getElem_map, List.getElem_zip] using hgetMem
    have hbinding :
        SemanticBindingAtAbi env d.params[i].fvarId
          (kinds[i]'(hkinds.symm ▸ hiParams)) :=
      htyped _ hmem
    have hlookup :=
      lookup_bindParams_of_parameterIdsUnique row.parameterIdsUnique bound i hiParams
    simpa using hbinding.lookup hlookup

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
