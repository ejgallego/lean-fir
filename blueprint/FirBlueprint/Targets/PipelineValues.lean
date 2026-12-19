import FirBlueprint.Targets.NamedAlias
import FirBlueprint.Targets.PipelineArgNames
import FirBlueprint.Targets.ReturnKindAt
import Batteries.Data.List.Lemmas

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- `evalArgs` succeeds whenever every `.fvar` in `args` resolves in `env`
(`.erased` arguments are always permitted). -/
theorem evalArgs_ok_of_lookup
    {env : Env} {args : Array (LCNF.Arg .impure)}
    (resolvable : ∀ y, .fvar y ∈ args.toList → ∃ v, lookup env y = some v) :
    ∃ values, evalArgs env args = .ok values := by
  have read : ∃ vals, args.toList.mapM (evalArg env) = .ok vals := by
    apply List.exists_mapM_eq_ok_iff.mpr
    intro arg mem
    cases arg with
    | erased => exact ⟨.erased, rfl⟩
    | fvar y =>
        obtain ⟨v, hv⟩ := resolvable y mem
        exact ⟨v, by simp [evalArg, hv]⟩
    | type _ h => nomatch h
  obtain ⟨vals, hMap⟩ := read
  refine ⟨vals.toArray, ?_⟩
  unfold evalArgs
  rw [Array.mapM_eq_mapM_toList, hMap]
  rfl

/-- Every variable classified by the validator has a source value.
This records presence independently of its value representation. -/
def LocalsBound (locals : LocalKinds) (env : Env) : Prop :=
  ∀ ⦃id kind⦄, findLocalKind? locals id = some kind → ∃ value, lookup env id = some value

/-- Actual binding covers classified parameters, even with repeated
names or a shorter list of kinds. -/
theorem LocalsBound.of_bindParams {ps : Array (LCNF.Param .impure)} {args : Array Value} {env}
    (bound : bindParams ps args = .ok env) (kinds : Array AbiKind) :
    LocalsBound (semanticParameterLocalKinds ps.toList kinds.toList) env := by
  intro id kind found
  obtain ⟨_, p, member, nameEq, _⟩ := findLocalKind?_semanticParameterLocalKinds_inv found
  exact (lookup_bindParams_iff bound).mpr
    ⟨p, Array.mem_toList_iff.mpr (Array.mem_of_getElem? member), nameEq⟩

/-- Binding the local on both sides preserves coverage, including when
a variable shadows a previous binding. -/
theorem LocalsBound.insert {locals env} (bound : LocalsBound locals env)
    (x : FVarId) (kind : AbiKind) (v : Value) :
    LocalsBound (insertLocal locals x kind) (bind env x v) := by
  intro y k found
  rw [Fir.Wasm.findLocalKind?_insertLocal] at found
  apply (lookup_bind_iff ..).mpr
  split at found
  · exact .inl ‹_›
  · exact .inr (bound found)

/-- The classified operands can be read from any covering environment. -/
theorem LocalsBound.evalArgs {locals env} (bound : LocalsBound locals env)
    {args : Array (LCNF.Arg .impure)} {kinds}
    (checked : args.mapM (supportedArgKind? locals) = some kinds) :
    ∃ values, evalArgs env args = .ok values := by
  apply evalArgs_ok_of_lookup
  intro id mem
  obtain ⟨_, found⟩ := findLocalKind?_of_mapM_supportedArgKind? checked
    (Array.mem_toList_iff.mp mem)
  exact bound found

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
