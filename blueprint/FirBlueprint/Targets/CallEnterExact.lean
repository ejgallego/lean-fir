import Fir.LeanIR.Interpreter

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem bindParams_exists_of_size_eq
    {params : Array (LCNF.Param .impure)} {args : Array Value}
    (arity : args.size = params.size) :
    ∃ env, bindParams params args = .ok env := by
  simp [bindParams, arity]

private theorem args_size_eq_params_size_of_bindParams
    {params : Array (LCNF.Param .impure)} {args : Array Value} {env : Env}
    (bound : bindParams params args = .ok env) :
    args.size = params.size := by
  unfold bindParams at bound
  split at bound
  · rename_i h
    exact (beq_iff_eq.mp h).symm
  · contradiction

/-- Exact declaration entry with caller-supplied bound environment: when `fn`
resolves to a code declaration `target`, `bindParams` succeeds with `env`, and
`args` is nonempty, `invokeDecl` enters `body` with `env`, clears `joins`, and
preserves `s.frames` verbatim (excluding both `.apply` and `.cache` frames). -/
theorem invokeDecl_exact_of_bindParams
    {s : MachineState} {fn : Name} {target : LCNF.Decl .impure}
    {body : LCNF.Code .impure} {args : Array Value} {env : Env}
    (found : s.program.findDecl? fn = some target)
    (bodyEq : target.value = .code body)
    (bound : bindParams target.params args = .ok env)
    (nonempty : args.isEmpty = false) :
    invokeDecl s fn args =
      .next { s with control := .code body, env, joins := [] } := by
  have arity : args.size = target.params.size :=
    args_size_eq_params_size_of_bindParams bound
  have notUnder : ¬ args.size < target.params.size := by
    omega
  have callArgsEq : args.extract 0 target.params.size = args := by
    simp [arity]
  have extraEmpty : (args.extract target.params.size args.size).isEmpty = true := by
    simp [Array.isEmpty, arity]
  simp only [invokeDecl, found, notUnder, ↓reduceIte, callArgsEq, bound,
    extraEmpty, nonempty, Bool.and_false, Bool.false_eq_true, bodyEq]

/-- Exact declaration entry from matching arity and nonempty arguments: when
`fn` resolves to a code declaration `target`, `args.size = target.params.size`,
and `args.isEmpty = false`, parameter binding succeeds with some `env` and
`invokeDecl` enters `body` with `env`, empty `joins`, and `s.frames` preserved
verbatim (excluding both `.apply` and `.cache` frames). -/
theorem invokeDecl_exact
    {s : MachineState} {fn : Name} {target : LCNF.Decl .impure}
    {body : LCNF.Code .impure} {args : Array Value}
    (found : s.program.findDecl? fn = some target)
    (bodyEq : target.value = .code body)
    (arity : args.size = target.params.size)
    (nonempty : args.isEmpty = false) :
    ∃ env,
      bindParams target.params args = .ok env ∧
      invokeDecl s fn args =
        .next { s with control := .code body, env, joins := [] } := by
  obtain ⟨env, bound⟩ := bindParams_exists_of_size_eq arity
  exact ⟨env, bound, invokeDecl_exact_of_bindParams found bodyEq bound nonempty⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
