import Fir.LeanIR.Interpreter

/-!
Source-interpreter step lemmas for over-saturated declaration entry
(`target.params.size < args.size`) and subsequent `.apply` frame resumption.
-/

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Lean
open Lean.Compiler
open Fir.LeanIR.Impure

private theorem bindParams_exists_of_size_eq
    (params : Array (LCNF.Param .impure)) (args : Array Value)
    (hSize : params.size = args.size) :
    ∃ env : Env, bindParams params args = .ok env := by
  refine ⟨(params.toList.zip args.toList).foldl
    (fun env pair => bind env pair.fst.fvarId pair.snd) [], ?_⟩
  simp [bindParams, hSize]

/--
Over-saturated declaration entry (`target.params.size < args.size`) on a code
declaration binds the consumed argument prefix `args.extract 0 target.params.size`,
clears `joins`, pushes a nonempty `.apply` frame for the remaining argument
suffix, and enters `body`.

Even when `target.params.size = 0`, no `.cache` frame is pushed because
`target.params.size < args.size` forces `args.isEmpty = false`, so the
interpreter guard `decl.params.isEmpty && args.isEmpty` evaluates to `false`.
-/
theorem invokeDecl_excess
    {s : MachineState} {fn : Name} {args : Array Value}
    {target : LCNF.Decl .impure} {body : LCNF.Code .impure}
    (hFind : s.program.findDecl? fn = some target)
    (hBody : target.value = .code body)
    (hExcess : target.params.size < args.size) :
    ∃ env : Env,
      bindParams target.params (args.extract 0 target.params.size) = .ok env ∧
      (args.extract target.params.size args.size).isEmpty = false ∧
      invokeDecl s fn args =
        .next { s with
          control := .code body
          env := env
          joins := []
          frames := .apply (args.extract target.params.size args.size) :: s.frames } := by
  have hNotUnder : ¬ args.size < target.params.size :=
    Nat.not_lt.mpr (Nat.le_of_lt hExcess)
  have hPrefixSize : target.params.size = (args.extract 0 target.params.size).size := by
    simp [Array.size_extract, Nat.min_eq_left (Nat.le_of_lt hExcess)]
  have hSuffixNonEmpty : (args.extract target.params.size args.size).isEmpty = false := by
    simp [hExcess]
  have hArgsNonEmpty : args.isEmpty = false := by
    have hNe : args.size ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hExcess)
    simp [Array.isEmpty, hNe]
  obtain ⟨env, hBind⟩ := bindParams_exists_of_size_eq target.params
    (args.extract 0 target.params.size) hPrefixSize
  refine ⟨env, hBind, hSuffixNonEmpty, ?_⟩
  simp [invokeDecl, hFind, hNotUnder, hBind, hSuffixNonEmpty, hArgsNonEmpty, hBody]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
