import FirTalos.ConcreteFinalLcnfTyping
import FirBlueprint.Targets.ApplyPrefixABI

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem foldlM_compileArg_size
    (context : Fir.Wasm.Context)
    (args : List (LCNF.Arg .impure))
    (initCode : List Fir.Wasm.Instruction)
    (initKinds : Array AbiKind)
    {outCode : List Fir.Wasm.Instruction}
    {outKinds : Array AbiKind}
    (compiled : args.foldlM (init := (initCode, initKinds))
      (fun (instructions, kinds) arg => do
        let (argument, kind) ← compileArg context arg
        return (instructions ++ argument, kinds.push kind)) = .ok (outCode, outKinds)) :
    outKinds.size = initKinds.size + args.length := by
  induction args generalizing initCode initKinds with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at compiled
      rcases compiled with ⟨_, rfl⟩
      simp
  | cons arg rest ih =>
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at compiled
      cases hArg : compileArg context arg with
      | error _ =>
          simp [hArg] at compiled
      | ok pair =>
          rcases pair with ⟨argument, kind⟩
          rw [hArg] at compiled
          simp only [pure, Except.pure] at compiled
          have hRest := ih (initCode ++ argument) (initKinds.push kind) compiled
          simp only [Array.size_push, List.length_cons] at hRest ⊢
          omega

/-- Successful ordinary argument compilation preserves source argument
cardinality, including `.erased` lanes. -/
theorem compileArgs_size_of_ok
    {context : Fir.Wasm.Context} {args : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction} {kinds : Array AbiKind}
    (compiled : compileArgs context args = .ok (code, kinds)) :
    kinds.size = args.size := by
  unfold compileArgs at compiled
  rw [← Array.foldlM_toList] at compiled
  simpa using foldlM_compileArg_size context args.toList [] #[] compiled

/-- Combined arity equivalence for evaluated captures, compiled supplied
arguments, and classified declaration parameters (including `.erased` and
`void` lanes). -/
theorem pipelineArity_eval_compile_iff
    {env : Env} {context : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
    {target : LCNF.Decl .impure}
    {fixed supplied : Array (LCNF.Arg .impure)}
    {captures : Array Value} {code : List Fir.Wasm.Instruction}
    {newKinds params : Array AbiKind}
    (evaluated : evalArgs env fixed = .ok captures)
    (compiled : compileArgs context supplied = .ok (code, newKinds))
    (parameters : declarationParameterKinds? program target = some params) :
    captures.size + newKinds.size = params.size ↔
      fixed.size + supplied.size = target.params.size := by
  rw [evalArgs_size_of_ok evaluated, compileArgs_size_of_ok compiled,
    declarationParameterKinds?_size_of_some parameters]


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
