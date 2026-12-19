import FirBlueprint.Targets.DispatchSaturated

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- The compiler emits a read only after finding the returned name. -/
theorem projection_local_read {ctx : Fir.Wasm.Context} {id : FVarId}
    {symbolic : List Fir.Wasm.Instruction}
    (compiled : compileCode ctx (.return id) = .ok symbolic) :
    ∃ kind, findLocalKind? ctx.localKinds id = some kind ∧
      symbolic = [.localGet id, .ret] := by
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  cases found : Fir.Wasm.findLocalKind? ctx.localKinds id with
  | none =>
    simp only [Fir.Wasm.getLocal, found] at core
    change some (Except.error (CompileError.unknownVariable id)) = some (Except.ok symbolic) at core
    cases core
  | some kind =>
    simp only [Fir.Wasm.getLocal, found] at core
    change some (Except.ok ([.localGet id, .ret] : List Fir.Wasm.Instruction)) = some (Except.ok symbolic) at core
    exact ⟨kind, rfl, (Except.ok.inj (Option.some.inj core)).symm⟩

/-- Recover the exact return instructions at any label depth, before
a terminal suffix is added. -/
theorem projection_instructions
    {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {id : FVarId} {symbolic : List Fir.Wasm.Instruction} {code : Wasm.Program}
    {labels : LabelContext}
    (compiled : compileCode ctx (.return id) = .ok symbolic)
    (adapted : instructions sm sf labels symbolic = .ok code) :
    ∃ j, findFVar? (functionBindings sf) id = some j ∧ code = [.localGet j, .ret] := by
  obtain ⟨_, _, rfl⟩ := projection_local_read compiled
  simp only [instructions, instruction] at adapted
  cases index : findFVar? (sf.params.toList ++ sf.locals.toList) id <;>
    simp [index] at adapted
  obtain rfl := Except.ok.inj adapted
  exact ⟨_, index, rfl⟩

/-- In a declaration whose source returns a local, the exact WP
determines the physical read and the store. A terminal suffix
after the return can be left arbitrary. -/
theorem projection_body_read
    {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {m : Wasm.Module} {host : Wasm.HostEnv Host} {rt : RuntimeState}
    {env : Env} {id : FVarId} {fn : Wasm.Function} {st finish : Wasm.Store Host}
    {w : RefinementWitness} {args : List Wasm.Value} {v : Wasm.Value}
    (wp : DeclarationBodyWP ctx sm sf m host rt env (.return id) fn st finish w
      args.reverse v) :
    finish = st ∧ args.length = fn.numParams ∧
      ∃ j rest, fn.body = .localGet j :: .ret :: rest ∧ (fn.toLocals args).get j = some v := by
  obtain ⟨len, _, tape, shape, ⟨symbolic, compiled, adapted⟩, _, run⟩ := wp
  obtain ⟨j, _, rfl⟩ := projection_instructions compiled adapted
  rw [List.reverse_reverse, Wasm.wp_localGet_cons] at run
  cases read : (fn.toLocals args).get j <;>
    simp [Wasm.Locals.get] at read <;>
    simp [Wasm.Locals.get, read, Wasm.wp_ret_cons, ExactReturnControlPost] at run
  obtain ⟨rfl, rfl⟩ := run
  exact ⟨rfl, by simpa using len, j, _, shape, read⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
