import FirBlueprint.Targets.PapFuelChain
import FirBlueprint.Targets.PapFuelProjection
import FirBlueprint.Targets.PapFuelCapture
import FirBlueprint.Targets.PapFuelArguments
import FirBlueprint.Targets.PapFuelReads

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets


/-- Adaptation of the generated operand prefix admits only zero constants,
local reads and imports. In particular, even a long capture row requires
no recursive in-module call. -/
theorem projection_arg_reads
    {program : Fir.LeanIR.ImpureProgram} {caller : LCNF.Code .impure}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {env : Env} {runtime : RuntimeState}
    (spec : ConcreteSupportedFunction program context caller sm sf target hosts)
    (site : SaturatedClosureCallSite context decl env)
    (r : SaturatedClosureCallResolution context runtime site)
    {w : RefinementWitness} {app : ClosureApplication} {addr : Word32}
    {kinds : Array AbiKind} {labels : LabelContext} {code : Wasm.Program}
    (aligned : ClosureAllocationsAbiAligned context.program w)
    (adapted : instructions sm sf labels
      (compileFixedClosureFields site.closureId r.target r.arity r.captures.size
        r.parameterKinds ++ site.argumentCode) = .ok code)
    (related : ClosureApplicationRel w app addr r.function r.arity kinds r.captures) :
    ∀ i ∈ code, i = .const 0 ∨ (∃ j, i = .localGet j) ∨
      ∃ j, i = .call j ∧ j < target.wasmModule.imports.length := by
  obtain ⟨caps, args, capCode, suffix, rfl⟩ := instructions_append_eq_ok adapted
  have rows := ClosureCaptureRows.prefix related.captureKindsSize
    (r.captureKindsRefine aligned related) r.captures.size (le_refl _)
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact closureCaptureRows_adapted_mem_capture_instruction (labels := labels)
      (closureId := site.closureId) (arity := r.arity) (fixed := r.captures.size)
      spec rows r.targetName (by simpa [compileFixedClosureFields] using capCode) i h
  · rcases constructorArgs_target_mem_shape
      (ConstructorArgsCompiled.ofCompileArgs site.argumentsCompiled) suffix i h with hz | hg
    · exact .inl hz
    · exact .inr (.inl hg)

/-- The selected projection needs two units, independently of the
number of captured or supplied operands. -/
theorem projection_body_threshold
    {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {m : Wasm.Module} {host : Wasm.HostEnv Host} {rt : RuntimeState}
    {env : Env} {id : FVarId} {fn : Wasm.Function} {start finish : Wasm.Store Host}
    {w : RefinementWitness} {args : List Wasm.Value} {physical : Wasm.Value}
    {ix ri : Nat} {code : Wasm.Program} {locals updated : Wasm.Locals}
    (wp : DeclarationBodyWP ctx sm sf m host rt env (.return id) fn start finish w
      args.reverse physical)
    (internal : m.imports[ix]? = none)
    (found : m.funcs[ix - m.imports.length]? = some fn)
    (assembly : ClosureArgumentAssembly m host code args start locals)
    (reads : ∀ i ∈ code, i = .const 0 ∨ (∃ j, i = .localGet j) ∨
      ∃ j, i = .call j ∧ j < m.imports.length)
    (wrote : locals.set? ri physical = some updated) :
    ExecThreshold m host start locals (code ++ [.call ix, .localSet ri])
      2 (.Fallthrough finish updated) := by
  intro f
  cases f with
  | zero =>
    cases code <;> simp only [List.nil_append, List.cons_append, Wasm.exec, Wasm.execOne.eq_def]
    all_goals rfl
  | succ f =>
    rw [exec_closureArgumentAssembly_append assembly reads]
    cases f with
    | zero =>
      exact exec_call_localSet_of_run_outOfFuel (locals := locals) (ri := ri)
        (projection_run_zero wp internal found locals.values)
    | succ f =>
      exact (exec_call_localSet_of_run_success
        (projection_run_succ wp internal found locals.values f) wrote).1

/-- After the test chain falls through, the compiler's reload followed by
the enclosing let write resumes the continuation at the original fuel. -/
theorem exec_threshold_resume
    {m : Wasm.Module} {host : Wasm.HostEnv Host} {st final : Wasm.Store Host}
    {locals updated : Wasm.Locals} {ri n : Nat} {v : Wasm.Value} {chain : Wasm.Program}
    (run : ExecThreshold m host st locals chain (n + 1) (.Fallthrough final updated))
    (stored : updated.get ri = some v) (rest : Wasm.Program) (fuel : Nat) :
    Wasm.exec fuel m st locals ((chain ++ [.localGet ri]) ++ .localSet ri :: rest) host =
      if n + 1 ≤ fuel then Wasm.exec fuel m final updated rest host else .OutOfFuel := by
  rw [List.append_assoc, exec_append, run]
  by_cases ge : n + 1 ≤ fuel
  · rw [ite_eq_left ge, ite_eq_left ge]
    cases fuel with
    | zero => omega
    | succ f => exact exec_reload_local_append (rest := rest) stored
  · rw [ite_eq_right ge, ite_eq_right ge]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
