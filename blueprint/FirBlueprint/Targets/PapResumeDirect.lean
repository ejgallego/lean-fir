import FirBlueprint.Targets.PapResumeTest
import FirBlueprint.Targets.PapResumeLift
import FirBlueprint.Targets.PapResumeHalt
import FirBlueprint.Targets.PapResumeCall

open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- A top-level execution of the callee suffices to execute a call
and store its single result. Replace its final halt by the matching
call-frame transition. The two extra steps are entry and the write. -/
theorem call_and_store
    {α : Type} {m : Wasm.Module} {host : Wasm.HostEnv α}
    {start finish : Wasm.Store α} {locals updated : Wasm.Locals}
    {args tail : List Wasm.Value} {ix ri steps : Nat} {physical : Wasm.Value}
    {fn : Wasm.Function}
    (internal : m.imports.length ≤ ix)
    (found : m.funcs[ix - m.imports.length]? = some fn)
    (arity : args.length = fn.numParams) (single : fn.results.length = 1)
    (run : FinitePath (StructuredWasmStep m host) steps
      (StructuredWasmState.functionEntry fn start args.reverse)
      ⟨finish, .halted (physical :: tail), []⟩)
    (write : locals.set? ri physical = some updated)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    FinitePath (StructuredWasmStep m host) (steps + 2)
      ⟨start, .running {locals with values := args.reverse ++ locals.values}
        (.call ix :: .localSet ri :: rest), frames⟩
      ⟨finish, .running {updated with values := locals.values} rest, frames⟩ := by
  have entry := functionEntry_eq_toLocals fn start args [] arity
  rw [List.append_nil] at entry
  rw [entry] at run
  obtain ⟨n, rfl, last⟩ := finitePath_running_to_halted_inv run
  have enter := papResume_enterCall_step (st := start) (locals := locals) (env := host)
    (frames := frames) (rest := .localSet ri :: rest) internal found arity
  rw [single] at enter
  let outer := StructuredWasmFrame.call 1 locals.values
    {locals with values := args.reverse ++ locals.values} (.localSet ri :: rest) :: frames
  refine .cons enter ?_
  rcases last with ⟨done, values, path⟩ | path
  · have inner := finitePath_structuredWasmStep_append_frames path (by intro _ h; cases h) outer
    exact inner.trans (papResume_leaveCall_localSet_saved_path values write)
  · have inner := finitePath_structuredWasmStep_append_frames path (by intro _ h; cases h) outer
    exact inner.trans (papResume_returnCall_localSet_saved_path write)


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
