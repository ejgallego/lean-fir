module

public import FirTalos.ExportRoutingRefinementPlan
public import FirTalos.HostedTrace

/-!
# The cache protocol as an interpreter on the input module

On an internal call, dispatch through the plan. All other steps, including
host invocations, execute on the original module. Neither a routed module
nor any assumption about the result of an evaluator occurs in this machine.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport

open Fir.Compiler FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.HostedTrace

variable {σ E R : Type} {pre post : Wasm.Module} {p : Plan}

/-- The protocol executes one step at the actual time. It never skips an
evaluator or an import on the strength of a termination hypothesis. -/
def protocolStep (p : Plan) (pre : Wasm.Module) (env : Wasm.HostEnv σ)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (trap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (time : Nat) (st : StructuredWasmState σ) :
    Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ) :=
  let ordinary := targetStepWithTerminal hostedAtomic trace terminal trap pre env time st
  match st.control with
  | .running locals (.call id :: rest) =>
    match pre.imports[id]? with
    | some _ => ordinary
    | none =>
      match p.lookup pre (id - pre.imports.length) with
      | none => .inl (.goesWrong (trace st.store))
      | some f =>
        let args := (locals.values.take f.numParams).reverse
        let caller := StructuredWasmFrame.call f.results.length
          (locals.values.drop f.numParams) locals rest
        .inr ⟨st.store, .running (f.toLocals args) f.body, caller :: st.frames⟩
  | _ => ordinary

private theorem atomic (env : Wasm.HostEnv σ) (store : Wasm.Store σ) (locals : Wasm.Locals)
    {inst : Wasm.Instruction} (yes : hostedAtomic inst = true) :
    Wasm.execOne 1 post store locals inst env = Wasm.execOne 1 pre store locals inst env := by
  unfold hostedAtomic at yes
  split at yes
  all_goals first | contradiction | simp only [Wasm.execOne.eq_def]

private theorem ordinaryStep (env : Wasm.HostEnv σ)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (trap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (time : Nat) (st : StructuredWasmState σ)
    (other : ∀ l id rest, st.control ≠ .running l (.call id :: rest)) :
    targetStepWithTerminal hostedAtomic trace terminal trap post env time st =
      targetStepWithTerminal hostedAtomic trace terminal trap pre env time st := by
  unfold targetStepWithTerminal
  split
  all_goals try rfl
  · rename_i h
    exact (other _ _ _ h).elim
  · split
    next yes => rw [atomic (pre := pre) (post := post) env _ _ yes]
    next => rfl

/-- An imported call uses the declaration and the host environment, never
the module's extended definition table. -/
private theorem imported (env : Wasm.HostEnv σ) (store : Wasm.Store σ)
    (locals : Wasm.Locals) {id : Nat} {d : Wasm.ImportDecl}
    (imports : post.imports = pre.imports) (atId : pre.imports[id]? = some d) :
    Wasm.execOne 1 post store locals (.call id) env =
      Wasm.execOne 1 pre store locals (.call id) env := by
  simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, imports, atId]

/-- Dispatch alignment implies equality at *each* step, including the step
number handed to the trap classifier. This covers calls made by a guard,
a moved evaluator, or any unrelated caller. -/
theorem step_eq (imports : post.imports = pre.imports)
    (lookup : ∀ i, post.funcs[i]? = p.lookup pre i)
    (env : Wasm.HostEnv σ) (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (trap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness) :
    targetStepWithTerminal hostedAtomic trace terminal trap post env =
      protocolStep p pre env trace terminal trap := by
  funext n st
  unfold protocolStep
  split
  · rename_i l id rest ctrl
    unfold targetStepWithTerminal
    simp only [ctrl, imports]
    cases atId : pre.imports[id]? with
    | some d => rw [imported env st.store l imports atId]
    | none => rw [lookup]; cases p.lookup pre (id - pre.imports.length) <;> rfl
  · rename_i other
    exact ordinaryStep env trace terminal trap n st other

@[simp] theorem protocolStep_empty (m : Fir.Wasm.Module)
    (env : Wasm.HostEnv σ) (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (trap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness) :
    protocolStep (.empty m) pre env trace terminal trap =
      targetStepWithTerminal hostedAtomic trace terminal trap pre env :=
  (step_eq (p := .empty m) rfl (fun _ => rfl) env trace terminal trap).symm

end FirTalos.ExportRoutingRefinement
