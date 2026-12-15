import FirBlueprint.Targets.RootedPaidExport
import FirBlueprint.Targets.ExternalReplay
import FirBlueprint.Targets.NamedStack

/-! Move an exact paid body execution to a named call. The validating
interpreter may support more operations than the installed source model. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness FirBlueprint.Contracts
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace FirBlueprint.Targets

/-- Inclusion preserves each intermediate state, including the final runtime. -/
theorem ExternalReplay.Included.steps {small large : ExternalImpl}
    (incl : ExternalReplay.Included small large) {n : Nat} {s t : MachineState}
    (path : ExecSteps small n s t) : ExecSteps large n s t := by
  induction path with
  | refl => exact .refl _
  | step step _ ih => exact .step (incl.advance step) ih

/-- Prepend the actual entry transition, and restore an arbitrary caller
stack beneath the result without losing the exact charge. -/
theorem Rooted.PaidBody.named
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {name : Name} {impl large : ExternalImpl} {args : Array Value}
    {rt after : RuntimeState} {env : Env} {v : Value} {steps cost reserve : Nat}
    {st : Wasm.Store Host} {w : RefinementWitness} {params : List Wasm.Value} {facts}
    (spec : ConcreteSupportedExport program ctx body sym fn target hosts name.toString)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w params)
    (start : executeStep large (initialState program name args rt) =
      .next (sourceCodeState ctx rt env body))
    (incl : ExternalReplay.Included impl large)
    (path : Rooted.PaidBody ctx impl spec.sourceResultKind rt env body after v steps cost)
    (fits : cost ≤ reserve) (priced : Rooted.Priced body) :
    ∃ src, ExecSteps large (steps + 1) (initialState program name args rt) src ∧
      src.runtime = after ∧ src.control = .yielded v ∧ src.frames = [] ∧
      executeStep large src = .done (ReturnedObservation after v) ∧
      (∀ fuel obs, runProgram fuel large program name args rt = .done obs ↔
        steps + 2 ≤ fuel ∧ obs = ReturnedObservation after v) ∧
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString
        st (params ++ tail) (fun last vs =>
          RefinedReturnPost src.runtime v spec.sourceResultKind tail last vs ∧
          last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + cost) := by
  obtain ⟨src, trace, eq, control, empty, done, targetRun⟩ :=
    path.terminalExport spec caches entry fits
  have full := ExecSteps.step start (incl.steps trace)
  have terminal := ExternalReplay.terminal (large := large) done
    (show (ReturnedObservation after v).outcome = .returned v from rfl)
  refine ⟨src, full, eq, control, empty, terminal,
    fun _ _ => SourceFuel.result_iff full terminal, ?_⟩
  intro tail
  rw [eq]
  exact export_append_callerTail spec.exported spec.notImport spec.targetFunctionFound
    entry.1 targetRun tail (fun _ _ post =>
      ⟨refinedReturnPost_append_tail post.1 tail, post.2 priced⟩)

end FirBlueprint.Targets
