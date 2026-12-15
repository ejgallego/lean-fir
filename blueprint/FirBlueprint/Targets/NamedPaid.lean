import FirBlueprint.Targets.RootedPaidExport
import FirBlueprint.Targets.NamedEvidence

/-! Move an exact paid body execution to a named call. The validating
interpreter may support more operations than the installed source model. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness FirBlueprint.Contracts
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace FirBlueprint.Targets

/-- Prepend the actual entry transition at an arbitrary export label `label`,
and restore an arbitrary caller stack beneath the result without losing the
exact charge. -/
theorem Rooted.PaidBody.named_at
    {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {label : String} {name : Name} {impl large : ExternalImpl}
    {args : Array Value} {rt after : RuntimeState} {env : Env} {v : Value}
    {steps cost reserve : Nat} {st : Wasm.Store Host} {w : RefinementWitness}
    {params : List Wasm.Value} {facts}
    (spec : ConcreteSupportedExport program ctx body sym fn target hosts label)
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
      ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule label
        st (params ++ tail) (fun last vs =>
          RefinedReturnPost src.runtime v spec.sourceResultKind tail last vs ∧
          last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + cost) := by
  obtain ⟨src, trace, eq, _, _, done, targetRun⟩ :=
    path.terminalExport spec caches entry fits
  have targetPriced : ConcreteExportTerminatesWith hosts.env target.wasmModule label st params
      (fun last vs => RefinedReturnPost src.runtime v spec.sourceResultKind [] last vs ∧
        last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + cost) := by
    rw [eq]
    obtain ⟨idx, found, bound, run⟩ := targetRun
    exact ⟨idx, found, bound, fun fuel enough => by
      obtain ⟨vs, last, ok, post, cursor⟩ := run fuel enough
      exact ⟨vs, last, ok, post, cursor priced⟩⟩
  obtain ⟨_, full, terminal, control, empty, _, runs, suffixes⟩ :=
    supportedExport_namedReturn_of_bodyTrace spec entry.1 start incl trace done
      (show (ReturnedObservation after v).outcome = .returned v from rfl) targetPriced
  exact ⟨src, full, eq, control, empty, terminal, runs, suffixes⟩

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
          last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + cost) :=
  path.named_at spec caches entry start incl fits priced

end FirBlueprint.Targets
