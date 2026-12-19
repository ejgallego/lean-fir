import FirBlueprint.Targets.ClosureExportNames
import FirBlueprint.Targets.NamedTransport
import FirBlueprint.Targets.NamedObjectTerminal

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

open ObjectBoundary PairProgram
open FirBlueprint.Targets.ClosureExportNames (mainPrinted)

/-- All four receiver annotations supply real named invocations outside
uniform admission. Use only the empty-suffix body result to recover the
export postcondition at the actual terminal runtime for every caller. -/
theorem receiver_bridge (s : Shape) :
    ∃ compiled, checkUnifiedCompilation s.source = .ok compiled ∧
      ∀ a b : UInt64, a.toNat ≤ maxImmediatePayload → b.toNat ≤ maxImmediatePayload →
      let sym := compiled.symbolic
      let target := compiled.target
      let hosts := compiled.hosts
      ∃ spec : ConcreteSupportedExport s.source s.ctx s.code sym s.callerRow target hosts "main",
        LCNFEntryCondition spec rejectExternals [] Invocation.allocation {} (pair a b).parameters
          (initialStore sym target.wasmModule)
          (initialWitness sym.closureDispatch sym.closureDescriptors) (pair a b).inputs ∧
        (¬ ConcreteStructuredCompilerCurrentStepAdmission s.source sym target hosts rejectExternals) ∧
        spec.sourceResultKind = Shape.kind s.taggedBinder ∧
        ExecSteps rejectExternals 6 (s.entryBody a b) (s.finished a b) ∧
        ExecSteps rejectExternals 7 (s.start a b) (s.finished a b) ∧
        ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule "main"
          (initialStore sym target.wasmModule) ((pair a b).inputs ++ tail)
          (RefinedReturnPost (s.finished a b).runtime (.object (.tagged b))
            spec.sourceResultKind tail) := by
  obtain ⟨compiled, checked, _, fails⟩ := s.accepted_boundary
  refine ⟨compiled, checked, ?_⟩
  intro a b ha hb
  obtain ⟨row, spec, _, chosen, kind, entry⟩ := s.generated_entry a b checked ha hb
  obtain ⟨bound, _⟩ := s.rootOperands a b row ha hb
  have bodySteps : ExecSteps rejectExternals 6 (s.entryBody a b) (s.finished a b) :=
    objectBoundary_entryBody_steps s a b rejectExternals
  have start : sourceCodeState s.ctx {} (pair a b).parameters s.code = s.entryBody a b := by
    simp [sourceCodeState, Shape.entryBody, spec.contextProgram]
  have done : executeStep rejectExternals (s.finished a b) =
      .done (ReturnedObservation (pair a b).consumed (.object (.tagged b))) := by
    simp [executeStep, s.coreStep_finished a b, PairProgram.Invocation.answer,
      PairProgram.Invocation.right, ObjectBoundary.pair]
  have selected : spec.sourceDeclaration.name = `main := by rw [chosen]; rfl
  have positive : 0 < spec.sourceDeclaration.params.size := by
    rw [chosen]
    exact Nat.zero_lt_succ 1
  have binding : bindParams spec.sourceDeclaration.params (pair a b).args =
      .ok (pair a b).parameters := by rw [chosen]; exact bound
  have bridge := @transport_of_bodyTrace s.source `main s.ctx s.code compiled.symbolic s.callerRow
    compiled.target compiled.hosts
  rw [mainPrinted] at bridge
  have targetEmpty : ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
      "main" (initialStore compiled.symbolic compiled.target.wasmModule) (pair a b).inputs
      (fun last vs => RefinedReturnPost (s.finished a b).runtime (.object (.tagged b))
        spec.sourceResultKind [] last vs ∧ True) := by
    obtain ⟨final, _, found, _, _, _, _, _, post, runs⟩ :=
      s.compiled_run a b ha hb checked rejectExternalImpl
    rw [kind]
    refine ⟨_, found, 4, ?_⟩
    intro fuel enough
    have ranTarget := runs compiled.hosts.env (fun _ _ => rfl) [] fuel
    rw [ite_eq_right (Nat.not_lt.mpr enough), List.append_nil] at ranTarget
    exact ⟨_, final, ranTarget, post [], trivial⟩
  obtain ⟨named, _, _, _, _, suffixes⟩ :=
    bridge (v := .object (.tagged b)) (extra := fun _ => True) spec
      selected positive binding entry.1 (start.symm ▸ bodySteps) done rfl targetEmpty
  refine ⟨spec, entry, (fails a b ha hb).2.1, kind, bodySteps, named, fun tail => ?_⟩
  obtain ⟨idx, found, fuelBound, run⟩ := suffixes tail
  exact ⟨idx, found, fuelBound, fun fuel enough => by
    obtain ⟨vs, final, ok, post, _⟩ := run fuel enough
    exact ⟨vs, final, ok, post⟩⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
