import FirBlueprint.Targets.CapturedLengthSpine

/-! Relate the exact source cost and answer to the physical return of
one compiled export, with the input store chosen before the charge. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open private validationExternals from Fir.Validation.LCNF
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.CapturedRealAlgorithms

/-- The measured source result and the concrete export agree on the
same value, full runtime and mathematical natural. The charge is the
least source reserve. Only the concrete run requires available space. -/
def DecodedRun (program : ImpureProgram) (entry : Name) (args : Array Value)
    (s : RuntimeState) (initial : Wasm.Store Host) (physical : List Wasm.Value)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts)
    (fuel : Nat) (obs : Observation) (v : Value) (n threshold cost : Nat) : Prop :=
  ∃ final, threshold ≤ fuel ∧ obs = ReturnedObservation final v ∧ NatArgument final v n ∧
    Captures.MeasuredReturn program entry args s final v threshold cost ∧
    (∀ reserve, SafeInvocation fuel reserve program entry args s ↔ cost ≤ reserve) ∧
    (initial.host.runtime.heap.AddressSpaceBudget cost →
      ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial physical
        (fun store results => RefinedReturnPost final v .tobject [] store results ∧
          decodeResult? store results = some n))

theorem decodedExport {program entry kinds}
    (raw : Static.RawExport program entry kinds .tobject) :
    ∃ symbolic target hosts, Compiles program symbolic target hosts ∧
      ∀ {s initial w args fuel obs v t value n threshold cost} {physical : List Wasm.Value},
        ExecutionState unifiedProvider s initial w 0 →
        Array.size args = kinds.size →
        ConstructorArgumentsRelated w kinds.toList physical.reverse args.toList →
        runProgram fuel validationExternals program entry args s = .done obs →
        obs.outcome = .returned v →
        NatArgument t value n →
        Captures.MeasuredReturn program entry args s t value threshold cost →
        DecodedRun program entry args s initial physical target hosts fuel obs v n threshold cost := by
  obtain ⟨sym, target, hosts, compiled, agree⟩ := raw
  refine ⟨_, _, _, compiled, ?_⟩
  intro s initial w args fuel obs v t value n threshold cost physical state arity operands done
    returned natural measured
  obtain ⟨final, bytes, limit, same, enough, paid, safe, runs⟩ := agree arity done returned
  obtain ⟨lt, other, rfl⟩ := measured.mp (paid.mpr ⟨enough, same, rfl⟩)
  have eq := same.symm.trans other
  have heap : final.heap = t.heap := congrArg Observation.heap eq
  have val : v = value := Outcome.returned.inj (congrArg Observation.outcome eq)
  subst value
  have answer := NatFragment.NatArgument.transportHeap natural heap
  refine ⟨final, lt, same, answer, ?_, safe, ?_⟩
  · intro f actual charge
    rw [measured, eq]
  · intro space
    obtain ⟨idx, exported, bound, run⟩ := runs { state with budget := space } operands
    refine ⟨idx, exported, bound, ?_⟩
    intro f plenty
    obtain ⟨vs, store, ran, post⟩ := run f plenty
    exact ⟨_, _, ran, post, decodedResult answer post⟩

end FirBlueprint.Targets.CapturedRealAlgorithms
