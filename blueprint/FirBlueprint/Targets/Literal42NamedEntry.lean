import FirBlueprint.Targets.Literal42

/-!
# Literal42 named-entry/cache diagnostics

These results document the existing difference between named source invocation
and the direct code-body source-export adapter. The proved body-export endpoint
and its full runtime postcondition are unchanged. The observation calculation
below is a separately named diagnostic, not a replacement refinement contract.
-/

namespace FirBlueprint.Targets
open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Correctness

/-- The source runtime after the cold nullary named invocation publishes main. -/
def literal42NamedPublishedRuntime : RuntimeState :=
  ({} : RuntimeState).setGlobal `main (.object (.tagged (UInt64.ofNat 42)))

/-- Exact yielded state after the fixed named invocation's cache frame fires. -/
def literal42NamedFinalState : MachineState :=
  { program := abiLiteralProgram
    control := .yielded (.object (.tagged (UInt64.ofNat 42)))
    env := [(abiLiteralDecl.fvarId, .object (.tagged (UInt64.ofNat 42)))]
    runtime := literal42NamedPublishedRuntime }

/-- Named invocation enters the body with a cache frame and publishes its
immediate result in four internal next-steps, independently of source externals. -/
theorem literal42NamedEntrySteps (sourceExternals : ExternalImpl) :
    ExecSteps sourceExternals 4
      (initialState abiLiteralProgram `main #[]) literal42NamedFinalState := by
  refine .step (second := {
    program := abiLiteralProgram
    control := .code abiLiteralCode
    frames := [.cache `main] }) (by rfl) ?_
  refine .step (second := {
    program := abiLiteralProgram
    control := .code (.return abiLiteralDecl.fvarId)
    env := [(abiLiteralDecl.fvarId, .object (.tagged (UInt64.ofNat 42)))]
    frames := [.cache `main] }) (by rfl) ?_
  refine .step (second := {
    program := abiLiteralProgram
    control := .yielded (.object (.tagged (UInt64.ofNat 42)))
    env := [(abiLiteralDecl.fvarId, .object (.tagged (UInt64.ofNat 42)))]
    frames := [.cache `main] }) (by rfl) ?_
  exact .step (by rfl) (.refl _)

/-- The publication changes source globals even though tagged42 needs no heap
persistence transition. The full terminal source runtime is not empty. -/
theorem literal42NamedCachePublished :
    literal42NamedPublishedRuntime.globals =
      [(`main, .object (.tagged (UInt64.ofNat 42)))] ∧
    literal42NamedPublishedRuntime ≠ ({} : RuntimeState) := by
  refine ⟨rfl, ?_⟩
  intro equals
  have globals := congrArg RuntimeState.globals equals
  cases globals

/-- This fixture's actual published-runtime return has the same existing public
observation as its body return. Globals are omitted by that projection; no
full-runtime refinement or cache-erasure principle follows from this equality. -/
theorem literal42NamedEntryObservation (sourceExternals : ExternalImpl) :
    ExecEvaluates sourceExternals (initialState abiLiteralProgram `main #[])
      (ReturnedObservation literal42NamedPublishedRuntime
        (.object (.tagged (UInt64.ofNat 42)))) ∧
    ReturnedObservation literal42NamedPublishedRuntime
        (.object (.tagged (UInt64.ofNat 42))) =
      ReturnedObservation {} (.object (.tagged (UInt64.ofNat 42))) := by
  exact ⟨⟨4, literal42NamedFinalState,
    literal42NamedEntrySteps sourceExternals, by rfl⟩, rfl⟩

/-- A final store satisfying the proved body postcondition cannot also refine
this named invocation's published source runtime, even under another witness.
This is the existing entry/cache contract boundary, not a failure of the body
export theorem or a new production correction requirement. -/
theorem literal42BodyPost_excludesNamedRuntime
    {final : Wasm.Store FirTalos.Concrete.Host} {results : List Wasm.Value}
    (body : FirTalos.Concrete.RefinedReturnPost {}
      (.object (.tagged (UInt64.ofNat 42))) .tobject [] final results) :
    ¬ ∃ witness,
      ConcreteRuntimeRel final.host.runtime witness
        literal42NamedPublishedRuntime := by
  obtain ⟨bodyWitness, physical, bodyRuntime, _failure, _value, _returned⟩ := body
  rintro ⟨namedWitness, namedRuntime⟩
  obtain ⟨slot, lane, slotFound, initialized, _related⟩ :=
    namedRuntime.globals.semanticToConcrete `main
      (.object (.tagged (UInt64.ofNat 42))) (by rfl)
  obtain ⟨value, impossible, _related⟩ :=
    bodyRuntime.globals.concreteToSemantic `main slot lane slotFound initialized
  simp [findGlobal?] at impossible

end FirBlueprint.Targets
