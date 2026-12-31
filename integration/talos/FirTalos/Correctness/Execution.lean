module

public import FirTalos.Correctness.Host
public import FirTalos.Differential
public import Interpreter.Wasm.Spec.Defs

@[expose] public section

namespace FirTalos.Correctness

open Fir.Wasm
open Fir.LeanIR.Impure

/-- The postcondition used to connect a successful Talos run to W3 observations. -/
def RelatedPost (resultKinds : Array AbiKind) (source : Observation)
    (store : Wasm.Store RuntimeHost) (values : List Wasm.Value) : Prop :=
  ∃ target,
    observeTarget resultKinds (.Success values store) = target ∧
      compareObservations source target = .related source target

end FirTalos.Correctness
