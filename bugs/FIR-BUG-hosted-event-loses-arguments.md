---
id: FIR-BUG-hosted-event-loses-arguments
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: wasm
pass: none
discovered-by: refinement-proof
first-seen: 2026-12-25
reproduction: bugs/repro/HostedEventArguments.lean
regression: bugs/repro/HostedEventArguments.lean
---

# Summary

An event of the hosted model stores the argument words of an external call. For
an object this is its address. The heap at the time of the call is lost. The
observer `HostServices.observe` sees only the event, so it cannot tell which
message a panic reported or which string a public call received.

## Minimal reproduction

Two runs that panic with the messages "a" and "b". In both the message is the
first object of the heap, so it has the same address. The world does not change.

## Exact commands

From `.deps/talos-434/project`, after `make talos-setup`:

```sh
lake env lean ../../../bugs/repro/HostedEventArguments.lean
```

## Expected semantics

The contract observes a panic as `.report message`, and a public call with the
contents of its arguments.

## Actual behavior

Both runs give equal events, so every observer gives equal observations.

## Proof or differential evidence

`no_panic_service`: no `HostServices` satisfy the panic law of the external call
proof, for any module with a panic. `no_public_service`: a host that gives the
same reply for two strings at one address, and reports each string, has no
observer either. The contract asks public hosts for exactly these reports.

## Semantic impact

Theorems with these laws as premises say nothing about programs that panic, or
that pass objects to public calls. Calls with scalar arguments are not affected.
The emitted code is not affected.

## Classification and triage

A defect of the hosted model. `Contract.lean` needs no change.

## Workaround

None.

## Upstream tracking

None. Lean is not involved.

## Resolution and regression

Fixed by adding `heapBefore : MemoryState` and `worldBefore : Nat` snapshots to
`ConcreteExternalEvent` (`Fir/Wasm/Concrete/GlobalCorrectness.lean`), threading
them through `ConcreteExternalRequest.event` and
`ConcreteRuntimeState.applyExternalResponse`
(`Fir/Wasm/Concrete/ExternalCorrectness.lean`), and updating direct hosted
event consumers (`HostedTrace`, `HostedOracleBridge`, `HostedExternalReplies`,
`HostedExternalVisibility`, `HostedOracleRelated`, `HostedPanicAdvance`).

`bugs/repro/HostedEventArguments.lean` now verifies both regressions with
concrete `HostServices` inhabitants (`panicServices` and `publicServices`):
- `panic_service_reporter_law` and `panic_service_distinguishes_same_address`:
  recovers the UTF-8 message from `e.heapBefore`, distinguishing `"a"` vs `"b"`
  at address `1024` with unchanged world `0`.
- `public_service_observer_law` and `public_service_distinguishes_same_address`:
  re-queries `tgt` with `e.heapBefore` and `e.worldBefore`, proving
  `ExternalOracleObservationLaw` for every `TargetOracle` and distinguishing
  two strings at address `1024`.
