---
id: FIR-BUG-hosted-event-loses-arguments
status: confirmed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 78f3e2cfc3289d521a7a045739d9f4d0eea95dca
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

The event should also store the heap and the world before the call. The observer
can then ask the host again and take the observation from its reply, and read the
message of a panic. Both laws then hold by definition.
