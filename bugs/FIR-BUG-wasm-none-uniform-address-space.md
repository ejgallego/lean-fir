---
id: FIR-BUG-wasm-none-uniform-address-space
status: confirmed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-12
reproduction: blueprint/FirBlueprint/Targets/BoxBudget.lean
regression: none
---

# Summary

`ConcreteStructuredCurrentStepAddressSpaceSafety` implies zero cost
for every admitted advancing code step in its domain. It cannot
express that a particular invocation has enough space for a positive charge.

## Minimal reproduction

Compile a unary scalar boxing function. Supply a represented scalar in
the module's initial store with 40 spare bytes. Its first let advances
and has a structured direct admission charging 40 bytes. Reuse the
same state and focus, weakening the active heap budget to zero.

## Exact commands

With the repository's documented cache exports, run

```sh
make talos-setup
cd blueprint
lake build FirBlueprint.Targets.BoxBudget
```

## Expected semantics

An invocation with the resources to pay for each allocation should be
eligible for an execution theorem with a resource premise.

## Actual behavior

The uniform premise checks the same admission against every remaining
budget satisfying the frame, including zero. The charge would need to
satisfy `40 ≤ 0` regardless of available memory.

## Proof or differential evidence

In `FirBlueprint.Targets.AddressSpace`, `weaken` preserves both machines
and the entire suspended stack. `safety_iff` characterizes the law at zero
budget. `impossible_at_entry` applies to any positive charge at a
validated root. `Writer.vacuity` constructs the counterexample for each
scalar and its actual generated module.

## Semantic impact

Implications from the uniform premise, including `P_success`, are
vacuously true on these writers. This does not refute the conditional
simulation or imply that an actual call runs out of memory.

## Classification and triage

The problem lies in resource quantification. It is independent of
the operand-typing problems in the two unbox bug cards.

## Workaround

Use a source-indexed charge and supply the budget at the actual entry.
A successor to the uniform theorem needs a maintained relation between
the run and the remaining budget.

## Upstream tracking

none

## Resolution and regression

unresolved
