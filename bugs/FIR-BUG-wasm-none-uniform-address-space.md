---
id: FIR-BUG-wasm-none-uniform-address-space
status: fixed
classification: wasm-adapter
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-12
reproduction: https://github.com/ejgallego/lean-fir/blob/2ff995da0/integration/talos/FirTalos/Counterexamples/AddressSpaceZero.lean
regression: integration/talos/FirTalos/Binary/JointCorrect.lean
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
lake build FirBlueprint.Targets.BoxBudget FirBlueprint.Targets.NatFragmentConstantRun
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

A second mechanism affects even bodies that allocate nothing.
`AddressSpace.localCost` in `AddressSpaceLocal.lean` constructs a
related core from any local adaptation and the frame resources.
No proof of reachability from the body is required. In
`NatFragmentLocal.lean`, `Provider.adaptedProbe` uses the two parameter
slots, a fresh local and the retained addition import of any canonical
Nat row. On 2147483647 and one this local code charges 40 bytes.

`Provider.safety_iff` in `NatFragmentVacuity.lean` proves that for
any source implementation providing addition, the law holds on these
modules exactly when there is no concrete implementation of the three
frame laws. `Provider.validation` excludes all entries under this law
for the validation dispatcher. `Constant.invocation` in
`NatFragmentConstantRun.lean` verifies an actual zero-cost export on
arbitrary Wasm stores and argument pairs. It returns the immediate
encoding of seven and clears the failure flag.

## Semantic impact

Implications from the uniform premise, including `P_success`, are
vacuously true on these writers and on the entire canonical Nat
fragment for the validation dispatcher. This does not refute the conditional
simulation or imply that an actual call runs out of memory.

## Classification and triage

The problem lies in resource quantification. It is independent of
the operand-typing problems in the two unbox bug cards.

## Workaround

Use a source-indexed charge and supply the budget at the actual entry.
A successor to the uniform theorem needs a maintained relation between
the run and the remaining budget. Restrict its code premise to
reachable steps of the selected declaration.

## Upstream tracking

none

## Resolution and regression

Fixed by removing the premise together with the older proof. The current
statement bounds the memory of one run (`SmallRun`) and has no premise about
every step.

The older proof and the files linked above were retired. The links show them at
the last commit that had them.
