# Production closure-flow equations (2026-10-22)

This isolated W6 candidate answers `ROOT-W6-20261022-005` and the Blueprint
consumer request `BP-ROOT-20261022-014`. Its base is
`4cd9590bd59087db22a6048c74ffd294f7305c45`, on the experimental final-4.35
development line. Root review is required before consumer adoption; this is not
a main/toolchain migration or an end-to-end compiler-correctness result.

## Obligation discharged

The production `closureFlowSafeCode`/`closureFlowSafeAlt` mutual partial
definitions were opaque to kernel reduction. The old environment did not
provide `closureFlowSafeCode.eq_def`, and a return equation could not be closed
by `rfl`. Rather than postulate equations or add a parallel consumer checker,
the production traversal is now total, with termination measured by the size of
the current `Code` or `Alt`.

The new production interface provides the following:

- Generated `closureFlowSafeCode.eq_def` and `closureFlowSafeAlt.eq_def`.
- Explicit return, unreachable, jump, let, join, cases and alternative equations.
- `closureFlowSafeProgram_iff` and singleton code/extern lifting equations.
- A checked application to an actual production capture, not hand-written code:
  `Fir.Wasm.ClosureFlowTests.capturedIdentitySafe` proves
  `closureFlowSafeProgram identityProgram = true`, where `identityProgram` is
  captured and kernel-reified from `Fir.Validation.Corpus.Source.idUInt64`.

The capture test reduces its actual declaration array and actual return body,
then applies `closureFlowSafeProgram_singleton_code` and
`closureFlowSafeCode_return`. It does not pass through a native decision, a
bit-vector decision, an upstream checker bridge, or a client assumption.

## Preserved traversal and policy

Every executable branch and all shape-transfer helpers are retained:

- Lets check `closureApplicationSafe` and carry exactly the existing
  `closureResultShape?` result to the continuation.
- Joins remove parameter shapes only in the join body; their surrounding
  continuation retains the original environment. Both branches are checked.
- Cases retain ordered, short-circuiting `Array.all` over every alternative.
- All seven mutation/reference-count continuations retain their shape environment.
- Jumps, returns, unreachable code and external declarations keep their previous
  conditions. Impossible impure constructors are still eliminated, not accepted
  through a fallback.

The only traversal-expression change is `cases.alts.attach.all`: membership
evidence proves that recursive alternatives are smaller. Standard `Array.attach`
is implemented as a zero-copy subtype view. The checked public cases equation
restores exactly `cases.alts.all (closureFlowSafeAlt program shapes)`, hiding
that proof-only view from consumers. No fuel limit, permissive default,
return-only bypass or admission-policy change is introduced.

## Focused validation and trust

Run with the ordinary worktree-local cache/TMPDIR environment from `AGENTS.md`:

```sh
lake build Fir.Wasm.ClosureFlowTests Fir.Wasm.Examples Fir.Compiler.LCNF Fir.Validation.Corpus
lake env lean Fir/Wasm/WellFormed.lean
lake env lean Fir/Wasm/ClosureFlowTests.lean
git diff --check
```

These checks pass on Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
The tests exercise every mutation continuation, unknown/oversaturated closure
rejection, join parameter shadowing, a rejected case after an accepted case,
and the actual captured identity. Fresh direct elaboration also writes an
independent `WellFormed.olean` under ignored local evidence.

All 19 named equation/lifting/regression endpoints in the focused compiled
audit depend only on **`propext` and `Quot.sound`**. None gains
`Classical.choice`, a generated native/bv dependency, or a project axiom.
The audit includes both generated mutual equations and the captured identity.
Beam had no installed final-4.35 target; these were batch Lean checks, not
claimed Beam results or an installation/configuration change.

The unchanged old partial executable is preserved as an ignored test-only
oracle, copied from the exact base. Old and new results agree on:

| Inputs | Checked | Accepted | Rejected | Differences |
| --- | ---: | ---: | ---: | ---: |
| Named Wasm fixtures | 69 | 64 | 5 | 0 |
| Distinct current corpus capture root sets | 438 | 408 | 30 | 0 |

The current captures contain 1,131 declarations. Repeated input invocations
are deduplicated by entry and dependency list; the corpus has 721 invocations.
One additional distinct root set is explicitly excluded **before either
checker runs**, because an explicit `Source.record` dependency produces an
upstream capture panic. Its fresh-process reproduction and successful exit
despite the panic are recorded in
`bugs/FIR-BUG-wasm-none-implemented-by-explicit-root-capture.md`. The failed
unfiltered attempt is retained but is not counted as clean evidence. No
production capture workaround or validation-policy change is made.

These comparisons are **not a kernel equality theorem relating the opaque old
oracle to its replacement**. The new equations also **do not prove the
semantic soundness of closure analysis**. They expose the full existing
production computation to the kernel so that a consumer can discharge its
actual compiler-owned check without adding trust.

## Checkpoint gates and remaining boundaries

`make check` builds the library, examples and scalar surface, then fails at the
existing final-4.35 structural-coverage gate: 2,163/2,163 results agree across
native/LCNF/V8, but 20 findings remain in five cases (four generic discarded
UInt64/USize boxes and `mixed-closure-capture-zero`). Those requirements are
unchanged. Individual bug-card, trusted-source, proof-trust source/test,
placeholder and mailbox gates pass.

`make talos-setup` and the full `ConcreteResidentFloat` target (3,264 jobs)
pass. The complete `make talos-check` rebuilds the affected FIR proof cone,
including the rooted/terminal endpoints, but fails at the two existing
final-4.35 migration boundaries:

- `FirTalos/TrustAudit.lean:51`: the inventory for
  `FirTalos.Concrete.RuntimeStepTransports.trans` still expects
  `[propext, Quot.sound]` but sees the already diagnosed additional
  `Classical.choice`. This candidate does not import the separate migration
  inventory update or modify any inventory.
- `Interpreter/Wasm/SmallStep.lean:3255`: constructor
  `Wasm.SmallStep.Step.load16SI64Trap` exceeds the Lean runtime's constructor-tag
  limit during native code generation. No Talos/Lean workaround is applied.

The full gate is therefore **not green**. These failures are distinct from the
new 19-endpoint standard-only audit and are not waived by its result. The full
log is `.deps/tool-logs/talos_check_.bFu7SV.log`; the gate summary is retained in
the evidence directory below.

Local evidence directory: `.deps/closure-flow-interface-20261022/`, containing
the opacity probe, preserved oracle/comparison harness, clean and failed
comparison logs, fresh direct checks, the 19-endpoint axiom audit and gate logs.
The new regression module is a focused target, not a silent root-Makefile edit.
No ABI/Lower, shape helper, emitter, runtime, semantics, Blueprint, dependency,
trust inventory or shared build configuration is changed. Old W6 proof objects
and the completed literal package branch remain preserved.

The Blueprint owner can reuse the program lifting and branch equations for its
own exact captured identity after root review. That application remains
separate from the independent ABI-classifier repair, general admission,
resident linking, retained Stored input and capture-faithfulness obligations.
