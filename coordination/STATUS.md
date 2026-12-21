# FIR live status

Astra owns local integration and Blueprint review. Neon coordinates the
supervised proof workers. Automatic assignments remain on hold pending
VBP navigation support and review of each FIR claim and consumer path.
Remote publication and worktree cleanup still require separate authorization.

| Lane | Owner | Worktree | Exact handoff or next decision |
|---|---|---|---|
| Local integration | Astra (`fir/root`) | primary `main` | Fast-forward reviewed local checkpoints only. Keep the Lean 4.37.0-rc2 and [Blueprint pins](../blueprint/lakefile.lean). |
| Proof and Blueprint review | Astra | `.worktrees/named21-integration` on `integration/named21` | [Named transfer](../docs/fir-ii-source-typing.md) reaches the callback and restores the caller in the [projection family](../blueprint/Tests/PapSource.lean). |
| Runtime review | Astra | `.worktrees/named21-runtime` on `fir-ii/runtime-boundary21` | Separate experiment. Keep the runtime split and concrete host diagnostics out of proof integration. |
| Named-call review | Neon | `.worktrees/neon-scale-01` | No standing worker leases. Keep the wider direct counter proof for inputs excluded by paid entry. |
| W6 | Held | `51b5fdd91` | Reachable-step hypothesis still forces admission at zero cost. |

## Open proof decisions

- [Named closures](../docs/fir-ii-source-typing.md#what-crosses-a-named-call).
  The [generated row](../blueprint/FirBlueprint/Targets/PipelineExport.lean)
  and invocation evidence give the initial frame without a flow check.
  The full supported export still requires whole-program closure flow.
  [Lowering](../blueprint/FirBlueprint/Targets/PapRealization.lean)
  now supplies a physical prefix for a receiver starting with a UInt64 box.
  Derive the remaining dispatch and return instructions for a receiver
  that applies the closure and returns a local. Preserve the caller's
  arbitrary continuation, the erased positions and the ownership checks.
  A shape supplied by one caller covers only that call.
- [General return](../integration/talos/FirTalos/ConcreteRootedTerminal.lean)
  consumes current-step admission. [Unbox](../blueprint/FirBlueprint/Targets/UnboxRoot.lean)
  and [export](../blueprint/FirBlueprint/Targets/UnboxRefutation.lean)
  counterexamples require the actual operand kind. Use a budget for the
  invocation. The [uniform premise](../blueprint/FirBlueprint/Targets/NatFragmentVacuity.lean)
  excludes concrete validation entry throughout the canonical Nat fragment.
- [Effectful calls](../blueprint/FirBlueprint/Targets/EffectfulNamedReturn.lean).
  [Paid binding](../blueprint/FirBlueprint/Targets/RootedPaidAdvance.lean)
  handles both pure and effectful responses. Derive the admitted domain,
  signature and budget from source invariants.
  [Unpaid requests](../blueprint/FirBlueprint/Targets/UnpaidUniversal.lean)
  still require a failure law for exact fault claims.
- [Resident linking](../blueprint/FirBlueprint/Chapters/Consolidations.lean).
  ByteArray and Float fixtures still need the production linker equations.
