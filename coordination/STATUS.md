# FIR live status

Astra holds local FIR coordination and integration for the proof and Blueprint
pass. Neon released the clean integration worktree at `989d90352` and paused
on 2026-12-11. The FIR proof swarm starts from `12d48960f` on 2026-12-12.
Remote publication and worktree cleanup still require separate authorization.

| Lane | Owner | Worktree | Exact handoff or next decision |
|---|---|---|---|
| Local integration | Astra (`fir/root`) | primary `main` | Fast-forward reviewed local checkpoints only. Keep the Lean 4.37.0-rc2 and [Blueprint pins](../blueprint/lakefile.lean). |
| Proof and Blueprint review | Astra | `.worktrees/integration-4.37-realizations` on `integration/4.37-realizations` | Fresh module execution, arbitrary natural inputs and the exact list sum boundary landed locally at `9adf05939`. Repeated sums, exact affine space and the diagonal trap through `0944a73bc`. Next recover physical results and traces for repeated affine calls. No production contracts changed. |

## Active proof work

Each worker has a single lease under `blueprint/FirBlueprint/Targets/`
in `.worktrees/swarm-<lane>` on `swarm/<lane>` unless noted below. Astra owns integration,
the captured runners and their gas and space bounds in `.worktrees/swarm-sum`
on `swarm/sum`, and the chapter associations in the integration worktree.

| Lane | Lease | Goal |
|---|---|---|
| entry | `UnifiedNaturalEntry.lean`, `CapturedList{Encoding,Reads,Addition}.lean`, `CapturedAffineMachine*.lean`, `CapturedAffineSuccess*.lean` | Machine execution through `c5ecbc56c`. Derive the successful store and trace on `swarm/entry-success`. |
| operands | `UnifiedKnownBox*.lean` | Parameter checks through `754e3e198`. Prove compiled scalar results. |
| resources | `UnifiedIncrement*.lean` | The sequence bound is proved through `08f23fcef`. Identify the physical overflow failure. |
| challenge | `UnifiedCapacityRejection*.lean` | Prove the compiled zero-capacity trap for the installed in-place Array provider. |

## Proof boundaries

- [General return](../integration/talos/FirTalos/ConcreteRootedTerminal.lean)
  consumes current-step admission. Keep [the draft](../blueprint/FirBlueprint/Targets/Admission.lean)
  for comparison. [Unbox admission](../blueprint/FirBlueprint/Targets/UnboxRoot.lean)
  and [export return](../blueprint/FirBlueprint/Targets/UnboxRefutation.lean)
  have checked counterexamples. A replacement needs the actual operand
  kind and a budget for this invocation. The [uniform resource premise](../blueprint/FirBlueprint/Targets/NatFragmentVacuity.lean)
  is incompatible with a concrete validation entry throughout the canonical Nat fragment.
- [Named replay](../blueprint/FirBlueprint/Targets/UnifiedNamedExecution.lean)
  connects charged paths to both machines. [Guarded recovery](../blueprint/FirBlueprint/Targets/UnifiedGuardedPreservation.lean)
  recovers the path on successful source runs under local unbox, increment,
  push and array-read guards. [Captured programs](../blueprint/FirBlueprint/Targets/CapturedRawReturns.lean)
  discharge the guards statically for affine arithmetic, list length and sum.
- [Mixed numeric exports](../blueprint/FirBlueprint/Targets/NumericFaultExport.lean)
  have an exact success and trap boundary. Result laws suffice for paid
  requests. [Table replacement](../blueprint/FirBlueprint/Targets/UnpaidUniversal.lean)
  shows why an exact failure claim needs a separate handler condition
  on unpaid requests. The combined provider proves that condition.
- [Resident linking and decoded execution](../blueprint/FirBlueprint/Chapters/Consolidations.lean)
  cover immediate arithmetic, active data segments, heap objects, bignums,
  recursive lists and bounded Arrays. Cycle 6–7 also identified closure
  dispatch and constructor reuse limitations. The ByteArray and Float
  fixtures still need proofs of the production linker equations.

Root updates this file when ownership, dependencies or decisions change.
Use a direct message when another owner needs to act. The ignored
`.fir-mailbox/` remains offline history.
