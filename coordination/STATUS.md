# FIR live status

Astra holds local FIR coordination and integration for the proof and Blueprint
pass. Neon released the clean integration worktree at `989d90352` and paused
on 2026-12-11. The FIR proof swarm starts from `12d48960f` on 2026-12-12.
Remote publication and worktree cleanup still require separate authorization.

| Lane | Owner | Worktree | Exact handoff or next decision |
|---|---|---|---|
| Local integration | Astra (`fir/root`) | primary `main` | Fast-forward reviewed local checkpoints only. Keep the Lean 4.37.0-rc2 and [Blueprint pins](../blueprint/lakefile.lean). |
| Proof and Blueprint review | Astra | `.worktrees/integration-4.37-realizations` on `integration/4.37-realizations` | Local main `e87b8442d` includes arbitrary affine batches and scalar flow. Represented entry checks and retained Array reads through `a70e6bd3e`. Next relate the fallback trap to the raw source run. No production contracts changed. |

## Active proof work

Each worker has a single lease under `blueprint/FirBlueprint/Targets/`
in `.worktrees/swarm-<lane>` on `swarm/<lane>` unless noted below. Astra owns integration,
the captured runners, `UnifiedScalarFlow*.lean` and `UnifiedGet*.lean` in `.worktrees/swarm-sum`
on `swarm/sum`, and the chapter associations in the integration worktree.

| Lane | Lease | Goal |
|---|---|---|
| entry | `UnifiedNaturalEntry.lean`, `CapturedList{Encoding,Reads,Addition}.lean`, `CapturedAffineMachine*.lean`, `CapturedAffineSuccess*.lean`, `CapturedAffineIterate*.lean` | Feedback and first failing iteration through `83d5cd234` on `swarm/entry-success`. |
| operands | `UnifiedKnownBox*.lean`, `UnifiedArrayMany*.lean` | Compiled parameter round trip through `331bd5967`. Check repeated Array pushes. |
| resources | `UnifiedIncrement*.lean` | First compiled overflow through `98407ade1`. Generalize to arbitrary prefixes. |
| challenge | `UnifiedCapacityRejection*.lean` | Compiled zero-capacity trap through `c1b19fb06`. Check allocation failure before the push. |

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
