# FIR live status

Astra holds local FIR coordination and integration for the proof and Blueprint
pass. Neon released the clean integration worktree at `989d90352` and paused
on 2026-12-11. No worker assignments or integration requests remained open.
Remote publication and worktree cleanup still require separate authorization.

| Lane | Owner | Worktree | Exact handoff or next decision |
|---|---|---|---|
| Local integration | Astra (`fir/root`) | primary `main` | Fast-forward reviewed local checkpoints only. Keep the Lean 4.37.0-rc2 and [Blueprint pins](../blueprint/lakefile.lean). |
| Proof and Blueprint review | Astra | `.worktrees/integration-4.37-realizations` on `integration/4.37-realizations` | Review and recursive target audit integrated at `692e1f40a`. Establish named-run preservation and discharge source safety for representative programs. No production contract changes. |

## Proof boundaries

- [General return](../integration/talos/FirTalos/ConcreteRootedTerminal.lean)
  consumes current-step admission. The external specification and admission
  construction in [the draft](../blueprint/FirBlueprint/Targets/Admission.lean)
  remain under statement review.
- [Unified preservation](../blueprint/FirBlueprint/Targets/UnifiedRunPreservation.lean)
  covers successful, saturated, positive-arity named calls to an admitted
  entry. [Recovery](../blueprint/FirBlueprint/Targets/UnifiedRecovery.lean)
  derives the charged path under [local source safety](../blueprint/FirBlueprint/Targets/UnifiedRunSafety.lean).
  Establishing that safety for a family of inputs is a separate obligation.
  [Replay](../blueprint/FirBlueprint/Targets/UnifiedNamedExecution.lean) also
  connects an existing charged path to both executable machines.
- [Resident linking and decoded execution](../blueprint/FirBlueprint/Chapters/Consolidations.lean)
  cover immediate arithmetic, active data segments, heap objects, bignums,
  recursive lists and bounded Arrays. Cycle 6–7 also identified closure
  dispatch and constructor reuse limitations. The ByteArray and Float
  fixtures still need proofs of the production linker equations.

Root updates this file when ownership, dependencies or decisions change.
Use a direct message when another owner needs to act. The ignored
`.fir-mailbox/` remains offline history.
