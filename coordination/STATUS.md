# FIR live status

Astra holds local FIR coordination and integration for the proof and Blueprint
pass. Neon released the clean integration worktree at `989d90352` and paused
on 2026-12-11. No worker assignments or integration requests remained open.
Remote publication and worktree cleanup still require separate authorization.

| Lane | Owner | Worktree | Exact handoff or next decision |
|---|---|---|---|
| Local integration | Astra (`fir/root`) | primary `main` | Fast-forward reviewed local checkpoints only. Keep the Lean 4.37.0-rc2 and [Blueprint pins](../blueprint/lakefile.lean). |
| Proof and Blueprint review | Astra | `.worktrees/integration-4.37-realizations` on `integration/4.37-realizations` | Base `989d90352`. Reconcile theorem scope, graph dependencies and target audit coverage. No production contract changes. |

## Proof boundaries at handoff

- [General return](../integration/talos/FirTalos/ConcreteRootedTerminal.lean)
  consumes current-step admission. The external specification and admission
  construction in [the draft](../blueprint/FirBlueprint/Targets/Admission.lean)
  remain under statement review.
- [Unified preservation](../blueprint/FirBlueprint/Targets/UnifiedFragmentEndToEnd.lean)
  derives the compiler equations for six interacting features. Relating a
  successful named interpreter call to the charged body derivation still needs
  a source invariant. The [fragment atlas](../blueprint/FirBlueprint/Chapters/FragmentAtlas.lean)
  records the individual fragments and captured programs.
- [Resident linking and decoded execution](../blueprint/FirBlueprint/Chapters/Consolidations.lean)
  cover immediate arithmetic, active data segments, heap objects, bignums,
  recursive lists and bounded Arrays. Cycle 6–7 also identified closure
  dispatch and constructor reuse limitations. The ByteArray and Float
  fixtures still need proofs of the production linker equations.

Root updates this file when ownership, dependencies or decisions change.
Use a direct message when another owner needs to act. The ignored
`.fir-mailbox/` remains offline history.
