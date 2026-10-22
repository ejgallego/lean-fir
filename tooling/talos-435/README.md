# Experimental final Lean 4.35 qualification

This is a child-only dependency experiment, not an accepted main dependency.
It retains pristine Talos 80644390de3ad4db3055445259a034413ae41577 and overrides
mathlib to final v4.35.0 commit 56a005855ea17e0b0958f73ec801ae140b0a1679 in the
root project. Upstream Talos itself still pins Lean/mathlib 4.34.1.

`setup.sh` authenticates upstream tracked files, mirrors the unchanged FIR proof
sources with the existing authenticated Float normalization, and installs the
exact experimental final compiler/manifest. The local `.deps/talos-434` consumer
path is retained for existing recipes; no mutable state is shared with another
worktree. `check.sh` preserves compiled and forced direct exact trust checks.

See docs/lean-435-final-qualification.md for results and blockers. No proof-body
or axiom-inventory edit is included. Unknown identities still fail closed.
