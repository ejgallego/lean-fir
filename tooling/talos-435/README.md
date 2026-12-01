# Experimental Lean 4.37 RC1 qualification

This is a child-only dependency experiment, not an accepted main dependency.
It retains pristine Talos 80644390de3ad4db3055445259a034413ae41577 and overrides
mathlib to v4.37.0-rc1 commit 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 in the
root project, including Mathlib's exact RC1 dependency closure. Upstream Talos
itself still pins Lean and Mathlib 4.34.1.

`setup.sh` authenticates upstream tracked files, mirrors the unchanged FIR proof
sources with the existing authenticated Float normalization, and installs the
exact experimental compiler and manifest. The local `.deps/talos-434` consumer
path is retained for existing recipes; no mutable state is shared with another
worktree. Setup derives a local copy of the authenticated Interpreter Lake
config with `allowNonModules = true` and an isolated build directory. This
prevents the legacy-module advisory from multiplying in RC1 build traces.
Lake uses that copy via the worktree-local package override. Setup refuses
conflicting overrides and leaves pinned Talos files and manifests untouched.
`blueprint/` is a separate Lake workspace. For the reviewed RC1 Blueprint
lock and Lakefile, setup also installs `blueprint/.lake/package-overrides.json`
with only the locked Interpreter entry's `configFile` changed. The entry
must still resolve to the pinned Interpreter in this worktree. Setup skips
non-RC1 Blueprint workspaces and rejects unknown RC1 locks or existing
conflicting overrides.
`check.sh` preserves compiled and forced direct exact trust checks.

See docs/lean-435-final-qualification.md for the historical comparison.
Unknown compiler identities still fail closed.
