# Talos proof workspace

Run `make talos-setup` from the repository root, then `make talos-check`.
The [setup script](setup.sh) checks the upstream Talos revision, the
[Lean toolchain](lean-toolchain) and the [dependency lock](lake-manifest.json).
It mirrors FIR proof sources into the worktree's `.deps/talos-434/project`.
The directory suffixes are historical. The toolchain file selects Lean.

The [check script](check.sh) runs the setup tests and trusted-assumption
checks, builds the Talos proofs and runs the compiled trust audit.
Shared identity checks, source mirroring and the authenticated Float
normalization live in [talos-434](../talos-434/). Keep each worktree's
scratch checkout and build state private.
