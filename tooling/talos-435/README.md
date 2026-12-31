# Talos proof workspace

Run `make talos-setup` from the repository root, then `make talos-check`.
The [setup script](setup.sh) checks the upstream Talos revision, the
[Lean toolchain](lean-toolchain) and the [dependency lock](lake-manifest.json).
It then applies [our carried patch](talos-modules.patch), which converts the
24 Talos files FirTalos needs to Lean modules, without changing a statement.
The patch contains Talos code and is under Talos's license, the AGPL version 3,
not FIR's Apache license. See [the notice](talos-modules.NOTICE).
Setup accepts the pinned source or an earlier version of the patch, and
refuses any other local change. It moves a checkout of the previous Talos
revision to the current one under the same rule.
To set up an older FIR commit in the same worktree, first run
`git checkout -- . && git checkout --detach <older Talos revision>` in
`.deps/talos-434/talos`, and remove `interpreter/.lake/fir-437-lakefile.toml` there.

The script mirrors FIR proof sources into the worktree's `.deps/talos-434/project`.
The directory suffixes are historical. The toolchain file selects Lean.

The [check script](check.sh) runs the setup tests and trusted-assumption
checks, builds the Talos proofs and runs the compiled trust audit.
Shared identity checks, source mirroring and the authenticated Float
normalization live in [talos-434](../talos-434/). Keep each worktree's
scratch checkout and build state private.
