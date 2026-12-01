# Lean 4.37 RC1 exact trust inventory

The maintainer approved exactly the 55 measured changes at
`d6fad161f05b112c4f77877fd24f1e35f2d2b470` on Lean
`0b77e12952ad39077d80d8bd6b66d601f225c321`. The 332 production
endpoints retain strict exact-set equality. The changes are 37
`Classical.choice` additions, verified `native_decide` name substitutions
at 16 endpoints, and two `Quot.sound` removals. The diagnostic enumerated
the compiled and forced-direct sets for every endpoint; the 14 distinct
generated symbol pairs match in producer, tactic site, full closed axiom
type and endpoint uses. No placeholder or wildcard is accepted.

Worktree-local evidence: `.deps/qualification/cp2/d6fad161f/TRUST-REVIEW.md`
and `trust-reviewed-delta.json` in the same directory. The latter SHA-256
is `71a9403e9d4c3fdf6d726b8c91f67a8632e99ce471003654c184b9f7959452ac`.

## Separate paper observation

At FIR paper `3246128ea2d17c164fda1108f463eb1b2a0ae651` on the same proof
base, 13 of 14 historical printed inventories match. The lone difference,
`FirBlueprint.Targets.binaryImportReturnInstructions`, adds
`Classical.choice` to `{propext, Quot.sound}`. This is not a production
inventory row or a waiver. The saved scoped comparison does not establish
historical kernel-type equality or the canonical identity of historical
private axiom names; it does not trace the consumer's choice dependency.
See the local coordination evidence `.deps/coord/20261201-cp3-blueprint-review.md`.
