# `#print axioms` misses an axiom of an imported structure

Seen in Lean 4.37.1. No dependencies.

Lean already knows this bug: it is
[issue 15226](https://github.com/leanprover/lean4/issues/15226), fixed by pull request 17141.
We ran this example on 4.38.0-rc1, 4.38.0-rc2 and nightly-2026-12-27, and all three report
`bad` everywhere. There is nothing to report upstream.

```sh
lean -o Defs.olean Defs.lean
LEAN_PATH=. lean Use.lean
```

`Claim` and `Evidence` in `Defs.lean` differ only in their names, and both mention the axiom
`bad` in the type of a field. In `Defs.lean`, `#print axioms` reports `bad` for both. In
`Use.lean`, which imports that file, it reports `bad` for `Claim` and

```
'Evidence' does not depend on any axioms
'evidence_self' does not depend on any axioms
```

Expected: `bad` for all of them. Files that start with `module` behave in the same way.

## Likely cause (from reading `Lean/Util/CollectAxioms.lean`)

When a file is compiled, `exportedAxiomsExt` stores the axioms of each declaration. All
declarations share one cache. `collect` first puts an empty list in the cache for the
declaration that it visits, to stop on cycles.

A structure and its constructor form such a cycle. If the constructor is visited first:

1. `Evidence.mk` gets the temporary empty list.
2. Its type leads to `Evidence`, which leads back to `Evidence.mk` and reads that empty list.
3. `Evidence` is stored with no axioms, and this wrong result stays in the cache.
4. `Evidence.mk` itself then gets the right list.

The order depends on the names, so only some structures are affected.

## Effect

Declarations that use the constructor are still reported correctly, because the constructor
has the right list. Declarations that only mention the structure can be reported wrongly.

FIR's checks use `scripts/axiom_walk.lean`, which does not read the stored lists.
