---
id: FIR-BUG-wasm-none-named-replay-import
status: fixed
classification: validation-harness
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: differential-test
first-seen: 2026-12-18
reproduction: Fir/LeanIR/ExternalReplay.lean
regression: Fir/LeanIR/ExternalReplay.lean
---

# Summary

The named call replay selected a different capture descriptor.

## Minimal reproduction

The last padded program in [PapSource](https://github.com/ejgallego/lean-fir/blob/dcd05d809/blueprint/Tests/PapSource.lean)
boxes a UInt64 and captures the pointer after an erased argument. The
indirect call also generates a partial-application arm for the same target.

## Exact commands

After Talos setup, run in the Blueprint package with the FIR cache environment.

```sh
lake build FirBlueprint.Targets.PapCompiledPrefix
lake env lean Tests/PapSource.lean
```

## Expected semantics

The independent host replay must use the import called by main.

## Actual behavior

At FIR 61c5b30f2 the replay selected the first import matching project,
arity three and two fixed arguments. The earlier dispatcher arm uses
the formal row (erased, object). Main captures (erased, tobject).

## Proof or differential evidence

For the padded program, indexing the actual caller gave call 11 in
ordinary lowering and 5 with filtering, both with the tobject descriptor.
Comparing the first matching descriptor with compilePartialArguments
failed in the test even though the callback returned the correct pointer.

## Semantic impact

The old replay could validate the result and closure identity while
exercising the wrong capture layout. No compiler misexecution was observed.

## Classification and triage

Both imports have legitimate callers. The test discarded the distinguishing
field kinds when looking up an import.

## Workaround

None.

## Upstream tracking

None.

## Resolution and regression

Fixed in 4e3c782ae. The test now extracts the numeric call, checks its
import against both argument compilers and checks the replayed header
descriptor. Both ownership cases run in ordinary and filtered modules.

The files linked at `dcd05d809` were removed from the tree. The links show them at
the last archived commit that had them.
