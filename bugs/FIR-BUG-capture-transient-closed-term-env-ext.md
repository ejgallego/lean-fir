---
id: FIR-BUG-capture-transient-closed-term-env-ext
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 6be762c4573d467cf3159beda61a8e74cc269a36
phase: impure
pass: capture
discovered-by: spec-checker
first-seen: 2026-12-31
reproduction: Fir/Validation/SpecCorpus.lean
regression: Fir/Validation/SpecCorpus.lean
---

# Summary

FIR's source-capture wrappers (`Fir/Wasm/Emit/Source.lean` `compileEntryFinalCapturedInternalized`,
`compileEntryInternalized`, `compileEntrySeparatelyInternalized`) execute `LCNF.main` inside
`withoutModifyingEnv` and return only `Fir.Compiler.Lcnf.Artifact`. In Lean 4.37.1, both
`Lean.closedTermCacheExt` (`Lean/Compiler/ClosedTermCache.lean:22-38`) and
`Lean.Compiler.LCNF.simpleGroundDeclExt` (`Lean/Compiler/LCNF/SimpleGroundExpr.lean:90, 129-130`)
are non-persistent `EnvExtension`s populated only in memory during `LCNF.main` and never stored in
`.olean` files. When `Fir.Validation.SpecLcnf.moduleOf` later inspected the unwound outer
environment, both `isClosedTermName` and `LCNF.isSimpleGroundDecl` returned `false`, misclassifying
extracted `_closed_` and simple-ground constants as eager (`initOrder` non-empty).

## Minimal reproduction

Capture `Fir.Wasm.Emit.SourceFixture.prettyFormatTraceRaw` via
`Fir.Wasm.Emit.PrettyFormat.compileSource` (or `closedTermRegressionHelper` inside
`withoutModifyingEnv` on a cleared outer environment) and classify it with
`Fir.Validation.SpecLcnf.moduleOf env art.program`.

## Exact commands

```sh
lake build Fir.Validation.SpecCorpus
```

## Expected semantics

Extracted `_closed_` terms have `initClass := .closedLazy, eager := false`, and simple-ground
constants have `initClass := .simpleGround`, so neither appears in `Spec.Module.initOrder`. For
`prettyFormatTraceRaw`, `m.initOrder` is empty (`[]`), matching Lean's `EmitC` classification.

## Actual behavior

Because `withoutModifyingEnv` discarded both transient `EnvExtension`s before returning the
artifact, `SpecLcnf.moduleOf` saw `isClosedTermName = false` and `LCNF.isSimpleGroundDecl = false`
on the outer environment. In `prettyFormatTraceRaw`, 10 `_closed_` helpers plus the simple-ground
`prettyFormatTraceRawMonad` constant were marked eager and added to `initOrder`, causing draft
`AcceptedAB` (`m.initOrder = []`) to reject `prettyM`.

## Proof or differential evidence

Observed directly in the Delta A+B sweep on `prettyFormatTraceRaw` and verified by reading Lean
4.37.1's `ClosedTermCache.lean` and `SimpleGroundExpr.lean`. Before the fix, `moduleOf` produced
non-empty `initOrder` (`[Int.toNat._closed_0, ...spaceUptoLine._closed_0, ..._closed_1]` locally,
and 11 eager constants in an imported environment); with `moduleOfArtifact`, `prettyFormatTraceRaw`
captures `closedTermNames = 20`, `simpleGroundNames = 18`, `initOrder = []`, `checkModule = true`,
and `Unrefined.unrefined = true`.

## Semantic impact

False rejection of pure Lean programs (such as `prettyM:trace`) under `AcceptedAB` and inaccurate
`Spec.Module` initialization metadata after `withoutModifyingEnv` capture.

## Classification and triage

`compiler` (capture boundary). Metadata owned by the transient post-`LCNF.main` environment must be
snapshotted at the capture boundary before `withoutModifyingEnv` unwinds.

## Workaround

None needed after fix.

## Upstream tracking

None; Lean's `EmitC` queries both transient extensions within the same compiler session.

## Resolution and regression

Fixed by snapshotting `closedTermNames` and `simpleGroundNames` onto `Fir.Compiler.Lcnf.Artifact`
inside `Fir.Compiler.Lcnf.compileEntry`, `Fir.Wasm.Emit.Source` (`compileEntryFinalCaptured`,
`artifactFromCapturedModule`, `pruneUnreachableDeclarations`, `mergeSeparatelyCompiledArtifacts`),
and `Fir.Wasm.Emit.ModuleSource` (`CapturedModule.artifact`), and wiring
`Fir.Validation.SpecLcnf.moduleOfArtifact` / `execute` to consume them. Covered by the regression
test in `Fir/Validation/SpecCorpus.lean` (including negative control on unwound env).
