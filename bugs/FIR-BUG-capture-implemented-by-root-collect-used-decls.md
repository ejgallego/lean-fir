---
id: FIR-BUG-capture-implemented-by-root-collect-used-decls
status: fixed
classification: validation-harness
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: impure
pass: capture
discovered-by: spec-checker
first-seen: 2026-12-23
reproduction: Fir/LeanIR/Spec/Tests/Machine.lean
regression: Fir/LeanIR/Spec/Tests/Machine.lean
---

# Summary

`Fir.Compiler.Lcnf.compileEntry` passed un-substituted `@[implemented_by]`
dependency names straight into `LCNF.collectUsedDecls` after `LCNF.main`
installs the implementation symbol instead, triggering an upstream
`EmitUtil:42` panic while still returning exit status 0.

## Minimal reproduction

Capture the `cached-shared-string-dag-effect` corpus entry from
`Fir/Validation/Corpus.lean` (which passes `Source.record` in `dependencies`,
where `Source.record` carries `@[implemented_by NativeEffects.recordImpl]`) via
`Fir.Compiler.Lcnf.compileEntry`.

## Exact commands

```sh
lake env lean Fir/LeanIR/Spec/Tests/Machine.lean
```

## Expected semantics

`Fir.Compiler.Lcnf.compileEntry` (`Fir/Compiler/LCNF.lean:100-114`) should
resolve `@[implemented_by]` roots before calling `LCNF.collectUsedDecls`, so
every root requested by the caller is present in `localDecls` / `externalSigs`
without panicking inside `EmitUtil`.

## Actual behavior

`LCNF.main roots` compiles `NativeEffects.recordImpl` in place of
`Source.record`, and `LCNF.collectUsedDecls roots` then looks up the original
`Source.record` root, emitting `EmitUtil:42` panic diagnostics while returning
a zero exit status with the missing implementation root.

## Proof or differential evidence

Discovered during the Track A Milestone A1 439-entry corpus audit (`d9dff1987`),
where 438 of 439 captures succeeded cleanly and only `Source.record` panicked
in `LCNF.collectUsedDecls` (`Fir/Compiler/LCNF.lean:102-105`).

## Semantic impact

Captured programs listing an `@[implemented_by]` root can silently drop the
compiled implementation symbol while reporting a zero exit status, breaking
closed-module checks on `cached-shared-string-dag-effect`.

## Classification and triage

Confirmed FIR capture-layer bug in `Fir/Compiler/LCNF.lean:100-114` (root
ownership). Does not affect Lean's C code generator.

## Workaround

The former audit substituted `NativeEffects.recordImpl` for `Source.record`.
The audit now passes the original dependency list to production capture.

## Upstream tracking

none

## Resolution and regression

Fixed in `26f8cadb8`. Lean still compiles the original roots. Collection and
`Artifact.entry` use the implementation symbols installed by the compiler.
`auditImplementedBy` in `Fir/LeanIR/Spec/Tests/Machine.lean` checks a direct entry,
an otherwise unreferenced dependency and a repeated request for the alias
and the implementation together. Each capture contains the implementation
exactly once. The 443-entry audit passes on both widths without a panic.
