---
id: FIR-BUG-contract-report-before-wrong-shape
status: candidate
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 875c507887bc14bd1601996a53e1f98a60a54d46
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-30
reproduction: bugs/repro/ReportBeforeWrongShape.lean
regression: none
---

# Summary

`Accepted` permits a run to fail at any `ShapeGuard`. After a visible panic
report, `Behavior.MatchesWrongPrefix` requires the binary to keep that report
through whatever it does next. The binary does not check shapes, so a wrong
projection can yield a pointer into the report, and a later write through it
changes the report.

`tableCorrect` is not affected: it excludes programs that reach `panicCore`,
and the other calls in its scope are private. The statement matters for the
extension to reached reports.

## Minimal reproduction

The entry reports `bbbbbbbb`, projects object field 1 of a constructor with one
object field and one word field, and increments the result. With field 0 in
place of field 1, the same program terminates and the report is intact.

## Exact commands

```sh
lake env lean bugs/repro/ReportBeforeWrongShape.lean
node bugs/repro/report-before-wrong-shape.mjs
```

## Expected semantics

The source goes wrong after one public event, the report `bbbbbbbb`. By
`MatchesWrongPrefix` the binary has to show that report first.

## Actual behavior

The control terminates and leaves the report `bbbbbbbb`. The faulty program
returns normally and leaves the report `bbbbcbbb`.

## Proof or differential evidence

`checkTier1Wide` and `unrefined` accept both programs. The specification
stops the faulty one with `goesWrong`. Node runs both binaries from
`compileBinaryArtifact` and reads the report at its descriptor.

## Semantic impact

`ReachesUnreachable` does not follow from `PublicFault` and `HostFault`: the
hosted run stops here at a failed import and not at an `unreachable`
instruction. The final statement cannot cover reached reports for every
accepted program as long as it promises the prefix at each shape guard.

## Classification and triage

Owner: the contract. Lean does not produce this program, because a value
contradicts its type. The compiler relies on Lean's typing by design.

## Workaround

None needed for `tableCorrect`.

## Upstream tracking

Not applicable.

## Resolution and regression

Open. Proposal, subject to the maintainer's approval: earlier reports are
promised when the source stops at `unreach`. A run that stops at another shape
guard carries no promise. The reproduction then stays as a control for the
boundary.
