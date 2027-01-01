---
id: FIR-BUG-wasm-none-panic-alias-primitive-collision
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 51a1c6d29a385a8f3d71533c8b9b276963ff3553
phase: wasm
pass: none
discovered-by: proof
first-seen: 2027-01-01
reproduction: Fir/Wasm/Emit/ResidentPanicReport.lean
regression: Fir/Wasm/Emit/ResidentPanicReport.lean
---

# Summary

`ResidentPanicReport.installPanic` only recognized external imports whose Lean
declaration name was literally `` `panicCore ``, ignoring
`import_.externalTypes?.isPanicCore` (which `Fir.Wasm.externalImport` sets from
`Spec.isPanicCore d.name attr`, including any extern carrying C attribute
`"lean_panic_fn_borrowed"`). When an `Accepted` and `Supported` program declared
a `lean_panic_fn_borrowed` extern under the Lean name of a resident primitive
such as `Array.push`, `installPanic` skipped it and `ResidentLinker` replaced it
by the ordinary silent primitive, dropping the required panic report and
falsifying `CompilerV2Goal`.

## Minimal reproduction

Proved unconditionally by `fir/astra_codex` in `FirTalos.Linking.Joint.PanicAlias`
(`PanicAlias.goal_false : ¬ CompilerV2Goal binaryModel callPrimitives`,
standard axioms only over 1,378 declarations):

1. Declare `Array.push` with params `#[.erased, (.object, borrow := true), (.tobject, borrow := false)]`,
   return type `.object`, and C extern attribute `lean_panic_fn_borrowed`
   (`Spec.isPanicCore `Array.push attr = true`), marked `publicIO := true`.
2. Call `Array.push ◾ arr "notice"` from `Demo.main` and return the result.
3. Compare `compileBinaryArtifact` for the alias (`report = true`) against the
   ordinary `Array.push` (`report = false`): both compiled to identical 2,476-byte
   Wasm binaries that silently executed `fir_ext_Array_push` instead of reporting
   `"notice"`.

## Exact commands

```sh
lake build Fir.Wasm.Emit.ResidentPanicReport
lake build Fir
```

## Expected semantics

`Spec.step` (`Fir/LeanIR/Spec/Step.lean:456`) checks `Spec.isPanicCore req.name req.attr`
first, before consulting any primitive oracle, and `Spec.RC.checkReport` accepts
any `isPanicCore` extern with signature `(.erased, t, u) → t` for object-family
words `t, u ∈ {.object, .tobject, .tagged}`. The binary compiler must therefore
route every `isPanicCore` import to the panic-report helper before any resident
primitive installer matches by Lean declaration name, preserving `Covers` for
all `Accepted ∧ Supported` programs (including unreachable ill-typed aliases).

## Actual behavior

Before the fix, `ResidentPanicReport.installPanic` searched only for
`imp.declaration? == some `panicCore` with fixed signature
`(.erased, .tobject, .object) → .tobject`. Any `lean_panic_fn_borrowed` alias
named after a resident primitive (such as `Array.push`) survived into
`ResidentLinker.linkModule`, where the primitive installer replaced it by the
ordinary silent primitive (`fir_ext_Array_push`).

## Proof or differential evidence

- Kernel counterexample: `FirTalos.Linking.Joint.PanicAlias.goal_false : ¬ CompilerV2Goal binaryModel callPrimitives`
  (proved unconditionally by `fir/astra_codex`, standard axioms only).
- Shared invariant after fix: `ResidentPanicReport.installFunctions_nonPanic_imports`
  proves that every import surviving `installFunctions` into `ResidentLinker`
  has `isPanicImport imp = false` (hence `isPanicCore = false`), so no resident
  primitive installer can replace a panic-core alias.

## Semantic impact

Unsoundness (`¬ CompilerV2Goal`): a supported `lean_panic_fn_borrowed` alias
silently executed an unrelated resident primitive and dropped its panic report
and ownership semantics.

## Classification and triage

Wasm linker/panic-report dispatch bug in `Fir/Wasm/Emit/ResidentPanicReport.lean`
(`installPanic`).

## Workaround

none

## Upstream tracking

none

## Resolution and regression

Fixed at the single shared pre-linking boundary `ResidentPanicReport.installPanic`
(`Fir/Wasm/Emit/ResidentPanicReport.lean`):

- Added `isPanicImport` (matching `` `panicCore `` OR `externalTypes?.isPanicCore`)
  and `panicSignature?` / `panicFunctionFor` (supporting all object-family word
  signatures `(.erased, defaultKind, messageKind) → defaultKind`).
- Replaced every `isPanicImport` before `ResidentLinker.linkModule` runs
  (using `panicFunction` for `` `panicCore ``, `panicFunctionFor` for valid
  aliases such as `Array.push` with `(.erased, .object, .tobject) → .object`,
  and a fail-closed trapping stub `panicStubFor` for unreachable/ill-typed
  non-`panicCore` aliases so `Covers` is preserved).
- Proved `installFunctions_nonPanic_imports`: every import reaching any
  resident primitive installer has `isPanicImport = false`.
- Regressed with `#guard` tests in `Fir/Wasm/Emit/ResidentPanicReport.lean`
  (covering both Astra's `Array.push` panic alias vs ordinary `Array.push` and
  an unreachable ill-typed `Nat.add` panic alias) plus a V8 runtime check.
