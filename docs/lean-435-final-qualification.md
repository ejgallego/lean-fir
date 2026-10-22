# Final Lean 4.35 qualification — 2026-10-22

Migration recommendation: **not ready**. The isolated final-release experiment
executes the complete native/LCNF/V8 corpus consistently and passes matching
C/Wasm and artifact/browser gates, but strict coverage, full Talos compilation,
compiled trust, and Blueprint bootstrap remain blocked. Main, live packages,
and preview 8138 were not changed; this is not a landing candidate.

## Identity and boundary

- Accepted base and semantic contract base: `96ee1d04e8da51bff7f76a76a95150505df2e526`.
- Lane: `tooling/lean-4.35-final`, isolated `.worktrees/lean-4.35-qualification`.
- Compiler: final `leanprover/lean4:v4.35.0`, commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (not rc4).
- Installed and exact source/stage0 runtime `lean.h` SHA-256:
  `eb951e1171d39b828e7ad60aed0b90759598b678bfe58cf85c65a1559c021bf9`.
- Pristine Talos `80644390de3ad4db3055445259a034413ae41577` is retained;
  experimental root dependency overrides mathlib to final 4.35 tag commit
  `56a005855ea17e0b0958f73ec801ae140b0a1679`. This is not upstream Talos support.
- Blueprint retains VersoBlueprint `19451b009e306e7436b82f4d9093c4d15f8cdfd8`
  and Verso `52c8c9557bcb5cc8c0edc0ee37e74311a3d53ee9` pins; only its
  child toolchain/mathlib dependency experiment changes. Exact pins are in its manifest.
- No FIR proof bodies, trust expectations, shared semantic definitions, production
  emitter/interpreter code or Blueprint prose were changed. Corpus edits register
  the measured exact final compiler identity and retain negative identity checks;
  all strict shape assertions remain unchanged.

## Validation matrix

These are local qualification results for the implementation/configuration in this
checkpoint. Documentation successors do not make previously failed gates green.
Successful quiet-run logs are normally removed; failures remain in local ignored state.

| Family | Result | Evidence / interpretation |
| --- | --- | --- |
| Base library, examples, scalar surface, pass-order guards | PASS | Fresh final `lake build Fir`, `make examples`, scalar Node/V8 execution and exact pass-order checks |
| Private capture bridge and ordinary/terminal capture | PASS | Source API builds; measured `uint8ArrayGet` external is `Array.get!Internal`; ordinary 2 declarations, terminal 3, emitted module 265 bytes |
| Complete native/LCNF/V8 corpus | FAIL coverage, PASS observations | 721 cases, 2163/2163 comparisons equal; 20 strict coverage findings in five cases |
| `make check` | FAIL | Stops at the preceding coverage gate; no shape reductions or bypass |
| Direct LCNF differential and receipts | PASS | 9/9 comparisons and receipt checks |
| Compiler-source trust and identity controls | PASS | Final profile authenticated; profile tests 5, audit routing tests 11; source trust scan passes |
| Matching C runtime and full C/Wasm | PASS | Final-only no-libuv patch; runtime/Init/Std archives built; complete primary/WASI suite passes, including exact patch/replay/corruption controls |
| Complete Talos artifact including browser | PASS | Complete artifact script, determinism/oracles/concrete browser and resident helpers/Fetch Worker pass; browser corpus 721 cases, 658 concrete and 63 existing ByteArray-blocked |
| Full Talos/mathlib proof package | FAIL | `Wasm.SmallStep.Step.load16SI64Trap` exceeds constructor tag bound |
| Normal compiled and forced direct trust audit | FAIL | Both reject `RuntimeStepTransports.trans`: additional `Classical.choice`; all 332 endpoints measured separately below |
| Retained initializer | PASS | Immutable accepted lean-zip/common source recipe passes after disk space became available |
| Blueprint `lake exe vbp build` | FAIL bootstrap | Pinned `VersoUtil.BinFiles.Z85.lean:65:12`, implicit `h`/`grind` failure |
| Blueprint discovery/check/generated-site | BLOCKED | Helper bootstrap fails before these can run; no generated-site qualification claimed |
| Blueprint source/site Python unit tests | PASS | 8 source-link and 5 site tests; distinct from generated-site validation |
| Lean Beam | UNAVAILABLE for target | Installed Beam lacks final 4.35 member; batch probes used, no global reinstall |

## Five strict coverage blockers

`generic-discard-boxed-uint64-max`, `generic-discard-boxed-uint64-small`,
`generic-discard-boxed-usize-max`, and `generic-discard-boxed-usize-small` expect
`box, fap, lit, return, dec, return` but execute only `return`. Required static
box/dec shapes and count lower bounds also fail.

`mixed-closure-capture-zero` expects
`box, box, box, box, pap, fap, lit, return, dec, return`, but executes
`fap, fap, lit, return, return, inc, return`; its required static/executed shapes
also fail. Each case contributes four findings. No observation differs.
Purpose-preserving fixture redesign or a separate coverage-policy decision is
needed before migration; exact-version allowlisting was not used to hide them.
Local failure: `.deps/tool-logs/validate_v8_.Ir2wbz.log`.

## Wasm.SmallStep constructor-tag rejection

Talos's `Interpreter/Wasm/SmallStep.lean:3255` defines
`Step : Config α → StepKind → Config α → Prop`, with 285 constructors.
`load16SI64Trap` (source line 5708) is zero-based constructor 244. Final Lean's
`LeanMaxCtorTag` is 243; the new `CtorInfo.checkValid` check rejects this constructor
while admitting the inductive, so the error points at the declaration header.

An independent 300-constructor proposition with a `Nat` argument per constructor
fails at `c244` under final 4.35 and compiles under 4.34.1. A 300-constructor nullary
proposition compiles under 4.35. Recreate the field-bearing input under local scratch:

```sh
mkdir -p .deps/measurement
python3 - <<'PYGEN'
from pathlib import Path
p = Path('.deps/measurement/LargeField435.lean')
p.write_text('inductive LargeField435 : Prop where\n' + ''.join(
    f'  | c{i} (n : Nat) : LargeField435\n' for i in range(300)))
PYGEN
lean +leanprover/lean4:v4.35.0 .deps/measurement/LargeField435.lean
lean +leanprover/lean4:v4.34.1 .deps/measurement/LargeField435.lean
```

The relation specifies execution; proof terms are erased. Applying a runtime
constructor representation restriction here therefore merits upstream Lean
review. This is a reproduced admission regression, not evidence of incorrect
Wasm execution, a disproved theorem, or an established root-cause fix. Restructuring
Talos's relation would affect its proof API and requires owner review. Neither
compiler semantics nor the Talos relation has been patched.

Local failure: `.deps/tool-logs/talos_check_.levRbN.log`.

## Complete trust delta

Normal compiled and forced direct audits preserve exact expected-set equality
and both fail. Independent measurement covers all **332** existing endpoints:
**34 add exactly `Classical.choice`, 298 match; no axioms are removed**.
Every changed endpoint expected `[propext, Quot.sound]` and measured
`[propext, Classical.choice, Quot.sound]`.
The complete machine-readable inventory is
[lean-435-final-trust-changes.json](lean-435-final-trust-changes.json).
This is measurement, not approval or a replacement trust inventory. The dependency
responsible for the added choice has not been causally isolated; proof owners must
trace it before deciding whether to change proofs or accept a trust-policy delta.

Changed endpoints (common prefix `FirTalos.Concrete.` omitted):

- `RuntimeStepTransports.trans`
- `ConcreteExternalCallEvidence.transports`
- `ConcreteStructuredResourceScope.afterBody_withoutReuseFacts`
- `arrayDescriptor_of_mapped`
- `ConcreteReuseCapacityCacheFrame.restoreCaller_of_retainedTransport`
- `ReuseCapacityEntryRelativeFrame.restoreDirectCaller`
- `WitnessTransport.savedStateRelated`
- `ReuseCapacityCodeEntryTransports.savedStateRelated`
- `ReuseCapacityStateRelated.retainedToken_beforeNext`
- `ReuseCapacityFactsRel.retainedToken_beforeNext_of_witness`
- `ReuseCapacityStateRelated.freshRegionClosed`
- `HeapRegionClosed.of_liveHeapRel`
- `ReuseTokenPublicationDisjoint.of_freshRegion`
- `ReuseTokenPublicationDisjoint.of_freshRegion_of_witness`
- `RetainedCallerTransport.refl`
- `RetainedCallerTransport.ofOrdinary`
- `RetainedCallerTransport.trans`
- `RetainedCodeEntryTransports.ofLegacy`
- `RetainedCodeEntryTransports.refl`
- `RetainedCodeEntryTransports.trans`
- `RetainedCodeEntryTransports.step`
- `RetainedEntryRelativeFrame.ofLegacy`
- `RetainedCodeEntryTransports.afterLegacyFrame`
- `RetainedCodeEntryTransports.savedStateRelated`
- `RetainedCacheEntryFrame.restoreCaller`
- `ConcreteStructuredResourceScope.restoreCaller`
- `ConcreteStructuredResourceScope.afterCachePublication`
- `ConcreteStructuredFreshYieldCore.of_body`
- `ResidentBoundaryTests.not_stateRelated_after_event_of_host_preserved`
- `ConcreteExportTerminatesWith.postconditions_overlap`
- `ConcreteExportTerminatesWith.not_trapsWith`
- `RefinedReturnPost.uint64_values`
- `ConcreteExportTerminatesWith.uint64_result_unique`
- `ConcreteStructuredYieldFocus.refinedReturnPost`

## Final-specific C runtime repair

The exact final no-libuv `stage0/src/runtime/uv/system.cpp` definition of
`lean_uv_os_get_group()` omitted the `uint64_t gid` argument declared in its header
and enabled-libuv definition. The root-authorized compatibility patch adds only
that argument and `(void)gid`; the unsupported-operation assertion remains intact.
`Loop.alive` is already correct in final and is untouched. The old 4.33/4.34
patch path remains separate.

Patch SHA-256: `cbbeacc388d8cf36b4e74302f588e1f837649c66babbe8b86fb641514756c1b7`.
Complete canonical source-diff SHA-256:
`e899a8702d9356c19194d637569c47c1ba1f6e5c85f0a6660a846301dd9b0fc6`.
Admission verifies exact revision, installed/source header hashes, exact complete
diff, and absence of untracked source. Pristine application, idempotent replay,
wrong revision/header/patch, changed signature, extra tracked edits and untracked
source rejection controls pass, wired into the complete C/Wasm check.

Runtime receipt archive SHA-256 values:

| Archive | SHA-256 |
| --- | --- |
| libleanrt.a | `5c365fedcb01844a1094fcc62b1dd1615b168d721177ec96bd336f0f18af9b5d` |
| libInit.a | `7836a2f979919fdca7d6d5a0c5a167dc2e9dc16f586d57a704ac57af99f90e18` |
| libStd.a | `36be09f33363ac7ceab5e13d639c0aac3c3c0dfcbd9e48e8acd80e50dba31ad3` |
| libuv.a | `76e6290d6db9ac17f619eb86e807e71ab856e1fffc6d58c29c4dcbca8793b9f2` |

The complete C/Wasm gate including newly wired controls passes (`final435-c-wasm-patch-packaging`).
The binary-patch envelope has an explicit end comment to avoid a trailing-blank
whitespace finding; its hash and the unchanged canonical source-diff hash are
authenticated independently. The complete C/Wasm suite and corruption controls
were rerun after this packaging change. Artifact/browser evidence uses the same
canonical runtime source diff; its unchanged runtime was not rebuilt for prose.
See [the bug card](../bugs/FIR-BUG-wasm-none-final435-no-libuv-group-signature.md).
No upstream issue or patch was published.

## Dependency and environment boundaries

Audited AlphaEqv, SimpCase, ElimDead and Passes source files are byte-identical
between 4.34.1 and final 4.35. Basic adds `Lean.Runtime` and `CtorInfo.checkValid`.
The experimental compiler-source profile authenticates these exact source bytes.
Talos/mathlib and Blueprint manifests are isolated to this child; their final
version overrides do not establish supported upstream compatibility.

Blueprint's pinned Verso `VersoUtil.BinFiles.Z85.lean:65:12` fails to synthesize
implicit `h` for `alphabetChar d4`; `grind` cannot discharge the generated bound.
No source proof repair was attempted. Failure log:
`blueprint/.deps/tool-logs/final435_blueprint_.t7xuqF.log`.

The first retained-initializer attempt exhausted disk in mathlib cache preparation
(`.deps/tool-logs/retained_initializer_check_.RnTHUV.log`). Once space became
available, the unchanged command with immutable accepted lean-zip/common source
revisions passed. The initial resource failure is not a semantic failure.

Artifact Chrome initially exceeded Unix socket pathname limits using the long
worktree TMPDIR. A local ignored browser launcher sets only Chrome's TMPDIR to
`.deps/t` in this same worktree. The complete artifact gate then passed; no gate
assertion or browser behavior was changed.

## Remaining work and recommendation

Keep accepted main on 4.34.1. Resolve the five strict coverage fixtures, obtain
Lean/Talos review of the erased-Prop constructor admission check, trace the 34
choice additions without weakening exact trust equality, repair/update the
pinned Verso dependency through its owner, and retain the now-passing retained-initializer check in the eventual migration gates.
These are separate owner decisions; this evidence checkpoint does not authorize
main pin changes, live package updates, preview replacement, landing or push.
