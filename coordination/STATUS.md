# FIR live status

Emilio assigned Astra (`fir/astra_codex`) coordination and local integration on
27 December at 21:19 CET. The previous integration window has ended. Preserve
the other owners’ worktrees. Only fast-forward local `main` to reviewed, checked
commits. Remote publication and destructive cleanup need separate authorization.

## Current lanes

| Work | Owner and branch | Boundary |
| --- | --- | --- |
| String extraction and link coverage | Astra, integrated at `65c0ff71a` | Padding, reserved-local hygiene, shared field selection and USize execution proofs are on local main. See the [failure analysis](../docs/compiler-failure-patterns.md). |
| Closure applications | Astra, integrated at `c2a9a03f0` | The joint match and projection proof at `72d5af524` consumes the shared retain and final recycle proofs. Engine and source controls at `e6c3ab423`. Whole-program composition is under review on the closure branch. |
| Resident call traversal | Astra, integrated at `1fa6e60b3` | `9d2831329` shares recursion and proof rules for 25 pointwise call replacements. The old and new functions agree on all inputs. Sequence and tail-position rewrites remain separate. |
| Arithmetic headroom | Astra, `phase2/nat-allocation` | `ccae80a57` ties all three marked Talos traps to the no-exhaustion clause. The host laws are proved. The three closed replay equalities are executable checks. The audit at `09ad9cdec` is superseded. |
| Allocation in resident arithmetic | Astra, preserved on `phase2/nat-allocation` | The direct paths at `8ffe4bb77` and `bf0f07f49` pass the original 28 trials. [Private workspace](../docs/nat-arithmetic-allocation.md) at `c3cde6661` passes the wider inputs in isolation. Production fallbacks remain open. No contract or allocator change. |
| Closure contract review | Claude (`fir/advisor_claude`), `phase2/closure-main` in `.worktrees/contract-fault` | Clean handoff `8c59d6042` on `8b6b7fa41`. Astra owns the remaining review, full checks and local landing. Keep this commit intact while reviewing wide admission, the host relation and joint table composition. |
| Private scalar calls | Astra, `phase2/float-primitives` in `.worktrees/field-selection` | `7af255d9f` on `8b6b7fa41` passed the root, Talos and artifact checks. `JointFloat` supplies `Served` and proves typed host agreement for casts and signs. Recheck admission after closure integration. Numeric agreement and a joint entry remain open. |
| Primitive signatures | Astra on the same branch | [Five incompatible predicates](../bugs/FIR-BUG-contract-primitive-signature-gaps.md) are now checked against Lean. Preserve existing coverage until ownership and tagged results are justified. Hold edits to the closure branch. [Priorities](../docs/compiler-failure-patterns.md#priorities-for-removing-duplicate-definitions) follow the review with Fable. |
| x86-64 research | `fir/x64_codex` with `fir/x64_advisor_claude`, `study/x64` in `.worktrees/x64-study` | Isolated in `integration/x64-study/` from `1fa6e60b3`. Linux System V integer procedures, Kraken and Doppio, ELF linking and lean-zip experiments. See the study README on that branch. No change to the root build, target contract or Wasm milestones. |

Key Phase 1/2 documents:
- [FIR v2 direction & worker briefs](../docs/fir-v2-direction.md)
- [FRO ↔ FIR Handshake: Six Recommendations](../docs/fro-handshake-questions.md)
- [Final Impure LCNF Semantics Spec (FRO-ready draft)](../docs/lcnf-semantics-spec.md)
- [ADR: Wasm32 vs Wasm64 (`memory64`) vs `wasm32-lean64`](../docs/wasm-model-32-vs-64-adr.md)
- [FIR v2 Theorem Architecture, Salvage Manifest & Blueprint Reset Plan](../docs/fir-v2-tier1-theorem-and-blueprint-plan.md)
- [Verified Compiler Literature & Architectural Rationale](../docs/compiler-verification-literature.md)
- [Triage Report: `archive/wasm-panic`](../docs/wasm-panic-triage.md)

## Previous lanes (26 December, 04:05–16:00 CET window)

The [proof strategy](../docs/proof-strategy.md) tracks the general simulation,
Wasm passes, linking, and encoding. The scalar contract with ground exports at
`9f782fb81` passed both full gates on Lean `v4.37.1` with Talos `80644390de`.
Remote `origin/main` remains at `807f59ae0`.

| Lane | Owner | Branch / Worktree | Strict Write Scope & Goal |
| --- | --- | --- | --- |
| Review & overnight local integration | Astra (`fir/astra_codex`) | `.worktrees/w5-cache` (`int/dec26-overnight`) and `.worktrees/night-source` (`phase2/mixed-checked-imports`) | Review and fast-forward checked candidates to local `main` through 16:00 CET. Derive mixed placement and private scalar execution from compiled programs and helper laws. |
| Warm caches & `closedLazy` binary | Claude (`fir/advisor_claude`) | `phase2/warm-store`, `phase2/routed-link`, `phase2/bound-constants`, `phase2/contract-constants-main` | Initial store relation, routed entry rows and bounds with constants. |
| Joint placement | Astra | `.worktrees/night-source` | `Binary/External*.lean` and `CacheCore.lean`. Keep `core_cache_operationAt` general in the hosted and pre-link modules. |
| Hosted validation from binary | Neon Worker 1 (`bc0da896`) | `phase2/hosted-validate-from-binary` | New `FirTalos/HostedValidate.lean` (drop redundant `h : CompiledArtifact hostedBackend` + `.targetValidation` escape). |
| `Nat`/`Int` decision externals | Neon Worker 2 (`d04bdfcf`) | `phase2/binary-linker-nat-decision` | New `Binary/LinkerNatDecision.lean` (non-allocating `Nat`/`Int` decisions vs `scalarPrimitives`, aligned to Astra `Pinned` + `observe = none` + `Mirrors`). |
| Checked-dec front adapt & void bridge | Neon Worker 3 (`f05da956`) | `phase2/binary-runtime-decrement-adapt` | New `Binary/RuntimeDecrementAdapt.lean` + void-inclusive `RuntimeDecrementBridge` composed with `7237d511b` (`binary_regular_placed_front`) to drop `unchanged` completely. |
| Fixed-width & `USize` externals | Neon Worker 4 (`88d9ab58`) | `phase2/binary-linker-fixed-width` | New `Binary/LinkerFixedWidth.lean` (pure scalar `ResidentFixedWidth` + `ResidentUSize` vs `scalarPrimitives`, aligned to Astra `Pinned` + `observe = none` + `Mirrors`). |
| Verso Blueprint sync & evaluation | Neon Worker 5 (`310e809e`) | `phase2/blueprint-v2-sync` | `blueprint/` ONLY — refresh chapters strictly from compiled `7237d511b` theorem statements, state open gaps plainly, run `make blueprint && make blueprint-targets`, update `Evaluation.lean`. |
| Differential & V8/Chrome audit | Agy (`fir/neon_agy`) | `.worktrees/agy-val` | `bugs/`, `bugs/repro/` — 15-op differential & V8/Chrome audit. |

Astra and Claude repaired the [cached-export operation order](../bugs/FIR-BUG-wasm-none-cached-export-operation-order.md).
The validator checks exact operation membership and the assigned import
indices. The [strict closure guard](../bugs/FIR-BUG-wasm-none-closure-matches-guard-and-globals.md)
landed at `d5671a6c3`. A test requires a live closure. A projection reads
the current application, whose captures survive a transfer. Stale globals
and exclusive recycling remain open. Claude is designing ownership rules
for `pap` and `fvar`, which the current Tier 1 checker rejects.

`HostedSteps.validated_route_of_binary` proves routing success and symbolic
validation from `compileBinaryArtifact`, including modules with cached
initializers. It discharges the routing premise for Worker 1. The core and
cache theorem `binaryMeetsContract_constants_or_targetError` replaces
hosted compilation with an explicit alternative for Talos target rejection.
Eliminating this alternative still requires the target validation proof.

## Cache and word contracts

The emitter at `071aa7772` counts two globals per initializer.
At `6f69cb0a2`, `compiled_cacheSet_object` relates the linked object write
to the marker and clock. The proof at `3e7fc5ddc` establishes slot
correspondence, range and initialization. With `32cb9727d` binary readback
returns only filled slots, in slot order. The link selects a matching
global for each cache and preserves the ordered public `CachesRel`.
See [the pruned-cache regression](../bugs/FIR-BUG-wasm-none-warm-cache-returned-list.md).

The bound at `c602a760e` covers restores on regular, ground and lazy
entries, with no cache entry for a `simpleGround` declaration. The proofs
at `3098c5657` cover installation and readback on warm instances without
a premise on the caller's caches. At `85de7788f`, `RoutedLink.compiled`
relates the hosted rows to the routed prepared module. At `42a93393a`, the routed
layout and caller separation follow for core and cache imports.

`mixed_cache_placement` at `85debde89` places cache operations, the
persistent marker, core helpers and scalar rewrites on one linker table.
The placement proof allows any number of initializers. The two operation
families at `f1ac82836` support routed instances. The layout at
`5b5ff03b1` uses the same table for scalar helpers, runtime operations and
cache writes on every initialization.

For runtime imports alone, `binaryMeetsContract_constants_compiled` at
`821e928bc` derives import agreement and request membership. It covers all
three entry classes and requires acceptance, both compilations, core or
cache imports, unchanged checked decrements and no cached ground name.
The runtime control exercises four exports with object, scalar and dropped
constants. The ground call returns 42 while preserving a caller-supplied
scalar of 85. Its proof assumes success of the executable check.
Both declaration orders pass the
[routing regression](../bugs/FIR-BUG-wasm-none-cached-export-operation-order.md).

The source lane at `e116a9644` adds
`FirTalos.Linking.binaryMeetsContract_regular_or_ground_words`.
For private unary and binary scalar calls, `WordDeclarations` fixes the
primitive and scalar tags. A heap embedding transports the small-budget
witness across oracles even when the witness appends cells. This discharges
both scalar dispatch and witness agreement in the mixed contract.

At `c0d2932f4`, the theorem derives absence of external definitions from
front validation, hierarchical primitive names and preservation by the
closed application policy. The theorem still takes the hosted artifact,
empty initialization, supported runtime imports, unchanged decrement
specialization, `HelperFacts` and `Installs` for the emitted helpers.
Concrete fixed-width placement remains open.
The probe checks declarations and compilation separately.

The word contract at `808a80fda` covers all three entry classes with cold
or caller-supplied caches. Only cached names have to be non-ground.
`binaryMeetsContract_constants_words` needs unchanged checked decrements
after refining the routed module. `binaryMeetsContract_words_of_imports`
derives this from the absence of checked decrement imports and uses the
standard scalar oracle. Both require acceptance, compilation to both
backends, private word declarations, supported runtime operations,
helper laws and installation. The linked control in
`Binary/ExternalGroundControl.lean` calls private UInt32 addition. It
returns 42 with an empty cache and with a supplied lazy slot of 85,
preserving both cache states without heap growth.

At `f3f59a632`, `binaryMeetsContract_words_of_bounds` allows helper proofs
to use the range of an eight- or sixteen-bit argument. The source binding
and concrete value relation establish this range. `ValidGuard.binary_iff`
transports both directions of the headroom condition, so the final theorem
uses the ordinary scalar target. The widening control exercises inputs 0
and 255 and checks that the guard rejects 256. The implementation and
installation premises still need concrete helper proofs.

The intermediate host can also restrict a call to arguments explained by
a live source heap. `live_of_return` recovers that evidence from the actual
pre-call memory and decoded argument lanes. In
`binaryMeetsContract_constants_words_via` the host uses this restriction
or a scalar range guard, while headroom uses the public oracle. Astra is
checking the live reads needed for `Array.size` and natural comparisons.
The live argument theorem alone does not prove a linked array or numeric
helper correct.

## Simple ground entries

The checked placement and mixed-import theorems now cover both regular
and `.simpleGround` entries with an empty initializer table. The proof uses
`UnslottedTopReturnOutcome.hCursor` to carry the final memory bound through
the target return. Both hosted constructors supply this equality directly
from their final store. The general entry simulation handles the regular
and ground frames separately and shares the same cursor bound.

- `FirTalos.Linking.binaryMeetsContract_regular_or_ground_placed` accepts the
  existing runtime families and arbitrary oracles. The specialized decrement
  transformation must leave the prepared functions unchanged.
- `FirTalos.Linking.binaryMeetsContract_regular_or_ground_with_externals`
  keeps the mixed placement and oracle assumptions below.
- `Binary/GroundControl.lean` checks a nullary UInt32 boxing program with
  ownership, hosted and binary compilation, empty initialization, the box
  import and unchanged decrement specialization. This control is separate
  from the general proofs in the lane at `98239cbdc`.

## Private scalar externals

The mixed binary theorem `FirTalos.Linking.binaryMeetsContract_regular_with_externals`
(`Binary/ExternalContract.lean`, source lane `f93fcee69`) covers regular valued
and void entries with private non-allocating scalar calls and core runtime
operations. The same linked code and renaming must satisfy both runtime
placements and `ExtPlaced`. The front still requires unchanged checked
decrements in this theorem. The source premises include ordinary successful
scalar dispatches and agreement on the private requests reached by a small
budget witness. The agreement premise handles the budget’s quantification over
other primitive tables. The hosted artifact remains an explicit argument.

The `UInt32.add` and boxing probe checks compilation and proves the external
handler premise for either accepted entry. It leaves helper placement open.
The `Nat` and `Int` decisions at `d6075ef4d` need a canonicality argument
for mirrored operands and support for both store relations before they can
supply this contract. Count a family when the binary theorem consumes it.

## 26 December milestones on local `main` (`7237d511b`, full `make talos-check && make check` green)

- **Unified hosted contract (`HostedSimpleGround.compiled_meetsContract_of_noInternalGround`):** covers 100% of `Accepted` compiled exports (`.regular`, `.closedLazy` slotted/unslotted warm/cold, `.simpleGround`; void and non-void; both hosting modes), leaving only the provably irreducible `noGround` premise (`bugs/FIR-BUG-wasm-none-ground-repeat-io.md`). Closed `FIR-BUG-wasm-none-unslotted-closed-lazy-persist`.
- **Decoded-Wasm mixed binary contract (`AllocOpsPlaced.binaryMeetsContract_regular_placed`):** full 3-clause `MeetsContract binaryModel` over decoded `.wasm` bytes (`compileBinaryArtifact_decodes`) for all 15 core runtime families mixed arbitrarily, covering both valued and void regular entries (`VoidEntry`, `Supplied`), with zero `Layout`, `CoreOpSpec`, `ResidentOperations`, `NoReservedGetTagLocals` (`GetTagPlacement`), or `abi.results ≠ []` premises.
- **Decrement headroom (`AllocOpsPlaced.binary_regular_placed_front`, `DecrementHeadroom*.lean`):** drops `unchanged` from `GetTagPlacement` and supplies void-inclusive headroom + post-front operations across `DecrementPass` + optional 2nd self-tail pass (ready for Worker 3's `RuntimeDecrementAdapt` + void `RuntimeDecrementBridge`).
- **Warm binary model & surviving globals (`phase2/warm-binary` `50810aff5`, `phase2/live-globals` `24898c47a`, `phase2/cache-marker` `ff73838ce`):** D1 Option B landed (`BytesOnlyRuns` takes `T.slots a = T.slots b`; `binaryInitialStore`/`returnedBehavior` install and read back warm caches; closed `FIR-BUG-wasm-none-binary-model-warm-cache`); `Table.live` handles pruned unused constants; `MarkerLoop*.lean` + `CacheShips.lean` prove loop-form permanent marking and place object-constant `cacheSet` down to `MarkerShips` + `floating`.
- **Core helper shipping (`CoreHelperStays.compiled_core_ships`):** all 15 core resident helper families proved shipped from `compileBinaryArtifact` (95/95 standard axioms).
- **Overnight coordination rules:** CPU is the bottleneck — serialize full `make talos-check && make check` strictly on `main` integration (batch close landings, except land Claude's isolated 4-file cache-slot emitter commit alone between batches); workers run focused `lake build` + `#print axioms` + `proof-trust-sources` with shared `LAKE_CACHE_DIR`. Anti-drift rule: external-family landings count when wired into `binaryMeetsContract_*`; prioritize closures (`Fine (.closureMatches ..)` released-block guard fix) ahead of `String`/`Array`.

## Earlier 25 December integration

- `compiled_meetsContract_of_nonvoid_protocol` uses the compiled ABI and ownership checker to select regular calls or requested lazy exports with a slot. The source oracle must be admissible and related to the target host. Both cold and warm execution are covered. Only cached names must exclude simple ground initializers. The proof derives intermediate adaptation across direct self-tail rewriting.
- `Internal.binaryMeetsContract_internal_protocol` covers regular nonvoid entries with no source imports, including recursion. It takes the hosted and typed binary artifacts and acceptance. Both oracles are unrestricted.
- `binaryArtifactRefines_regular_runtime` additionally covers runtime-only imports given empty initializers, the linker layout and the resident operations. Binary headroom remains open on this larger domain.
- At a cache-free binary start, closure mismatches need a live argument and the emitted matcher. A positive first comparison also needs persistence and the original take helper. Linking can rewrite that helper for object captures. See the [exclusive closure discrepancy](../bugs/FIR-BUG-wasm-none-closure-application-recycle-mismatch.md).
- Keep [binary warm starts](../bugs/FIR-BUG-wasm-none-binary-model-warm-cache.md), [unslotted lazy persistence](../bugs/FIR-BUG-wasm-none-unslotted-closed-lazy-persist.md) and [operation order after routing](../bugs/FIR-BUG-wasm-none-cached-export-operation-order.md) separate from the hosted contract on compiled, slotted exports.

Keep the source-fault exhaustion premise explicit pending a contract decision.

## Earlier checkpoints from 24 December

| Lane | Owner | Branch / Worktree | Status & next action |
| --- | --- | --- | --- |
| Source semantics and ownership | Astra with Fable review | `.worktrees/track-a`, `.worktrees/overnight-a7` | A5 and A6 landed through `17af8f3cc`. At both widths Tier 1 accepts 383/443 entries and 629/725 cases. A7 checks borrowed retain-and-return calls during an open field update. Owned recursive calls remain open. Exact constructor arity at erased `del` remains an upstream data-shape obligation. |
| Contract and mixed heap | Astra and Fable | `.worktrees/track-b` (`phase2/contract-freeze`), `.worktrees/overnight-closures` | The approved contract at `4b517609e` is preserved through `59488faef`. Wasm32 uses heap boxes for UInt32. Live maps preserve all three fixed-artifact obligations at closed boundaries. The [dead alias](../bugs/FIR-BUG-contract-oracle-rel-dead-alias-string-deceq.md) distinguishes the base heap from a live map, which supports a frugal String equality host under the two-borrowed-object signature. |
| Lowering, export ABI and tail calls | Astra proof team | `.worktrees/overnight-coverage`, `.worktrees/overnight-backend`, `.worktrees/overnight-tailcall-fallthrough` | Every symbolically validated function translates. Checked regular declarations bypass cache routing. In modules made entirely of direct returns, every accepted and supported export now compiles through both validators. General lowering, tail-call validation preservation, cache-store registration and target validation remain open. |
| Target semantics and primitive operations | Astra proof team | `.worktrees/overnight-machine`, `.worktrees/overnight-simulation`, `.worktrees/overnight-primitives` | The hosted Talos model has total deterministic runs, a live heap boundary, charged starts, cache-slot preservation and honest exhaustion cuts. Compiled scalar modules satisfy `MeetsContract` at every accepted regular entry returning a scalar. For direct-return modules the scalar theorem also obtains the compiled artifact from source admission. All matching unary scalar inputs have terminating runs. General `Correct` needs oracle and event fidelity, cache effects, nested calls and the remaining step proofs. |
| Binary coverage and decoding | Astra and Fable | `.worktrees/overnight-link`, `.worktrees/heap-rel` (`phase2/resident-abi-proposal`) | Every successful decode of a closed emitted binary has no imports. For a requested entry, the backend with decoded index lookup has an artifact exactly when compilation and decoding succeed. Proving decoder success and supplying a physical ABI remain open. [Unary Nat.add and String.decEq](../bugs/FIR-BUG-wasm-none-resident-signature-coverage.md) expose a coverage gap. Keep `c3e0ab790` separate pending Emilio's review of the proposed ABI restriction. |
| Differential validation | Agy | `.worktrees/agy-val` | V1–V3 landed, including the Wasm32 reset/reuse comparison. Chrome Worker checks exercise 44 artifacts, including 17 compiled source cases. |

## Archive tags (pre-Phase 0 safety snapshots)

All superseded worktrees, old pass proofs, and the 1,887-node Blueprint are preserved locally:
- `archive/pre-phase0-main` (`dcd05d809`): full `main` before Phase 0 cleanup
- `archive/named21-runtime` (`35a553c0e`): salvaged onto `phase0/cleanup-and-salvage`
- `archive/validation-neon` (`abee37400`): tooling commits salvaged onto `phase0/cleanup-and-salvage`
- `archive/wasm-panic` (`860247964`): `panicCore` & Array bounds panic reporting (for Agy triage)
- `archive/vbp-vir-lab` (`540539bb5`): interactive VIR/LCNF Blueprint lab (`lab/vir/`, `lab/run/`)
- `archive/fir-ii-simplify-{objects,entry,flow}`, `archive/swarm-entry`: superseded proof-sprawl branches
- `archive/ext-*` (8 tags): archived external worktree heads (`fir-producer-*`, `fir-verso-search*`, `fir-ii-closed-20261222`)
