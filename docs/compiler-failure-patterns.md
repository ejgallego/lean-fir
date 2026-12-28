# FIR compiler failure patterns

28 December 2026 · Field changes through `65c0ff71a`, closure changes through
`c2a9a03f0`, resident traversal changes through `9d2831329` and direct
arithmetic changes through `bf0f07f49`. The [allocation analysis](nat-arithmetic-allocation.md)
includes the later replay and private workspace checks.

## Severity

| Finding | Impact established by the evidence |
| --- | --- |
| Missing USize reads and writes | **Compiler coverage failure.** Both accepted programs were rejected by the binary linker. Both now compile, validate and run. |
| Shared closure with an address in an erased slot | **Wrong reference count on a justified call.** The old helper left the child count at 1 while the host raised it to 2. A complete run under `Correct` reaching this state has not been shown. |
| Missing increment import in the closure matcher pass | **Standalone linker failure.** The validated step failed. A later pass repaired the list in the normal combined build. |
| Multi-limb division, remainder and power | **Exhaustion within the promised budget.** Talos reproduces three marked traps on accepted programs. Each replay implies a violation of `Correct`. The replay evaluations are executable checks. |
| Stale Format inventories and Blueprint names | **Validation failures.** They blocked the checks. They supply no evidence of incorrect execution. |

The field selectors now share one description, and 25 resident rewriters use
one instruction traversal. The first ten arithmetic traps are fixed.
**The remaining priority is temporary storage for wide arithmetic.** The
trial returns on the three new examples at the cost of eight additional
minimum pages for division or remainder and 32 for power. The [signature audit](../bugs/FIR-BUG-contract-primitive-signature-gaps.md)
also shows why a linker ABI check cannot establish coverage by the proof table.

## Priorities for removing duplicate definitions

1. **Primitive call signatures and ownership.** Five actual declarations
   disagree with the proof families. Start with the shared
   [signature rows](../Fir/Compiler/PrimitiveSignatures.lean). They use the
   ownership checker's ordered type and borrow pairs. The executable
   `declared?` check returns evidence for `Declared`. The
   [probes](../Fir/Compiler/PrimitiveSignatureProbes.lean) compare each
   row with the pinned compiler and the resident implementation. Changing
   a borrow flag breaks the source check even though the ABI stays the same.
   The [negative proofs](../integration/talos/FirTalos/Binary/SignatureGaps.lean)
   identify the exact family predicates to replace as their preconditions
   are established. The helpers still need to account for owned arguments
   and tagged result ranges. Keep value conditions in `Spec.argTypes`.
2. **Allocated block size.** Derive host allocations and emitted requests
   from the same concrete layout, with explicit capacity for growable
   containers. Check exact fits and shortfalls at payloads 0, 1, 8 and 9
   and symbolically on either side of the capacity limit. Keep the promised
   budget independent of implementation size so the inequality between
   them remains a meaningful proof obligation.
3. **Linker families and installation order.** A family should specify
   its installing step alongside its names and signatures. Keep order
   explicit. Test omission of a step and require unchanged bytes on existing
   inputs. This is a risk identified in review, with no known current
   instance of a missing family step.

## Which theorem can fail?

The [contract](../Fir/Compiler/Contract.lean) separates four obligations in
`CompilerV2Goal`. Use the first broken promise to classify a report.

| Observation | Evidence needed | Consequence |
| --- | --- | --- |
| The compiler refuses a program | `Accepted`, binary `Supported`, a requested entry and a failure other than `binaryTooLargeError` | Counterexample to `Covers`. There is no artifact in this run to test against `Correct`. |
| A compiled program returns the wrong result, has an invalid exhaustion cut, or exhausts despite sufficient headroom | An accepted requested entry, a compiled artifact, `PublicImported`, related hosts and a violation of the corresponding `MeetsContract` clause | Counterexample to `Correct`. Its statement has **no** `Supported` premise. |
| A primitive is unimplementable under a proposed host relation | Two indistinguishable target requests demanding incompatible replies, or a host that cannot satisfy a universal bound | The implication may be vacuous. Construct a related host or restrict the law to what its caller can establish, then prove the caller does so. |
| A helper does more work than a local proof allows | A state satisfying every premise of that proof, together with the differing execution | A local obstruction. Show the start and run required by the top-level theorem before claiming a compiler counterexample. |

[MainTheorem](../integration/talos/FirTalos/Binary/MainTheorem.lean) proves
`selfContained_binaryModel` and `bytesOnlyRuns_binaryModel`. The hosted
correctness theorem concerns a different backend. The binary linker has a
[closed scalar result](../Fir/Compiler/LinkCoverage.lean) and a growing set of
execution proofs. General binary `Covers` and `Correct` remain open.

## What failed and where to fix it

### 1. One field operation had several independent definitions

The checker and lowering admitted USize field access. The read selector and
mutation selector each omitted it. The compiler left one function import in
both [accepted examples](../bugs/FIR-BUG-wasm-none-binary-linker-usize-field-ops.md).
The two small programs are `return p.uproj[0]` and `uset p 0 u` followed by `return p`.
On the old tree the negative proofs use the inequality between the link error
and the permitted size diagnostic. The observed message is a **linker** error.

[ConstructorField](../Fir/Wasm/ConstructorField.lean) now describes the three
coordinate systems and their read/write operations. `RuntimeOp.constructorAccess`
covers every constructor explicitly. A new runtime operation requires a decision
here. USize uses an absolute four-byte slot index. A packed scalar starts after
the full object and USize prefix, with a byte offset. The source fragment and
the emitters use the same offsets before narrowing to Wasm32.

* **General proof.** `constructorField_helpers` takes any supported field and
  setter ordinal. Both selectors recognize the operation, both generators
  succeed and both names and signatures agree with the calls. The two
  `…Counterexample_fixed` proofs use it after actual lowering. The proof uses
  only `propext`, `Classical.choice` and `Quot.sound`.
* **Regression.** The [field regression](../bugs/repro/USizeConstructorFields.lean)
  and the two compiler guards produce closed modules. Independent
  engine checks exercised slot zero and a USize slot between an object and a
  packed UInt32. The 134 input patterns include zero, high-bit and all-ones
  words. Inspecting the memory as well as reading it back catches a read and
  write that agree on the wrong address.
* **Execution proof.** At `94633ce47` both operations have helper placement
  and execution proofs. The compiled proofs of
  `binary_core_and_unemitted_meetsContract` and `binary_constants_meetsContract`
  both use `operation_usizeProj_core` and `operation_usizeSet_core`. Only raw
  `reset` and `reuse` remain in the exclusion argument. These theorems retain
  their program and host premises.
* **Executable checks.** [The shared predicate](../integration/talos/FirTalos/Binary/CoreRuntimeCheck.lean)
  checks the 17 core families with one-step decrements and admits cache writes.
  `coreOrCache_iff` proves agreement with the placement predicates. The word
  contract further disallows checked decrements. All three checks accept
  USize reads and writes.

The adjacent [large-offset](../bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md)
failure has a different remedy. A valid UInt32 index can produce an invalid
UInt32 byte offset. At 32 header bytes the last aligned slot fitting a Wasm32
immediate is 1,073,741,815. The next offset is exactly 2³². Enforce that bound
where the coordinate is admitted. Whether an access is in bounds for a
specific heap object remains a runtime question.

### 2. Source identifiers shared the compiler's namespace

The [link probe](../bugs/FIR-BUG-wasm-none-binary-linker-rewrite-probe-name.md)
and [inline local](../bugs/FIR-BUG-wasm-none-binary-linker-callsite-reserved-local.md)
collisions affected different identifier types. Fixing exported declaration
names alone left a legal source `FVarId` named `_fir_inline_getTag_object`
able to collide with the inliner. Escape at each source-to-binary naming
boundary and prove disjointness for the local allocator
(`BinaryNames.prepare_locals_separate`). Preserve the original source entry
for decoded export lookup. Exercise both the collision and a regular name.
Adding another reserved spelling at an individual call site would leave the
same failure possible in the next helper.

### 3. A missed recursive case can affect many resident families

[A prior missed loop](../bugs/FIR-BUG-wasm-none-resident-linker-loop-rewrite.md)
and the [cache case](../bugs/FIR-BUG-wasm-none-cache-set-in-loop.md) required
repairs to separate cache, numeric and runtime walkers. At `c2a9a03f0` there
were still **25** recursive pointwise call rewriters across **23** files.
Fifteen renamed declaration calls, nine resolved runtime calls, and
`ResidentScalarBox` did both.

At `9d2831329`, [`Instruction.mapCalls`](../Fir/Wasm/Emit/MapCalls.lean)
visits blocks, loops and both conditional arms in order. Each family supplies
its own choice of names and operations. It rewrites each original call once.
A runtime call that resolves to a name being renamed elsewhere keeps the
chosen helper name. The nested regression checks that case, the order and
an unresolved runtime call. Rewrites that expand one call to several
instructions or depend on tail position have separate contracts.

* **General proofs.** The closed scalar coverage proof uses the identity
  laws and `rename_preserves_calls`. The compiled core and constants proofs
  use [`Rewriter.mapCalls` and `link_mapCalls`](../integration/talos/FirTalos/Binary/HelperStays.lean)
  and [`mapCalls_subst`](../integration/talos/FirTalos/Binary/LinkerCache.lean),
  which relates the traversal to the linker's substitution. The closure
  entry proof uses the first two. The byte-array installation proof uses
  [`Slots.mapBody`](../integration/talos/FirTalos/Binary/ExternalSlots.lean)
  to follow calls at the same indices through the transformation.
* **One-time equivalence check.** Lean compared the previous 25 definitions
  with their replacements for every instruction and every choice of arguments.
  The comparison used fresh names for the previous definitions and only
  `propext`, `Classical.choice` and `Quot.sound`. It establishes equality of
  the rewriters. It says nothing about whether a particular helper was the
  right choice. The old definitions remain available in Git.
* **Generated bytes.** All 339 Wasm outputs matched byte for byte across the
  two revisions, covering 255 distinct binaries. There were 183 external
  probes, 146 files from the artifact checks, six closure files and four
  field and naming probes.

Derive runtime imports from transformed functions in first-use order.
The [cached export ordering bug](../bugs/FIR-BUG-wasm-none-cached-export-operation-order.md)
shows why retaining a second pre-rewrite list is unsafe.

The [take-helper inventory](../bugs/FIR-BUG-wasm-none-closure-take-operation-inventory.md)
exhibited another instance. The match pass appended a take function but
collected calls only from the matcher bindings. A single object capture was
enough for the take function to require a checked increment. Standalone
validation rejected the missing import. In the complete pipeline, validation
was deferred and the setter pass recomputed the inventory. The match pass
now records the take function's calls when appending it.

### 4. Retaining a name, implementing a signature and promising coverage differ

[ResidentLinker](../Fir/Wasm/Emit/ResidentLinker.lean) separately defines
retained names, signature families, a math exclusion and ordered linking steps.
[ExternalRuntime](../Fir/Wasm/Emit/ExternalRuntime.lean) distinguishes core
scalar operations from separately compiled libm. The coverage predicate excludes
both groups. The probe built one call at each declared signature, checked the
actual lowered import and ran `compileBinaryArtifact`.

| Fixture group | Count | Tier 1 accepted | `residentExtern` | Compiler and engine |
| --- | ---: | --- | --- | --- |
| Ordinary resident calls | 165 | yes | yes | Closed, valid, export present |
| Borrowed array getters and `panicCore` | 4 | no | yes | Closed, valid, export present |
| Core scalar math, including `Float.add` | 14 | yes | no | Closed, valid, export present |
| Separate libm, including `Float.sin` | 6 | yes | no | One unresolved function import |

All 189 passed the Wasm fragment check. All 183 successful artifacts passed
both the symbolic validator and the engine check below. Four simple fixtures
(`Array.get!InternalBorrowed`, `Array.getInternalBorrowed`, `Array.ugetBorrowed`
and `panicCore`) failed ownership checking. They provide no evidence of
coverage for accepted calls. A single signature probe cannot establish
correctness for all programs or inputs. The 14 core exclusions make the
coverage promise conservative. They do **not** remove obligations under
`Correct`. The six libm refusals fall outside binary support.

The [private Float.add replay](../bugs/FIR-BUG-wasm-none-private-float-add-refusal.md)
exposed an independent problem. At `ffc37578c` the source scalar table refused
1.0 + 2.0 while Talos and V8 returned 3.0. This violated `ArtifactRefines`
without a headroom premise. The [float registry](../Fir/LeanIR/FloatPrimitives.lean)
now supplies the source meaning, declaration name, coverage classification
and signature shape. The emitter checks the installed helper against that
entry. The [binary replay](../integration/talos/FirTalos/Binary/FloatReplay.lean)
uses the actual lowered signatures and decoded bytes.
A [raw-bit comparison](../bugs/FIR-BUG-wasm-none-numeric-nan-bits.md)
then found 31 V8 results whose NaN signs or payloads differed from the
source and Talos. The numeric helpers now choose the same quiet NaN before
returning. `make private-float-check` checks this through integer transport
so the host cannot hide differences by converting NaNs.

The [primitive checks](../Fir/Compiler/PrimitiveTableProbes.lean) cover the
entire retained inventory, including successful compilations outside
`Supported`. The current inventory has 134 leaf entries and 55 explicit
exceptions. These include client operations, stateful calls, libm and open
source gaps. A missing entry or stale exception fails by name. This catches
an omission even if a different primitive was added at the same time.
It does not prove that the exceptions have a semantics elsewhere.
Keep the [wrong-arity test](../bugs/FIR-BUG-wasm-none-resident-signature-coverage.md)
and test agreement at each actual lowered signature.

#### Float semantics and remaining trust assumptions

[FloatBridge](../integration/talos/FirTalos/Binary/FloatBridge.lean)
proves that an adapted, installed helper with a positive page count returns
the Talos result without changing the store. Its `raw_agreement` theorem
also identifies the exact FIR source and private host result for
`Float.ofModel`, `Float.ofBits`, `Float.neg` and `Float.abs`, including NaNs.
There are two distinct observation boundaries.

* FIR transports 64 raw bits. Negating the quiet NaN
  `0x7ff8000000000000` yields `0xfff8000000000000`. Lean's
  `Float.Model.ofBits` maps both to the same canonical NaN. A future
  Lean-facing `toBits` or `toModel` must canonicalize there. The raw integer
  transport facade intentionally exposes the original bits.
* Numeric results use a positive canonical quiet NaN. For the opaque
  `Float.floor` and `Float.round` externs, FIR specifies the integral result
  by exact significand arithmetic. Agreement with Lean's runtime on all
  inputs remains a trust assumption. The differential tests check selected
  inputs, including signed zeros and the representable neighbors of a tie.

[JointFloat](../integration/talos/FirTalos/Binary/JointFloat.lean)
derives argument shape and owned results from binding, the actual helper
signature and the module check. `served` supplies the source and host
obligations for any stage of registered float operations. `follows`
transfers the per-operation equation `FloatBridge.Agrees` to the typed
private host. It uses `TypedCall` because the unguarded host can
[ignore extra arguments](../bugs/FIR-BUG-contract-float-host-arity.md).
`follows_raw` discharges that equation for both casts and sign operations.
The family still needs an installation and operation proof in a joint
entry and inclusion in `All.entry`.

For the remaining operations, keep the two numeric implementations
independent. Factor out agreement of decoding, then rounding of exact
ratios for the operations that share it. Square root and ties-away rounding
need separate arguments. The consumer is the private oracle's
`FloatFollows` premise in
[operation_float](../integration/talos/FirTalos/Binary/LinkerFloat.lean).

### 5. The same value can have different allocation or ownership effects

The target can compute the right number while allocating too much, aliasing a
borrowed operand, leaving stale bytes or changing a free list. These are
different properties and require distinct checks.

* [USize.repr](../bugs/FIR-BUG-wasm-none-usize-repr-storeview-capacity-mismatch.md)
  reserved 56 bytes even for short strings. `f2af3fd31` chooses the exact
  40- or 48-byte allocation and zeroes the payload. The
  `String.Pos.Raw.extract` repair at `0bf0baada` clears alignment padding
  visible on reuse. A fresh zero-filled memory can hide this class of error.
* [Wide arithmetic](../bugs/FIR-BUG-wasm-none-nat-mul-div-mod-pow-headroom-storeview-mismatch.md)
  originally trapped in ten of 28 [engine trials](../bugs/repro/nat-headroom.mjs).
  All 28 now pass. Division and remainder with a short quotient need no
  temporary heap block, and 2³³ needs only its final 40-byte block. Six
  traps in twelve wider trials expose the same failure for other inputs.
  The [replays](../bugs/repro/NatHeadroomReplay.lean) show that the
  compiled code exhausts even with the legal source, related initial
  store and full headroom assumptions. Lean proves each replay implies
  `¬ Correct binaryModel scalarPrimitives`. The three Boolean equalities
  are evaluated by `#guard` and remain separate from the kernel proofs.
  A [binary host](../integration/talos/FirTalos/Binary/NatHost.lean) meets
  both host laws despite the generic leaf host’s
  [exact-fit obstruction](../bugs/FIR-BUG-contract-binary-heap-leaf-exact-fit.md).
* [Closure transfer](../bugs/FIR-BUG-wasm-none-closure-application-recycle-mismatch.md)
  depends on the number of owners and the number of projected values.
  An exclusive closure is recycled at the last projection, immediately if
  no projection is due. A shared closure retains each owned capture. A
  persistent parent keeps its count. The matcher and the projections now
  have a [joint operation proof](../integration/talos/FirTalos/Binary/ClosureEntry.lean).
  Its compiled definition uses the installed increment and recycler, both
  ordinary branches and the final projection proof. It requires the joint
  table's state, host, placement and execution assumptions. The whole-program
  [composition](../integration/talos/FirTalos/Binary/JointContract.lean)
  remains open.
* [Erased capture](../bugs/FIR-BUG-wasm-none-closure-erased-descriptor-owned-word.md).
  The helper used the projection filter for ownership. A capture labelled
  erased contributes no projected value, yet the host can own its word.
  A [strictly justified invocation](../bugs/repro/ClosureErasedDescriptor.lean)
  can have a live pointer there. The emitter now uses `isObjectField` for
  ownership and skips physical zero. The [engine test](../bugs/repro/closure-take.mjs)
  checks all memory in 79 comparisons, including aliased captures, a repeated
  call and reuse of the released blocks.

The [source controls](../bugs/repro/ClosureApplicationProgram.lean) check the
normal zero case. Both pass `checkTier1Closures` and agree with the source
on the sharing flag. The narrower `checkTier1Ownership` in `Accepted` rejects
these programs with `"closure"`. The same file proves that a successful inline
row requires an argument classified as erased at every erased parameter.
That fact alone cannot establish what word is in the local, or rule out every
related initial heap or host reply. These are separate reachability questions.

Keep result extent, temporary storage, ownership and release point
together at the producer. The [private trial](../bugs/repro/NatPrivateWorkspace.lean)
uses one or two slots outside the public heap. Its next proof obligation
is to confine every temporary write to the reserved area. Exercise
exact-fit and just-short headroom, dirty reusable blocks
and immortal or shared operands. Keep the engine and source semantics
independent as checks on the plan itself.

### 6. Overly broad assumptions can hide failures

The [dead-alias](../bugs/FIR-BUG-contract-oracle-rel-dead-alias-string-deceq.md)
example asked a deterministic oracle to give two replies to identical target
requests. Requiring all mappings to be live then excluded a legitimate
[in-place update](../bugs/FIR-BUG-contract-open-field-at-external-call.md).
The current law checks liveness of arguments at the request. Similarly,
[`SmallRun`](../bugs/FIR-BUG-contract-fault-counts-as-small-run.md) excludes
source faults, and [`Frugal`](../bugs/FIR-BUG-contract-frugal-host-allocating-primitive.md)
accounts for available capacity. Keep the witnesses for legal hosts and
legal inputs alongside general theorems. Consolidate the *construction* of
invariants while retaining independent semantics and negative controls.

### 7. A stale test can block investigation of a real failure

The [Format fixture](../bugs/FIR-BUG-wasm-none-format-closure-match-inventory.md)
had 119 closure matches and 150 partial applications, exceeding two hard-coded
counts. The styled artifact still selected the same 11 functions. Their 68
partial applications needed 17 capture descriptors, including four erased
prefixes absent in the old test. A count alone cannot show a lost operation.
Compare each ordered operation list with the lowered module, exported functions
with expected helpers and the closed table with the selected applications in
the earlier styled fixture. Preserve the independent list of 11 target names.

## Two useful exclusions

* A nullary tag of 2³¹ − 1 compiled. Tags from 2³¹ through 2³² − 1 pass the
  immediate-width test but fail the source constructor-layout check. The
  tested boundary values do not meet `Accepted`.
* An out-of-bounds projection from an arbitrary heap does not by itself
  establish a failure on a justified host invocation. State which relation
  admits the heap and which theorem covers the call before changing a guard.

## Reproduce the external audit

From the worktree root, with the repository toolchain and cache configured,
run the [probe](../scripts/audit_resident_externs.lean). It records a diagnostic
on each refusal. Read only the files named by successful rows of this run.

```sh
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
mkdir -p .deps/tmp
export TMPDIR="$PWD/.deps/tmp"
lake build Fir.Compiler.ContractProbes Fir.Wasm.Emit.ResidentLibm
lake env lean --run scripts/audit_resident_externs.lean
node <<'JS'
const fs = require('node:fs'), dir = '.deps/resident-audit/';
const rows = fs.readFileSync(dir+'results.tsv', 'utf8').trimEnd().split('\n').slice(1);
const counts = new Map(), names = new Set();
for (const row of rows) {
  const [family,name,accepted,fragment,resident,result,imports,valid,size] = row.split('\t');
  if (names.has(name)) throw Error('duplicate '+name);
  names.add(name);
  if (result === 'ok') {
    const bytes = fs.readFileSync(dir+name+'.wasm'), m = new WebAssembly.Module(bytes);
    if (imports !== '0' || valid !== 'true' || bytes.length !== Number(size) ||
        WebAssembly.Module.imports(m).length ||
        !WebAssembly.Module.exports(m).some(e => e.name === 'zero' && e.kind === 'function'))
      throw Error(name);
  }
  const key = [family,accepted,fragment,resident,result].join(' ');
  counts.set(key, (counts.get(key) || 0)+1);
}
console.log(counts);
JS
```
