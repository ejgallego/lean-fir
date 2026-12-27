# FIR compiler failure patterns

27 December 2026 · Binary pipeline at `61a0d66f9` and the field-selection repair
built from `331d5f43e`. The external inventory and call traversal counts refer to this
snapshot. The probes below can be rerun as the linker evolves.

**The first repair is to make lowering, selection and helper generation share a
field description.** The next two places to apply the same principle are the
resident call traversal and the allocation plan used by a helper and its proof.
The former has failed repeatedly. The latter can change the behavior of a
compiled program even when every generated module validates.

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

### 3. Every resident family walks the instruction tree again

A source scan of `Fir/Wasm/Emit/Resident*.lean` found **25** recursive
`Instruction → Instruction` call rewriters across **23** files. Sixteen
rewrite declaration calls and nine rewrite runtime calls. All 25 currently
descend into blocks, loops and both arms of conditionals. This is a count of
definitions, with a check of their recursive branches, not a proof of traversal
correctness. [A prior missed loop](../bugs/FIR-BUG-wasm-none-resident-linker-loop-rewrite.md)
and the [cache case](../bugs/FIR-BUG-wasm-none-cache-set-in-loop.md) illustrate
the cost. Commit `04ed7b2d0` repaired separate cache, numeric and runtime walkers.

**Recommended next change.** Put recursion over nested instructions in
`Instruction.mapCalls`. Pass the family-specific target function as an
argument. Prove [`HelperStays.Rewriter`](../integration/talos/FirTalos/Binary/HelperStays.lean)
once. Keep sequence expansion and tail-position rewrites separate because
they require different information. Compare emitted code and call order under
a nested block, loop and both conditional arms, including an untouched call.
Derive runtime imports from the transformed functions in first-use order.
The [cached export ordering bug](../bugs/FIR-BUG-wasm-none-cached-export-operation-order.md)
shows why retaining a second pre-rewrite list is unsafe.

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

Derive the inventory and the supported signatures from a common description
that records which linker supplies each family. Preserve the explicit policy
choice about which families are promised. Adding the 14 to `Supported`
would extend a theorem. Keep a negative [wrong-arity test](../bugs/FIR-BUG-wasm-none-resident-signature-coverage.md)
and test agreement at each actual lowered signature. An inventory keyed solely
by name cannot distinguish unary from binary `Nat.add`.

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
  includes a concrete example where dividing 2⁶⁵ by 2⁶⁴ + 1 gives the tagged
  result 1, but a two-limb remainder buffer takes 48 bytes. The arithmetic
  card records the unresolved multi-limb scratch and power cases separately
  from the repaired multiplication and aliasing cases. An arbitrary local
  near-limit state still needs a legal start and a covered run to refute
  top-level `Correct`.
* [Closure transfer](../bugs/FIR-BUG-wasm-none-closure-application-recycle-mismatch.md)
  requires the host and linked helper to agree on when the last projection
  recycles the closure. Check exclusive, shared and persistent hits separately.
  An erased capture is an additional proof boundary. A broad heap relation
  allowing a nonzero erased word needs a justification for any retain skipped
  by generated code. Reachability from ordinary compiled captures is separate.

Define an allocation plan at the producer with the result extent, temporary
storage, ownership and release point. Use it for sizing and the host-side
accounting. Check the actual emitted loads, stores and allocator calls against
that plan. Exercise exact-fit and just-short headroom, dirty reusable blocks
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
