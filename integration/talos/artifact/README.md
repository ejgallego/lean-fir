# FIR Wasm artifact lane

This package turns the supported semantic FIR corpus into deterministic WebAssembly 1.0
binary artifacts, then runs those artifacts in standard Node and browser
`WebAssembly` engines with both the established semantic FIR host and an
incrementally widened concrete wasm32 linear-memory host.

This is the **FIR-native symbolic Wasm path**: final impure LCNF is lowered
through `Fir.Wasm`, encoded, and incrementally linked with W6/W7 resident
runtime helpers. It is the path whose instruction surface, host imports, and
concrete-runtime refinement are explicit FIR objects.

The repository also has a **compiler-native C/Emscripten path** in
[`integration/lcnf-c-wasm`](../../lcnf-c-wasm/README.md). That path feeds the
same compiler checkpoint to Lean's upstream C emitter, then uses
Emscripten/LLVM and the pinned Lean runtime to produce an ES module and Wasm
bundle. It is the current choice for broad `Init`/`Std` execution, but it does
not replace this package's symbolic or W6/W7 proof obligations. The
[artifact-generation guide](../../../docs/wasm-artifact-generation.md)
compares the artifact shapes, runtime contracts, validation commands, and
intended uses.

The corpus covers erased and maximum-width unsigned results and entry arguments, tagged
argument handles, tagged and heap-allocated natural literals, heap strings, constructor
allocation and projection, exact and default constructor cases, and a transitively
reachable constructor graph. W5 fixtures additionally execute packed `USize` and scalar
projection/mutation, object and tag mutation, reference counting, unique and shared
reset/reuse, and the structured dead-object fault after deletion. Each `.wasm` file is
accompanied by a manifest that derives
its entry parameter and result ABI, records its semantic inputs, and describes its semantic
runtime imports. The separate `FirWasmOracleMain.lean` program runs the same named corpus
through the current FIR/Talos semantic oracle and writes its comparable observations beside
the artifacts. The Node runner compares V8 directly with those live results; no expected
semantic observations are frozen in the emitter.

The concrete runners execute every fixture in the checked
`CONCRETE_FIXTURES` registry through raw scalar
lanes, wasm32 tagged words, checked 32-byte object headers, eight-byte semantic
slots, natural, UTF-8 string, and constructor allocation, cases/projection, ordinary and
recursive direct calls, single/multi-stage closure application, object/tag
mutation, balanced and recursive ownership updates, deletion, unique/shared
reset/reuse, recursive cache publication, and maximum-width integer
boxing/unboxing, an effect-producing external echo, and a twice-called cached
external with one physical miss/effect/hit sequence. The packed-scalar corpus
includes compiler-shaped mutation/readback for all four supported integer
widths. Their
logical-location map and allocation descriptors are observation-only data;
runtime imports exchange physical words and consult the byte-level heap. Node
and a Fetch-only browser Worker import the same host, explicit foreign
registry, and fixture inventory. Missing foreign implementations fail with a
structured reject-by-default fault. Unsupported runtime operations and initial
heap kinds are rejected while constructing the concrete import object.

The concrete host also reconstructs the object-field constructor, arbitrary-
precision natural, and UTF-8 string subset of `initialRuntime`. It reserves physical addresses
for the complete heap before writing references, preserves semantic location
order and cell metadata, and then passes the mapped address to a compiler-
produced `List Nat` classifier. Node and the browser Worker audit every loaded
cell and the entry-argument round-trip before executing it. A compiler-produced
Unicode string input is audited and executed through the same path; packed
constructors and the other initial heap kinds are not silently admitted.

The historical hand-written `mutation` fixture is intentionally not in that
success allowlist: it uses packed-scalar slot index `1` despite a one-object,
one-`USize` prefix. The concrete runner asserts its exact
`scalarFieldMissing(1, 0)` failure, while `compiler-shaped-mutation` uses Lean
4.33's emitted index `2` and passes `USize` plus `UInt64` write/read execution.

The W5 corpus also covers an effect-producing external call and a zero-argument
external cached across two source calls. V8 and Talos agree on the returned
values, the single cache miss, world advancement, and the exact external trace.
Direct calls, saturated and underapplied closures, and recursion execute as
ordinary Wasm calls around the semantic closure metadata imports.
Compiler-produced source fixtures also cover heap-backed string and `List Nat`
arguments through the explicit initial-runtime manifest. The semantic host is
shared with the repository's native↔V8 validation adapter, whose generated
corpus now also round-trips immediate and heap `Int` values and exact
`ByteArray` boundary payloads.

Run the complete lane-local check with:

```text
./check.sh
```

The resident-global compatibility probe checks the shared state surface used
by the forthcoming Wasm-owned heap frontier. Resident globals follow all
lazy-cache flag/value globals, preserve typed nonzero initializers, and remain
mutable:

```text
lake exe fir-wasm-artifact resident-global _build/resident-global.wasm
node run-resident-global.mjs _build/resident-global.wasm
lake exe fir-wasm-artifact resident-memory-surface \
  _build/resident-memory-surface.wasm
node run-resident-memory-surface.mjs _build/resident-memory-surface.wasm
lake exe fir-wasm-artifact resident-allocator \
  _build/resident-allocator.wasm
node run-resident-allocator.mjs _build/resident-allocator.wasm
lake exe fir-wasm-artifact resident-constructors \
  _build/resident-constructors.wasm
node run-resident-constructors.mjs _build/resident-constructors.wasm
lake exe fir-wasm-artifact resident-closure-allocation \
  _build/resident-closure-allocation.wasm
node run-resident-closure-allocation.mjs \
  _build/resident-closure-allocation.wasm
lake exe fir-wasm-artifact resident-literals \
  _build/resident-literals.wasm
node run-resident-literals.mjs _build/resident-literals.wasm
lake exe fir-wasm-artifact resident-setters \
  _build/resident-setters.wasm
node run-resident-setters.mjs _build/resident-setters.wasm
lake exe fir-wasm-artifact resident-tag-setter \
  _build/resident-tag-setter.wasm
node run-resident-tag-setter.mjs _build/resident-tag-setter.wasm
lake exe fir-wasm-artifact resident-increments \
  _build/resident-increments.wasm
node run-resident-increments.mjs _build/resident-increments.wasm
lake exe fir-wasm-artifact resident-releases \
  _build/resident-releases.wasm
node run-resident-releases.mjs _build/resident-releases.wasm
lake exe fir-wasm-artifact resident-cache \
  _build/resident-cache.wasm
node run-resident-cache.mjs _build/resident-cache.wasm
lake exe fir-wasm-artifact resident-panic-report-plain \
  _build/resident-panic-report-plain.wasm
node run-resident-panic-report.mjs plain \
  _build/resident-panic-report-plain.wasm
lake exe fir-wasm-artifact resident-numeric \
  _build/resident-numeric.wasm
node run-resident-numeric.mjs _build/resident-numeric.wasm
lake exe fir-wasm-artifact resident-big-numeric \
  _build/resident-big-numeric.wasm
node run-resident-big-numeric.mjs _build/resident-big-numeric.wasm
lake exe fir-wasm-artifact resident-nat-arithmetic \
  _build/resident-nat-arithmetic.wasm
node run-resident-nat-arithmetic.mjs _build/resident-nat-arithmetic.wasm
lake exe fir-wasm-artifact resident-fixed-width \
  _build/resident-fixed-width.wasm
node run-resident-fixed-width.mjs _build/resident-fixed-width.wasm
lake exe fir-wasm-artifact resident-float _build/resident-float.wasm
node run-resident-float.mjs _build/resident-float.wasm
lake exe fir-wasm-float-source _build/source-float-conversions.wasm
node run-source-float.mjs _build/source-float-conversions.wasm
lake exe fir-wasm-artifact resident-string \
  _build/resident-string.wasm
node run-resident-string.mjs _build/resident-string.wasm

lake exe fir-wasm-artifact resident-fallbacks \
  _build/resident-fallbacks.wasm
node run-resident-fallbacks.mjs _build/resident-fallbacks.wasm
```

A `panicCore` call traps in a module linked in the ordinary way, as the
fallback module checks. A module linked with
[`ResidentPanicReport.link`](../../../Fir/Wasm/Emit/ResidentPanicReport.lean)
instead follows Lean: it records the message in a reserved range of its memory
and continues with the default. Out-of-bounds `a[i]!` and `a.set! i v` always
continue as in Lean, and report in the second kind of module only. The two forms
of an operation never occur in one module.

`FirWasmPanicSource.lean` compiles the failing calls of `SourcePanicFixture`
in both forms, the second with trusted and with checked array operations.
`check.sh` runs them next to the same functions compiled to native code and
compares values, message bytes, order and reference counts. One more reporting
module keeps a host import. Its host drains the reports at each call, which
gives their order among the calls.

With `FIR_BROWSER` set, `browser-panic-check.sh` repeats these comparisons and
the report range checks in a browser, against the native results that the Node
run recorded.

The panic report modules exercise the report range on its own, whose memory
format `ResidentPanicReport` documents. They export the internal append
function, which production modules do not. Their manifests carry the descriptor
that [`panic-report-reader.mjs`](panic-report-reader.mjs) needs to read the
range. The variants are `plain`, `empty` (no payload), `cache`
(cache-aware rewind above a 65,536-byte provider prefix) and `libm`, which
`check.sh` links with the real C math provider before running it.

A host that reserves low memory for a provider must not advance the frontier of
a reporting module to that reservation. The module already starts above both the
prefix and the range, and `fir_heap_set_frontier` rejects a lower address.

The closure-allocation fixture checks all three object-family result lanes,
including mixed captures, stable target/arity/descriptor fields, and shared
helper shapes. It compares every initialized byte for object/erased/integer/
Float32/Float captures, including signed zero, subnormal, infinity and NaN
payload bits supplied through integer-lane facades. Both checkpoint-poisoned
allocations and actual last-reference release/reallocation are tested. The
fixture alone links the existing resident release helper: two same-size dead
blocks preserve their real nonempty free-list link while unused payload bytes
are poisoned. Reallocation must consume that list with a flat frontier,
preserve a persistent input and canaries, and completely initialize each
extent. Header-only blocks must still use the accepted bump fallback.

Allocation results retain the memory-free typed extend/wrap bridge. Only the
upper word of each physical i32/f32 capture slot is zeroed; the header and
full-width captures are overwritten by their existing stores. `check.sh` runs
the checks on raw and pinned-optimized Wasm. The runner optionally accepts a
second, full-zero reference Wasm path and compares all 81 allocation snapshots
(28 checkpoint, 53 retirement/reuse) across the two implementations. These
are physical executable checks, not whole W6 closure-allocation refinement,
resolution of the known tagged-result proof gap, or a workload-speedup claim.

The source Float artifact compiles upstream `Float.ofNat` and
`Float.ofScientific` rather than installing declaration-named conversion
shims. Its two ordinary exports are accompanied by integer-lane bit-exact
facades and the four allocator exports. The module owns its memory and has zero
imports. The generator also writes the captured declaration/helper inventory
and a native Lean bit oracle; `check.sh` regenerates all five products twice and
compares them byte-for-byte before running fast/slow, rounding, subnormal,
overflow, arbitrary-Nat, and malformed-layout cases in V8.

The standalone resident-Float module also closes heap-only boxing for both
`Float32` and `Float`. Its integer-lane bit façades exercise signed zero,
subnormals, finite maxima, infinities, and quiet/signaling NaNs without routing
payloads through JavaScript arithmetic. The client checks the shared concrete
marker inventory (`Float32 = 6`, `Float = 7`), canonical 40-byte headers,
Float32 zero padding, exact frontier growth and rewind, malformed-layout traps,
module-owned memory, and zero imports. This is the generation-ready executable
surface; W6 proves the stable helper layout separately.

The standalone resident scalar-box module closes compiler-generated generic
and explicit-boxing wrappers for all seven final-LCNF scalar families with
zero imports. In particular, `fir_box_usize` follows upstream
`lean_box_usize`: even small values allocate a canonical 40-byte owned box,
using concrete marker `USize = 5`, an eight-byte payload, and no tagged-object
shortcut. `fir_unbox_usize` rejects tagged words, the wrong object kind,
allocation or payload widths, and non-USize scalar markers. The smoke client
checks exact payload bits through the complete 64-bit range, exact frontier
growth, and the full helper/export inventory. W6 proves this stable helper
against the heap-only USize contract independently.

W7 also emits the first standalone Wasm-resident runtime slice. Its module
defines and exports one-page memory, has no imports, and exports the raw
`tobject → UInt64` helper `fir_getTag`. The widened result preserves promoted
object tags exactly instead of aliasing them through a 32-bit truncation. The
browser-neutral smoke client writes
ordinary W6 immediate, constructor, and promoted-tag layouts directly into the
exported memory; no JavaScript runtime handler participates in the calls:

```text
lake exe fir-wasm-artifact resident-get-tag _build/resident-get-tag.wasm
node run-resident-get-tag.mjs _build/resident-get-tag.wasm
lake exe fir-wasm-artifact resident-is-shared _build/resident-is-shared.wasm
node run-resident-is-shared.mjs _build/resident-is-shared.wasm
lake exe fir-wasm-artifact resident-read-projections \
  _build/resident-read-projections.wasm
node run-resident-read-projections.mjs \
  _build/resident-read-projections.wasm
lake exe fir-wasm-artifact resident-closure-projections \
  _build/resident-closure-projections.wasm
node run-resident-closure-projections.mjs \
  _build/resident-closure-projections.wasm
lake exe fir-wasm-artifact resident-closure-matches \
  _build/resident-closure-matches.wasm
node run-resident-closure-matches.mjs \
  _build/resident-closure-matches.wasm
```

All standalone runtime modules and their `.wasm.json` descriptors are generated
deterministically. The `isShared` module implements the valid-input portion of
`isShared`: immediates and persistent/non-unique heap objects return one,
while a unique live heap object returns zero. The 983-byte projection module
exports the exact four object and four packed-`UInt8` reads reachable from
compiler-produced Lean 4.33 `prettyM`. Raw-header and concrete-host checks
exercise all eight helpers; recognized non-heap, misaligned, dead, and
non-constructor inputs trap without invoking JavaScript. The 1,466-byte
closure-projection module exports the twelve distinct capture slot/result
readers underlying 87 `prettyM` operations and checks the same direct-memory
boundary for closure layouts. The 635-byte closure-match module distinguishes
target, arity, and fixed-count mismatches directly in memory and checks both
raw layouts and concrete-host allocations. These are generation-readiness
artifacts, not the later theorems that the linked helpers satisfy the W6
contracts on related states. Setting `FIR_BROWSER=google-chrome` while running
`./check.sh` executes the same smoke clients in a browser Worker alongside the
existing `prettyM` check.

The 1,015-byte constructor module also has zero imports and owns its memory.
It checks both immediate empty constructors and exact nonempty W6 headers,
object slots, `USize` slots, packed scalar bytes, zero padding, repeated
allocation, frontier movement, and preservation of the temporary retagging
scratch word.

The closure-allocation module likewise owns memory and has zero
imports. It freezes the W6 closure header, stable target and descriptor IDs,
zero-capture and mixed `tobject`/`UInt8`/`USize` capture slots, frontier
movement, and scratch preservation. Its deliberately shifted dispatch and
descriptor tables ensure resident linking cannot accidentally derive either
ID from the surviving import order. `ConcreteHost` independently decodes the
Wasm-born closures and projects every capture.

The resident literal module likewise has zero imports and owns its memory. It
checks immediate `Nat` encodings plus empty and Unicode/newline strings,
including the exact versioned W6 header, canonical UTF-8 payload, aligned zero
padding, frontier movement, scratch preservation, and direct `ConcreteHost`
decoding.

The 486-byte resident-setter module likewise has zero imports and owns its
memory. It performs guarded object-slot and packed-`UInt8` writes against an
exact raw W6 constructor header, traps on zero, misaligned, dead, out-of-bounds,
and width-mismatched inputs, preserves the scratch word, and lets
`ConcreteHost` independently project the written fields. These helpers perform
only the requested direct write; the LCNF's separate `inc` and `dec` operations
remain explicit.

The 230-byte resident tag-setter module likewise has zero imports and owns its
memory. Its fixed-tag helper validates an aligned live constructor, writes only
header `aux0`, restores the scratch lane, and traps on zero, misaligned, dead,
or non-constructor inputs. `ConcreteHost` independently reads the resulting
tag. Tags outside the W6 `UInt32` header lane fail during generation.

The 511-byte resident-increment module likewise has zero imports and owns its
memory. It implements overflow-checked nonrecursive increments, including
checked immediate and promoted-tag no-ops, persistent-object no-ops, ordinary
live-heap updates, and traps for invalid addresses, dead headers, unchecked
tagged representations, and overflowing counts. `ConcreteHost` independently
decodes the updated exact W6 headers.

Remaining JavaScript runtime operations can use that module-owned heap without
a facade. Construct the concrete host before instantiation as usual, then
attach the exported memory before allocating or invoking:

```js
const host = new ConcreteHost(
  manifest.imports,
  manifest.initialRuntime,
  undefined,
  manifest.closureDispatch,
  manifest.closureDescriptors,
);
const { instance } = await WebAssembly.instantiate(bytes, host.imports(manifest.imports));
host.attachMemory(instance.exports.memory);
```

Attachment copies any initial heap prepared from the manifest, rejects
nonzero module memory and rebinding, and routes subsequent allocation and
growth through the same `WebAssembly.Memory`. This is the required transition
boundary for incrementally internalizing runtime imports without maintaining
two divergent heaps. `module-client.mjs` performs this attachment
automatically when the module exports `memory`, while rejecting hosts that do
not implement the concrete-memory boundary.

This builds the Lean emitter, runs the semantic oracle through Lean, emits the corpus and oracle
results twice, byte-compares all outputs, validates and instantiates every module in Node,
executes `main`, and compares the V8 observation with FIR. It requires Lean 4.33, the
worktree-local Talos setup, and Node; no external WAT or WebAssembly CLI is required. The
oracle uses `lean --run` so a fresh worktree does not native-compile the full upstream Wasm
semantics just to check this corpus.

The check also writes a deterministic, fail-closed concrete-switch readiness
report into each temporary artifact directory and byte-compares the two
copies. The emitted corpus is fully classified and concrete-resolvable: every
registered fixture is compared with the live FIR oracle, while the historical
`mutation` fixture additionally retains its one exact expected concrete-layout
fault. `reference-counting` and `delete-fault` remain ordinary members of that
registry rather than special cases.

The same report preflights every compiler-produced source artifact named by
`CONCRETE_SOURCE_PROBES`. A shared Node/browser inventory gate executes all
invocation manifests and invocation-free modules through the concrete memory
ABI, checking frozen results and exact initial-heap round trips.
The historical concrete registry executes all five integer, five natural,
eight UTF-8/string, and two unreachable-fallback declarations from the
pre-resident frontier; focused tests cover immediate/heap integer boundaries,
large heap naturals, Unicode byte/code-point navigation, fresh results, stale
inputs, and exact fallback traps. The closed artifact imports none of them.
Packed initial-constructor loading validates the
compiler-shaped fixed-slot coordinate and scalar range, derives the minimal
packed extent, and writes all four integer widths little-endian. The
all-constructor `prettyM` manifest now round-trips its 23-cell initial heap and
executes concretely in Node and the browser. Every module-local import site is
mapped to its runtime operation and current `W6-COVERAGE.md` cell. This is an
artifact/readiness audit: it deliberately does not claim W6 proof completion.
The shared validation product gate executes every selected compiler-produced
case that does not cross the explicit initial-`ByteArray` boundary through
concrete wasm32 memory, comparing each result and projected effect with the
canonical V8 observation. The exact blocked-case inventory is checked, and
the gate fails if a case is neither executed nor classified there.

A standalone report can be generated after the source and artifact manifests
exist with:

```text
node concrete-readiness.mjs ARTIFACT_DIR _build ../W6-COVERAGE.md readiness.json \
  --require-artifact-ready
node test-concrete-readiness.mjs readiness.json
```

To emit one fixture manually:

```text
lake exe fir-wasm-artifact literal /tmp/fir-wasm-corpus/literal.wasm
lake -d .. env lean --run ../FirWasmOracleMain.lean all /tmp/fir-wasm-corpus
node run-artifacts.mjs /tmp/fir-wasm-corpus
```

To compile a Lean source declaration through the real final-impure LCNF
pipeline and emit it directly, import the command after the declaration is
available. Closed declarations need no invocation clause:

```lean
import Fir.Wasm.Emit.Command

def answer : UInt64 := 42

#fir_wasm_emit answer to "answer.wasm"
```

Parameterized declarations record one checked semantic invocation alongside
the reusable module. The module's parameter ABI is the argument schema:

```lean
def idUSize (value : USize) : USize := value

#fir_wasm_emit idUSize with [usize(42)] to "id-usize.wasm"
```

Consumers that will supply every argument at runtime can emit the reusable
module without attaching a sample invocation:

```lean
#fir_wasm_emit_module idUSize to "id-usize-module.wasm"
```

Its JSON descriptor contains only `sourceEntry`, exported `entry`, `params`,
`result`, and the exact semantic-host `imports`. It deliberately has no
`fixture`, `arguments`, or `initialRuntime`; those remain invocation-manifest
fields for reproducible corpus runs. A floating signature additionally carries
the versioned `bitExactFloatTransport` capability described below. Module-only
and invocation-bearing emission produce identical `.wasm` and `.lcnf` files.

The command writes `answer.wasm`, the Node-compatible ABI manifest
`answer.wasm.json`, and the captured final-impure program
`answer.wasm.lcnf`. Invocation arguments are checked against the ABI kinds
derived from the compiled entry; changing them changes only the manifest, not
the module or captured LCNF. The command accepts `erased`, `tagged(n)`,
`uint8(n)`, `uint16(n)`, `uint32(n)`, `uint64(n)`, `float32Bits(n)`,
`float64Bits(n)`, and `usize(n)` arguments, plus `string("…")` and
`natList([…])`, with range and schema checks before compilation. The two float
forms take unsigned decimal IEEE-754 bit patterns rather than JavaScript or
Lean decimal floating-point literals; this preserves signed zero, infinities,
subnormals, and both quiet- and signaling-NaN payloads in the invocation
manifest. Join-point-bearing source programs remain an explicit fragment
follow-up even when their individual runtime operations are supported.

The lane-local source fixture executes compiler-produced identity declarations
for `UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`, `Float32`, and `Float` at
selected exact-bit boundaries. The canonical Float32 and Float invocation
artifacts use signaling-NaN payloads `0x7fa12345` and
`0x7ff123456789abcd`; the wider Node suite also covers both signed zeros,
infinities, subnormals, quiet NaNs, and maximal payloads. The generated module
retains its source floating export and adds a canonical integer-lane facade.
Its `bitExactFloatTransport` descriptor maps Float32 to `uint32` and Float to
`uint64`; the facade reinterprets those bits inside Wasm, so JavaScript never
coerces them through `number`.
The source checks additionally execute Lean 4.33's compiler-produced small
`Nat` literal, reconstruct a Unicode string and a list containing a natural
above the tagged-immediate range, then execute the list classifier through the
semantic `getTag` import. The natural-literal regression emits the captured
`tagged` binding without rewriting its final-impure types and returns `42` in
Node/V8.

The `source-pretty-format` fixture is the first standard-library algorithm in
this lane. It expands a monomorphic `Std.Format.prettyM` facade beside the
source entry, recursively internalizes compiler-visible helper declarations,
and exports the raw semantic ABI

```text
Format(tobject) × Nat(tobject) × Nat(tobject) × Nat(tobject) → String(object)
```

JavaScript therefore supplies ordinary Lean runtime handles for the format,
page width, indentation, and starting column; there is no second format AST or
high-level adapter. The fixture builds the normal `Format.text`,
`Format.nest`, `Format.line`, and `Format.append` heap graph and compares V8's
`"hello\n  world"` result with native `Std.Format.pretty` at width 12.
A companion invocation of the same Wasm module exercises all eight `Format`
constructors, both flattened and real line breaks, Unicode text, and a newline
embedded inside `Format.text`; V8 again compares with a native Lean oracle.

`call-pretty-format.mjs` demonstrates the consumer boundary using the
invocation-free module descriptor. It creates an empty `SemanticHost`,
instantiates the module once, allocates the eight ordinary Lean 4.33 `Format`
layouts directly in that heap, encodes their raw `tobject` handles, and calls
the same export repeatedly. The small constructor helpers describe only
runtime layout; they do not form a second AST. Run it after artifact generation
with:

```text
node call-pretty-format.mjs _build/source-pretty-format-module.wasm
```

`call-concrete-pretty-format.mjs` keeps that boundary equally low-level while
using the W6 concrete linear-memory representation. JavaScript writes the same
ordinary `Format` constructor layouts and packed bytes through `ConcreteHost`,
passes their physical `tobject` values directly to Wasm, and reads the returned
concrete Lean string. There is no format conversion layer or function-specific
adapter:

```text
node call-concrete-pretty-format.mjs _build/source-pretty-format-module.wasm
```

The first compiler-produced W7 migration runs the identical captured final
LCNF through a checked symbolic link step: every semantic `getTag` call is
rewritten to the Wasm-resident `fir_getTag` helper, one-page memory is defined
and exported, and the concrete client attaches to that memory before creating
raw `Format` values. It retains the other function imports while removing
exactly the one `getTag` import:

```text
node check-resident-pretty-format.mjs \
  _build/source-pretty-format-module.wasm \
  _build/source-pretty-format-resident-get-tag.wasm \
  _build/source-pretty-format-resident-runtime.wasm \
  _build/source-pretty-format-resident-projections.wasm \
  _build/source-pretty-format-resident-closure-projections.wasm \
  _build/source-pretty-format-resident-closure-matches.wasm \
  _build/source-pretty-format-resident-allocator.wasm \
  _build/source-pretty-format-resident-constructors.wasm \
  _build/source-pretty-format-resident-naturals.wasm \
  _build/source-pretty-format-resident-partial-applications.wasm \
  _build/source-pretty-format-resident-setters.wasm \
  _build/source-pretty-format-resident-increments.wasm \
  _build/source-pretty-format-resident-releases.wasm \
  _build/source-pretty-format-trace-resident-releases.wasm \
  _build/source-pretty-format-trace-resident-tag-setters.wasm \
  _build/source-pretty-format-resident-cache.wasm \
  _build/source-pretty-format-trace-resident-cache.wasm \
  _build/source-pretty-format-resident-numeric.wasm \
  _build/source-pretty-format-trace-resident-numeric.wasm \
  _build/source-pretty-format-resident-big-numeric.wasm \
  _build/source-pretty-format-trace-resident-big-numeric.wasm \
  _build/source-pretty-format-resident-string.wasm \
  _build/source-pretty-format-trace-resident-string.wasm \
  _build/source-pretty-format-resident-closed.wasm \
  _build/source-pretty-format-trace-resident-closed.wasm \
  _build/source-pretty-format-trace-resident-naturals.wasm
node call-concrete-pretty-format.mjs \
  _build/source-pretty-format-resident-get-tag.wasm
```

Node and the browser exercise the same native-oracle strings, all eight raw
Lean 4.33 `Format` constructors, Unicode, line behavior, repeated calls, and
module-owned memory. This is an incremental generation result, not the final
zero-function-import W7 artifact or a proof that the linked helper implements
the W6 semantic contract.

The next resident-runtime artifact adds `fir_isShared` without changing final
LCNF, removes the one remaining `isShared` import, and executes through the
same low-level client:

```text
node call-concrete-pretty-format.mjs \
  _build/source-pretty-format-resident-runtime.wasm
```

The import audit therefore records the monotonic closure
`351 → 350 → 349`: baseline, resident `getTag`, then resident
`getTag + isShared`.

The next retained artifact internalizes the exact eight read projections
reachable from this `prettyM`: four typed object-slot reads and four packed
`UInt8` reads. It preserves final LCNF byte-for-byte, exports each low-level
helper, and reduces function imports from 349 to 341:

```text
node call-concrete-pretty-format.mjs \
  _build/source-pretty-format-resident-projections.wasm
```

The typed `i32.load8_u` compatibility surface remains independently validated
in the binary encoder and Talos adapter. During this slice,
`FIR-BUG-wasm-none-value-producing-if-encoding` found and fixed a validator
gap: because the binary encoder emits empty-block `if` instructions, the
symbolic validator now rejects reachable arms that change the operand stack.
Projection helpers keep guarded loads stack-neutral through typed locals.
This closes generation readiness for these descriptors, not the later W6
proof that the physical reads implement their semantic contracts.

The closure-capture checkpoint shares helpers by physical slot and result kind.
Compiler-produced call sites still carry their full function, arity, fixed
count, and result descriptor; W6's related-state precondition is responsible
for showing that a successful semantic projection reaches the corresponding
physical slot. The linked artifact removes all 87 `closureProj` imports,
exports twelve low-level helpers, preserves final LCNF, and executes the same
raw `Format` corpus:

```text
node call-concrete-pretty-format.mjs \
  _build/source-pretty-format-resident-closure-projections.wasm
```

Closure target IDs are now an explicit module contract rather than an
accidental consequence of the remaining import order. Every descriptor carries
the duplicate-free `closureDispatch` array generated in first-use order;
resident linking preserves it even after closure imports disappear, and the
concrete host uses it for allocation. On the proof side, this is the concrete
table to which W6's `RefinementWitness.closureDispatch` must be related. A
future table-layout change therefore remains a shared-contract change rather
than a generation-only rewrite.

Closure capture-layout IDs follow the same rule. The duplicate-free
`closureDescriptors` array is retained independently of runtime imports, so a
resident `partialApply` helper can continue writing the exact descriptor ID
into header word `aux3` after all `partialApply` imports disappear. The
compiler-produced `prettyM` module currently carries 14 rows. Consumers pass
the manifest table to `ConcreteHost`; W6's
`RefinementWitness.closureDescriptors` relates to this exact retained table.

The closure-matching retained audit is
`351 → 350 → 349 → 341 → 254 → 177` function imports. That checkpoint
internalizes all 77 `closureMatches` calls:

```text
node call-concrete-pretty-format.mjs \
  _build/source-pretty-format-resident-closure-matches.wasm
```

Each exported matcher compares the stable target ID, total arity, and fixed
capture count stored in the closure header. False candidates remain false;
recognized non-heap, misaligned, dead, and non-closure inputs trap. The
remaining 177 imports are 87 partial applications, 23 constructors, 20 cache
initializations, 20 externals, and 27 literal/mutation/reference-count
operations. The later W6 theorem still has to relate these physical comparisons
to semantic `closureMatches` on related states.

The next retained checkpoint keeps that 177-import frontier unchanged and
installs the resident heap owner. Its initialized mutable global starts at
byte 1024; allocation rejects sub-header, unaligned, and overflowing sizes,
grows the module-owned memory by Wasm pages, and returns the prior frontier.
The module also exports a monotone frontier handoff and typed raw stores so
callers can construct values without a high-level adapter:

```text
node call-concrete-pretty-format.mjs \
  _build/source-pretty-format-resident-allocator.wasm
```

The standalone allocator probe covers invalid inputs, page-crossing growth,
byte-exact stores, Wasm bounds traps, zero imports, Node, Chrome, and Talos
adaptation. The linked `prettyM` still invokes JavaScript for its remaining
runtime families; this checkpoint establishes heap ownership before those
families are internalized.

The next retained checkpoint internalizes all 23 text-frontier constructor
allocations through that allocator, preserves the captured final LCNF, and
reduces imports from 177 to 154:

```text
node call-concrete-pretty-format.mjs \
  _build/source-pretty-format-resident-constructors.wasm
```

Empty constructors use their tagged immediate representation. Nonempty
constructors zero the complete aligned allocation, install the frozen header,
copy typed fields, and return the raw object word. During the temporary
mixed-runtime phase, `module-client.mjs` synchronizes the monotone resident and
host frontiers at each remaining JavaScript import boundary; this bridge does
not add an ABI and becomes inactive at zero function imports. The full retained
audit is now `351 → 350 → 349 → 341 → 254 → 177 → 177 → 154`.

The following independent checkpoint internalizes the two supported
immediate-Natural literals in text `prettyM`, preserving the captured LCNF and
reducing imports from 154 to 152:

```text
node call-concrete-pretty-format.mjs \
  _build/source-pretty-format-resident-naturals.wasm
```

Larger naturals remain fail-closed imports until their big-natural allocator
lands. The standalone literal artifact already checks the resident UTF-8
String allocator, but `FIR-BUG-wasm-none-resident-import-location-registry`
requires String linking to wait until its remaining JavaScript consumers are
resident. The styled facade contains two additional event-kind naturals, so
its checkpoint moves from 157 to 153 imports while preserving the exact
native-oracle event stream. The full text audit is now
`351 → 350 → 349 → 341 → 254 → 177 → 177 → 154 → 152`.

The next retained checkpoint internalizes every retained `partialApply`
operation. Operations with the same typed capture/result shape share one
allocator helper; call sites supply the stable dispatch ID and arity, while
the helper retains the statically checked descriptor and fixed count. Each
helper allocates through the resident frontier, zeroes the complete aligned
closure object, copies typed capture slots, and returns the raw object word:

```text
node call-concrete-pretty-format.mjs \
  _build/source-pretty-format-resident-partial-applications.wasm
```

The current Lean 4.33 text facade carries 131 semantic partial applications,
which collapse to 37 typed helpers and advance its frontier to 65 imports; the
exact-event styled facade advances to 66. Both preserve final LCNF and the
complete retained closure tables. The standalone fixture checks i32 and i64
captures plus bit-exact `Float32` and `Float` storage in the same eight-byte
slots. It also gives two empty/object calls different target IDs and arities,
proving that a shared helper preserves call-site metadata.

The following checkpoint internalizes all direct constructor mutations:
seven `objectSet` plus four `scalarSet` operations in the text facade, and ten
total setters in the exact-event facade. The checked helpers validate the
resident constructor header and its object/scalar bounds before writing, while
leaving ownership changes to the adjacent explicit reference-count operations:

```text
node call-concrete-pretty-format.mjs \
  _build/source-pretty-format-resident-setters.wasm
```

Final LCNF and both retained closure tables remain byte-identical. Text
`prettyM` advances from 65 to 54 imports, while styled `prettyM` advances from
66 to 56. The text audit is now
`351 → 350 → 349 → 341 → 254 → 177 → 177 → 154 → 152 → 65 → 54`.

The next independent checkpoint internalizes all four nonrecursive `inc`
operations in each facade. Checked direct immediates and persistent promoted
tags are no-ops; unchecked tagged representations trap; ordinary persistent
objects remain unchanged; and nonpersistent live heap counts are updated only
when the addition does not overflow:

```text
node call-concrete-pretty-format.mjs \
  _build/source-pretty-format-resident-increments.wasm
```

Final LCNF and both retained closure tables remain byte-identical. Text
`prettyM` advances from 54 to 50 imports, while styled `prettyM` advances from
56 to 52. The text audit is now
`351 → 350 → 349 → 341 → 254 → 177 → 177 → 154 → 152 → 65 → 54 → 50`.

The following checkpoint internalizes the five distinct recursive `dec`
operations plus nonrecursive `delete` in each facade. A shared Wasm helper
marks a count-one parent released before recursively visiting constructor
object slots or the object-like captures selected by the retained closure
descriptor table. Checked immediate and promoted-tag lanes remain no-ops;
unchecked lanes, stale headers, underflow, unknown or mismatched descriptors,
and cycles trap:

```text
node call-concrete-pretty-format.mjs \
  _build/source-pretty-format-resident-releases.wasm
```

Final LCNF, closure dispatch, and closure descriptors remain byte-identical.
Text `prettyM` advances from 50 to 44 imports, while styled `prettyM` advances
from 52 to 46. The text audit is now
`351 → 350 → 349 → 341 → 254 → 177 → 177 → 154 → 152 → 65 → 54 → 50 → 44`.

The next checkpoint is deliberately styling-only. Plain-text `prettyM` has no
constructor-tag write and remains at 44 imports. Exact-event `prettyM` has one
fixed `setTag 1` operation; the guarded resident helper removes it, preserves
final LCNF and both closure tables, and advances the styled facade from 46 to
45 imports.

The following checkpoint internalizes lazy-cache publication. Plain `prettyM`
has 20 distinct `cacheSet` operations and styled `prettyM` has 21. A shared
recursive helper marks each reachable constructor field and statically
object-like closure capture persistent before the generated miss path stores
the same physical lane in its existing Wasm global. Mark-before-descend makes
cycles and sharing terminate; canonical freed children are ignored, while
malformed live/dead headers and unknown closure descriptors trap. Both facades
now have 24 function imports, with final LCNF and both closure tables unchanged.
The text audit is now
`351 → 350 → 349 → 341 → 254 → 177 → 177 → 154 → 152 → 65 → 54 → 50 → 44 → 24`.

The next checkpoint internalizes the ten Nat/Int declarations reachable from
`prettyM`: `Nat.add`, `Nat.sub`, the three Nat decisions, `Int.ofNat`,
`Int.natAbs`, `Int.add`, `Int.sub`, and `Int.decLt`. The resident helpers cover
canonical wasm32 immediates plus canonical one-limb W6 Natural/Integer
objects, preserving signed transitions and 64-bit magnitudes. Overflow and
multi-limb inputs trap rather than wrap; recursive limb arithmetic remains a
follow-up before this helper family can claim an unbounded contract. Plain and
styled artifacts both advance from 24 to 14 function imports without changing
final LCNF or closure metadata. The text audit is now
`351 → 350 → 349 → 341 → 254 → 177 → 177 → 154 → 152 → 65 → 54 → 50 → 44 → 24 → 14`.

The versioned arbitrary-precision checkpoint keeps those stable one-limb
exports for W6 proof work while redirecting compiler-generated calls to a
second helper family. It validates and operates on canonical immediate,
promoted, and arbitrary-limb W6 Natural/Integer values with 64-bit
little-endian limbs. Node and browser clients cover carry growth, borrow
collapse, signed cancellation, comparison, and 256–384-bit results in the
standalone, linked plain/styled, two-import String, and final zero-import
artifacts. This is a capability expansion at the same 14-import frontier and
does not alter final LCNF or closure metadata.

The arbitrary-precision limb walkers now use structured Wasm loops rather
than recursive helper calls. Their stack usage is therefore independent of
the represented magnitude while the helper signatures and W6 layouts remain
unchanged. The standalone acceptance corpus exercises equality, carry growth,
borrow propagation, and Nat-to-Int copying at 8,192 limbs; the production
Node/Chrome adapter renders a tagged and nested Format using Nat/Int values at
the same limb depth and checks the exact styled trace.

The next checkpoint internalizes all eight UTF-8 String declarations reachable
from `prettyM` and then its four String literals. The helpers consume and
produce the concrete W6 String layout directly; Natural byte positions and
results go through the resident one-limb numeric surface. Standalone and linked
Node/Chrome tests cover Unicode append/pushn, byte-versus-character position
conversion, valid and invalid extraction boundaries, `next`, and literal
allocation. Plain and styled artifacts advance from 14 to 2 function imports
without changing final LCNF or closure metadata. The remaining imports are the
two unreachable panic/inhabited fallbacks. The text audit is now
`351 → 350 → 349 → 341 → 254 → 177 → 177 → 154 → 152 → 65 → 54 → 50 → 44 → 24 → 14 → 2`.

The original final checkpoint replaced those two failure-only declarations
with exported resident traps, removing the last host dependency. Plain and
styled artifacts therefore advanced from 2 to 0 function imports. The text
audit was
`351 → 350 → 349 → 341 → 254 → 177 → 177 → 154 → 152 → 65 → 54 → 50 → 44 → 24 → 14 → 2 → 0`.

The generic inhabited declaration has since left that fallback surface.
Source capture compiles the real `instInhabitedOfMonad._redArg` body, while
the resident fallback module retains only the `panicCore` trap. A reachable
native/LCNF/zero-import-Wasm probe exercises the generic dictionary path; the
standalone fallback check now asserts exactly one resident panic policy.

For a reproducible handoff to another agent, `package-pretty-format.sh`
uses the native `fir-prettyM-artifact` generator to elaborate the styled facade
in `FirWasmPrettyTraceExample.lean`, compile only the final resident module,
and prepare a self-contained copy of the Wasm-resident runtime, production browser adapter,
raw-layout smoke client, descriptor, final LCNF, checksums, and capability
metadata. The
canonical `_build/prettyM-current` symlink is moved only after its immutable
release has passed the checksum and smoke gates:

```text
./package-pretty-format.sh
cd _build/prettyM-current
node smoke.mjs
```

The default artifact check uses the same final-only native path for both plain
and styled facades. The historical checkpoint-by-checkpoint generation remains
available as the explicit slow acceptance mode
`FIR_PRETTYM_EXHAUSTIVE_CHECKPOINTS=1 bash integration/talos/artifact/check.sh`.
Browser acceptance consumes every intermediate checkpoint and therefore
requires that exhaustive mode; `check.sh` rejects `FIR_BROWSER` without it
instead of reusing ignored `_build` products from an earlier revision.

The raw Wasm ABI remains explicitly experimental and unversioned. Its module
owns its memory and allocator and has zero imports while preserving the exact
`MonadPrettyFormat` output/newline/start-tag/end-tags event stream. The
browser adapter separately declares versioned API, compact `Std.Format` input,
and ownership capabilities in `BUILD.json`. It validates and measures the
input, performs one bulk resident allocation, constructs the Lean 4.33 raw
graph directly in module memory, synchronizes the monotone frontier across
repeated calls, decodes the styled `PrettyTrace`, and reports phase timings.
The plain rendered `String` remains available as the trace's text projection.
Its resident String byte walkers use structured Wasm loops, so their call-stack
usage is independent of String size. Node and the Chrome Worker exercise this
adapter as well as the raw client, compare the exact event stream with the
native Lean 4.33 oracle, render exactly 1 MiB of UTF-8 text while requiring
module-memory growth, and make 32 additional calls on the same synchronized
frontier.

The invocation-bearing coverage artifact exercises the same export after its
ordinary `Format` graph has crossed the initial-runtime manifest boundary:

```text
node call-concrete-pretty-format-invocation.mjs \
  _build/source-pretty-format-coverage.wasm
```

`module-client.mjs` is the transport-neutral loading boundary. Its core entry
accepts Wasm bytes, the parsed invocation-free descriptor, and a caller-owned
semantic ABI host; `fetchModuleArtifact` obtains the first two inputs through
the web-standard Fetch API. `node-module-client.mjs` is the small filesystem
wrapper that creates the repository's `SemanticHost`. Both return the selected
low-level exported function and deliberately avoid creating source-language
values or a function-specific API. For non-floating signatures this is
`manifest.entry`. For floating signatures the loader validates and selects the
integer-lane entry in `bitExactFloatTransport`, failing closed on missing,
unknown, or mismatched capability fields. The caller continues to allocate
runtime values in the host and uses the shared manifest codecs rather than
performing JavaScript floating-point conversion.

Hosts providing both `beginGuestCall` and `endGuestCall` receive a frozen
instance facade whose every callable export, including helpers and the selected
entry, runs balanced lifecycle hooks. Function arity and memory/global identity
are preserved. Hosts providing neither hook retain their raw-instance contract;
a partial hook pair is rejected. The concrete invocation runners, validation
consumer and browser worker also use `manageModuleInstance` for their supported
calls. The facade deliberately exposes no raw WebAssembly.Instance escape.

For ConcreteHost resident modules, constructor descriptors are authoritative
only during a host phase. Every managed guest/host transition discards constructor
provenance, because resident release/reuse is not visible through the monotonic
frontier. The next host observation derives the current object-slot kinds from
the physical constructor. This is an explicit validity boundary, not inferred
allocator generations. Within a host phase, a separate recorded layout and
descriptor snapshot reject descriptor or live-layout corruption; known kinds
retain exact ABI decoding. Bounds, liveness, field extent, ownership, cache
publication and recursive persistence checks remain independent of expiration.
Nested guest -> import -> guest reentry and throws restore the prior phase.

Standalone `resident-*-client.mjs` engine probes that instantiate raw modules,
write synthetic headers or compare raw reference modules are physical diagnostic
tests, outside the managed metadata contract. They must not claim host allocation
provenance across raw guest execution. Supported module/invocation consumers use
the managed boundary; raw memory/global access remains available for transport
and explicit corruption controls. `test-concrete-lifecycle.mjs` and the two
public-helper descriptor regressions cover the supported contract.

For a fetch-capable JavaScript environment with a compatible semantic host:

```js
const { manifest, entry } = await fetchModuleArtifact("module.wasm", { host });
const physicalArgument =
  encodeManifestArgument(host, manifest, 0, semanticArgument);
const physicalResult = entry(physicalArgument);
const result = decodeManifestResult(host, manifest, physicalResult);
```

The shipped semantic host and Format external registry are also free of Node
built-ins. `fetch-pretty-format.mjs` therefore runs the same raw-layout and
cache-reuse checks as the Node client inside a module Web Worker. The permanent
headless-browser/worker regression is opt-in so the normal artifact lane does
not require a proprietary browser package:

```text
./browser-check.sh google-chrome
FIR_BROWSER=google-chrome ./check.sh
```

The initial browser validation used Google Chrome 150.0.7871.114. Chrome is
not added to the repository's required tooling; any compatible headless
Chromium-family executable may be passed explicitly.

The browser lane also consumes the validation harness's shared semantic-Wasm
product bundle rather than rebuilding or renaming case artifacts. The Node
adapter and browser Worker share `scripts/wasm_validation_case.mjs` for ABI
argument checking, module import/export checking, result normalization, and
effect projection. The Worker fetches `matrix.json`, `corpus.json`, and each
case-bound manifest/module, verifies every product digest with Web Crypto,
executes every selected case, and compares each observation with the
canonical Node/V8 result from that same run. Generate the products and run the
standalone browser check with:

```text
make -C ../../.. validate-v8
./browser-validation-check.sh google-chrome
```

Setting `FIR_BROWSER` on `check.sh` runs both the reusable `prettyM` Worker and
the complete shared-product Worker. It also materializes the live-oracle
artifact corpus under `_build`, then runs the same `CONCRETE_FIXTURES`,
`DEFAULT_EXTERNAL_FAULTS`, `EXPECTED_CONCRETE_FAULTS`, and
`CONCRETE_SOURCE_PROBES` inventories used by Node through a third Worker. The
shared-product Worker independently executes every nonblocked validation
product through the concrete host after its semantic execution and verifies
the exact blocked-case inventory.

A repository-local alternate validation directory can be supplied as the
second argument for focused semantic-product runs. After a browser-enabled
artifact check, the concrete Worker can be rerun directly with:

```text
./browser-concrete-check.sh google-chrome _build/concrete-corpus
```

The client also retains the focused expected-failure regression for
`FIR-BUG-impure-none-cached-heap-persistence`. A longer standalone group reads
a cached heap `SpaceResult` after shared FIR cache semantics have allowed it to
be reused and released. Fixing that requires one coordinated persistence
transition in the FIR interpreter, semantic host, and W6 refinement; this lane
does not hide the discrepancy with a V8-only repair.

Lean 4.33 initially exposes 23 helper declarations outside the raw local
closure because primitives and compiler-generated specializations are emitted
as external LCNF declarations. Recursive source internalization leaves 20
actual declaration-level runtime primitives. The manifest contains more
imports because semantic heap, closure, and call operations receive distinct
metadata-bearing import identities; those are instances of the frozen
semantic runtime ABI, not additional source helpers. This artifact is linked
without panic reports, so its unreachable `panicCore` path is a resident trap;
it is asserted absent from every successful execution trace. The generic monadic inhabited helper is ordinary
source-compiled Lean code, not a failure policy.
