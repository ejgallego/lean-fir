---
id: FIR-BUG-wasm-none-32-byte-freed-blocks-not-reused
status: fixed
classification: compiler
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 9783432ed3a2cfe410bc6a86f8192b811d0890ed
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-30
reproduction: bugs/repro/Freed32ByteBlockLeak.lean
regression: integration/talos/artifact/resident-allocator-client.mjs
---

# Summary

The resident Wasm32 allocator (`fir_heap_recycle`) never links freed 32-byte
(0-payload) blocks—such as empty `Array`, `String`, and `ByteArray` headers
released after growing or dropping—onto any free list because the allocator
stores its intrusive `next` link at offset `headerBytes` (`32`) and therefore
discards every freed block with `allocationBytes < 36`, leaking 32 bytes
permanently per round for the life of the Wasm instance.

## Minimal reproduction

`bugs/repro/Freed32ByteBlockLeak.lean` builds a tier-1 ownership-checked,
`supportedProgram`-accepted Impure LCNF program and compiles it via
`Fir.Compiler.Contract.compileBinaryArtifact` to a closed `.wasm` binary
(`.deps/tmp/freed-32-byte-block-leak.wasm`, 8818 bytes) with five
self-tail-recursive countdown loops (`n : uint32 → uint32`):

- `arrayEmptyGrowDrop`: each round calls `Array.emptyWithCapacity 0` (32 bytes),
  grows it via `Array.push` (allocating a 40-byte array and retiring the old
  32-byte block via `retireTransferredArray` -> `fir_heap_recycle`), and drops
  the grown 40-byte array (`fir_dec_once` -> `fir_heap_recycle`).
- `arrayEmptyDropOnly`: each round allocates `Array.emptyWithCapacity 0`
  (32 bytes) and immediately drops it via `fir_dec_once` -> `fir_heap_recycle`.
- `stringEmptyGrowDrop`: each round allocates literal `""` (32 bytes), grows it
  via `String.push` (allocating a 40-byte string and releasing the 32-byte
  string), and drops the 40-byte string.
- `byteArrayEmptyGrowDrop`: each round calls `ByteArray.emptyWithCapacity 0`
  (32 bytes), grows it via `ByteArray.push` (allocating a 40-byte byte array
  and retiring the 32-byte block), and drops the 40-byte byte array.
- `arrayCap1PushDrop` (control): each round allocates `Array.emptyWithCapacity 1`
  (40 bytes), pushes in place (stays 40 bytes), and drops the 40-byte block.

`bugs/repro/freed-32-byte-block-leak.mjs` runs each entry in V8 for
`N ∈ {100, 1000, 10000}` on a fresh instance (cold) and a second back-to-back
call on the same instance (warm), walks linear memory from initial to final
`fir_heap_frontier`, and inspects bucket heads at byte offsets `12` (32-byte
slot) and `16` (40-byte slot).

## Exact commands

```sh
export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
LEAN_NUM_THREADS=2 lake env lean --run bugs/repro/Freed32ByteBlockLeak.lean
node bugs/repro/freed-32-byte-block-leak.mjs
```

## Expected semantics

Every allocated object in a loop iteration is dead before the next iteration
starts. For long-running Wasm instances without arena rewind, exact-size
free-list recycling is expected to keep steady-state heap growth `O(1)` per
size class across repeated container allocate-grow-drop cycles, just as it
already does for `≥ 40`-byte blocks (`arrayCap1PushDrop` control: `0` bytes
warm delta).

## Actual behavior

Every freed 32-byte block is stamped canonically dead (`kind = 255`,
`flags = 0`, `refCount = 0`, `aux0..aux3 = 0`, `allocationBytes = 32`) and
passed to `fir_heap_recycle`, which validates the dead header and immediately
returns because `32 < minimumReusableAllocationBytes` (`36`):

- `Fir/Wasm/Emit/ResidentAllocator.lean:71-72`:
  `freeListLinkOffset := headerBytes` (`32`),
  `minimumReusableAllocationBytes := headerBytes + 4` (`36`).
- `Fir/Wasm/Emit/ResidentAllocator.lean:432-436` (`recycleFunction`):
  checks `allocationBytesLocal < 36` and executes `.ifElse [.ret] []` without
  writing to the bucket table.
- `Fir/Wasm/Concrete/SpecHeapReuse.lean:59-63`:
  `leastReusable := headerBytes + 4` (`36`), and
  `ReleasedBlockIndex.free` only prepends `⟨a, hdr.allocationBytes.toNat⟩` when
  `leastReusable ≤ hdr.allocationBytes.toNat`.
- `integration/talos/FirTalos/Resident/FreeLists.lean:30,56-62`:
  `linkAt b := UInt32.ofNat (b.address.value + headerBytes)` and
  `FreeLists.least : ∀ b ∈ blocks, leastReusable ≤ b.bytes` (line `60`).

The zero-payload objects that emit `allocationBytes = 32` are:

- Empty `Array` (`capacity = 0`): `Fir/Wasm/Concrete/Layout.lean:417-418`
  (`residentArrayAllocationBytes 0 = align8 32 = 32`),
  `Fir/Wasm/Emit/ResidentArray.lean:471-511,549-564,992-995`, retired on grow
  by `retireTransferredArray` (`ResidentArray.lean:1066-1093`) or on drop by
  `ResidentRelease.releaseHeaderBody` + `finishReleaseBody`
  (`Fir/Wasm/Emit/ResidentRelease.lean:69-99,120-124`).
- Empty `String` (`""` or capacity 0): `Fir/Wasm/Emit/ResidentString.lean:286-315,375-443`
  (`expectedAllocationFunction 0 = 32`) and `Fir/Wasm/Emit/ResidentLiteral.lean:182-205`
  (`stringFunction` for `""` gives `align8 (32 + 0) = 32`).
- Empty `ByteArray` (`capacity = 0`): `Fir/Wasm/Emit/ResidentByteArray.lean:244-273,322-375,495-516`
  (`expectedAllocationFunction 0 = 32`).
- Any 0-field heap constructor (`ConstructorLayout.ofInfo` with
  `size = usize = ssize = 0`, `Layout.lean:457-468`) or 0-capture closure
  (`ClosureLayout.ofCaptures #[]`, `Layout.lean:516-520`), if allocated on the
  heap.

## Proof or differential evidence

Measured in V8 (`node v24.24.0`) on `.deps/tmp/freed-32-byte-block-leak.wasm`
(initial `fir_heap_frontier = 66568`, bucket-32 head at byte offset `12`,
bucket-40 head at byte offset `16`):

| Entry | Rounds `N` | Initial frontier | Final frontier (cold) | Cold delta (bytes) | Warm delta (bytes) | Dead 32B blocks (cold) | Dead 40B blocks (cold) | Live blocks | `freeHead32` | `freeHead40` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `arrayEmptyGrowDrop` | 100 | 66568 | 69808 | 3240 | 3200 | 100 | 1 | 0 | 0 | 66600 |
| `arrayEmptyGrowDrop` | 1000 | 66568 | 98608 | 32040 | 32000 | 1000 | 1 | 0 | 0 | 66600 |
| `arrayEmptyGrowDrop` | 10000 | 66568 | 386608 | 320040 | 320000 | 10000 | 1 | 0 | 0 | 66600 |
| `arrayEmptyDropOnly` | 100 | 66568 | 69768 | 3200 | 3200 | 100 | 0 | 0 | 0 | 0 |
| `arrayEmptyDropOnly` | 1000 | 66568 | 98568 | 32000 | 32000 | 1000 | 0 | 0 | 0 | 0 |
| `arrayEmptyDropOnly` | 10000 | 66568 | 386568 | 320000 | 320000 | 10000 | 0 | 0 | 0 | 0 |
| `stringEmptyGrowDrop` | 100 | 66568 | 69808 | 3240 | 3200 | 100 | 1 | 0 | 0 | 66600 |
| `stringEmptyGrowDrop` | 1000 | 66568 | 98608 | 32040 | 32000 | 1000 | 1 | 0 | 0 | 66600 |
| `stringEmptyGrowDrop` | 10000 | 66568 | 386608 | 320040 | 320000 | 10000 | 1 | 0 | 0 | 66600 |
| `byteArrayEmptyGrowDrop` | 100 | 66568 | 69808 | 3240 | 3200 | 100 | 1 | 0 | 0 | 66600 |
| `byteArrayEmptyGrowDrop` | 1000 | 66568 | 98608 | 32040 | 32000 | 1000 | 1 | 0 | 0 | 66600 |
| `byteArrayEmptyGrowDrop` | 10000 | 66568 | 386608 | 320040 | 320000 | 10000 | 1 | 0 | 0 | 66600 |
| `arrayCap1PushDrop` (control) | 100 | 66568 | 66608 | 40 | 0 | 0 | 1 | 0 | 0 | 66568 |
| `arrayCap1PushDrop` (control) | 1000 | 66568 | 66608 | 40 | 0 | 0 | 1 | 0 | 0 | 66568 |
| `arrayCap1PushDrop` (control) | 10000 | 66568 | 66608 | 40 | 0 | 0 | 1 | 0 | 0 | 66568 |

In every grow-drop scenario, the single 40-byte grown block at address `66600`
is recycled into `freeHead40` and reused `N - 1` times on the cold call and all
`N` times on the warm call, whereas every 32-byte empty container leaves a dead
unreachable block behind (`freeHead32 == 0`, cold delta `= 40 + 32 * N`, warm
delta `= 32 * N`, and `2 * N` dead 32-byte blocks after two calls).

## Semantic impact

This is **not** a functional soundness violation of the existing Tier-3 theorem
contract: `Fir.Compiler.Contract.heapBytes` (`Fir/Compiler/Contract.lean:436`)
is monotonic (freed cells remain charged in `heapBytes`), and
`SpecHeapReuse.ReleasedBlockIndex.free` explicitly models the `leastReusable = 36`
cutoff so the emitted allocator matches the hosted model.

However, it is a **permanent linear-memory leak** (`32` bytes per discarded
empty container) for every compiled Wasm32 loop or long-lived instance that
builds transient arrays (`#[]` / `Array.emptyWithCapacity 0`), strings (`""`),
or byte arrays (`ByteArray.empty`) and grows or drops them without an intervening
`fir_heap_rewind`. A tight loop creating and growing an empty container will
exhaust the 4 GiB Wasm32 address space after ~`1.34 × 10^8` iterations even
though live memory is `O(1)`.

## Classification and triage

Classified as `compiler` (owned jointly by Wasm Emitter & Resident Runtime and
Talos Proofs & Binary Linking). The behavior was originally documented as a
conservative choice in `Fir/Wasm/Emit/ResidentAllocator.lean:66-68`
("Header-only blocks have no such private lane and are conservatively excluded
from reuse"), before container workloads made empty-container churn common.

### Comparison of the two candidate repairs

#### Option (a): Minimum allocation size 40 bytes (`align8` floor ≥ 40, or ≥ 8-byte payload floor)

Raise the minimum allocated block size from `32` (`headerBytes`) to `40`
(`headerBytes + 8`) — either globally in `MemoryState.allocateObject` /
`align8` / all container & layout formulas, or specifically for empty
containers (`Array`, `String`, `ByteArray`) so every reusable allocation has
`allocationBytes ≥ 40 ≥ leastReusable (36)`.

- **Pros:**
  - Keeps the free-list layout, `freeListLinkOffset = 32`, `leastReusable = 36`,
    `validateCandidateBody`, `ResidentCache.canonicalFreedBody`,
    `Header.isCanonicalFreedAt`, `FreeLists`, `Own`, `Watched`, and all
    `FreeLists*` / `HostedRelease` / `LinkerAllocBlock` proofs completely
    unchanged!
  - `Contract.objectBytes` (`Fir/Compiler/Contract.lean:418-427`) *already*
    budgets ≥ 40 bytes for `.array #[]` (`48`), `.string ""` (`56`),
    `.byteArray #[]` (`48`), and 0-field `.ctor` (`40`); only 0-capture
    `.closure _ _ #[]` (`align8 32 = 32`) is below 40 in `objectBytes`.
  - If empty `String` / `Array` / `ByteArray` also expose the extra 8 bytes as
    initial spare capacity (e.g. `capacity = 2` for `Array`, `8` bytes for
    `String` / `ByteArray`), the first push avoids an immediate grow allocation
    altogether. (Note: `ResidentString.capacityFunction` at
    `ResidentString.lean:365-373` computes capacity directly as
    `allocationBytes - headerBytes`, so a 40-byte empty string *automatically*
    gets 8 bytes of spare capacity unless `capacityFunction` changes too!)
- **Cons:**
  - Permanently costs +8 bytes per *live* empty container (25% larger empty
    header footprint).
  - Changes the concrete physical layout contract across *every* container
    emitter, concrete runtime validator, and layout-exact binary proof — a wide
    blast radius across both `Fir/` and `integration/talos/FirTalos/` (and any
    JS boundary helpers/tests that assert `allocationBytes == align8 (32 + payload)`).
  - If done only for containers (not constructors/closures), any 0-field heap
    constructor or 0-capture closure still leaks 32 bytes; if done globally,
    `ConstructorLayout.ofInfo`, `ClosureLayout.ofCaptures`, and `objectBytes`
    for 0-capture closures must also change.

**Exact files / theorems affected by Option (a):**

- **`Fir/` (layout, contract, emitters, concrete proofs):**
  - `Fir/Wasm/Concrete/Layout.lean`: `residentArrayAllocationBytes` (line `417`),
    and if global: `ConstructorLayout.ofInfo` (`457`), `ClosureLayout.ofCaptures` (`516`).
  - `Fir/Wasm/Concrete/Memory.lean`: `MemoryState.allocateObject` (`681`,
    `align8 (headerBytes + payloadBytes)`).
  - `Fir/Wasm/Concrete/Runtime.lean`: `readResidentArrayOwnedReferences` (`773`),
    `readResidentArrayHeader` (`790`), `allocateResidentArray` (`867`),
    `allocateString` (`723`).
  - `Fir/Wasm/Emit/ResidentArray.lean`: `allocationBytesBody` (`471-511`),
    `allocateEmptyFunction` (`549-564`), `emptyWithCapacityFunction` / `mkEmptyFunction` (`992-995`).
  - `Fir/Wasm/Emit/ResidentString.lean`: `expectedAllocationFunction` (`286-315`),
    `capacityFunction` (`365-373`), `allocateCapacityFunction` (`375-433`),
    `validateFunction` (`317-355`).
  - `Fir/Wasm/Emit/ResidentLiteral.lean`: `stringFunction` (`182-205`, empty
    string literal `""`).
  - `Fir/Wasm/Emit/ResidentByteArray.lean`: `expectedAllocationFunction` (`244-273`),
    `validateFunction` (`275-311`), `allocateFunction` (`322-375`).
  - `Fir/Compiler/Contract.lean`: `objectBytes` (`418-427`, specifically `.closure`
    if global) & `Fir/Compiler/BlockRel.lean` (`21-38`, `BlockRel` / `BlockRel.charged`).
  - `Fir/Compiler/ArrayWriteHost.lean` (48 occurrences of `residentArrayAllocationBytes`),
    `Fir/Compiler/ContractProbes.lean`, `Fir/Compiler/LinkCoverage.lean`
    (emitted body validation proofs for `ResidentArray` / `ResidentString` / `ResidentByteArray`).
  - `Fir/Wasm/Concrete/` allocation proofs:
    `ArrayAllocationCorrectness.lean`, `ArrayHeapCorrectness.lean`,
    `ArrayMutationCorrectness.lean`, `StringAllocationCorrectness.lean`,
    `StringHeapCorrectness.lean`, `SpecHeapAlloc.lean`, `SpecHeapArray.lean`,
    `SpecHeapCanonicalAlloc.lean`, `SpecHeapCapacity.lean`,
    `FreshAllocationCorrectness.lean`, and (if global)
    `ConstructorAllocationCorrectness.lean`, `ClosureAllocationCorrectness.lean`,
    `SpecHeapCtor.lean`, `ResetReuseCorrectness.lean`, `SpecBridge.lean`.
- **`integration/talos/FirTalos/` (binary linking & container proofs):**
  - Array: `Binary/ArrayEmptyEntry.lean`, `Binary/ArrayEmptyRun.lean`,
    `Binary/ArrayEmptyFrame.lean`, `Binary/ArrayEmptyCapacity.lean`,
    `Binary/ArrayPushAlloc.lean`, `Binary/ArrayPushInit.lean`,
    `Binary/ArrayPushInput.lean`, `Binary/LinkerArrayWrite.lean`,
    `Binary/LinkerArrayWriteFull.lean`, `Binary/JointArrayWrite.lean`,
    `Binary/ExternalArrayHeader.lean`, `ConcreteArrayExternal*.lean`.
  - String: `Binary/StringAllocateExact.lean`, `Binary/StringAllocDispatch.lean`,
    `Binary/LinkerStringRead.lean`, `Binary/LinkerStringWrite.lean`,
    `Binary/LinkerStringPosRaw.lean`, `Binary/StringPosRawContract.lean`,
    `Binary/JointStringPosRawAlloc.lean`, `Binary/JointStringPosRawExtract.lean`,
    `Binary/JointStringSize.lean`, `Binary/LinkerLiteral.lean`.
  - ByteArray: `Binary/LinkerByteArray.lean`, `Binary/JointByteArraySizeAndReads.lean`.
  - Global (if constructors/closures included): `Binary/LinkerAllocCtor.lean`,
    `Binary/LinkerPartialApply.lean`, `HostedConstructors.lean`,
    `HostedClosureAllocation.lean`, `HostedResetReuse*.lean`.

#### Option (b): Store the free-list `next` link in an unused dead-header word (e.g. `headerAux3Offset = 28`)

Every freed block (`kind = 255`, `flags = 0`, `refCount = 0`) retains only
`kind` (word 0) and `allocationBytes` (word 3) as meaningful metadata; words
`aux0..aux3` (offsets 16, 20, 24, 28) are zeroed and unused while dead. Moving
`freeListLinkOffset` uniformly from `headerBytes` (`32`) to an unused header
word such as `headerAux3Offset` (`28`) reduces `minimumReusableAllocationBytes`
and `leastReusable` from `36` to `32` (`headerBytes`), making *every* valid
block (including 32-byte empty containers, 0-field constructors, and 0-capture
closures) reusable with zero layout change to any live object.

- **Pros:**
  - **Zero** extra bytes for live empty containers; preserves every live-object
    layout, `residentArrayAllocationBytes`, `expectedAllocationFunction`,
    `BlockRel`, `objectBytes`, and all JS/boundary object decoders untouched.
  - Universally fixes *every* 32-byte object kind (`Array`, `String`,
    `ByteArray`, 0-field constructors, 0-capture closures) in one place
    (the allocator / free-list layer).
  - Simplifies `recycleFunction` (removes the `< 36` early-return branch since
    `validateCandidateBody` already checks `headerBytes ≤ allocationBytes`),
    shrinks `Watched` (`FreeLists.lean:65-66`) to stay strictly inside the
    32-byte header `[b.address, b.address + 32)`, and makes `leastReusable = headerBytes`
    redundant with `DeadBlock.complete` / `Blocks.fits`.
- **Cons:**
  - Changes the canonical dead-block header contract: a linked dead block has a
    nonzero `aux3` word whenever it has a successor in its bucket chain.
  - Therefore `ResidentAllocator.validateCandidateBody`
    (`ResidentAllocator.lean:294-295`), `ResidentCache.canonicalFreedBody`
    (`ResidentCache.lean:156-160`), and `Header.isCanonicalFreedAt`
    (`Fir/Wasm/Concrete/Runtime.lean:908-916`) must stop requiring `aux3 == 0`
    on dead blocks (they still check `kind == 255`, `flags == 0`, `refCount == 0`,
    `aux0 == aux1 == aux2 == 0`, alignment, and bounds).
  - Requires updating `FreeLists`, `Own`, `Watched`, `linkAt`, `deadWords`, and
    the binary allocator-frame lemmas in `integration/talos/FirTalos/` that
    currently unfold `leastReusable = 36` or `(linkAt y).toNat = y.address.value + 32`.

**Exact files / theorems affected by Option (b):**

- **`Fir/` (allocator emitter, reuse model, persistence dead-header check, link coverage):**
  - `Fir/Wasm/Emit/ResidentAllocator.lean`: `freeListLinkOffset` (`71`: `32 → 28`),
    `minimumReusableAllocationBytes` (`72`: `36 → 32`), `validateCandidateBody`
    (`294-295`: drop `aux3 == 0` check), `reuseSearchBody` (`333,347`),
    `recycleFunction` (`433-436`: drop `< 36` branch, `443`), `manifest` (`566-567`),
    `#guard`s (`578-579`).
  - `Fir/Wasm/Concrete/SpecHeapReuse.lean`: `leastReusable` (`59`: `headerBytes + 4 → headerBytes`),
    `ReleasedBlockIndex.free` (`62-63`).
  - `Fir/Wasm/Emit/ResidentCache.lean`: `canonicalFreedBody` (`156-160`: check
    `aux0..aux2 == 0`, leaving `aux3` as the dead-block link lane).
  - `Fir/Wasm/Concrete/Runtime.lean` (`Header.isCanonicalFreedAt`, `908-916`) and
    `Fir/Wasm/Concrete/PersistenceCorrectness.lean` (`155-159`) if persistence
    dead-header checks are kept aligned with linked dead headers.
  - `Fir/Compiler/LinkCoverage.lean` (`5806-6100`: symbolic validation proofs
    for `validateCandidateBody`, `reuseSearchBody`, `recycleFunction`).
- **`integration/talos/FirTalos/` (free-list model, allocator proofs, `Own`/`Mirrors`/`StoreView` frame proofs):**
  - Core free-list layer:
    - `Resident/FreeLists.lean`: `linkAt` (`30`), `deadWords` (`37-38`),
      `DeadBlock` (`41-47`), `FreeLists` (`56-62`), `Watched` (`65-66`),
      `free_lists_frame`, `FreeLists.bounds` (`144-145`: `36 → 32`),
      `write_entry`, `write_link`, `FreeLists.unlink`, `FreeLists.push`,
      `pushed_bytes`.
    - `Resident/FreeListsSearch.lean`: `validateProgram` (`18-29`: drop
      `.load32 28, trap`), `candidateProgram` (`32-38`: `.load32 28` / `.store32 28`),
      `instructions_validate`, `reuseCandidateProgram_eq`, and search WP lemmas
      (`linkSum : word x + 28 = linkAt x`).
    - `Resident/FreeListsCode.lean`: `recycleProgram` (`328`: drop `< 36` guard,
      store link at `28`), `recycled` (`380`), `recycle_runs` (`385-448`).
    - `ConcreteResidentAllocator.lean` & `ConcreteResidentReleasedBlockReuse.lean`
      (`payloadLinkOffset_eq`, `minimumReusableAllocationBytes_eq`,
      `validateCandidateBody_eq`, `recyclerSource`).
  - Binary store-view & release / allocation frame consumers that unfold
    `leastReusable = 36`, `Own`, `Watched`, or `linkAt`:
    - `Binary/HostedView.lean` (`Own` `28-29`, `Mirrors` `32-40`, `Mirrors.own`),
    - `Binary/HostedRelease.lean` (`StoreView.push`, `StoreView.markDead`),
    - `Binary/HostedDelete.lean`, `Binary/HeldBlocks.lean` (`keeps_recycled`),
    - `Binary/ReleaseRecursion.lean`, `Binary/BinaryModel.lean` (`ReleasedBlocks`),
    - `Binary/LinkerAllocBlock.lean` (lines `367-478,807-828`),
    - `Binary/LinkerBox.lean` (lines `781-850,1098-1108,1974-2207`),
    - `Binary/LinkerLiteral.lean`, `Binary/LinkerAllocCtor.lean`,
    - `Binary/LinkerPartialApply.lean`, `Binary/LinkerNatAddSubAlloc.lean`,
    - `Binary/LinkerNatMulDiv.lean`, `Binary/JointNatAddSub.lean`,
    - `Binary/JointIntArith.lean`, `Binary/JointNatMul.lean`,
    - `Binary/ArrayPushInit.lean`, `Binary/ArrayPushCopy.lean`,
    - `Binary/ArrayPushRecycle.lean`, `Binary/LinkerArrayWrite.lean`,
    - `Binary/LinkerArrayWriteFull.lean`, `Binary/StringAllocDispatch.lean`,
    - `Binary/LinkerStringWrite.lean`, `Binary/LinkerByteArray.lean`,
    - `Binary/HostedClosureMatches.lean`, `Binary/ClosureRegionRelease.lean`,
    - `Binary/PanicReportFrame.lean`, `Binary/BinaryPureBridge.lean`,
    - `Binary/HelperStays.lean`, `Binary/CoreHelperStays.lean`,
    - `Binary/HostedCache.lean` / `Binary/MarkerLoop*.lean` (if `canonicalFreedBody` changes).

**Recommendation summary:** Option (b) (uniformly moving `freeListLinkOffset`
to `headerAux3Offset = 28`) has zero runtime memory overhead for live objects,
leaves every live-object layout and container proof untouched, fixes all
32-byte object kinds at once, and concentrates proof edits inside the
allocator/free-list framing lemmas (most of which only need `32 → 28` for
`linkAt` and `36 → 32` for `leastReusable`). Option (a) avoids changing the
dead-header contract (`aux3 == 0` stays intact for `validateCandidateBody` and
`canonicalFreedBody`), at the cost of +8 bytes on every live empty container
and touching the size/capacity formulas across all three container families
(plus constructors/closures if made universal).

## Workaround

Pre-size transient arrays/byte-arrays with nonzero initial capacity
(e.g. `Array.emptyWithCapacity 1`, which allocates 40 bytes and reuses cleanly,
as demonstrated by `arrayCap1PushDrop`), or periodically call
`fir_heap_rewind` between top-level calls when the host owns the arena boundary.

## Upstream tracking

none

## Resolution and regression

Fixed with option (b). The free-list link of a dead block is now its last
header word (`headerAux3Offset`, 28), and each block of at least 32 bytes is
reused. No live object changes its size or layout, and no trusted statement
changes. The sections above describe the state before the fix.

- `validateCandidateBody` and the persistence marker (`canonicalFreedBody`) no
  longer read this word in a dead block. The hosted model still has 0 there;
  `Own` in `Binary/HostedView.lean` leaves the word out of the memory relation.
- Every helper that allocates overwrites the word or clears the whole block.

`bugs/repro/freed-32-byte-block-leak.mjs` now requires bounded growth. For 100,
1000 and 10000 rounds the heap grows by 72 bytes in the three grow-and-drop
loops and by 32 bytes in `arrayEmptyDropOnly`; a second call adds 0 bytes.
`resident-allocator-client.mjs` checks the reuse of a chain of two 32-byte
blocks, and `resident-cache-client.mjs` checks that the marker accepts a dead
child that carries a link.
