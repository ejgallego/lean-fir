# ADR: Target WebAssembly Model — Pure Wasm32 (`bits32`) vs Wasm64 (`memory64`) vs `wasm32-lean64`

- **Status:** Accepted direction (maintainer sign-off, 2026-12-23; resolves Q5 in [lcnf-semantics-spec.md](lcnf-semantics-spec.md)).
- **Decision:** **Complete the Pure Wasm32 (`arch = .bits32` / `wasm32-lean32`) proof** (retiring the `wasm32-lean64` hybrid and declining Wasm64 `memory64`), **while designing the Final Impure LCNF semantics, `TypedImpureProgram`, and high-level compiler theorem infrastructure parametrically in `arch : WordSize` (`bits32` | `bits64`) and backend target** so the same infrastructure and theorems can be reused later to target **arm64** and **x86_64** 64-bit semantics.

---

## 1. Context: Why the Current Hybrid (`wasm32-lean64`) Hurts

Today, FIR uses a hybrid model (`Fir/Wasm/Concrete/Layout.lean:38-45`):
- **Pointers / object words:** `i32` (32-bit addresses, 31-bit immediate payload `≤ 2^31 - 1`).
- **`USize` & source semantics:** 64-bit (`USize : i64`, `semanticSlotBytes = 8`, `maxTaggedPayload = 2^63 - 1`, `UInt32` tagged).

This hybrid matches **neither** native 32-bit Lean (`wasm32-wasip1` / Emscripten, where `USize` is 32-bit and `UInt32` is heap-boxed) **nor** native 64-bit Lean (`x86_64`, where pointers hold 63-bit tagged immediates). It is the direct root cause of:
- The entire `PromotedTag` persistent-heap-natural machinery (`PromotedTagCorrectness.lean` 447 LOC + pervasive `isPromotedTag` checks across `Concrete/` and `FirTalos/`),
- Explicit 4-byte zero-padding proof obligations inside 8-byte pointer slots (`Memory.lean:121-139`),
- `FIR-BUG-wasm-none-usize-target-width-contract`, `promoted-tag-aliasing`, `promoted-natural-literal`, and `physicalValueRel_not_unique_for_promoted_tag`.

---

## 2. Fact-Based Comparison Across the Three Models

| Dimension | **Option A: Pure Wasm32 (`bits32`)** | **Option B: Pure Wasm64 (`memory64`)** | **Option C: Current `wasm32-lean64`** |
| --- | --- | --- | --- |
| **Talos interpreter & `Wp` readiness** | **100% native** (`Mem`, `Semantics`, `SmallStep`, `Wp/Atomic`, `Validate`). | **Capped at 4 GiB:** `Syntax`, `Semantics`, `SmallStep`, `Validate`, and `Wp/Atomic` have `.i64` branches, **but** `Mem` is `UInt32`-indexed, static `memarg.offset` / `pagesMin` / `pagesMax` / `DataSegment.offset` are `UInt32`, and `Module.memoryHardCap = 65536` (4 GiB) applies to `is64 = true` too. | **100% native** (uses `i32` memory + `i64` `USize`). |
| **FIR Binary encoder / decoder & validator** | **100% ready** (`Binary.lean`, `WasmBinaryDecoder.lean`, `Fir/Wasm/Validate.lean`). | **0% ready** (requires adding `0x04`/`0x05` limits, `u64` limits/memarg, `i64.const` data offsets, `i64` addr checks). | **100% ready**. |
| **`Fir/Wasm/Concrete/` (50f, 44.4k LOC)** | **Surgical simplification (~25–35% touched):** keeps `Word32`; deletes `PromotedTag`; `usizeBits` 64→32; `UInt32` heap-boxed; optional `semanticSlotBytes` 8→4 removes padding obligations. | **~75–90% rewrite (~35–42k LOC):** 48/50 files (1,299 hits) hardcode `Word32` / `wordModulus = 2^32`. | 0% rewrite, permanent `PromotedTag` tax. |
| **`FirTalos/` (122f, 205.3k LOC)** | **Surgical (~15–25% touched):** preserves all `Word32`/`.i32` pointer proofs; updates `ConcreteResidentUSize`, `ScalarBox`, `FixedWidth`, `Array`, and `USize`/`PromotedTag` slices. | **~60–80% rewrite (~120–165k LOC):** 63/122 files (189.7k LOC, 92.4%) depend on `Word32` or `.i32`/`UInt32`, including all 18 `ConcreteResident*.lean` files (41.9k LOC). | 0% rewrite. |
| **`Fir/Wasm/Emit/` (54f, 30.2k LOC)** | **Localized:** `ABI.lean`, `Lower.lean:2107`, `ResidentPlatform` (`64`→`32`), `ResidentUSize`, `ResidentScalarBox`, `ResidentFixedWidth`, `Array`/`ByteArray`/`String` `USize` lanes. | **~80–85% rewrite (36/54f, 25.8k LOC)** + JS hosts need `BigInt` addresses everywhere. | 0% rewrite. |
| **x86_64 LCNF capture (`compileEntry`)** | **Works cleanly today:** `System.Platform.getNumBits` is NOT constant-folded (stays an `@[extern]` call; verified in `ResidentPlatform.lean` & `Zip.Wasm.compressLevel1`), `CtorInfo`/`uproj`/`sproj` are already word-size parametric, and `integration/lcnf-c-wasm/` already compiles the exact same x86_64 `lean -c` output to `wasm32-wasip1` / Emscripten. Only `LitValue.usize` (`UInt64` in AST) wraps mod `2^32`. | **1-to-1 match** with host x86_64 Lean (`USize = 64`, `maxTagged = 2^63 - 1`, `UInt32` tagged). | Matches x86_64 `USize`, **diverges** from native Wasm32 (`lcnf-c-wasm`). |
| **Browser & Wasm engine reality** | Universal Wasm 1.0/2.0, fast 32-bit guard-page bounds checks, half pointer memory footprint, drop-in semantic match with `lcnf-c-wasm` (Emscripten/WASI). | Slower bounds checks in V8/SpiderMonkey/Wasmtime, BigInt JS boundary tax, lagging Safari/WebKit maturity, and still capped at 4 GiB in Talos. | Universal Wasm, non-standard Lean ABI. |

---

## 3. Decision & Consequences

1. **Source LCNF Semantics (`Fir/LeanIR/`):** Parameterize by `arch : WordSize` (`bits32` | `bits64`) per [lcnf-semantics-spec.md](lcnf-semantics-spec.md). FRO proves `Lean → Final Impure LCNF` parametrically in `arch` (or instantiates both).
2. **Primary FIR Wasm Backend Target:** **Pure Wasm32 (`arch = .bits32` / `wasm32-lean32`)**.
   - Completely eliminates `PromotedTag` (`maxTaggedPayload (.bits32) = 2^31 - 1 = maxImmediatePayload`).
   - Closes `FIR-BUG-wasm-none-usize-target-width-contract` and aligns FIR's native Wasm semantics with `integration/lcnf-c-wasm/` (`wasm32-wasip1` / Emscripten) and VIR.
   - Reuses ~75–85% of `FirTalos` and 100% of `Binary.lean` / `WasmBinaryDecoder.lean` / `Validate.lean`.
3. **Why NOT Wasm64 (`memory64`) now:** Rewriting ~180k–230k LOC of `Concrete` + `FirTalos` + `Emit` + `Binary` + JS hosts to target a Talos `memory64` model that is still capped at 4 GiB with `UInt32` internals gives negative ROI relative to Pure Wasm32. Moreover, 32-bit address space is ultimately not enough for full Lean anyway — the right 64-bit targets for Lean are **native `arm64` and `x86_64`**, not Wasm `memory64`.
4. **Migration Boundary:** Note that the current `Fir/Validation/Corpus.lean` (`#guard System.Platform.numBits == 64` and `USize` up to `2^64 - 1`) will need a clean `bits32` vs `bits64` split when FIR switches its executable Wasm backend from `wasm32-lean64` to `wasm32-lean32`.

---

## 4. Reusable Multi-Target Theorem Infrastructure (`wasm32`, `arm64`, `x86_64`)

Because 32-bit Wasm is a proving ground and browser target rather than the final 64-bit Lean target, FIR v2 strictly separates **target-independent compiler verification infrastructure** from **Wasm32-specific lowering**:

1. **Target-Independent Core (`Fir/LeanIR/` and future `Fir/Compiler/`):**
   - Final Impure LCNF operational semantics, `HeapWF`, `ExternalSpec.Admissible`, snapshot `ExternalEvent`, `Behaves`, and `Refines` — all parameterized by `arch : WordSize` (`bits32` | `bits64`).
   - `TypedImpureProgram arch` (static typing, non-recursive lexical `jp`, saturated `.fap` / `.pap` / `.fvar`, layout/ownership invariants) and FRO upstream composition contract.
   - Generic simulation & resource-budget combinators (`SourceFuel`, `SourceSafety`, `SourceMeter`, `ExternalReplay`, backward-from-forward determinism theorem, and a backend-agnostic `TargetBackend arch` / `CompileCorrect` theorem interface).
2. **Wasm32 Instantiation (`Fir/Wasm/`, `FirTalos/`):**
   - Instantiates the generic theorem interface at `arch = .bits32` against Talos Wasm32 + Wasm binary round-trip + resident linking, completing the end-to-end 32-bit proof cleanly without `PromotedTag`.
3. **Future 64-Bit Native Instantiations (`arm64`, `x86_64`):**
   - Instantiate the exact same `TypedImpureProgram .bits64`, `Behaves .bits64` / `Refines .bits64`, FRO upstream theorem, and simulation/budget combinators against formal `arm64` / `x86_64` machine semantics — avoiding any Wasm-specific coupling in the source semantics or top-level correctness theorem statements.
