import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { inflateRawSync } from "node:zlib";

import {
  decodeByteArray,
  decodeString,
  encodeByteArray,
  encodeString,
  sha256Hex,
} from "../wasm-runtime/fir-wasm-runtime.mjs";

/**
 * Declarative registry of FIR real-world Wasm32 examples.
 *
 * Every entry shares:
 *   - ONE parallel, mtime-cached Lean capture/linker (`integration/examples/ModuleLink.lean`)
 *   - ONE shared Wasm32 runtime/ABI library (`integration/wasm-runtime/fir-wasm-runtime.mjs`)
 *
 * Each entry transparently distinguishes `zero-import` complete runtime from
 * `diagnostic-frontier` (with an explicit `maxFrontierImports` ratchet so
 * regressions fail loudly and W7 progress is directly measurable).
 */

export const IN_REPO_EXAMPLES = Object.freeze([
  {
    id: "lean-json",
    description: "Lean.Json.parse + Lean.Json.compress (Parsec, Std.TreeMap, UTF-8 escaping)",
    entryModule: "Slices.JsonRoundtrip",
    entryName: "FirExamples.JsonRoundtrip.roundtripJson",
    wasmName: "lean-json.wasm",
    runtimeMode: "diagnostic-frontier",
    maxFrontierImports: 3,
    async verify(fir) {
      const entry = fir.exports["FirExamples.JsonRoundtrip.roundtripJson"];
      assert.equal(typeof entry, "function", "missing roundtripJson export");
      const cases = [
        { input: '{"z":1,"a":[true,false,null,"hello\\n\\u0009λ"]}', expected: 'ok:{"a":[true,false,null,"hello\\n\\u0009λ"],"z":1}' },
        { input: "  [ 0, -42, 12345678901234567890, 1.5e2 ]  ", expected: "ok:[0,-42,12345678901234567890,150]" },
        { input: '{"nested":{"k1":"v1","k0":[]}}', expected: 'ok:{"nested":{"k0":[],"k1":"v1"}}' },
        { input: '""', expected: 'ok:""' },
        { input: "{invalid json", expectedPrefix: "err:" },
      ];
      const results = [];
      for (const c of cases) {
        const run = fir.callRewound((exports) => {
          const arg = encodeString(exports, c.input, { persistent: false });
          const resPtr = entry(arg) >>> 0;
          return decodeString(new DataView(exports.memory.buffer), resPtr);
        });
        if (c.expected !== undefined) {
          assert.equal(run.result, c.expected, `lean-json mismatch for ${c.input}`);
        } else {
          assert(
            run.result.startsWith(c.expectedPrefix),
            `lean-json expected prefix ${c.expectedPrefix}, got ${run.result}`,
          );
        }
        results.push({ inputBytes: c.input.length, output: run.result, ms: Number(run.ms.toFixed(3)) });
      }
      return { casesPassed: results.length, results };
    },
  },
  {
    id: "fir-selfhost-encode",
    description: "Self-hosted Fir.Wasm.Emit.encode (symbolic validator + Wasm32 binary encoder)",
    entryModule: "Slices.SelfHostEncode",
    entryName: "FirExamples.SelfHostEncode.emitAddConstWasm",
    wasmName: "selfhost-encode.wasm",
    runtimeMode: "diagnostic-frontier",
    maxFrontierImports: 9,
    async verify(fir) {
      const entry = fir.exports["FirExamples.SelfHostEncode.emitAddConstWasm"];
      assert.equal(typeof entry, "function", "missing emitAddConstWasm export");
      const results = [];
      for (const k of [0, 7, 42, 0x12345678]) {
        const run = fir.callRewound((exports) => {
          const ptr = entry(k >>> 0) >>> 0;
          return decodeByteArray(new DataView(exports.memory.buffer), ptr);
        });
        const childBytes = run.result;
        assert(childBytes.byteLength > 8, `empty emitted Wasm for k=${k}`);
        const childMod = await WebAssembly.compile(childBytes);
        assert.equal(WebAssembly.Module.imports(childMod).length, 0);
        const childInst = await WebAssembly.instantiate(childMod, {});
        const got = childInst.exports.addK(100) >>> 0;
        assert.equal(got, (100 + k) >>> 0, `child addK(100) mismatch for k=${k}`);
        results.push({
          k,
          childWasmBytes: childBytes.byteLength,
          childSha256: sha256Hex(childBytes).slice(0, 16),
          got,
          ms: Number(run.ms.toFixed(3)),
        });
      }
      return { casesPassed: results.length, results };
    },
  },
  {
    id: "fir-selfhost-lower",
    description: "Self-hosted Fir.Wasm.lower + Fir.Wasm.Emit.encode (ImpureProgram -> Wasm32 in Wasm32)",
    entryModule: "Slices.SelfHostLower",
    entryName: "FirExamples.SelfHostLower.compileImpureBranchWasm",
    wasmName: "selfhost-lower.wasm",
    runtimeMode: "diagnostic-frontier",
    maxFrontierImports: 10,
    async verify(fir) {
      const entry = fir.exports["FirExamples.SelfHostLower.compileImpureBranchWasm"];
      assert.equal(typeof entry, "function", "missing compileImpureBranchWasm export");
      const results = [];
      for (const k of [0, 7, 42, 0x12345678]) {
        const run = fir.callRewound((exports) => {
          const ptr = entry(k >>> 0) >>> 0;
          return decodeByteArray(new DataView(exports.memory.buffer), ptr);
        });
        const childBytes = run.result;
        assert(childBytes.byteLength > 8, `empty emitted Wasm for k=${k}`);
        const childMod = await WebAssembly.compile(childBytes);
        assert.equal(WebAssembly.Module.imports(childMod).length, 0, "expected zero-import child Wasm");
        const childInst = await WebAssembly.instantiate(childMod, {});
        const got0 = childInst.exports.main(0) >>> 0;
        const got1 = childInst.exports.main(1) >>> 0;
        assert.equal(got0, k >>> 0, `child main(0) mismatch for k=${k}`);
        assert.equal(got1, (k + 100) >>> 0, `child main(1) mismatch for k=${k}`);
        results.push({
          k,
          childWasmBytes: childBytes.byteLength,
          childMain0: got0,
          childMain1: got1,
          ms: Number(run.ms.toFixed(3)),
        });
      }
      return { casesPassed: results.length, results };
    },
  },
  {
    id: "bv-bitblast",
    description: "Lean 4 bv_decide BitVector bit-blaster (!((x+y)+z == x+(y+z)) -> AIG -> Tseitin CNF -> DIMACS)",
    entryModule: "Slices.BvBitblast",
    entryName: "FirExamples.BvBitblast.bitblastAddAssocDimacs",
    wasmName: "bv-bitblast.wasm",
    runtimeMode: "diagnostic-frontier",
    maxFrontierImports: 3,
    async verify(fir) {
      const entry = fir.exports["FirExamples.BvBitblast.bitblastAddAssocDimacs"];
      assert.equal(typeof entry, "function", "missing bitblastAddAssocDimacs export");
      // Exact byte-for-byte SHA-256 oracle hashes from native Lean 4.37.1.
      const cases = [
        { width: 2, header: "p cnf 54 72", bytes: 816, sha256: "9f58b1e06c32b10cba2b8c1c3cd1962f4fdfda5c1be6d6eeebfc95e6d45bf046" },
        { width: 4, header: "p cnf 124 222", bytes: 2562, sha256: "7df7cb11dd90fe5b37e64a97f68e766802c3597ec6922916366b3912441f2967" },
        { width: 8, header: "p cnf 264 522", bytes: 6645, sha256: "8107a955fc4bbea76bb9d3139709624c24c934b3369bb1e04789417a1d63d7a7" },
        { width: 16, header: "p cnf 544 1122", bytes: 14966, sha256: "810d814774be0ee5307e68c2170fdd1aa00a2b573442c89482af0411abed56a2" },
      ];
      const results = [];
      for (const c of cases) {
        const run = fir.callRewound((exports) => {
          const ptr = entry(c.width >>> 0) >>> 0;
          return decodeString(new DataView(exports.memory.buffer), ptr);
        });
        const dimacs = run.result;
        const firstLine = dimacs.split("\n")[0];
        const actualSha = sha256Hex(dimacs);
        assert.equal(firstLine, c.header, `width=${c.width}: header mismatch`);
        assert.equal(Buffer.byteLength(dimacs), c.bytes, `width=${c.width}: byteLength mismatch`);
        assert.equal(actualSha, c.sha256, `width=${c.width}: DIMACS SHA-256 mismatch vs native Lean`);
        results.push({
          width: c.width,
          header: firstLine,
          dimacsBytes: c.bytes,
          dimacsSha256: actualSha.slice(0, 16),
          ms: Number(run.ms.toFixed(3)),
        });
      }
      return { casesPassed: results.length, results };
    },
  },
]);

/**
 * Optional external-checkout verifiers for prebuilt artifacts (e.g. con-leche
 * e2e proofs or lean-zip zero-import packages) reusing the exact same runtime.
 */
export const EXTERNAL_VERIFIERS = Object.freeze({
  "con-leche": {
    async verify(fir, { e2eDir }) {
      assert(e2eDir && existsSync(e2eDir), `con-leche e2e dir missing: ${e2eDir}`);
      const entry = fir.exports["FirSliceConLeche.checkNdjsonCode"];
      assert.equal(typeof entry, "function", "missing checkNdjsonCode export");
      // Warmup once so persistent builtinPreludeE initializes before steady rewind.
      const warmPtr = encodeByteArray(
        fir.exports,
        readFileSync(join(e2eDir, "prop_proj.ndjson")),
        { persistent: true },
      );
      assert.equal(entry(warmPtr) >>> 0, 0);
      const steadyFrontier = fir.exports.fir_heap_frontier() >>> 0;

      const cases = [
        ["indexed_vec.ndjson", 0],
        ["prop_proj.ndjson", 0],
        ["nat_ops.ndjson", 0],
        ["prop_proj_raw.ndjson", 0],
        ["sorry_unused.ndjson", 0],
        ["sorry_use.ndjson", 2],
        ["tolerated_axiom_unused.ndjson", 0],
        ["tolerated_axiom_use.ndjson", 2],
        ["custom_axiom_declined.ndjson", 2],
        ["native_decide_axiom.ndjson", 2],
        ["decide_native_axiom.ndjson", 2],
        ["sorry_use_midstream.ndjson", 2],
        ["sorry_use_before_invalid.ndjson", 2],
        ["trust_family.ndjson", 0],
        ["trust_native_use.ndjson", 1],
        ["trust_reduce_perturbed.ndjson", 2],
        ["unit_sizeof_rescue.ndjson", 0],
        ["basis_eq_rec_swapped_names_bad.ndjson", 1],
        ["basis_eq_refl_other_name_bad.ndjson", 1],
      ];
      const results = [];
      for (const [file, expected] of cases) {
        const bytes = readFileSync(join(e2eDir, file));
        const t0 = performance.now();
        const ptr = encodeByteArray(fir.exports, bytes, { persistent: true });
        const got = entry(ptr) >>> 0;
        const ms = performance.now() - t0;
        fir.exports.fir_heap_rewind(steadyFrontier);
        assert.equal(got, expected, `${file}: expected ${expected}, got ${got}`);
        results.push({ fixture: file, inputBytes: bytes.byteLength, verdict: got, ms: Number(ms.toFixed(1)) });
      }
      return { casesPassed: results.length, results };
    },
  },
  "lean-zip-smoke": {
    async verify(fir) {
      assert.equal(fir.zeroImport, true, "lean-zip must be zero-import");
      const entry = fir.exports["Zip.Native.Deflate.deflateRaw"];
      assert.equal(typeof entry, "function", "missing deflateRaw export");
      const sample = new TextEncoder().encode("FIR Wasm32 deflate roundtrip! ".repeat(64));
      const run = fir.callRewound((exports) => {
        const ptr = encodeByteArray(exports, sample, { persistent: false });
        const outPtr = entry(ptr, 6) >>> 0;
        return decodeByteArray(new DataView(exports.memory.buffer), outPtr);
      });
      const inflated = inflateRawSync(run.result);
      assert.equal(Buffer.compare(inflated, sample), 0, "zlib.inflateRawSync mismatch");
      return { casesPassed: 1, results: [{ inputBytes: sample.byteLength, compressedBytes: run.result.byteLength, ms: Number(run.ms.toFixed(3)) }] };
    },
  },
});
