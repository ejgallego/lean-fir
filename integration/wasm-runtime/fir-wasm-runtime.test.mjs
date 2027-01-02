import assert from "node:assert/strict";
import test from "node:test";

import {
  ARRAY_MARKER,
  BIG_NATURAL_MARKER,
  BYTE_ARRAY_MARKER,
  FLAGS_LIVE,
  HEADER_BYTES,
  HEAP_BASE,
  KIND,
  decodeArray,
  decodeByteArray,
  decodeConstructor,
  decodeNat,
  decodeString,
  encodeArray,
  encodeByteArray,
  encodeImmediateNat,
  encodeNat,
  encodeString,
  instantiateFirModule,
  makeDiagnosticFrontierImports,
  sha256Hex,
  verifyFunctionSidecar,
} from "./fir-wasm-runtime.mjs";

/**
 * Minimal mock of FIR's Wasm32 resident heap exports (`memory`, `fir_heap_*`)
 * for unit-testing codecs and rewind invariants without an external build.
 */
function makeMockFirExports(initialPages = 2) {
  const memory = new WebAssembly.Memory({ initial: initialPages });
  let frontier = HEAP_BASE;
  return {
    memory,
    fir_heap_frontier: () => frontier >>> 0,
    fir_heap_set_frontier: (next) => {
      frontier = next >>> 0;
    },
    fir_heap_rewind: (target) => {
      frontier = target >>> 0;
    },
    fir_heap_alloc: (bytes) => {
      const addr = frontier;
      frontier = (frontier + bytes) >>> 0;
      return addr >>> 0;
    },
  };
}

// Minimal valid Wasm module importing `lean.extern.Nat.ble : (i32, i32) -> i32`
// and exporting `check` which calls it.
function buildImportedProbeWasm() {
  const sec = (id, payload) => [id, payload.length, ...payload];
  const str = (s) => {
    const b = Array.from(new TextEncoder().encode(s));
    return [b.length, ...b];
  };
  const typeSec = sec(1, [1, 0x60, 2, 0x7f, 0x7f, 1, 0x7f]);
  const importSec = sec(2, [1, ...str("lean.extern"), ...str("Nat.ble"), 0x00, 0]);
  const funcSec = sec(3, [1, 0]);
  const memSec = sec(5, [1, 0x00, 1]);
  const exportSec = sec(7, [
    2,
    ...str("check"),
    0x00,
    1,
    ...str("memory"),
    0x02,
    0,
  ]);
  const body = [8, 0, 0x20, 0, 0x20, 1, 0x10, 0, 0x0b];
  const codeSec = sec(10, [1, ...body]);
  return new Uint8Array([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...typeSec,
    ...importSec,
    ...funcSec,
    ...memSec,
    ...exportSec,
    ...codeSec,
  ]);
}

// Minimal valid zero-import Wasm module exporting `id(i32) -> i32` + `memory`.
function buildZeroImportWasm() {
  const sec = (id, payload) => [id, payload.length, ...payload];
  const str = (s) => {
    const b = Array.from(new TextEncoder().encode(s));
    return [b.length, ...b];
  };
  const typeSec = sec(1, [1, 0x60, 1, 0x7f, 1, 0x7f]);
  const funcSec = sec(3, [1, 0]);
  const memSec = sec(5, [1, 0x00, 1]);
  const exportSec = sec(7, [
    2,
    ...str("id"),
    0x00,
    0,
    ...str("memory"),
    0x02,
    0,
  ]);
  const body = [4, 0, 0x20, 0, 0x0b];
  const codeSec = sec(10, [1, ...body]);
  return new Uint8Array([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...typeSec,
    ...funcSec,
    ...memSec,
    ...exportSec,
    ...codeSec,
  ]);
}

test("Nat immediate and multi-limb BigInt roundtrip", () => {
  const exports = makeMockFirExports();
  const cases = [
    0n,
    1n,
    42n,
    0x7fffffffn,
    0x80000000n,
    (1n << 64n) - 1n,
    1n << 64n,
    (1n << 130n) + 0x123456789abcdef0n,
  ];
  for (const val of cases) {
    const word = encodeNat(exports, val);
    const view = new DataView(exports.memory.buffer);
    assert.equal(decodeNat(view, word), val);
    if (val <= 0x7fffffffn) {
      assert.equal(word & 1, 1);
    } else {
      assert.equal(word & 1, 0);
      assert.equal(view.getUint32(word + 16, true), BIG_NATURAL_MARKER);
    }
  }
});

test("Nat.xor large result carries BIG_NATURAL_MARKER for resident numeric helpers", () => {
  const exports = makeMockFirExports();
  const imports = makeDiagnosticFrontierImports(() => exports);
  const pairs = [
    [0x80000000n, 1n],
    [(1n << 64n) + 0x5555n, 0xffffn],
    [(1n << 130n) + 0xdeadbeefn, (1n << 64n) + 0x12345678n],
  ];
  for (const [a, b] of pairs) {
    const aWord = encodeNat(exports, a);
    const bWord = encodeNat(exports, b);
    const resWord = imports["lean.extern"]["Nat.xor"](aWord, bWord) >>> 0;
    const view = new DataView(exports.memory.buffer);
    assert.equal(resWord & 1, 0, "expected heap natural");
    assert.equal(view.getUint32(resWord + 0, true), KIND.natural);
    assert.equal(view.getUint32(resWord + 16, true), BIG_NATURAL_MARKER);
    assert.equal(decodeNat(view, resWord), a ^ b);
  }
});

test("String UTF-8 roundtrip (empty, ASCII, multi-byte)", () => {
  const exports = makeMockFirExports();
  for (const s of ["", "hello", "λx. x + 1", "café 🚀\t\n"]) {
    const addr = encodeString(exports, s);
    const view = new DataView(exports.memory.buffer);
    assert.equal(decodeString(view, addr), s);
  }
});

test("KIND table matches Fir/Wasm/Concrete/Layout.lean ObjectKind.code", () => {
  assert.equal(KIND.constructor, 1);
  assert.equal(KIND.closure, 2);
  assert.equal(KIND.boxed, 3);
  assert.equal(KIND.string, 4);
  assert.equal(KIND.natural, 5);
  assert.equal(KIND.integer, 6);
  assert.equal(KIND.byteArray, 7);
  assert.equal(KIND.opaque, 8);
  assert.equal(KIND.array, 8);
  assert.equal(KIND.freed, 255);
  assert.notEqual(KIND.array, KIND.byteArray);
});

test("ByteArray and Array roundtrip with exact kinds and markers", () => {
  const exports = makeMockFirExports();
  const raw = new Uint8Array([0, 1, 127, 128, 255]);
  const baAddr = encodeByteArray(exports, raw);
  const view = new DataView(exports.memory.buffer);
  assert.equal(view.getUint32(baAddr + 0, true), 7);
  assert.equal(view.getUint32(baAddr + 0, true), KIND.byteArray);
  assert.equal(view.getUint32(baAddr + 16, true), BYTE_ARRAY_MARKER);
  assert.deepEqual(decodeByteArray(view, baAddr), raw);

  const words = [encodeImmediateNat(3), encodeImmediateNat(9), encodeImmediateNat(27)];
  const arrAddr = encodeArray(exports, words);
  assert.equal(view.getUint32(arrAddr + 0, true), 8);
  assert.equal(view.getUint32(arrAddr + 0, true), KIND.opaque);
  assert.equal(view.getUint32(arrAddr + 16, true), ARRAY_MARKER);
  assert.deepEqual(Array.from(decodeArray(view, arrAddr)), words);

  // Regression guard: ByteArray.data must also emit kind 8 (opaque/array), not 7.
  const imports = makeDiagnosticFrontierImports(() => exports);
  const dataArrAddr = imports["lean.extern"]["ByteArray.data"](baAddr) >>> 0;
  assert.equal(view.getUint32(dataArrAddr + 0, true), 8);
  assert.equal(view.getUint32(dataArrAddr + 16, true), ARRAY_MARKER);
  assert.deepEqual(
    Array.from(decodeArray(view, dataArrAddr)),
    Array.from(raw, (b) => encodeImmediateNat(b)),
  );

  // Negative guard: kind 7 with ARRAY_MARKER must be rejected by decodeArray.
  view.setUint32(arrAddr + 0, KIND.byteArray, true);
  assert.throws(() => decodeArray(view, arrAddr), /expected Array/);
});

test("Constructor decode + uproj/uset diagnostic slot shims", () => {
  const exports = makeMockFirExports();
  const addr = exports.fir_heap_alloc(HEADER_BYTES + 16);
  const view = new DataView(exports.memory.buffer);
  view.setUint32(addr + 0, KIND.constructor, true);
  view.setUint32(addr + 4, FLAGS_LIVE, true);
  view.setUint32(addr + 8, 1, true);
  view.setUint32(addr + 12, HEADER_BYTES + 16, true);
  view.setUint32(addr + 16, 7, true); // tag
  view.setUint32(addr + 20, 1, true); // 1 object field (slot 0)
  view.setUint32(addr + 24, 2, true); // 2 usize fields (slots 1, 2)
  view.setUint32(addr + 28, 4, true); // 4 scalar bytes
  view.setUint32(addr + HEADER_BYTES + 0, encodeImmediateNat(99), true);

  const imports = makeDiagnosticFrontierImports(() => exports, {
    rtOps: [
      { name: "uset_0", kind: "uset", slot: 1 },
      { name: "uproj_1", kind: "uproj", slot: 1 },
      { name: "uset_2", kind: "uset", slot: 2 },
      { name: "uproj_3", kind: "uproj", slot: 2 },
    ],
  });
  imports.fir.uset_0(addr, 0xdeadbeef);
  imports.fir.uset_2(addr, 0x12345678);
  assert.equal(imports.fir.uproj_1(addr) >>> 0, 0xdeadbeef);
  assert.equal(imports.fir.uproj_3(addr) >>> 0, 0x12345678);

  const ctor = decodeConstructor(view, addr);
  assert.equal(ctor.tag, 7);
  assert.deepEqual(ctor.objectFields, [encodeImmediateNat(99)]);
  assert.deepEqual(ctor.usizeFields, [0xdeadbeef, 0x12345678]);
  assert.equal(ctor.scalarBytes.byteLength, 4);
});

test("instantiateFirModule enforces zero-import by default and tracks frontier calls when opted in", async () => {
  const zeroWasm = buildZeroImportWasm();
  const clean = await instantiateFirModule(zeroWasm);
  assert.equal(clean.zeroImport, true);
  assert.equal(clean.exports.id(42), 42);

  const importedWasm = buildImportedProbeWasm();
  await assert.rejects(
    () => instantiateFirModule(importedWasm),
    /expected zero-import module/,
  );

  await assert.rejects(
    () =>
      instantiateFirModule(importedWasm, {
        allowFrontierShims: true,
        expectedMaxFrontierImports: 0,
      }),
    /frontier regression/,
  );

  const diag = await instantiateFirModule(importedWasm, {
    allowFrontierShims: true,
    expectedMaxFrontierImports: 1,
  });
  assert.equal(diag.zeroImport, false);
  assert.equal(diag.exports.check(encodeImmediateNat(3), encodeImmediateNat(5)), 1);
  assert.equal(diag.exports.check(encodeImmediateNat(9), encodeImmediateNat(5)), 0);
  assert.equal(diag.frontierCallCounts["lean.extern.Nat.ble"], 2);
});

test("verifyFunctionSidecar rejects stale hash or byteLength", () => {
  const bytes = new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0]);
  const valid = {
    artifact: { sha256: sha256Hex(bytes), byteLength: bytes.byteLength },
  };
  assert.equal(verifyFunctionSidecar(bytes, valid).byteLength, 8);
  assert.throws(
    () =>
      verifyFunctionSidecar(bytes, {
        artifact: { sha256: "0".repeat(64), byteLength: bytes.byteLength },
      }),
    /stale sidecar/,
  );
  assert.throws(
    () =>
      verifyFunctionSidecar(bytes, {
        artifact: { sha256: sha256Hex(bytes), byteLength: 999 },
      }),
    /stale sidecar/,
  );
});

test("mixHash32, ByteArray.hash, ConLeche.natHash, and isExclusiveUnsafe match Lean v4.37.1", () => {
  const exports = makeMockFirExports();
  const ext = makeDiagnosticFrontierImports(() => exports)["lean.extern"];

  // mixHash32 matches lean_uint32_mix_hash (lean.h:2425)
  assert.equal(ext.mixHash32(0, 1), 1100147769);
  assert.equal(ext.mixHash32(1, 2), 3704777237);
  assert.equal(ext.mixHash32(0xdeadbeef, 0x12345678), 3082378798);

  // ByteArray.hash matches lean_byte_array_hash (MurmurHash64A, seed 11)
  const enc = new TextEncoder();
  const baCases = [
    [new Uint8Array([]), 9877294847684254529n],
    [enc.encode("a"), 15917291556903334389n],
    [enc.encode("abc"), 13471000911841882655n],
    [Uint8Array.from({ length: 8 }, (_, i) => i), 2320168308104170324n],
    [Uint8Array.from({ length: 9 }, (_, i) => i), 428617216563333302n],
    [Uint8Array.from({ length: 16 }, (_, i) => i), 17462869372648015549n],
    [Uint8Array.from({ length: 17 }, (_, i) => i), 17954650593578251281n],
  ];
  for (const [bytes, expected] of baCases) {
    const addr = encodeByteArray(exports, bytes, { persistent: false });
    assert.equal(ext["ByteArray.hash"](addr), expected, `ByteArray.hash len=${bytes.length}`);
  }

  // ConLeche.natHash matches lean_nat_hash / lean_nat_big_hash
  const natCases = [
    [0n, 0n],
    [42n, 42n],
    [(1n << 64n) - 1n, (1n << 64n) - 1n],
    [(1n << 64n) + 7n, 15999763673903086694n],
    [(1n << 128n) + (3n << 64n) + 7n, 588949212164515059n],
  ];
  for (const [n, expected] of natCases) {
    const word = encodeNat(exports, n);
    assert.equal(ext["ConLeche.natHash"](word), expected, `ConLeche.natHash(${n})`);
  }

  // isExclusiveUnsafe matches lean_is_exclusive_obj (lean.h:791):
  // scalars (tagged immediates) return 1; live non-persistent rc=1 returns 1;
  // shared (rc > 1) and persistent objects return 0.
  assert.equal(ext.isExclusiveUnsafe(0, encodeImmediateNat(0)), 1);
  assert.equal(ext.isExclusiveUnsafe(0, encodeImmediateNat(42)), 1);
  const exclAddr = encodeString(exports, "uniq", { persistent: false });
  assert.equal(ext.isExclusiveUnsafe(0, exclAddr), 1);
  const view = new DataView(exports.memory.buffer);
  view.setUint32(exclAddr + 8, 2, true);
  assert.equal(ext.isExclusiveUnsafe(0, exclAddr), 0);
  const persAddr = encodeString(exports, "pers", { persistent: true });
  assert.equal(ext.isExclusiveUnsafe(0, persAddr), 0);
});
