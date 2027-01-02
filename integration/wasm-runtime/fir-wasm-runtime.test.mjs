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

test("String.Pos.Raw.get and String.Pos.Raw.next match Lean v4.37.1 on OOB, continuation bytes, and large Nat positions", () => {
  const exports = makeMockFirExports();
  const ext = makeDiagnosticFrontierImports(() => exports)["lean.extern"];
  const sEmpty = encodeString(exports, "");
  const sA = encodeString(exports, "a");
  const sE = encodeString(exports, "é");
  const sRocket = encodeString(exports, "🚀");

  // String.Pos.Raw.get
  assert.equal(ext["String.Pos.Raw.get"](sEmpty, encodeNat(exports, 0n)), 65);
  assert.equal(ext["String.Pos.Raw.get"](sA, encodeNat(exports, 1n)), 65);
  assert.equal(ext["String.Pos.Raw.get"](sA, encodeNat(exports, 1n << 64n)), 65);
  assert.equal(ext["String.Pos.Raw.get"](sE, encodeNat(exports, 0n)), 233);
  assert.equal(ext["String.Pos.Raw.get"](sE, encodeNat(exports, 1n)), 65);
  assert.equal(ext["String.Pos.Raw.get"](sRocket, encodeNat(exports, 0n)), 128640);
  assert.equal(ext["String.Pos.Raw.get"](sRocket, encodeNat(exports, 2n)), 65);

  // String.Pos.Raw.next
  const nextVal = (s, pos) => {
    const res = ext["String.Pos.Raw.next"](s, encodeNat(exports, pos)) >>> 0;
    return decodeNat(new DataView(exports.memory.buffer), res);
  };
  assert.equal(nextVal(sEmpty, 0n), 1n);
  assert.equal(nextVal(sE, 0n), 2n);
  assert.equal(nextVal(sE, 1n), 2n);
  assert.equal(nextVal(sRocket, 0n), 4n);
  assert.equal(nextVal(sRocket, 1n), 2n);
  assert.equal(nextVal(sA, 0x7fffffffn), 0x80000000n);
  assert.equal(nextVal(sA, 1n << 64n), (1n << 64n) + 1n);
});

test("Float.toString matches Lean v4.37.1 on ties, >=1e21, signed zero, infinities, and NaN", () => {
  const exports = makeMockFirExports();
  const ext = makeDiagnosticFrontierImports(() => exports)["lean.extern"];
  const cases = [
    [0.0, "0.000000"],
    [-0.0, "-0.000000"],
    [0.0078125, "0.007812"],
    [0.0000015, "0.000002"],
    [1e21, "1000000000000000000000.000000"],
    [-1e21, "-1000000000000000000000.000000"],
    [Infinity, "inf"],
    [-Infinity, "-inf"],
    [NaN, "NaN"],
  ];
  for (const [val, expected] of cases) {
    const ptr = ext["Float.toString"](val) >>> 0;
    assert.equal(decodeString(new DataView(exports.memory.buffer), ptr), expected, `Float.toString(${val})`);
  }
});

test("encodeString, encodeByteArray, encodeArray, and String.ofByteArray zero trailing alignment padding on dirty memory", () => {
  const exports = makeMockFirExports();
  const ext = makeDiagnosticFrontierImports(() => exports)["lean.extern"];
  // Fill unused linear memory with 0xAA to simulate dirty recycled blocks
  new Uint8Array(exports.memory.buffer).fill(0xaa, HEAP_BASE);

  const checkPadZero = (addr, payloadBytes) => {
    const view = new DataView(exports.memory.buffer);
    const alloc = view.getUint32(addr + 12, true);
    const u8 = new Uint8Array(exports.memory.buffer);
    assert(HEADER_BYTES + payloadBytes < alloc, "test input must have non-empty alignment padding");
    for (let i = addr + HEADER_BYTES + payloadBytes; i < addr + alloc; i += 1) {
      assert.equal(u8[i], 0, `dirty padding byte at offset ${i - addr}`);
    }
  };

  checkPadZero(encodeString(exports, "abc"), 3);
  const ba = encodeByteArray(exports, Uint8Array.of(97, 98, 99), { persistent: false });
  checkPadZero(ba, 3);
  checkPadZero(encodeArray(exports, [encodeImmediateNat(1)]), 4);
  checkPadZero(ext["String.ofByteArray"](ba) >>> 0, 3);
});

test("callRewound live DataView survives memory.grow without detaching", async () => {
  // Minimal zero-import module with 1 page, fir_heap_frontier, fir_heap_rewind, and grow(pages)
  const sec = (id, payload) => [id, payload.length, ...payload];
  const str = (s) => {
    const b = Array.from(new TextEncoder().encode(s));
    return [b.length, ...b];
  };
  const typeSec = sec(1, [
    3,
    0x60, 0, 1, 0x7f, // () -> i32
    0x60, 1, 0x7f, 0, // (i32) -> ()
    0x60, 1, 0x7f, 1, 0x7f, // (i32) -> i32
  ]);
  const funcSec = sec(3, [3, 0, 1, 2]);
  const memSec = sec(5, [1, 0x00, 1]);
  const exportSec = sec(7, [
    4,
    ...str("fir_heap_frontier"), 0x00, 0,
    ...str("fir_heap_rewind"), 0x00, 1,
    ...str("grow"), 0x00, 2,
    ...str("memory"), 0x02, 0,
  ]);
  const body = (bytes) => [bytes.length, ...bytes];
  // fn0: i32.const 1024; end  (1024 = 0x80 0x08 in LEB128)
  const body0 = body([0, 0x41, 0x80, 0x08, 0x0b]);
  // fn1: nop; end
  const body1 = body([0, 0x0b]);
  // fn2: local.get 0; memory.grow 0; end
  const body2 = body([0, 0x20, 0, 0x40, 0x00, 0x0b]);
  const codeSec = sec(10, [3, ...body0, ...body1, ...body2]);
  const wasm = new Uint8Array([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...typeSec, ...funcSec, ...memSec, ...exportSec, ...codeSec,
  ]);

  const fir = await instantiateFirModule(wasm);
  const run = fir.callRewound((exports, view) => {
    assert.equal(view.byteLength, 65536);
    const prevPages = exports.grow(2);
    assert.equal(prevPages, 1);
    // Live view must automatically track the grown ArrayBuffer without throwing
    assert.equal(view.byteLength, 3 * 65536);
    view.setUint32(131072, 0x12345678, true);
    return view.getUint32(131072, true);
  });
  assert.equal(run.result, 0x12345678);
  assert.equal(run.pages, 3);
});
