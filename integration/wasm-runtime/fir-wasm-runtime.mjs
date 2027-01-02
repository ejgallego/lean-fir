import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { performance } from "node:perf_hooks";

/**
 * Shared, duplicate-free FIR Wasm32 runtime & ABI codec library.
 *
 * Single source of truth for FIR's Wasm32 linear-memory object layout
 * (matching Fir/Wasm/Concrete/Layout.lean and Fir/Wasm/Emit/ResidentRuntime.lean):
 *   - 32-byte header, 8-byte alignment, heapBase = 1024
 *   - Tagged immediate Nat/ctor-tag: odd word `(n << 1) | 1` (31-bit payload)
 *   - Header words (little-endian uint32):
 *       +0  kind   (1=constructor, 2=closure, 3=boxed, 4=string, 5=natural, 6=integer, 7=byteArray, 8=opaque/array, 255=freed)
 *       +4  flags  (bit 0=persistent, bit 1=live)
 *       +8  rc     (0 when persistent, >=1 when live non-persistent)
 *       +12 bytes  (aligned total allocation bytes)
 *       +16 aux0   (ctor tag / string marker 1 / nat marker 2 / byteArray marker BYTE / array marker ARRY)
 *       +20 aux1   (ctor objFields / utf8ByteSize / array/byteArray size / nat limbCount)
 *       +24 aux2   (ctor usizeFields / array/byteArray capacity)
 *       +28 aux3   (ctor scalarBytes)
 */

export const PAGE_BYTES = 65536;
export const HEAP_BASE = 1024;
export const HEADER_BYTES = 32;
export const HEAP_ALIGNMENT = 8;
export const OOM_FRONTIER_MARK = 0xffffffff;

export const KIND = Object.freeze({
  constructor: 1,
  closure: 2,
  boxed: 3,
  string: 4,
  natural: 5,
  integer: 6,
  byteArray: 7,
  opaque: 8,
  array: 8,
  freed: 255,
});

export const FLAGS_LIVE = 2;
export const FLAGS_LIVE_PERSISTENT = 3;
export const STRING_UTF8_MARKER = 1;
export const BIG_NATURAL_MARKER = 2;
export const BYTE_ARRAY_MARKER = 0x42595445; // "BYTE"
export const ARRAY_MARKER = 0x41525259; // "ARRY"

const textEncoder = new TextEncoder();
const textDecoder = new TextDecoder("utf-8", { fatal: true });
const scratchF64 = new ArrayBuffer(8);
const scratchF64View = new DataView(scratchF64);

const MASK64 = 0xffffffffffffffffn;
const MIX64_M = 0xc6a4a7935bd1e995n;

export function align8(n) {
  assert(Number.isSafeInteger(n) && n >= 0, `invalid allocation size ${n}`);
  return Math.ceil(n / HEAP_ALIGNMENT) * HEAP_ALIGNMENT;
}

export function sha256Hex(data) {
  return createHash("sha256").update(data).digest("hex");
}

export function isImmediateWord(word) {
  return ((word >>> 0) & 1) === 1;
}

export function decodeImmediateWord(word) {
  const u = word >>> 0;
  assert((u & 1) === 1, `expected tagged immediate word, got 0x${u.toString(16)}`);
  return u >>> 1;
}

export function encodeImmediateNat(n) {
  assert(
    Number.isSafeInteger(n) && n >= 0 && n <= 0x7fffffff,
    `Nat ${n} does not fit in a 31-bit bits32 immediate`,
  );
  return (((n << 1) | 1) >>> 0);
}

export function readHeapHeader(view, word) {
  const addr = word >>> 0;
  assert(addr !== 0 && (addr & 1) === 0, `expected heap pointer, got 0x${addr.toString(16)}`);
  assert(addr % HEAP_ALIGNMENT === 0, `unaligned heap pointer 0x${addr.toString(16)}`);
  assert(addr + HEADER_BYTES <= view.byteLength, `heap pointer 0x${addr.toString(16)} out of bounds`);
  const flags = view.getUint32(addr + 4, true);
  assert((flags & FLAGS_LIVE) === FLAGS_LIVE, `dead heap object at 0x${addr.toString(16)} (flags=${flags})`);
  return {
    addr,
    kind: view.getUint32(addr + 0, true),
    flags,
    persistent: (flags & 1) === 1,
    rc: view.getUint32(addr + 8, true),
    bytes: view.getUint32(addr + 12, true),
    aux0: view.getUint32(addr + 16, true),
    aux1: view.getUint32(addr + 20, true),
    aux2: view.getUint32(addr + 24, true),
    aux3: view.getUint32(addr + 28, true),
  };
}

export function encodeNat(exports, val, { persistent = false } = {}) {
  const n = typeof val === "bigint" ? val : BigInt(val);
  assert(n >= 0n, `negative Nat ${n}`);
  if (n <= 0x7fffffffn) {
    return ((Number(n) << 1) | 1) >>> 0;
  }
  const limbs = [];
  let x = n;
  while (x > 0n) {
    limbs.push(BigInt.asUintN(64, x));
    x >>= 64n;
  }
  const alloc = align8(HEADER_BYTES + 8 * limbs.length);
  const addr = exports.fir_heap_alloc(alloc) >>> 0;
  const view = new DataView(exports.memory.buffer);
  view.setUint32(addr + 0, KIND.natural, true);
  view.setUint32(addr + 4, persistent ? FLAGS_LIVE_PERSISTENT : FLAGS_LIVE, true);
  view.setUint32(addr + 8, persistent ? 0 : 1, true);
  view.setUint32(addr + 12, alloc, true);
  view.setUint32(addr + 16, BIG_NATURAL_MARKER, true);
  view.setUint32(addr + 20, limbs.length, true);
  view.setUint32(addr + 24, 0, true);
  view.setUint32(addr + 28, 0, true);
  for (let i = 0; i < limbs.length; i += 1) {
    view.setBigUint64(addr + HEADER_BYTES + 8 * i, limbs[i], true);
  }
  return addr;
}

export function decodeNat(view, word) {
  const u = word >>> 0;
  if ((u & 1) === 1) return BigInt(u >>> 1);
  const hdr = readHeapHeader(view, u);
  assert.equal(hdr.kind, KIND.natural, `expected Nat at ${u}, got kind ${hdr.kind}`);
  assert.equal(
    hdr.aux0,
    BIG_NATURAL_MARKER,
    `unexpected Nat marker ${hdr.aux0} at ${u} (expected ${BIG_NATURAL_MARKER})`,
  );
  let res = 0n;
  for (let i = hdr.aux1 - 1; i >= 0; i -= 1) {
    res = (res << 64n) + view.getBigUint64(u + HEADER_BYTES + 8 * i, true);
  }
  return res;
}

export function encodeString(exports, str, { persistent = false } = {}) {
  const bytes = textEncoder.encode(str);
  const alloc = align8(HEADER_BYTES + bytes.byteLength);
  const addr = exports.fir_heap_alloc(alloc) >>> 0;
  const view = new DataView(exports.memory.buffer);
  view.setUint32(addr + 0, KIND.string, true);
  view.setUint32(addr + 4, persistent ? FLAGS_LIVE_PERSISTENT : FLAGS_LIVE, true);
  view.setUint32(addr + 8, persistent ? 0 : 1, true);
  view.setUint32(addr + 12, alloc, true);
  view.setUint32(addr + 16, STRING_UTF8_MARKER, true);
  view.setUint32(addr + 20, bytes.byteLength, true);
  view.setUint32(addr + 24, 0, true);
  view.setUint32(addr + 28, 0, true);
  const u8 = new Uint8Array(exports.memory.buffer);
  u8.set(bytes, addr + HEADER_BYTES);
  const padStart = HEADER_BYTES + bytes.byteLength;
  if (padStart < alloc) u8.fill(0, addr + padStart, addr + alloc);
  return addr;
}

export function decodeString(view, word) {
  const hdr = readHeapHeader(view, word);
  assert.equal(hdr.kind, KIND.string, `expected String at ${hdr.addr}, got kind ${hdr.kind}`);
  assert.equal(hdr.aux0, STRING_UTF8_MARKER, `unexpected String marker ${hdr.aux0}`);
  return textDecoder.decode(new Uint8Array(view.buffer, hdr.addr + HEADER_BYTES, hdr.aux1));
}

export function encodeByteArray(exports, bytes, { persistent = true } = {}) {
  const u8 = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  const alloc = align8(HEADER_BYTES + u8.byteLength);
  const addr = exports.fir_heap_alloc(alloc) >>> 0;
  const view = new DataView(exports.memory.buffer);
  view.setUint32(addr + 0, KIND.byteArray, true);
  view.setUint32(addr + 4, persistent ? FLAGS_LIVE_PERSISTENT : FLAGS_LIVE, true);
  view.setUint32(addr + 8, persistent ? 0 : 1, true);
  view.setUint32(addr + 12, alloc, true);
  view.setUint32(addr + 16, BYTE_ARRAY_MARKER, true);
  view.setUint32(addr + 20, u8.byteLength, true);
  view.setUint32(addr + 24, u8.byteLength, true);
  view.setUint32(addr + 28, 0, true);
  const mem = new Uint8Array(exports.memory.buffer);
  mem.set(u8, addr + HEADER_BYTES);
  const padStart = HEADER_BYTES + u8.byteLength;
  if (padStart < alloc) mem.fill(0, addr + padStart, addr + alloc);
  return addr;
}

export function decodeByteArray(view, word) {
  const hdr = readHeapHeader(view, word);
  assert.equal(hdr.kind, KIND.byteArray, `expected ByteArray at ${hdr.addr}, got kind ${hdr.kind}`);
  assert.equal(hdr.aux0, BYTE_ARRAY_MARKER, `unexpected ByteArray marker 0x${hdr.aux0.toString(16)}`);
  return new Uint8Array(view.buffer, hdr.addr + HEADER_BYTES, hdr.aux1).slice();
}

export function encodeArray(exports, words, { persistent = false } = {}) {
  const size = words.length;
  const alloc = align8(HEADER_BYTES + 4 * size);
  const addr = exports.fir_heap_alloc(alloc) >>> 0;
  const view = new DataView(exports.memory.buffer);
  view.setUint32(addr + 0, KIND.array, true);
  view.setUint32(addr + 4, persistent ? FLAGS_LIVE_PERSISTENT : FLAGS_LIVE, true);
  view.setUint32(addr + 8, persistent ? 0 : 1, true);
  view.setUint32(addr + 12, alloc, true);
  view.setUint32(addr + 16, ARRAY_MARKER, true);
  view.setUint32(addr + 20, size, true);
  view.setUint32(addr + 24, size, true);
  view.setUint32(addr + 28, 0, true);
  for (let i = 0; i < size; i += 1) {
    view.setUint32(addr + HEADER_BYTES + 4 * i, words[i] >>> 0, true);
  }
  const padStart = HEADER_BYTES + 4 * size;
  if (padStart < alloc) {
    new Uint8Array(exports.memory.buffer).fill(0, addr + padStart, addr + alloc);
  }
  return addr;
}

export function decodeArray(view, word) {
  const hdr = readHeapHeader(view, word);
  assert.equal(hdr.kind, KIND.array, `expected Array at ${hdr.addr}, got kind ${hdr.kind}`);
  assert.equal(hdr.aux0, ARRAY_MARKER, `unexpected Array marker 0x${hdr.aux0.toString(16)}`);
  const out = new Uint32Array(hdr.aux1);
  for (let i = 0; i < hdr.aux1; i += 1) {
    out[i] = view.getUint32(hdr.addr + HEADER_BYTES + 4 * i, true);
  }
  return out;
}

export function decodeConstructor(view, word) {
  const u = word >>> 0;
  if ((u & 1) === 1) {
    return { immediate: true, tag: u >>> 1, objectFields: [], usizeFields: [], scalarBytes: new Uint8Array(0) };
  }
  const hdr = readHeapHeader(view, u);
  assert.equal(hdr.kind, KIND.constructor, `expected Constructor at ${u}, got kind ${hdr.kind}`);
  const objectFields = [];
  for (let i = 0; i < hdr.aux1; i += 1) {
    objectFields.push(view.getUint32(u + HEADER_BYTES + 4 * i, true));
  }
  const usizeFields = [];
  for (let i = 0; i < hdr.aux2; i += 1) {
    usizeFields.push(view.getUint32(u + HEADER_BYTES + 4 * (hdr.aux1 + i), true));
  }
  const scalarOffset = u + HEADER_BYTES + 4 * (hdr.aux1 + hdr.aux2);
  const scalarBytes = new Uint8Array(view.buffer, scalarOffset, hdr.aux3).slice();
  return { immediate: false, tag: hdr.aux0, objectFields, usizeFields, scalarBytes };
}

/**
 * Fail-closed verification that a `.wasm.functions.json` sidecar matches
 * the exact Wasm binary being loaded.
 */
export function verifyFunctionSidecar(wasmBytes, sidecarDoc) {
  assert(sidecarDoc && typeof sidecarDoc === "object", "invalid sidecar document");
  const actualSha = sha256Hex(wasmBytes);
  const actualBytes = wasmBytes.byteLength;
  const expectedSha = sidecarDoc.artifact?.sha256 ?? sidecarDoc.wasmSha256 ?? null;
  const expectedBytes = sidecarDoc.artifact?.byteLength ?? sidecarDoc.wasmBytes ?? null;
  assert(expectedSha !== null, "sidecar missing artifact sha256");
  assert(expectedBytes !== null, "sidecar missing artifact byteLength");
  assert.equal(
    expectedSha,
    actualSha,
    `stale sidecar: targets sha256:${expectedSha}, actual wasm is sha256:${actualSha}`,
  );
  assert.equal(
    expectedBytes,
    actualBytes,
    `stale sidecar: targets ${expectedBytes} bytes, actual wasm is ${actualBytes} bytes`,
  );
  return { sha256: actualSha, byteLength: actualBytes };
}

function mixHash64(h, k) {
  let kk = (k * MIX64_M) & MASK64;
  kk ^= kk >> 47n;
  kk ^= MIX64_M;
  let hh = (h ^ kk) & MASK64;
  hh = (hh * MIX64_M) & MASK64;
  return hh;
}

function hashBytes64(bytes) {
  const len = bytes.byteLength;
  let h = (11n ^ ((BigInt(len) * MIX64_M) & MASK64)) & MASK64;
  let i = 0;
  while (len - i >= 8) {
    let k =
      BigInt(bytes[i]) |
      (BigInt(bytes[i + 1]) << 8n) |
      (BigInt(bytes[i + 2]) << 16n) |
      (BigInt(bytes[i + 3]) << 24n) |
      (BigInt(bytes[i + 4]) << 32n) |
      (BigInt(bytes[i + 5]) << 40n) |
      (BigInt(bytes[i + 6]) << 48n) |
      (BigInt(bytes[i + 7]) << 56n);
    k = (k * MIX64_M) & MASK64;
    k ^= k >> 47n;
    k = (k * MIX64_M) & MASK64;
    h = ((h ^ k) * MIX64_M) & MASK64;
    i += 8;
  }
  if (i < len) {
    let shift = 0n;
    while (i < len) {
      h ^= BigInt(bytes[i]) << shift;
      shift += 8n;
      i += 1;
    }
    h = (h * MIX64_M) & MASK64;
  }
  h ^= h >> 47n;
  h = (h * MIX64_M) & MASK64;
  h ^= h >> 47n;
  return h;
}

function natHash64(n) {
  if (n <= MASK64) return n;
  let h = n & MASK64;
  let x = n >> 64n;
  while (x > 0n) {
    h = mixHash64(h, x & MASK64);
    x >>= 64n;
  }
  return h;
}

function gcdBigInt(a, b) {
  let x = a;
  let y = b;
  while (y !== 0n) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x;
}

// Matches Lean 4 `lean_float_to_string`: "NaN", "inf", "-inf", or exact C `%f`
// (fixed-point decimal, 6 fractional digits, IEEE-754 round-half-to-even).
function leanFloatToString(x) {
  if (Number.isNaN(x)) return "NaN";
  if (x === Infinity) return "inf";
  if (x === -Infinity) return "-inf";
  scratchF64View.setFloat64(0, x, true);
  const bits = scratchF64View.getBigUint64(0, true);
  const neg = (bits >> 63n) !== 0n;
  const expBits = Number((bits >> 52n) & 0x7ffn);
  const frac = bits & ((1n << 52n) - 1n);
  if (expBits === 0 && frac === 0n) return neg ? "-0.000000" : "0.000000";
  const sig = expBits === 0 ? frac : (1n << 52n) | frac;
  const e2 = expBits === 0 ? -1074 : expBits - 1075;
  let scaled;
  if (e2 >= 0) {
    scaled = (sig << BigInt(e2)) * 1000000n;
  } else {
    const num = sig * 1000000n;
    const shift = BigInt(-e2);
    let q = num >> shift;
    const rem = num & ((1n << shift) - 1n);
    const half = 1n << (shift - 1n);
    if (rem > half || (rem === half && (q & 1n) === 1n)) q += 1n;
    scaled = q;
  }
  const intPart = scaled / 1000000n;
  const fracPart = String(scaled % 1000000n).padStart(6, "0");
  return `${neg ? "-" : ""}${intPart}.${fracPart}`;
}

/**
 * Explicit diagnostic frontier shims for externals and residual runtime ops
 * not yet internalized by FIR's resident linker.
 *
 * NEVER enabled by default: callers must explicitly opt in with
 * `allowFrontierShims: true` and inspect `fir.imports` / `fir.frontierCallCounts`.
 */
export function makeDiagnosticFrontierImports(getExports, { rtOps = [] } = {}) {
  const firRt = {};
  for (const op of rtOps) {
    if (op.kind === "uproj") {
      const byteOffset = HEADER_BYTES + 4 * op.slot;
      firRt[op.name] = (obj) => {
        const view = new DataView(getExports().memory.buffer);
        return view.getUint32((obj >>> 0) + byteOffset, true);
      };
    } else if (op.kind === "uset") {
      const byteOffset = HEADER_BYTES + 4 * op.slot;
      firRt[op.name] = (obj, val) => {
        const view = new DataView(getExports().memory.buffer);
        view.setUint32((obj >>> 0) + byteOffset, val >>> 0, true);
      };
    }
  }
  return {
    fir: firRt,
    "lean.extern": {
      "ConLeche.natHash": (n) => {
        const view = new DataView(getExports().memory.buffer);
        return natHash64(decodeNat(view, n));
      },
      "ptrAddrUnsafe": (_alpha, obj) => obj >>> 0,
      "ptrEq": (a, b) => ((a >>> 0) === (b >>> 0) ? 1 : 0),
      "unsafePtrEq": (a, b) => ((a >>> 0) === (b >>> 0) ? 1 : 0),
      "isExclusiveUnsafe": (_alpha, obj) => {
        const u = obj >>> 0;
        if ((u & 1) === 1) return 1;
        if (u === 0) return 0;
        const view = new DataView(getExports().memory.buffer);
        const flags = view.getUint32(u + 4, true);
        const rc = view.getUint32(u + 8, true);
        return (flags & 1) === 0 && rc === 1 ? 1 : 0;
      },
      "Array.propagateMark": (_alpha, _beta, _xs, ys) => ys >>> 0,
      "mixHash32": (a, b) => {
        let k = Math.imul(b >>> 0, 0xcc9e2d51) >>> 0;
        k = (k ^ (k >>> 15)) >>> 0;
        k = Math.imul(k, 0x1b873593) >>> 0;
        let h = ((a >>> 0) ^ k) >>> 0;
        h = ((h << 13) | (h >>> 19)) >>> 0;
        return (Math.imul(h, 5) + 0xe6546b64) >>> 0;
      },
      "UInt8.sub": (a, b) => (a - b) & 0xff,
      "UInt16.decEq": (a, b) => ((a & 0xffff) === (b & 0xffff) ? 1 : 0),
      "UInt64.toUInt32": (x) => Number(BigInt.asUintN(32, x)) >>> 0,
      "UInt64.decLe": (a, b) => (BigInt.asUintN(64, a) <= BigInt.asUintN(64, b) ? 1 : 0),
      "USize.xor": (a, b) => (a ^ b) >>> 0,
      "USize.mul": (a, b) => Math.imul(a, b) >>> 0,
      "USize.toUInt64": (a) => BigInt(a >>> 0),
      "Char.ofNatAux": (n) => {
        const view = new DataView(getExports().memory.buffer);
        return Number(decodeNat(view, n)) >>> 0;
      },
      "Nat.ble": (a, b) => {
        const view = new DataView(getExports().memory.buffer);
        return decodeNat(view, a) <= decodeNat(view, b) ? 1 : 0;
      },
      "Nat.xor": (a, b) => {
        const exports = getExports();
        const view = new DataView(exports.memory.buffer);
        return encodeNat(exports, decodeNat(view, a) ^ decodeNat(view, b));
      },
      "Nat.gcd": (a, b) => {
        const exports = getExports();
        const view = new DataView(exports.memory.buffer);
        return encodeNat(exports, gcdBigInt(decodeNat(view, a), decodeNat(view, b)));
      },
      "Float.cos": (x) => Math.cos(x),
      "Float.sin": (x) => Math.sin(x),
      "Float.acos": (x) => Math.acos(x),
      "Float.asin": (x) => Math.asin(x),
      "Float.atan": (x) => Math.atan(x),
      "Float.atan2": (y, x) => Math.atan2(y, x),
      "Float.cbrt": (x) => Math.cbrt(x),
      "Float.log2": (x) => Math.log2(x),
      "Float.minimum": (a, b) => Math.min(a, b),
      "Float.maximum": (a, b) => Math.max(a, b),
      "Float.toBits": (x) => {
        scratchF64View.setFloat64(0, x, true);
        return scratchF64View.getBigUint64(0, true);
      },
      "Float.toString": (x) => encodeString(getExports(), leanFloatToString(x)),
      "String.Internal.isEmpty": (s) => {
        const view = new DataView(getExports().memory.buffer);
        return view.getUint32((s >>> 0) + 20, true) === 0 ? 1 : 0;
      },
      "String.Internal.foldl": () => {
        throw new Error("String.Internal.foldl invoked dynamically");
      },
      "String.Pos.Raw.atEnd": (s, pos) => {
        const view = new DataView(getExports().memory.buffer);
        const strLen = BigInt(view.getUint32((s >>> 0) + 20, true));
        return decodeNat(view, pos) >= strLen ? 1 : 0;
      },
      "String.Pos.Raw.next": (s, pos) => {
        const exports = getExports();
        const view = new DataView(exports.memory.buffer);
        const u = s >>> 0;
        const len = view.getUint32(u + 20, true);
        const pBig = decodeNat(view, pos);
        if (pBig >= BigInt(len)) return encodeNat(exports, pBig + 1n);
        const p = Number(pBig);
        const b = view.getUint8(u + HEADER_BYTES + p);
        const step =
          (b & 0x80) === 0
            ? 1
            : (b & 0xe0) === 0xc0
              ? 2
              : (b & 0xf0) === 0xe0
                ? 3
                : (b & 0xf8) === 0xf0
                  ? 4
                  : 1;
        return encodeNat(exports, pBig + BigInt(step));
      },
      "String.Pos.Raw.get": (s, pos) => {
        const view = new DataView(getExports().memory.buffer);
        const u = s >>> 0;
        const len = view.getUint32(u + 20, true);
        const pBig = decodeNat(view, pos);
        if (pBig >= BigInt(len)) return 65; // Char.default ('A')
        const p = Number(pBig);
        const b0 = view.getUint8(u + HEADER_BYTES + p);
        if ((b0 & 0x80) === 0) return b0;
        if ((b0 & 0xe0) === 0xc0 && p + 1 < len) {
          return ((b0 & 0x1f) << 6) | (view.getUint8(u + HEADER_BYTES + p + 1) & 0x3f);
        }
        if ((b0 & 0xf0) === 0xe0 && p + 2 < len) {
          return (
            ((b0 & 0x0f) << 12) |
            ((view.getUint8(u + HEADER_BYTES + p + 1) & 0x3f) << 6) |
            (view.getUint8(u + HEADER_BYTES + p + 2) & 0x3f)
          );
        }
        if ((b0 & 0xf8) === 0xf0 && p + 3 < len) {
          return (
            ((b0 & 0x07) << 18) |
            ((view.getUint8(u + HEADER_BYTES + p + 1) & 0x3f) << 12) |
            ((view.getUint8(u + HEADER_BYTES + p + 2) & 0x3f) << 6) |
            (view.getUint8(u + HEADER_BYTES + p + 3) & 0x3f)
          );
        }
        return 65; // Char.default ('A') on continuation/invalid UTF-8 boundary
      },
      "String.toByteArray": (s) => {
        const exports = getExports();
        const view = new DataView(exports.memory.buffer);
        const u = s >>> 0;
        const len = view.getUint32(u + 20, true);
        const copy = new Uint8Array(exports.memory.buffer, u + HEADER_BYTES, len).slice();
        return encodeByteArray(exports, copy, { persistent: false });
      },
      "String.ofByteArray": (ba) => {
        const exports = getExports();
        const oldBuf = exports.memory.buffer;
        const oldView = new DataView(oldBuf);
        const u = ba >>> 0;
        const len = oldView.getUint32(u + 20, true);
        const copy = new Uint8Array(oldBuf, u + HEADER_BYTES, len).slice();
        const alloc = align8(HEADER_BYTES + len);
        const addr = exports.fir_heap_alloc(alloc) >>> 0;
        const view = new DataView(exports.memory.buffer);
        view.setUint32(addr + 0, KIND.string, true);
        view.setUint32(addr + 4, FLAGS_LIVE, true);
        view.setUint32(addr + 8, 1, true);
        view.setUint32(addr + 12, alloc, true);
        view.setUint32(addr + 16, STRING_UTF8_MARKER, true);
        view.setUint32(addr + 20, len, true);
        view.setUint32(addr + 24, 0, true);
        view.setUint32(addr + 28, 0, true);
        const mem = new Uint8Array(exports.memory.buffer);
        mem.set(copy, addr + HEADER_BYTES);
        const padStart = HEADER_BYTES + len;
        if (padStart < alloc) mem.fill(0, addr + padStart, addr + alloc);
        return addr;
      },
      "ByteArray.decEq": (a, b) => {
        const ua = a >>> 0;
        const ub = b >>> 0;
        if (ua === ub) return 1;
        const buf = getExports().memory.buffer;
        const view = new DataView(buf);
        const la = view.getUint32(ua + 20, true);
        const lb = view.getUint32(ub + 20, true);
        if (la !== lb) return 0;
        const ba = new Uint8Array(buf, ua + HEADER_BYTES, la);
        const bb = new Uint8Array(buf, ub + HEADER_BYTES, lb);
        for (let i = 0; i < la; i += 1) {
          if (ba[i] !== bb[i]) return 0;
        }
        return 1;
      },
      "ByteArray.hash": (ba) => {
        const buf = getExports().memory.buffer;
        const view = new DataView(buf);
        const u = ba >>> 0;
        const len = view.getUint32(u + 20, true);
        const bytes = new Uint8Array(buf, u + HEADER_BYTES, len);
        return hashBytes64(bytes);
      },
      "ByteArray.usize": (ba) => {
        const view = new DataView(getExports().memory.buffer);
        return view.getUint32((ba >>> 0) + 20, true) >>> 0;
      },
      "ByteArray.validateUTF8": (ba) => {
        const buf = getExports().memory.buffer;
        const view = new DataView(buf);
        const u = ba >>> 0;
        const len = view.getUint32(u + 20, true);
        try {
          textDecoder.decode(new Uint8Array(buf, u + HEADER_BYTES, len));
          return 1;
        } catch {
          return 0;
        }
      },
      "ByteArray.data": (ba) => {
        const exports = getExports();
        const u = ba >>> 0;
        const oldView = new DataView(exports.memory.buffer);
        const size = oldView.getUint32(u + 20, true);
        const copy = new Uint8Array(exports.memory.buffer, u + HEADER_BYTES, size).slice();
        const words = new Uint32Array(size);
        for (let i = 0; i < size; i += 1) {
          words[i] = ((copy[i] << 1) | 1) >>> 0;
        }
        return encodeArray(exports, words, { persistent: false });
      },
      "Lean.Expr.eqv": () => {
        throw new Error("Lean.Expr.eqv invoked dynamically");
      },
      "Lean.Expr.mkData": (
        h,
        looseBVarRange,
        approxDepth,
        hasFVar,
        hasExprMVar,
        hasLevelMVar,
        hasLevelParam,
      ) => {
        const view = new DataView(getExports().memory.buffer);
        const bvar = decodeNat(view, looseBVarRange);
        const clampedBVar = bvar > 0xfffffn ? 0xfffffn : bvar;
        const clampedDepth = BigInt(Math.min(approxDepth >>> 0, 255));
        return (
          BigInt(h >>> 0) |
          (clampedDepth << 32n) |
          (BigInt(hasFVar ? 1 : 0) << 40n) |
          (BigInt(hasExprMVar ? 1 : 0) << 41n) |
          (BigInt(hasLevelMVar ? 1 : 0) << 42n) |
          (BigInt(hasLevelParam ? 1 : 0) << 43n) |
          (clampedBVar << 44n)
        );
      },
      "Lean.Level.mkData": () => {
        throw new Error("Lean.Level.mkData invoked dynamically");
      },
    },
  };
}

function wrapImportCounters(importObj, counts) {
  const wrapped = {};
  for (const [modName, fns] of Object.entries(importObj)) {
    wrapped[modName] = {};
    for (const [fnName, fn] of Object.entries(fns)) {
      if (typeof fn !== "function") {
        wrapped[modName][fnName] = fn;
        continue;
      }
      const key = `${modName}.${fnName}`;
      wrapped[modName][fnName] = (...args) => {
        counts[key] = (counts[key] ?? 0) + 1;
        return fn(...args);
      };
    }
  }
  return wrapped;
}

export async function instantiateFirModule(
  wasmBytes,
  {
    allowFrontierShims = false,
    allowUninvokedImportTraps = false,
    expectedMaxFrontierImports = null,
    rtOps = [],
    extraImports = {},
    reservedMemoryBytes = null,
    sidecarDoc = null,
  } = {},
) {
  if (sidecarDoc !== null) {
    verifyFunctionSidecar(wasmBytes, sidecarDoc);
  }
  const module = await WebAssembly.compile(wasmBytes);
  const moduleImports = WebAssembly.Module.imports(module);
  if (!allowFrontierShims) {
    assert.equal(
      moduleImports.length,
      0,
      `expected zero-import module, got: ${moduleImports.map((i) => `${i.module}.${i.name}`).join(", ")}`,
    );
  } else if (expectedMaxFrontierImports !== null) {
    assert(
      moduleImports.length <= expectedMaxFrontierImports,
      `frontier regression: expected <= ${expectedMaxFrontierImports} imports, got ${moduleImports.length} (${moduleImports.map((i) => `${i.module}.${i.name}`).join(", ")})`,
    );
  }

  let exportsRef = null;
  const frontierCallCounts = {};
  const baseImports = allowFrontierShims
    ? makeDiagnosticFrontierImports(() => exportsRef, { rtOps })
    : {};
  const merged = {
    ...baseImports,
    ...extraImports,
    fir: {
      ...(baseImports.fir ?? {}),
      ...(extraImports.fir ?? {}),
    },
    "lean.extern": {
      ...(baseImports["lean.extern"] ?? {}),
      ...(extraImports["lean.extern"] ?? {}),
    },
  };
  if (allowFrontierShims && allowUninvokedImportTraps) {
    for (const imp of moduleImports) {
      if (imp.kind !== "function") continue;
      merged[imp.module] ??= {};
      if (typeof merged[imp.module][imp.name] !== "function") {
        const fullName = `${imp.module}.${imp.name}`;
        merged[imp.module][imp.name] = () => {
          throw new Error(`unshimmed diagnostic frontier import invoked dynamically: ${fullName}`);
        };
      }
    }
  }
  const importObject =
    moduleImports.length === 0 ? {} : wrapImportCounters(merged, frontierCallCounts);

  const instance = await WebAssembly.instantiate(module, importObject);
  exportsRef = instance.exports;

  if (reservedMemoryBytes !== null && typeof exportsRef.fir_heap_frontier === "function") {
    const cur = exportsRef.fir_heap_frontier() >>> 0;
    if (cur < reservedMemoryBytes) {
      exportsRef.fir_heap_set_frontier(reservedMemoryBytes);
    }
  }

  return {
    module,
    instance,
    exports: exportsRef,
    imports: moduleImports,
    frontierCallCounts,
    zeroImport: moduleImports.length === 0,
    callRewound(fn, { allowPersistentGrowth = true } = {}) {
      const frontierBefore = exportsRef.fir_heap_frontier() >>> 0;
      assert.notEqual(
        frontierBefore,
        OOM_FRONTIER_MARK,
        "FIR heap frontier already marked OOM (0xFFFFFFFF) before call",
      );
      const t0 = performance.now();
      let cachedView = new DataView(exportsRef.memory.buffer);
      const liveView = new Proxy(cachedView, {
        get(_target, prop) {
          if (cachedView.buffer !== exportsRef.memory.buffer) {
            cachedView = new DataView(exportsRef.memory.buffer);
          }
          const val = Reflect.get(cachedView, prop, cachedView);
          return typeof val === "function" ? val.bind(cachedView) : val;
        },
      });
      let result;
      try {
        result = fn(exportsRef, liveView);
      } finally {
        const during = exportsRef.fir_heap_frontier() >>> 0;
        if (during !== OOM_FRONTIER_MARK) {
          exportsRef.fir_heap_rewind(frontierBefore);
        }
      }
      const ms = performance.now() - t0;
      const frontierAfter = exportsRef.fir_heap_frontier() >>> 0;
      const persistentGrowth = frontierAfter - frontierBefore;
      if (!allowPersistentGrowth) {
        assert.equal(
          persistentGrowth,
          0,
          `unexpected persistent heap growth of ${persistentGrowth} bytes`,
        );
      }
      return {
        result,
        ms,
        frontierBefore,
        frontierAfter,
        persistentGrowth,
        pages: exportsRef.memory.buffer.byteLength / PAGE_BYTES,
      };
    },
  };
}
