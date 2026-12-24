import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

import { loadEmscriptenModule } from "./emscripten-loader.mjs";
import { asUInt64 } from "./reference.mjs";

const [manifestPath, nativeResultsPath, generatedCPath] = process.argv.slice(2);
if (
  manifestPath === undefined ||
  nativeResultsPath === undefined ||
  generatedCPath === undefined
) {
  throw new Error(
    "usage: node check-vertical-slice-bits32.mjs <manifest.json> <native.txt> <VerticalSliceBits32Smoke.c>",
  );
}

const FNV_OFFSET = 14695981039346656037n;
const FNV_PRIME = 1099511628211n;
const MASK64 = (1n << 64n) - 1n;
const MASK32 = (1n << 32n) - 1n;

function mix64(acc, x) {
  return ((acc ^ (x & MASK64)) * FNV_PRIME) & MASK64;
}

function mkNatValue(lo, shift) {
  return shift === 0 ? BigInt(lo) : (1n << BigInt(shift)) + BigInt(lo);
}

function hashNat(acc, n) {
  const lo = n & MASK64;
  const hi = (n >> 64n) & MASK64;
  return mix64(mix64(acc, lo), hi);
}

function hashReuseBox(acc, obj, keepU, keepS, modS) {
  let h = hashNat(acc, obj);
  h = mix64(h, keepU);
  h = mix64(h, keepS);
  return mix64(h, modS);
}

function expectedReuseBox(
  objLo,
  objShift,
  keepU,
  keepDeltaU,
  keepS,
  oldMod,
  newMod,
  usizeMask,
  shared,
) {
  const obj = mkNatValue(objLo, objShift);
  const ku = (BigInt(keepU) + BigInt(keepDeltaU)) & usizeMask;
  const ks = BigInt(keepS);
  const om = BigInt(oldMod);
  const nm = BigInt(newMod);
  const hUpd = hashReuseBox(FNV_OFFSET, obj, ku, ks, nm);
  return shared ? hashReuseBox(hUpd, obj, ku, ks, om) : hUpd;
}

function extractFunctionBody(source, symbolFragment) {
  const escaped = symbolFragment.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const match = new RegExp(`LEAN_EXPORT[^\\n]*${escaped}\\([^)]*\\)\\{`).exec(
    source,
  );
  assert(match !== null, `generated C missing definition for ${symbolFragment}`);
  const open = match.index + match[0].length - 1;
  let depth = 0;
  for (let i = open; i < source.length; i += 1) {
    if (source[i] === "{") depth += 1;
    else if (source[i] === "}") {
      depth -= 1;
      if (depth === 0) return source.slice(open, i + 1);
    }
  }
  throw new Error(`unterminated C function ${symbolFragment}`);
}

// 1. Structural audit of generated C for BOTH Phase-2 control fixtures.
const generatedC = readFileSync(generatedCPath, "utf8");

// 1a. ControlReusePreservedScalar (`ReuseBox` / `updateReuseBox`):
// - checks lean_is_exclusive
// - omits self-oset on object slot 0 in exclusive reuse arm (only 1 lean_ctor_set in shared alloc arm)
// - omits uset on preserved USize slot 1 in exclusive reuse arm (only 1 lean_ctor_set_usize in shared alloc arm)
// - omits sset on preserved UInt32 at offset +0 in exclusive reuse arm (only 1 in shared alloc arm)
// - writes modified UInt32 at offset +4 (common join)
const updateReuseBoxBody = extractFunctionBody(
  generatedC,
  "VerticalSliceBits32_updateReuseBox",
);
assert(
  updateReuseBoxBody.includes("lean_is_exclusive("),
  "updateReuseBox C code must contain lean_is_exclusive",
);
assert.equal(
  (updateReuseBoxBody.match(/lean_ctor_set\([^,]+,\s*0,/g) ?? []).length,
  1,
  "updateReuseBox must emit slot-0 lean_ctor_set only in shared allocation arm (omitted in exclusive reuse arm)",
);
assert.equal(
  (updateReuseBoxBody.match(/lean_ctor_set_usize\([^,]+,\s*1,/g) ?? []).length,
  1,
  "updateReuseBox must emit slot-1 lean_ctor_set_usize only in shared allocation arm (omitted in exclusive reuse arm)",
);
assert.equal(
  (
    updateReuseBoxBody.match(
      /lean_ctor_set_uint32\([^,]+,\s*sizeof\(void\*\)\*2,\s*/g,
    ) ?? []
  ).length,
  1,
  "updateReuseBox must emit preserved keepS lean_ctor_set_uint32 only in shared allocation arm",
);
assert(
  /lean_ctor_set_uint32\([^,]+,\s*sizeof\(void\*\)\*2\s*\+\s*4,/.test(
    updateReuseBoxBody,
  ),
  "updateReuseBox must write modified modS at offset sizeof(void*)*2 + 4",
);

// 1b. VerticalSliceBits32 (`wrapBox`, `unwrapBox`, `spinSilent`, `pulseLoop`, `sliceEntry`):
const wrapBoxBody = extractFunctionBody(
  generatedC,
  "VerticalSliceBits32_wrapBox",
);
assert(
  wrapBoxBody.includes("lean_alloc_ctor(1, 1, 0)"),
  "wrapBox must allocate SliceBox.wrap constructor (tag 1, 1 object field, 0 scalar bytes)",
);

const unwrapBoxBody = extractFunctionBody(
  generatedC,
  "VerticalSliceBits32_unwrapBox",
);
assert(
  unwrapBoxBody.includes("lean_ctor_get("),
  "unwrapBox must project wrapped Nat field from SliceBox.wrap",
);

const spinSilentBody = extractFunctionBody(
  generatedC,
  "VerticalSliceBits32_spinSilent",
);
assert(
  !spinSilentBody.includes("fir_slice_io"),
  "spinSilent must never invoke fir_slice_io",
);
assert(
  spinSilentBody.includes("goto _start;"),
  "spinSilent must compile silent divergence to a tail loop",
);

const pulseLoopBody = extractFunctionBody(
  generatedC,
  "VerticalSliceBits32_pulseLoop",
);
assert(
  pulseLoopBody.includes("fir_slice_io(") &&
    pulseLoopBody.includes("goto _start;"),
  "pulseLoop must invoke fir_slice_io in a reactive tail loop",
);

const sliceEntryBody = extractFunctionBody(
  generatedC,
  "VerticalSliceBits32_sliceEntry",
);
assert(
  sliceEntryBody.includes("VerticalSliceBits32_wrapBox") &&
    sliceEntryBody.includes("VerticalSliceBits32_unwrapBox") &&
    sliceEntryBody.includes("VerticalSliceBits32_spinSilent") &&
    sliceEntryBody.includes("VerticalSliceBits32_pulseLoop"),
  "sliceEntry must dispatch all three SliceMode arms to wrapBox/unwrapBox, spinSilent, and pulseLoop",
);

// 2. Parse native 64-bit Lean results.
const nativeLines = readFileSync(nativeResultsPath, "utf8").trim().split("\n");
let nativeBits = null;
const nativeDirect = new Map();
const nativeNat = new Map();
let nativeUnwrapEmpty = null;
let nativeSpinNonSilent = null;
const nativeReactive = new Map();
const nativeReuseBox = new Map();

for (const line of nativeLines) {
  const parts = line.trim().split(/\s+/);
  if (parts[0] === "usize_bits") {
    nativeBits = Number(parts[1]);
  } else if (parts[0] === "normal_direct") {
    nativeDirect.set(Number(parts[1]), {
      value: Number(parts[2]),
      ioCount: Number(parts[3]),
    });
  } else if (parts[0] === "normal_nat") {
    nativeNat.set(parts[1], {
      hash: BigInt(parts[2]),
      ioCount: Number(parts[3]),
    });
  } else if (parts[0] === "unwrap_empty") {
    nativeUnwrapEmpty = Number(parts[1]);
  } else if (parts[0] === "spin_non_silent") {
    nativeSpinNonSilent = [Number(parts[1]), Number(parts[2])];
  } else if (parts[0] === "reactive") {
    nativeReactive.set(parts[1], {
      refused: Number(parts[2]),
      count: Number(parts[3]),
      refusedArg: BigInt(parts[4]),
      trace: parts.slice(5).map((x) => BigInt(x)),
    });
  } else if (parts[0] === "reuse_box") {
    nativeReuseBox.set(parts[1], {
      exclusive: BigInt(parts[2]),
      shared: BigInt(parts[3]),
    });
  }
}
assert.equal(nativeBits, 64, `expected native Lean to be 64-bit, got ${nativeBits}`);

// 3. Load and verify the Emscripten bits32 Wasm32 oracle.
const loaded = await loadEmscriptenModule(pathToFileURL(resolve(manifestPath)));
const e = loaded.exports;

const wasmBits = e.fir_lcnf_c_vertical_slice_usize_bits(0);
assert.equal(
  wasmBits,
  32,
  `expected Emscripten Wasm32 oracle to report 32-bit USize, got ${wasmBits}`,
);

// 3a. VerticalSliceBits32 normal return (< 2^30 direct)
for (const v of [0, 42, 1073741823]) {
  e.fir_slice_host_reset(0);
  const wasmOut = e.fir_lcnf_c_vertical_slice_normal_direct(v) >>> 0;
  const wasmIo = e.fir_slice_host_count(0) >>> 0;
  const nat = nativeDirect.get(v);
  assert(nat !== undefined, `missing native normal_direct for ${v}`);
  assert.equal(wasmOut, v, `normal_direct Wasm32 mismatch for ${v}`);
  assert.equal(nat.value, v, `normal_direct native mismatch for ${v}`);
  assert.equal(wasmIo, 0, `normal_direct Wasm32 emitted unexpected host I/O for ${v}`);
  assert.equal(nat.ioCount, 0, `normal_direct native emitted unexpected host I/O for ${v}`);
}

// 3b. VerticalSliceBits32 normal return (immediate + bits32-heap + 65-bit heap Nat)
const natVectors = [
  { label: "imm-zero", lo: 0, shift: 0 },
  { label: "imm-max30", lo: 1073741823, shift: 0 },
  { label: "heap-bits32", lo: 9, shift: 30 },
  { label: "heap-both65", lo: 13, shift: 65 },
];
for (const vec of natVectors) {
  e.fir_slice_host_reset(0);
  const wasmHash = asUInt64(
    e.fir_lcnf_c_vertical_slice_normal_nat(vec.lo, vec.shift),
  );
  const wasmIo = e.fir_slice_host_count(0) >>> 0;
  const refHash = hashNat(FNV_OFFSET, mkNatValue(vec.lo, vec.shift));
  const nat = nativeNat.get(vec.label);
  assert(nat !== undefined, `missing native normal_nat for ${vec.label}`);
  assert.equal(wasmHash, refHash, `normal_nat Wasm32 vs JS mismatch for ${vec.label}`);
  assert.equal(nat.hash, refHash, `normal_nat native vs JS mismatch for ${vec.label}`);
  assert.equal(wasmIo, 0);
  assert.equal(nat.ioCount, 0);
}

// 3c. SliceBox.empty + non-silent spinSilent arms
assert.equal(e.fir_lcnf_c_vertical_slice_unwrap_empty(12345) >>> 0, 12345);
assert.equal(nativeUnwrapEmpty, 12345);
assert.equal(e.fir_lcnf_c_vertical_slice_spin_non_silent(0, 77) >>> 0, 77);
assert.equal(e.fir_lcnf_c_vertical_slice_spin_non_silent(2, 88) >>> 0, 88);
assert.deepEqual(nativeSpinNonSilent, [77, 88]);

// 3d. VerticalSliceBits32 reactive host I/O trace + deterministic external refusal
const reactiveVectors = [
  { label: "refuse-immediate", start: 7, limit: 0 },
  { label: "pulse-4-then-refuse", start: 100, limit: 4 },
  { label: "pulse-boundary30", start: 1073741821, limit: 3 },
];
for (const vec of reactiveVectors) {
  e.fir_slice_host_reset(vec.limit);
  let trapped = false;
  try {
    e.fir_lcnf_c_vertical_slice_reactive(vec.start);
  } catch (err) {
    assert(
      err instanceof WebAssembly.RuntimeError,
      `expected WebAssembly.RuntimeError on host refusal for ${vec.label}, got ${err}`,
    );
    trapped = true;
  }
  assert.equal(
    trapped,
    true,
    `reactive case ${vec.label} must trap on deterministic host refusal`,
  );

  const wasmRefused = e.fir_slice_host_refused(0) >>> 0;
  const wasmCount = e.fir_slice_host_count(0) >>> 0;
  const wasmRefusedArg = asUInt64(e.fir_slice_host_refused_arg(0));
  const wasmTrace = [];
  for (let j = 0; j < wasmCount; j += 1) {
    wasmTrace.push(asUInt64(e.fir_slice_host_log(j)));
  }

  const expectedTrace = Array.from(
    { length: vec.limit },
    (_, j) => BigInt(vec.start) + BigInt(j),
  );
  const expectedRefusedArg = BigInt(vec.start) + BigInt(vec.limit);

  const nat = nativeReactive.get(vec.label);
  assert(nat !== undefined, `missing native reactive result for ${vec.label}`);

  assert.equal(wasmRefused, 1, `Wasm32 refused flag for ${vec.label}`);
  assert.equal(nat.refused, 1, `native refused flag for ${vec.label}`);
  assert.equal(wasmCount, vec.limit, `Wasm32 visible I/O count for ${vec.label}`);
  assert.equal(nat.count, vec.limit, `native visible I/O count for ${vec.label}`);
  assert.equal(
    wasmRefusedArg,
    expectedRefusedArg,
    `Wasm32 refused arg mismatch for ${vec.label}`,
  );
  assert.equal(
    nat.refusedArg,
    expectedRefusedArg,
    `native refused arg mismatch for ${vec.label}`,
  );
  assert.deepEqual(
    wasmTrace,
    expectedTrace,
    `Wasm32 visible I/O trace mismatch for ${vec.label}`,
  );
  assert.deepEqual(
    nat.trace,
    expectedTrace,
    `native visible I/O trace mismatch for ${vec.label}`,
  );
}

// 3e. ControlReusePreservedScalar (`ReuseBox` / `updateReuseBox`) exclusive & shared paths
const reuseVectors = [
  {
    label: "imm-small",
    args: [42, 0, 11, 0, 100, 200, 999],
    portable: true,
  },
  {
    label: "imm-max30-highbit",
    args: [1073741823, 0, 0x80000001, 0, 0xdeadbeef, 17, 0xcafebabe],
    portable: true,
  },
  {
    label: "heap32-nat",
    args: [7, 30, 0x12345678, 5, 0x01020304, 0x55555555, 0xaaaaaaaa],
    portable: true,
  },
  {
    label: "heap65-nat",
    args: [19, 65, 0x70000000, 0x0fffffff, 0xfeedface, 1, 2],
    portable: true,
  },
  {
    label: "usize-wrap32",
    args: [55, 0, 0xffffffff, 1, 0x13572468, 10, 20],
    portable: false,
  },
];

for (const vec of reuseVectors) {
  const [objLo, objShift, keepU, keepDeltaU, keepS, oldMod, newMod] = vec.args;
  const wasmExcl = asUInt64(
    e.fir_lcnf_c_reuse_box_exclusive(
      objLo,
      objShift,
      keepU,
      keepDeltaU,
      keepS,
      oldMod,
      newMod,
    ),
  );
  const wasmShared = asUInt64(
    e.fir_lcnf_c_reuse_box_shared(
      objLo,
      objShift,
      keepU,
      keepDeltaU,
      keepS,
      oldMod,
      newMod,
    ),
  );
  const ref32Excl = expectedReuseBox(
    objLo,
    objShift,
    keepU,
    keepDeltaU,
    keepS,
    oldMod,
    newMod,
    MASK32,
    false,
  );
  const ref32Shared = expectedReuseBox(
    objLo,
    objShift,
    keepU,
    keepDeltaU,
    keepS,
    oldMod,
    newMod,
    MASK32,
    true,
  );
  const ref64Excl = expectedReuseBox(
    objLo,
    objShift,
    keepU,
    keepDeltaU,
    keepS,
    oldMod,
    newMod,
    MASK64,
    false,
  );
  const ref64Shared = expectedReuseBox(
    objLo,
    objShift,
    keepU,
    keepDeltaU,
    keepS,
    oldMod,
    newMod,
    MASK64,
    true,
  );
  const nat = nativeReuseBox.get(vec.label);
  assert(nat !== undefined, `missing native reuse_box result for ${vec.label}`);

  assert.equal(
    wasmExcl,
    ref32Excl,
    `ReuseBox exclusive Wasm32 vs bits32-JS mismatch for ${vec.label}`,
  );
  assert.equal(
    wasmShared,
    ref32Shared,
    `ReuseBox shared Wasm32 vs bits32-JS mismatch for ${vec.label}`,
  );
  assert.equal(
    nat.exclusive,
    ref64Excl,
    `ReuseBox exclusive native vs bits64-JS mismatch for ${vec.label}`,
  );
  assert.equal(
    nat.shared,
    ref64Shared,
    `ReuseBox shared native vs bits64-JS mismatch for ${vec.label}`,
  );

  if (vec.portable) {
    assert.equal(
      wasmExcl,
      nat.exclusive,
      `portable ReuseBox exclusive Wasm32 vs native mismatch for ${vec.label}`,
    );
    assert.equal(
      wasmShared,
      nat.shared,
      `portable ReuseBox shared Wasm32 vs native mismatch for ${vec.label}`,
    );
  } else {
    assert.notEqual(
      wasmExcl,
      nat.exclusive,
      `expected bits32 vs bits64 USize wraparound divergence for ${vec.label}`,
    );
    assert.notEqual(
      wasmShared,
      nat.shared,
      `expected bits32 vs bits64 USize wraparound divergence for ${vec.label}`,
    );
  }
}

console.log(
  JSON.stringify(
    {
      status: "ok",
      wasmUsizeBits: wasmBits,
      nativeUsizeBits: nativeBits,
      normalDirectChecked: 3,
      normalNatChecked: natVectors.length,
      reactiveRefusalChecked: reactiveVectors.length,
      reuseBoxChecked: reuseVectors.length,
      cAudit: {
        updateReuseBoxExclusiveReuseVerified: true,
        updateReuseBoxSelfOsetOmitted: true,
        updateReuseBoxPreservedUsetOmitted: true,
        updateReuseBoxPreservedSsetOmitted: true,
        sliceEntryModesVerified: true,
        spinSilentTailLoopVerified: true,
        pulseLoopHostIoVerified: true,
      },
    },
    null,
    2,
  ),
);
