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
    "usage: node check-expand-reset-reuse.mjs <manifest.json> <native.txt> <ExpandResetReuseSmoke.c>",
  );
}

const FNV_OFFSET = 14695981039346656037n;
const FNV_PRIME = 1099511628211n;
const MASK64 = (1n << 64n) - 1n;
const MASK32 = (1n << 32n) - 1n;

function mix64(acc, x) {
  return ((acc ^ (x & MASK64)) * FNV_PRIME) & MASK64;
}

function hashString(acc, text) {
  const bytes = Buffer.from(text, "utf8");
  let h = mix64(acc, BigInt(bytes.length));
  for (const byte of bytes) {
    h = mix64(h, BigInt(byte));
  }
  return h;
}

function hashObjPair(acc, kept, changed) {
  return hashString(hashString(acc, kept), changed);
}

function hashMixed(acc, keptObj, mutatedObj, keptU, mutatedU, keptS, mutatedS) {
  let h = hashString(acc, keptObj);
  h = hashString(h, mutatedObj);
  h = mix64(h, keptU);
  h = mix64(h, mutatedU);
  h = mix64(h, keptS);
  return mix64(h, mutatedS);
}

function expectedObjExclusive(seed) {
  const s = BigInt(seed);
  const kept = `kept:${s}`;
  const changed = `mut:${(s + 1n) & MASK32}!`;
  return hashObjPair(FNV_OFFSET, kept, changed);
}

function expectedObjShared(seed) {
  const s = BigInt(seed);
  const kept = `kept:${s}`;
  const origChanged = `mut:${(s + 1n) & MASK32}`;
  const updChanged = `${origChanged}!`;
  return hashObjPair(
    hashObjPair(FNV_OFFSET, kept, updChanged),
    kept,
    origChanged,
  );
}

function expectedMixed(keptU, mutU, dU, keptS, mutS, dS, usizeMask, shared) {
  const ku = BigInt(keptU);
  const mu = BigInt(mutU);
  const du = BigInt(dU);
  const ks = BigInt(keptS);
  const ms = BigInt(mutS);
  const ds = BigInt(dS);
  const a = `objA:${ku}`;
  const b = `objB:${mu}`;
  const bUpd = `${b}:upd`;
  const muUpd = (mu + du) & usizeMask;
  const msUpd = (ms + ds) & MASK32;
  const hUpd = hashMixed(FNV_OFFSET, a, bUpd, ku, muUpd, ks, msUpd);
  return shared ? hashMixed(hUpd, a, b, ku, mu, ks, ms) : hUpd;
}

// 1. Structural check on generated C: verify ExpandResetReuse actually emitted
// the exclusive reuse branch, omitted self-oset on slot 0, and omitted
// unchanged USize/scalar writes in the exclusive reuse branch.
const generatedC = readFileSync(generatedCPath, "utf8");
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

const updateObjBody = extractFunctionBody(
  generatedC,
  "ExpandResetReuse_updateObjPair",
);
assert(
  updateObjBody.includes("lean_is_exclusive("),
  "updateObjPair C code must contain lean_is_exclusive",
);
assert(
  updateObjBody.includes("lean_ctor_set(") &&
    /lean_ctor_set\([^,]+,\s*1,/.test(updateObjBody),
  "updateObjPair must mutate object slot 1 via lean_ctor_set",
);
// In the exclusive reuse arm, slot 0 is only written in the fresh-alloc
// (shared) branch, never on the reused object!
const objSetSlot0Matches = updateObjBody.match(/lean_ctor_set\([^,]+,\s*0,/g) ?? [];
assert.equal(
  objSetSlot0Matches.length,
  1,
  `expected slot-0 oset only in shared allocation branch, got ${objSetSlot0Matches.length}`,
);

const updateMixedBody = extractFunctionBody(
  generatedC,
  "ExpandResetReuse_updateMixedReuse",
);
assert(
  updateMixedBody.includes("lean_is_exclusive("),
  "updateMixedReuse C code must contain lean_is_exclusive",
);
assert(
  /lean_ctor_set\([^,]+,\s*1,/.test(updateMixedBody),
  "updateMixedReuse must mutate object slot 1",
);
assert.equal(
  (updateMixedBody.match(/lean_ctor_set\([^,]+,\s*0,/g) ?? []).length,
  1,
  "updateMixedReuse must omit self-oset on slot 0 in exclusive reuse arm",
);
assert.equal(
  (updateMixedBody.match(/lean_ctor_set_usize\([^,]+,\s*2,/g) ?? []).length,
  1,
  "updateMixedReuse must preserve unchanged USize slot 2 without uset in exclusive reuse arm",
);
assert(
  /lean_ctor_set_usize\([^,]+,\s*3,/.test(updateMixedBody),
  "updateMixedReuse must write mutated USize slot 3",
);
assert.equal(
  (updateMixedBody.match(/lean_ctor_set_uint32\([^,]+,\s*sizeof\(void\*\)\*4,\s*/g) ?? []).length,
  1,
  "updateMixedReuse must preserve unchanged UInt32 scalar without sset in exclusive reuse arm",
);
assert(
  /lean_ctor_set_uint32\([^,]+,\s*sizeof\(void\*\)\*4\s*\+\s*4,/.test(updateMixedBody),
  "updateMixedReuse must write mutated UInt32 scalar at offset +4",
);

// 2. Parse native 64-bit Lean results.
const nativeLines = readFileSync(nativeResultsPath, "utf8").trim().split("\n");
const nativeObj = new Map();
const nativeMixed = new Map();
let nativeBits = null;
for (const line of nativeLines) {
  const parts = line.trim().split(/\s+/);
  if (parts[0] === "usize_bits") {
    nativeBits = Number(parts[1]);
  } else if (parts[0] === "obj") {
    nativeObj.set(Number(parts[1]), {
      exclusive: BigInt(parts[2]),
      shared: BigInt(parts[3]),
    });
  } else if (parts[0] === "mixed") {
    nativeMixed.set(parts[1], {
      exclusive: BigInt(parts[2]),
      shared: BigInt(parts[3]),
    });
  }
}
assert.equal(nativeBits, 64, `expected native Lean to be 64-bit, got ${nativeBits}`);

// 3. Load and verify the Emscripten bits32 Wasm32 oracle.
const loaded = await loadEmscriptenModule(pathToFileURL(resolve(manifestPath)));
const wasmBits = loaded.exports.fir_lcnf_c_expand_reset_reuse_usize_bits(0);
assert.equal(
  wasmBits,
  32,
  `expected Emscripten Wasm32 oracle to report 32-bit USize, got ${wasmBits}`,
);

const objSeeds = [0, 7, 42, 0x7fffffff];
for (const seed of objSeeds) {
  const wasmExcl = asUInt64(
    loaded.exports.fir_lcnf_c_expand_reset_reuse_obj_exclusive(seed),
  );
  const wasmShared = asUInt64(
    loaded.exports.fir_lcnf_c_expand_reset_reuse_obj_shared(seed),
  );
  const refExcl = expectedObjExclusive(seed);
  const refShared = expectedObjShared(seed);
  const nat = nativeObj.get(seed);
  assert(nat !== undefined, `missing native obj result for seed ${seed}`);
  assert.equal(wasmExcl, refExcl, `obj exclusive Wasm32 vs JS mismatch for ${seed}`);
  assert.equal(nat.exclusive, refExcl, `obj exclusive native vs JS mismatch for ${seed}`);
  assert.equal(wasmShared, refShared, `obj shared Wasm32 vs JS mismatch for ${seed}`);
  assert.equal(nat.shared, refShared, `obj shared native vs JS mismatch for ${seed}`);
}

const mixedVectors = [
  {
    label: "portable-small",
    args: [11, 22, 33, 100, 200, 55],
    portable: true,
  },
  {
    label: "portable-highbit",
    args: [0x80000001, 0x70000000, 0x0fffffff, 0xdeadbeef, 0xfffffffe, 5],
    portable: true,
  },
  {
    label: "usize-wrap32",
    args: [0x12345678, 0xffffffff, 1, 0xfeedface, 10, 20],
    portable: false,
  },
];

for (const vector of mixedVectors) {
  const [ku, mu, du, ks, ms, ds] = vector.args;
  const wasmExcl = asUInt64(
    loaded.exports.fir_lcnf_c_expand_reset_reuse_mixed_exclusive(
      ku, mu, du, ks, ms, ds,
    ),
  );
  const wasmShared = asUInt64(
    loaded.exports.fir_lcnf_c_expand_reset_reuse_mixed_shared(
      ku, mu, du, ks, ms, ds,
    ),
  );
  const ref32Excl = expectedMixed(ku, mu, du, ks, ms, ds, MASK32, false);
  const ref32Shared = expectedMixed(ku, mu, du, ks, ms, ds, MASK32, true);
  const ref64Excl = expectedMixed(ku, mu, du, ks, ms, ds, MASK64, false);
  const ref64Shared = expectedMixed(ku, mu, du, ks, ms, ds, MASK64, true);
  const nat = nativeMixed.get(vector.label);
  assert(nat !== undefined, `missing native mixed result for ${vector.label}`);

  assert.equal(
    wasmExcl,
    ref32Excl,
    `mixed exclusive Wasm32 vs bits32-JS mismatch for ${vector.label}`,
  );
  assert.equal(
    wasmShared,
    ref32Shared,
    `mixed shared Wasm32 vs bits32-JS mismatch for ${vector.label}`,
  );
  assert.equal(
    nat.exclusive,
    ref64Excl,
    `mixed exclusive native vs bits64-JS mismatch for ${vector.label}`,
  );
  assert.equal(
    nat.shared,
    ref64Shared,
    `mixed shared native vs bits64-JS mismatch for ${vector.label}`,
  );

  if (vector.portable) {
    assert.equal(
      wasmExcl,
      nat.exclusive,
      `portable mixed exclusive Wasm32 vs native mismatch for ${vector.label}`,
    );
    assert.equal(
      wasmShared,
      nat.shared,
      `portable mixed shared Wasm32 vs native mismatch for ${vector.label}`,
    );
  } else {
    assert.notEqual(
      wasmExcl,
      nat.exclusive,
      `expected bits32 vs bits64 USize wraparound divergence for ${vector.label}`,
    );
    assert.notEqual(
      wasmShared,
      nat.shared,
      `expected bits32 vs bits64 USize wraparound divergence for ${vector.label}`,
    );
  }
}

console.log(
  JSON.stringify(
    {
      status: "PASS",
      oracle: "lcnf-c-wasm/emscripten",
      runtimeProfile: loaded.manifest.build?.runtimeProfile ?? null,
      wasmUsizeBits: wasmBits,
      nativeUsizeBits: nativeBits,
      objCases: objSeeds.length,
      mixedCases: mixedVectors.map(({ label, portable }) => ({ label, portable })),
      structuralChecks: {
        updateObjPairSelfOsetOmitted: true,
        updateMixedReuseSelfOsetOmitted: true,
        updateMixedReuseUnchangedUsizePreserved: true,
        updateMixedReuseUnchangedScalarPreserved: true,
      },
      wasmByteLength: loaded.wasmByteLength,
    },
    null,
    2,
  ),
);
