import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { createArrayProbe } from "./adapter.mjs";

const path = process.argv[2] ?? "_build/array-probe.raw.wasm";
const toolchain = readFileSync(new URL("./lean-toolchain", import.meta.url),
  "utf8").trim();
const rootToolchain = readFileSync(new URL("../../lean-toolchain", import.meta.url),
  "utf8").trim();
assert.equal(toolchain, rootToolchain,
  "Array probe must compile with FIR's current Lean toolchain");
assert.ok(["leanprover/lean4:v4.33.0", "leanprover/lean4:v4.34.0-rc2",
  "leanprover/lean4:v4.34.1", "leanprover/lean4:v4.37.0-rc2",
  "leanprover/lean4:v4.37.0", "leanprover/lean4:v4.37.1"]
  .includes(toolchain), `unsupported Array-probe toolchain ${toolchain}`);
const values = Array.from({ length: 32 }, (_, index) => 3 * index + 1);
let tick = 0;
const probe = await createArrayProbe({
  bytes: readFileSync(path),
  values,
  now: () => ++tick,
});

const BOXED_UINT32_BYTES = 40;
const align8 = (bytes) => Math.ceil(bytes / 8) * 8;

const readRounds = 17;
for (const index of [0, 1, 8, 16, 31]) {
  const result = probe.readRepeated(index, readRounds);
  assert.equal(result.value, values[index] * readRounds);
  // Under Wasm32 + prepareArenaAndLinkArtifact, each readLoop round evaluates
  // the uncached nullary `_boxed_const_1` default (`box (0 : UInt32)` = 40 B),
  // with zero Array allocation.
  assert.equal(result.memory.allocatedBytes, readRounds * BOXED_UINT32_BYTES,
    `read at ${index} allocated unexpected scratch memory`);
  assert.deepEqual(result.timings, {
    executeMs: 1,
    rewindMs: 1,
    totalMs: 2,
  });
}

const size = 16;
const allocationBytes = align8(32 + 4 * size);
const built = probe.buildOnly(size, 7);
assert.equal(built.memory.allocatedBytes,
  allocationBytes + 2 * BOXED_UINT32_BYTES);
const oddSize = 15;
const builtOdd = probe.buildOnly(oddSize, 7);
assert.equal(builtOdd.memory.allocatedBytes,
  align8(32 + 4 * oddSize) + 2 * BOXED_UINT32_BYTES,
  "odd-length buildOnly must round Array allocation size up to 8 bytes");
for (const rounds of [0, 1, 64]) {
  const unique = probe.updateUnique(size, 7, rounds);
  // Exclusive update allocates only one Array block plus (rounds + 2) boxed
  // UInt32 constants (initial 1, `rounds` updates of 7, final default 0).
  assert.equal(unique.memory.allocatedBytes,
    allocationBytes + (rounds + 2) * BOXED_UINT32_BYTES,
    `unique update allocated unexpected memory for ${rounds} rounds`);
}
for (const rounds of [0, 1, 4, 16]) {
  const shared = probe.updateShared(size, 7, rounds);
  const expectedCopies = toolchain === "leanprover/lean4:v4.33.0"
    ? rounds + 1 : rounds === 0 ? 1 : 2;
  // Shared update allocates `expectedCopies` Array blocks plus (2 * rounds + 2)
  // boxed UInt32 constants (initial 1, per-round 7 and default 0, final 0).
  assert.equal(shared.memory.allocatedBytes,
    allocationBytes * expectedCopies + (2 * rounds + 2) * BOXED_UINT32_BYTES,
    `shared update copy growth for ${rounds} rounds on ${toolchain}`);
}

const oddValues = [1, 4, 7];
const oddProbe = await createArrayProbe({
  bytes: readFileSync(path),
  values: oddValues,
});
assert.equal(oddProbe.inputBytes,
  align8(32 + 4 * oddValues.length) + oddValues.length * BOXED_UINT32_BYTES,
  "odd-length host input array must round Array allocation size up to 8 bytes");
assert.equal(oddProbe.readRepeated(2, 5).value, oddValues[2] * 5);
oddProbe.dispose();

assert.throws(() => probe.updateUnique(0x7fffffff, 0, 1),
  WebAssembly.RuntimeError);
assert.equal(probe.readRepeated(3, 2).value, values[3] * 2,
  "probe did not recover after a trapped call");
probe.dispose();
assert.throws(() => probe.readRepeated(0, 1), /disposed/);

console.log("PASS ordinary compiled Array mechanism probe");
