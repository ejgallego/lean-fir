import assert from "node:assert/strict";
import fs from "node:fs";

const wasmPath = ".deps/tmp/freed-32-byte-block-leak.wasm";
const bytes = fs.readFileSync(wasmPath);
assert(WebAssembly.validate(bytes), "invalid Wasm binary");

const module = new WebAssembly.Module(bytes);
assert.deepEqual(WebAssembly.Module.imports(module), [], "expected closed module");

// Bucket table lives at [0, 1024): slot(bytes) = ((bytes >>> 3) - 1) & 255, offset = 4 * slot.
const bucketOffset = (allocBytes) => (((allocBytes >>> 3) - 1) & 255) * 4;
const BUCKET_32_OFF = bucketOffset(32); // 12
const BUCKET_40_OFF = bucketOffset(40); // 16

function scanArena(memory, start, end) {
  const view = new DataView(memory.buffer);
  let cursor = start;
  let dead32 = 0;
  let dead40 = 0;
  let deadOther = 0;
  let live = 0;
  while (cursor < end) {
    const kind = view.getUint32(cursor + 0, true);
    const flags = view.getUint32(cursor + 4, true);
    const rc = view.getUint32(cursor + 8, true);
    const allocBytes = view.getUint32(cursor + 12, true);
    assert(allocBytes >= 32 && (allocBytes & 7) === 0,
      `invalid block size ${allocBytes} at ${cursor}`);
    if (kind === 255 && flags === 0 && rc === 0) {
      if (allocBytes === 32) dead32++;
      else if (allocBytes === 40) dead40++;
      else deadOther++;
    } else {
      live++;
    }
    cursor += allocBytes;
  }
  assert.equal(cursor, end, "arena walk did not land on final frontier");
  return {
    dead32,
    dead40,
    deadOther,
    live,
    freeHead32: view.getUint32(BUCKET_32_OFF, true),
    freeHead40: view.getUint32(BUCKET_40_OFF, true),
  };
}

function measure(entry, rounds) {
  const inst = new WebAssembly.Instance(module, {});
  const exp = inst.exports;
  const initialFrontier = exp.fir_heap_frontier() >>> 0;
  const ret1 = exp[entry](rounds) >>> 0;
  assert.equal(ret1, 0);
  const afterFirst = exp.fir_heap_frontier() >>> 0;
  const scan1 = scanArena(exp.memory, initialFrontier, afterFirst);

  // Second call on the same instance (40-byte free list is now warm).
  const ret2 = exp[entry](rounds) >>> 0;
  assert.equal(ret2, 0);
  const afterSecond = exp.fir_heap_frontier() >>> 0;
  const scan2 = scanArena(exp.memory, initialFrontier, afterSecond);

  return {
    entry,
    rounds,
    initialFrontier,
    finalFrontier: afterFirst,
    deltaCold: afterFirst - initialFrontier,
    deltaWarm: afterSecond - afterFirst,
    dead32Cold: scan1.dead32,
    dead40Cold: scan1.dead40,
    liveCold: scan1.live,
    freeHead32: scan1.freeHead32,
    freeHead40: scan1.freeHead40,
    dead32AfterTwo: scan2.dead32,
  };
}

const scenarios = [
  "arrayEmptyGrowDrop",
  "arrayEmptyDropOnly",
  "stringEmptyGrowDrop",
  "byteArrayEmptyGrowDrop",
  "arrayCap1PushDrop",
];
const roundCounts = [100, 1000, 10000];

for (const entry of scenarios) {
  for (const n of roundCounts) {
    const r = measure(entry, n);
    console.log(JSON.stringify(r));

    assert.equal(r.liveCold, 0, `${entry} leaked live objects`);
    assert.equal(r.freeHead32, 0, `${entry} unexpectedly populated 32-byte free list`);

    if (entry === "arrayEmptyGrowDrop" || entry === "stringEmptyGrowDrop" ||
        entry === "byteArrayEmptyGrowDrop") {
      assert.equal(r.deltaCold, 40 + 32 * n);
      assert.equal(r.deltaWarm, 32 * n);
      assert.equal(r.dead32Cold, n);
      assert.equal(r.dead40Cold, 1);
      assert.notEqual(r.freeHead40, 0);
      assert.equal(r.dead32AfterTwo, 2 * n);
    } else if (entry === "arrayEmptyDropOnly") {
      assert.equal(r.deltaCold, 32 * n);
      assert.equal(r.deltaWarm, 32 * n);
      assert.equal(r.dead32Cold, n);
      assert.equal(r.dead40Cold, 0);
      assert.equal(r.freeHead40, 0);
      assert.equal(r.dead32AfterTwo, 2 * n);
    } else if (entry === "arrayCap1PushDrop") {
      // Control: 40-byte blocks are recycled and reused on every round.
      assert.equal(r.deltaCold, 40);
      assert.equal(r.deltaWarm, 0);
      assert.equal(r.dead32Cold, 0);
      assert.equal(r.dead40Cold, 1);
      assert.notEqual(r.freeHead40, 0);
    }
  }
}

console.log("CONFIRMED: freed 32-byte blocks are never reused (delta = 32 * N bytes/call; 40-byte control delta = 0 warm).");
