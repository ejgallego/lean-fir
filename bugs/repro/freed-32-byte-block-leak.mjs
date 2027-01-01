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

  // Second call on the same instance (the free lists are now warm).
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

    // Each size needs one block, whatever the number of rounds. The second call needs none.
    const uses32 = entry !== "arrayCap1PushDrop";
    const uses40 = entry !== "arrayEmptyDropOnly";
    assert.equal(r.deltaCold, (uses32 ? 32 : 0) + (uses40 ? 40 : 0),
      `${entry} grew with the number of rounds`);
    assert.equal(r.deltaWarm, 0, `${entry} grew on the second call`);
    assert.equal(r.dead32Cold, uses32 ? 1 : 0);
    assert.equal(r.dead40Cold, uses40 ? 1 : 0);
    assert.equal(r.dead32AfterTwo, r.dead32Cold);
    assert.equal(r.freeHead32 !== 0, uses32, `${entry} 32-byte free list`);
    assert.equal(r.freeHead40 !== 0, uses40, `${entry} 40-byte free list`);
  }
}

console.log("PASS: freed 32-byte blocks are reused; heap growth does not depend on the number of rounds.");
