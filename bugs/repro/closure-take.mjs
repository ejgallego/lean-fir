// Generate with ClosureTakeInventory.lean and ClosureApplicationProgram.lean in bugs/repro.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const parent = 1064;
const child = 1024;
const frozen = 2 ** 31;
const limit = frozen - 1;
let passed = 0;

for (const kind of ["object", "erased", "scalar"]) {
  const wasm = new WebAssembly.Module(readFileSync(`.deps/closure-take/${kind}.wasm`));
  assert.deepEqual(WebAssembly.Module.imports(wasm), []);

  function run({ slot = child, count = 2, childCount = 1, childFlags = 2,
                 flags = 2, arity = 2, parentAfter = 1, childAfter = 2,
                 matched = 1, twice = false } = {}) {
    const { memory, matchClosure } = new WebAssembly.Instance(wasm).exports;
    const data = new DataView(memory.buffer);
    const write = (base, words) => words.forEach((v, i) => data.setUint32(base + 4*i, v, true));
    write(child, [3, childFlags, childCount, 40, 5, 5, 0, 0]);
    write(parent, [2, flags, count, 40, 0, arity, 1, 0, slot, 0]);
    const expected = new DataView(memory.buffer.slice(0));
    expected.setUint32(parent + 8, parentAfter, true);
    expected.setUint32(child + 8, kind === "scalar" ? childCount : childAfter, true);
    assert.equal(matchClosure(parent), matched);
    // Erased-only applications have no outstanding projections. A second
    // match on the still-shared parent detects stale application globals.
    if (twice) {
      expected.setUint32(parent + 8, parentAfter - 1, true);
      expected.setUint32(child + 8, childAfter + 1, true);
      assert.equal(matchClosure(parent), 1);
    }
    assert.deepEqual(new Uint8Array(memory.buffer), new Uint8Array(expected.buffer),
                     `unexpected writes for ${kind}, child ${slot}, parent RC ${count}`);
    passed++;
  }

  run();
  run({ slot: 0, childAfter: 1 });
  run({ slot: 17, childAfter: 1 });
  run({ childFlags: 3, childAfter: 1 });
  run({ childCount: limit, childAfter: frozen });
  run({ childCount: frozen, childAfter: frozen });
  run({ count: limit, parentAfter: limit - 1 });
  run({ count: frozen, parentAfter: frozen });
  run({ flags: 3, parentAfter: 2, childAfter: 1 });
  run({ arity: 3, matched: 0, parentAfter: 2, childAfter: 1 });
  if (kind === "erased") run({ count: 3, parentAfter: 2, twice: true });
}

// The combined fixture exports calls to the actual linked matchers,
// projections and allocator. Check intermediate states as well as reuse.
const application = new WebAssembly.Module(readFileSync(".deps/closure-take/application.wasm"));
assert.deepEqual(WebAssembly.Module.imports(application), []);

function applicationRun({ alias, erased }) {
  const {
    memory, matchMixed, matchErased, first, last,
    fir_heap_alloc: allocate, fir_heap_frontier: frontier,
  } = new WebAssembly.Instance(application).exports;
  const left = allocate(32);
  const right = alias ? left : allocate(32);
  const mixed = allocate(56);
  const empty = [allocate(40), allocate(40)];
  const end = frontier();
  const actual = new DataView(memory.buffer);
  const write = (view, base, words) =>
    words.forEach((value, i) => view.setUint32(base + 4*i, value, true));
  const occurrences = 1 + Number(alias) + Number(erased);
  write(actual, right, [1, 2, 1, 32, 0, 0, 0, 0]);
  write(actual, left, [1, 2, occurrences, 32, 0, 0, 0, 0]);
  write(actual, mixed, [2, 2, 2, 56, 1, 4, 3, 1, left, 0, erased ? left : 0, 0, right, 0]);
  for (const address of empty) write(actual, address, [2, 2, 1, 40, 0, 2, 1, 0, 0, 0]);
  const expected = new DataView(memory.buffer.slice(0));
  const check = (stage) => {
    assert.equal(frontier(), end);
    assert.deepEqual(new Uint8Array(memory.buffer), new Uint8Array(expected.buffer),
                     `${stage}, alias=${alias}, nonzero erased=${erased}`);
    passed++;
  };
  const bucket = (size) => 4 * (size / 8 - 1);
  function release(address, size) {
    write(expected, address, [255, 0, 0, size, 0, 0, 0, 0,
                              expected.getUint32(bucket(size), true)]);
    write(expected, bucket(size), [address]);
  }
  function reuse(address, size) {
    assert.equal(allocate(size), address);
    write(expected, bucket(size), [expected.getUint32(address + 32, true)]);
    check("reused released address");
  }

  assert.equal(matchErased(mixed), 0);
  check("miss");
  assert.equal(matchMixed(mixed), 1);
  write(expected, mixed + 8, [1]);
  write(expected, left + 8, [2 * occurrences]);
  if (!alias) write(expected, right + 8, [2]);
  check("shared match retains every occurrence");
  assert.equal(first(mixed), left);
  check("shared first projection");
  assert.equal(last(mixed), right);
  check("shared last projection");

  assert.equal(matchMixed(mixed), 1);
  write(expected, mixed + 8, [0]);
  check("exclusive match holds the block");
  assert.equal(first(mixed), left);
  check("first projection holds the block");
  assert.equal(last(mixed), right);
  release(mixed, 56);
  check("final projection releases the block");
  for (const address of empty) {
    assert.equal(matchErased(address), 1);
    release(address, 40);
    check("erased-only match releases immediately");
  }
  reuse(empty[1], 40);
  reuse(mixed, 56);
  reuse(empty[0], 40);
}

for (const alias of [false, true]) {
  for (const erased of [false, true]) applicationRun({ alias, erased });
}

console.log(`PASS closure take and projection, ${passed} full-memory comparisons`);

// The closure-enabled source checker and the source machine are exercised in
// ClosureApplicationProgram.lean. These two applications use canonical zero.
for (const shared of [false, true]) {
  const wasm = new WebAssembly.Module(
    readFileSync(`.deps/closure-take/observe-${shared}.wasm`));
  assert.deepEqual(WebAssembly.Module.imports(wasm), []);
  const { memory, observe, fir_heap_frontier: frontier } = new WebAssembly.Instance(wasm).exports;
  const start = frontier();
  for (const word of [0xfedcba9876543210n, 0n, 0xffffffffffffffffn]) {
    assert.equal(observe(word), Number(shared));
    assert.equal(frontier(), start + 40 + 48, "the second invocation must reuse both blocks");
    const view = new DataView(memory.buffer);
    for (const [address, size] of [[start, 40], [start + 40, 48]]) {
      assert.equal(view.getUint32(address, true), 255);
      assert.equal(view.getUint32(address + 12, true), size);
      assert.equal(view.getUint32(4 * (size / 8 - 1), true), address);
    }
    assert.equal(view.getBigUint64(start + 40 + 40, true), 0n, "erased capture");
  }
}

console.log("PASS compiled closure sharing and block reuse, 2 programs with 3 invocations each");
