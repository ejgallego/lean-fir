// Generate these closed modules with lake env lean --run bugs/repro/ClosureTakeInventory.lean.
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

console.log(`PASS closure take, ${passed} cases with full-memory comparison`);
