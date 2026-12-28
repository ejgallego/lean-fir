import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {ConcreteHost} from "../../integration/talos/artifact/concrete-host.mjs"

const directory = ".deps/nat-headroom/banks"
const bytes = readFileSync(`${directory}/mixed-banks.wasm`)
assert(WebAssembly.validate(bytes), "mixed module must validate")
const module = new WebAssembly.Module(bytes)
assert.deepEqual(WebAssembly.Module.imports(module), [], "expected a closed linked module")
const layout = readFileSync(`${directory}/layout.tsv`, "utf8").trim().split("\t").map(Number)
assert.equal(layout.length, 5)
const [selector, first, second, report, finish] = layout
assert.equal(selector, 1024)
assert.equal(first, 1032)
assert.equal(second, first + 2 ** 20)
assert.equal(report, second + 2 ** 20)
assert.equal(finish, report + 65544)

const e = new WebAssembly.Instance(module).exports
assert.equal(e.memory.buffer.byteLength, 34 * 65536)
assert.equal(e.fir_heap_frontier() >>> 0, finish)
const host = new ConcreteHost()
host.attachMemory(e.memory)
host.attachResidentFrontier(e.fir_heap_frontier, e.fir_heap_set_frontier)

// Keep both operand pairs live throughout. Each invocation runs mod, power,
// mod, power. A two-limb remainder must survive the final power and later calls.
const y = 2n ** 65n + 1n
const big = 2n ** 64n + 23n
const args = [1n, big].map(r => host.allocateNatural(y * 2n ** 64n + r))
const b = host.allocateNatural(y)
host.synchronizeResidentFrontierBeforeImport()
const start = e.fir_heap_frontier() >>> 0
function snapshot(pointer) {
  const header = host.readHeader(pointer)
  assert.equal(header.rc, 1)
  return [pointer, new Uint8Array(e.memory.buffer, pointer, header.bytes).slice()]
}
const keep = [...args, b].map(snapshot)
const raw = new Uint8Array(e.memory.buffer)
raw.fill(0x5a, report + 8, finish)
keep.push([report, raw.slice(report, finish)])

function call(input, expected, growth, poison) {
  raw.fill(poison, selector, report)
  const result = e.zero(input, b) >>> 0
  host.synchronizeResidentFrontierBeforeImport()
  if (expected === 1n) {
    assert.equal(host.classify(result), "immediate")
    assert.equal(host.decodeImmediate(result), expected)
  } else {
    assert.equal(host.classify(result), "heap")
    assert(result >= start && result + 48 <= start + growth)
    const header = host.readHeader(result)
    assert.equal(header.bytes, 48)
    assert.equal(host.readNatural(result, header), expected)
    keep.push(snapshot(result))
  }
  assert.equal(e.fir_heap_frontier() >>> 0, start + growth)
  for (const [pointer, bytes] of keep) {
    assert.deepEqual(new Uint8Array(e.memory.buffer, pointer, bytes.length), bytes,
      "operand, published result or report changed")
  }
  assert.notEqual(raw[selector], poison)
  assert(raw.subarray(first, second).some(byte => byte !== poison))
  assert(raw.subarray(second, report).some(byte => byte !== poison))
}

// A released 48-byte block is reusable. Holding the heap remainder live
// requires one additional block, and no new block on the last invocation.
call(args[0], 1n, 48, 0xa5)
call(args[0], 1n, 48, 0x3c)
call(args[1], big, 96, 0x99)
call(args[0], 1n, 96, 0x55)
console.log("4 mixed calls passed, 96 bytes total growth, operands, result and report intact")
