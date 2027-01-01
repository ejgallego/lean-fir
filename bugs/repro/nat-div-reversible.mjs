// Run lake env lean --run bugs/repro/NatHeadroom.lean first. The boundary
// cases need a 64-bit engine supporting 65536 Wasm32 memory pages.
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {ConcreteHost} from "../../integration/talos/artifact/concrete-host.mjs"

const modulus = 2 ** 32
const bytes = n => n < 2n ** 31n ? 0 : 32 + 8 * Math.ceil(n.toString(2).length / 64)
let tests = 0

for (const name of ["Nat.div", "Nat.mod"]) {
  const wasm = new WebAssembly.Module(readFileSync(`.deps/nat-headroom/${name}.wasm`))
  assert.deepEqual(WebAssembly.Module.imports(wasm), [])
  function instance() {
    const e = new WebAssembly.Instance(wasm).exports
    const host = new ConcreteHost()
    host.attachMemory(e.memory)
    host.attachResidentFrontier(e.fir_heap_frontier, e.fir_heap_set_frontier)
    return {e, host}
  }

  const shared = instance()
  function check(x, y, {slack, alias = false, rc = 1} = {}) {
    const {e, host} = slack === undefined ? shared : instance()
    const expected = name === "Nat.div" ? (y ? x / y : 0n) : (y ? x % y : x)
    const cost = bytes(expected)
    const a = host.allocateNatural(x), b = alias ? a : host.allocateNatural(y)
    if (alias) assert.equal(x, y)
    if (rc !== 1) host.writeHeader(a, {...host.readHeader(a), persistent: rc === 0, rc})
    host.synchronizeResidentFrontierBeforeImport()
    if (slack !== undefined) {
      e.memory.grow((modulus - e.memory.buffer.byteLength) / 65536)
      e.fir_heap_set_frontier(modulus - slack)
      host.synchronizeResidentFrontierBeforeImport()
      assert.equal(e.fir_heap_frontier() >>> 0, modulus - slack)
    }
    const start = e.fir_heap_frontier() >>> 0
    const snapshot = p => new Uint8Array(e.memory.buffer, p, host.readHeader(p).bytes).slice()
    const saved = [a, b].filter(p => host.classify(p) === "heap").map(p => [p, snapshot(p)])
    if (slack !== undefined && slack <= cost) {
      assert.throws(() => e.zero(a, b), WebAssembly.RuntimeError)
      assert.equal(e.fir_heap_frontier() >>> 0, modulus - 1, "unmarked trap")
    } else {
      const result = e.zero(a, b) >>> 0
      host.synchronizeResidentFrontierBeforeImport()
      assert.equal((e.fir_heap_frontier() >>> 0) - start, cost)
      if (cost === 0) {
        assert.equal(host.classify(result), "immediate")
        assert.equal(host.decodeImmediate(result), expected)
      } else {
        assert.equal(result, start)
        assert.equal(host.readHeader(result).bytes, cost)
        assert.equal(host.readHeader(result).rc, 1)
        assert.equal(host.readNatural(result), expected)
      }
    }
    for (const [p, before] of saved) assert.deepEqual(snapshot(p), before, "operand changed")
    tests++
  }

  const y = 2n ** 64n
  for (const rc of [0, 1, 3]) {
    const w = 2n ** 383n + 11n
    check(w, w, {alias: true, rc, slack: 8})
    for (const slack of [8, 40, 48, 56]) check(2n ** 96n, y, {rc, slack})
    // Both results span multiple limbs. Exercise the second pass and OOM.
    const d = 2n ** 131n + 3n
    for (const slack of [48, 56, 64]) check(d * (2n ** 129n + 7n) - 1n, d, {rc, slack})
  }
  const boundary = [0n, 1n, 2n, 2n ** 31n - 1n, 2n ** 31n, y - 1n, y, y + 1n]
  for (const x of boundary) for (const d of boundary) check(x, d)

  let seed = 42n
  function bits(n) {
    let v = 1n
    for (let i = 0; i < n; i += 64) {
      seed = BigInt.asUintN(64, 6364136223846793005n * seed + 1442695040888963407n)
      v = v << 64n | seed
    }
    return BigInt.asUintN(n - 1, v) | (1n << BigInt(n - 1))
  }
  for (const n of [65, 66, 95, 96, 97, 125, 126, 127, 128, 129, 130, 191, 192, 193,
                   259, 384, 512, 1025, 4096]) {
    const h = 1n << BigInt(n - 1)
    for (const d of [h, h + 1n, h + (h >> 31n) - 1n, 2n * h - 1n, bits(n)]) {
      for (const q of [...boundary, bits(127), bits(128), bits(129), bits(511)]) {
        for (const r of [...boundary.slice(0, -1), d - 1n]) check(q * d + r, d)
      }
    }
  }
  for (let i = 0; i < 2000; i++) {
    const d = bits(65 + Number(seed % 1024n)), q = bits(1 + Number(seed % 1024n))
    check(q * d + bits(1 + Number(seed % 1024n)) % d, d)
  }
}
console.log("PASS", tests, "Nat.div and Nat.mod differential checks")
