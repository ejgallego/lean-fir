// Run NatHeadroom.lean first. These optional boundary probes require a 64-bit
// engine that can grow Wasm32 memory to 65536 pages. Each case starts fresh.
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {ConcreteHost} from "../../integration/talos/artifact/concrete-host.mjs"

const modulus = 2 ** 32
const page = 2 ** 16
const budgets = new Map([
  ["Nat.div", [16, 40, 48, 56, 96]],
  ["Nat.mod", [16, 40, 48, 56, 96]],
  ["Nat.pow", [56, 64, 72, 80, 88, 96]],
])

// Each input and result here comes directly from the source run in Lean.
const rows = readFileSync(".deps/nat-headroom/samples.tsv", "utf8").trimEnd().split("\n")
const samples = rows.map(row => {
  const [name, x, y, result, charge] = row.split("\t")
  assert(budgets.has(name))
  const margins = budgets.get(name)
  assert(2 ** 20 - Number(charge) < margins[0])
  return {name, x: BigInt(x), y: BigInt(y), result: BigInt(result), margins}
})
assert.deepEqual(samples.map(s => s.name), Array.from(budgets.keys()))

// Controls for the exact-size product and the single-limb divisor path.
const controls = [
  {name: "Nat.mul", x: 2n ** 32n, y: 2n, margins: [56, 96]},
  {name: "Nat.div", x: 2n ** 33n, y: 2n ** 32n + 1n, margins: [16, 96]},
  {name: "Nat.mod", x: 2n ** 32n + 2n, y: 2n ** 32n + 1n, margins: [16, 96]},
]

function execute(module, x, y, slack, expected) {
  const e = new WebAssembly.Instance(module).exports
  const host = new ConcreteHost()
  host.attachMemory(e.memory)
  host.attachResidentFrontier(e.fir_heap_frontier, e.fir_heap_set_frontier)
  const a = host.allocateNatural(x), b = host.allocateNatural(y)
  host.synchronizeResidentFrontierBeforeImport()
  if (slack !== undefined) {
    assert.equal(slack % 8, 0)
    e.memory.grow((modulus - e.memory.buffer.byteLength) / page)
    assert.equal(e.memory.buffer.byteLength, modulus)
    e.fir_heap_set_frontier(modulus - slack)
    host.synchronizeResidentFrontierBeforeImport()
    assert.equal(e.fir_heap_frontier() >>> 0, modulus - slack)
  }
  const start = e.fir_heap_frontier() >>> 0
  const kept = [a, b].filter(p => host.classify(p) === "heap").map(p => {
    const {bytes, rc} = host.readHeader(p)
    assert.equal(rc, 1)
    return [p, new Uint8Array(e.memory.buffer, p, bytes).slice()]
  })
  let reply
  try {
    reply = e.zero(a, b) >>> 0
  } catch (error) {
    assert(error instanceof WebAssembly.RuntimeError)
    assert.equal(e.fir_heap_frontier() >>> 0, modulus - 1, "unmarked trap")
    return "OOM"
  }
  host.synchronizeResidentFrontierBeforeImport()
  const actual = host.classify(reply) === "immediate"
    ? host.decodeImmediate(reply)
    : host.readNatural(reply, host.readHeader(reply))
  assert.equal(actual, expected)
  for (const [p, copy] of kept) {
    assert.deepEqual(new Uint8Array(e.memory.buffer, p, copy.length), copy, "borrowed input changed")
  }
  return (e.fir_heap_frontier() >>> 0) - start
}

let trials = 0, traps = 0
for (const {name, x, y, margins, result} of [...samples, ...controls]) {
  const bytes = readFileSync(`.deps/nat-headroom/${name}.wasm`)
  assert(WebAssembly.validate(bytes))
  const module = new WebAssembly.Module(bytes)
  assert.deepEqual(WebAssembly.Module.imports(module), [])
  const value = {
    "Nat.div": () => x / y, "Nat.mod": () => x % y,
    "Nat.pow": () => x ** y, "Nat.mul": () => x * y,
  }[name]()
  if (result !== undefined) assert.equal(result, value, "source disagrees with BigInt")
  const results = []
  for (const margin of [undefined, ...margins]) {
    const growth = execute(module, x, y, margin, value)
    ++trials
    if (growth === "OOM") {
      ++traps
      // An implementation that uses less scratch can pass every probe.
      assert(result !== undefined && margin < 96, "a control or roomy run trapped")
    }
    results.push(`${margin ?? "normal"}=${growth}`)
  }
  console.log(`${name} ${x} ${y} → ${value}   ${results.join(" ")}`)
}
console.log(`${trials} trials, ${traps} marked exhaustion traps. Each pair shows free bytes and cursor growth.`)
