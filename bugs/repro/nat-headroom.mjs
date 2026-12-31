// Run NatHeadroom.lean first. These optional boundary probes require a 64-bit
// engine that can grow Wasm32 memory to 65536 pages. Each boundary case starts fresh.
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {ConcreteHost} from "../../integration/talos/artifact/concrete-host.mjs"

// --private runs the isolated linked experiment. Demand the same cold
// allocation bound for the wider inputs and poison all temporary bytes.
const privateTrial = process.argv[2] === "--private"
const mixed = process.argv.at(-1) === "--sweep"
assert.deepEqual(process.argv.slice(2), [privateTrial && "--private", mixed && "--sweep"].filter(Boolean))
const directory = ".deps/nat-headroom"
const modulus = 2 ** 32
const page = 2 ** 16
const budgets = new Map([
  ["Nat.div", [16, 40, 48, 56, 96]],
  ["Nat.mod", [16, 40, 48, 56, 96]],
  ["Nat.pow", [56, 64, 72, 80, 88, 96]],
])

// These are diagnostic probes for the remaining fallbacks. The last
// margin in each row must still succeed if their workspace changes.
const wideBudgets = new Map([
  ["Nat.div", [64, 96, 104]],
  ["Nat.mod", [8, 48, 56]],
  ["Nat.pow", [64, 88, 96]],
])

const extraBudgets = new Map([
  ["Int.mul", [8, 40, 48]],
  ["Nat.shiftLeft", [56, 64, 80, 88]],
])

// Each input and result here comes directly from the source run in Lean.
function samples(file, limits) {
  const rows = readFileSync(`${directory}/${file}.tsv`, "utf8").trimEnd().split("\n")
  const data = rows.map(row => {
    const [name, x, y, result, charge] = row.split("\t")
    assert(limits.has(name))
    const margins = limits.get(name)
    assert(0 <= 2 ** 20 - Number(charge) && 2 ** 20 - Number(charge) < margins[0])
    return {name, x: BigInt(x), y: BigInt(y), result: BigInt(result), margins}
  })
  assert.deepEqual(data.map(s => s.name), Array.from(limits.keys()))
  return data
}

// Controls for the exact-size product and the single-limb divisor path.
const controls = [
  {name: "Nat.mul", x: 2n ** 32n, y: 2n, margins: [56, 96]},
  {name: "Nat.div", x: 2n ** 33n, y: 2n ** 32n + 1n, margins: [16, 96]},
  {name: "Nat.mod", x: 2n ** 32n + 2n, y: 2n ** 32n + 1n, margins: [16, 96]},
]

function resultBytes(value, signed = false) {
  if (signed ? value >= -(2n ** 30n) && value < 2n ** 30n : value < 2n ** 31n) return 0
  if (value < 0n) value = -value
  return 32 + 8 * Math.ceil(value.toString(2).length / 64)
}

function load(name) {
  const bytes = readFileSync(`${directory}/${privateTrial ? "banks/" : ""}${name}.wasm`)
  assert(WebAssembly.validate(bytes))
  const module = new WebAssembly.Module(bytes)
  assert.deepEqual(WebAssembly.Module.imports(module), [])
  const layout = privateTrial
    ? readFileSync(`${directory}/banks/${name}.tsv`, "utf8").trim().split("\t").map(Number)
    : undefined
  return {module, name, layout}
}

function instantiate({module, name, layout}) {
  const e = new WebAssembly.Instance(module).exports
  const host = new ConcreteHost()
  host.attachMemory(e.memory)
  host.attachResidentFrontier(e.fir_heap_frontier, e.fir_heap_set_frontier)
  let frame
  if (layout) {
    const [tableEnd, first, report, heap] = layout
    const capacity = name === "Nat.pow" ? 2 ** 21 : 2 ** 19
    assert.deepEqual(layout, [1024, tableEnd + 8, first + capacity, report + 65544])
    assert.equal(e.memory.buffer.byteLength, Math.ceil(heap / page) * page)
    assert.equal(e.fir_heap_frontier() >>> 0, heap)
    const low = new Uint8Array(e.memory.buffer, 0, heap)
    low.fill(0xa5, tableEnd, report)
    low.fill(0x5a, report + 8)
    frame = [[0, low.slice(0, tableEnd)], [report, low.slice(report)]]
  }
  return {e, host, frame, signed: name === "Int.mul"}
}

function execute({e, host, frame, signed}, x, y, slack, expected, repeated = false) {
  const allocate = v => signed ? host.allocateInteger(v) : host.allocateNatural(v)
  const a = allocate(x), b = allocate(y)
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
    ? (signed ? BigInt.asIntN(31, host.decodeImmediate(reply)) : host.decodeImmediate(reply))
    : (signed ? host.readInteger(reply) : host.readNatural(reply))
  assert.equal(actual, expected)
  if (resultBytes(expected, signed) === 0) {
    assert.equal(host.classify(reply), "immediate")
  } else {
    assert.notEqual(reply, a)
    assert.notEqual(reply, b)
    if (!repeated || privateTrial) assert(reply >= start, "expected a fresh result")
    if (privateTrial) assert.equal(reply, start)
    const header = host.readHeader(reply)
    assert.equal(header.rc, 1)
    assert.equal(header.bytes, resultBytes(expected, signed))
  }
  for (const [p, copy] of kept.concat(frame ?? [])) {
    assert.deepEqual(new Uint8Array(e.memory.buffer, p, copy.length), copy, "protected bytes changed")
  }
  return (e.fir_heap_frontier() >>> 0) - start
}

function probe(inputs, diagnostic) {
  let trials = 0, traps = 0
  for (const {name, x, y, margins, result} of inputs) {
    const module = load(name)
    const value = {
      "Int.mul": () => x * y, "Nat.shiftLeft": () => x << y,
      "Nat.div": () => x / y, "Nat.mod": () => x % y,
      "Nat.pow": () => x ** y, "Nat.mul": () => x * y,
    }[name]()
    if (result !== undefined) assert.equal(result, value, "source disagrees with BigInt")
    const bytes = resultBytes(value, name === "Int.mul")
    const results = []
    for (const margin of [undefined, ...margins]) {
      const growth = execute(instantiate(module), x, y, margin, value)
      ++trials
      if (growth === "OOM") {
        ++traps
        assert(diagnostic && margin < margins.at(-1), "unexpected exhaustion")
      } else if (diagnostic) {
        assert(growth >= bytes && growth < margins.at(-1))
      } else {
        assert.equal(growth, bytes, "extra frontier growth")
      }
      results.push(`${margin ?? "normal"}=${growth}`)
    }
    console.log(`${name} ${x} ${y} → ${value}   ${results.join(" ")}`)
  }
  console.log(`${trials} ${diagnostic ? "fallback" : "regression"} trials, ${traps} marked exhaustion traps.`)
}

const fixed = samples("samples", budgets)
const wide = samples("wide", wideBudgets)
if (privateTrial) {
  probe([...fixed, ...controls.filter(c => c.name !== "Nat.mul"), ...wide], false)
} else {
  probe(wide, true)
  probe([...fixed, ...controls, ...samples("extra", extraBudgets),
    {name: "Int.mul", x: 2n ** 31n, y: 0n, margins: [8, 256]},
    {name: "Int.mul", x: -(2n ** 65n), y: 2n ** 65n, margins: [64, 512]},
    {name: "Int.mul", x: -(2n ** 30n), y: -1n, margins: [48]},
    {name: "Nat.shiftLeft", x: 2n ** 64n + 1n, y: 64n, margins: [64, 256]},
    {name: "Nat.shiftLeft", x: 2n ** 65n, y: 0n, margins: [56]},
  ], false)
  // Large counts must not wrap on conversion to a Wasm32 limb offset.
  for (const n of [2n ** 35n, 2n ** 64n + 1n]) {
    const shift = load("Nat.shiftLeft")
    assert.equal(execute(instantiate(shift), 0n, n, 8, 0n), 0)
    assert.equal(execute(instantiate(shift), 1n, n, 56, undefined), "OOM")
  }
}

// Reuse a single instance of each operation. In particular every new
// power starts with whatever selector and limbs the last call left.
function sweep() {
  const states = new Map()
  const corrections = [0, 0, 0]
  let calls = 0, bounded = 0
  function check(name, x, y, value, direct) {
    if (!states.has(name)) states.set(name, instantiate(load(name)))
    const growth = execute(states.get(name), x, y, undefined, value, true)
    assert.notEqual(growth, "OOM")
    if (name === "Int.mul" || name === "Nat.shiftLeft") {
      assert.equal(growth, resultBytes(value, name === "Int.mul"), `${name} with ${x} and ${y}`)
      ++bounded
    } else if (privateTrial || direct) {
      // The public fallback may have released a block of this size.
      assert(growth === resultBytes(value) || (!privateTrial && growth === 0),
        `${name} with ${x} and ${y} advanced by ${growth} bytes`)
      ++bounded
    }
    ++calls
  }
  let seed = 0x1234fedcba987650n
  function random() {
    seed = BigInt.asUintN(64, seed * 6364136223846793005n + 0x721n)
    return seed
  }
  function bits(width) {
    let n = 1n
    for (let i = 1; i < width; i += 64) n = (n << 64n) | random()
    return BigInt.asUintN(width - 1, n) | (1n << BigInt(width - 1))
  }
  function division(x, y) {
    const width = y.toString(2).length
    const short = x.toString(2).length - width < 32
    if (x > y && short) {
      const shift = BigInt(width - 32)
      const delta = Number((x >> shift) / (y >> shift) - x / y)
      assert(delta >= 0 && delta <= 2)
      ++corrections[delta]
    }
    check("Nat.div", x, y, x / y, short)
    check("Nat.mod", x, y, x % y, short)
  }
  if (!privateTrial) {
    const values = [0n, 1n, 2n]
    for (const width of [30, 31, 32, 63, 64, 65, 96, 127, 128, 191, 256]) {
      const n = 1n << BigInt(width)
      values.push(n - 1n, n, n + 1n)
    }
    for (const x of values) {
      for (const y of values) {
        for (const a of [x, -x]) for (const b of [y, -y]) check("Int.mul", a, b, a * b, true)
      }
      for (const n of [0n, 1n, 30n, 31n, 32n, 63n, 64n, 65n, 127n, 128n, 257n, 4096n]) {
        check("Nat.shiftLeft", x, n, x << n, true)
      }
    }
    for (let i = 0; i < 500; ++i) {
      const x = bits(1 + Number(random() % 1024n))
      const y = bits(1 + Number(random() % 1024n))
      const n = random() % 1024n
      check("Int.mul", -x, y, -x * y, true)
      check("Nat.shiftLeft", x, n, x << n, true)
    }
    seed = 0x1234fedcba987650n
  }
  const quotients = [1n, 2n, 0x7fffffffn, 0x80000000n, 0xfffffffdn, 0xffffffffn, 0x100000000n, 0x100000001n]
  for (const width of [65, 66, 95, 96, 97, 125, 126, 127, 128, 129, 130, 191, 192, 193, 259, 384, 512, 1025, 4096]) {
    const high = 1n << BigInt(width - 1)
    for (const y of [high, high + 1n, high + (high >> 31n) - 1n, 2n * high - 1n, bits(width)]) {
      for (const q of quotients) {
        for (const r of [0n, 1n, 2n ** 31n - 1n, 2n ** 31n, 2n ** 64n - 1n, 2n ** 64n, y - 1n]) {
          division(q * y + r, y)
        }
      }
    }
  }
  for (let i = 0; i < 2500; ++i) {
    const width = 65 + Number(random() % 961n)
    const y = bits(width)
    division(bits(1 + Number(random() % 40n)) * y + bits(1 + Number(random() % BigInt(width))) % y, y)
  }
  assert(corrections.every(n => n > 0))
  function power(x, y) {
    const result = y === 0n ? 1n : x < 2n ? x : x ** y
    check("Nat.pow", x, y, result, result < 2n ** 64n || !(x & (x - 1n)) || y <= 1n)
  }
  const bases = [0n, 1n, 2n, 3n, 4n, 5n, 15n, 19n, 255n, 256n, 65535n, 65536n,
    2n ** 31n - 1n, 2n ** 31n, 2n ** 31n + 1n, 2n ** 32n - 1n, 2n ** 32n,
    2n ** 32n + 1n, 2n ** 63n - 1n, 2n ** 63n, 2n ** 64n - 1n, 2n ** 64n,
    2n ** 64n + 1n, 2n ** 127n, 2n ** 128n, 2n ** 128n + 3n, 2n ** 130n]
  for (const x of bases) {
    for (const y of [0n, 1n, 2n, 3n, 4n, 7n, 8n, 13n, 16n, 20n, 30n, 31n, 32n, 33n,
      40n, 62n, 63n, 64n, 65n, 127n, 129n, 255n, 257n]) power(x, y)
  }
  for (const x of [0n, 1n]) {
    for (const y of [2n ** 31n - 1n, 2n ** 31n, 2n ** 64n, 2n ** 255n + 37n]) power(x, y)
  }
  seed = 0x1234fedcba987650n
  for (let i = 0; i < 1200; ++i) power(bits(1 + Number(random() % 136n)), random() % 61n)
  for (let i = 1n; i < 500n; i += 3n) power(1n << i, 1n + random() % 261n)
  for (const y of [1024n, 65535n, 65536n, 65537n]) power(2n, y)
  console.log(`${calls} mixed calls, ${bounded} allocation bounds checked, corrections 0/1/2 = ${corrections.join("/")}`)
}

if (mixed) sweep()
