import assert from "node:assert/strict"
import fs from "node:fs"

function load(name) {
  const bytes = fs.readFileSync(".deps/field-probes/" + name + ".wasm")
  assert(WebAssembly.validate(bytes))
  const module = new WebAssembly.Module(bytes)
  assert.deepEqual(WebAssembly.Module.imports(module), [])
  return new WebAssembly.Instance(module).exports
}
const read = load("uproj")
const write = load("uset")
const reserved = load("reserved")
const mixed = load("mixed")
const inputs = [0, 1, 0x7fffffff, 0x80000000, 0x80000001, 0xffffffff]
// Use a repeatable sequence after the fixed edge cases.
let a = 0x643708a7
for (let i = 0; i < 128; ++i) {
  a = (Math.imul(a, 1664525) + 1013904223) >>> 0
  inputs.push(a)
}
for (const value of inputs) {
  const p = write.main(value)
  // Check the bytes independently of the compiler-generated getters.
  const src = new Uint32Array(write.memory.buffer, p, 10)
  assert.deepEqual(Array.from(src.slice(0, 9)), [1, 2, 1, 40, 0, 0, 1, 0, value])
  const q = read.fir_heap_alloc(40)
  new Uint32Array(read.memory.buffer, q, 10).set(src)
  assert.equal(read.main(q) >>> 0, value)
  const obj = (value | 1) >>> 0
  const scalar = (~value) >>> 0
  const r = mixed.make(obj, value, scalar)
  const words = new Uint32Array(mixed.memory.buffer, r, 12)
  assert.deepEqual(Array.from(words.slice(4, 11)), [0, 1, 1, 4, obj, value, scalar])
  assert.equal(mixed.readU(r) >>> 0, value)
  assert.equal(mixed.readO(r) >>> 0, obj)
  assert.equal(mixed.readS(r) >>> 0, scalar)
}
assert.equal(reserved.main(1), 0)
assert.equal(reserved.main(3), 1)
console.log("PASS 4 closed modules, " + inputs.length + " USize values at slots 0 and 1, mixed object and packed scalar preserved, reserved local on both branches")
