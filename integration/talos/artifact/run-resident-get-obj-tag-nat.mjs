import assert from "node:assert/strict";
import fs from "node:fs";
import { ConcreteHost } from "./concrete-host.mjs";

const [wasmPath, oraclePath] = process.argv.slice(2);
assert.ok(wasmPath && oraclePath,
  "usage: node run-resident-get-obj-tag-nat.mjs PATH.wasm ORACLE.json");

const oracle = JSON.parse(fs.readFileSync(oraclePath, "utf8"));
const module = new WebAssembly.Module(fs.readFileSync(wasmPath));
assert.deepEqual(WebAssembly.Module.imports(module), []);
const { exports } = await WebAssembly.instantiate(module, {});
const host = new ConcreteHost();
host.attachMemory(exports.memory);

function heapConstructor(tag) {
  return host.allocCtor({ tag, fields: ["tobject"], size: 1, usize: 0, ssize: 0 },
    [host.encodeTagged(37n)]);
}

const constructors = [host.encodeTagged(0n), heapConstructor(1),
  host.encodeTagged(2n), heapConstructor(3)];
const inputs = {
  largestImmediateNat: host.encodeTagged(2147483647n),
  boxedUInt64: host.box({ scalar: "uint64" }, [37n]),
  array: host.encode("object", host.allocateArray(
    [host.decode("tobject", host.encodeTagged(37n))], 1)),
  string: host.allocateString("tag"),
  bigNat: host.allocateNatural(2n ** 80n),
  bigInt: host.allocateInteger(-(2n ** 80n)),
};

const encodeNat = (value) => 2 * value + 1;
const before = new Uint8Array(exports.memory.buffer).slice();
assert.deepEqual(constructors.map((word) => exports.readObjectTag(0, word) >>> 0),
  oracle.constructors.map(encodeNat), "getObjTagNat constructor tags");
assert.deepEqual(constructors.map((word) => exports.readConstructorIndex(word) >>> 0),
  oracle.indices.map(encodeNat), "compiler-generated constructor indices");
for (const [label, word] of Object.entries(inputs)) {
  assert.equal(exports.readObjectTag(0, word) >>> 0, encodeNat(oracle[label]), label);
}
assert.deepEqual(new Uint8Array(exports.memory.buffer), before,
  "borrowed tag reads changed resident memory");

assert.equal(exports.readObjectTag(0, heapConstructor(243)) >>> 0, encodeNat(243));
assert.throws(() => exports.readObjectTag(0, heapConstructor(244)), WebAssembly.RuntimeError);
assert.throws(() => exports.readObjectTag(0, 0), WebAssembly.RuntimeError);
assert.throws(() => exports.readObjectTag(0, 6), WebAssembly.RuntimeError);
console.log("PASS import-free getObjTagNat and constructor indices agree with Lean RC1");
