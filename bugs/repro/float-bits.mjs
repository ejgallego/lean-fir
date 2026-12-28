import { readFileSync } from "node:fs";
import assert from "node:assert/strict";

const root = ".deps/float-bits";
const functions = new Map();
const rows = readFileSync(root + "/results", "utf8").trim().split("\n");
let failures = 0;
for (const row of rows) {
  const [name, expected, ...args] = row.split(" ");
  if (!functions.has(name)) {
    const { instance } = await WebAssembly.instantiate(readFileSync(root + "/" + name + ".wasm"));
    const keys = Object.keys(instance.exports).filter(k => k.endsWith("_fir_bit_exact"));
    assert.equal(keys.length, 1, name);
    functions.set(name, instance.exports[keys[0]]);
  }
  const value = BigInt.asUintN(64, BigInt(functions.get(name)(...args.map(BigInt))));
  if (value !== BigInt(expected)) {
    console.error(name, args, "expected", BigInt(expected).toString(16), "got", value.toString(16));
    failures++;
  }
}
assert.equal(failures, 0);
console.log("PASS", rows.length, "raw-bit results across", functions.size, "float helpers");
