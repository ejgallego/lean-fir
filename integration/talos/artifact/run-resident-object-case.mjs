import assert from "node:assert/strict";
import fs from "node:fs";

import { ConcreteHost } from "./concrete-host.mjs";
import { legacyTagFixture } from "./legacy-tag-fixture.mjs";

const path = process.argv[2];
if (path === undefined) {
  throw new Error("usage: node run-resident-object-case.mjs PATH.wasm");
}

const bytes = fs.readFileSync(path);
assert.ok(WebAssembly.validate(bytes), "resident object-case module is invalid");
const module = new WebAssembly.Module(bytes);
assert.deepStrictEqual(WebAssembly.Module.imports(module), [],
  "resident object-case retained imports");

const host = new ConcreteHost([]);
const instance = await WebAssembly.instantiate(module, {});
assert.ok(instance.exports.memory instanceof WebAssembly.Memory,
  "resident object-case does not export module-owned memory");
host.attachMemory(instance.exports.memory);

const constructorZero = host.encode("tobject", { kind: "tagged", payload: 0n });
assert.equal(instance.exports.main(constructorZero) >>> 0, 0,
  "resident object-case did not select constructor tag zero");

const largest = host.encode("tobject", { kind: "tagged", payload: 0x7fffffffn });
assert.equal(instance.exports.main(largest) >>> 0, 5,
  "resident object-case did not select the default for the largest tag");
const promotedUInt32Size = legacyTagFixture(host, 0x100000000n);
assert.equal(instance.exports.main(promotedUInt32Size) >>> 0, 5,
  "resident object-case truncated UInt32.size to constructor tag zero");

console.log("PASS resident object-case handles Wasm32 tags and the legacy wide discriminator");
