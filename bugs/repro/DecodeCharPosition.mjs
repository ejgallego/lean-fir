// Runs the binary that DecodeCharPosition.lean writes.
import { readFileSync } from "node:fs";

const module = new WebAssembly.Module(readFileSync(".deps/decode-char/decode.wasm"));

function writeString(exports, str) {
  const utf8 = Buffer.from(str, "utf8");
  const bytes = Math.ceil((32 + utf8.length) / 8) * 8;
  const ptr = exports.fir_heap_alloc(bytes) >>> 0;
  // kind 4 (string), flags 2 (live), -, count 1, size, UTF-8 marker 1, length, -, -
  new Uint32Array(exports.memory.buffer, ptr, 8).set([4, 2, 1, bytes, 1, utf8.length, 0, 0]);
  new Uint8Array(exports.memory.buffer, ptr + 32, utf8.length).set(utf8);
  return ptr;
}

for (const [str, idx] of [["a", 0], ["é", 0], ["a", 1], ["", 0], ["é", 1]]) {
  const { exports } = new WebAssembly.Instance(module, {});
  const ptr = writeString(exports, str);
  let out;
  try { out = `returns ${exports.decode(ptr, 2 * idx + 1) >>> 0}`; } catch (e) { out = `traps: ${e.message}`; }
  console.log(`${JSON.stringify(str)} at ${idx}: ${out}`);
}
