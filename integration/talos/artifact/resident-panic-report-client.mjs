import assert from "node:assert/strict";
import { PanicReportReader } from "./panic-report-reader.mjs";

const HEADER_BYTES = 32;
const HEAP_BASE = 1024;
const PAGE_BYTES = 65536;
const text = new TextEncoder();
const ascii = (length, letter = "x") => text.encode(letter.repeat(length));
const trap = WebAssembly.RuntimeError;
const BOUNDS = text.encode("Error: index out of bounds");

function writeString(exports, address, bytes, claimedLength = bytes.length) {
  const allocation = (HEADER_BYTES + bytes.length + 7) & ~7;
  const view = new DataView(exports.memory.buffer);
  [4, 2, 1, allocation, 1, claimedLength, 0, 0].forEach((value, index) =>
    view.setUint32(address + 4 * index, value, true));
  new Uint8Array(exports.memory.buffer).set(bytes, address + HEADER_BYTES);
}

function newString(exports, bytes, claimedLength) {
  const address = exports.fir_heap_alloc((HEADER_BYTES + bytes.length + 7) & ~7) >>> 0;
  writeString(exports, address, bytes, claimedLength);
  return address;
}

const report = (exports, bytes) =>
  exports.fir_panic_report_append(newString(exports, bytes));

function expectReports(reader, messages, overflow = false) {
  assert.deepEqual(reader.drain(),
    { messages: messages.map((bytes) => Uint8Array.from(bytes)), overflow });
}

const frontierOf = (exports) => exports.fir_heap_frontier() >>> 0;

/** Checks that hold for every variant with a nonempty 64-byte payload. */
async function checkReports(instantiate, descriptor) {
  const { start, byteLength } = descriptor;
  const end = start + byteLength;
  const capacity = byteLength - 8;
  assert.equal(capacity, 64);
  const fresh = async () => {
    const exports = await instantiate();
    return { exports, reader: new PanicReportReader(exports, descriptor) };
  };

  const { exports, reader } = await fresh();
  assert.equal(frontierOf(exports), end, "heap must start at the end of the range");
  assert(end <= exports.memory.buffer.byteLength);
  expectReports(reader, []);

  // Order, empty text, non-ASCII text and interior zero bytes.
  const mixed = [text.encode("first"), ascii(0), text.encode("λ → 😀"),
    text.encode("\uFEFFa\0b\0")];
  mixed.forEach((bytes) => report(exports, bytes));
  expectReports(reader, mixed);
  expectReports(reader, []);

  // Append copies the bytes; it neither allocates nor touches the object.
  const message = newString(exports, text.encode("before"));
  const object = () => new Uint8Array(exports.memory.buffer, message, 40).slice();
  const [objectBefore, frontierBefore] = [object(), frontierOf(exports)];
  exports.fir_panic_report_append(message);
  assert.deepEqual(object(), objectBefore);
  assert.equal(frontierOf(exports), frontierBefore);
  writeString(exports, message, text.encode("after!"));
  exports.fir_panic_report_append(message);
  expectReports(reader, [text.encode("before"), text.encode("after!")]);

  // Exact fit, then nothing else, not even an empty message.
  report(exports, ascii(capacity - 4));
  report(exports, ascii(0));
  assert.equal(reader.overflowed, false);
  expectReports(reader, [ascii(capacity - 4)], true);
  assert.equal(reader.overflowed, true);
  report(exports, ascii(1));
  expectReports(reader, [ascii(1)]);
  assert.equal(reader.overflowed, true, "drains must not forget an overflow");

  // One byte short; the later message would fit but is skipped until reset.
  report(exports, ascii(capacity - 3));
  report(exports, ascii(1));
  expectReports(reader, [], true);

  // Room for the byte count alone, and one byte less than that.
  report(exports, ascii(capacity - 8));
  report(exports, ascii(0));
  expectReports(reader, [ascii(capacity - 8), ascii(0)]);
  report(exports, ascii(capacity - 7));
  report(exports, ascii(0));
  expectReports(reader, [ascii(capacity - 7)], true);

  // A length near 2^32 must not wrap past the room check.
  for (const length of [0xffffffff, 0xfffffffc, 0x80000000]) {
    report(exports, ascii(2));
    exports.fir_panic_report_append(newString(exports, ascii(1), length));
    expectReports(reader, [ascii(2)], true);
  }

  // The constant message shares order, room check and overflow with Strings.
  // It fits exactly after a message of `capacity - 34` bytes.
  const constantFrontier = frontierOf(exports);
  exports.fir_panic_report_append_bounds();
  exports.fir_panic_report_append_bounds();
  exports.fir_panic_report_append_bounds();
  assert.equal(frontierOf(exports), constantFrontier);
  expectReports(reader, [BOUNDS, BOUNDS], true);
  report(exports, ascii(capacity - BOUNDS.length - 8));
  exports.fir_panic_report_append_bounds();
  expectReports(reader, [ascii(capacity - BOUNDS.length - 8), BOUNDS]);
  report(exports, ascii(capacity - BOUNDS.length - 7));
  exports.fir_panic_report_append_bounds();
  report(exports, ascii(0));
  expectReports(reader, [ascii(capacity - BOUNDS.length - 7)], true);
  exports.fir_panic_report_append_bounds();
  report(exports, ascii(1));
  expectReports(reader, [BOUNDS, ascii(1)]);

  // The exported reset clears both header words.
  report(exports, ascii(1));
  report(exports, ascii(capacity));
  exports.fir_panic_report_reset();
  expectReports(reader, []);

  // Earlier reports survive a trap after append, a non-String argument, and
  // a trap while copying a message that runs past the end of memory.
  const trapped = await fresh();
  report(trapped.exports, ascii(3));
  const last = newString(trapped.exports, ascii(4));
  assert.throws(() => trapped.exports.test_report_then_trap(last), trap);
  assert.throws(() => trapped.exports.fir_panic_report_append(start), trap);
  const edge = trapped.exports.memory.buffer.byteLength - HEADER_BYTES - 8;
  writeString(trapped.exports, edge, ascii(8), 20);
  assert.throws(() => trapped.exports.fir_panic_report_append(edge), trap);
  expectReports(trapped.reader, [ascii(3), ascii(4)]);
  report(trapped.exports, ascii(5));
  expectReports(trapped.reader, [ascii(5)]);

  // Instances share nothing.
  const [left, right] = [await fresh(), await fresh()];
  report(left.exports, ascii(1, "l"));
  report(right.exports, ascii(capacity));
  expectReports(left.reader, [ascii(1, "l")]);
  expectReports(right.reader, [], true);

  // Growth detaches the buffer that the reader saw at construction.
  const grown = await fresh();
  report(grown.exports, ascii(6));
  const detached = grown.exports.memory.buffer;
  const large = newString(grown.exports, ascii(PAGE_BYTES * 2));
  assert.equal(detached.byteLength, 0);
  report(grown.exports, ascii(7));
  grown.exports.fir_panic_report_append(large);
  expectReports(grown.reader, [ascii(6), ascii(7)], true);

  // Frontier synchronization cannot reach the range.
  const floor = await fresh();
  for (const address of [0, HEAP_BASE, start, end - 8]) {
    assert.throws(() => floor.exports.fir_heap_set_frontier(address), trap);
  }
  floor.exports.fir_heap_set_frontier(end);
  assert.equal(frontierOf(floor.exports), end);
}

/** Reports outlive a rewind to the floor and the reuse of the heap above it. */
async function checkReuseAtFloor(exports, reader, floor, rewind) {
  const reused = [];
  for (let round = 0; round < 3; round += 1) {
    const message = newString(exports, ascii(10, `${round}`));
    reused.push(message);
    exports.fir_panic_report_append(message);
    exports.fir_heap_alloc(4096);
    rewind();
    assert.equal(frontierOf(exports), floor);
  }
  assert.deepEqual(reused, [floor, floor, floor]);
  expectReports(reader, ["0", "1", "2"].map((letter) => ascii(10, letter)));
}

async function checkPlainRewind(instantiate, descriptor) {
  const end = descriptor.start + descriptor.byteLength;
  const exports = await instantiate();
  const reader = new PanicReportReader(exports, descriptor);
  report(exports, ascii(9));
  const before = frontierOf(exports);
  for (const address of [0, HEAP_BASE, descriptor.start, end - 8]) {
    assert.throws(() => exports.fir_heap_rewind(address), trap);
    assert.equal(frontierOf(exports), before);
  }
  expectReports(reader, [ascii(9)]);
  exports.fir_heap_rewind(end);
  await checkReuseAtFloor(exports, reader, end, () => exports.fir_heap_rewind(end));
}

async function checkCacheAwareRewind(instantiate, descriptor) {
  const end = descriptor.start + descriptor.byteLength;
  const exports = await instantiate();
  const reader = new PanicReportReader(exports, descriptor);
  // With an empty cache the floor is the end of the range.
  for (const address of [0, HEAP_BASE, descriptor.start, end]) {
    await checkReuseAtFloor(exports, reader, end,
      () => exports.fir_heap_rewind(address));
  }
  // Filling the cache raises the floor, and a rewind keeps the higher one.
  report(exports, ascii(11));
  const root = exports.resident_lazy_object() >>> 0;
  const floor = frontierOf(exports);
  assert(root >= end && floor > root);
  const cached = () => new Uint8Array(exports.memory.buffer, root, floor - root).slice();
  const cachedBefore = cached();
  expectReports(reader, [ascii(11)]);
  await checkReuseAtFloor(exports, reader, floor, () => exports.fir_heap_rewind(end));
  assert.equal(exports.resident_lazy_object() >>> 0, root);
  assert.deepEqual(cached(), cachedBefore);
}

/**
 * A provider's low memory stays intact. The allocator owns the first 1,024
 * bytes in every module and clears them on rewind, so they are not included.
 */
async function checkReservedPrefix(instantiate, descriptor) {
  const { start } = descriptor;
  assert.equal(start, PAGE_BYTES);
  const exports = await instantiate();
  const reader = new PanicReportReader(exports, descriptor);
  const prefix = () => new Uint8Array(exports.memory.buffer, HEAP_BASE, start - HEAP_BASE);
  const pattern = Uint8Array.from({ length: start - HEAP_BASE },
    (_, index) => (index * 31 + 7) & 0xff);
  prefix().set(pattern);
  report(exports, ascii(12));
  report(exports, ascii(200));
  exports.fir_heap_alloc(3 * PAGE_BYTES);
  exports.fir_heap_rewind(start + descriptor.byteLength);
  report(exports, ascii(13));
  expectReports(reader, [ascii(12)], true);
  assert.deepEqual(prefix().slice(), pattern);
}

async function checkEmptyRange(instantiate, descriptor) {
  assert.equal(descriptor.byteLength, 8);
  const exports = await instantiate();
  const reader = new PanicReportReader(exports, descriptor);
  expectReports(reader, []);
  for (const length of [0, 1, 0]) {
    const frontier = frontierOf(exports);
    const message = newString(exports, ascii(length));
    assert(message === frontier && message >= descriptor.start + 8);
    exports.fir_panic_report_append(message);
    expectReports(reader, [], true);
  }
  exports.fir_panic_report_append_bounds();
  expectReports(reader, [], true);
}

/** Loading fails when the descriptor and the module disagree. */
async function checkRejectedDescriptors(instantiate, descriptor) {
  const exports = await instantiate();
  const reject = (change, pattern, from = exports) => assert.throws(
    () => new PanicReportReader(from, change), pattern);
  reject(undefined, /does not describe/);
  reject({ ...descriptor, version: "fir.panic-report/v2" }, /unsupported version/);
  reject({ ...descriptor, version: undefined }, /unsupported version/);
  reject({ ...descriptor, memoryExport: "other" }, /missing memory/);
  reject({ ...descriptor, start: descriptor.start + 4 }, /malformed range/);
  reject({ ...descriptor, byteLength: 0 }, /malformed range/);
  reject({ ...descriptor, start: exports.memory.buffer.byteLength }, /exceeds/);
  reject({ ...descriptor, byteLength: descriptor.byteLength + 8 }, /not reserved/);
  reject({ ...descriptor, resetExport: "other" }, /missing reset/);

  // A malformed range is reported and kept.
  const reader = new PanicReportReader(exports, descriptor);
  report(exports, ascii(2));
  const view = new DataView(exports.memory.buffer);
  view.setUint32(descriptor.start + 8, 3, true);
  assert.throws(() => reader.drain(), /truncated record/);
  view.setUint32(descriptor.start + 8, 2, true);
  expectReports(reader, [ascii(2)]);
}

/** The merged C math provider and the report range do not disturb each other. */
async function checkLinkedLibm(instantiate, descriptor) {
  const exports = await instantiate();
  const reader = new PanicReportReader(exports, descriptor);
  const bits = new DataView(new ArrayBuffer(8));
  const call = (name, ...values) => exports[`resident_Float_${name}_bits`](
    ...values.map((value) => {
      bits.setFloat64(0, value);
      return bits.getBigInt64(0);
    }));
  const samples = [0.25, 0.75, 1, 1e5, 1e300];
  const evaluate = () => ["sin", "cos", "acos", "cbrt", "log2"].flatMap((name) =>
    samples.map((value) => call(name, value))).concat(call("atan2", 1, 2));
  const expected = evaluate();
  expectReports(reader, []);
  report(exports, ascii(12));
  assert.deepEqual(evaluate(), expected);
  report(exports, ascii(200));
  assert.deepEqual(evaluate(), expected);
  exports.fir_heap_rewind(descriptor.start + descriptor.byteLength);
  assert.deepEqual(evaluate(), expected);
  expectReports(reader, [ascii(12)], true);
}

export async function checkResidentPanicReport(variant, bytes, descriptor) {
  const module = await WebAssembly.compile(bytes);
  assert.deepEqual(WebAssembly.Module.imports(module), []);
  const instantiate = async () =>
    (await WebAssembly.instantiate(module, {})).exports;
  const checks = {
    plain: [checkReports, checkPlainRewind, checkRejectedDescriptors],
    empty: [checkEmptyRange],
    cache: [checkReports, checkCacheAwareRewind, checkReservedPrefix],
    libm: [checkReports, checkPlainRewind, checkLinkedLibm],
  }[variant];
  assert(checks !== undefined, `unknown panic report variant ${variant}`);
  for (const check of checks) await check(instantiate, descriptor);
}
