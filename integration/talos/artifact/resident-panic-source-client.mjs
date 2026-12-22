import assert from "node:assert/strict";
import { PanicReportReader } from "./panic-report-reader.mjs";

const HEADER_BYTES = 32;
const PREFIX = "Fir.Wasm.Emit.SourcePanicFixture.";
const FREED_KIND = 255;
const encode = (text) => new TextEncoder().encode(text);

/** The same texts as `text` in panic-source-native.c. */
const messages = {
  plain: encode("message"),
  empty: encode(""),
  unicode: encode("λ → 😀"),
  nul: encode("a\0b\0"),
};

const immediate = (value) => (value << 1) | 1;
const word = (exports, address, offset) =>
  new DataView(exports.memory.buffer).getUint32(address + offset, true);
const kindOf = (exports, address) => word(exports, address, 0);
const refCount = (exports, address) => word(exports, address, 8);
const textOf = (exports, address) => new Uint8Array(exports.memory.buffer,
  address + HEADER_BYTES, word(exports, address, 20)).slice();
const hex = (bytes) => Buffer.from(bytes).toString("hex");

/** Allocate a String with room to grow in place. */
function newString(exports, bytes, { refs = 1, persistent = false } = {}) {
  const allocation = (HEADER_BYTES + bytes.length + 31) & ~7;
  const address = exports.fir_heap_alloc(allocation) >>> 0;
  const view = new DataView(exports.memory.buffer);
  [4, persistent ? 3 : 2, persistent ? 0 : refs, allocation, 1, bytes.length, 0, 0]
    .forEach((value, index) => view.setUint32(address + 4 * index, value, true));
  new Uint8Array(exports.memory.buffer).set(bytes, address + HEADER_BYTES);
  return address;
}

/** One `panicCore` call; the result has the form that `core` prints in C. */
function callCore(exports, defaultKind, name, ownership) {
  const persistent = ownership === "persistent";
  const refs = (ownership === "shared" ? 2 : 1) + (defaultKind === "message" ? 1 : 0);
  const message = newString(exports, messages[name], { refs, persistent });
  const fallback = {
    immediate: () => immediate(7),
    message: () => message,
    heap: () => newString(exports, encode("fallback"), { refs: 2 }),
  }[defaultKind]();
  const result = exports[`${PREFIX}core`](0, fallback, message) >>> 0;
  if (defaultKind === "heap") {
    assert.deepEqual(textOf(exports, fallback), encode("fallback"));
  }
  if (ownership === "unique" && defaultKind !== "message") {
    assert.equal(kindOf(exports, message), FREED_KIND, "message was not released");
  } else {
    assert.deepEqual(textOf(exports, message), messages[name]);
  }
  return [
    result === fallback ? 1 : 0,
    defaultKind === "immediate" ? result >>> 1 : refCount(exports, result),
    ownership === "unique" ? "-" : refCount(exports, message),
  ].join(" ");
}

const itemTexts = ["zero", "first", "second", "fallback", "value"].map(encode);

/** Element, default or new value, with one reference kept by this caller. */
const newItem = (exports, kind, position, persistent = false) =>
  kind === "immediate" ? immediate(20 + position)
    : newString(exports, itemTexts[position], { refs: 2, persistent });

/** An Array that the callee consumes; `shared` keeps one more reference. */
function newArray(exports, elements, ownership) {
  const persistent = ownership === "persistent";
  const bytes = HEADER_BYTES + 8 * elements.length;
  const address = exports.fir_heap_alloc(bytes) >>> 0;
  const view = new DataView(exports.memory.buffer);
  const refs = { unique: 1, shared: 2, persistent: 0 }[ownership];
  [8, persistent ? 3 : 2, refs, bytes, 0x41525259, elements.length,
    elements.length, 0, ...elements.flatMap((element) => [element, 0])]
    .forEach((value, index) => view.setUint32(address + 4 * index, value, true));
  return address;
}

/** A Nat with one reference kept by this caller when it is a heap object. */
function newNatural(exports, digits) {
  let value = BigInt(digits);
  if (value < 2n ** 31n) return immediate(Number(value)) >>> 0;
  const limbs = [];
  for (; value > 0n; value >>= 64n) limbs.push(value & (2n ** 64n - 1n));
  const bytes = HEADER_BYTES + 8 * limbs.length;
  const address = exports.fir_heap_alloc(bytes) >>> 0;
  const view = new DataView(exports.memory.buffer);
  [5, 2, 2, bytes, 2, limbs.length, 0, 0]
    .forEach((word, index) => view.setUint32(address + 4 * index, word, true));
  limbs.forEach((limb, index) =>
    view.setBigUint64(address + HEADER_BYTES + 8 * index, limb, true));
  return address;
}

const isImmediate = (object) => (object & 1) === 1;
const itemOf = (exports, object) => isImmediate(object) ? `${object >>> 1}:-1`
  : `${hex(textOf(exports, object))}:${refCount(exports, object)}`;

/** The state after an array call, in the form of `print_rest` in C. */
function restOf(exports, elements, index, array, ownership) {
  if (ownership === "unique") assert.equal(kindOf(exports, array), FREED_KIND);
  return [
    ...elements.map((element) => itemOf(exports, element)),
    isImmediate(index) || refCount(exports, index) === 1 ? 1 : 0,
    ownership === "unique" ? "-" : refCount(exports, array)];
}

const newElements = (exports, kind, size, ownership) =>
  Array.from({ length: Number(size) }, (_, position) =>
    newItem(exports, kind, position, ownership === "persistent"));

function callArrayGet(exports, name, kind, size, digits, ownership) {
  const elements = newElements(exports, kind, size, ownership);
  const array = newArray(exports, elements, ownership);
  const index = newNatural(exports, digits);
  const fallback = newItem(exports, kind, 3);
  const owned = name === "arrayGet";
  const result = exports[PREFIX + name](
    ...(owned ? [0] : []), fallback, array, index) >>> 0;
  return [owned ? itemOf(exports, result) : result, itemOf(exports, fallback),
    ...restOf(exports, elements, index, array, ownership)].join(" ");
}

function callArraySet(exports, kind, size, digits, ownership) {
  const elements = newElements(exports, kind, size, ownership);
  const array = newArray(exports, elements, ownership);
  const index = newNatural(exports, digits);
  const value = newItem(exports, kind, 4);
  const result = exports[`${PREFIX}arraySet`](0, array, index, value) >>> 0;
  const contents = Array.from({ length: word(exports, result, 20) },
    (_, position) => itemOf(exports,
      word(exports, result, HEADER_BYTES + 8 * position)));
  return [result === array ? 1 : 0, refCount(exports, result), ...contents,
    itemOf(exports, value), ...restOf(exports, elements, index, array,
      result === array ? "result" : ownership)].join(" ");
}

/** Run one case in Wasm. Arguments and output are those of the C program. */
function call(exports, name, ...values) {
  switch (name) {
    case "core": return callCore(exports, ...values);
    case "heap": return hex(textOf(exports, exports[PREFIX + name](
      newString(exports, encode("fallback")), Number(values[0])) >>> 0));
    case "arrayGet":
    case "arrayRead": return callArrayGet(exports, name, ...values);
    case "arraySet": return callArraySet(exports, ...values);
    case "arrayMixed": return hex(textOf(exports, exports[PREFIX + name](
      newArray(exports, newElements(exports, "heap", 3, "unique"), "unique"),
      newNatural(exports, values[0])) >>> 0));
    case "update": return hex(textOf(exports, exports[PREFIX + name](
      newString(exports, messages[values[0]])) >>> 0));
    default: return String(exports[PREFIX + name](Number(values[0])) >>> 0);
  }
}

/** What Lean prints for these messages. */
const printed = (reported) => Buffer.concat(
  reported.flatMap((bytes) => [bytes, encode("\n")]));

const coreCases = ["immediate", "heap", "message"].flatMap((defaultKind) =>
  Object.keys(messages).flatMap((name) => ["unique", "shared", "persistent"].map(
    (ownership) => ["core", defaultKind, name, ownership])));
const panickingCases = [
  ...coreCases,
  ["immediate", "12"],
  ["heap", "12"],
  ...Object.keys(messages).map((name) => ["update", name]),
  ["several", "4"],
  ["several", "5"],
  ["repeated", "9"],
];
const quietCases = [["immediate", "3"], ["heap", "3"], ["repeated", "0"]];

/** An index in bounds, then just past the end and across the Nat forms. */
const indices = (size) => [size - 1, size, size + 1, 1000, 2n ** 31n - 1n,
  2n ** 31n, 2n ** 32n, 2n ** 32n + 1n, 2n ** 63n, 2n ** 64n, 2n ** 64n + 1n]
  .filter((index) => index >= 0).map(String);
const ownerships = ["unique", "shared", "persistent"];
const elementCases = ["immediate", "heap"].flatMap((kind) =>
  ["0", "3"].flatMap((size) => indices(Number(size)).flatMap((index) =>
    ownerships.map((ownership) => [kind, size, index, ownership]))));

/** Array accesses alone, by whether one of them is out of bounds. */
const arrayCases = [
  ...elementCases.map((values) => ["arrayGet", ...values]),
  ...elementCases.filter(([kind]) => kind === "heap")
    .map((values) => ["arrayRead", ...values]),
  ...elementCases.map((values) => ["arraySet", ...values]),
];
const inBounds = ([, , size, index]) => BigInt(index) < BigInt(size);
quietCases.push(...arrayCases.filter(inBounds), ["arraySum", "3"],
  ["arrayFill", "3"]);
const silentCases = [
  ...arrayCases.filter((args) => !inBounds(args)), ["arraySum", "9"],
  ["arrayFill", "9"]];
panickingCases.push(["arrayMixed", "0"], ["arrayMixed", "3"],
  ["arrayMixed", String(2n ** 63n)]);

const overflowCases = [["repeated", "100"], ["arraySum", "100"],
  ["arrayFill", "100"]];

async function instantiator(bytes) {
  const module = await WebAssembly.compile(bytes);
  assert.deepEqual(WebAssembly.Module.imports(module), []);
  return async () => (await WebAssembly.instantiate(module, {})).exports;
}

/**
 * `native(...args)` runs the C program and returns `{ output, messages }`,
 * its standard output as text and its standard error as bytes.
 */
export async function checkReportingPanics(bytes, descriptor, native) {
  const instantiate = await instantiator(bytes);
  const shared = await instantiate();
  const sharedReader = new PanicReportReader(shared, descriptor);
  const checkpoint = shared.fir_heap_frontier() >>> 0;
  for (const args of [...quietCases, ...silentCases, ...panickingCases]) {
    const label = args.join(" ");
    const expected = native(...args);
    // A new instance, then one that all cases share with rewinds between them.
    const exports = await instantiate();
    const reader = new PanicReportReader(exports, descriptor);
    assert.equal(call(exports, ...args), expected.output, label);
    if (quietCases.includes(args)) {
      const { start, byteLength } = descriptor;
      assert(new Uint8Array(exports.memory.buffer, start, byteLength)
        .every((byte) => byte === 0), `${label} wrote to the report range`);
    }
    const { messages: reported, overflow } = reader.drain();
    assert.equal(overflow, false, label);
    assert.deepEqual(printed(reported), expected.messages, label);
    assert.equal(expected.messages.length === 0, quietCases.includes(args), label);
    assert.equal(call(shared, ...args), expected.output, label);
    shared.fir_heap_rewind(checkpoint);
    assert.deepEqual(sharedReader.drain(), { messages: reported, overflow: false }, label);
  }

  // The message is updated in place after the report was recorded.
  const exports = await instantiate();
  const reader = new PanicReportReader(exports, descriptor);
  const message = newString(exports, messages.unicode);
  assert.equal(exports[`${PREFIX}update`](message) >>> 0, message);
  assert.deepEqual(textOf(exports, message), encode("λ → 😀!"));
  assert.deepEqual(reader.drain().messages, [messages.unicode]);

  // Panics continue after the range is full; it keeps the longest prefix.
  for (const args of overflowCases) {
    const expected = native(...args);
    assert.equal(call(exports, ...args), expected.output);
    const { messages: kept, overflow } = reader.drain();
    assert.equal(overflow, true);
    const prefix = printed(kept);
    assert(kept.length > 1);
    assert.deepEqual(prefix, expected.messages.subarray(0, prefix.length));
    const next = expected.messages.indexOf("\n", prefix.length) - prefix.length;
    const used = prefix.length + 3 * kept.length;
    assert(used + 4 + next > descriptor.byteLength - 8, "a message that fits was dropped");
  }
  assert.equal(call(exports, "immediate", "12"), native("immediate", "12").output);
  assert.equal(reader.drain().messages.length, 1);

  // `set!` releases a value that nobody else holds and reports once.
  for (const digits of ["3", String(2n ** 64n)]) {
    const elements = newElements(exports, "heap", 3, "unique");
    const array = newArray(exports, elements, "unique");
    const value = newString(exports, messages.plain);
    assert.equal(exports[`${PREFIX}arraySet`](
      0, array, newNatural(exports, digits), value) >>> 0, array);
    assert.equal(kindOf(exports, value), FREED_KIND);
    assert.equal(reader.drain().messages.length, 1);
  }

  // An unrelated trap keeps the report. The default has been retained and the
  // message released once by then.
  const fallback = newString(exports, encode("fallback"));
  const last = newString(exports, messages.plain, { refs: 2 });
  assert.throws(() => exports.test_panic_then_trap(fallback, last), WebAssembly.RuntimeError);
  assert.equal(refCount(exports, fallback), 2);
  assert.equal(refCount(exports, last), 1);
  assert.deepEqual(reader.drain(), { messages: [messages.plain], overflow: false });

  // The default is retained before the message is released: passing the only
  // reference to one object as both leaves it live.
  const both = newString(exports, messages.plain);
  assert.throws(() => exports.test_panic_then_trap(both, both), WebAssembly.RuntimeError);
  assert.equal(refCount(exports, both), 1);
  assert.deepEqual(textOf(exports, both), messages.plain);
}

/**
 * The same source linked without reports: every panic traps, and an array
 * access out of bounds continues silently.
 */
export async function checkTrappingPanics(bytes, native) {
  const instantiate = await instantiator(bytes);
  assert.equal((await instantiate()).fir_panic_report_reset, undefined);
  for (const args of [...quietCases, ...silentCases]) {
    assert.equal(call(await instantiate(), ...args), native(...args).output);
  }
  for (const args of panickingCases) {
    const exports = await instantiate();
    assert.throws(() => call(exports, ...args), WebAssembly.RuntimeError, args.join(" "));
  }
}
