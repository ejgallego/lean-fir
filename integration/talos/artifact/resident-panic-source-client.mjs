import assert from "node:assert/strict";
import { PanicReportReader } from "./panic-report-reader.mjs";

const HEADER_BYTES = 32;
const PREFIX = "Fir.Wasm.Emit.SourcePanicFixture.";
const FREED_KIND = 255;
const NEWLINE = 10;
const encode = (text) => new TextEncoder().encode(text);

const BOUNDS = encode("Error: index out of bounds");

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
const hex = (bytes) => Array.from(bytes,
  (byte) => byte.toString(16).padStart(2, "0")).join("");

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
  const bytes = (HEADER_BYTES + 4 * elements.length + 7) & ~7;
  const address = exports.fir_heap_alloc(bytes) >>> 0;
  const view = new DataView(exports.memory.buffer);
  const refs = { unique: 1, shared: 2, persistent: 0 }[ownership];
  const words = [8, persistent ? 3 : 2, refs, bytes, 0x41525259,
    elements.length, elements.length, 0, ...elements];
  if (elements.length % 2 === 1) words.push(0);
  words.forEach((value, index) => view.setUint32(address + 4 * index, value, true));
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

const arrayItems = (exports, array) =>
  Array.from({ length: word(exports, array, 20) }, (_, position) =>
    itemOf(exports, word(exports, array, HEADER_BYTES + 4 * position)));

function callArraySet(exports, kind, size, digits, ownership) {
  const elements = newElements(exports, kind, size, ownership);
  const array = newArray(exports, elements, ownership);
  const index = newNatural(exports, digits);
  const value = newItem(exports, kind, 4);
  const result = exports[`${PREFIX}arraySet`](0, array, index, value) >>> 0;
  return [result === array ? 1 : 0, refCount(exports, result),
    ...arrayItems(exports, result), itemOf(exports, value),
    ...restOf(exports, elements, index, array,
      result === array ? "result" : ownership)].join(" ");
}

function callHostAlternate(exports, ownership) {
  const elements = newElements(exports, "heap", 3, ownership);
  const array = newArray(exports, elements, ownership);
  const spare = newItem(exports, "heap", 3);
  const result = exports[`${PREFIX}hostAlternate`](array, spare, 1) >>> 0;
  return [result === array ? 1 : 0, refCount(exports, result),
    ...arrayItems(exports, result), itemOf(exports, spare),
    ...restOf(exports, elements, immediate(0), array,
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
    case "hostAlternate": return callHostAlternate(exports, values[0]);
    case "hostBursts": return String(
      exports[PREFIX + name](...values.map(Number)) >>> 0);
    case "arrayMixed": return hex(textOf(exports, exports[PREFIX + name](
      newArray(exports, newElements(exports, "heap", 3, "unique"), "unique"),
      newNatural(exports, values[0])) >>> 0));
    case "update": return hex(textOf(exports, exports[PREFIX + name](
      newString(exports, messages[values[0]])) >>> 0));
    default: return String(exports[PREFIX + name](Number(values[0])) >>> 0);
  }
}

/** What Lean prints for these messages. */
const printed = (reported) =>
  Uint8Array.from(reported.flatMap((bytes) => [...bytes, NEWLINE]));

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

async function checkReportingPanics(bytes, descriptor, native) {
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
    const next = expected.messages.indexOf(NEWLINE, prefix.length) - prefix.length;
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
async function checkTrappingPanics(bytes, native) {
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

/**
 * Run one host case. The host logs each call to `events`, drains first when
 * `drain` is set, and throws `stopped` at its call number `stop`.
 */
async function runHostCase(module, descriptor, args, drain) {
  const [{ module: from, name }, ...others] = WebAssembly.Module.imports(module);
  assert.deepEqual(others, []);
  const events = [];
  const stop = args[0] === "hostAlternate" ? Number(args[2]) : 0;
  const stopped = new Error("stopped by the host");
  let steps = 0;
  let reader;
  const record = () => {
    const { messages: reported, overflow } = reader.drain();
    events.push(...reported.map((bytes) => ({ bytes, overflow })));
    if (overflow && reported.length === 0) assert.fail("no message fits");
  };
  const { exports } = await WebAssembly.instantiate(module, { [from]: {
    [name]: (value) => {
      if (drain) record();
      events.push({ bytes: encode(`host ${value >>> 0}`) });
      if (++steps === stop) throw stopped;
      return value + 1;
    } } });
  reader = new PanicReportReader(exports, descriptor);
  let output = "";
  if (stop === 0) output = call(exports, ...args);
  else assert.throws(() => call(exports, ...args), (error) => error === stopped);
  const heap = new Uint8Array(exports.memory.buffer)
    .slice(descriptor.start + descriptor.byteLength);
  record();
  return { events, output, heap, exports, reader };
}

const isHostCall = ({ overflow }) => overflow === undefined;
const bytesOf = (events) => printed(events.map(({ bytes }) => bytes));

/**
 * The first read of `hostAlternate` fails and lends its default. Native Lean
 * takes a share of that default which nobody releases; the module does not
 * (FIR-BUG-wasm-none-array-get-bang-borrowed-default-leak).
 */
function withoutLeakedDefault({ output, messages: reported }) {
  if (output === "") return { output, messages: reported };
  const spare = `${hex(encode("fallback"))}:`;
  assert.equal(output.split(`${spare}2`).length, 2, "native default references");
  return { output: output.replace(`${spare}2`, `${spare}1`), messages: reported };
}

/** Reports alternate with calls of the one import, which the host may observe. */
async function checkHostCalls(bytes, descriptor, native) {
  const module = await WebAssembly.compile(bytes);
  for (const ownership of ownerships) {
    const complete = withoutLeakedDefault(native("hostAlternate", ownership, "0"));
    for (const stop of ["0", "1", "2", "3", "4", "5"]) {
      const args = ["hostAlternate", ownership, stop];
      const label = args.join(" ");
      const expected = withoutLeakedDefault(native(...args));
      // The C program logs host calls and messages to one stream.
      const drained = await runHostCase(module, descriptor, args, true);
      assert.deepEqual(bytesOf(drained.events), expected.messages, label);
      assert.equal(drained.output, expected.output, label);
      // Drain only after the return or the throw. The heap is the same.
      const late = await runHostCase(module, descriptor, args, false);
      assert.equal(late.output, expected.output, label);
      assert.deepEqual(late.heap, drained.heap, label);
      const [calls, reports] = [isHostCall, (event) => !isHostCall(event)]
        .map((select) => bytesOf(drained.events.filter(select)));
      assert.deepEqual(bytesOf(late.events), Uint8Array.from([...calls, ...reports]), label);
      assert(late.events.every(({ overflow }) => overflow !== true), label);
      // Neither run left the instance unusable.
      for (const { exports, reader } of [drained, late]) {
        if (Number(stop) === 0) continue;
        assert.equal(call(exports, "hostAlternate", ownership), complete.output, label);
        assert(reader.drain().messages.length > 0, label);
      }
    }
  }

  // The second burst overflows. The next host call sees the flag, and the
  // bursts after it are recorded again.
  const args = ["hostBursts", "10", "100"];
  const expected = native(...args);
  const { events, output } = await runHostCase(module, descriptor, args, true);
  assert.equal(output, expected.output);
  const bursts = [[]];
  for (const event of events) {
    if (isHostCall(event)) bursts.push([]);
    else bursts.at(-1).push(event);
  }
  const kept = Math.floor((descriptor.byteLength - 8) / (4 + BOUNDS.length));
  assert.deepEqual(bursts.map((burst) => burst.length), [0, 7, kept, 7, 7]);
  assert.deepEqual(bursts.map((burst) => burst.some(({ overflow }) => overflow)),
    [false, false, true, false, false]);
  // Restore the messages dropped in the second burst: 97 reads failed.
  const restored = events.flatMap((event) => event === bursts[2].at(-1)
    ? Array(97 - kept + 1).fill(event) : [event]);
  assert.deepEqual(bytesOf(restored), expected.messages);
}

/**
 * Check the modules that `FirWasmPanicSource.lean` writes and their optimized
 * forms. `load(name)` returns the bytes of a file. `native(...args)` returns
 * `{ output, messages }` of the C program: its standard output as text and its
 * standard error as bytes.
 */
export async function checkPanicSource(load, native) {
  const json = async (name) =>
    JSON.parse(new TextDecoder().decode(await load(name))).panicReport;
  await checkTrappingPanics(await load("panic-source-trapping.wasm"), native);
  const descriptor = await json("panic-source-reporting.wasm.json");
  for (const variant of ["", "-opt", "-checked"]) {
    await checkReportingPanics(
      await load(`panic-source-reporting${variant}.wasm`), descriptor, native);
  }
  const hostDescriptor = await json("panic-source-host.wasm.json");
  for (const variant of ["", "-opt"]) {
    await checkHostCalls(
      await load(`panic-source-host${variant}.wasm`), hostDescriptor, native);
  }
  return "PASS source panics match native Lean with reports and trap without";
}
