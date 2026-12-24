function expect(condition, message) {
  if (!condition) throw new Error(message);
}

function equal(actual, expected, message) {
  expect(actual === expected,
    `${message}: expected ${expected}, got ${actual}`);
}

function u64(value) {
  return BigInt.asUintN(64, value);
}

function checkBoxedUInt32(memory, address, payload) {
  const view = new DataView(memory.buffer);
  const expectedHeader = [3, 2, 1, 40, 3, 4, 0, 0];
  expectedHeader.forEach((value, index) =>
    equal(view.getUint32(address + 4 * index, true), value,
      `boxed UInt32 header word ${index}`));
  equal(view.getBigUint64(address + 32, true), BigInt(payload >>> 0),
    "boxed UInt32 payload");
}

function checkBoxedUInt64(memory, address, payload) {
  const view = new DataView(memory.buffer);
  const expectedHeader = [3, 2, 1, 40, 4, 8, 0, 0];
  expectedHeader.forEach((value, index) =>
    equal(view.getUint32(address + 4 * index, true), value,
      `boxed UInt64 header word ${index}`));
  equal(view.getBigUint64(address + 32, true), payload,
    "boxed UInt64 payload");
}

function checkBoxedUSize(memory, address, payload) {
  const view = new DataView(memory.buffer);
  const expectedHeader = [3, 2, 1, 40, 5, 4, 0, 0];
  expectedHeader.forEach((value, index) =>
    equal(view.getUint32(address + 4 * index, true), value,
      `boxed USize header word ${index}`));
  equal(view.getBigUint64(address + 32, true), BigInt(payload >>> 0),
    "boxed USize payload");
}

function expectTrap(action, message) {
  let trapped = false;
  try {
    action();
  } catch (error) {
    trapped = error instanceof WebAssembly.RuntimeError;
  }
  expect(trapped, message);
}

/** Exercise Lean-compatible scalar boxing, unboxing, and fixed-width equality. */
export async function checkResidentScalarBox(bytes) {
  const module = await WebAssembly.compile(bytes);
  equal(WebAssembly.Module.imports(module).length, 0,
    "resident scalar-box module retained an import");
  const { exports } = await WebAssembly.instantiate(module, {});
  expect(exports.memory instanceof WebAssembly.Memory,
    "resident scalar-box memory export is missing");
  for (const name of [
    "resident_scalar_box_uint8_roundtrip",
    "resident_scalar_box_uint16_roundtrip",
    "resident_scalar_box_uint16_exact_roundtrip",
    "resident_scalar_box_uint32_roundtrip",
    "resident_scalar_box_uint64_roundtrip",
    "resident_scalar_box_uint64_exact_roundtrip",
    "resident_scalar_box_usize_roundtrip",
    "resident_scalar_unbox_uint32",
    "fir_box_uint8",
    "fir_box_uint16",
    "fir_box_uint16_tagged",
    "fir_box_uint32",
    "fir_box_uint64",
    "fir_box_uint64_object",
    "fir_box_usize",
    "fir_unbox_uint8",
    "fir_unbox_uint16",
    "fir_unbox_uint32",
    "fir_unbox_uint64",
    "fir_unbox_usize",
    "fir_ext_UInt32_decEq",
  ]) {
    equal(typeof exports[name], "function", `missing export ${name}`);
  }

  for (let value = 0; value <= 0xffff; value += 1) {
    equal(exports.fir_box_uint16(value) >>> 0, 2 * value + 1,
      `UInt16 ${value} boxed incorrectly`);
    equal(exports.fir_box_uint16_tagged(value) >>> 0, 2 * value + 1,
      `exact-result UInt16 ${value} boxed incorrectly`);
    equal(exports.resident_scalar_box_uint16_roundtrip(value) >>> 0, value,
      `UInt16 ${value} round trip failed`);
    equal(exports.resident_scalar_box_uint16_exact_roundtrip(value) >>> 0,
      value, `exact-result UInt16 ${value} round trip failed`);
  }

  for (const value of [0, 1, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff]) {
    const before = exports.fir_heap_frontier() >>> 0;
    // Poison the next extent so an omitted store is visible.
    new Uint8Array(exports.memory.buffer, before, 40).fill(0xa5);
    const address = exports.fir_box_uint32(value) >>> 0;
    equal(address, before, `boxed UInt32 ${value} used the wrong address`);
    equal(exports.fir_heap_frontier() >>> 0, before + 40,
      `boxed UInt32 ${value} grew the frontier incorrectly`);
    checkBoxedUInt32(exports.memory, address, value);
    equal(exports.fir_unbox_uint32(address) >>> 0, value >>> 0,
      `boxed UInt32 ${value} unboxed incorrectly`);
    equal(exports.resident_scalar_box_uint32_roundtrip(value) >>> 0,
      value >>> 0, `boxed UInt32 ${value} round trip failed`);
    equal(exports.resident_scalar_unbox_uint32(address) >>> 0, value >>> 0,
      `boxed UInt32 ${value} exported unbox failed`);
  }

  for (const value of [
    0n,
    1n,
    0x7fffffffn,
    0x80000000n,
    0x7fffffffffffffffn,
    0x8000000000000000n,
    0xffffffffffffffffn,
  ]) {
    const before = exports.fir_heap_frontier() >>> 0;
    const address = exports.fir_box_uint64(value) >>> 0;
    equal(address, before, `boxed UInt64 ${value} used the wrong address`);
    equal(exports.fir_heap_frontier() >>> 0, before + 40,
      `boxed UInt64 ${value} grew the frontier incorrectly`);
    checkBoxedUInt64(exports.memory, address, value);
    equal(u64(exports.fir_unbox_uint64(address)), value,
      `boxed UInt64 ${value} unboxed incorrectly`);
    const roundtripBefore = exports.fir_heap_frontier() >>> 0;
    equal(u64(exports.resident_scalar_box_uint64_roundtrip(value)), value,
      `boxed UInt64 ${value} round trip failed`);
    equal(exports.fir_heap_frontier() >>> 0, roundtripBefore + 40,
      `boxed UInt64 ${value} round trip grew the frontier incorrectly`);
    const exactBefore = exports.fir_heap_frontier() >>> 0;
    const exactAddress = exports.fir_box_uint64_object(value) >>> 0;
    equal(exactAddress, exactBefore,
      `exact-result boxed UInt64 ${value} used the wrong address`);
    equal(exports.fir_heap_frontier() >>> 0, exactBefore + 40,
      `exact-result boxed UInt64 ${value} grew the frontier incorrectly`);
    checkBoxedUInt64(exports.memory, exactAddress, value);
    const exactRoundtripBefore = exports.fir_heap_frontier() >>> 0;
    equal(u64(exports.resident_scalar_box_uint64_exact_roundtrip(value)), value,
      `exact-result boxed UInt64 ${value} round trip failed`);
    equal(exports.fir_heap_frontier() >>> 0, exactRoundtripBefore + 40,
      `exact-result boxed UInt64 ${value} round trip grew the frontier incorrectly`);
  }

  for (const value of [
    0,
    1,
    0x7fffffff,
    0x80000000,
    0xffffffff,
  ]) {
    const before = exports.fir_heap_frontier() >>> 0;
    const address = exports.fir_box_usize(value) >>> 0;
    equal(address, before, `boxed USize ${value} used the wrong address`);
    equal(exports.fir_heap_frontier() >>> 0, before + 40,
      `boxed USize ${value} grew the frontier incorrectly`);
    checkBoxedUSize(exports.memory, address, value);
    equal(exports.fir_unbox_usize(address) >>> 0, value >>> 0,
      `boxed USize ${value} unboxed incorrectly`);
    const roundtripBefore = exports.fir_heap_frontier() >>> 0;
    equal(exports.resident_scalar_box_usize_roundtrip(value) >>> 0, value >>> 0,
      `boxed USize ${value} round trip failed`);
    equal(exports.fir_heap_frontier() >>> 0, roundtripBefore + 40,
      `boxed USize ${value} round trip grew the frontier incorrectly`);
  }

  const view = new DataView(exports.memory.buffer);
  for (let value = 0; value <= 255; value += 1) {
    view.setUint32(0, 0xdecafbad, true);
    equal(exports.fir_box_uint8(value) >>> 0, 2 * value + 1,
      `UInt8 ${value} boxed incorrectly`);
    equal(exports.fir_unbox_uint8(2 * value + 1) >>> 0, value,
      `UInt8 ${value} unboxed incorrectly`);
    equal(exports.resident_scalar_box_uint8_roundtrip(value) >>> 0, value,
      `UInt8 ${value} round trip failed`);
    equal(view.getUint32(0, true), 0xdecafbad,
      `UInt8 ${value} did not restore scratch memory`);
  }

  equal(exports.fir_ext_UInt32_decEq(0xffffffff, 0xffffffff), 1,
    "UInt32.decEq equal");
  equal(exports.fir_ext_UInt32_decEq(0xffffffff, 0), 0,
    "UInt32.decEq unequal");

  view.setUint32(0, 0xdecafbad, true);
  for (const malformed of [0, 2, 512, 513, 0xffffffff]) {
    expectTrap(() => exports.fir_unbox_uint8(malformed),
      `malformed or out-of-range UInt8 object ${malformed} did not trap`);
    equal(view.getUint32(0, true), 0xdecafbad,
      `malformed UInt8 object ${malformed} changed scratch memory`);
  }
  expectTrap(() => exports.fir_unbox_uint16(0x20001),
    "out-of-range UInt16 immediate did not trap");
  for (const word of [1, 83, 0xffffffff]) {
    expectTrap(() => exports.fir_unbox_uint32(word),
      `immediate UInt32 input ${word} did not trap`);
  }
  expectTrap(() => exports.fir_unbox_uint32(exports.fir_box_usize(41)),
    "USize box accepted as UInt32");
  expectTrap(() => exports.fir_unbox_uint64(exports.fir_box_uint32(41)),
    "UInt32 box accepted as UInt64");
  expectTrap(() => exports.fir_unbox_uint64(83),
    "tagged UInt64 input did not trap");
  expectTrap(() => exports.fir_unbox_usize(83),
    "tagged USize input did not trap");

  const malformedKind = exports.fir_box_usize(41) >>> 0;
  view.setUint32(malformedKind, 5, true);
  expectTrap(() => exports.fir_unbox_usize(malformedKind),
    "USize box with the wrong object kind did not trap");
  const malformedAllocation = exports.fir_box_usize(41) >>> 0;
  view.setUint32(malformedAllocation + 12, 32, true);
  expectTrap(() => exports.fir_unbox_usize(malformedAllocation),
    "USize box with the wrong allocation width did not trap");
  const malformedMarker = exports.fir_box_usize(41) >>> 0;
  view.setUint32(malformedMarker + 16, 4, true);
  expectTrap(() => exports.fir_unbox_usize(malformedMarker),
    "USize box with the UInt64 marker did not trap");
  const malformedPayloadWidth = exports.fir_box_usize(41) >>> 0;
  view.setUint32(malformedPayloadWidth + 20, 8, true);
  expectTrap(() => exports.fir_unbox_usize(malformedPayloadWidth),
    "USize box with the wrong payload width did not trap");

  return "PASS zero-import resident scalar boxing for all seven families";
}

export async function checkFetchedResidentScalarBox(url) {
  const response = await fetch(url);
  expect(response.ok, `failed to fetch ${url}: HTTP ${response.status}`);
  return checkResidentScalarBox(await response.arrayBuffer());
}
