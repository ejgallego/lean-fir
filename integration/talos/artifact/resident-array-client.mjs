function expect(condition, message) {
  if (!condition) throw new Error(message);
}

function equal(actual, expected, message) {
  expect(actual === expected,
    `${message}: expected ${expected}, got ${actual}`);
}

function expectTrap(action, label) {
  let trapped = false;
  try {
    action();
  } catch (error) {
    trapped = error instanceof WebAssembly.RuntimeError;
  }
  expect(trapped, `${label} did not trap`);
}

function immediateNatural(value) {
  return 2 * value + 1;
}

const KIND_OPAQUE = 8;
const KIND_CONSTRUCTOR = 1;
const KIND_NATURAL = 5;
const KIND_FREED = 255;
const LIVE = 2;
const LIVE_PERSISTENT = 3;
const BIG_NATURAL_MARKER = 2;

function align8(bytes) {
  return Math.ceil(bytes / 8) * 8;
}

function arrayState(memory, address) {
  const view = new DataView(memory.buffer);
  equal(view.getUint32(address, true), KIND_OPAQUE, "array object kind");
  const flags = view.getUint32(address + 4, true);
  const refCount = view.getUint32(address + 8, true);
  expect(flags === LIVE || flags === LIVE_PERSISTENT,
    `array flags: expected ${LIVE} or ${LIVE_PERSISTENT}, got ${flags}`);
  if (flags === LIVE) {
    expect(refCount > 0, "ordinary array has zero references");
  } else {
    equal(refCount, 0, "persistent array reference count");
  }
  equal(view.getUint32(address + 16, true), 0x41525259, "array marker");
  const size = view.getUint32(address + 20, true);
  const capacity = view.getUint32(address + 24, true);
  expect(size <= capacity, "array size exceeds capacity");
  equal(view.getUint32(address + 12, true), align8(32 + 4 * capacity),
    "array allocation size");
  const words = Array.from({ length: size }, (_, index) => {
    const slot = address + 32 + 4 * index;
    return view.getUint32(slot, true);
  });
  return {
    flags,
    refCount,
    size,
    capacity,
    words,
  };
}

function heapObjectState(memory, address) {
  const view = new DataView(memory.buffer);
  return {
    kind: view.getUint32(address, true),
    flags: view.getUint32(address + 4, true),
    refCount: view.getUint32(address + 8, true),
  };
}

function listState(memory, root) {
  const view = new DataView(memory.buffer);
  const addresses = [];
  const words = [];
  let cursor = root;
  while (cursor !== 1) {
    expect(addresses.length < 10000, "resident List appears cyclic");
    equal(cursor & 7, 0, "List.cons alignment");
    equal(view.getUint32(cursor, true), KIND_CONSTRUCTOR,
      "List.cons object kind");
    equal(view.getUint32(cursor + 4, true), LIVE, "List.cons flags");
    expect(view.getUint32(cursor + 8, true) > 0,
      "List.cons reference count");
    equal(view.getUint32(cursor + 12, true), 40,
      "List.cons allocation bytes");
    equal(view.getUint32(cursor + 16, true), 1, "List.cons tag");
    equal(view.getUint32(cursor + 20, true), 2,
      "List.cons object-field count");
    equal(view.getUint32(cursor + 24, true), 0,
      "List.cons usize-field count");
    equal(view.getUint32(cursor + 28, true), 0,
      "List.cons scalar byte count");
    addresses.push(cursor);
    words.push(view.getUint32(cursor + 32, true));
    cursor = view.getUint32(cursor + 36, true);
  }
  return { addresses, words };
}

function allocateOwnedOpaque(exports) {
  const address = exports.fir_heap_alloc(32);
  const view = new DataView(exports.memory.buffer);
  view.setUint32(address, KIND_OPAQUE, true);
  view.setUint32(address + 4, LIVE, true);
  view.setUint32(address + 8, 1, true);
  view.setUint32(address + 12, 32, true);
  for (let offset = 16; offset < 32; offset += 4) {
    view.setUint32(address + offset, 0, true);
  }
  return address;
}

/** Write a canonical heap Nat, least significant 64-bit limb first. */
function allocateHeapNatural(exports, limbs, refCount = 1) {
  const bytes = 32 + 8 * limbs.length;
  const address = exports.fir_heap_alloc(bytes);
  const view = new DataView(exports.memory.buffer);
  const header = [KIND_NATURAL, LIVE, refCount, bytes,
    BIG_NATURAL_MARKER, limbs.length, 0, 0];
  header.forEach((word, index) =>
    view.setUint32(address + 4 * index, word, true));
  limbs.forEach((limb, index) =>
    view.setBigUint64(address + 32 + 8 * index, limb, true));
  return address;
}

/**
 * Indices of a three-element Array across the Nat representations, each with
 * the selected element when it is in bounds. The zero low words below would
 * select element 0 if truncated.
 */
function dynamicIndices(exports) {
  const natural = (value) => exports.fir_numeric_make_natural(
    Number(value & 0xffffffffn), Number(value >> 32n));
  return [
    ["size - 1", immediateNatural(2), 2],
    ["size", immediateNatural(3)],
    ["2^32 - 1", natural(2n ** 32n - 1n)],
    ["2^32", natural(2n ** 32n)],
    ["2^32 + 1", natural(2n ** 32n + 1n)],
    ["shared 2^63", allocateHeapNatural(exports, [2n ** 63n], 2)],
    ["2^64", allocateHeapNatural(exports, [0n, 1n])],
    ["2^64 + 1", allocateHeapNatural(exports, [1n, 1n])],
    ["shared 2^128", allocateHeapNatural(exports, [0n, 0n, 1n], 2)],
  ];
}

/**
 * Check both `a[i]!` helpers. Every index at or beyond the size returns the
 * default. Only the owned helper adds a reference to its result; neither the
 * index nor the Array changes.
 */
function checkGetBangBounds(exports, label) {
  const indices = dynamicIndices(exports);
  const release = exports.resident_array_release;
  const refCount = (address) =>
    heapObjectState(exports.memory, address).refCount;
  for (const [name, owned] of [
    ["Array.get!Internal", true],
    ["Array.get!InternalBorrowed", false],
  ]) {
    const get = exports[`fir_ext_${name.replace(".", "_")}`];
    equal(typeof get, "function", `${label} ${name} export`);
    for (const [indexName, index, selected] of indices) {
      const context = `${label} ${name} at ${indexName}`;
      const elements = [0, 1, 2].map(() => allocateOwnedOpaque(exports));
      let array = exports.fir_ext_Array_emptyWithCapacity(
        0, immediateNatural(3));
      for (const element of elements) {
        array = exports.fir_ext_Array_push(0, array, element);
      }
      const fallback = allocateOwnedOpaque(exports);
      const indexReferences = (index & 1) === 1 ? 0 : refCount(index);
      const result = get(0, fallback, array, index);
      const expected = selected === undefined ? fallback : elements[selected];
      equal(result, expected, `${context} result`);
      equal(refCount(fallback), selected === undefined && owned ? 2 : 1,
        `${context} default references`);
      elements.forEach((element, position) => equal(refCount(element),
        position === selected && owned ? 2 : 1,
        `${context} element ${position} references`));
      const state = arrayState(exports.memory, array);
      equal(state.refCount, 1, `${context} Array references`);
      equal(state.words.join(","), elements.join(","),
        `${context} Array elements`);
      if ((index & 1) === 0) {
        equal(refCount(index), indexReferences, `${context} index references`);
      }
      if (owned) release(result);
      release(array);
      for (const element of elements) {
        equal(heapObjectState(exports.memory, element).kind, KIND_FREED,
          `${context} leaked an element reference`);
      }
      equal(refCount(fallback), 1, `${context} consumed the borrowed default`);
      release(fallback);

      if (selected === undefined) {
        const empty = exports.fir_ext_Array_emptyWithCapacity(
          0, immediateNatural(0));
        equal(get(0, immediateNatural(47), empty, index), immediateNatural(47),
          `${context} immediate default from an empty Array`);
        release(empty);
      }
    }
  }
}

/**
 * Check `a.set! i v` through the helper and through a compiled caller. Every
 * index at or beyond the size releases the value and returns the original
 * Array, unchanged even when it is unique.
 */
function checkSetBangBounds(exports, label) {
  const release = exports.resident_array_release;
  const object = (address) => heapObjectState(exports.memory, address);
  for (const name of ["fir_ext_Array_set!", "fir_example_Array_setBangCaller"]) {
    for (const [indexName, index, selected] of dynamicIndices(exports)) {
      const context = `${label} ${name} at ${indexName}`;
      const elements = [0, 1, 2].map(() => allocateOwnedOpaque(exports));
      let array = exports.fir_ext_Array_emptyWithCapacity(
        0, immediateNatural(3));
      for (const element of elements) {
        array = exports.fir_ext_Array_push(0, array, element);
      }
      const value = allocateOwnedOpaque(exports);
      const indexReferences = (index & 1) === 1 ? 0 : object(index).refCount;
      const result = exports[name](0, array, index, value);
      equal(result, array, `${context} result`);
      const state = arrayState(exports.memory, array);
      equal(state.refCount, 1, `${context} Array references`);
      const expected = elements.map((element, position) =>
        position === selected ? value : element);
      equal(state.words.join(","), expected.join(","), `${context} elements`);
      if (selected === undefined) {
        equal(object(value).kind, KIND_FREED, `${context} kept the value`);
      } else {
        equal(object(value).refCount, 1, `${context} value references`);
        equal(object(elements[selected]).kind, KIND_FREED,
          `${context} kept the old element`);
      }
      if ((index & 1) === 0) {
        equal(object(index).refCount, indexReferences,
          `${context} index references`);
      }
      release(array);
      for (const element of expected) {
        equal(object(element).kind, KIND_FREED,
          `${context} leaked an element reference`);
      }
    }
  }
}

/** Check the zero-import resident Array.uget/uset/replicate/pop frontier. */
export async function checkResidentArrays(bytes) {
  const module = await WebAssembly.compile(bytes);
  equal(WebAssembly.Module.imports(module).length, 0,
    "resident array module retained an import");
  const { exports } = await WebAssembly.instantiate(module, {});
  expect(exports.memory instanceof WebAssembly.Memory,
    "resident array memory export is missing");
  const replicate = exports.fir_ext_Array_replicate;
  const emptyWithCapacity = exports.fir_ext_Array_emptyWithCapacity;
  const push = exports.fir_ext_Array_push;
  const ugetBorrowed = exports.fir_ext_Array_ugetBorrowed;
  const uget = exports.fir_ext_Array_uget;
  const uset = exports.fir_ext_Array_uset;
  const getBangBorrowed = exports["fir_ext_Array_get!InternalBorrowed"];
  const getBang = exports["fir_ext_Array_get!Internal"];
  const getInternalBorrowed = exports.fir_ext_Array_getInternalBorrowed;
  const getInternal = exports.fir_ext_Array_getInternal;
  const set = exports.fir_ext_Array_set;
  const setBang = exports["fir_ext_Array_set!"];
  const swap = exports.fir_ext_Array_swap;
  const pop = exports.fir_ext_Array_pop;
  const arrayMk = exports.fir_ext_Array_mk;
  const arrayToList = exports.fir_ext_Array_toList;
  const allocateListCons = exports.fir_array_allocate_list_cons;
  const release = exports.resident_array_release;
  equal(typeof emptyWithCapacity, "function", "Array.emptyWithCapacity export");
  equal(typeof push, "function", "Array.push export");
  equal(typeof replicate, "function", "Array.replicate export");
  equal(typeof ugetBorrowed, "function", "Array.ugetBorrowed export");
  equal(typeof uget, "function", "Array.uget export");
  equal(typeof uset, "function", "Array.uset export");
  equal(typeof getBangBorrowed, "function",
    "Array.get!InternalBorrowed export");
  equal(typeof getBang, "function", "Array.get!Internal export");
  equal(typeof getInternalBorrowed, "function",
    "Array.getInternalBorrowed export");
  equal(typeof getInternal, "function", "Array.getInternal export");
  equal(typeof set, "function", "Array.set export");
  equal(typeof setBang, "function", "Array.set! export");
  equal(typeof swap, "function", "Array.swap export");
  equal(typeof pop, "function", "Array.pop export");
  equal(typeof arrayMk, "function", "Array.mk export");
  equal(typeof arrayToList, "function", "Array.toList export");
  equal(typeof allocateListCons, "function",
    "resident List.cons allocator export");
  equal(typeof release, "function", "array release export");

  const malformed = exports.fir_heap_alloc(32);
  const malformedView = new DataView(exports.memory.buffer);
  malformedView.setUint32(malformed, KIND_CONSTRUCTOR, true);
  malformedView.setUint32(malformed + 4, LIVE, true);
  malformedView.setUint32(malformed + 8, 1, true);
  malformedView.setUint32(malformed + 12, 32, true);
  malformedView.setUint32(malformed + 16, 0x41525259, true);
  malformedView.setUint32(malformed + 20, 0, true);
  malformedView.setUint32(malformed + 24, 0, true);
  malformedView.setUint32(malformed + 28, 0, true);
  expectTrap(() => ugetBorrowed(0, malformed, 0, 0),
    "checked Array.ugetBorrowed malformed kind");

  let inputList = 1;
  const inputListAddresses = [];
  for (const value of [3, 2, 1]) {
    inputList = allocateListCons(immediateNatural(value), inputList);
    inputListAddresses.push(inputList);
  }
  equal(listState(exports.memory, inputList).words.join(","),
    [1, 2, 3].map(immediateNatural).join(","),
    "List.cons standalone construction");
  const convertedArray = arrayMk(0, inputList);
  equal(arrayState(exports.memory, convertedArray).words.join(","),
    [1, 2, 3].map(immediateNatural).join(","), "Array.mk ordering");
  for (const address of inputListAddresses) {
    equal(heapObjectState(exports.memory, address).kind, KIND_FREED,
      "Array.mk did not consume a unique List node");
  }
  const convertedList = arrayToList(0, convertedArray);
  equal(heapObjectState(exports.memory, convertedArray).kind, KIND_FREED,
    "Array.toList did not consume its unique Array");
  const convertedListState = listState(exports.memory, convertedList);
  equal(convertedListState.words.join(","),
    [1, 2, 3].map(immediateNatural).join(","), "Array.toList ordering");
  release(convertedList);
  for (const address of convertedListState.addresses) {
    equal(heapObjectState(exports.memory, address).kind, KIND_FREED,
      "released Array.toList node remained live");
  }

  const emptyFromList = arrayMk(0, 1);
  equal(arrayState(exports.memory, emptyFromList).size, 0,
    "Array.mk empty size");
  equal(arrayToList(0, emptyFromList), 1, "Array.toList empty result");
  equal(heapObjectState(exports.memory, emptyFromList).kind, KIND_FREED,
    "Array.toList empty did not consume its Array");
  expectTrap(() => arrayMk(0, 3), "Array.mk malformed immediate List");

  // Regression (FIR-BUG-wasm-none-require-list-cons-exact-allocation-trap):
  // A List.cons reusing a larger freed block (allocationBytes = 64 >= 40) must
  // be accepted, while an undersized block (allocationBytes = 32 < 40) traps.
  const oversizedCons = exports.fir_heap_alloc(64);
  const oversizedView = new DataView(exports.memory.buffer);
  oversizedView.setUint32(oversizedCons, KIND_CONSTRUCTOR, true);
  oversizedView.setUint32(oversizedCons + 4, LIVE, true);
  oversizedView.setUint32(oversizedCons + 8, 1, true);
  oversizedView.setUint32(oversizedCons + 12, 64, true);
  oversizedView.setUint32(oversizedCons + 16, 1, true);
  oversizedView.setUint32(oversizedCons + 20, 2, true);
  oversizedView.setUint32(oversizedCons + 24, 0, true);
  oversizedView.setUint32(oversizedCons + 28, 0, true);
  oversizedView.setUint32(oversizedCons + 32, immediateNatural(99), true);
  oversizedView.setUint32(oversizedCons + 36, 1, true);
  const oversizedArray = arrayMk(0, oversizedCons);
  equal(arrayState(exports.memory, oversizedArray).words.join(","),
    String(immediateNatural(99)),
    "Array.mk rejected List.cons in a larger (> 40B) reused block");
  equal(heapObjectState(exports.memory, oversizedCons).kind, KIND_FREED,
    "Array.mk did not consume oversized unique List.cons node");
  release(oversizedArray);

  const undersizedCons = exports.fir_heap_alloc(32);
  const undersizedView = new DataView(exports.memory.buffer);
  undersizedView.setUint32(undersizedCons, KIND_CONSTRUCTOR, true);
  undersizedView.setUint32(undersizedCons + 4, LIVE, true);
  undersizedView.setUint32(undersizedCons + 8, 1, true);
  undersizedView.setUint32(undersizedCons + 12, 32, true);
  undersizedView.setUint32(undersizedCons + 16, 1, true);
  undersizedView.setUint32(undersizedCons + 20, 2, true);
  undersizedView.setUint32(undersizedCons + 24, 0, true);
  undersizedView.setUint32(undersizedCons + 28, 0, true);
  expectTrap(() => arrayMk(0, undersizedCons),
    "Array.mk must still trap on undersized (< 40B) List.cons");

  const sharedListChild = allocateOwnedOpaque(exports);
  const sharedList = allocateListCons(sharedListChild, 1);
  new DataView(exports.memory.buffer).setUint32(sharedList + 8, 2, true);
  const sharedListArray = arrayMk(0, sharedList);
  equal(heapObjectState(exports.memory, sharedList).refCount, 1,
    "Array.mk did not consume one shared List reference");
  equal(heapObjectState(exports.memory, sharedListChild).refCount, 2,
    "Array.mk did not retain a shared List element");
  release(sharedListArray);
  equal(heapObjectState(exports.memory, sharedListChild).refCount, 1,
    "Array.mk shared element did not survive its Array release");
  release(sharedList);
  equal(heapObjectState(exports.memory, sharedListChild).kind, KIND_FREED,
    "Array.mk shared element remained live after final List release");

  // Regression (FIR-BUG-wasm-none-list-consume-retain-before-release): an
  // exclusive node or Array moves its references. Retaining them first would
  // freeze a count that is exactly at the maximum, and nothing would free it.
  const MAX_EXACT_RC = 0x7fffffff;
  const references = (address) =>
    heapObjectState(exports.memory, address).refCount;
  const setReferences = (address, count) =>
    new DataView(exports.memory.buffer).setUint32(address + 8, count, true);
  const movedChild = allocateOwnedOpaque(exports);
  const borrowedChild = allocateOwnedOpaque(exports);
  const fullLast = allocateListCons(borrowedChild, 1);
  const fullTail = allocateListCons(immediateNatural(5), fullLast);
  const fullHead = allocateListCons(movedChild, fullTail);
  setReferences(movedChild, MAX_EXACT_RC);
  setReferences(fullTail, MAX_EXACT_RC);
  const fullArray = arrayMk(0, fullHead);
  equal(arrayState(exports.memory, fullArray).words.join(","),
    [movedChild, immediateNatural(5), borrowedChild].join(","),
    "Array.mk elements with a shared tail");
  equal(heapObjectState(exports.memory, fullHead).kind, KIND_FREED,
    "Array.mk must free the unique node before a shared tail");
  equal(references(movedChild), MAX_EXACT_RC,
    "Array.mk must move the element of a unique node");
  equal(references(fullTail), MAX_EXACT_RC - 1,
    "Array.mk must not freeze a tail at the maximum exact count");
  equal(references(fullLast), 1,
    "Array.mk must only borrow the nodes behind a shared one");
  equal(references(borrowedChild), 2,
    "Array.mk must retain the element of a borrowed node");
  const movedList = arrayToList(0, fullArray);
  equal(listState(exports.memory, movedList).words.join(","),
    [movedChild, immediateNatural(5), borrowedChild].join(","),
    "Array.toList elements of a unique Array");
  equal(heapObjectState(exports.memory, fullArray).kind, KIND_FREED,
    "Array.toList must free a unique Array");
  equal(references(movedChild), MAX_EXACT_RC,
    "Array.toList must move the elements of a unique Array");
  equal(references(borrowedChild), 2,
    "Array.toList must not change the count of a moved element");
  setReferences(movedChild, 1);
  setReferences(fullTail, 1);
  release(movedList);
  release(fullTail);
  for (const address of [movedChild, borrowedChild, fullTail, fullLast]) {
    equal(heapObjectState(exports.memory, address).kind, KIND_FREED,
      "a moved or borrowed object remained live after its last release");
  }

  const persistentList = allocateListCons(immediateNatural(17), 1);
  const persistentListView = new DataView(exports.memory.buffer);
  persistentListView.setUint32(persistentList + 4, LIVE_PERSISTENT, true);
  persistentListView.setUint32(persistentList + 8, 0, true);
  const persistentListArray = arrayMk(0, persistentList);
  equal(arrayState(exports.memory, persistentListArray).words[0],
    immediateNatural(17), "Array.mk persistent List element");
  equal(heapObjectState(exports.memory, persistentList).kind, KIND_CONSTRUCTOR,
    "Array.mk retired a persistent List");
  release(persistentListArray);

  const sharedArrayChild = allocateOwnedOpaque(exports);
  const sharedArray = replicate(0, immediateNatural(1), sharedArrayChild);
  new DataView(exports.memory.buffer).setUint32(sharedArray + 8, 2, true);
  const sharedArrayList = arrayToList(0, sharedArray);
  equal(heapObjectState(exports.memory, sharedArray).refCount, 1,
    "Array.toList did not consume one shared Array reference");
  equal(heapObjectState(exports.memory, sharedArrayChild).refCount, 2,
    "Array.toList did not retain a shared Array element");
  release(sharedArrayList);
  equal(heapObjectState(exports.memory, sharedArrayChild).refCount, 1,
    "Array.toList element did not survive its List release");
  release(sharedArray);
  equal(heapObjectState(exports.memory, sharedArrayChild).kind, KIND_FREED,
    "Array.toList element remained live after final Array release");

  const persistentArray = replicate(
    0, immediateNatural(1), immediateNatural(23));
  const persistentArrayView = new DataView(exports.memory.buffer);
  persistentArrayView.setUint32(persistentArray + 4, LIVE_PERSISTENT, true);
  persistentArrayView.setUint32(persistentArray + 8, 0, true);
  const persistentArrayList = arrayToList(0, persistentArray);
  equal(listState(exports.memory, persistentArrayList).words[0],
    immediateNatural(23), "Array.toList persistent Array element");
  equal(heapObjectState(exports.memory, persistentArray).kind, KIND_OPAQUE,
    "Array.toList retired a persistent Array");
  release(persistentArrayList);

  const value = immediateNatural(21);
  const replacement = immediateNatural(49);
  let roomy = emptyWithCapacity(0, immediateNatural(4));
  const roomyInitial = arrayState(exports.memory, roomy);
  equal(roomyInitial.flags, LIVE, "emptyWithCapacity unique flags");
  equal(roomyInitial.refCount, 1,
    "emptyWithCapacity unique reference count");
  equal(roomyInitial.size, 0, "emptyWithCapacity size");
  equal(roomyInitial.capacity, 4, "emptyWithCapacity capacity");
  const roomyFrontier = exports.fir_heap_frontier();
  for (let index = 0; index < 4; index += 1) {
    const pushed = push(0, roomy, immediateNatural(index + 1));
    equal(pushed, roomy, `Array.push exclusive identity ${index}`);
    roomy = pushed;
  }
  equal(exports.fir_heap_frontier(), roomyFrontier,
    "Array.push allocated within exclusive capacity");
  equal(arrayState(exports.memory, roomy).words.join(","),
    [1, 2, 3, 4].map(immediateNatural).join(","),
    "Array.push exclusive elements");
  const grown = push(0, roomy, immediateNatural(5));
  expect(grown !== roomy, "Array.push retained a full array");
  const grownState = arrayState(exports.memory, grown);
  equal(grownState.capacity, 10, "Array.push geometric capacity");
  equal(grownState.words.join(","),
    [1, 2, 3, 4, 5].map(immediateNatural).join(","),
    "Array.push grown elements");
  equal(new DataView(exports.memory.buffer).getUint32(roomy, true), KIND_FREED,
    "Array.push did not consume the grown exclusive input");
  const recycledRoomy = emptyWithCapacity(0, immediateNatural(4));
  equal(recycledRoomy, roomy,
    "Array.push retirement did not recycle the transferred allocation");
  release(recycledRoomy);

  const original = replicate(0, immediateNatural(3), value);
  expect(original >= 1024 && original % 8 === 0,
    "Array.replicate returned an invalid address");
  const originalState = arrayState(exports.memory, original);
  equal(originalState.flags, LIVE, "Array.replicate unique flags");
  equal(originalState.refCount, 1, "Array.replicate unique reference count");
  expect(originalState.words.every((word) => word === value),
    "Array.replicate did not fill every element");
  equal(uget(0, original, 1, 0), value, "Array.uget middle element");

  const updated = uset(0, original, 1, replacement, 0);
  equal(updated, original, "Array.uset did not reuse its exclusive input");
  expect(arrayState(exports.memory, updated).words.join(",") ===
    [value, replacement, value].join(","),
    "Array.uset replaced the wrong element");
  equal(uget(0, updated, 1, 0), replacement,
    "Array.uget updated element");

  const popped = pop(0, updated);
  equal(popped, updated, "Array.pop did not reuse its exclusive input");
  expect(arrayState(exports.memory, popped).words.join(",") ===
    [value, replacement].join(","),
    "Array.pop retained the wrong prefix");

  const shared = replicate(0, immediateNatural(3), value);
  const sharedView = new DataView(exports.memory.buffer);
  sharedView.setUint32(shared + 8, 2, true);
  const sharedUpdated = uset(0, shared, 1, replacement, 0);
  expect(sharedUpdated !== shared, "Array.uset mutated a shared input");
  equal(arrayState(exports.memory, shared).refCount, 1,
    "Array.uset did not consume one shared input reference");
  equal(arrayState(exports.memory, shared).words.join(","),
    [value, value, value].join(","), "Array.uset mutated a shared alias");
  equal(arrayState(exports.memory, sharedUpdated).words.join(","),
    [value, replacement, value].join(","), "Array.uset shared copy");

  const frozen = replicate(0, immediateNatural(3), value);
  const frozenView = new DataView(exports.memory.buffer);
  const FROZEN_RC = 0x80000000;
  frozenView.setUint32(frozen + 8, FROZEN_RC, true);
  const frozenUpdated = uset(0, frozen, 1, replacement, 0);
  expect(frozenUpdated !== frozen, "Array.uset mutated a sticky-frozen input");
  equal(arrayState(exports.memory, frozen).refCount, FROZEN_RC,
    "Array.uset decremented a sticky-frozen input");
  equal(arrayState(exports.memory, frozen).words.join(","),
    [value, value, value].join(","), "Array.uset mutated a sticky-frozen alias");
  equal(arrayState(exports.memory, frozenUpdated).words.join(","),
    [value, replacement, value].join(","), "Array.uset sticky-frozen copy");
  const frozenPushed = push(0, frozen, replacement);
  expect(frozenPushed !== frozen, "Array.push mutated a sticky-frozen input");
  equal(arrayState(exports.memory, frozen).refCount, FROZEN_RC,
    "Array.push decremented a sticky-frozen input");
  const frozenPopped = pop(0, frozen);
  expect(frozenPopped !== frozen, "Array.pop mutated a sticky-frozen input");
  equal(arrayState(exports.memory, frozen).refCount, FROZEN_RC,
    "Array.pop decremented a sticky-frozen input");
  const frozenSwapped = swap(
    0, frozen, immediateNatural(0), immediateNatural(2), 0, 0);
  expect(frozenSwapped !== frozen, "Array.swap mutated a sticky-frozen input");
  equal(arrayState(exports.memory, frozen).refCount, FROZEN_RC,
    "Array.swap decremented a sticky-frozen input");
  const frozenList = arrayToList(0, frozen);
  equal(arrayState(exports.memory, frozen).refCount, FROZEN_RC,
    "Array.toList decremented a sticky-frozen input");
  release(frozen);
  equal(arrayState(exports.memory, frozen).refCount, FROZEN_RC,
    "release decremented a sticky-frozen array");
  release(frozenUpdated);
  release(frozenPushed);
  release(frozenPopped);
  release(frozenSwapped);
  release(frozenList);

  const persistent = replicate(0, immediateNatural(3), value);
  const persistentView = new DataView(exports.memory.buffer);
  persistentView.setUint32(persistent + 4, LIVE_PERSISTENT, true);
  persistentView.setUint32(persistent + 8, 0, true);
  const persistentUpdated = uset(0, persistent, 1, replacement, 0);
  expect(persistentUpdated !== persistent,
    "Array.uset mutated a persistent input");
  equal(arrayState(exports.memory, persistent).words.join(","),
    [value, value, value].join(","), "Array.uset mutated persistent input");
  equal(arrayState(exports.memory, persistentUpdated).words.join(","),
    [value, replacement, value].join(","), "Array.uset persistent copy");

  const sharedPopInput = replicate(0, immediateNatural(3), value);
  const sharedPopView = new DataView(exports.memory.buffer);
  sharedPopView.setUint32(sharedPopInput + 8, 2, true);
  const sharedPopped = pop(0, sharedPopInput);
  expect(sharedPopped !== sharedPopInput, "Array.pop mutated a shared input");
  equal(arrayState(exports.memory, sharedPopInput).refCount, 1,
    "Array.pop did not consume one shared input reference");
  equal(arrayState(exports.memory, sharedPopInput).size, 3,
    "Array.pop mutated a shared alias");
  equal(arrayState(exports.memory, sharedPopped).size, 2,
    "Array.pop shared copy size");

  const empty = replicate(0, immediateNatural(0), value);
  expect(arrayState(exports.memory, empty).words.length === 0,
    "Array.replicate zero did not create an empty array");
  equal(pop(0, empty), empty, "Array.pop empty identity");
  expectTrap(() => uget(0, original, 3, 0), "Array.uget out of bounds");
  expectTrap(() => uset(0, original, 3, replacement, 0),
    "Array.uset out of bounds");
  expectTrap(() => replicate(0, 0, value), "Array.replicate invalid Nat");

  let naturalIndexed = emptyWithCapacity(0, immediateNatural(3));
  naturalIndexed = push(0, naturalIndexed, immediateNatural(10));
  naturalIndexed = push(0, naturalIndexed, immediateNatural(20));
  naturalIndexed = push(0, naturalIndexed, immediateNatural(30));
  equal(set(0, naturalIndexed, immediateNatural(1), immediateNatural(21), 0),
    naturalIndexed, "Array.set did not reuse its exclusive input");
  equal(arrayState(exports.memory, naturalIndexed).words.join(","),
    [10, 21, 30].map(immediateNatural).join(","),
    "Array.set Nat-indexed replacement");
  equal(setBang(0, naturalIndexed, immediateNatural(2), immediateNatural(31)),
    naturalIndexed, "Array.set! did not reuse its in-bounds exclusive input");
  equal(arrayState(exports.memory, naturalIndexed).words.join(","),
    [10, 21, 31].map(immediateNatural).join(","),
    "Array.set! in-bounds replacement");
  const discardedReplacement = allocateOwnedOpaque(exports);
  equal(setBang(
    0, naturalIndexed, immediateNatural(30), discardedReplacement),
  naturalIndexed, "Array.set! out-of-bounds identity");
  equal(heapObjectState(exports.memory, discardedReplacement).kind, KIND_FREED,
    "Array.set! out-of-bounds did not consume its replacement");
  equal(swap(
    0, naturalIndexed, immediateNatural(0), immediateNatural(2), 0, 0),
  naturalIndexed, "Array.swap did not reuse its exclusive input");
  equal(arrayState(exports.memory, naturalIndexed).words.join(","),
    [31, 21, 10].map(immediateNatural).join(","),
    "Array.swap exclusive elements");

  let sharedSwap = emptyWithCapacity(0, immediateNatural(3));
  sharedSwap = push(0, sharedSwap, immediateNatural(4));
  sharedSwap = push(0, sharedSwap, immediateNatural(5));
  sharedSwap = push(0, sharedSwap, immediateNatural(6));
  new DataView(exports.memory.buffer).setUint32(sharedSwap + 8, 2, true);
  const sharedSwapResult = swap(
    0, sharedSwap, immediateNatural(0), immediateNatural(2), 0, 0);
  expect(sharedSwapResult !== sharedSwap,
    "Array.swap mutated a shared input");
  equal(arrayState(exports.memory, sharedSwap).refCount, 1,
    "Array.swap did not consume one shared input reference");
  equal(arrayState(exports.memory, sharedSwap).words.join(","),
    [4, 5, 6].map(immediateNatural).join(","),
    "Array.swap mutated a shared alias");
  equal(arrayState(exports.memory, sharedSwapResult).words.join(","),
    [6, 5, 4].map(immediateNatural).join(","),
    "Array.swap shared copy");
  release(sharedSwap);
  release(sharedSwapResult);

  let sharedEqualSwap = emptyWithCapacity(0, immediateNatural(3));
  sharedEqualSwap = push(0, sharedEqualSwap, immediateNatural(7));
  sharedEqualSwap = push(0, sharedEqualSwap, immediateNatural(8));
  sharedEqualSwap = push(0, sharedEqualSwap, immediateNatural(9));
  new DataView(exports.memory.buffer).setUint32(sharedEqualSwap + 8, 2, true);
  const sharedEqualSwapResult = swap(
    0, sharedEqualSwap, immediateNatural(1), immediateNatural(1), 0, 0);
  expect(sharedEqualSwapResult !== sharedEqualSwap,
    "Array.swap equal indices retained a shared input");
  equal(arrayState(exports.memory, sharedEqualSwap).refCount, 1,
    "Array.swap equal indices did not consume one shared input reference");
  equal(arrayState(exports.memory, sharedEqualSwapResult).refCount, 1,
    "Array.swap equal indices did not return an exclusive copy");
  equal(arrayState(exports.memory, sharedEqualSwapResult).words.join(","),
    [7, 8, 9].map(immediateNatural).join(","),
    "Array.swap equal indices changed elements");
  equal(uset(
    0, sharedEqualSwapResult, 1, immediateNatural(80), 0),
  sharedEqualSwapResult,
  "Array.swap equal-index result was not reusable by the next mutation");
  release(sharedEqualSwap);
  release(sharedEqualSwapResult);

  const emptyGetBang = replicate(
    0, immediateNatural(0), immediateNatural(0));
  const defaultChild = allocateOwnedOpaque(exports);
  equal(getBang(0, defaultChild, emptyGetBang, immediateNatural(0)),
    defaultChild, "Array.get!Internal default result");
  equal(heapObjectState(exports.memory, defaultChild).refCount, 2,
    "Array.get!Internal did not retain its default result");
  release(defaultChild);
  equal(heapObjectState(exports.memory, defaultChild).refCount, 1,
    "Array.get!Internal default release consumed its parent reference");
  equal(getBangBorrowed(
    0, defaultChild, emptyGetBang, immediateNatural(0)),
  defaultChild, "Array.get!InternalBorrowed default result");
  equal(heapObjectState(exports.memory, defaultChild).refCount, 1,
    "Array.get!InternalBorrowed retained its default result");
  release(emptyGetBang);

  const getBangChild = allocateOwnedOpaque(exports);
  const getBangArray = replicate(0, immediateNatural(1), getBangChild);
  equal(getBangBorrowed(
    0, immediateNatural(0), getBangArray, immediateNatural(0)),
  getBangChild, "Array.get!InternalBorrowed in-bounds result");
  equal(heapObjectState(exports.memory, getBangChild).refCount, 1,
    "Array.get!InternalBorrowed retained an in-bounds result");
  equal(getBang(0, immediateNatural(0), getBangArray, immediateNatural(0)),
    getBangChild, "Array.get!Internal in-bounds result");
  equal(heapObjectState(exports.memory, getBangChild).refCount, 2,
    "Array.get!Internal did not retain an in-bounds result");
  release(getBangChild);
  release(getBangArray);
  equal(heapObjectState(exports.memory, getBangChild).kind, KIND_FREED,
    "Array.get!Internal in-bounds result remained live");
  release(defaultChild);
  equal(heapObjectState(exports.memory, defaultChild).kind, KIND_FREED,
    "Array.get!Internal default parent remained live");

  const getChild = allocateOwnedOpaque(exports);
  const getOwnedArray = replicate(0, immediateNatural(1), getChild);
  const getOwnedChild = getInternal(
    0, getOwnedArray, immediateNatural(0), 0);
  equal(getOwnedChild, getChild, "Array.getInternal owned child");
  equal(heapObjectState(exports.memory, getChild).refCount, 2,
    "Array.getInternal did not retain its result");
  release(getOwnedArray);
  equal(heapObjectState(exports.memory, getChild).refCount, 1,
    "Array.getInternal result did not survive its source");
  release(getOwnedChild);
  equal(heapObjectState(exports.memory, getChild).kind, KIND_FREED,
    "Array.getInternal result remained live after release");
  release(naturalIndexed);

  const child = allocateOwnedOpaque(exports);
  const owned = replicate(0, immediateNatural(3), child);
  equal(heapObjectState(exports.memory, child).refCount, 3,
    "Array.replicate child references");
  const ownedGet = uget(0, owned, 1, 0);
  equal(ownedGet, child, "Array.uget owned child");
  equal(heapObjectState(exports.memory, child).refCount, 4,
    "Array.uget did not retain its owned result");
  const replacementChild = allocateOwnedOpaque(exports);
  equal(uset(0, owned, 1, replacementChild, 0), owned,
    "Array.uset owned child identity");
  equal(heapObjectState(exports.memory, child).refCount, 3,
    "Array.uset did not release the replaced child");
  equal(heapObjectState(exports.memory, replacementChild).refCount, 1,
    "Array.uset did not transfer the replacement child");
  equal(pop(0, owned), owned, "Array.pop owned child identity");
  equal(heapObjectState(exports.memory, child).refCount, 2,
    "Array.pop did not release the removed child");
  release(owned);
  equal(heapObjectState(exports.memory, owned).kind, KIND_FREED,
    "final Array release did not retire its header");
  equal(heapObjectState(exports.memory, replacementChild).kind, KIND_FREED,
    "final Array release did not release replacement child");
  equal(heapObjectState(exports.memory, child).refCount, 1,
    "final Array release did not release retained child");
  release(ownedGet);
  equal(heapObjectState(exports.memory, child).kind, KIND_FREED,
    "released Array.uget result remained live");

  const zeroChild = allocateOwnedOpaque(exports);
  replicate(0, immediateNatural(0), zeroChild);
  equal(heapObjectState(exports.memory, zeroChild).kind, KIND_FREED,
    "Array.replicate zero did not consume its value");

  const sharedChild = allocateOwnedOpaque(exports);
  const sharedOwned = replicate(0, immediateNatural(3), sharedChild);
  new DataView(exports.memory.buffer).setUint32(sharedOwned + 8, 2, true);
  const sharedReplacement = allocateOwnedOpaque(exports);
  const sharedOwnedUpdated = uset(
    0, sharedOwned, 1, sharedReplacement, 0);
  equal(heapObjectState(exports.memory, sharedChild).refCount, 5,
    "shared Array.uset did not retain copied children");
  equal(heapObjectState(exports.memory, sharedReplacement).refCount, 1,
    "shared Array.uset did not transfer replacement child");
  release(sharedOwned);
  equal(heapObjectState(exports.memory, sharedChild).refCount, 2,
    "shared Array.uset original release count");
  release(sharedOwnedUpdated);
  equal(heapObjectState(exports.memory, sharedChild).kind, KIND_FREED,
    "shared Array.uset copied children remained live");
  equal(heapObjectState(exports.memory, sharedReplacement).kind, KIND_FREED,
    "shared Array.uset replacement remained live");

  const sharedPopChild = allocateOwnedOpaque(exports);
  const sharedPopOwned = replicate(0, immediateNatural(3), sharedPopChild);
  new DataView(exports.memory.buffer).setUint32(sharedPopOwned + 8, 2, true);
  const sharedPopResult = pop(0, sharedPopOwned);
  equal(heapObjectState(exports.memory, sharedPopChild).refCount, 5,
    "shared Array.pop did not retain copied children");
  release(sharedPopOwned);
  equal(heapObjectState(exports.memory, sharedPopChild).refCount, 2,
    "shared Array.pop original release count");
  release(sharedPopResult);
  equal(heapObjectState(exports.memory, sharedPopChild).kind, KIND_FREED,
    "shared Array.pop copied children remained live");

  const sharedPushChild = allocateOwnedOpaque(exports);
  let sharedPushInput = emptyWithCapacity(0, immediateNatural(4));
  sharedPushInput = push(0, sharedPushInput, sharedPushChild);
  new DataView(exports.memory.buffer).setUint32(sharedPushInput + 8, 2, true);
  const sharedPushValue = allocateOwnedOpaque(exports);
  const sharedPushResult = push(0, sharedPushInput, sharedPushValue);
  expect(sharedPushResult !== sharedPushInput,
    "Array.push mutated a shared input");
  equal(arrayState(exports.memory, sharedPushInput).refCount, 1,
    "Array.push did not consume one shared input reference");
  equal(arrayState(exports.memory, sharedPushResult).capacity, 4,
    "Array.push shared copy did not choose capacity from resulting size");
  equal(heapObjectState(exports.memory, sharedPushChild).refCount, 2,
    "Array.push did not retain a copied shared child");
  equal(heapObjectState(exports.memory, sharedPushValue).refCount, 1,
    "Array.push did not transfer its appended child");
  release(sharedPushInput);
  equal(heapObjectState(exports.memory, sharedPushChild).refCount, 1,
    "Array.push copied child did not survive the source release");
  release(sharedPushResult);
  equal(heapObjectState(exports.memory, sharedPushChild).kind, KIND_FREED,
    "Array.push copied child remained live");
  equal(heapObjectState(exports.memory, sharedPushValue).kind, KIND_FREED,
    "Array.push appended child remained live");

  const persistentPushInput = replicate(
    0, immediateNatural(1), immediateNatural(91));
  const persistentPushView = new DataView(exports.memory.buffer);
  persistentPushView.setUint32(persistentPushInput + 4, LIVE_PERSISTENT, true);
  persistentPushView.setUint32(persistentPushInput + 8, 0, true);
  const persistentPushValue = allocateOwnedOpaque(exports);
  const persistentPushResult = push(
    0, persistentPushInput, persistentPushValue);
  expect(persistentPushResult !== persistentPushInput,
    "Array.push mutated a persistent input");
  equal(arrayState(exports.memory, persistentPushInput).size, 1,
    "Array.push changed a persistent input size");
  equal(arrayState(exports.memory, persistentPushResult).flags, LIVE,
    "Array.push did not return an ordinary copy of a persistent input");
  equal(arrayState(exports.memory, persistentPushResult).words.join(","),
    [immediateNatural(91), persistentPushValue].join(","),
    "Array.push persistent copy elements");
  release(persistentPushResult);
  equal(heapObjectState(exports.memory, persistentPushValue).kind, KIND_FREED,
    "Array.push persistent appended child remained live");

  const sharedEmptyPop = emptyWithCapacity(0, immediateNatural(3));
  new DataView(exports.memory.buffer).setUint32(sharedEmptyPop + 8, 2, true);
  const sharedEmptyPopResult = pop(0, sharedEmptyPop);
  expect(sharedEmptyPopResult !== sharedEmptyPop,
    "Array.pop retained a shared empty input");
  equal(arrayState(exports.memory, sharedEmptyPop).refCount, 1,
    "Array.pop did not consume one shared empty input reference");
  equal(arrayState(exports.memory, sharedEmptyPopResult).capacity, 0,
    "Array.pop retained spare capacity on a shared empty copy");
  release(sharedEmptyPop);
  release(sharedEmptyPopResult);

  // Shared copies must choose capacity from resulting size, never old capacity.
  let roomyShared = emptyWithCapacity(0, immediateNatural(1000));
  roomyShared = push(0, roomyShared, immediateNatural(7));
  new DataView(exports.memory.buffer).setUint32(roomyShared + 8, 6, true);
  const roomySharedSet = set(
    0, roomyShared, immediateNatural(0), immediateNatural(8), 0);
  equal(arrayState(exports.memory, roomySharedSet).capacity, 1,
    "Array.set shared copy must size capacity from resulting length");
  const roomySharedUset = uset(0, roomyShared, 0, immediateNatural(9), 0);
  equal(arrayState(exports.memory, roomySharedUset).capacity, 1,
    "Array.uset shared copy must size capacity from resulting length");
  const roomySharedSetBang = setBang(
    0, roomyShared, immediateNatural(0), immediateNatural(10));
  equal(arrayState(exports.memory, roomySharedSetBang).capacity, 1,
    "Array.set! shared copy must size capacity from resulting length");
  const roomySharedSwap = swap(
    0, roomyShared, immediateNatural(0), immediateNatural(0), 0, 0);
  equal(arrayState(exports.memory, roomySharedSwap).capacity, 1,
    "Array.swap shared copy must size capacity from resulting length");
  const roomySharedPop = pop(0, roomyShared);
  equal(arrayState(exports.memory, roomySharedPop).capacity, 0,
    "Array.pop shared copy must size capacity from resulting length");
  new DataView(exports.memory.buffer).setUint32(roomyShared + 8, 2, true);
  const roomySharedPush = push(0, roomyShared, immediateNatural(11));
  equal(arrayState(exports.memory, roomySharedPush).capacity, 4,
    "Array.push shared copy (size=1, cap=1000) must reserve at most 2*(size+1)");
  release(roomyShared);
  release(roomySharedSet);
  release(roomySharedUset);
  release(roomySharedSetBang);
  release(roomySharedSwap);
  release(roomySharedPop);
  release(roomySharedPush);

  let halfFullShared = emptyWithCapacity(0, immediateNatural(20));
  for (let index = 0; index < 10; index += 1) {
    halfFullShared = push(0, halfFullShared, immediateNatural(index));
  }
  new DataView(exports.memory.buffer).setUint32(halfFullShared + 8, 2, true);
  const halfFullSharedPush = push(0, halfFullShared, immediateNatural(10));
  equal(arrayState(exports.memory, halfFullSharedPush).size, 11,
    "Array.push shared copy (size=10, cap=20) size");
  equal(arrayState(exports.memory, halfFullSharedPush).capacity, 22,
    "Array.push shared copy (size=10, cap=20) must reserve 2*(10+1)=22 slots");
  release(halfFullShared);
  release(halfFullSharedPush);

  const persistentPopInput = replicate(
    0, immediateNatural(2), immediateNatural(92));
  const persistentPopView = new DataView(exports.memory.buffer);
  persistentPopView.setUint32(persistentPopInput + 4, LIVE_PERSISTENT, true);
  persistentPopView.setUint32(persistentPopInput + 8, 0, true);
  const persistentPopResult = pop(0, persistentPopInput);
  expect(persistentPopResult !== persistentPopInput,
    "Array.pop mutated a persistent input");
  equal(arrayState(exports.memory, persistentPopInput).size, 2,
    "Array.pop changed a persistent input size");
  equal(arrayState(exports.memory, persistentPopResult).size, 1,
    "Array.pop persistent result size");
  release(persistentPopResult);

  let persistentSwapInput = emptyWithCapacity(0, immediateNatural(2));
  persistentSwapInput = push(0, persistentSwapInput, immediateNatural(93));
  persistentSwapInput = push(0, persistentSwapInput, immediateNatural(94));
  const persistentSwapView = new DataView(exports.memory.buffer);
  persistentSwapView.setUint32(persistentSwapInput + 4, LIVE_PERSISTENT, true);
  persistentSwapView.setUint32(persistentSwapInput + 8, 0, true);
  const persistentSwapResult = swap(
    0, persistentSwapInput, immediateNatural(0), immediateNatural(1), 0, 0);
  expect(persistentSwapResult !== persistentSwapInput,
    "Array.swap mutated a persistent input");
  equal(arrayState(exports.memory, persistentSwapInput).words.join(","),
    [93, 94].map(immediateNatural).join(","),
    "Array.swap changed persistent input elements");
  equal(arrayState(exports.memory, persistentSwapResult).words.join(","),
    [94, 93].map(immediateNatural).join(","),
    "Array.swap persistent result elements");
  release(persistentSwapResult);

  const sharedSetBangOob = replicate(
    0, immediateNatural(1), immediateNatural(95));
  new DataView(exports.memory.buffer).setUint32(sharedSetBangOob + 8, 2, true);
  const sharedSetBangDiscarded = allocateOwnedOpaque(exports);
  equal(setBang(0, sharedSetBangOob, immediateNatural(1),
    sharedSetBangDiscarded), sharedSetBangOob,
  "Array.set! out-of-bounds changed shared identity");
  equal(arrayState(exports.memory, sharedSetBangOob).refCount, 2,
    "Array.set! out-of-bounds changed shared reference count");
  equal(heapObjectState(exports.memory, sharedSetBangDiscarded).kind,
    KIND_FREED, "Array.set! did not consume a shared-path replacement");
  release(sharedSetBangOob);
  release(sharedSetBangOob);

  const borrowedReadChild = allocateOwnedOpaque(exports);
  const borrowedReadArray = replicate(
    0, immediateNatural(1), borrowedReadChild);
  equal(ugetBorrowed(0, borrowedReadArray, 0, 0), borrowedReadChild,
    "Array.ugetBorrowed result");
  equal(getInternalBorrowed(
    0, borrowedReadArray, immediateNatural(0), 0),
  borrowedReadChild, "Array.getInternalBorrowed result");
  equal(heapObjectState(exports.memory, borrowedReadChild).refCount, 1,
    "borrowed Array reads retained their result");
  release(borrowedReadArray);
  equal(heapObjectState(exports.memory, borrowedReadChild).kind, KIND_FREED,
    "borrowed Array read source remained live");

  checkGetBangBounds(exports, "checked");
  checkSetBangBounds(exports, "checked");
  for (const [context, corrupt] of [
    ["object kind", (view, address) =>
      view.setUint32(address, KIND_OPAQUE, true)],
    ["released flags", (view, address) => view.setUint32(address + 4, 0, true)],
    ["zero limbs", (view, address) => view.setUint32(address + 20, 0, true)],
    ["immediate payload", (view, address) =>
      view.setBigUint64(address + 32, 0n, true)],
  ]) {
    const index = allocateHeapNatural(exports, [2n ** 63n]);
    corrupt(new DataView(exports.memory.buffer), index);
    for (const get of [getBang, getBangBorrowed]) {
      expectTrap(() => get(0, value, original, index),
        `checked Array.get! malformed index ${context}`);
    }
    expectTrap(() => setBang(0, original, index, immediateNatural(1)),
      `checked Array.set! malformed index ${context}`);
  }
  expect((exports.fir_heap_frontier() >>> 0) !== 0xffffffff,
    "non-OOM Array validation traps must not mark frontier with 0xFFFFFFFF");

  // Reuse of freed dirty 40B/48B blocks must zero spare capacity and alignment padding
  // (FIR-BUG-wasm-none-resident-array-reuse-stale-spare-bytes).
  const dirtyArray40A = replicate(0, immediateNatural(1), immediateNatural(0x1111));
  const dirtyArray40B = replicate(0, immediateNatural(1), immediateNatural(0x2222));
  const dirtyArrayView = new DataView(exports.memory.buffer);
  dirtyArrayView.setUint32(dirtyArray40B + 36, 0xdeadbeef, true);
  release(dirtyArray40A);
  release(dirtyArray40B);
  // dirtyArray40B is now head of the 40B free list with non-zero next link at +32 and 0xdeadbeef at +36.
  const reusedEmptyArray = emptyWithCapacity(0, immediateNatural(1));
  equal(reusedEmptyArray, dirtyArray40B,
    "Array.emptyWithCapacity(1) must reuse the released 40B free-list block");
  const arrayMemBytes = new Uint8Array(exports.memory.buffer);
  for (let off = 32; off < 40; off += 1) {
    equal(arrayMemBytes[reusedEmptyArray + off], 0,
      `Array.emptyWithCapacity(1) left non-zero spare/padding byte at offset ${off}`);
  }
  release(reusedEmptyArray);

  // Shared 1-element set copy (odd length, 40B block) must zero trailing 4B alignment padding [36..40).
  const dirtySet40 = dirtyArray40B;
  new DataView(exports.memory.buffer).setUint32(dirtySet40 + 36, 0xfeedface, true);
  const sharedOneSet = replicate(0, immediateNatural(1), immediateNatural(10));
  new DataView(exports.memory.buffer).setUint32(sharedOneSet + 8, 2, true);
  // Re-establish dirtySet40 on top of the 40B free list if sharedOneSet popped it.
  if (sharedOneSet === dirtySet40) {
    const spare40 = replicate(0, immediateNatural(1), immediateNatural(11));
    new DataView(exports.memory.buffer).setUint32(spare40 + 36, 0xfeedface, true);
    release(spare40);
    const sharedSetCopy = set(
      0, sharedOneSet, immediateNatural(0), immediateNatural(99), 0);
    equal(sharedSetCopy, spare40,
      "shared 1-element Array.set must reuse the released 40B block");
    equal(arrayState(exports.memory, sharedSetCopy).words.join(","),
      String(immediateNatural(99)), "shared 1-element Array.set payload");
    const padBytes = new Uint8Array(exports.memory.buffer);
    for (let off = 36; off < 40; off += 1) {
      equal(padBytes[sharedSetCopy + off], 0,
        `shared 1-element Array.set left non-zero alignment padding at offset ${off}`);
    }
    release(sharedSetCopy);
  }
  release(sharedOneSet);

  // Shared 2-element pop copy (odd resulting length 1, 40B block) must zero alignment padding [36..40).
  const sharedTwoPop = replicate(0, immediateNatural(2), immediateNatural(42));
  new DataView(exports.memory.buffer).setUint32(sharedTwoPop + 8, 2, true);
  const dirtyPop40 = replicate(0, immediateNatural(1), immediateNatural(33));
  new DataView(exports.memory.buffer).setUint32(dirtyPop40 + 36, 0xcafebabe, true);
  release(dirtyPop40);
  const poppedOddCopy = pop(0, sharedTwoPop);
  equal(poppedOddCopy, dirtyPop40,
    "shared 2-element Array.pop must reuse the released 40B block");
  equal(arrayState(exports.memory, poppedOddCopy).words.join(","),
    String(immediateNatural(42)), "shared 2-element Array.pop payload");
  const popPadBytes = new Uint8Array(exports.memory.buffer);
  for (let off = 36; off < 40; off += 1) {
    equal(popPadBytes[poppedOddCopy + off], 0,
      `shared 2-element Array.pop left non-zero alignment padding at offset ${off}`);
  }
  release(poppedOddCopy);
  release(sharedTwoPop);

  // Shared push copy (size 1 -> 2, cap 4, 48B block) must zero spare capacity slots [40..48).
  const sharedPushSrc = replicate(0, immediateNatural(1), immediateNatural(55));
  new DataView(exports.memory.buffer).setUint32(sharedPushSrc + 8, 2, true);
  const dirty48A = replicate(0, immediateNatural(4), immediateNatural(0x3333));
  const dirty48B = replicate(0, immediateNatural(4), immediateNatural(0x4444));
  release(dirty48A);
  release(dirty48B);
  const pushedSpare = push(0, sharedPushSrc, immediateNatural(66));
  equal(pushedSpare, dirty48B,
    "shared Array.push (size 1->2, cap 4) must reuse the released 48B block");
  equal(arrayState(exports.memory, pushedSpare).words.join(","),
    [55, 66].map(immediateNatural).join(","), "shared Array.push payload");
  const pushSpareBytes = new Uint8Array(exports.memory.buffer);
  for (let off = 40; off < 48; off += 1) {
    equal(pushSpareBytes[pushedSpare + off], 0,
      `shared Array.push left non-zero spare capacity byte at offset ${off}`);
  }
  release(pushedSpare);
  release(sharedPushSrc);

  // Array size-overflow OOM traps must mark frontier 0xFFFFFFFF and recover via rewind.
  const multiLimbCap = allocateHeapNatural(exports, [0n, 1n]);
  const savedOomFrontier = exports.fir_heap_frontier() >>> 0;
  expectTrap(() => emptyWithCapacity(0, immediateNatural(0x40000000)),
    "Array.emptyWithCapacity(2^30) byte-size overflow did not trap");
  equal(exports.fir_heap_frontier() >>> 0, 0xffffffff,
    "Array.emptyWithCapacity(2^30) OOM must mark frontier with 0xFFFFFFFF");
  exports.fir_heap_rewind(savedOomFrontier);
  equal(exports.fir_heap_frontier() >>> 0, savedOomFrontier,
    "Array OOM rewind did not restore saved frontier");
  expectTrap(() => emptyWithCapacity(0, multiLimbCap),
    "Array.emptyWithCapacity(2^64) did not trap");
  equal(exports.fir_heap_frontier() >>> 0, 0xffffffff,
    "Array.emptyWithCapacity(2^64) OOM must mark frontier with 0xFFFFFFFF");
  exports.fir_heap_rewind(savedOomFrontier);
  const recoveredArray = emptyWithCapacity(0, immediateNatural(2));
  equal(arrayState(exports.memory, recoveredArray).capacity, 2,
    "Array allocation after OOM rewind failed");
  release(recoveredArray);

  return "PASS zero-import resident arrays";
}

/**
 * Check the typed caller-local Array.set exclusive arm and shared fallback, and
 * the trusted `a[i]!` helpers.
 */
export async function checkResidentTrustedArraySet(bytes) {
  const module = await WebAssembly.compile(bytes);
  equal(WebAssembly.Module.imports(module).length, 0,
    "trusted resident array module retained an import");
  const { exports } = await WebAssembly.instantiate(module, {});
  const replicate = exports.fir_ext_Array_replicate;
  const setCaller = exports.fir_example_Array_setCaller;
  const setBangCaller = exports.fir_example_Array_setBangCaller;
  const setBang = exports["fir_ext_Array_set!"];
  const emptyWithCapacity = exports.fir_ext_Array_emptyWithCapacity;
  const push = exports.fir_ext_Array_push;
  const release = exports.resident_array_release;
  equal(typeof replicate, "function", "trusted Array.replicate export");
  equal(typeof setCaller, "function", "trusted Array.set caller export");
  equal(typeof setBangCaller, "function", "trusted Array.set! caller export");
  equal(typeof setBang, "function", "trusted Array.set! export");
  equal(typeof release, "function", "trusted Array release export");

  const unique = replicate(0, immediateNatural(3), immediateNatural(10));
  const frontier = exports.fir_heap_frontier();
  const uniqueResult = setCaller(
    0, unique, immediateNatural(1), immediateNatural(21), 0);
  equal(uniqueResult, unique,
    "rewritten Array.set caller did not reuse an exclusive array");
  equal(exports.fir_heap_frontier(), frontier,
    "rewritten Array.set exclusive caller allocated");
  equal(arrayState(exports.memory, unique).words.join(","),
    [10, 21, 10].map(immediateNatural).join(","),
    "rewritten Array.set exclusive caller elements");

  const shared = replicate(0, immediateNatural(3), immediateNatural(30));
  new DataView(exports.memory.buffer).setUint32(shared + 8, 2, true);
  const sharedResult = setCaller(
    0, shared, immediateNatural(2), immediateNatural(41), 0);
  expect(sharedResult !== shared,
    "rewritten Array.set caller mutated a shared array");
  equal(arrayState(exports.memory, shared).refCount, 1,
    "rewritten Array.set shared fallback did not consume one reference");
  equal(arrayState(exports.memory, shared).words.join(","),
    [30, 30, 30].map(immediateNatural).join(","),
    "rewritten Array.set shared fallback mutated an alias");
  equal(arrayState(exports.memory, sharedResult).words.join(","),
    [30, 30, 41].map(immediateNatural).join(","),
    "rewritten Array.set shared fallback result");

  const setBangUnique = replicate(
    0, immediateNatural(3), immediateNatural(50));
  equal(setBang(0, setBangUnique, immediateNatural(1), immediateNatural(61)),
    setBangUnique, "trusted Array.set! scalar update identity");
  equal(arrayState(exports.memory, setBangUnique).words.join(","),
    [50, 61, 50].map(immediateNatural).join(","),
    "trusted Array.set! scalar update result");

  const scalarDiscarded = allocateOwnedOpaque(exports);
  equal(setBang(0, setBangUnique, immediateNatural(3), scalarDiscarded),
    setBangUnique, "trusted Array.set! scalar out-of-bounds identity");
  equal(heapObjectState(exports.memory, scalarDiscarded).kind, KIND_FREED,
    "trusted Array.set! scalar out-of-bounds replacement release");

  const heapIndex = exports.fir_numeric_allocate_one_limb(5, 2, 1, 1, 0, 0, 1);
  const heapDiscarded = allocateOwnedOpaque(exports);
  equal(setBang(0, setBangUnique, heapIndex, heapDiscarded), setBangUnique,
    "trusted Array.set! heap Nat out-of-bounds identity");
  equal(heapObjectState(exports.memory, heapDiscarded).kind, KIND_FREED,
    "trusted Array.set! heap Nat out-of-bounds replacement release");

  const setBangShared = replicate(
    0, immediateNatural(2), immediateNatural(70));
  new DataView(exports.memory.buffer).setUint32(setBangShared + 8, 2, true);
  const setBangSharedResult = setBang(
    0, setBangShared, immediateNatural(0), immediateNatural(81));
  expect(setBangSharedResult !== setBangShared,
    "trusted Array.set! scalar update reused shared input");
  equal(arrayState(exports.memory, setBangShared).refCount, 1,
    "trusted Array.set! shared input consumption");
  equal(arrayState(exports.memory, setBangShared).words.join(","),
    [70, 70].map(immediateNatural).join(","),
    "trusted Array.set! shared alias");
  equal(arrayState(exports.memory, setBangSharedResult).words.join(","),
    [81, 70].map(immediateNatural).join(","),
    "trusted Array.set! shared copy");

  const inlineUnique = replicate(
    0, immediateNatural(2), immediateNatural(90));
  const inlineFrontier = exports.fir_heap_frontier();
  equal(setBangCaller(
    0, inlineUnique, immediateNatural(1), immediateNatural(91)),
  inlineUnique, "rewritten Array.set! caller exclusive identity");
  equal(exports.fir_heap_frontier(), inlineFrontier,
    "rewritten Array.set! caller exclusive allocation");
  equal(arrayState(exports.memory, inlineUnique).words.join(","),
    [90, 91].map(immediateNatural).join(","),
    "rewritten Array.set! caller exclusive result");

  const inlineDiscarded = allocateOwnedOpaque(exports);
  equal(setBangCaller(0, inlineUnique, immediateNatural(2), inlineDiscarded),
    inlineUnique, "rewritten Array.set! caller out-of-bounds identity");
  equal(heapObjectState(exports.memory, inlineDiscarded).kind, KIND_FREED,
    "rewritten Array.set! caller out-of-bounds replacement release");
  const inlineHeapIndex = exports.fir_numeric_allocate_one_limb(
    5, 2, 1, 1, 0, 0, 1);
  const inlineHeapDiscarded = allocateOwnedOpaque(exports);
  equal(setBangCaller(0, inlineUnique, inlineHeapIndex, inlineHeapDiscarded),
    inlineUnique, "rewritten Array.set! caller heap-index identity");
  equal(heapObjectState(exports.memory, inlineHeapDiscarded).kind, KIND_FREED,
    "rewritten Array.set! caller heap-index replacement release");

  const inlineShared = replicate(
    0, immediateNatural(2), immediateNatural(100));
  new DataView(exports.memory.buffer).setUint32(inlineShared + 8, 2, true);
  const inlineSharedResult = setBangCaller(
    0, inlineShared, immediateNatural(0), immediateNatural(101));
  expect(inlineSharedResult !== inlineShared,
    "rewritten Array.set! caller reused shared input");
  equal(arrayState(exports.memory, inlineShared).refCount, 1,
    "rewritten Array.set! caller shared consumption");
  equal(arrayState(exports.memory, inlineShared).words.join(","),
    [100, 100].map(immediateNatural).join(","),
    "rewritten Array.set! caller changed shared alias");
  equal(arrayState(exports.memory, inlineSharedResult).words.join(","),
    [101, 100].map(immediateNatural).join(","),
    "rewritten Array.set! caller shared result");

  const inlinePersistent = replicate(
    0, immediateNatural(2), immediateNatural(110));
  const persistentView = new DataView(exports.memory.buffer);
  persistentView.setUint32(inlinePersistent + 4, LIVE_PERSISTENT, true);
  persistentView.setUint32(inlinePersistent + 8, 0, true);
  const inlinePersistentResult = setBangCaller(
    0, inlinePersistent, immediateNatural(0), immediateNatural(111));
  expect(inlinePersistentResult !== inlinePersistent,
    "rewritten Array.set! caller reused persistent input");
  equal(arrayState(exports.memory, inlinePersistent).words.join(","),
    [110, 110].map(immediateNatural).join(","),
    "rewritten Array.set! caller changed persistent input");
  equal(arrayState(exports.memory, inlinePersistentResult).words.join(","),
    [111, 110].map(immediateNatural).join(","),
    "rewritten Array.set! caller persistent result");

  let trustedRoomyShared = emptyWithCapacity(0, immediateNatural(1000));
  trustedRoomyShared = push(0, trustedRoomyShared, immediateNatural(5));
  new DataView(exports.memory.buffer).setUint32(trustedRoomyShared + 8, 3, true);
  const trustedRoomySet = setCaller(
    0, trustedRoomyShared, immediateNatural(0), immediateNatural(6), 0);
  equal(arrayState(exports.memory, trustedRoomySet).capacity, 1,
    "trusted Array.set shared copy must size capacity from resulting length");
  const trustedRoomySetBang = setBangCaller(
    0, trustedRoomyShared, immediateNatural(0), immediateNatural(7));
  equal(arrayState(exports.memory, trustedRoomySetBang).capacity, 1,
    "trusted Array.set! shared copy must size capacity from resulting length");
  release(trustedRoomyShared);
  release(trustedRoomySet);
  release(trustedRoomySetBang);

  checkGetBangBounds(exports, "trusted");
  checkSetBangBounds(exports, "trusted");

  release(unique);
  release(shared);
  release(sharedResult);
  release(setBangUnique);
  release(setBangShared);
  release(setBangSharedResult);
  release(inlineUnique);
  release(inlineShared);
  release(inlineSharedResult);
  release(inlinePersistentResult);
  return "PASS zero-import trusted Array.set/Array.set!/Array.get! upstream paths";
}

export async function checkFetchedResidentArrays(url) {
  const response = await fetch(url);
  expect(response.ok, `failed to fetch ${url}: HTTP ${response.status}`);
  return checkResidentArrays(await response.arrayBuffer());
}
