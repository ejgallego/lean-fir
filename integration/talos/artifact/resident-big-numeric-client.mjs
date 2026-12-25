import assert from "../../../scripts/wasm_assert.mjs";

import { concreteArtifactExternalRegistry } from "./concrete-artifact-external-registry.mjs";
import { ConcreteHost } from "./concrete-host.mjs";
import { instantiateModuleArtifact } from "./module-client.mjs";

function exported(instance, name) {
  const value = instance.exports[name];
  assert.equal(typeof value, "function",
    `missing resident arbitrary-precision numeric export ${name}`);
  return value;
}

function expectTrap(action, message) {
  let trapped = false;
  try {
    action();
  } catch (error) {
    trapped = error instanceof WebAssembly.RuntimeError;
  }
  assert.equal(trapped, true, `${message} did not trap`);
}

function synchronize(host) {
  host.synchronizeResidentFrontierBeforeImport();
}

function naturalInput(host, value) {
  synchronize(host);
  const result = host.allocateNatural(BigInt(value)) | 0;
  synchronize(host);
  return result;
}

function integerInput(host, value) {
  synchronize(host);
  const result = host.allocateInteger(BigInt(value)) | 0;
  synchronize(host);
  return result;
}

function naturalValue(host, physical) {
  synchronize(host);
  const word = physical >>> 0;
  if (host.classify(word) === "immediate") return host.decodeImmediate(word);
  const header = host.readHeader(word);
  return host.readNatural(word, header);
}

function integerValue(host, physical) {
  synchronize(host);
  const word = physical >>> 0;
  if (host.classify(word) === "immediate") {
    return BigInt.asIntN(31, host.decodeImmediate(word));
  }
  const header = host.readHeader(word);
  return host.readInteger(word, header);
}

function checkNaturalAddition(host, natAdd, {
  left,
  right,
  leftClass,
  rightClass,
  resultClass,
}) {
  const leftInput = naturalInput(host, left);
  const rightInput = naturalInput(host, right);
  assert.equal(host.classify(leftInput), leftClass,
    `unexpected concrete class for Nat.add left operand ${left}`);
  assert.equal(host.classify(rightInput), rightClass,
    `unexpected concrete class for Nat.add right operand ${right}`);
  const result = natAdd(leftInput, rightInput);
  assert.equal(host.classify(result), resultClass,
    `unexpected concrete class for Nat.add result ${left} + ${right}`);
  assert.equal(naturalValue(host, result), left + right);
}

function checkIntegerNegation(host, intNeg, frontier) {
  const maxImmediate = 0x3fffffffn;
  const minImmediate = -0x40000000n;
  for (const value of [
    0n, 1n, -1n, 52n, -52n,
    maxImmediate - 1n, -(maxImmediate - 1n),
    maxImmediate, -maxImmediate, 0x40000000n, minImmediate,
    0x40000001n, -0x40000001n,
    0x7fffffffn, -0x7fffffffn, 0x80000000n, -0x80000000n,
    0x80000001n, -0x80000001n,
    (1n << 130n) + 7n, -((1n << 130n) + 7n),
  ]) {
    const operand = integerInput(host, value);
    const operandHeader = host.classify(operand) === "heap"
      ? host.readHeader(operand) : null;
    const before = frontier() >>> 0;
    const result = intNeg(operand);
    const after = frontier() >>> 0;
    const expected = -value;
    assert.equal(integerValue(host, result), expected, `Int.neg(${value})`);
    const immediate = expected >= minImmediate && expected <= maxImmediate;
    assert.equal(host.classify(result), immediate ? "immediate" : "heap",
      `Int.neg(${value}) concrete class`);
    if (immediate) {
      assert.equal(after, before, `Int.neg(${value}) allocated for an immediate result`);
    } else {
      const header = host.readHeader(result);
      assert.equal(header.kind, 6, `Int.neg(${value}) integer kind`);
      assert.equal(header.aux0, 1, `Int.neg(${value}) integer marker`);
      assert.equal(header.persistent, false, `Int.neg(${value}) ownership`);
      assert.equal(header.rc, 1, `Int.neg(${value}) reference count`);
    }
    if (operandHeader !== null) {
      assert.deepStrictEqual(host.readHeader(operand), operandHeader,
        `Int.neg(${value}) mutated its operand`);
      assert.equal(integerValue(host, operand), value,
        `Int.neg(${value}) changed its operand value`);
    }
  }

  // The words of `lean_int64_to_int` on a 32-bit target.
  for (const [word, negated] of [
    [0xffffffff, 3], [3, 0xffffffff], [1, 1], [0x7fffffff, 0x80000003],
  ]) {
    assert.equal(intNeg(word | 0) >>> 0, negated,
      `Int.neg word ${word.toString(16)}`);
  }

  const sharedHeap = integerInput(host, (1n << 130n) + 7n);
  host.writeHeader(sharedHeap, { ...host.readHeader(sharedHeap), rc: 2 });
  const sharedHeader = host.readHeader(sharedHeap);
  for (let index = 0; index < 2; index += 1) {
    assert.equal(integerValue(host, intNeg(sharedHeap)), -((1n << 130n) + 7n));
  }
  assert.deepStrictEqual(host.readHeader(sharedHeap), sharedHeader,
    "Int.neg changed a shared heap operand");
  expectTrap(() => intNeg(0), "Int.neg malformed heap operand");
}

/**
 * FIR-BUG-wasm-none-bits32-number-representation. Every result must have the
 * one representation that `lean.h` gives it on a 32-bit target: an immediate
 * inside the range, a counted object with reference count one outside it.
 */
function checkBits32Boundaries(host, operations) {
  const { intOfNat, intNegSucc, intNeg, intNatAbs, intAdd, intSub,
    intDecEq, intDecLt, intDecLe, natAdd, natSub } = operations;
  const canonical = (word, expected, kind, minimum, maximum, label) => {
    synchronize(host);
    const immediate = expected >= minimum && expected <= maximum;
    assert.equal(host.classify(word >>> 0), immediate ? "immediate" : "heap",
      `${label} representation`);
    if (immediate) {
      assert.equal(word >>> 0, Number(BigInt.asUintN(32, 2n * expected + 1n)),
        `${label} word`);
      return;
    }
    const header = host.readHeader(word >>> 0);
    assert.deepStrictEqual(
      [header.kind, header.persistent, header.rc, header.aux0, header.aux2],
      kind === "natural" ? [5, false, 1, 2, 0] : [6, false, 1, 1, expected < 0n ? 1 : 0],
      `${label} header`);
  };
  const integer = (word, expected, label) => {
    canonical(word, expected, "integer", -0x40000000n, 0x3fffffffn, label);
    assert.equal(integerValue(host, word), expected, label);
  };
  const natural = (word, expected, label) => {
    canonical(word, expected, "natural", 0n, 0x7fffffffn, label);
    assert.equal(naturalValue(host, word), expected, label);
  };

  const edges = [0n, 1n, 2n, 5n];
  for (const power of [30n, 31n, 32n, 63n, 64n]) {
    edges.push((1n << power) - 1n, 1n << power, (1n << power) + 1n);
  }
  const signed = [...edges, ...edges.filter((value) => value !== 0n).map((value) => -value)];
  for (const value of edges) {
    integer(intOfNat(naturalInput(host, value)), value, `Int.ofNat(${value})`);
    integer(intNegSucc(naturalInput(host, value)), -value - 1n, `Int.negSucc(${value})`);
    for (const other of edges) {
      natural(natAdd(naturalInput(host, value), naturalInput(host, other)),
        value + other, `Nat.add(${value}, ${other})`);
      natural(natSub(naturalInput(host, value), naturalInput(host, other)),
        value > other ? value - other : 0n, `Nat.sub(${value}, ${other})`);
    }
  }
  for (const value of signed) {
    integer(intNeg(integerInput(host, value)), -value, `Int.neg(${value})`);
    natural(intNatAbs(integerInput(host, value)), value < 0n ? -value : value,
      `Int.natAbs(${value})`);
    for (const other of signed) {
      const left = integerInput(host, value);
      const right = integerInput(host, other);
      integer(intAdd(left, right), value + other, `Int.add(${value}, ${other})`);
      integer(intSub(left, right), value - other, `Int.sub(${value}, ${other})`);
      assert.equal(intDecEq(left, right), value === other ? 1 : 0,
        `Int.decEq(${value}, ${other})`);
      assert.equal(intDecLt(left, right), value < other ? 1 : 0,
        `Int.decLt(${value}, ${other})`);
      assert.equal(intDecLe(left, right), value <= other ? 1 : 0,
        `Int.decLe(${value}, ${other})`);
    }
  }

  // An object that holds an immediate value is not canonical.
  const setLow = (word, low) => {
    host.writeU64((word >>> 0) + 32, low);
    return word;
  };
  for (const low of [0n, 5n, 0x3fffffffn]) {
    expectTrap(() => intNatAbs(setLow(integerInput(host, 0x40000000n), low)),
      `Integer object holding ${low}`);
  }
  expectTrap(() => intNatAbs(setLow(integerInput(host, -0x40000001n), 0x40000000n)),
    "Integer object holding -2^30");
  expectTrap(() => natAdd(setLow(naturalInput(host, 0x80000000n), 0x7fffffffn),
    naturalInput(host, 0n)), "Natural object holding an immediate value");
  const oldNatural = naturalInput(host, 0x80000000n) >>> 0;
  host.writeHeader(oldNatural,
    { ...host.readHeader(oldNatural), persistent: true, rc: 0, aux0: 1 });
  expectTrap(() => natAdd(oldNatural | 0, naturalInput(host, 0n)),
    "Natural object with the retired promoted marker");
}

function checkStackSafeWalkers(host, {
  intOfNat,
  natAdd,
  natDecEq,
  natSub,
}) {
  const limbCount = 8192n;
  const highBit = 1n << (64n * limbCount);
  const allLowerLimbs = highBit - 1n;

  assert.equal(natDecEq(
    naturalInput(host, highBit + 9n),
    naturalInput(host, highBit + 9n),
  ), 1);
  assert.equal(naturalValue(host, natAdd(
    naturalInput(host, allLowerLimbs),
    naturalInput(host, 1n),
  )), highBit);
  assert.equal(naturalValue(host, natSub(
    naturalInput(host, highBit),
    naturalInput(host, 1n),
  )), allLowerLimbs);
  assert.equal(integerValue(host, intOfNat(
    naturalInput(host, highBit),
  )), highBit);
}

export async function checkResidentBigNumeric({ bytes, manifest }) {
  const host = new ConcreteHost(
    manifest.imports,
    undefined,
    concreteArtifactExternalRegistry,
    manifest.closureDispatch,
    manifest.closureDescriptors,
  );
  const { instance } = await instantiateModuleArtifact({ bytes, manifest, host });
  const module = new WebAssembly.Module(bytes);
  assert.equal(WebAssembly.Module.imports(module).length, manifest.imports.length,
    "arbitrary-precision numeric Wasm and manifest import counts must agree");
  assert.ok([0, 1, 13].includes(manifest.imports.length),
    "arbitrary-precision numeric fixture must be standalone or a linked prettyM checkpoint");

  const intOfNat = exported(instance, "fir_big_ext_Int_ofNat");
  const intNegSucc = exported(instance, "fir_big_ext_Int_negSucc");
  const intNeg = exported(instance, "fir_big_ext_Int_neg");
  const intDecEq = exported(instance, "fir_big_ext_Int_decEq");
  const intDecLt = exported(instance, "fir_big_ext_Int_decLt");
  const intDecLe = exported(instance, "fir_big_ext_Int_decLe");
  const intNatAbs = exported(instance, "fir_big_ext_Int_natAbs");
  const intSub = exported(instance, "fir_big_ext_Int_sub");
  const intAdd = exported(instance, "fir_big_ext_Int_add");
  const natAdd = exported(instance, "fir_big_ext_Nat_add");
  const natDecEq = exported(instance, "fir_big_ext_Nat_decEq");
  const natSub = exported(instance, "fir_big_ext_Nat_sub");
  const natDecLt = exported(instance, "fir_big_ext_Nat_decLt");
  const natDecLe = exported(instance, "fir_big_ext_Nat_decLe");
  const frontier = exported(instance, "fir_heap_frontier");

  const n256 = 1n << 256n;
  const n384 = 1n << 384n;
  const a = n256 + (1n << 129n) + 0x123456789abcdefn;
  const b = (1n << 192n) + (1n << 64n) + 0xfedcba987654321n;

  for (const value of [0n, 1n, 52n, (1n << 130n) + 7n]) {
    assert.equal(integerValue(host, intNegSucc(naturalInput(host, value))),
      -(value + 1n), `Int.negSucc(${value})`);
  }
  checkIntegerNegation(host, intNeg, frontier);
  checkBits32Boundaries(host, { intOfNat, intNegSucc, intNeg, intNatAbs,
    intAdd, intSub, intDecEq, intDecLt, intDecLe, natAdd, natSub });
  for (const [left, right] of [
    [0n, 0n],
    [-1n, 0n],
    [1n, -1n],
    [1n, 0n],
    [-((1n << 130n) + 7n), -(1n << 129n)],
    [-(1n << 129n), -((1n << 130n) + 7n)],
    [(1n << 129n), (1n << 130n) + 7n],
    [(1n << 130n) + 7n, (1n << 130n) + 7n],
  ]) {
    assert.equal(intDecLe(integerInput(host, left), integerInput(host, right)),
      left <= right ? 1 : 0, `Int.decLe(${left}, ${right})`);
  }

  const maxImmediate = 2147483647n;
  const immediateAddFrontier = frontier() >>> 0;
  checkNaturalAddition(host, natAdd, {
    left: maxImmediate - 2n,
    right: 1n,
    leftClass: "immediate",
    rightClass: "immediate",
    resultClass: "immediate",
  });
  checkNaturalAddition(host, natAdd, {
    left: maxImmediate - 1n,
    right: 1n,
    leftClass: "immediate",
    rightClass: "immediate",
    resultClass: "immediate",
  });
  assert.equal(frontier() >>> 0, immediateAddFrontier,
    "Nat.add immediate results allocated in the resident heap");
  checkNaturalAddition(host, natAdd, {
    left: maxImmediate,
    right: 1n,
    leftClass: "immediate",
    rightClass: "immediate",
    resultClass: "heap",
  });
  checkNaturalAddition(host, natAdd, {
    left: maxImmediate,
    right: maxImmediate,
    leftClass: "immediate",
    rightClass: "immediate",
    resultClass: "heap",
  });
  checkNaturalAddition(host, natAdd, {
    left: maxImmediate + 1n,
    right: 1n,
    leftClass: "heap",
    rightClass: "immediate",
    resultClass: "heap",
  });
  checkNaturalAddition(host, natAdd, {
    left: maxImmediate + 1n,
    right: maxImmediate + 2n,
    leftClass: "heap",
    rightClass: "heap",
    resultClass: "heap",
  });
  expectTrap(() => natAdd(0, naturalInput(host, 1n)),
    "Nat.add malformed heap left operand");
  expectTrap(() => natAdd(naturalInput(host, 1n), 0),
    "Nat.add malformed heap right operand");

  for (const [left, right] of [
    [0n, 0n],
    [0n, 1n],
    [52n, 17n],
    [maxImmediate - 1n, maxImmediate],
    [maxImmediate, maxImmediate],
  ]) {
    const leftInput = naturalInput(host, left);
    const rightInput = naturalInput(host, right);
    assert.equal(host.classify(leftInput), "immediate");
    assert.equal(host.classify(rightInput), "immediate");
    assert.equal(natDecEq(leftInput, rightInput), left === right ? 1 : 0,
      `Nat.decEq immediate pair ${left}, ${right}`);
    assert.equal(natDecLt(leftInput, rightInput), left < right ? 1 : 0,
      `Nat.decLt immediate pair ${left}, ${right}`);
    assert.equal(natDecLe(leftInput, rightInput), left <= right ? 1 : 0,
      `Nat.decLe immediate pair ${left}, ${right}`);
  }

  const immediateSubFrontier = frontier() >>> 0;
  for (const [left, right, expected] of [
    [0n, 0n, 0n],
    [0n, 1n, 0n],
    [1n, 0n, 1n],
    [52n, 17n, 35n],
    [maxImmediate - 1n, maxImmediate, 0n],
    [maxImmediate, maxImmediate - 1n, 1n],
    [maxImmediate, 0n, maxImmediate],
  ]) {
    const leftInput = naturalInput(host, left);
    const rightInput = naturalInput(host, right);
    const result = natSub(leftInput, rightInput);
    assert.equal(host.classify(result), "immediate",
      `Nat.sub immediate result was promoted: ${left} - ${right}`);
    assert.equal(naturalValue(host, result), expected,
      `Nat.sub immediate mismatch: ${left} - ${right}`);
  }
  assert.equal(frontier() >>> 0, immediateSubFrontier,
    "Nat.sub immediate pairs allocated in the resident heap");
  expectTrap(() => natSub(0, naturalInput(host, 1n)),
    "Nat.sub malformed heap left operand");
  expectTrap(() => natSub(naturalInput(host, 1n), 0),
    "Nat.sub malformed heap right operand");

  assert.equal(naturalValue(host,
    natAdd(naturalInput(host, a), naturalInput(host, b))), a + b);
  assert.equal(naturalValue(host,
    natAdd(naturalInput(host, n256 - 1n), naturalInput(host, 1n))), n256);
  assert.equal(naturalValue(host,
    natSub(naturalInput(host, a + b), naturalInput(host, b))), a);
  assert.equal(naturalValue(host,
    natSub(naturalInput(host, 1n << 128n),
      naturalInput(host, (1n << 128n) - 5n))), 5n);
  assert.equal(naturalValue(host,
    natSub(naturalInput(host, b), naturalInput(host, a))), 0n);
  assert.equal(natDecEq(naturalInput(host, n384 + 9n),
    naturalInput(host, n384 + 9n)), 1);
  assert.equal(natDecLt(naturalInput(host, n384 - 1n),
    naturalInput(host, n384)), 1);
  assert.equal(natDecLe(naturalInput(host, n384),
    naturalInput(host, n384)), 1);

  const persistentNatural = naturalInput(host, n384);
  host.markPersistentWord(persistentNatural);
  assert.equal(host.readHeader(persistentNatural).persistent, true);
  assert.equal(natDecLt(naturalInput(host, n384 - 1n), persistentNatural), 1,
    "Nat.decLt rejected a persistent arbitrary-limb Natural");

  assert.equal(integerValue(host, intOfNat(naturalInput(host, a))), a);
  assert.equal(naturalValue(host, intNatAbs(integerInput(host, -a))), a);
  assert.equal(integerValue(host,
    intAdd(integerInput(host, a), integerInput(host, b))), a + b);
  assert.equal(integerValue(host,
    intAdd(integerInput(host, -a), integerInput(host, -b))), -(a + b));
  assert.equal(integerValue(host,
    intAdd(integerInput(host, -a), integerInput(host, a))), 0n);
  assert.equal(integerValue(host,
    intSub(integerInput(host, a), integerInput(host, a - 7n))), 7n);
  assert.equal(integerValue(host,
    intSub(integerInput(host, -a), integerInput(host, b))), -(a + b));
  assert.equal(intDecLt(integerInput(host, -(n384 + 1n)),
    integerInput(host, -n384)), 1);
  assert.equal(intDecLt(integerInput(host, n384),
    integerInput(host, -n384)), 0);

  const persistentInteger = integerInput(host, -n384);
  host.markPersistentWord(persistentInteger);
  assert.equal(host.readHeader(persistentInteger).persistent, true);
  assert.equal(intDecLt(persistentInteger, integerInput(host, n384)), 1,
    "Int.decLt rejected a persistent arbitrary-limb Integer");

  if (manifest.walkerControl !== undefined) {
    assert.equal(manifest.walkerControl, "structured-loop",
      "arbitrary-precision numeric walker control changed");
    checkStackSafeWalkers(host, {
      intOfNat,
      natAdd,
      natDecEq,
      natSub,
    });
  }

  const allocate = exported(instance, "fir_big_numeric_allocate");
  const rewind = exported(instance, "fir_heap_rewind");
  const checkpoint = frontier() >>> 0;
  expectTrap(() => allocate(5, 2, 0, 536870908),
    "first overflowing BigNumeric allocation");
  assert.equal(frontier() >>> 0, 0xffffffff,
    "oversized BigNumeric allocation must mark exhaustion");
  rewind(checkpoint);
  assert.equal(frontier() >>> 0, checkpoint,
    "BigNumeric exhaustion prevented rewind");

  return "PASS stack-safe Wasm-resident arbitrary-precision Nat/Int prettyM operations";
}

export async function checkFetchedResidentBigNumeric(artifactUrl) {
  const [moduleResponse, descriptorResponse] = await Promise.all([
    fetch(artifactUrl),
    fetch(`${artifactUrl}.json`),
  ]);
  assert.ok(moduleResponse.ok,
    `failed to fetch resident big-numeric module: HTTP ${moduleResponse.status}`);
  assert.ok(descriptorResponse.ok,
    `failed to fetch resident big-numeric descriptor: HTTP ${descriptorResponse.status}`);
  return checkResidentBigNumeric({
    bytes: await moduleResponse.arrayBuffer(),
    manifest: await descriptorResponse.json(),
  });
}
