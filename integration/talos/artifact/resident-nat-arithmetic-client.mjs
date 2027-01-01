import assert from "../../../scripts/wasm_assert.mjs";

import { concreteArtifactExternalRegistry } from "./concrete-artifact-external-registry.mjs";
import { ConcreteHost } from "./concrete-host.mjs";
import { instantiateModuleArtifact } from "./module-client.mjs";

function exported(instance, name) {
  const value = instance.exports[name];
  assert.equal(typeof value, "function",
    `missing resident Nat arithmetic export ${name}`);
  return value;
}

function expectTrap(action, label) {
  let trapped = false;
  try {
    action();
  } catch (error) {
    trapped = error instanceof WebAssembly.RuntimeError;
  }
  assert.equal(trapped, true, `${label} did not trap`);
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

function naturalValue(host, physical) {
  synchronize(host);
  const word = physical >>> 0;
  if (host.classify(word) === "immediate") return host.decodeImmediate(word);
  const header = host.readHeader(word);
  return host.readNatural(word, header);
}

export async function checkResidentNatArithmetic({ bytes, manifest }) {
  const host = new ConcreteHost(
    manifest.imports,
    undefined,
    concreteArtifactExternalRegistry,
    manifest.closureDispatch,
    manifest.closureDescriptors,
  );
  const { instance } = await instantiateModuleArtifact({ bytes, manifest, host });
  const module = new WebAssembly.Module(bytes);
  assert.equal(WebAssembly.Module.imports(module).length, 0,
    "resident Nat arithmetic artifact must have zero imports");
  assert.equal(manifest.imports.length, 0,
    "resident Nat arithmetic manifest must declare zero imports");

  const mul = exported(instance, "fir_ext_Nat_mul");
  const pow = exported(instance, "fir_ext_Nat_pow");
  const land = exported(instance, "fir_ext_Nat_land");
  const lor = exported(instance, "fir_ext_Nat_lor");
  const div = exported(instance, "fir_ext_Nat_div");
  const mod = exported(instance, "fir_ext_Nat_mod");
  const frontier = exported(instance, "fir_heap_frontier");
  const shiftLeft = exported(instance, "fir_ext_Nat_shiftLeft");
  const shiftRight = exported(instance, "fir_ext_Nat_shiftRight");
  const shiftRightCaller = exported(instance,
    "fir_example_Nat_shiftRightCaller");
  const addCaller = exported(instance, "fir_example_Nat_addCaller");
  const subCaller = exported(instance, "fir_example_Nat_subCaller");
  const decLtCaller = exported(instance, "fir_example_Nat_decLtCaller");
  const landCaller = exported(instance, "fir_example_Nat_landCaller");
  const modCaller = exported(instance, "fir_example_Nat_modCaller");
  const mulCaller = exported(instance, "fir_example_Nat_mulCaller");
  const log2 = exported(instance, "fir_ext_Nat_log2");
  const apply = (operation, left, right) => naturalValue(host,
    operation(naturalInput(host, left), naturalInput(host, right)));
  const applyUnary = (operation, value) => naturalValue(host,
    operation(naturalInput(host, value)));

  // A retained result plus one released reference tests both successful
  // immediate refinement and the zero/overwritten-divisor negative controls.
  for (const [literal, overwrite] of [[0n, false], [2n, false],
    [0x7fffffffn, false], [2n, true]]) {
    const operation = exported(instance,
      `fir_example_Nat_modLiteral_${literal}_${overwrite}`);
    for (const n of [0n, 1n, 2n, 0x7fffffffn, 0x80000000n,
      (1n << 64n) + 3n, (1n << 130n) + 17n]) {
      for (const dynamic of overwrite ? [0n, 2n, 1n << 64n] : [0n]) {
        const input = naturalInput(host, n);
        const result = operation(input, naturalInput(host, dynamic));
        const divisor = overwrite ? dynamic : literal;
        const expected = divisor === 0n ? n : n % divisor;
        assert.equal(naturalValue(host, result), expected,
          `literal remainder ${n} % ${divisor}`);
        assert.equal(host.classify(result),
          expected <= 0x7fffffffn ? "immediate" : "heap");
        if (host.classify(result) === "heap") {
          const header = host.readHeader(result);
          assert.equal(header.rc,
            header.persistent ? 0 : 1,
            "unknown/zero divisor release must preserve exact ownership");
          if (host.classify(input) === "heap") {
            assert.notEqual(result >>> 0, input >>> 0,
              "remainder must return a fresh object instead of aliasing borrowed input");
            assert.equal(host.readHeader(input).rc, 1,
              "borrowed dividend refcount must remain unchanged");
          }
        }
      }
    }
    expectTrap(() => operation(0, 1), "literal remainder erased input");
    expectTrap(() => operation(1025 + 1, 1), "literal remainder misaligned input");
  }

  const immediateCallerFrontier = frontier() >>> 0;
  for (const [left, right] of [
    [0n, 0n],
    [1n, 2n],
    [0x3fff_ffffn, 0x4000_0000n],
  ]) {
    const leftInput = naturalInput(host, left);
    const rightInput = naturalInput(host, right);
    const result = addCaller(leftInput, rightInput);
    assert.equal(host.classify(result), "immediate",
      `rewritten Nat.add caller promoted ${left} + ${right}`);
    assert.equal(naturalValue(host, result), left + right,
      `rewritten Nat.add caller mismatch: ${left} + ${right}`);
  }
  assert.equal(frontier() >>> 0, immediateCallerFrontier,
    "rewritten Nat.add immediate callers allocated");
  const promotedAdd = addCaller(naturalInput(host, 0x7fff_ffffn),
    naturalInput(host, 1n));
  assert.notEqual(host.classify(promotedAdd), "immediate",
    "rewritten Nat.add overflow did not retain the heap fallback");
  assert.equal(naturalValue(host, promotedAdd), 0x8000_0000n,
    "rewritten Nat.add overflow fallback mismatch");

  const arithmeticCallerFrontier = frontier() >>> 0;
  for (const [left, right] of [
    [0n, 0n],
    [0n, 1n],
    [52n, 17n],
    [0x7fff_ffffn, 0x7fff_fffen],
  ]) {
    const leftInput = naturalInput(host, left);
    const rightInput = naturalInput(host, right);
    assert.equal(naturalValue(host, subCaller(leftInput, rightInput)),
      left < right ? 0n : left - right,
      `rewritten Nat.sub caller mismatch: ${left} - ${right}`);
    assert.equal(decLtCaller(leftInput, rightInput), left < right ? 1 : 0,
      `rewritten Nat.decLt caller mismatch: ${left} < ${right}`);
  }
  for (const [left, right] of [
    [0n, 0x7fff_ffffn],
    [1n, 0x7fff_ffffn],
    [46340n, 46340n],
  ]) {
    const result = mulCaller(naturalInput(host, left), naturalInput(host, right));
    assert.equal(host.classify(result), "immediate",
      `rewritten Nat.mul caller promoted ${left} * ${right}`);
    assert.equal(naturalValue(host, result), left * right,
      `rewritten Nat.mul caller mismatch: ${left} * ${right}`);
  }
  assert.equal(frontier() >>> 0, arithmeticCallerFrontier,
    "rewritten Nat.sub/decLt/mul immediate callers allocated");
  assert.equal(apply(subCaller, (1n << 130n) + 9n, 1n << 129n),
    (1n << 130n) - (1n << 129n) + 9n,
    "rewritten Nat.sub heap fallback mismatch");
  assert.equal(decLtCaller(naturalInput(host, 1n << 129n),
    naturalInput(host, 1n << 130n)), 1,
  "rewritten Nat.decLt heap fallback mismatch");
  const promotedMul = mulCaller(naturalInput(host, 46341n),
    naturalInput(host, 46341n));
  assert.notEqual(host.classify(promotedMul), "immediate",
    "rewritten Nat.mul overflow did not retain the heap fallback");
  assert.equal(naturalValue(host, promotedMul), 46341n * 46341n,
    "rewritten Nat.mul overflow fallback mismatch");

  const bitCallerFrontier = frontier() >>> 0;
  for (const [left, right] of [
    [0n, 0n],
    [0x7fff_ffffn, 0x5555_5555n],
    [0x7654_3210n, 0x00ff_00ffn],
  ]) {
    const leftInput = naturalInput(host, left);
    const rightInput = naturalInput(host, right);
    assert.equal(naturalValue(host, landCaller(leftInput, rightInput)),
      left & right, `rewritten Nat.land caller mismatch: ${left} & ${right}`);
  }
  for (const [left, right] of [
    [0n, 0n],
    [17n, 0n],
    [17n, 5n],
    [0x7fff_ffffn, 65521n],
  ]) {
    const leftInput = naturalInput(host, left);
    const rightInput = naturalInput(host, right);
    assert.equal(naturalValue(host, modCaller(leftInput, rightInput)),
      right === 0n ? left : left % right,
      `rewritten Nat.mod caller mismatch: ${left} % ${right}`);
  }
  assert.equal(frontier() >>> 0, bitCallerFrontier,
    "rewritten Nat.land/mod immediate callers allocated");
  const heapLandLeft = (1n << 130n) + 0x1234_5678n;
  const heapLandRight = (1n << 129n) + 0xffffn;
  assert.equal(apply(landCaller, heapLandLeft, heapLandRight),
    heapLandLeft & heapLandRight,
    "rewritten Nat.land heap fallback mismatch");
  const taggedLandRight = 0x0123_4567n;
  const mixedLandResult = landCaller(naturalInput(host, heapLandLeft),
    naturalInput(host, taggedLandRight));
  assert.equal(host.classify(mixedLandResult), "immediate",
    "rewritten Nat.land heap/tagged fallback did not canonicalize its result");
  assert.equal(naturalValue(host, mixedLandResult),
    heapLandLeft & taggedLandRight,
    "rewritten Nat.land heap/tagged fallback mismatch");
  const heapModLeft = (1n << 193n) + 12345n;
  const heapModRight = (1n << 65n) + 17n;
  assert.equal(apply(modCaller, heapModLeft, heapModRight),
    heapModLeft % heapModRight,
    "rewritten Nat.mod heap fallback mismatch");

  assert.equal(apply(mul, 0n, 0n), 0n);
  const immediateMulFrontier = frontier() >>> 0;
  for (const [left, right] of [
    [0n, 0x7fff_ffffn],
    [1n, 0x7fff_ffffn],
    [0x3fff_ffffn, 2n],
  ]) {
    const leftInput = naturalInput(host, left);
    const rightInput = naturalInput(host, right);
    assert.equal(host.classify(leftInput), "immediate");
    assert.equal(host.classify(rightInput), "immediate");
    const result = mul(leftInput, rightInput);
    assert.equal(host.classify(result), "immediate",
      `Nat.mul immediate result was promoted: ${left} * ${right}`);
    assert.equal(naturalValue(host, result), left * right,
      `Nat.mul immediate mismatch: ${left} * ${right}`);
  }
  assert.equal(frontier() >>> 0, immediateMulFrontier,
    "Nat.mul immediate products allocated in the resident heap");
  for (const [left, right] of [
    [0x7fff_ffffn, 2n],
    [0x7fff_ffffn, 0x7fff_ffffn],
  ]) {
    const result = mul(naturalInput(host, left), naturalInput(host, right));
    assert.notEqual(host.classify(result), "immediate",
      `Nat.mul promoted result stayed immediate: ${left} * ${right}`);
    assert.equal(naturalValue(host, result), left * right,
      `Nat.mul promoted mismatch: ${left} * ${right}`);
  }
  assert.equal(apply(mul, 0xffff_ffffn, 0xffff_ffffn),
    0xffff_fffe_0000_0001n);
  const mulLeft = (1n << 257n) + (1n << 129n) + 3n;
  const mulRight = (1n << 193n) + (1n << 65n) + 5n;
  assert.equal(apply(mul, mulLeft, mulRight), mulLeft * mulRight);
  expectTrap(() => mul(0, naturalInput(host, 1n)),
    "Nat.mul malformed heap left operand");
  expectTrap(() => mul(naturalInput(host, 1n), 0),
    "Nat.mul malformed heap right operand");

  assert.equal(apply(pow, 0n, 0n), 1n);
  assert.equal(apply(pow, 3n, 0n), 1n);
  assert.equal(apply(pow, 3n, 80n), 3n ** 80n);
  const powBase = (1n << 64n) + 3n;
  assert.equal(apply(pow, powBase, 5n), powBase ** 5n);

  const maskLeft = (1n << 385n) - 1n;
  const maskRight = (1n << 384n) | (1n << 192n) | 0x1234_5678n;
  assert.equal(apply(land, maskLeft, maskRight), maskLeft & maskRight);
  assert.equal(apply(land, 1n << 256n, (1n << 256n) - 1n), 0n);
  for (const [left, right] of [
    [0n, 0n],
    [1n, 1n << 384n],
    [(1n << 385n) - 1n, (1n << 192n) | 0x1234_5678n],
    [(1n << 129n) + 3n, (1n << 521n) + (1n << 65n)],
  ]) {
    assert.equal(apply(lor, left, right), left | right,
      `Nat.lor(${left}, ${right})`);
  }

  assert.equal(apply(div, 5n, 0n), 0n);
  assert.equal(apply(div, 0n, 5n), 0n);
  assert.equal(apply(div, 17n, 5n), 3n);
  assert.equal(apply(div, (1n << 63n) + 123n, (1n << 32n) + 7n),
    ((1n << 63n) + 123n) / ((1n << 32n) + 7n));
  const dividend = (1n << 521n) + (1n << 317n) + (1n << 129n) + 99n;
  const divisor = (1n << 257n) + (1n << 64n) + 11n;
  assert.equal(apply(div, dividend, divisor), dividend / divisor);
  assert.equal(apply(div, divisor - 1n, divisor), 0n);

  assert.equal(apply(mod, 5n, 0n), 5n);
  assert.equal(apply(mod, 0n, 5n), 0n);
  assert.equal(apply(mod, 17n, 5n), 2n);
  const immediateFrontier = frontier() >>> 0;
  for (const [left, right] of [
    [0n, 0n],
    [0n, 1n],
    [17n, 5n],
    [0x7fff_ffffn, 2n],
    [0x7fff_ffffn, 0x7fff_fffen],
  ]) {
    const result = mod(naturalInput(host, left), naturalInput(host, right));
    assert.equal(host.classify(result), "immediate",
      `Nat.mod immediate pair returned a non-immediate: ${left} % ${right}`);
    assert.equal(naturalValue(host, result), right === 0n ? left : left % right,
      `Nat.mod immediate pair mismatch: ${left} % ${right}`);
  }
  assert.equal(frontier() >>> 0, immediateFrontier,
    "Nat.mod immediate pairs allocated in the resident heap");
  expectTrap(() => mod(0, naturalInput(host, 1n)),
    "Nat.mod malformed heap left operand");
  expectTrap(() => mod(naturalInput(host, 1n), 0),
    "Nat.mod malformed heap right operand");
  assert.equal(apply(mod, (1n << 63n) + 123n, (1n << 32n) + 7n),
    ((1n << 63n) + 123n) % ((1n << 32n) + 7n));
  assert.equal(apply(mod, dividend, divisor), dividend % divisor);
  assert.equal(apply(mod, divisor - 1n, divisor), divisor - 1n);

  // Keep division in the differential: both wrappers previously confused a
  // zero low limb with a zero divisor (FIR-BUG-wasm-none-nat-divisor-zero-low-limb).
  const decrement = exported(instance, "fir_dec_once");
  const release = word => decrement(word, 1); // Checked tagged/object boundary.
  const increment = exported(instance, "fir_inc_once");
  function canonicalResult(word, expected) {
    assert.equal(naturalValue(host, word), expected);
    if (expected <= 0x7fff_ffffn) {
      assert.equal(host.classify(word), "immediate", "noncanonical small result");
    } else {
      const header = host.readHeader(word);
      const limbs = Math.ceil(expected.toString(2).length / 64);
      assert.equal(header.kind, 5);
      assert.equal(header.aux1, limbs);
      assert.equal(header.bytes, 32 + 8 * limbs, "noncanonical natural extent");
      assert.equal(header.aux0, 2);
      assert.equal(header.persistent, false);
      assert.equal(header.aux2, 0);
      assert.equal(header.aux3, 0);
    }
  }
  function divModCase(n, d, alias = false) {
    const a = naturalInput(host, n), b = alias ? a : naturalInput(host, d);
    // Explicitly exercise borrowed shared values, including a == b.
    increment(a); increment(b);
    const snapshot = word => host.classify(word) === "immediate" ? null : host.readHeader(word);
    const ah = snapshot(a), bh = snapshot(b);
    for (const [operation, expected] of [[div, d === 0n ? 0n : n / d],
      [mod, d === 0n ? n : n % d], [modCaller, d === 0n ? n : n % d]]) {
      const before = frontier() >>> 0;
      const result = operation(a, b);
      const growth = (frontier() >>> 0) - before;
      canonicalResult(result, expected);
      if (d < (1n << 64n) || n.toString(2).length - d.toString(2).length < 32) {
        const bytes = expected <= 0x7fff_ffffn ? 0 : host.readHeader(result).bytes;
        assert.ok(growth === 0 || growth === bytes,
          `div/mod grew by ${growth} bytes for a ${bytes}-byte result`);
      }
      release(result);
      synchronize(host);
      assert.equal(naturalValue(host, a), n, "div/mod changed borrowed dividend");
      assert.equal(naturalValue(host, b), d, "div/mod changed borrowed divisor");
      assert.deepStrictEqual(snapshot(a), ah, "div/mod consumed borrowed dividend");
      assert.deepStrictEqual(snapshot(b), bh, "div/mod consumed borrowed divisor");
    }
    release(a); release(b); // Shared references introduced above.
    release(a);
    if (!alias) release(b);
  }
  for (const bit of [31n, 32n, 63n, 64n, 65n, 127n, 128n, 129n, 193n, 257n]) {
    const boundary = 1n << bit;
    for (const d of [0n, 1n, boundary - 1n, boundary, boundary + 1n]) {
      divModCase(2n * boundary + 3n, d);
    }
    divModCase(boundary - 1n, boundary);
    divModCase(boundary, boundary, true);
    divModCase(0n, boundary);
  }
  let seed = 0x1234_5678n;
  const randomWord = () => (seed = BigInt.asUintN(64,
    seed * 6364136223846793005n + 1442695040888963407n));
  for (let index = 0; index < 48; index++) {
    const n = (randomWord() << 192n) | (randomWord() << 128n) |
      (randomWord() << 64n) | randomWord();
    const d = (randomWord() << 64n) | (index % 3 === 0 ? 0n : randomWord());
    divModCase(n, d);
  }
  // Short quotients need only their output allocation. Vary both leading
  // limbs, the number of correction passes and the trimmed remainder size.
  const skew = ((1n << 31n) + 1n) * (1n << 66n) - 1n;
  divModCase(0xffff_fffen * skew - 1n, skew); // Two corrections.
  for (const width of [65n, 95n, 96n, 97n, 127n, 128n, 129n, 4096n]) {
    const d = (1n << (width - 1n)) | (randomWord() << (width - 65n)) | 1n;
    for (const q of [1n, 2n, 0x7fff_ffffn, 0x8000_0000n, 0xffff_ffffn, 1n << 32n]) {
      for (const r of [0n, 1n, 1n << 31n, 1n << 64n, d - 1n]) {
        divModCase(q * d + r, d);
      }
    }
  }
  // A single-limb result or a power of two needs only the canonical output.
  // Include nonzero low limbs below a power-of-two top limb as negative controls.
  function powerCase(x, y) {
    const a = naturalInput(host, x), b = naturalInput(host, y);
    const expected = y === 0n ? 1n : x < 2n ? x : x ** y;
    const before = frontier() >>> 0;
    const r = pow(a, b) >>> 0;
    const growth = (frontier() >>> 0) - before;
    canonicalResult(r, expected);
    if (expected < 1n << 64n || (x & (x - 1n)) === 0n) {
      const bytes = expected <= 0x7fff_ffffn ? 0 : host.readHeader(r).bytes;
      assert.ok(growth === 0 || growth === bytes,
        `pow(${x}, ${y}) grew by ${growth} bytes for a ${bytes}-byte result`);
    }
    if (host.classify(r) === "heap") {
      assert.notEqual(r, a >>> 0);
      assert.notEqual(r, b >>> 0);
    }
    release(r);
    assert.equal(naturalValue(host, a), x);
    assert.equal(naturalValue(host, b), y);
    for (const word of [a, b]) {
      if (host.classify(word) === "heap") assert.equal(host.readHeader(word).rc, 1);
      release(word);
    }
  }
  for (const x of [0n, 1n]) {
    for (const y of [0n, 1n, 0x7fff_ffffn, 1n << 65n]) powerCase(x, y);
  }
  for (const x of [2n, 3n, 5n, 256n, 0x7fff_ffffn, 0x8000_0000n, 0xffff_ffffn,
    1n << 32n, (1n << 64n) - 1n, 1n << 64n, (1n << 64n) + 1n, 1n << 131n]) {
    for (const y of [0n, 1n, 2n, 3n, 7n, 15n, 31n, 32n, 33n, 63n, 64n, 65n]) {
      powerCase(x, y);
    }
  }
  for (const y of [127n, 255n, 1024n]) powerCase(2n, y);
  // Regression (FIR-BUG-wasm-none-nat-pow-borrowed-base-retain): the base is
  // borrowed. Retaining it would freeze a count that is exactly at the maximum.
  for (const rc of [1, 0x7fffffff]) {
    for (const y of [1n, 2n, 3n, 5n, 6n, 8n]) {
      const base = naturalInput(host, powBase), exponent = naturalInput(host, y);
      host.writeHeader(base, { ...host.readHeader(base), rc });
      synchronize(host);
      let settled;
      for (let run = 0; run < 2; run++) {
        const r = pow(base, exponent) >>> 0;
        assert.notEqual(r, base >>> 0, "Nat.pow must not return its borrowed base");
        canonicalResult(r, powBase ** y);
        assert.equal(host.readHeader(base).rc, rc,
          `Nat.pow exponent ${y} must leave a borrowed base count ${rc} unchanged`);
        release(r);
        if (run === 0) settled = frontier() >>> 0;
      }
      assert.equal(frontier() >>> 0, settled,
        `Nat.pow exponent ${y} must free its intermediate products`);
      host.writeHeader(base, { ...host.readHeader(base), rc: 1 });
      synchronize(host);
      release(base);
      assert.equal(host.readHeader(base, false).live, false,
        "the last owner of the Nat.pow base must free it");
    }
  }
  expectTrap(() => pow(0, 1), "Nat.pow malformed base with zero exponent");
  expectTrap(() => pow(3, 0), "Nat.pow malformed exponent with base one");

  const recycledLeft = naturalInput(host, dividend), recycledRight = naturalInput(host, divisor);
  const recycle = () => {
    const result = mod(recycledLeft, recycledRight);
    canonicalResult(result, dividend % divisor);
    release(result);
    assert.equal(host.readHeader(result, false).live, false,
      "owned multi-limb remainder did not retire through the resident release path");
  };
  // Require correct result retirement, not an unsupported flat-arena promise.
  for (let index = 0; index < 32; index++) recycle();
  release(recycledLeft); release(recycledRight);

  for (const [value, count] of [
    [0n, 65n],
    [1n, 0n],
    [1n, 63n],
    [1n, 64n],
    [1n, 65n],
    [(1n << 130n) + 3n, 67n],
  ]) {
    assert.equal(apply(shiftLeft, value, count), value << count,
      `Nat.shiftLeft(${value}, ${count})`);
  }

  const shiftValue = (1n << 521n) + (1n << 320n) +
    (1n << 129n) + 0x1234_5678_9abcn;
  const maxImmediatePayload = 0x7fff_ffffn;
  const maxImmediateInput = naturalInput(host, maxImmediatePayload);
  assert.equal(host.classify(maxImmediateInput), "immediate");
  assert.equal(maxImmediateInput >>> 0, 0xffff_ffff,
    "maximum immediate Nat did not use the exact tagged word");
  const immediateShiftFrontier = frontier() >>> 0;
  for (const count of [0n, 1n, 30n, 31n, 32n, 33n]) {
    const countInput = naturalInput(host, count);
    assert.equal(host.classify(countInput), "immediate");
    const actualWord = shiftRightCaller(maxImmediateInput, countInput) >>> 0;
    const expectedPayload = count < 32n ? maxImmediatePayload >> count : 0n;
    const expectedWord = Number(BigInt.asUintN(32,
      (expectedPayload << 1n) | 1n));
    assert.equal(actualWord, expectedWord,
      `rewritten Nat.shiftRight caller raw word mismatch at count ${count}`);
  }
  assert.equal(frontier() >>> 0, immediateShiftFrontier,
    "rewritten Nat.shiftRight immediate caller allocated");
  for (const [value, count] of [
    [0n, 65n],
    [1n, 0n],
    [1n, 64n],
    [(1n << 130n) + 3n, 67n],
    [shiftValue, 0n],
    [shiftValue, 1n],
    [shiftValue, 32n],
    [shiftValue, 63n],
    [shiftValue, 64n],
    [shiftValue, 65n],
    [shiftValue, 257n],
    [shiftValue, 600n],
    [shiftValue, 1n << 64n],
  ]) {
    assert.equal(apply(shiftRight, value, count), value >> count,
      `Nat.shiftRight(${value}, ${count})`);
  }
  expectTrap(() => shiftRight(0, naturalInput(host, 1n)),
    "Nat.shiftRight malformed value");
  expectTrap(() => shiftRight(naturalInput(host, 1n), 0),
    "Nat.shiftRight malformed count");

  for (const [value, expected] of [
    [0n, 0n],
    [1n, 0n],
    [2n, 1n],
    [(1n << 63n) - 1n, 62n],
    [1n << 63n, 63n],
    [1n << 64n, 64n],
    [1n << 65n, 65n],
    [(1n << 257n) + (1n << 129n) + 3n, 257n],
  ]) {
    assert.equal(applyUnary(log2, value), expected, `Nat.log2(${value})`);
  }

  const borrowedLeft = naturalInput(host, mulLeft);
  const borrowedRight = naturalInput(host, mulRight);
  const leftHeader = host.readHeader(borrowedLeft);
  const rightHeader = host.readHeader(borrowedRight);
  assert.equal(naturalValue(host, mul(borrowedLeft, borrowedRight)),
    mulLeft * mulRight);
  assert.equal(host.readHeader(borrowedLeft).rc, leftHeader.rc,
    "Nat.mul consumed its borrowed left input");
  assert.equal(host.readHeader(borrowedRight).rc, rightHeader.rc,
    "Nat.mul consumed its borrowed right input");

  // Fresh-object ownership and exact-size allocation regressions
  // (FIR-BUG-wasm-none-nat-div-quadratic-memory).
  for (const [label, fn, aVal, bVal, expectedVal, exactBytes] of [
    ["mul 1 * 2^64", mul, 1n, 1n << 64n, 1n << 64n, 48],
    ["mul 2^64 * 1", mul, 1n << 64n, 1n, 1n << 64n, 48],
    ["mul 2^64 * 2^64", mul, 1n << 64n, 1n << 64n, 1n << 128n, 56],
    ["div 2^4000 / 1", div, 1n << 4000n, 1n, 1n << 4000n, 536],
    ["mod 2^64 % 0", mod, 1n << 64n, 0n, 1n << 64n, 48],
    ["mod 2^64 % 2^128", mod, 1n << 64n, 1n << 128n, 1n << 64n, 48],
  ]) {
    const aWord = naturalInput(host, aVal);
    const bWord = naturalInput(host, bVal);
    const before = frontier() >>> 0;
    const resWord = fn(aWord, bWord) >>> 0;
    const grown = (frontier() >>> 0) - before;
    canonicalResult(resWord, expectedVal);
    assert.notEqual(resWord, aWord >>> 0, `${label} aliased borrowed left operand`);
    assert.notEqual(resWord, bWord >>> 0, `${label} aliased borrowed right operand`);
    assert.ok(grown <= exactBytes,
      `${label} allocated ${grown} bytes, expected at most ${exactBytes}`);
    if (host.classify(aWord) === "heap") {
      assert.equal(host.readHeader(aWord).rc, 1, `${label} mutated left rc`);
    }
    if (host.classify(bWord) === "heap") {
      assert.equal(host.readHeader(bWord).rc, 1, `${label} mutated right rc`);
    }
    release(resWord);
    if (host.classify(aWord) === "heap") release(aWord);
    if (host.classify(bWord) === "heap") release(bWord);
  }

  return "PASS zero-import Wasm-resident arbitrary-precision Nat arithmetic";
}

export async function checkFetchedResidentNatArithmetic(artifactUrl) {
  const [moduleResponse, descriptorResponse] = await Promise.all([
    fetch(artifactUrl),
    fetch(`${artifactUrl}.json`),
  ]);
  assert.ok(moduleResponse.ok,
    `failed to fetch resident Nat arithmetic module: HTTP ${moduleResponse.status}`);
  assert.ok(descriptorResponse.ok,
    `failed to fetch resident Nat arithmetic descriptor: HTTP ${descriptorResponse.status}`);
  return checkResidentNatArithmetic({
    bytes: await moduleResponse.arrayBuffer(),
    manifest: await descriptorResponse.json(),
  });
}
