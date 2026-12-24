import assert from "node:assert/strict";

import {
  SemanticFault,
  SemanticHost,
  manifestValue,
} from "../../../scripts/wasm_semantic_host.mjs";
import { ConcreteHost, concreteManifestValue } from "./concrete-host.mjs";
import {
  validationExternalRegistry,
} from "../../../scripts/wasm_validation_externals.mjs";

function scalar(kind, value) {
  return { kind: "scalar", scalarKind: kind, value: BigInt(value) };
}

function tagged(payload) {
  return { kind: "tagged", payload: BigInt(payload) };
}

function ctorRuntime() {
  return {
    nextLocation: 2,
    heap: [
      {
        location: 0,
        rc: 1,
        persistent: false,
        live: true,
        object: {
          kind: "ctor",
          tag: "4",
          objectFields: [
            { kind: "object", reference: { kind: "heap", location: 1 } },
            { kind: "object", reference: { kind: "tagged", payload: "7" } },
          ],
          usizeFields: ["3"],
          scalarFields: [
            { width: 4, offset: 0, value: { kind: "uint32", value: "9" } },
          ],
        },
      },
      {
        location: 1,
        rc: 1,
        persistent: false,
        live: true,
        object: { kind: "natural", value: "9223372036854775808" },
      },
    ],
  };
}

{
  const semantic = new SemanticHost();
  const concrete = new ConcreteHost();
  for (const host of [semantic, concrete]) {
    const largest = tagged(0x7fffffffn);
    assert.deepStrictEqual(host.decode("tobject", host.encode("tobject", largest)), largest);
  }
  const cursor = concrete.heapCursor;
  const next = semantic.nextHandle;
  const invalid = /tagged payload does not fit wasm32/;
  const runtime = ctorRuntime();
  runtime.heap[0].object.scalarFields = [];
  assert.doesNotThrow(() => new SemanticHost(runtime));
  assert.doesNotThrow(() => new ConcreteHost([], runtime));
  const badArray = ctorRuntime();
  badArray.heap[0].object = {
    kind: "array", capacity: 2, elements: badArray.heap[0].object.objectFields,
  };
  assert.doesNotThrow(() => new ConcreteHost([], badArray));
  for (const input of [runtime, badArray]) {
    const forward = new ConcreteHost([], { ...input, heap: [...input.heap].reverse() });
    const first = forward.addressOf(0) + 32;
    assert.equal(forward.readWordSlot(first), forward.addressOf(1));
    assert.equal(forward.readWordSlot(first + 4), forward.encodeImmediate(7n));
  }
  for (const payload of [-1n, 0x80000000n, 0x100000000n, 1n << 64n]) {
    const value = tagged(payload);
    runtime.heap[0].object.objectFields[1].reference.payload = payload.toString();
    for (const parse of [manifestValue, concreteManifestValue]) {
      assert.throws(() => parse(value), invalid);
    }
    assert.throws(() => new SemanticHost(runtime), invalid);
    assert.throws(() => new ConcreteHost([], runtime), invalid);
    badArray.heap[0].object.elements[1].reference.payload = payload.toString();
    for (const malformed of [runtime, badArray]) {
      const probe = new ConcreteHost();
      const before = probe.heapCursor;
      assert.throws(() => probe.loadInitialRuntime(malformed), invalid);
      assert.equal(probe.heapCursor, before);
      assert.equal(probe.allocations.length, 0);
      assert.equal(probe.locationAddresses.size, 0);
    }
    for (const host of [semantic, concrete]) {
      assert.throws(() => host.encode("tobject", value), invalid);
      assert.throws(() => host.allocCtor({
        tag: payload, size: 0, usize: 0, ssize: 0, fields: [], result: "tagged",
      }, []), invalid);
    }
  }
  assert.equal(concrete.heapCursor, cursor);
  assert.equal(semantic.nextHandle, next);
  assert.throws(() => semantic.natural(-1n), /nonnegative natural/);
  assert.throws(() => concrete.allocateNatural(-1n), invalid);
}

{
  const host = new SemanticHost(ctorRuntime());
  const root = host.encode("object", { kind: "heap", location: 0 });
  const projected = host.importFunction({ kind: "objectProj", index: 1, result: "tobject" })(root);
  assert.deepStrictEqual(host.decode("tobject", projected), tagged(7));
  assert.equal(host.importFunction({ kind: "usizeProj", index: 2 })(root), 3);
  assert.equal(host.importFunction({
    kind: "scalarProj", width: 4, offset: 0, result: "uint32",
  })(root), 9);

  host.importFunction({ kind: "objectSet", index: 1, field: "tobject" })(
    root, host.encode("tobject", tagged(11)));
  host.importFunction({ kind: "usizeSet", index: 2 })(
    root, host.encode("usize", { kind: "usize", value: 12n }));
  host.importFunction({ kind: "scalarSet", width: 4, offset: 0, field: "uint32" })(
    root, host.encode("uint32", scalar("uint32", 13)));
  host.importFunction({ kind: "setTag", tag: "14" })(root);
  assert.deepStrictEqual(
    host.decode("tobject", host.importFunction({
      kind: "objectProj", index: 1, result: "tobject",
    })(root)),
    tagged(11),
  );
  assert.equal(host.importFunction({ kind: "usizeProj", index: 2 })(root), 12);
  assert.equal(host.importFunction({
    kind: "scalarProj", width: 4, offset: 0, result: "uint32",
  })(root), 13);
  assert.equal(host.importFunction({ kind: "getTag" })(root), 14n);
}

{
  const host = new SemanticHost({
    nextLocation: 1,
    heap: [{
      location: 0,
      rc: 1,
      persistent: false,
      live: true,
      object: { kind: "integer", value: "-2147483649" },
    }],
  });
  assert.deepStrictEqual(host.liveCell(0).object, {
    kind: "integer",
    value: -2147483649n,
  });
}

{
  const host = new SemanticHost({
    nextLocation: 1,
    heap: [{
      location: 0,
      rc: 1,
      persistent: false,
      live: true,
      object: { kind: "byteArray", value: [0, 127, 128, 255] },
    }],
  });
  assert.deepStrictEqual(host.liveCell(0).object, {
    kind: "byteArray",
    value: [0, 127, 128, 255],
  });
}

{
  const host = new SemanticHost({
    nextLocation: 2,
    heap: [
      {
        location: 1,
        rc: 1,
        persistent: false,
        live: true,
        object: {
          kind: "array",
          elements: [
            { kind: "object", reference: { kind: "heap", location: 0 } },
            { kind: "object", reference: { kind: "tagged", payload: "1" } },
          ],
          capacity: 4,
        },
      },
      {
        location: 0,
        rc: 1,
        persistent: false,
        live: true,
        object: {
          kind: "boxed",
          scalarKind: "uint8",
          value: { kind: "scalar", scalar: { kind: "uint8", value: "255" } },
        },
      },
    ],
  });
  assert.deepStrictEqual(host.liveCell(1).object, {
    kind: "array",
    elements: [{ kind: "heap", location: 0 }, tagged(1)],
    capacity: 4,
  });
  host.decLocation(1);
  for (const location of [0, 1]) {
    assert.throws(
      () => host.liveCell(location),
      (error) => error instanceof SemanticFault && error.fault.kind === "deadObject",
    );
  }
}

{
  const host = new SemanticHost();
  const small = scalar("uint64", 41n);
  const boxedSmall = host.importFunction({ kind: "box", scalar: "uint64", result: "tobject" })(
    host.encode("uint64", small));
  const boxedSmallValue = host.decode("tobject", boxedSmall);
  assert.equal(boxedSmallValue.kind, "heap");
  assert.deepStrictEqual(host.objectJson(host.liveCell(boxedSmallValue.location).object), {
    kind: "boxed",
    type: "Lean.Expr.const `UInt64 []",
    value: {
      kind: "scalar",
      scalar: { kind: "uint64", value: "41" },
    },
  });
  assert.deepStrictEqual(
    host.decode("uint64", host.importFunction({ kind: "unbox", scalar: "uint64" })(boxedSmall)),
    small,
  );
  host.importFunction({ kind: "dec", amount: 1, check: false, objectFields: null })(boxedSmall);

  const maximum = scalar("uint64", 0xffffffffffffffffn);
  const boxed = host.importFunction({ kind: "box", scalar: "uint64", result: "tobject" })(
    host.encode("uint64", maximum));
  const boxedValue = host.decode("tobject", boxed);
  assert.equal(boxedValue.kind, "heap");
  assert.deepStrictEqual(host.objectJson(host.liveCell(boxedValue.location).object), {
    kind: "boxed",
    type: "Lean.Expr.const `UInt64 []",
    value: {
      kind: "scalar",
      scalar: { kind: "uint64", value: "18446744073709551615" },
    },
  });
  const unboxed = host.importFunction({ kind: "unbox", scalar: "uint64" })(boxed);
  assert.deepStrictEqual(host.decode("uint64", unboxed), maximum);
  assert.equal(host.importFunction({ kind: "isShared" })(boxed), 0);
  host.importFunction({ kind: "inc", amount: 1, check: false })(boxed);
  assert.equal(host.importFunction({ kind: "isShared" })(boxed), 1);
  host.importFunction({ kind: "dec", amount: 1, check: false, objectFields: null })(boxed);
  assert.equal(host.importFunction({ kind: "isShared" })(boxed), 0);

  const immediate = host.importFunction({ kind: "box", scalar: "uint16", result: "tobject" })(
    host.encode("uint16", scalar("uint16", 0xffffn)));
  assert.equal(host.decode("tobject", immediate).kind, "tagged");
  assert.equal(host.importFunction({ kind: "isShared" })(immediate), 1);

  // On a 32-bit target every boxed UInt32 is a counted heap object.
  for (const payload of [5n, 0xffffffffn]) {
    const word = scalar("uint32", payload);
    const boxedWord = host.importFunction({ kind: "box", scalar: "uint32", result: "tobject" })(
      host.encode("uint32", word));
    assert.equal(host.decode("tobject", boxedWord).kind, "heap");
    assert.equal(host.importFunction({ kind: "isShared" })(boxedWord), 0);
    assert.deepStrictEqual(host.decode("uint32",
      host.importFunction({ kind: "unbox", scalar: "uint32" })(boxedWord)), word);
  }

  for (const type of ["uint32", "uint64"]) {
    assert.throws(
      () => host.importFunction({ kind: "unbox", scalar: type })(
        host.encode("tobject", tagged(41))),
      (error) => error instanceof SemanticFault && error.fault.kind === "expectedScalar",
    );
  }
}

{
  const host = new SemanticHost();
  assert.deepStrictEqual(host.integer(1073741823n), tagged(1073741823n));
  assert.deepStrictEqual(host.integer(-1073741824n), tagged(1073741824n));
  assert.deepStrictEqual(host.integer(-1n), tagged(2147483647n));
  const positive = host.integer(1073741824n);
  const negative = host.integer(-1073741825n);
  assert.deepStrictEqual(host.liveCell(positive.location).object, {
    kind: "integer",
    value: 1073741824n,
  });
  assert.deepStrictEqual(host.liveCell(negative.location).object, {
    kind: "integer",
    value: -1073741825n,
  });
}

{
  const host = new SemanticHost(undefined, validationExternalRegistry);
  const decLt = host.importFunction({
    kind: "external",
    declaration: "Int.decLt",
    params: ["tobject", "tobject"],
    results: ["uint8"],
  });
  const compare = (left, right) => {
    const result = decLt(
      host.encode("tobject", host.integer(left)),
      host.encode("tobject", host.integer(right)),
    );
    return host.decode("uint8", result).value;
  };
  assert.equal(compare(-1073741824n, 0n), 1n);
  assert.equal(compare(1073741823n, 0n), 0n);
  assert.equal(compare(-1073741825n, 0n), 1n);
  assert.equal(compare(1073741824n, 0n), 0n);
  assert.equal(host.world, 0);
  assert.deepStrictEqual(host.trace.map((event) => event.name),
    ["Int.decLt", "Int.decLt", "Int.decLt", "Int.decLt"]);
}

{
  const host = new SemanticHost({
    nextLocation: 1,
    heap: [{
      location: 0,
      rc: 1,
      persistent: false,
      live: true,
      object: { kind: "byteArray", value: [0, 127, 128, 255] },
    }],
  }, validationExternalRegistry);
  const record = host.importFunction({
    kind: "external",
    declaration: "Fir.Validation.Corpus.NativeEffects.recordByteArrayImpl",
    params: ["object", "uint8"],
    results: ["object"],
  });
  const array = host.encode("object", { kind: "heap", location: 0 });
  const first = record(array, host.encode("uint8", scalar("uint8", 1n)));
  const second = record(first, host.encode("uint8", scalar("uint8", 2n)));
  assert.deepStrictEqual(host.decode("object", second), { kind: "heap", location: 0 });
  assert.equal(host.world, 2);
  assert.deepStrictEqual(
    host.externalSnapshots.map((snapshot) => ({
      before: snapshot.before.liveCell(0).object.value,
      after: snapshot.after.liveCell(0).object.value,
    })),
    [
      { before: [0, 127, 128, 255], after: [1, 127, 128, 255] },
      { before: [1, 127, 128, 255], after: [2, 127, 128, 255] },
    ],
  );
  assert.deepStrictEqual(host.trace.map((event) => event.name), [
    "Fir.Validation.Corpus.NativeEffects.recordByteArrayImpl",
    "Fir.Validation.Corpus.NativeEffects.recordByteArrayImpl",
  ]);
}

{
  const host = new SemanticHost(ctorRuntime());
  const root = host.encode("object", { kind: "heap", location: 0 });
  const tokenPhysical = host.importFunction({ kind: "reset", objectFields: 1 })(root);
  const token = host.decode("reuseToken", tokenPhysical);
  assert.deepStrictEqual(token, { kind: "reuseToken", location: 0 });
  assert.throws(
    () => host.liveCell(1),
    (error) => error instanceof SemanticFault && error.fault.kind === "deadObject",
  );
  const reused = host.importFunction({
    kind: "reuse",
    name: "Replacement.mk",
    tag: "9",
    size: 1,
    usize: 0,
    ssize: 0,
    updateHeader: true,
    fields: ["tobject"],
    result: "object",
  })(tokenPhysical, host.encode("tobject", tagged(13)));
  assert.deepStrictEqual(host.decode("object", reused), { kind: "heap", location: 0 });
  assert.equal(host.importFunction({ kind: "getTag" })(reused), 9n);
  assert.deepStrictEqual(
    host.decode("tobject", host.importFunction({
      kind: "objectProj", index: 0, result: "tobject",
    })(reused)),
    tagged(13),
  );
}

{
  const host = new SemanticHost(ctorRuntime());
  const root = host.encode("object", { kind: "heap", location: 0 });
  host.importFunction({ kind: "dec", amount: 1, check: false, objectFields: 2 })(root);
  for (const location of [0, 1]) {
    assert.throws(
      () => host.liveCell(location),
      (error) => error instanceof SemanticFault && error.fault.kind === "deadObject",
    );
  }
}

{
  const host = new SemanticHost(ctorRuntime());
  const root = host.encode("object", { kind: "heap", location: 0 });
  host.importFunction({ kind: "delete" })(root);
  assert.throws(
    () => host.liveCell(0),
    (error) => error instanceof SemanticFault && error.fault.kind === "deadObject",
  );
  assert.equal(host.liveCell(1).live, true);
}

{
  const host = new SemanticHost(ctorRuntime());
  host.importFunction({ kind: "delete" })(0);
  assert.equal(host.liveCell(0).rc, 1);
  assert.equal(host.liveCell(1).rc, 1);
}

{
  const host = new SemanticHost();
  const captured = host.encode("tobject", tagged(21));
  const closurePhysical = host.importFunction({
    kind: "partialApply",
    function: "callee",
    arity: 2,
    fixed: 1,
    fields: ["tobject"],
    result: "tobject",
  })(captured);
  assert.equal(host.importFunction({
    kind: "closureMatches", function: "other", arity: 2, fixed: 1,
  })(closurePhysical), 0);
  assert.equal(host.importFunction({
    kind: "closureMatches", function: "callee", arity: 2, fixed: 1,
  })(closurePhysical), 1);
  const projected = host.importFunction({
    kind: "closureProj",
    function: "callee",
    arity: 2,
    fixed: 1,
    index: 0,
    result: "tobject",
  })(closurePhysical);
  assert.deepStrictEqual(host.decode("tobject", projected), tagged(21));
  const closure = host.decode("tobject", closurePhysical);
  assert.throws(
    () => host.liveCell(closure.location),
    (error) => error instanceof SemanticFault && error.fault.kind === "deadObject",
  );
}

{
  const host = new SemanticHost(undefined, {
    echo: ({ args, world }) => ({ value: args[0], world: world + 1 }),
  });
  const maximum = scalar("uint64", 0xffffffffffffffffn);
  const physical = host.encode("uint64", maximum);
  const cached = host.importFunction({
    kind: "cacheSet", declaration: "echo", value: "uint64",
  })(physical);
  assert.deepStrictEqual(host.decode("uint64", cached), maximum);
  assert.deepStrictEqual(host.globals.get("echo"), maximum);
  const result = host.importFunction({
    kind: "external",
    declaration: "echo",
    params: ["uint64"],
    results: ["uint64"],
  })(physical);
  assert.deepStrictEqual(host.decode("uint64", result), maximum);
  assert.equal(host.world, 1);
  assert.deepStrictEqual(host.trace, [{
    name: "echo",
    args: [{
      kind: "scalar",
      scalar: { kind: "uint64", value: "18446744073709551615" },
    }],
    result: {
      kind: "scalar",
      scalar: { kind: "uint64", value: "18446744073709551615" },
    },
  }]);
}

{
  const host = new SemanticHost();
  const child = host.alloc({ kind: "string", value: "cached child" });
  const root = host.alloc({
    kind: "ctor",
    tag: 0n,
    objectFields: [child],
    usizeFields: [],
    scalarFields: [],
  });
  const cached = host.importFunction({
    kind: "cacheSet", declaration: "cachedGraph", value: "object",
  })(host.encode("object", root));
  assert.deepStrictEqual(host.decode("object", cached), root);
  for (const value of [root, child]) {
    const cell = host.liveCell(value.location);
    assert.equal(cell.persistent, true);
    assert.equal(cell.rc, 0);
  }
}

{
  const host = new SemanticHost();
  assert.throws(
    () => host.importFunction({
      kind: "external",
      declaration: "missing",
      params: [],
      results: ["uint64"],
    })(),
    (error) => error instanceof SemanticFault && error.fault.kind === "externalFailure",
  );
}

// FIR-BUG-wasm-none-usize-host-ownership: USize boxes always allocate on the heap (isShared == 0).
{
  const host = new SemanticHost();
  const boxedUSize = host.importFunction({ kind: "box", scalar: "usize", result: "tobject" })(41);
  const decoded = host.decode("tobject", boxedUSize);
  assert.equal(decoded.kind, "heap");
  assert.equal(host.importFunction({ kind: "isShared" })(boxedUSize), 0);
  assert.equal(host.importFunction({ kind: "unbox", scalar: "usize" })(boxedUSize), 41);
  assert.throws(
    () => host.importFunction({ kind: "unbox", scalar: "usize" })(host.encode("tobject", tagged(41))),
    (error) => error instanceof SemanticFault && error.fault.kind === "expectedScalar",
  );
  host.importFunction({ kind: "dec", amount: 1, check: true })(boxedUSize);
  assert.throws(
    () => host.liveCell(decoded.location),
    (error) => error instanceof SemanticFault && error.fault.kind === "deadObject",
  );
}

console.log("PASS W5 semantic host runtime/external/cache/closure operations");
