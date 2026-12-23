import assert from "node:assert/strict";

import { ConcreteHost } from "./concrete-host.mjs";

const partialApply = Object.freeze({
  kind: "partialApply",
  function: "callee",
  arity: 2,
  fixed: 1,
  fields: Object.freeze(["tobject"]),
  result: "tobject",
});
const imports = Object.freeze([{ operation: partialApply }]);

const host = new ConcreteHost(
  imports,
  undefined,
  undefined,
  ["match-only-target", "callee"],
  [["uint8"], ["tobject"]],
);
const captured = host.encode("tobject", { kind: "tagged", payload: 21n });
const closure = host.partialApply(partialApply, [captured]);
const header = host.readHeader(closure);
assert.equal(header.aux0, 1,
  "partial application must use the retained module-wide target ID");
assert.equal(header.aux3, 1,
  "partial application must use the retained module-wide descriptor ID");
assert.equal(host.closureMetadata(closure).functionName, "callee");
assert.deepStrictEqual(host.closureMetadata(closure).fields, ["tobject"]);

assert.throws(
  () => new ConcreteHost(imports, undefined, undefined, ["other"]),
  /missing an imported target/,
);
assert.throws(
  () => new ConcreteHost(imports, undefined, undefined, ["callee", "callee"]),
  /must not contain duplicates/,
);
assert.throws(
  () => new ConcreteHost(imports, undefined, undefined,
    ["callee"], [["uint8"]]),
  /missing an imported descriptor/,
);
assert.throws(
  () => new ConcreteHost(imports, undefined, undefined,
    ["callee"], [["tobject"], ["tobject"]]),
  /must not contain duplicates/,
);

const float32Bits = 0x7fc01234n;
const floatBits = 0x8000000000000000n;
const floatPartialApply = Object.freeze({
  kind: "partialApply",
  function: "float-callee",
  arity: 3,
  fixed: 2,
  fields: Object.freeze(["float32", "float"]),
  result: "tobject",
});
const floatHost = new ConcreteHost(
  [{ operation: floatPartialApply }],
  undefined,
  undefined,
  ["float-callee"],
  [["float32", "float"]],
);
const floatClosure = floatHost.partialApply(floatPartialApply, [
  floatHost.encode("float32", {
    kind: "scalar",
    scalarKind: "float32",
    value: float32Bits,
  }),
  floatHost.encode("float", {
    kind: "scalar",
    scalarKind: "float",
    value: floatBits,
  }),
]);
for (const [index, kind, bits] of [
  [0, "float32", float32Bits],
  [1, "float", floatBits],
]) {
  const physical = floatHost.closureProj({
    kind: "closureProj",
    function: "float-callee",
    arity: 3,
    fixed: 2,
    index,
    result: kind,
  }, [floatClosure]);
  assert.deepStrictEqual(floatHost.decode(kind, physical), {
    kind: "scalar",
    scalarKind: kind,
    value: bits,
  });
}
assert.deepStrictEqual(
  floatHost.objectJson(floatClosure, floatHost.readHeader(floatClosure)).fixed,
  [
    {
      kind: "scalar",
      scalar: { kind: "float32", value: float32Bits.toString() },
    },
    {
      kind: "scalar",
      scalar: { kind: "float", value: floatBits.toString() },
    },
  ],
);

const refinedOperations = [
  {
    kind: "partialApply",
    function: "tagged-callee",
    arity: 2,
    fixed: 1,
    fields: ["tagged"],
    result: "tobject",
  },
  {
    kind: "partialApply",
    function: "object-callee",
    arity: 2,
    fixed: 1,
    fields: ["object"],
    result: "tobject",
  },
  {
    kind: "partialApply",
    function: "tobject-callee",
    arity: 2,
    fixed: 1,
    fields: ["tobject"],
    result: "tobject",
  },
];
const refinedHost = new ConcreteHost(
  refinedOperations.map((operation) => ({ operation })),
  undefined,
  undefined,
  refinedOperations.map((operation) => operation.function),
  refinedOperations.map((operation) => operation.fields),
);
const taggedCapture = refinedHost.encode("tagged", { kind: "tagged", payload: 13n });
const objectCapture = refinedHost.allocateString("captured object");
for (const [operation, capture] of [
  [refinedOperations[0], taggedCapture],
  [refinedOperations[1], objectCapture],
]) {
  const refinedClosure = refinedHost.partialApply(operation, [capture]);
  assert.equal(refinedHost.closureProj({
    kind: "closureProj",
    function: operation.function,
    arity: operation.arity,
    fixed: operation.fixed,
    index: 0,
    result: "tobject",
  }, [refinedClosure]), capture,
  `${operation.fields[0]} capture must refine tobject projection`);
}
const tobjectCapture = refinedHost.encode("tobject", { kind: "tagged", payload: 17n });
const tobjectClosure = refinedHost.partialApply(refinedOperations[2], [tobjectCapture]);
assert.throws(() => refinedHost.closureProj({
  kind: "closureProj",
  function: "tobject-callee",
  arity: 2,
  fixed: 1,
  index: 0,
  result: "tagged",
}, [tobjectClosure]), /concrete closure capture kind mismatch/,
"tobject capture must not refine tagged projection");

// FIR-BUG-wasm-none-concrete-closure-take: closureMatches transfers ownership.
{
  const ownPartialApply = Object.freeze({
    kind: "partialApply",
    function: "inspectFlag",
    arity: 2,
    fixed: 1,
    fields: Object.freeze(["tobject"]),
    result: "object",
  });
  const ownHost = new ConcreteHost(
    [{ operation: ownPartialApply }],
    undefined,
    undefined,
    ["inspectFlag"],
    [["tobject"]],
  );
  // Exclusive take: frees closure header, keeps capture at rc == 1 (isShared == 0).
  const directBox = ownHost.box({ scalar: "uint64" }, [41n]);
  const directClosure = ownHost.partialApply(ownPartialApply, [directBox]);
  assert.equal(ownHost.closureMatches({
    kind: "closureMatches", function: "inspectFlag", arity: 2, fixed: 1,
  }, [directClosure]), 1);
  assert.throws(() => ownHost.readHeader(directClosure), /deadObject/,
    "exclusive closure match must release the closure header");
  const directProjected = ownHost.closureProj({
    kind: "closureProj", function: "inspectFlag", arity: 2, fixed: 1, index: 0, result: "tobject",
  }, [directClosure]);
  assert.equal(directProjected, directBox);
  assert.equal(ownHost.isShared([directProjected]), 0,
    "exclusive closure take must leave sole capture unshared");
  ownHost.dec({ amount: 1, check: true }, [directProjected]);

  // Shared take: decrements closure rc (2 -> 1), retains capture (1 -> 2, isShared == 1),
  // and supports a subsequent exclusive take of the same shared closure.
  const sharedBox = ownHost.box({ scalar: "uint64" }, [41n]);
  const sharedClosure = ownHost.partialApply(ownPartialApply, [sharedBox]);
  ownHost.inc({ amount: 1, check: false }, [sharedClosure]);
  assert.equal(ownHost.readHeader(sharedClosure).rc, 2);
  assert.equal(ownHost.closureMatches({
    kind: "closureMatches", function: "inspectFlag", arity: 2, fixed: 1,
  }, [sharedClosure]), 1);
  assert.equal(ownHost.readHeader(sharedClosure).rc, 1,
    "shared closure match must decrement parent refcount");
  assert.equal(ownHost.readHeader(sharedBox).rc, 2,
    "shared closure match must retain captured heap objects");
  assert.equal(ownHost.isShared([sharedBox]), 1,
    "shared closure take must expose capture as shared");
  const firstProjected = ownHost.closureProj({
    kind: "closureProj", function: "inspectFlag", arity: 2, fixed: 1, index: 0, result: "tobject",
  }, [sharedClosure]);
  assert.equal(firstProjected, sharedBox);
  ownHost.dec({ amount: 1, check: true }, [firstProjected]);
  assert.equal(ownHost.readHeader(sharedBox).rc, 1);

  // Second call consumes the remaining closure reference exclusively.
  assert.equal(ownHost.closureMatches({
    kind: "closureMatches", function: "inspectFlag", arity: 2, fixed: 1,
  }, [sharedClosure]), 1);
  assert.throws(() => ownHost.readHeader(sharedClosure), /deadObject/);
  const secondProjected = ownHost.closureProj({
    kind: "closureProj", function: "inspectFlag", arity: 2, fixed: 1, index: 0, result: "tobject",
  }, [sharedClosure]);
  assert.equal(secondProjected, sharedBox);
  assert.equal(ownHost.isShared([secondProjected]), 0);
  ownHost.dec({ amount: 1, check: true }, [secondProjected]);
  assert.throws(() => ownHost.readHeader(sharedBox), /deadObject/);
}

console.log("PASS retained concrete closure dispatch and descriptor metadata");
