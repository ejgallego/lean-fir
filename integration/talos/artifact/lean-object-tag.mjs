import assert from "../../../scripts/wasm_assert.mjs";

// Lean 4.37 RC1's native tags, shared by the pre-link Format hosts.
export const leanHeapTags = Object.freeze({
  boxed: 0n,
  closure: 245n,
  array: 246n,
  byteArray: 248n,
  string: 249n,
  natural: 250n,
  integer: 250n,
});

export function leanConstructorTag(tag) {
  assert.ok(tag >= 0n && tag <= 243n, `invalid Lean constructor tag ${tag}`);
  return tag;
}

export function getObjTagNatExternal(readHeapTag) {
  return ({ args, host, world }) => {
    assert.equal(args.length, 2, "getObjTagNat external arity mismatch");
    const [, object] = args;
    if (object.kind === "tagged") {
      // Wide tags are represented by persistent natural objects on wasm32.
      const payload = object.payload <= 0x7fffffffn ? object.payload : leanHeapTags.natural;
      return { value: { kind: "tagged", payload }, world };
    }
    assert.equal(object.kind, "heap", "getObjTagNat requires an object");
    const payload = readHeapTag(host, object.location);
    return { value: { kind: "tagged", payload }, world };
  };
}
