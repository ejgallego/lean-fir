/** The part of `node:assert/strict` that the panic clients use, for a browser. */
import base from "../../../scripts/wasm_assert.mjs";

const assert = (value, message) => base.ok(value, message);

function matches(error, expected) {
  if (expected instanceof RegExp) return expected.test(String(error));
  if (expected.prototype !== undefined && error instanceof expected) return true;
  return expected.prototype === undefined && expected(error) === true;
}

function throws(action, expected, message = "expected a matching exception") {
  try {
    action();
  } catch (error) {
    if (matches(error, expected)) return;
    throw error;
  }
  base.ok(false, message);
}

export default Object.assign(assert, {
  equal: base.equal,
  deepEqual: base.deepStrictEqual,
  throws,
  fail: (message) => base.ok(false, message),
});
