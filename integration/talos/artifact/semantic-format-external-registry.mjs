import assert from "../../../scripts/wasm_assert.mjs";
import { formatExternalRegistry } from "../../../scripts/wasm_format_externals.mjs";
import { getObjTagNatExternal, leanConstructorTag, leanHeapTags } from "./lean-object-tag.mjs";

export const semanticFormatExternalRegistry = {
  ...formatExternalRegistry,
  getObjTagNat: getObjTagNatExternal((host, location) => {
    const { kind, tag } = host.liveCell(location).object;
    if (kind === "ctor") return leanConstructorTag(tag);
    assert.ok(Object.hasOwn(leanHeapTags, kind), `unsupported Lean heap object kind ${kind}`);
    return leanHeapTags[kind];
  }),
};
