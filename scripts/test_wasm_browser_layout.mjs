import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";
import { ConcreteHost } from "../integration/talos/artifact/concrete-host.mjs";

const adapters = [
  ["illuminate-hit-scene", "illuminate-hit-scene", "scene"],
  ["illuminate-spatial-hit-scene", "illuminate-spatial-hit-scene", "scene"],
  ["illuminate-player", "illuminate-player", "player"],
  ["illuminate-player", "illuminate-selection-player", "player"],
  ["vbp-verso-viewer", "vbp-verso-viewer", "viewer"],
];

// Each browser package ships one self-contained ES module. Expose its
// private writer and readers to the test without adding public package APIs.
async function loadAdapter(directory, name, kind) {
  const url = new URL(`../integration/${directory}/${name}-browser-adapter.mjs`,
    import.meta.url);
  const source = await readFile(url, "utf8");
  const names = [kind === "viewer" ? "LeanWriter" : "Encoder",
    "readWord", "writeWord", "readNatural"];
  if (kind !== "scene") names.push("readConstructor", "readArray");
  if (kind === "viewer") names.push("readInteger");
  if (kind === "player") names.push("allocatePersistentStateSlot", "copyPlayerStateToSlot");
  const module = Buffer.from(`${source}\nexport { ${names.join(", ")} };\n`);
  return import(`data:text/javascript;base64,${module.toString("base64")}`);
}

for (const [directory, name, kind] of adapters) {
  test(name + " agrees with the Wasm32 host", async () => {
    const api = await loadAdapter(directory, name, kind);
    const host = new ConcreteHost();
    const memory = new WebAssembly.Memory({ initial: 1 });
    host.attachMemory(memory);
    const view = new DataView(memory.buffer);
    const encoder = new TextEncoder();
    const allocate = bytes => host.allocate(1, bytes - 32);
    const writer = kind === "viewer"
      ? new api.LeanWriter({ memory, encoder, allocateRaw: allocate, view: () => view })
      : new api.Encoder({ fir_heap_alloc: allocate }, memory, encoder,
        kind === "scene" ? 1024 : { persistent: true });

    // Inspect the actual writer output through the production host, so the
    // same wrong stride in an adapter's reader and writer cannot cancel out.
    const fields = [3, 5, 7];
    const ctor = writer.ctor(0, fields, Uint8Array.of(37, 39), "ctor");
    assert.equal(host.objectProj({ index: 1 }, [ctor]), 5);
    assert.equal(host.scalarProj({ result: "uint8", width: 3, offset: 1 }, [ctor]), 39);
    assert.equal(host.readHeader(ctor).bytes, 48);
    assert.equal(api.readWord(view, ctor + 32, "field"), 3);
    api.writeWord(view, ctor + 32, 9);
    assert.equal(host.objectProj({ index: 1 }, [ctor]), 5, "overwrote adjacent field");
    if (kind !== "scene") {
      const result = api.readConstructor(view, ctor, 0, 3, 2, "ctor");
      assert.deepEqual(result.fields, [9, 5, 7]);
      assert.equal(view.getUint8(result.scalarAddress), 37);
    }
    if (kind !== "viewer") {
      const array = writer.array(fields, "array");
      const value = { kind: "heap", location: host.locationOf(array) };
      const decoded = host.arrayInfo(value);
      assert.equal(decoded.size, 3);
      assert.equal(host.readWordSlot(array + 36), 5);
      if (kind === "player") {
        assert.deepEqual(api.readArray(view, array, "array", 10), fields);
      }
    }

    // Object words occupy four bytes. Number limbs retain all 64 bits.
    const natural = writer.natural(0x80000000, "Nat");
    assert.equal(host.readNatural(natural), 0x80000000n);
    assert.equal(api.readNatural(view, natural, "Nat"), 0x80000000n);
    if (kind === "viewer") {
      const magnitude = (1n << 99n) + (1n << 44n) + 17n;
      const big = writer.natural(magnitude, "big Nat");
      assert.equal(host.readNatural(big), magnitude);
      assert.equal(api.readNatural(view, big, "big Nat"), magnitude);
      const negative = writer.integer(-magnitude, "big Int");
      assert.equal(api.readInteger(view, negative, "big Int"), -magnitude);
      assert.equal(host.readHeader(negative).bytes, 48);
    }
    if (kind === "player") {
      const before = writer.bytes;
      const slot = api.allocatePersistentStateSlot(writer);
      assert.equal(writer.bytes - before, 9 * 40 + 64);
      const state = writer.ctor(0, [natural, 5, 1, 7, 1, 1],
        Uint8Array.of(2, 0, 1), "PlayerState");
      api.copyPlayerStateToSlot(view, state, slot, "PlayerState");
      assert.equal(host.readHeader(slot.stateAddress).bytes, 64);
      assert.equal(host.objectProj({ index: 1 }, [slot.stateAddress]), 5);
      assert.equal(host.scalarProj(
        { result: "uint8", width: 6, offset: 2 }, [slot.stateAddress]), 1);
    }
  });
}
