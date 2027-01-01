import assert from "../../../scripts/wasm_assert.mjs";

import { concreteArtifactExternalRegistry } from "./concrete-artifact-external-registry.mjs";
import { ConcreteHost } from "./concrete-host.mjs";
import { instantiateModuleArtifact } from "./module-client.mjs";

function exported(instance, name) {
  const value = instance.exports[name];
  assert.equal(typeof value, "function", `missing resident String export ${name}`);
  return value;
}

function optionalExport(instance, name) {
  const value = instance.exports[name];
  if (value !== undefined) {
    assert.equal(typeof value, "function", `${name} must be a function`);
  }
  return value;
}

function synchronize(host) {
  host.synchronizeResidentFrontierBeforeImport();
}

function stringInput(host, value) {
  synchronize(host);
  const result = host.allocateString(value) | 0;
  synchronize(host);
  return result;
}

function naturalInput(host, value) {
  synchronize(host);
  const result = host.allocateNatural(BigInt(value)) | 0;
  synchronize(host);
  return result;
}

function charListInput(host, value) {
  synchronize(host);
  let list = host.encodeImmediate(0n);
  const nodes = [];
  const codePoints = Array.from(value, (character) => character.codePointAt(0));
  for (let index = codePoints.length - 1; index >= 0; index -= 1) {
    const node = host.allocate(1, 8, {
      aux0: 1,
      aux1: 2,
      aux2: 0,
      aux3: 0,
    });
    host.writeWordSlot(node + 32,
      host.box({ scalar: "uint32" }, [codePoints[index]]) >>> 0);
    host.writeWordSlot(node + 36, list);
    list = node;
    nodes.push(node);
  }
  synchronize(host);
  return { list: list | 0, nodes };
}

function stringValue(host, physical) {
  synchronize(host);
  return host.readString(physical >>> 0);
}

function naturalValue(host, physical) {
  synchronize(host);
  const word = physical >>> 0;
  if (host.classify(word) === "immediate") return host.decodeImmediate(word);
  return host.readNatural(word, host.readHeader(word));
}

function expectTrap(action, message) {
  let trapped = false;
  try {
    action();
  } catch (error) {
    assert.ok(error instanceof WebAssembly.RuntimeError,
      `${message}: expected WebAssembly.RuntimeError, got ${error}`);
    trapped = true;
  }
  assert.ok(trapped, message);
}

export async function checkResidentString({
  bytes,
  manifest,
  requireUSizeRepr = false,
  requireOfList = false,
}) {
  const host = new ConcreteHost(
    manifest.imports,
    undefined,
    concreteArtifactExternalRegistry,
    manifest.closureDispatch,
    manifest.closureDescriptors,
  );
  const { instance } = await instantiateModuleArtifact({ bytes, manifest, host });
  const importCount =
    WebAssembly.Module.imports(new WebAssembly.Module(bytes)).length;
  assert.equal(importCount, manifest.imports.length,
    "resident String Wasm and manifest import counts must agree");
  assert.ok(importCount === 0 || importCount === 1,
    `resident String test expects a standalone or linked checkpoint, got ${importCount} imports`);

  const append = exported(instance, "fir_ext_String_Internal_append");
  const pushn = exported(instance, "fir_ext_String_Internal_pushn");
  const length = exported(instance, "fir_ext_String_Internal_length");
  const posOf = exported(instance, "fir_ext_String_Internal_posOf");
  const offsetOfPos =
    exported(instance, "fir_ext_String_Internal_offsetOfPos");
  const utf8ByteSize = exported(instance, "fir_ext_String_utf8ByteSize");
  const extract = exported(instance, "fir_ext_String_Internal_extract");
  const next = exported(instance, "fir_ext_String_Internal_next");
  const publicAppend = optionalExport(instance, "fir_ext_String_append");
  const publicPush = optionalExport(instance, "fir_ext_String_push");
  const positionNext = optionalExport(instance, "fir_ext_String_Pos_next");
  const decodeChar = optionalExport(instance, "fir_ext_String_decodeChar");
  const ofList = optionalExport(instance, "fir_ext_String_ofList");
  const contains = optionalExport(instance, "fir_ext_String_Internal_contains");
  const usizeRepr = optionalExport(instance, "fir_ext_USize_repr");
  if (requireUSizeRepr) {
    assert.equal(typeof usizeRepr, "function",
      "standalone resident String artifact must export USize.repr");
  }
  if (requireOfList) {
    assert.equal(typeof ofList, "function",
      "standalone resident String artifact must export String.ofList");
  }

  const zeroPushSource = stringInput(host, "unique");
  const zeroPushFrontier = instance.exports.fir_heap_frontier();
  const zeroPushResult = pushn(
    zeroPushSource, 0x21, naturalInput(host, 0n));
  assert.equal(zeroPushResult, zeroPushSource,
    "String.Internal.pushn zero must return its owned source");
  assert.equal(instance.exports.fir_heap_frontier(), zeroPushFrontier,
    "String.Internal.pushn zero must not allocate");

  const zeroSharedPushSource = stringInput(host, "shared-zero");
  host.writeHeader(zeroSharedPushSource, {
    ...host.readHeader(zeroSharedPushSource), rc: 2,
  });
  const zeroSharedPushResult = pushn(
    zeroSharedPushSource, 0x21, naturalInput(host, 0n));
  assert.equal(zeroSharedPushResult, zeroSharedPushSource,
    "String.Internal.pushn zero changed shared identity");
  assert.equal(host.readHeader(zeroSharedPushSource).rc, 2,
    "String.Internal.pushn zero changed shared ownership");

  const zeroPersistentPushSource = stringInput(host, "persistent-zero");
  host.markPersistentWord(zeroPersistentPushSource);
  const zeroPersistentPushResult = pushn(
    zeroPersistentPushSource, 0x21, naturalInput(host, 0n));
  assert.equal(zeroPersistentPushResult, zeroPersistentPushSource,
    "String.Internal.pushn zero changed persistent identity");
  assert.equal(host.readHeader(zeroPersistentPushSource).persistent, true,
    "String.Internal.pushn zero changed persistent ownership");

  const reusableLeft = stringInput(host, "abc");
  const reusableRight = stringInput(host, "d");
  const reusableRightHeader = host.readHeader(reusableRight);
  const reusableFrontier = instance.exports.fir_heap_frontier();
  const reusedAppend = append(reusableLeft, reusableRight);
  assert.equal(reusedAppend, reusableLeft,
    "String append must reuse an exclusive input with capacity");
  assert.equal(instance.exports.fir_heap_frontier(), reusableFrontier,
    "reused String append must not allocate");
  assert.equal(stringValue(host, reusedAppend), "abcd",
    "reused String append payload");
  assert.equal(host.readHeader(reusableRight).rc, reusableRightHeader.rc,
    "String append consumed its borrowed right input");

  const growthLeft = stringInput(host, "12345678");
  const growthRight = stringInput(host, "9");
  const grownAppend = append(growthLeft, growthRight);
  assert.notEqual(grownAppend, growthLeft,
    "full exclusive String did not grow");
  assert.equal(stringValue(host, grownAppend), "123456789",
    "grown String append payload");
  assert.equal(host.readHeader(growthLeft, false).live, false,
    "grown String append did not consume its exclusive input");
  const grownHeader = host.readHeader(grownAppend);
  assert.ok(grownHeader.bytes - 32 > grownHeader.aux1,
    "grown String did not retain spare capacity");
  const grownFrontier = instance.exports.fir_heap_frontier();
  const grownAgain = pushn(grownAppend, 0x21, naturalInput(host, 1n));
  assert.equal(grownAgain, grownAppend,
    "grown String did not reuse retained capacity");
  assert.equal(instance.exports.fir_heap_frontier(), grownFrontier,
    "String push within grown capacity allocated");
  assert.equal(stringValue(host, grownAgain), "123456789!",
    "String push within grown capacity payload");

  const sharedLeft = stringInput(host, "share");
  host.writeHeader(sharedLeft, { ...host.readHeader(sharedLeft), rc: 2 });
  const sharedRight = stringInput(host, "d");
  const sharedAppend = append(sharedLeft, sharedRight);
  assert.notEqual(sharedAppend, sharedLeft,
    "String append mutated a shared input");
  assert.equal(host.readHeader(sharedLeft).rc, 1,
    "String append did not consume one shared input reference");
  assert.equal(stringValue(host, sharedLeft), "share",
    "String append mutated a shared alias");
  assert.equal(stringValue(host, sharedAppend), "shared",
    "shared String append payload");
  assert.equal(host.readHeader(sharedRight).rc, 1,
    "shared String append consumed its borrowed right input");

  const sharedEmptyLeft = stringInput(host, "shared-empty");
  host.writeHeader(sharedEmptyLeft, {
    ...host.readHeader(sharedEmptyLeft), rc: 2,
  });
  const sharedEmptyAppend = append(
    sharedEmptyLeft, stringInput(host, ""));
  assert.notEqual(sharedEmptyAppend, sharedEmptyLeft,
    "String append retained a shared input for an empty suffix");
  assert.equal(host.readHeader(sharedEmptyLeft).rc, 1,
    "String append empty suffix did not consume one shared input reference");
  assert.equal(stringValue(host, sharedEmptyAppend), "shared-empty",
    "String append empty suffix payload");

  const selfAppendInput = stringInput(host, "self");
  host.writeHeader(selfAppendInput, {
    ...host.readHeader(selfAppendInput), rc: 2,
  });
  const selfAppendResult = append(selfAppendInput, selfAppendInput);
  assert.notEqual(selfAppendResult, selfAppendInput,
    "String self-append reused its aliased input");
  assert.equal(host.readHeader(selfAppendInput).rc, 1,
    "String self-append did not consume one owned input reference");
  assert.equal(stringValue(host, selfAppendResult), "selfself",
    "String self-append payload");

  const persistentLeft = stringInput(host, "fixed");
  host.markPersistentWord(persistentLeft);
  const persistentRight = stringInput(host, "!");
  const persistentAppend = append(persistentLeft, persistentRight);
  assert.notEqual(persistentAppend, persistentLeft,
    "String append mutated a persistent input");
  assert.equal(stringValue(host, persistentLeft), "fixed",
    "String append changed persistent source bytes");
  assert.equal(stringValue(host, persistentAppend), "fixed!",
    "persistent String append payload");
  assert.equal(host.readHeader(persistentLeft).persistent, true,
    "String append changed persistent source ownership");

  const sharedPushSource = stringInput(host, "copy");
  host.writeHeader(sharedPushSource, {
    ...host.readHeader(sharedPushSource), rc: 2,
  });
  const sharedPushResult = pushn(
    sharedPushSource, 0x21, naturalInput(host, 1n));
  assert.notEqual(sharedPushResult, sharedPushSource,
    "String.Internal.pushn mutated a shared input");
  assert.equal(host.readHeader(sharedPushSource).rc, 1,
    "String.Internal.pushn did not consume one shared input reference");
  assert.equal(stringValue(host, sharedPushSource), "copy",
    "String.Internal.pushn mutated a shared alias");
  assert.equal(stringValue(host, sharedPushResult), "copy!",
    "String.Internal.pushn shared payload");

  const persistentPushSource = stringInput(host, "fixed");
  host.markPersistentWord(persistentPushSource);
  const persistentPushResult = pushn(
    persistentPushSource, 0x21, naturalInput(host, 1n));
  assert.notEqual(persistentPushResult, persistentPushSource,
    "String.Internal.pushn mutated a persistent input");
  assert.equal(stringValue(host, persistentPushSource), "fixed",
    "String.Internal.pushn changed persistent source bytes");
  assert.equal(stringValue(host, persistentPushResult), "fixed!",
    "String.Internal.pushn persistent payload");

  let pushed = stringInput(host, "");
  pushed = pushn(pushed, 0x61, naturalInput(host, 1n));
  const pushCapacityFrontier = instance.exports.fir_heap_frontier();
  for (let index = 0; index < 7; index += 1) {
    const next = pushn(pushed, 0x61, naturalInput(host, 1n));
    assert.equal(next, pushed,
      `String push did not reuse capacity at step ${index}`);
    pushed = next;
  }
  assert.equal(instance.exports.fir_heap_frontier(), pushCapacityFrontier,
    "repeated String pushes within capacity allocated");
  assert.equal(stringValue(host, pushed), "aaaaaaaa",
    "repeated String push payload");

  assert.equal(stringValue(host,
    append(stringInput(host, "λ"), stringInput(host, "💩"))), "λ💩");
  if (publicAppend !== undefined) {
    assert.equal(stringValue(host,
      publicAppend(stringInput(host, "λ"), stringInput(host, "💩"))), "λ💩");
  }
  assert.equal(stringValue(host,
    pushn(stringInput(host, "x"), 0x1f4a9, naturalInput(host, 2n))),
  "x💩💩");
  assert.equal(stringValue(host,
    pushn(stringInput(host, ""), 0x03bb, naturalInput(host, 3n))),
  "λλλ");
  if (publicPush !== undefined) {
    assert.equal(stringValue(host,
      publicPush(stringInput(host, "x"), 0x1f4a9)), "x💩");
  }
  assert.equal(naturalValue(host,
    length(stringInput(host, "A💩λ"))), 3n);
  const ownedPosOfSource = stringInput(host, "A💩λ💩");
  assert.equal(naturalValue(host, posOf(ownedPosOfSource, 0x03bb)), 5n);
  assert.equal(host.readHeader(ownedPosOfSource, false).live, false,
    "String.Internal.posOf leaked its owned exclusive source string");
  if (contains !== undefined) {
    // Regression (FIR-BUG-wasm-none-string-contains-owned-leak):
    // String.Internal.contains owns its String parameter and must decrement it.
    const ownedContainsHit = stringInput(host, "A💩λ");
    assert.equal(contains(ownedContainsHit, 0x03bb), 1,
      "String.Internal.contains hit");
    assert.equal(host.readHeader(ownedContainsHit, false).live, false,
      "String.Internal.contains leaked its owned exclusive source string (hit)");

    const ownedContainsMiss = stringInput(host, "A💩λ");
    assert.equal(contains(ownedContainsMiss, 0x2603), 0,
      "String.Internal.contains miss");
    assert.equal(host.readHeader(ownedContainsMiss, false).live, false,
      "String.Internal.contains leaked its owned exclusive source string (miss)");

    const sharedContains = stringInput(host, "A💩λ");
    host.writeHeader(sharedContains, { ...host.readHeader(sharedContains), rc: 2 });
    assert.equal(contains(sharedContains, 0x03bb), 1,
      "String.Internal.contains shared hit");
    assert.equal(host.readHeader(sharedContains).rc, 1,
      "String.Internal.contains did not decrement shared source string");

    const persistentContains = stringInput(host, "A💩λ");
    host.markPersistentWord(persistentContains);
    assert.equal(contains(persistentContains, 0x03bb), 1,
      "String.Internal.contains persistent hit");
    assert.equal(host.readHeader(persistentContains).persistent, true,
      "String.Internal.contains altered persistent source string");
  }
  assert.equal(naturalValue(host,
    posOf(stringInput(host, "A💩λ💩"), 0x2603)), 11n);
  assert.equal(naturalValue(host,
    offsetOfPos(stringInput(host, "A💩λ"), naturalInput(host, 2n))), 2n);
  assert.equal(naturalValue(host,
    offsetOfPos(stringInput(host, "A💩λ"), naturalInput(host, 5n))), 2n);
  const ownedOffsetSource = stringInput(host, "A💩λ");
  const ownedOffsetPos = naturalInput(host, 0x100000000n);
  assert.equal(naturalValue(host,
    offsetOfPos(ownedOffsetSource, ownedOffsetPos)), 3n);
  assert.equal(host.readHeader(ownedOffsetSource, false).live, false,
    "String.Internal.offsetOfPos leaked its owned exclusive source string");
  assert.equal(host.readHeader(ownedOffsetPos, false).live, false,
    "String.Internal.offsetOfPos leaked its owned heap Nat position");
  assert.equal(host.taggedPayload(
    utf8ByteSize(stringInput(host, "A💩λ"))), 7n);
  assert.equal(stringValue(host,
    extract(
      stringInput(host, "A💩λB"),
      naturalInput(host, 1n),
      naturalInput(host, 7n))),
  "💩λ");
  assert.equal(stringValue(host,
    extract(
      stringInput(host, "A💩λB"),
      naturalInput(host, 2n),
      naturalInput(host, 7n))),
  "");
  assert.equal(stringValue(host,
    extract(
      stringInput(host, "A💩λB"),
      naturalInput(host, 1n),
      naturalInput(host, 2n))),
  "💩λB");
  const extractSource = stringInput(host, "hello world!");
  const dirtyReuse40 = stringInput(host, "12345678");
  assert.equal(host.readHeader(dirtyReuse40).bytes, 40);
  posOf(dirtyReuse40, 0x7a);
  assert.equal(host.readHeader(dirtyReuse40, false).live, false,
    "setup: 40B block must be released before extract reuse check");
  const reusedExtract40 = extract(
    extractSource, naturalInput(host, 0n), naturalInput(host, 1n));
  assert.equal(reusedExtract40, dirtyReuse40,
    "String.Internal.extract must reuse the released 40B free-list block");
  assert.equal(stringValue(host, reusedExtract40), "h");
  const bytes40 = new Uint8Array(host.buffer);
  for (let off = 33; off < 40; off += 1) {
    assert.equal(bytes40[reusedExtract40 + off], 0,
      `String.Internal.extract left non-zero padding at offset ${off} in reused 40B block`);
  }
  const dirtyReuse48 = stringInput(host, "1234567890abcdef");
  assert.equal(host.readHeader(dirtyReuse48).bytes, 48);
  posOf(dirtyReuse48, 0x7a);
  assert.equal(host.readHeader(dirtyReuse48, false).live, false,
    "setup: 48B block must be released before extract reuse check");
  const reusedExtract48 = extract(
    extractSource, naturalInput(host, 0n), naturalInput(host, 10n));
  assert.equal(reusedExtract48, dirtyReuse48,
    "String.Internal.extract must reuse the released 48B free-list block");
  assert.equal(stringValue(host, reusedExtract48), "hello worl");
  const bytes48 = new Uint8Array(host.buffer);
  for (let off = 42; off < 48; off += 1) {
    assert.equal(bytes48[reusedExtract48 + off], 0,
      `String.Internal.extract left non-zero padding at offset ${off} in reused 48B block`);
  }

  // Reuse of a dirty 40B block (with non-zero free-list link at +32) by append/pushn
  // must zero all spare capacity and alignment padding bytes [32 + byteLen .. 40).
  const appendLeftSrc = stringInput(host, "x");
  host.writeHeader(appendLeftSrc >>> 0, { ...host.readHeader(appendLeftSrc >>> 0), rc: 2 });
  const appendRightSrc = stringInput(host, "yz");
  const dirtyAppend40A = stringInput(host, "abcdefgh");
  const dirtyAppend40B = stringInput(host, "ijklmnop");
  assert.equal(host.readHeader(dirtyAppend40A).bytes, 40);
  assert.equal(host.readHeader(dirtyAppend40B).bytes, 40);
  posOf(dirtyAppend40A, 0x7a);
  posOf(dirtyAppend40B, 0x7a);
  const reusedAppend40 = append(appendLeftSrc, appendRightSrc);
  assert.equal(reusedAppend40, dirtyAppend40B,
    "String.Internal.append must reuse the released 40B free-list block");
  assert.equal(stringValue(host, reusedAppend40), "xyz");
  const appendBytes40 = new Uint8Array(host.buffer);
  for (let off = 35; off < 40; off += 1) {
    assert.equal(appendBytes40[reusedAppend40 + off], 0,
      `String.Internal.append left non-zero spare/padding byte at offset ${off} in reused 40B block`);
  }

  const pushnEmptySrc = stringInput(host, "");
  host.writeHeader(pushnEmptySrc >>> 0, { ...host.readHeader(pushnEmptySrc >>> 0), rc: 2 });
  const dirtyPushn40A = stringInput(host, "ABCDEFGH");
  const dirtyPushn40B = stringInput(host, "IJKLMNOP");
  posOf(dirtyPushn40A, 0x7a);
  posOf(dirtyPushn40B, 0x7a);
  const reusedPushn40 = pushn(pushnEmptySrc, 0x61, naturalInput(host, 1n));
  assert.equal(reusedPushn40, dirtyPushn40B,
    "String.Internal.pushn must reuse the released 40B free-list block");
  assert.equal(stringValue(host, reusedPushn40), "a");
  const pushnBytes40 = new Uint8Array(host.buffer);
  for (let off = 33; off < 40; off += 1) {
    assert.equal(pushnBytes40[reusedPushn40 + off], 0,
      `String.Internal.pushn left non-zero spare/padding byte at offset ${off} in reused 40B block`);
  }

  // Reuse of a dirty 48B block with odd length 5 (cap 10 -> 48B) exercises both
  // the 0-7 byte alignment loop [37..40) and the 8-byte i64.store loop [40..48).
  const appendLeft48 = stringInput(host, "a");
  host.writeHeader(appendLeft48 >>> 0, { ...host.readHeader(appendLeft48 >>> 0), rc: 2 });
  const appendRight48 = stringInput(host, "bcde");
  const dirtyAppend48A = stringInput(host, "0123456789abcdef");
  const dirtyAppend48B = stringInput(host, "fedcba9876543210");
  assert.equal(host.readHeader(dirtyAppend48B).bytes, 48);
  posOf(dirtyAppend48A, 0x7a);
  posOf(dirtyAppend48B, 0x7a);
  const reusedAppend48 = append(appendLeft48, appendRight48);
  assert.equal(reusedAppend48, dirtyAppend48B,
    "String.Internal.append (len 5, cap 10) must reuse the released 48B free-list block");
  assert.equal(stringValue(host, reusedAppend48), "abcde");
  const appendBytes48 = new Uint8Array(host.buffer);
  for (let off = 37; off < 48; off += 1) {
    assert.equal(appendBytes48[reusedAppend48 + off], 0,
      `String.Internal.append left non-zero spare/padding byte at offset ${off} in reused 48B block`);
  }
  assert.equal(naturalValue(host,
    next(stringInput(host, "A💩λ"), naturalInput(host, 1n))), 5n);
  assert.equal(naturalValue(host,
    next(stringInput(host, "A💩λ"), naturalInput(host, 2n))), 3n);
  assert.equal(naturalValue(host,
    next(stringInput(host, "A💩λ"), naturalInput(host, 7n))), 8n);
  assert.equal(naturalValue(host,
    next(
      stringInput(host, "A"),
      naturalInput(host, 0xffffffffn))), 0x100000000n);
  if (positionNext !== undefined) {
    assert.equal(naturalValue(host,
      positionNext(stringInput(host, "A💩λ"), naturalInput(host, 1n), 0)), 5n);
  }
  if (decodeChar !== undefined) {
    assert.equal(decodeChar(
      stringInput(host, "A💩λ"), naturalInput(host, 0n), 0), 0x41);
    assert.equal(decodeChar(
      stringInput(host, "A💩λ"), naturalInput(host, 1n), 0), 0x1f4a9);
    assert.equal(decodeChar(
      stringInput(host, "A💩λ"), naturalInput(host, 5n), 0), 0x03bb);
  }
  if (usizeRepr !== undefined) {
    for (const value of [
      0,
      1,
      9,
      10,
      307,
      99999999,
      100000000,
      0x7fffffff,
      0x80000000,
      0xffffffff,
    ]) {
      const ptr = usizeRepr(value);
      const expected = (value >>> 0).toString();
      assert.equal(stringValue(host, ptr), expected,
        `USize.repr(${value})`);
      const expectedBytes = expected.length <= 8 ? 40 : 48;
      assert.equal(host.readHeader(ptr).bytes, expectedBytes,
        `USize.repr(${value}) exact allocation bytes`);
    }
    const reprZero = usizeRepr(0);
    const selfAppendedRepr = append(reprZero, reprZero);
    assert.equal(stringValue(host, selfAppendedRepr), "00",
      "exclusive self-append on USize.repr payload");
    assert.ok(host.readHeader(selfAppendedRepr).bytes <= 32 + 2 * 2 + 24,
      "exclusive self-append on String exceeded 2x size bound");
  }
  if (ofList !== undefined) {
    const emptyList = charListInput(host, "");
    assert.equal(stringValue(host, ofList(emptyList.list)), "",
      "String.ofList empty payload");

    const unicodeList = charListInput(host, "Aλ💩𐍈");
    const unicodeResult = ofList(unicodeList.list);
    assert.equal(stringValue(host, unicodeResult), "Aλ💩𐍈",
      "String.ofList must preserve Unicode scalars");
    for (const node of unicodeList.nodes) {
      assert.equal(host.readHeader(node, false).live, false,
        "String.ofList must consume a unique List spine");
    }

    const sharedList = charListInput(host, "shared");
    const sharedHead = sharedList.list >>> 0;
    host.writeHeader(sharedHead, { ...host.readHeader(sharedHead), rc: 2 });
    assert.equal(stringValue(host, ofList(sharedList.list)), "shared",
      "String.ofList shared-spine payload");
    assert.equal(host.readHeader(sharedHead).rc, 1,
      "String.ofList must consume exactly one shared List reference");

    // Regression (FIR-BUG-wasm-none-list-consume-retain-before-release): a
    // unique node moves its tail. Retaining the tail first would freeze a count
    // that is exactly at the maximum, and the tail would never be freed.
    const MAX_EXACT_RC = 0x7fffffff;
    const fullTailList = charListInput(host, "xyz");
    const [fullLast, fullTail, fullHead] = fullTailList.nodes;
    host.writeHeader(fullTail,
      { ...host.readHeader(fullTail), rc: MAX_EXACT_RC });
    synchronize(host);
    assert.equal(stringValue(host, ofList(fullTailList.list)), "xyz",
      "String.ofList payload with a shared tail");
    assert.equal(host.readHeader(fullHead, false).live, false,
      "String.ofList must free the unique node before a shared tail");
    assert.equal(host.readHeader(fullTail).rc, MAX_EXACT_RC - 1,
      "String.ofList must not freeze a tail at the maximum exact count");
    assert.equal(host.readHeader(fullLast).rc, 1,
      "String.ofList must only borrow the nodes behind a shared one");
    host.writeHeader(fullTail, { ...host.readHeader(fullTail), rc: 1 });
    synchronize(host);
    assert.equal(stringValue(host, ofList(fullTail | 0)), "yz",
      "String.ofList must leave a shared tail usable");
    for (const node of [fullTail, fullLast]) {
      assert.equal(host.readHeader(node, false).live, false,
        "the last owner of a shared tail must free it");
    }

    const persistentList = charListInput(host, "p");
    host.markPersistentWord(persistentList.list);
    assert.equal(stringValue(host, ofList(persistentList.list)), "p",
      "String.ofList persistent-spine payload");
    assert.equal(host.readHeader(persistentList.list).persistent, true,
      "String.ofList changed persistent List ownership");

    // Regression (FIR-BUG-wasm-none-require-list-cons-exact-allocation-trap):
    // List.cons reusing a larger freed block (allocationBytes = 56 >= 40) must
    // succeed in String.ofList; undersized (allocationBytes = 32 < 40) must trap.
    synchronize(host);
    const oversizedNode = host.allocate(1, 24, {
      aux0: 1,
      aux1: 2,
      aux2: 0,
      aux3: 0,
    });
    assert.equal(host.readHeader(oversizedNode).bytes, 56);
    host.writeWordSlot(oversizedNode + 32,
      host.box({ scalar: "uint32" }, [0x03bb]) >>> 0);
    host.writeWordSlot(oversizedNode + 36, host.encodeImmediate(0n));
    synchronize(host);
    assert.equal(stringValue(host, ofList(oversizedNode | 0)), "λ",
      "String.ofList rejected List.cons in a larger (> 40B) reused block");
    assert.equal(host.readHeader(oversizedNode, false).live, false,
      "String.ofList did not consume oversized unique List.cons node");

    synchronize(host);
    const undersizedNode = host.allocate(1, 0, {
      aux0: 1,
      aux1: 2,
      aux2: 0,
      aux3: 0,
    });
    assert.equal(host.readHeader(undersizedNode).bytes, 32);
    synchronize(host);
    expectTrap(() => ofList(undersizedNode | 0),
      "String.ofList must still trap on undersized (< 40B) List.cons");
  }

  expectTrap(() =>
    pushn(stringInput(host, ""), 0x110000, naturalInput(host, 1n)),
  "out-of-range Unicode scalar must trap");
  if (decodeChar !== undefined) {
    expectTrap(() =>
      decodeChar(stringInput(host, "A"), naturalInput(host, 1n), 0),
    "past-end String.decodeChar must trap");
  }
  const malformed = stringInput(host, "bad") >>> 0;
  new DataView(host.memory.buffer).setUint32(malformed + 16, 99, true);
  expectTrap(() => length(malformed),
    "malformed concrete String marker must trap");
  assert.notEqual(instance.exports.fir_heap_frontier() >>> 0, 0xffffffff,
    "non-OOM String validation traps must not mark frontier with 0xFFFFFFFF");

  if (instance.exports.resident_string_empty_literal !== undefined) {
    assert.equal(stringValue(host,
      exported(instance, "resident_string_empty_literal")()), "");
    assert.equal(stringValue(host,
      exported(instance, "resident_string_unicode_literal")()), "λ\n");
  }

  // String size-overflow OOM traps must mark frontier 0xFFFFFFFF and recover via rewind.
  const oomSource1 = stringInput(host, "a");
  const oomSource2 = stringInput(host, "a");
  const oomSource3 = stringInput(host, "");
  const oomSource4 = stringInput(host, "");
  const oomCountMulti = naturalInput(host, 1n << 64n);
  const oomCountHi = naturalInput(host, 0x100000000n);
  const oomCount2p31 = naturalInput(host, 0x80000000n);
  const oomCountScaled = naturalInput(host, 0x40000000n);
  const recoveryLeft = stringInput(host, "ok");
  const recoveryRight = stringInput(host, "!");
  const savedOomFrontier = instance.exports.fir_heap_frontier() >>> 0;
  expectTrap(() => pushn(oomSource1, 0x61, oomCountHi),
    "String.Internal.pushn(2^32) must trap OOM");
  assert.equal(instance.exports.fir_heap_frontier() >>> 0, 0xffffffff,
    "String.Internal.pushn(2^32) OOM must mark frontier with 0xFFFFFFFF");
  instance.exports.fir_heap_rewind(savedOomFrontier);
  assert.equal(instance.exports.fir_heap_frontier() >>> 0, savedOomFrontier,
    "String OOM rewind did not restore saved frontier");
  expectTrap(() => pushn(oomSource4, 0x61, oomCount2p31),
    "String.Internal.pushn(2^31) must trap OOM at maxContainerBytes limit");
  assert.equal(instance.exports.fir_heap_frontier() >>> 0, 0xffffffff,
    "String.Internal.pushn(2^31) OOM must mark frontier with 0xFFFFFFFF");
  instance.exports.fir_heap_rewind(savedOomFrontier);
  expectTrap(() => pushn(oomSource2, 0x1f4a9, oomCountScaled),
    "String.Internal.pushn(2^30, 4-byte UTF-8) must trap OOM");
  assert.equal(instance.exports.fir_heap_frontier() >>> 0, 0xffffffff,
    "String.Internal.pushn scaled-width OOM must mark frontier with 0xFFFFFFFF");
  instance.exports.fir_heap_rewind(savedOomFrontier);
  expectTrap(() => pushn(oomSource3, 0x61, oomCountMulti),
    "String.Internal.pushn(2^64) must trap OOM");
  assert.equal(instance.exports.fir_heap_frontier() >>> 0, 0xffffffff,
    "multi-limb pushn OOM must mark the frontier");
  instance.exports.fir_heap_rewind(savedOomFrontier);
  assert.equal(stringValue(host, append(recoveryLeft, recoveryRight)), "ok!",
    "String allocation after OOM rewind failed");

  return "PASS zero-import Wasm-resident UTF-8 String prettyM operations";
}

export async function checkFetchedResidentString(artifactUrl) {
  const [moduleResponse, descriptorResponse] = await Promise.all([
    fetch(artifactUrl),
    fetch(`${artifactUrl}.json`),
  ]);
  assert.ok(moduleResponse.ok,
    `failed to fetch resident String module: HTTP ${moduleResponse.status}`);
  assert.ok(descriptorResponse.ok,
    `failed to fetch resident String descriptor: HTTP ${descriptorResponse.status}`);
  return checkResidentString({
    bytes: await moduleResponse.arrayBuffer(),
    manifest: await descriptorResponse.json(),
  });
}
