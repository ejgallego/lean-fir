function expect(condition, message) {
  if (!condition) {
    throw new Error(message);
  }
}

function equal(actual, expected, message) {
  expect(actual === expected,
    `${message}: expected ${expected}, got ${actual}`);
}

function exportedFunction(instance, name) {
  const value = instance.exports[name];
  expect(typeof value === "function", `${name} export is not callable`);
  return value;
}

function expectTrap(action, message) {
  try {
    action();
  } catch (error) {
    expect(error instanceof WebAssembly.RuntimeError,
      `${message}: expected WebAssembly.RuntimeError, got ${error}`);
    return;
  }
  throw new Error(`${message}: call unexpectedly returned`);
}

function writeFreedHeader(memory, address, bytes) {
  const view = new DataView(memory.buffer);
  [255, 0, 0, bytes, 0, 0, 0, 0].forEach((value, index) =>
    view.setUint32(address + 4 * index, value, true));
}

function capSingleMemoryPages(bytes, maxPages) {
  const input = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  const out = [...input.slice(0, 8)];
  let offset = 8;
  let patched = false;
  while (offset < input.length) {
    const sectionId = input[offset++];
    let size = 0;
    let shift = 0;
    const sizeStart = offset;
    while (true) {
      const byte = input[offset++];
      size |= (byte & 0x7f) << shift;
      if ((byte & 0x80) === 0) break;
      shift += 7;
    }
    const payload = input.slice(offset, offset + size);
    offset += size;
    if (sectionId === 5 && payload.length === 3 &&
        payload[0] === 1 && payload[1] === 0 && payload[2] === 1) {
      out.push(5, 4, 1, 1, 1, maxPages);
      patched = true;
    } else {
      out.push(sectionId, ...input.slice(sizeStart, offset));
    }
  }
  expect(patched, "failed to locate single-page memory section for OOM test");
  return new Uint8Array(out);
}

export async function checkResidentAllocator(bytes) {
  expect(WebAssembly.validate(bytes),
    "resident allocator module failed WebAssembly validation");
  const module = new WebAssembly.Module(bytes);
  expect(WebAssembly.Module.imports(module).length === 0,
    "resident allocator module retained an import");
  const { exports } = await WebAssembly.instantiate(module, {});
  const memory = exports.memory;
  expect(memory instanceof WebAssembly.Memory,
    "resident allocator memory export is missing");

  const frontier = exportedFunction({ exports }, "fir_heap_frontier");
  const setFrontier = exportedFunction({ exports }, "fir_heap_set_frontier");
  const rewind = exportedFunction({ exports }, "fir_heap_rewind");
  const allocate = exportedFunction({ exports }, "fir_heap_alloc");
  const recycle = exportedFunction({ exports }, "fir_heap_recycle");
  const store8 = exportedFunction({ exports }, "fir_heap_store8");
  const store16 = exportedFunction({ exports }, "fir_heap_store16");
  const store32 = exportedFunction({ exports }, "fir_heap_store32");
  const store64 = exportedFunction({ exports }, "fir_heap_store64");

  expect((frontier() >>> 0) === 1024,
    "resident allocator lost its heap-base initializer");
  const first = allocate(40) >>> 0;
  const second = allocate(40) >>> 0;
  expect(first === 1024 && second === 1064 && (frontier() >>> 0) === 1104,
    "resident allocator did not advance by aligned allocation sizes");

  store32(first, 0xdeadbeef);
  store64(first + 8, 0xfedcba9876543210n);
  store16(first + 16, 0xbeef);
  store8(first + 18, 0xab);
  let view = new DataView(memory.buffer);
  expect(view.getUint32(first, true) === 0xdeadbeef,
    "resident allocator raw 32-bit store drifted");
  expect(view.getBigUint64(first + 8, true) === 0xfedcba9876543210n,
    "resident allocator raw 64-bit store drifted");
  expect(view.getUint16(first + 16, true) === 0xbeef &&
      view.getUint8(first + 18) === 0xab,
  "resident allocator raw narrow stores drifted");

  for (const bytes of [0, 31, 33]) {
    expectTrap(() => allocate(bytes),
      `resident allocator accepted invalid allocation size ${bytes}`);
  }
  equal(frontier() >>> 0, 1104,
    "non-OOM invalid allocation size must not mark frontier with 0xFFFFFFFF");

  // Address wrap-around OOM must mark frontier 0xFFFFFFFF and allow rewind recovery.
  expectTrap(() => allocate(0xfffffff8),
    "resident allocator accepted an overflowing allocation");
  equal(frontier() >>> 0, 0xffffffff,
    "wrap-around OOM trap must mark resident frontier with 0xFFFFFFFF");
  expectTrap(() => allocate(40),
    "allocation after OOM mark without rewind must trap");
  equal(frontier() >>> 0, 0xffffffff,
    "post-OOM allocation trap must preserve 0xFFFFFFFF frontier mark");
  expectTrap(() => setFrontier(1104),
    "setFrontier must refuse to clear 0xFFFFFFFF OOM mark");
  expectTrap(() => rewind(memory.buffer.byteLength + 8),
    "post-OOM rewind accepted an address past linear memory");
  equal(frontier() >>> 0, 0xffffffff,
    "invalid rewind cleared the OOM marker");
  rewind(1104);
  equal(frontier() >>> 0, 1104,
    "rewind must recover from 0xFFFFFFFF OOM mark to saved frontier");
  const recoveredWrap = allocate(40) >>> 0;
  equal(recoveredWrap, 1104,
    "allocation after OOM rewind must resume at saved frontier");
  rewind(1104);
  equal(frontier() >>> 0, 1104,
    "failed allocation recovery did not restore baseline frontier");

  expectTrap(() => setFrontier(1023),
    "resident frontier setter accepted an address below heap base");
  expectTrap(() => setFrontier(1103),
    "resident frontier setter accepted an unaligned address");
  expectTrap(() => setFrontier(1096),
    "resident frontier setter rewound the heap");
  expectTrap(() => setFrontier(65536 + 8),
    "resident frontier setter accepted unavailable memory");
  expect((frontier() >>> 0) === 1104,
    "failed frontier update changed the resident frontier");

  setFrontier(65528);
  const crossing = allocate(40) >>> 0;
  expect(crossing === 65528 && (frontier() >>> 0) === 65568,
    "resident allocator returned the wrong page-crossing address");
  expect(memory.buffer.byteLength === 2 * 65536,
    "resident allocator did not grow memory across the page boundary");
  view = new DataView(memory.buffer);
  store32(crossing + 32, 0x12345678);
  expect(view.getUint32(crossing + 32, true) === 0x12345678,
    "resident allocator store failed after memory growth");
  expectTrap(() => store8(memory.buffer.byteLength, 1),
    "resident raw store did not preserve Wasm bounds traps");

  const { exports: reuse } = await WebAssembly.instantiate(module, {});
  const reuseFrontier = exportedFunction({ exports: reuse }, "fir_heap_frontier");
  const reuseAllocate = exportedFunction({ exports: reuse }, "fir_heap_alloc");
  const reuseRecycle = exportedFunction({ exports: reuse }, "fir_heap_recycle");
  const reuseRewind = exportedFunction({ exports: reuse }, "fir_heap_rewind");

  const exact = reuseAllocate(40) >>> 0;
  const exactEnd = reuseFrontier() >>> 0;
  writeFreedHeader(reuse.memory, exact, 40);
  reuseRecycle(exact);
  for (const offset of [16, 20, 24, 28]) {
    equal(new DataView(reuse.memory.buffer).getUint32(exact + offset, true), 0,
      `resident recycler changed canonical dead-header word ${offset}`);
  }
  equal(reuseAllocate(40) >>> 0, exact,
    "resident allocator did not reuse an exact-extent dead block");
  equal(reuseFrontier() >>> 0, exactEnd,
    "exact-extent reuse advanced the bump frontier");

  const headerOnly = reuseAllocate(32) >>> 0;
  writeFreedHeader(reuse.memory, headerOnly, 32);
  reuseRecycle(headerOnly);
  equal(reuseAllocate(32) >>> 0, headerOnly,
    "resident allocator did not reuse a header-only block");
  const headerOnlySecond = reuseAllocate(32) >>> 0;
  const headerOnlyEnd = reuseFrontier() >>> 0;
  for (const block of [headerOnly, headerOnlySecond]) {
    writeFreedHeader(reuse.memory, block, 32);
    reuseRecycle(block);
  }
  equal(new DataView(reuse.memory.buffer).getUint32(headerOnlySecond + 28, true),
    headerOnly, "resident recycler did not link through the last header word");
  equal(reuseAllocate(32) >>> 0, headerOnlySecond,
    "resident allocator did not reuse the head of a header-only chain");
  equal(reuseAllocate(32) >>> 0, headerOnly,
    "resident allocator did not reuse the tail of a header-only chain");
  equal(reuseFrontier() >>> 0, headerOnlyEnd,
    "header-only reuse advanced the bump frontier");

  const collision = reuseAllocate(2088) >>> 0;
  writeFreedHeader(reuse.memory, collision, 2088);
  reuseRecycle(collision);
  const mismatched = reuseAllocate(40) >>> 0;
  expect(mismatched !== collision,
    "resident allocator reused a hash-colliding extent");
  equal(reuseAllocate(2088) >>> 0, collision,
    "resident allocator lost an exact extent behind a hash collision");

  const retainedDead = reuseAllocate(40) >>> 0;
  writeFreedHeader(reuse.memory, retainedDead, 40);
  reuseRecycle(retainedDead);
  reuseAllocate(48);
  const checkpoint = reuseFrontier() >>> 0;
  reuseAllocate(40);
  reuseRewind(checkpoint);
  equal(reuseAllocate(40) >>> 0, checkpoint,
    "rewind retained a stale free-list address below its checkpoint");

  const live = reuseAllocate(40) >>> 0;
  writeFreedHeader(reuse.memory, live, 40);
  new DataView(reuse.memory.buffer).setUint32(live + 4, 2, true);
  expectTrap(() => reuseRecycle(live),
    "resident recycler accepted a live block");

  const noncanonical = reuseAllocate(40) >>> 0;
  writeFreedHeader(reuse.memory, noncanonical, 40);
  new DataView(reuse.memory.buffer).setUint32(noncanonical + 16, 1, true);
  expectTrap(() => reuseRecycle(noncanonical),
    "resident recycler accepted a noncanonical dead header");
  expect((reuseFrontier() >>> 0) !== 0xffffffff,
    "free-list / header corruption trap must not mark OOM frontier");

  // End-to-end memory.grow failure recovery cycle on a 2-page-capped heap:
  // fill heap -> OOM trap (frontier === 0xFFFFFFFF) -> rewind(saved) -> allocate again.
  const cappedBytes = capSingleMemoryPages(bytes, 2);
  expect(WebAssembly.validate(cappedBytes),
    "2-page-capped resident allocator failed WebAssembly validation");
  const cappedModule = new WebAssembly.Module(cappedBytes);
  const { exports: oom } = await WebAssembly.instantiate(cappedModule, {});
  const oomFrontier = exportedFunction({ exports: oom }, "fir_heap_frontier");
  const oomAllocate = exportedFunction({ exports: oom }, "fir_heap_alloc");
  const oomRewind = exportedFunction({ exports: oom }, "fir_heap_rewind");
  const savedBeforeFill = oomAllocate(40) >>> 0;
  equal(savedBeforeFill, 1024, "initial allocation on capped heap");
  const savedFrontier = oomFrontier() >>> 0;
  equal(savedFrontier, 1064, "saved frontier before filling capped heap");
  let oomTrapped = false;
  for (let step = 0; step < 64; step += 1) {
    try {
      oomAllocate(4096);
    } catch (error) {
      expect(error instanceof WebAssembly.RuntimeError,
        `expected WebAssembly.RuntimeError on memory.grow OOM, got ${error}`);
      oomTrapped = true;
      break;
    }
  }
  expect(oomTrapped, "filling 2-page-capped heap did not trigger memory.grow OOM trap");
  equal(oomFrontier() >>> 0, 0xffffffff,
    "memory.grow failure must mark frontier with 0xFFFFFFFF");
  oomRewind(savedFrontier);
  equal(oomFrontier() >>> 0, savedFrontier,
    "fir_heap_rewind(saved) did not restore frontier after memory.grow OOM");
  equal(oomAllocate(40) >>> 0, savedFrontier,
    "allocation after memory.grow OOM rewind did not succeed at saved frontier");

  return "PASS zero-import Wasm-resident allocator, frontier, growth, and raw stores";
}

export async function checkFetchedResidentAllocator(url) {
  const response = await fetch(url);
  expect(response.ok, `failed to fetch ${url}: HTTP ${response.status}`);
  return checkResidentAllocator(await response.arrayBuffer());
}
