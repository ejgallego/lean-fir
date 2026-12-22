/**
 * Host reader for the panic report range of a FIR module.
 *
 * The descriptor is the JSON form of `ResidentPanicReport.Descriptor`, which
 * also documents the header and record format. Drain at every return or trap,
 * and before the first call when only that call's messages are wanted. The
 * host must not call into the module while a drain is running.
 */
export const PANIC_REPORT_VERSION = "fir.panic-report/v1";

const HEADER_BYTES = 8;
const RECORD_HEADER_BYTES = 4;
const ALIGNMENT = 8;

function expect(condition, message) {
  if (!condition) throw new Error(`panic reports: ${message}`);
}

function alignedAddress(value) {
  return Number.isSafeInteger(value) && value >= 0 && value % ALIGNMENT === 0;
}

export class PanicReportReader {
  #memory;
  #start;
  #byteLength;
  #reset;
  #overflowed = false;

  /** Fails unless this instance supports the reporting format read here. */
  constructor(exports, descriptor) {
    expect(descriptor !== undefined && descriptor !== null,
      "the module does not describe a report range");
    const { version, memoryExport, start, byteLength, resetExport } = descriptor;
    expect(version === PANIC_REPORT_VERSION, `unsupported version ${version}`);
    const memory = exports[memoryExport];
    expect(memory instanceof WebAssembly.Memory,
      `missing memory export ${memoryExport}`);
    expect(alignedAddress(start) && alignedAddress(byteLength) &&
      byteLength >= HEADER_BYTES, "malformed range");
    const end = start + byteLength;
    expect(end <= memory.buffer.byteLength, "range exceeds initial memory");
    if (exports.fir_heap_frontier !== undefined) {
      expect(end <= exports.fir_heap_frontier() >>> 0,
        "range is not reserved below the heap");
    }
    expect(typeof exports[resetExport] === "function",
      `missing reset export ${resetExport}`);
    this.#memory = memory;
    this.#start = start;
    this.#byteLength = byteLength;
    this.#reset = exports[resetExport];
  }

  /** Whether any drain so far found the overflow flag set. */
  get overflowed() {
    return this.#overflowed;
  }

  /**
   * Copy out the messages reported since the last drain, as byte arrays, then
   * reset the range. `overflow` means that later messages were dropped. A
   * malformed range throws and is left as it was.
   */
  drain() {
    // Growth detaches earlier buffers, so the view is never kept.
    const view = new DataView(this.#memory.buffer, this.#start, this.#byteLength);
    const used = view.getUint32(0, true);
    const flag = view.getUint32(4, true);
    const end = HEADER_BYTES + used;
    expect(end <= this.#byteLength && flag <= 1, "malformed header");
    const messages = [];
    let offset = HEADER_BYTES;
    while (offset < end) {
      expect(end - offset >= RECORD_HEADER_BYTES, "truncated record");
      const length = view.getUint32(offset, true);
      offset += RECORD_HEADER_BYTES;
      expect(length <= end - offset, "truncated record");
      messages.push(new Uint8Array(
        this.#memory.buffer, this.#start + offset, length).slice());
      offset += length;
    }
    this.#reset();
    const overflow = flag === 1;
    this.#overflowed ||= overflow;
    return { messages, overflow };
  }
}
