import { readFileSync } from "node:fs";
import { join } from "node:path";

const dir = process.argv[2] || ".deps/repro/direct-exported-lazy-constant";
const cases = JSON.parse(readFileSync(join(dir, "manifest.json"), "utf8"));

function readPanicReports(memBuf, reportStart) {
  const view = new DataView(memBuf);
  const used = view.getUint32(reportStart, true);
  const overflow = view.getUint32(reportStart + 4, true);
  const endOffset = 8 + used;
  if (endOffset > 65544 || overflow > 1) {
    throw new Error(`malformed panic report header used=${used} overflow=${overflow}`);
  }
  const dec = new TextDecoder("utf-8", { fatal: true });
  const reports = [];
  let off = 8;
  while (off < endOffset) {
    const len = view.getUint32(reportStart + off, true);
    off += 4;
    reports.push(dec.decode(new Uint8Array(memBuf, reportStart + off, len)));
    off += len;
  }
  return { reports, overflow: overflow !== 0 };
}

let failures = 0;
for (const c of cases) {
  const bytes = readFileSync(join(dir, c.wasm));
  const inst = new WebAssembly.Instance(new WebAssembly.Module(bytes), {});
  const results = [];
  let trapped = null;

  for (let i = 0; i < c.calls.length; i++) {
    const call = c.calls[i];
    const args = call.args.map(a => a.k === "u32" ? (a.v | 0) : results[a.i]);
    try {
      results.push(inst.exports[call.export](...args));
    } catch (e) {
      trapped = { atCall: i, msg: String(e) };
      break;
    }
  }

  const { reports, overflow } = readPanicReports(inst.exports.memory.buffer, c.reportStart);
  const src = c.source;
  let mismatch = null;

  if (src.k !== "terminates") {
    mismatch = `expected Source to terminate, got ${JSON.stringify(src)}`;
  } else if (trapped) {
    mismatch = `binary trapped at call ${trapped.atCall} (${trapped.msg}), while Source terminated`;
  } else if (overflow) {
    mismatch = `binary panic report buffer overflowed`;
  } else if (JSON.stringify(reports) !== JSON.stringify(src.rep)) {
    mismatch = `reports mismatch: binary=${JSON.stringify(reports)} vs source=${JSON.stringify(src.rep)}`;
  } else {
    for (let i = 0; i < src.results.length; i++) {
      const sv = src.results[i];
      if (sv.k === "scalar") {
        const got = BigInt(results[i] >>> 0);
        const want = BigInt(sv.bits);
        if (got !== want) {
          mismatch = `call ${i} scalar mismatch: binary=${got} vs source=${want}`;
          break;
        }
      }
    }
  }

  if (mismatch) {
    failures++;
    console.error(`FAIL ${c.id} (slots=${JSON.stringify(c.slots)}): ${mismatch}`);
  } else {
    console.log(`PASS ${c.id} (slots=${JSON.stringify(c.slots)}, reports=${JSON.stringify(reports)})`);
  }
}

if (failures > 0) {
  console.error(`\nReproduced ${failures} failure(s) against Spec.`);
  process.exit(1);
}
console.log("\nAll cases match Spec.");
