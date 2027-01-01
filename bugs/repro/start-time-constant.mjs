// Reproduction of FIR-BUG-wasm-none-start-time-constants.md. Run from the repository root.
import fs from "node:fs";
import { PanicReportReader } from "../../integration/talos/artifact/panic-report-reader.mjs";

const input = ".deps/start-time-constant/";
const module = new WebAssembly.Module(fs.readFileSync(input + "f.wasm"));
const { exports } = new WebAssembly.Instance(module, {});
const reader = new PanicReportReader(exports, JSON.parse(fs.readFileSync(input + "reports.json")));
const reports = () => JSON.stringify(reader.drain().messages.map((m) => new TextDecoder().decode(m)));

console.log("instantiated, reports", reports());
// A small Nat is returned as 2n + 1.
for (const x of [5, 0, 0]) console.log(`f ${x} = ${exports.f(x) >>> 1}, reports ${reports()}`);
