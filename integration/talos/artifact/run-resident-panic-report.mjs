import fs from "node:fs";
import { checkResidentPanicReport } from "./resident-panic-report-client.mjs";

const [variant, path, manifestPath = `${path}.json`] = process.argv.slice(2);
if (path === undefined) {
  throw new Error("usage: node run-resident-panic-report.mjs " +
    "plain|empty|cache|libm PATH.wasm [MANIFEST.json]");
}

const { panicReport } = JSON.parse(fs.readFileSync(manifestPath, "utf8"));
await checkResidentPanicReport(variant, fs.readFileSync(path), panicReport);
console.log(`PASS resident panic report range (${variant})`);
