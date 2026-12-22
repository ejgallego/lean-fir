import { spawnSync } from "node:child_process";
import fs from "node:fs";
import { resolve } from "node:path";
import { checkReportingPanics, checkTrappingPanics } from
  "./resident-panic-source-client.mjs";

const [nativePath, trappingPath, manifestPath, ...reportingPaths] =
  process.argv.slice(2);
if (reportingPaths.length === 0) {
  throw new Error("usage: node run-resident-panic-source.mjs " +
    "NATIVE TRAPPING.wasm MANIFEST.json REPORTING.wasm...");
}

const env = { ...process.env, LEAN_BACKTRACE: "0" };
delete env.LEAN_ABORT_ON_PANIC;
function native(...args) {
  const run = spawnSync(resolve(nativePath), args, { env });
  if (run.status !== 0) throw new Error(`native ${args.join(" ")} failed`);
  return { output: run.stdout.toString("utf8"), messages: run.stderr };
}

const { panicReport } = JSON.parse(fs.readFileSync(manifestPath, "utf8"));
await checkTrappingPanics(fs.readFileSync(trappingPath), native);
for (const path of reportingPaths) {
  await checkReportingPanics(fs.readFileSync(path), panicReport, native);
}
console.log("PASS source panics match native Lean with reports and trap without");
