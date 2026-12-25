#!/usr/bin/env node
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { instantiateFirModule, sha256Hex } from "../wasm-runtime/fir-wasm-runtime.mjs";
import { IN_REPO_EXAMPLES } from "./registry.mjs";

const here = dirname(fileURLToPath(import.meta.url));
const repoRoot = resolve(here, "../..");
const defaultOutDir = join(repoRoot, ".deps/examples-build");

function parseArgs(argv) {
  const opts = {
    only: null,
    noBuild: false,
    outDir: defaultOutDir,
    json: false,
  };
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (a === "--only") opts.only = argv[++i].split(",").filter(Boolean);
    else if (a === "--no-build") opts.noBuild = true;
    else if (a === "--out-dir") opts.outDir = resolve(argv[++i]);
    else if (a === "--json") opts.json = true;
    else if (a === "--list") {
      for (const ex of IN_REPO_EXAMPLES) {
        console.log(`${ex.id}\t${ex.runtimeMode}\tmaxImports=${ex.maxFrontierImports}\t${ex.description}`);
      }
      process.exit(0);
    } else {
      throw new Error(`unknown argument: ${a}`);
    }
  }
  return opts;
}

function buildExamples(selected, outDir) {
  mkdirSync(outDir, { recursive: true });
  const cacheDir = join(outDir, "modcache");
  const lakeTargets = ["moduleLink", ...selected.map((e) => e.entryModule)];
  execFileSync("lake", ["build", ...lakeTargets], {
    cwd: here,
    stdio: "inherit",
    env: process.env,
  });
  const irDirs = `${join(here, ".lake/build/ir")},${join(repoRoot, ".lake/build/ir")}`;
  for (const ex of selected) {
    const outWasm = join(outDir, ex.wasmName);
    execFileSync(
      "lake",
      [
        "env",
        ".lake/build/bin/moduleLink",
        ex.entryModule,
        ex.entryName,
        irDirs,
        outWasm,
        cacheDir,
        here,
        repoRoot,
      ],
      { cwd: here, stdio: "inherit", env: process.env },
    );
  }
}

async function runExample(ex, outDir) {
  const wasmPath = join(outDir, ex.wasmName);
  assert(existsSync(wasmPath), `missing compiled wasm ${wasmPath} (run without --no-build)`);
  const wasmBytes = readFileSync(wasmPath);
  const rtOpsPath = `${wasmPath}.rt-ops.json`;
  const manifestPath = `${wasmPath}.manifest.json`;
  const rtOps = existsSync(rtOpsPath) ? JSON.parse(readFileSync(rtOpsPath, "utf8")) : [];
  const manifest = existsSync(manifestPath) ? JSON.parse(readFileSync(manifestPath, "utf8")) : null;

  const allowFrontierShims = ex.runtimeMode === "diagnostic-frontier";
  const fir = await instantiateFirModule(wasmBytes, {
    allowFrontierShims,
    allowUninvokedImportTraps: allowFrontierShims,
    expectedMaxFrontierImports: allowFrontierShims ? ex.maxFrontierImports : 0,
    rtOps,
  });

  const verification = await ex.verify(fir);
  const declaredImports = fir.imports.map((i) => `${i.module}.${i.name}`);
  const dynamicCalls = Object.entries(fir.frontierCallCounts).sort((a, b) => b[1] - a[1]);

  return {
    id: ex.id,
    status: "PASS",
    runtimeMode: fir.zeroImport ? "zero-import" : "diagnostic-frontier",
    wasmBytes: wasmBytes.byteLength,
    wasmSha256: sha256Hex(wasmBytes).slice(0, 16),
    localDecls: manifest?.localDecls ?? null,
    wasmFunctions: manifest?.wasmFunctions ?? null,
    declaredFrontierImports: declaredImports.length,
    declaredImportList: declaredImports,
    dynamicallyInvokedImports: dynamicCalls.length,
    dynamicImportCallCounts: Object.fromEntries(dynamicCalls),
    casesPassed: verification.casesPassed,
    results: verification.results,
  };
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  const selected = opts.only
    ? IN_REPO_EXAMPLES.filter((e) => opts.only.includes(e.id))
    : IN_REPO_EXAMPLES;
  assert(selected.length > 0, `no examples matched --only ${opts.only?.join(",")}`);

  if (!opts.noBuild) {
    buildExamples(selected, opts.outDir);
  }

  const report = [];
  for (const ex of selected) {
    report.push(await runExample(ex, opts.outDir));
  }

  if (opts.json) {
    console.log(JSON.stringify({ status: "PASS", examples: report }, null, 2));
  } else {
    for (const r of report) {
      console.log(
        `PASS ${r.id.padEnd(22)} ${(r.wasmBytes / 1024).toFixed(1).padStart(7)} KB  fns=${String(r.wasmFunctions ?? "?").padStart(5)}  mode=${r.runtimeMode.padEnd(19)}  imports=${String(r.declaredFrontierImports).padStart(2)} (dyn=${r.dynamicallyInvokedImports})  cases=${r.casesPassed}`,
      );
    }
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
