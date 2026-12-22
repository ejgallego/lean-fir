import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import {
  copyFileSync,
  mkdirSync,
  readFileSync,
  realpathSync,
  writeFileSync,
} from "node:fs";
import { createHash } from "node:crypto";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { publishImmutablePackage } from
  "../package-tools/immutable-package.mjs";
import { resolveBinaryenTool } from "../../tooling/binaryen-resolver.mjs";

import {
  ILLUMINATE_PLAYER_ADAPTER_API_VERSION,
  ILLUMINATE_PLAYER_INPUT_LAYOUT_VERSION,
  ILLUMINATE_PLAYER_OWNERSHIP_VERSION,
  ILLUMINATE_PLAYER_RUNTIME_VERSION,
} from "./illuminate-player-browser-adapter.mjs";

const directory = dirname(fileURLToPath(import.meta.url));
const firRoot = realpathSync(join(directory, "../.."));
const illuminateRoot = realpathSync(process.env.ILLUMINATE_ROOT ??
  join(directory, ".illuminate"));
const buildDirectory = join(directory, "_build");
const baseStem = join(buildDirectory, "illuminate-player-base.wasm");
const generatedStem = join(buildDirectory, "illuminate-player-resident.wasm");
const completeStem = join(buildDirectory, "illuminate-player-complete.wasm");
const externalRuntimeDirectory = join(firRoot, "integration/wasm-runtime");
const closedModuleOptimizer = join(externalRuntimeDirectory,
  "optimize-closed-module.mjs");
const wasmOpt = resolveBinaryenTool("wasm-opt", { repoRoot: firRoot });
const expectedIlluminateSource = Object.freeze(JSON.parse(readFileSync(
  join(directory, "illuminate-source.json"), "utf8")));
const illuminateSourceFiles = [
  "src/Illuminate/Animation/Types.lean",
  "src/Illuminate/Animation/Player.lean",
  "src/Illuminate/Animation/FirLive.lean",
];
const expectedClosure = Object.freeze({
  finalLcnfDeclarations: 212,
  finalLcnfDeclarationSha256:
    "3f00817eae0edfe1f904cba1812353e2015c818a5f2c2092506d9ccc6f062a75",
  retainedSourceFunctions: 168,
  retainedSourceFunctionSha256:
    "478fe708cf0d20544de518c183d3c6781eb2485e974ba951b44b33909077ed4a",
  residentHelpers: 303,
  residentHelperSha256:
    "2e0c11e4ed893bf974116928129d8feab088a3f7ae8874733135eea8359c2ed4",
  baseWasmBytes: 34004,
  completeWasmBytes: 41996,
  completeWasmSha256:
    "5075f0910fab9a105e0e10c47c7a178ccf5e946ff0a85d36c28a3bb8c1c6bd82",
});
const outputNames = [
  "BUILD.json",
  "illuminate-player-browser-adapter.mjs",
  "illuminate-player.wasm",
  "illuminate-player.wasm.json",
  "smoke.mjs",
];

function run(command, args, options = {}) {
  return execFileSync(command, args, {
    cwd: directory,
    encoding: "utf8",
    stdio: options.capture ? ["ignore", "pipe", "inherit"] : "inherit",
  });
}

function capture(command, args) {
  return run(command, args, { capture: true }).trim();
}

function assertExpectedIlluminateSource() {
  assert.equal(capture("git", ["-C", illuminateRoot, "rev-parse", "HEAD"]),
    expectedIlluminateSource.revision,
    "Illuminate source revision does not match illuminate-source.json");
  assert.equal(capture("git", ["-C", illuminateRoot, "status", "--porcelain"]),
    "", "Illuminate source checkout must be clean");
}

function sha256(value) {
  return createHash("sha256").update(value).digest("hex");
}

function sourceFileState(root, path) {
  const tracked = capture("git", ["-C", root, "ls-files", "--", path]) === path;
  return {
    path,
    tracked,
    status: capture("git", ["-C", root, "status", "--porcelain", "--", path]) ||
      "clean",
    sha256: sha256(readFileSync(join(root, path))),
  };
}

function sourceState(root, relevantFiles = []) {
  return {
    commit: capture("git", ["-C", root, "rev-parse", "HEAD"]),
    dirty: capture("git", ["-C", root, "status", "--porcelain"]) !== "",
    relevantFiles: relevantFiles.map((path) => sourceFileState(root, path)),
  };
}

function sourceDeclarations(text) {
  return text.split("\n")
    .filter((line) => line.startsWith("def "))
    .map((line) => line.slice(4).split(/\s/, 1)[0]);
}

assertExpectedIlluminateSource();
const fir = sourceState(firRoot);
assert.equal(fir.dirty, false, "FIR checkout must be clean for immutable publication");
mkdirSync(buildDirectory, { recursive: true });
run("lake", [
  "--keep-toolchain",
  "--reconfigure",
  `-KilluminateRoot=${illuminateRoot}`,
  "build",
  "illuminatePlayerArtifact",
  "+IlluminateFirNative.CapturedFull:olean",
]);
run(join(directory, ".lake/build/bin/illuminatePlayerArtifact"), [
  "full", "IlluminateFirNative.CapturedFull", "full",
]);
run(process.execPath, [closedModuleOptimizer, generatedStem, completeStem]);

const wasm = readFileSync(completeStem);
const frontierWasm = readFileSync(generatedStem);
const baseWasm = readFileSync(baseStem);
const module = new WebAssembly.Module(wasm);
const imports = WebAssembly.Module.imports(module);
const frontierImports = WebAssembly.Module.imports(
  new WebAssembly.Module(frontierWasm));
const sourceCompiledDeclarations = Object.freeze([
  "Float.ofNat",
  "Float.ofScientific",
]);
const residentInstance = new WebAssembly.Instance(module, {});
const heapBase = Number(residentInstance.exports.fir_heap_frontier());
const residentRuntime = Object.freeze({
  version: ILLUMINATE_PLAYER_RUNTIME_VERSION,
  provider: "none",
  sourceCompiledDeclarations,
  externalDeclarations: Object.freeze([]),
  heapBase,
});
const descriptor = {
  ...JSON.parse(readFileSync(`${generatedStem}.json`, "utf8")),
  imports: [],
  completeRuntime: true,
  residentRuntime,
};
const descriptorBytes = Buffer.from(`${JSON.stringify(descriptor)}\n`);
writeFileSync(`${completeStem}.json`, descriptorBytes);
const inventory = JSON.parse(readFileSync(`${generatedStem}.inventory.json`,
  "utf8"));
const lcnf = readFileSync(`${generatedStem}.lcnf`, "utf8");
const exports = WebAssembly.Module.exports(module);
const functionImports = imports.filter((item) => item.kind === "function");
const memoryImports = imports.filter((item) => item.kind === "memory");
const functionExports = exports.filter((item) => item.kind === "function")
  .map((item) => item.name);
const memoryExports = exports.filter((item) => item.kind === "memory")
  .map((item) => item.name);
const declarations = sourceDeclarations(lcnf);
for (const declaration of sourceCompiledDeclarations) {
  assert(declarations.includes(declaration),
    `Illuminate source closure omitted ${declaration}`);
}
const wasmHash = sha256(wasm);
const adapterBytes = readFileSync(join(directory,
  "illuminate-player-browser-adapter.mjs"));
const smokeBytes = readFileSync(join(directory, "package-smoke.mjs"));
const illuminate = sourceState(illuminateRoot, illuminateSourceFiles);
const leanToolchain = readFileSync(join(directory, "lean-toolchain"), "utf8")
  .trim();
const leanVersion = capture("lake", ["--keep-toolchain", "env", "lean",
  "--version"]);

assert.deepEqual(imports, []);
assert.deepEqual(descriptor.imports, []);
assert.deepEqual(frontierImports, []);
assert.equal(heapBase, 1024);
assert.equal(memoryExports.includes("memory"), true);
assert.equal(functionExports.includes(descriptor.entry), true);
assert.deepEqual(functionExports, [
  "Illuminate.AnimationPlayer.initialLive",
  "Illuminate.AnimationPlayer.transitionLive",
  "fir_heap_frontier",
  "fir_heap_set_frontier",
  "fir_heap_rewind",
  "fir_heap_alloc",
]);
assert.deepEqual(inventory.publicFunctions, functionExports);
assert.equal(inventory.functions.length,
  inventory.sourceFunctions.length + inventory.residentHelpers.length);
assert.equal(inventory.internalFunctions.length,
  inventory.functions.length - functionExports.length);
assert.equal(descriptor.sourceEntry,
  "Illuminate.AnimationPlayer.initialLive");
assert.deepEqual(descriptor.params, ["object"]);
assert.equal(descriptor.result, "object");
assert.deepEqual(inventory.publicSignatures.find((entry) =>
  entry.name === "Illuminate.AnimationPlayer.initialLive"), {
  name: "Illuminate.AnimationPlayer.initialLive",
  params: ["object"],
  results: ["object"],
});
assert.deepEqual(inventory.publicSignatures.find((entry) =>
  entry.name === "Illuminate.AnimationPlayer.transitionLive"), {
  name: "Illuminate.AnimationPlayer.transitionLive",
  params: ["object", "object", "tobject"],
  results: ["object"],
});
assert.equal(inventory.lazyCacheInitializers, 0);
assert.equal(inventory.residentGlobals, 1);
assert.equal(inventory.runtimeOperations, 0);
assert.equal(declarations.length, expectedClosure.finalLcnfDeclarations,
  "Illuminate final-LCNF source declaration inventory changed");
assert.equal(sha256(JSON.stringify(declarations)),
  expectedClosure.finalLcnfDeclarationSha256,
  "Illuminate final-LCNF declaration names changed");
assert.equal(inventory.sourceFunctions.length,
  expectedClosure.retainedSourceFunctions);
assert.equal(sha256(JSON.stringify(inventory.sourceFunctions)),
  expectedClosure.retainedSourceFunctionSha256,
  "Illuminate retained source-function inventory changed");
assert.equal(inventory.residentHelpers.length, expectedClosure.residentHelpers);
assert.equal(sha256(JSON.stringify(inventory.residentHelpers)),
  expectedClosure.residentHelperSha256,
  "Illuminate resident-helper inventory changed");
assert.equal(baseWasm.byteLength, expectedClosure.baseWasmBytes,
  "Illuminate base Wasm size changed");
assert.equal(wasm.byteLength, expectedClosure.completeWasmBytes,
  "Illuminate complete-runtime Wasm size changed");
assert.equal(wasmHash, expectedClosure.completeWasmSha256,
  "Illuminate complete-runtime Wasm bytes changed");

const build = {
  schemaVersion: "fir.illuminate-player.build/v2",
  sources: { fir, illuminate },
  toolchain: {
    leanToolchain,
    leanVersion,
    binaryenVersion: capture(wasmOpt, ["--version"]),
    closedModuleOptimizerSha256:
      sha256(readFileSync(closedModuleOptimizer)),
  },
  entries: [
    {
      sourceName: "Illuminate.AnimationPlayer.initialLive",
      exportName: "Illuminate.AnimationPlayer.initialLive",
      parameters: [
        { name: "animation", lean: "PlayerAnimation", fir: "object" },
      ],
      result: { lean: "Except String LiveTransition", fir: "object" },
    },
    {
      sourceName: "Illuminate.AnimationPlayer.transitionLive",
      exportName: "Illuminate.AnimationPlayer.transitionLive",
      parameters: [
        { name: "animation", lean: "PlayerAnimation", fir: "object" },
        { name: "state", lean: "PlayerState", fir: "object" },
        { name: "event", lean: "PlayerEvent", fir: "tobject" },
      ],
      result: { lean: "LiveTransition", fir: "object" },
    },
  ],
  wasm: {
    file: "illuminate-player.wasm",
    byteLength: wasm.byteLength,
    sha256: wasmHash,
    base: {
      byteLength: baseWasm.byteLength,
      sha256: sha256(baseWasm),
    },
    frontier: {
      byteLength: frontierWasm.byteLength,
      sha256: sha256(frontierWasm),
      imports: frontierImports,
    },
    functionImportCount: functionImports.length,
    memoryImportCount: memoryImports.length,
    memoryOwner: "module",
    memoryExports,
    functionExportCount: functionExports.length,
  },
  capabilities: {
    completeRuntime: {
      version: "fir.illuminate-player.complete-runtime/v2",
      selfContained: true,
      unresolvedRuntimeOperations: [],
      residentRuntime,
    },
    browserAdapter: {
      apiVersion: ILLUMINATE_PLAYER_ADAPTER_API_VERSION,
      methods: ["createPlayer", "dispatch", "disposePlayer", "replayTrace"],
      phases: ["project", "animationEncode", "eventEncode", "execute",
        "decode", "rewind"],
      timing: {
        creation: ["instantiateMs", "projectMs", "animationEncodeMs",
          "stateSlotMs", "executeMs", "decodeMs", "rewindMs", "totalMs"],
        dispatch: ["encodeMs", "executeMs", "decodeMs", "rewindMs", "totalMs"],
        intervals: "non-overlapping; totalMs is independently measured",
      },
      result: "copied normalized FrameAction plus Lean-computed scheduleNextFrame",
    },
    inputLayout: {
      version: ILLUMINATE_PLAYER_INPUT_LAYOUT_VERSION,
      leanType: "Illuminate.AnimationPlayer.PlayerAnimation",
      projection: "compact browser animation projected once per player",
      svg: "segment sync SVG is omitted and never transferred",
      naturals: "validated once as uint32-safe JavaScript integers and retained as Lean Nat",
      floatBoundary: "IEEE-754 binary64, little-endian, bit-exact",
      events: ["advance", "pause", "seek", "playTo", "loopAt", "tick"],
    },
    ownership: {
      version: ILLUMINATE_PLAYER_OWNERSHIP_VERSION,
      memoryOwner: "Wasm module",
      instance: "one Wasm instance per opaque player; one shared compiled WebAssembly.Module",
      animation: "measured once, encoded into one exact contiguous resident reservation, and retained as a recursively persistent graph below the checkpoint",
      animationAllocation: "one fir_heap_alloc call followed by adapter-local object suballocation; diagnostics retain logical object and physical allocator-call counts",
      state: "retained in a fixed persistent Wasm slot below the checkpoint; never exposed or re-encoded from application JavaScript",
      scratch: "event and transition graphs are cleared and rewound after every dispatch",
      roots: "lazy-cache globals disabled; allocator frontier is the only mutable heap root",
      output: "decoded JavaScript copy; no raw address escapes the adapter",
      failure: "execution/decoding/rewind failure poisons and drops the player instance",
      reclamation: "disposePlayer invalidates the handle and drops its Wasm instance",
      repeatedCalls: "every successful dispatch restores the exact persistent checkpoint",
    },
  },
  runtime: {
    sourceDeclarationCount: declarations.length,
    sourceDeclarations: declarations,
    sourceDeclarationSha256: sha256(JSON.stringify(declarations)),
    functionCount: inventory.functions.length,
    publicFunctions: functionExports,
    internalFunctionCount: inventory.internalFunctions.length,
    retainedSourceFunctionCount: inventory.sourceFunctions.length,
    retainedSourceFunctions: inventory.sourceFunctions,
    retainedSourceFunctionSha256:
      sha256(JSON.stringify(inventory.sourceFunctions)),
    residentHelperCount: inventory.residentHelpers.length,
    residentHelpers: inventory.residentHelpers,
    residentHelperSha256: sha256(JSON.stringify(inventory.residentHelpers)),
    lazyCacheInitializerCount: inventory.lazyCacheInitializers,
    residentGlobalCount: inventory.residentGlobals,
    unresolvedRuntimeOperationCount: inventory.runtimeOperations,
    helperFamilies: [
      "object projections and scalar projections",
      "module-owned allocation and scalar stores",
      "constructors, setters, increments, releases, and cache setters",
      "small and big Nat operations",
      "source-compiled upstream Float.ofNat and Float.ofScientific",
      "Float subtraction, division, multiplication, comparison, round, and toUInt64",
      "Array allocation, size/usize, Nat/USize reads, and push",
      "USize comparison and addition",
      "Nat.mod and bounded Nat.shiftRight",
      "resident UTF-8 string literals",
    ],
    capturedSourceSpecializations: inventory.sourceFunctions.filter((name) =>
      name.includes(".spec_")),
  },
};

const buildBytes = Buffer.from(`${JSON.stringify(build, null, 2)}\n`);
const packageFingerprint = sha256(Buffer.concat([
  wasm, descriptorBytes, adapterBytes, buildBytes, smokeBytes,
]));
const packageId = `${fir.commit.slice(0, 12)}-${illuminate.commit.slice(0, 12)}-` +
  packageFingerprint.slice(0, 20);
const packages = join(buildDirectory, "illuminate-player-packages");
const { directory: destination } = publishImmutablePackage({
  packagesDirectory: packages,
  packageId,
  outputNames,
  currentLink: join(buildDirectory, "illuminate-player-current"),
  populate(staging) {
    copyFileSync(completeStem, join(staging, "illuminate-player.wasm"));
    writeFileSync(join(staging, "illuminate-player.wasm.json"), descriptorBytes);
    writeFileSync(join(staging, "illuminate-player-browser-adapter.mjs"), adapterBytes);
    writeFileSync(join(staging, "smoke.mjs"), smokeBytes);
    writeFileSync(join(staging, "BUILD.json"), buildBytes);
  },
  validate(staging) {
    execFileSync(process.execPath, ["smoke.mjs"], { cwd: staging, stdio: "inherit" });
  },
});
console.log(JSON.stringify({
  ok: true,
  packageId,
  directory: destination,
  wasmBytes: wasm.byteLength,
  wasmSha256: wasmHash,
  functionImports: functionImports.length,
  memoryImports: memoryImports.length,
  sourceDeclarations: declarations.length,
  publicFunctions: functionExports.length,
  internalFunctions: inventory.internalFunctions.length,
  residentHelpers: inventory.residentHelpers.length,
}));
