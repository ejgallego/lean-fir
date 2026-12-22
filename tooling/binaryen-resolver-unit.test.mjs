import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import {
  chmodSync,
  copyFileSync,
  mkdirSync,
  realpathSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import test from "node:test";

import {
  PINNED_BINARYEN_REVISION,
  resolveBinaryenDir,
  resolveBinaryenTool,
} from "./binaryen-resolver.mjs";
import { makeToolingTemporaryDirectory } from "./worktree-temp.mjs";

const toolingDirectory = dirname(fileURLToPath(import.meta.url));
const firRoot = resolve(toolingDirectory, "..");
const resolverScript = join(firRoot, "scripts/fir-binaryen-dir.sh");
const pinsSource = join(firRoot, "integration/lcnf-c-wasm/toolchain-pins.sh");
const pinnedEmsdkCommit = "a620cf1d71c62dfdfbb0c01fe0a371e2af2dda6c";

function writeStubTool(dir, name, version = PINNED_BINARYEN_REVISION, mode = 0o755) {
  mkdirSync(dir, { recursive: true });
  const path = join(dir, name);
  const body = `#!/usr/bin/env bash
if [[ "\${1:-}" == "--version" ]]; then
  printf '%s %s\\n' ${JSON.stringify(name)} ${JSON.stringify(version)}
  exit 0
fi
exit 0
`;
  writeFileSync(path, body, { mode });
  chmodSync(path, mode);
  return path;
}

function withFixture(run) {
  const root = makeToolingTemporaryDirectory("binaryen-resolver-unit-");
  const repoRoot = join(root, "repo");
  const sharedRoot = join(root, "shared-emsdk-cache");
  const pinsDir = join(repoRoot, "integration/lcnf-c-wasm");
  mkdirSync(pinsDir, { recursive: true });
  copyFileSync(pinsSource, join(pinsDir, "toolchain-pins.sh"));
  const cleanEnv = { ...process.env };
  delete cleanEnv.FIR_BINARYEN_DIR;
  delete cleanEnv.FIR_LCNF_C_WASM_DEPS;
  try {
    return run({ root, repoRoot, sharedRoot, cleanEnv });
  } finally {
    // Restore write bits on any read-only test directories before cleanup.
    try {
      const sharedBin = join(sharedRoot, pinnedEmsdkCommit, "upstream/bin");
      chmodSync(sharedBin, 0o700);
      chmodSync(dirname(sharedBin), 0o700);
      chmodSync(dirname(dirname(sharedBin)), 0o700);
    } catch {
      // Ignore if test did not create read-only shared cache dirs.
    }
    rmSync(root, { recursive: true, force: true });
  }
}

test("explicit FIR_BINARYEN_DIR wins over FIR_LCNF_C_WASM_DEPS, shared cache, and repo fallback", () =>
  withFixture(({ root, repoRoot, sharedRoot, cleanEnv }) => {
    const overrideDir = join(root, "override-bin");
    const depsRoot = join(root, "explicit-deps");
    const depsBin = join(depsRoot, "emsdk/upstream/bin");
    const sharedDir = join(sharedRoot, pinnedEmsdkCommit, "upstream/bin");
    const fallbackDir = join(repoRoot, ".deps/lcnf-c-wasm/emsdk/upstream/bin");
    for (const dir of [overrideDir, depsBin, sharedDir, fallbackDir]) {
      writeStubTool(dir, "wasm-opt");
      writeStubTool(dir, "wasm-merge");
    }

    const resolved = resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      requiredTools: ["wasm-opt", "wasm-merge"],
      env: {
        ...cleanEnv,
        FIR_BINARYEN_DIR: overrideDir,
        FIR_LCNF_C_WASM_DEPS: depsRoot,
      },
    });
    assert.equal(resolved, realpathSync(overrideDir));

    const toolPath = resolveBinaryenTool("wasm-merge", {
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: {
        ...cleanEnv,
        FIR_BINARYEN_DIR: overrideDir,
        FIR_LCNF_C_WASM_DEPS: depsRoot,
      },
    });
    assert.equal(toolPath, join(realpathSync(overrideDir), "wasm-merge"));
  }));

test("explicit nonempty FIR_LCNF_C_WASM_DEPS wins over shared cache and repo fallback, while empty falls through", () =>
  withFixture(({ root, repoRoot, sharedRoot, cleanEnv }) => {
    const depsRoot = join(root, "explicit-deps");
    const depsBin = join(depsRoot, "emsdk/upstream/bin");
    const sharedDir = join(sharedRoot, pinnedEmsdkCommit, "upstream/bin");
    const fallbackDir = join(repoRoot, ".deps/lcnf-c-wasm/emsdk/upstream/bin");
    for (const dir of [depsBin, sharedDir, fallbackDir]) {
      writeStubTool(dir, "wasm-opt");
      writeStubTool(dir, "wasm-as");
    }

    const fromDeps = resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      requiredTools: ["wasm-opt", "wasm-as"],
      env: { ...cleanEnv, FIR_LCNF_C_WASM_DEPS: depsRoot },
    });
    assert.equal(fromDeps, realpathSync(depsBin));

    const toolFromDeps = resolveBinaryenTool("wasm-as", {
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: { ...cleanEnv, FIR_LCNF_C_WASM_DEPS: depsRoot },
    });
    assert.equal(toolFromDeps, join(realpathSync(depsBin), "wasm-as"));

    // Empty FIR_LCNF_C_WASM_DEPS falls through to automatic discovery (matching setup-emscripten.sh).
    const fromEmptyDeps = resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      requiredTools: ["wasm-opt", "wasm-as"],
      env: { ...cleanEnv, FIR_LCNF_C_WASM_DEPS: "" },
    });
    assert.equal(fromEmptyDeps, realpathSync(sharedDir));
  }));

test("bad explicit FIR_LCNF_C_WASM_DEPS fails closed without falling back", () =>
  withFixture(({ root, repoRoot, sharedRoot, cleanEnv }) => {
    const fallbackDir = join(repoRoot, ".deps/lcnf-c-wasm/emsdk/upstream/bin");
    writeStubTool(fallbackDir, "wasm-opt");

    // Nonexistent deps root.
    assert.throws(() => resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: { ...cleanEnv, FIR_LCNF_C_WASM_DEPS: join(root, "missing-deps") },
    }), /missing lcnf-c-wasm dependency root \(FIR_LCNF_C_WASM_DEPS\)/);

    // Regular file as deps root.
    const regularFile = join(root, "deps-file");
    writeFileSync(regularFile, "x\n");
    assert.throws(() => resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: { ...cleanEnv, FIR_LCNF_C_WASM_DEPS: regularFile },
    }), /missing lcnf-c-wasm dependency root \(FIR_LCNF_C_WASM_DEPS\)/);

    // Existing deps root missing emsdk/upstream/bin.
    const emptyDeps = join(root, "empty-deps");
    mkdirSync(emptyDeps, { recursive: true });
    assert.throws(() => resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: { ...cleanEnv, FIR_LCNF_C_WASM_DEPS: emptyDeps },
    }), /missing pinned Binaryen directory \(FIR_LCNF_C_WASM_DEPS\)/);

    // Existing deps root with wrong Binaryen revision.
    const wrongDeps = join(root, "wrong-deps");
    writeStubTool(join(wrongDeps, "emsdk/upstream/bin"), "wasm-opt", "version 127 (wrong)");
    assert.throws(() => resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: { ...cleanEnv, FIR_LCNF_C_WASM_DEPS: wrongDeps },
    }), /Binaryen revision mismatch \(FIR_LCNF_C_WASM_DEPS\)/);
  }));

test("explicit FIR_BINARYEN_DIR fails closed on empty, missing, file, non-executable, missing-tool, and wrong-version paths", () =>
  withFixture(({ root, repoRoot, sharedRoot, cleanEnv }) => {
    const fallbackDir = join(repoRoot, ".deps/lcnf-c-wasm/emsdk/upstream/bin");
    writeStubTool(fallbackDir, "wasm-opt");
    writeStubTool(fallbackDir, "wasm-as");

    // Empty override must fail closed instead of falling back.
    assert.throws(() => resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: { ...cleanEnv, FIR_BINARYEN_DIR: "" },
    }), /FIR_BINARYEN_DIR is set but empty/);

    // Nonexistent directory must fail closed.
    assert.throws(() => resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: { ...cleanEnv, FIR_BINARYEN_DIR: join(root, "does-not-exist") },
    }), /missing pinned Binaryen directory \(FIR_BINARYEN_DIR\)/);

    // Regular file instead of directory must fail closed.
    const regularFile = join(root, "not-a-dir");
    writeFileSync(regularFile, "x\n");
    assert.throws(() => resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: { ...cleanEnv, FIR_BINARYEN_DIR: regularFile },
    }), /missing pinned Binaryen directory \(FIR_BINARYEN_DIR\)/);

    // Non-executable tool must fail closed.
    const nonExecDir = join(root, "non-exec");
    writeStubTool(nonExecDir, "wasm-opt", PINNED_BINARYEN_REVISION, 0o644);
    assert.throws(() => resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: { ...cleanEnv, FIR_BINARYEN_DIR: nonExecDir },
    }), /missing executable pinned Binaryen tool \(FIR_BINARYEN_DIR\)/);

    // Missing one required tool must fail closed.
    const partialDir = join(root, "partial");
    writeStubTool(partialDir, "wasm-opt");
    assert.throws(() => resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      requiredTools: ["wasm-opt", "wasm-as"],
      env: { ...cleanEnv, FIR_BINARYEN_DIR: partialDir },
    }), /missing executable pinned Binaryen tool \(FIR_BINARYEN_DIR\).*wasm-as/);

    // Wrong Binaryen revision must fail closed without falling back.
    const wrongVersionDir = join(root, "wrong-version");
    writeStubTool(wrongVersionDir, "wasm-opt", "version 127 (wrong)");
    assert.throws(() => resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: { ...cleanEnv, FIR_BINARYEN_DIR: wrongVersionDir },
    }), /Binaryen revision mismatch \(FIR_BINARYEN_DIR\)/);
  }));

test("read-only shared emsdk cache resolves before repo fallback without mutating it", () =>
  withFixture(({ repoRoot, sharedRoot, cleanEnv }) => {
    const sharedDir = join(sharedRoot, pinnedEmsdkCommit, "upstream/bin");
    const fallbackDir = join(repoRoot, ".deps/lcnf-c-wasm/emsdk/upstream/bin");
    writeStubTool(sharedDir, "wasm-opt");
    writeStubTool(fallbackDir, "wasm-opt");
    chmodSync(sharedDir, 0o555);
    chmodSync(dirname(sharedDir), 0o555);
    chmodSync(dirname(dirname(sharedDir)), 0o555);

    const resolved = resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: cleanEnv,
    });
    assert.equal(resolved, realpathSync(sharedDir));
  }));

test("corrupt shared emsdk cache fails closed instead of silently falling back", () =>
  withFixture(({ repoRoot, sharedRoot, cleanEnv }) => {
    const sharedDir = join(sharedRoot, pinnedEmsdkCommit, "upstream/bin");
    const fallbackDir = join(repoRoot, ".deps/lcnf-c-wasm/emsdk/upstream/bin");
    writeStubTool(sharedDir, "wasm-opt", "version 126 (stale)");
    writeStubTool(fallbackDir, "wasm-opt");

    assert.throws(() => resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: cleanEnv,
    }), /Binaryen revision mismatch \(shared emsdk cache\)/);
  }));

test("repo fallback resolves when override and shared cache are absent, and fails cleanly when missing", () =>
  withFixture(({ repoRoot, sharedRoot, cleanEnv }) => {
    assert.throws(() => resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      env: cleanEnv,
    }), /missing pinned Binaryen directory \(repo fallback\)/);

    const fallbackDir = join(repoRoot, ".deps/lcnf-c-wasm/emsdk/upstream/bin");
    writeStubTool(fallbackDir, "wasm-opt");
    writeStubTool(fallbackDir, "wasm-dis");

    const resolved = resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      requiredTools: ["wasm-opt", "wasm-dis"],
      env: cleanEnv,
    });
    assert.equal(resolved, realpathSync(fallbackDir));

    // Direct CLI invocation agrees with Node wrapper.
    const cliResolved = execFileSync("bash", [
      resolverScript,
      "--repo-root", repoRoot,
      "--shared-cache-root", sharedRoot,
      "--tool", "wasm-opt",
      "--tool", "wasm-dis",
    ], { env: cleanEnv, encoding: "utf8" }).trim();
    assert.equal(cliResolved, resolved);
  }));

test("rejects unsupported Binaryen tool names", () =>
  withFixture(({ repoRoot, sharedRoot, cleanEnv }) => {
    assert.throws(() => resolveBinaryenDir({
      repoRoot,
      sharedCacheRoot: sharedRoot,
      requiredTools: ["sh"],
      env: cleanEnv,
    }), /unsupported Binaryen tool: sh/);
  }));

test("git worktree discovers read-only shared emsdk cache from git common dir", () =>
  withFixture(({ root, cleanEnv }) => {
    const primary = join(root, "primary-repo");
    const worktree = join(root, "linked-worktree");
    mkdirSync(join(primary, "integration/lcnf-c-wasm"), { recursive: true });
    copyFileSync(pinsSource, join(primary, "integration/lcnf-c-wasm/toolchain-pins.sh"));
    const git = (cwd, args) => execFileSync("git", ["-C", cwd, ...args], {
      env: cleanEnv,
      encoding: "utf8",
      stdio: ["ignore", "pipe", "pipe"],
    });
    git(primary, ["init", "-q"]);
    git(primary, ["add", "."]);
    git(primary, ["-c", "user.name=FIR Test", "-c", "user.email=fir-test@example.invalid",
      "commit", "--no-gpg-sign", "-q", "-m", "init"]);
    git(primary, ["worktree", "add", "-q", "--detach", worktree, "HEAD"]);

    const sharedBin = join(primary, ".emsdk_cache", pinnedEmsdkCommit, "upstream/bin");
    writeStubTool(sharedBin, "wasm-opt");
    chmodSync(sharedBin, 0o555);
    try {
      const resolved = resolveBinaryenDir({
        repoRoot: worktree,
        env: cleanEnv,
      });
      assert.equal(resolved, realpathSync(sharedBin));
    } finally {
      chmodSync(sharedBin, 0o700);
    }
  }));

test("JS consumer optimize-closed-module honors FIR_LCNF_C_WASM_DEPS and fails closed on bad root", () =>
  withFixture(({ root, cleanEnv }) => {
    const depsRoot = join(root, "consumer-deps");
    const depsBin = join(depsRoot, "emsdk/upstream/bin");
    mkdirSync(depsBin, { recursive: true });
    const stubWasmOpt = join(depsBin, "wasm-opt");
    writeFileSync(stubWasmOpt, `#!/usr/bin/env bash
if [[ "\${1:-}" == "--version" ]]; then
  printf 'wasm-opt %s\\n' ${JSON.stringify(PINNED_BINARYEN_REVISION)}
  exit 0
fi
in=""
out=""
while (($# > 0)); do
  case "$1" in
    -o) out="$2"; shift 2 ;;
    -*) shift ;;
    *) in="$1"; shift ;;
  esac
done
cp "$in" "$out"
`, { mode: 0o755 });
    const input = join(root, "minimal.wasm");
    const output = join(root, "optimized.wasm");
    // Minimal valid empty WebAssembly module (magic + version 1).
    writeFileSync(input, Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]));
    const optimizer = join(firRoot, "integration/wasm-runtime/optimize-closed-module.mjs");

    execFileSync(process.execPath, [optimizer, input, output], {
      env: { ...cleanEnv, FIR_LCNF_C_WASM_DEPS: depsRoot },
      stdio: "pipe",
    });

    assert.throws(() => execFileSync(process.execPath, [optimizer, input, join(root, "bad.wasm")], {
      env: { ...cleanEnv, FIR_LCNF_C_WASM_DEPS: join(root, "missing-deps") },
      stdio: "pipe",
    }), (error) => error.stderr.toString().includes("FIR_LCNF_C_WASM_DEPS"));
  }));
