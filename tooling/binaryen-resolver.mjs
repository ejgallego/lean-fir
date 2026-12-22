import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const toolingDirectory = dirname(fileURLToPath(import.meta.url));
const defaultRepositoryRoot = resolve(toolingDirectory, "..");
const resolverScript = join(defaultRepositoryRoot, "scripts/fir-binaryen-dir.sh");

export const PINNED_BINARYEN_REVISION = execFileSync(
  "bash",
  [resolverScript, "--print-revision"],
  { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] },
).trim();
export const DEFAULT_REQUIRED_TOOLS = Object.freeze(["wasm-opt"]);

export function resolveBinaryenDir({
  repoRoot = defaultRepositoryRoot,
  env = process.env,
  requiredTools = DEFAULT_REQUIRED_TOOLS,
  sharedCacheRoot,
} = {}) {
  assert(Array.isArray(requiredTools) && requiredTools.length > 0,
    "requiredTools must be a non-empty array");
  const root = resolve(repoRoot);
  const args = [resolverScript, "--repo-root", root];
  if (sharedCacheRoot !== undefined) {
    args.push("--shared-cache-root", sharedCacheRoot);
  }
  for (const tool of requiredTools) {
    assert.equal(typeof tool, "string", "Binaryen tool name must be a string");
    args.push("--tool", tool);
  }
  try {
    return execFileSync("bash", args, {
      env,
      encoding: "utf8",
      stdio: ["ignore", "pipe", "pipe"],
    }).trim();
  } catch (error) {
    const detail = error.stderr?.toString("utf8").trim() || error.message;
    throw new Error(detail);
  }
}

export function resolveBinaryenTool(tool, options = {}) {
  assert.equal(typeof tool, "string", "Binaryen tool name must be a string");
  const directory = resolveBinaryenDir({ ...options, requiredTools: [tool] });
  return join(directory, tool);
}
