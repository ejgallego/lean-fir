import { spawnSync } from "node:child_process";
import fs from "node:fs";
import { join, resolve } from "node:path";
import { checkPanicSource } from "./resident-panic-source-client.mjs";

const [directory, ...extra] = process.argv.slice(2);
if (directory === undefined || extra.length !== 0) {
  throw new Error("usage: node run-resident-panic-source.mjs DIRECTORY\n" +
    "Runs panic-source-native there and records its results for the browser.");
}

const env = { ...process.env, LEAN_BACKTRACE: "0" };
delete env.LEAN_ABORT_ON_PANIC;
const recorded = {};
function native(...args) {
  const run = spawnSync(resolve(directory, "panic-source-native"), args, { env });
  if (run.status !== 0) throw new Error(`native ${args.join(" ")} failed`);
  const output = run.stdout.toString("utf8");
  recorded[args.join(" ")] = { output, messages: run.stderr.toString("hex") };
  return { output, messages: new Uint8Array(run.stderr) };
}

const recording = join(directory, "panic-source-native.json");
fs.rmSync(recording, { force: true });
console.log(await checkPanicSource(
  async (name) => fs.readFileSync(join(directory, name)), native));
fs.writeFileSync(recording, JSON.stringify(recorded));
