import assert from "node:assert/strict";

import { checkPrettyFormatModule } from "./check-pretty-format-module.mjs";
import { loadModuleArtifact } from "./node-module-client.mjs";
import { semanticFormatExternalRegistry } from "./semantic-format-external-registry.mjs";

const artifactPath = process.argv[2];
assert.ok(artifactPath, "usage: node call-pretty-format.mjs ARTIFACT.wasm");

const artifact = await loadModuleArtifact(artifactPath, {
  externalRegistry: semanticFormatExternalRegistry,
});
console.log(checkPrettyFormatModule(artifact));
