import { SemanticHost } from "../../../scripts/wasm_semantic_host.mjs";
import { checkPrettyFormatModule } from "./check-pretty-format-module.mjs";
import { fetchModuleArtifact } from "./module-client.mjs";
import { semanticFormatExternalRegistry } from "./semantic-format-external-registry.mjs";

/** Fetch and run prettyM using only browser/worker-compatible dependencies. */
export async function checkFetchedPrettyFormat(artifactUrl) {
  const host = new SemanticHost(undefined, semanticFormatExternalRegistry);
  const artifact = await fetchModuleArtifact(artifactUrl, { host });
  return checkPrettyFormatModule(artifact);
}
