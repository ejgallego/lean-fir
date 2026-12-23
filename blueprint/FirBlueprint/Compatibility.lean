import VersoBlueprint.PreviewManifest

/-! Compatibility redirects for historical FIR Blueprint section URLs.
Every target resolves to an active section tag in the reset FIR v2 Blueprint
so `check-site.py` validates 100% of generated redirects. -/

namespace FirBlueprint.Compatibility

open Informal.PreviewManifest

private def redirects : Array (String × String × String) := #[
  ("Mixed-ABI-preservation___-resident-linking-and-Wasm-bytes/One-execution-theorem-for-five-features",
    "../../find/?domain=Verso.Genre.Manual.section&name=unified-frontier",
    "Parallel Codex proof frontier"),
  ("Formal-reference-catalog-_LPAR_W6_RPAR_/Source-and-graph-reading-boundaries",
    "../../find/?domain=Verso.Genre.Manual.section&name=target-refinement",
    "Wasm32 lowering, structured Talos and binary round-trip"),
  ("Source-and-evidence-boundaries",
    "../find/?domain=Verso.Genre.Manual.section&name=proof-scope",
    "FRO boundary, trust audit and corpus coverage"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem",
    "../find/?domain=Verso.Genre.Manual.section&name=compiler-argument",
    "Guarantees, architecture and parallel proof roadmap")]

private def document (target title : String) : String :=
  let target := target.replace "&" "&amp;"
  "<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n" ++
    s!"<title>{title}</title>\n<meta http-equiv=\"refresh\" content=\"0; url={target}\">\n" ++
    s!"</head>\n<body><p>This section has moved to <a href=\"{target}\">{title}</a>.</p></body>\n</html>\n"

/-- Emit former multi-page paths, after native pages and section lookup. -/
def emit : BlueprintExtraStep := fun prepared => do
  match prepared.mode with
  | .single => pure ()
  | .multi =>
    let output := prepared.config.destination / "html-multi"
    for (route, target, title) in redirects do
      if prepared.state.externalTags.toArray.any (fun (_, link) =>
          link.path.relativeLink == route ++ "/") then
        throw <| IO.userError s!"compatibility redirect collides with a current native page: {route}"
      let directory := output / route
      let path := directory / "index.html"
      IO.FS.createDirAll directory
      IO.FS.writeFile path (document target title)

end FirBlueprint.Compatibility
