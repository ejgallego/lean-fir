import VersoBlueprint.PreviewManifest

/-! Compatibility for consolidated and redistributed multi-page sections. Native section
lookup owns the destination; these documents preserve their former public
paths without adding reading stops to the table of contents. -/

namespace FirBlueprint.Compatibility

open Informal.PreviewManifest

private def redirects : Array (String × String × String) := #[
  ("Mixed-ABI-preservation___-resident-linking-and-Wasm-bytes/One-execution-theorem-for-five-features",
    "../../find/?domain=Verso.Genre.Manual.section&name=unified-compilation",
    "Unified compilation and execution"),
  ("Formal-reference-catalog-_LPAR_W6_RPAR_/Source-and-graph-reading-boundaries",
    "../../find/?domain=Verso.Genre.Manual.section&name=w6-source-boundary",
    "Reading this catalog"),
  ("Source-and-evidence-boundaries",
    "../find/?domain=Verso.Genre.Manual.section&name=documentation-migration",
    "Reading source evidence"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem/A-call-that-must-return-to-its-caller",
    "../../find/?domain=Verso.Genre.Manual.section&name=retained-motivation",
    "Guarantees and scope"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem/Follow-the-initializer-through-its-actual-states",
    "../../find/?domain=Verso.Genre.Manual.section&name=worked-retained-initializer",
    "Worked correctness theorems"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem/From-a-selected-program-to-the-general-compiler-theorem",
    "../../find/?domain=Verso.Genre.Manual.section&name=retained-example-boundary",
    "Compiler proof"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem/From-one-step-to-an-executable-return",
    "../../find/?domain=Verso.Genre.Manual.section&name=w6-proof-mechanism",
    "Compiler proof"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem/How-the-initializer-proof-composes-its-local-steps",
    "../../find/?domain=Verso.Genre.Manual.section&name=retained-step-composition",
    "Worked correctness theorems"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem/Observations-and-the-representation-carried-through-a-call",
    "../../find/?domain=Verso.Genre.Manual.section&name=w6-rooted-relation",
    "Target refinement"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem/Publication-and-caller-resumption-are-separate-conclusions",
    "../../find/?domain=Verso.Genre.Manual.section&name=retained-publication-and-resumption",
    "Worked correctness theorems"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem/The-common-assumptions-of-the-two-local-theorems",
    "../../find/?domain=Verso.Genre.Manual.section&name=retained-local-assumptions",
    "Worked correctness theorems"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem/The-precise-successful-return-guarantee",
    "../../find/?domain=Verso.Genre.Manual.section&name=w6-notation",
    "Target refinement"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem/The-source-program-and-the-two-machines",
    "../../find/?domain=Verso.Genre.Manual.section&name=w6-machines",
    "Target refinement"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem/What-is-proved-and-what-remains-open",
    "../../find/?domain=Verso.Genre.Manual.section&name=w6-theorem-menu",
    "Compiler proof"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem/Why-fresh-region-separation-preserves-the-caller",
    "../../find/?domain=Verso.Genre.Manual.section&name=retained-fresh-separation",
    "Worked correctness theorems"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem/Why-these-invariants-are-needed",
    "../../find/?domain=Verso.Genre.Manual.section&name=w6-invariant-design",
    "Compiler proof"),
  ("The-compiler-argument___-from-a-concrete-call-to-a-theorem",
    "../find/?domain=Verso.Genre.Manual.section&name=compiler-argument",
    "Guarantees and scope")]

private def document (target title : String) : String :=
  let target := target.replace "&" "&amp;"
  "<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n" ++
    s!"<title>{title}</title>\n<meta http-equiv=\"refresh\" content=\"0; url={target}\">\n" ++
    s!"</head>\n<body><p>This section has moved to <a href=\"{target}\">{title}</a>.</p></body>\n</html>\n"

/-- Emit only former multi-page paths, after native pages and section lookup. -/
def emit : BlueprintExtraStep := fun prepared => do
  match prepared.mode with
  | .single => pure ()
  | .multi =>
    let output := prepared.config.destination / "html-multi"
    for (route, target, title) in redirects do
      -- Current native pages win. Files from an older build at these
      -- reserved paths can be replaced, so upgrading needs no manual cleanup.
      if prepared.state.externalTags.toArray.any (fun (_, link) =>
          link.path.relativeLink == route ++ "/") then
        throw <| IO.userError s!"compatibility redirect collides with a current native page: {route}"
      let directory := output / route
      let path := directory / "index.html"
      IO.FS.createDirAll directory
      IO.FS.writeFile path (document target title)

end FirBlueprint.Compatibility
