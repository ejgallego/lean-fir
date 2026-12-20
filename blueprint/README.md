# FIR compiler correctness Blueprint

This native paper states the guarantee and scope, defines the source machine
and its effects, then develops target refinement, worked correctness theorems
and the selected-program route toward a general compiler theorem. Start with
the [introduction](FirBlueprint/Chapters/Introduction.lean), then
[the source machine](FirBlueprint/Chapters/SourceMachine.lean) and
[execution](FirBlueprint/Chapters/SourceExecution.lean). The
[formal catalog](FirBlueprint/Chapters/W6.lean), invariants and evidence chapters
serve as technical appendices.

## Build

From the FIR root:

```sh
make blueprint
```

This prepares the worktree-local Talos overlay and builds
`blueprint/_out/site/html-multi/index.html`. VBP checks preview references
during generation. FIR then reads the program-instance queue and checks local
links and fragment targets in the generated site. The pinned toolchain
and manifests define its environment. For direct Lake commands, follow the
cache and scratch policy in [AGENTS.md](../AGENTS.md) and run from `blueprint/`.

The rendered reader entry is “Guarantees, scope and proof strategy”. The [supporting-evidence section](FirBlueprint/Chapters/ProofScope.lean)
identifies dated audits and reproduction guides; this README and the checkout's
`AGENTS.md` provide operational instructions.
The build also generates source snapshots captured from associated module
paths during this build, including the Talos overlay, so declaration links
work without a published Git revision or a path into ignored working state.
On a source page, use the ¶ link beside a declaration to share a bookmark that
follows it when lines move within the same module. The numbered links and
range links still identify positions in the displayed snapshot.

The [VBP manual at the pinned package revision](https://github.com/leanprover/verso-blueprint/blob/189045ecf6dd76d45d5324c1aeb46c9965dee837/doc/MANUAL.md)
and `lake exe vbp --help` document CLI and authoring features. A user-local
Codex skill is optional; it is not a contributor prerequisite.

## FIR authoring and review

`make blueprint-targets` compiles and audits every target module
under `FirBlueprint/Targets/` except the explicit draft `FirBlueprint.Targets.Admission`.
The audit allows only `propext`, `Classical.choice` and
`Quot.sound`. The same target runs the [Nat.add pipeline and trust checks](Tests/NatAddPipeline.lean),
[source and host controls](Tests/PapSource.lean),
[ownership across two applications](Tests/EnlargedClosure.lean),
[relocation tests](Tests/RelocatedEntry.lean) and a
[closure captured by the Lean compiler](Tests/CapturedClosureEntry.lean).
It also checks [resumption at every fuel cut](Tests/ClosureRc.lean),
[mixed projection returns](Tests/ClosureProjection.lean),
[object annotations](Tests/ObjectBoundary.lean),
[target selection under filtering and pruning](Tests/PapTargets.lean) and
[paid promotion, exhaustion and ordered effects](Tests/RootedPaidExternal.lean).
CI runs these checks after building the Blueprint. To check the
draft too, run `python3 scripts/audit_blueprint_axioms.py --build --all-targets`
from the repository root. This stricter check should fail while the specification
and admission holes remain open.

The [proof policy and contribution chapter](FirBlueprint/Chapters/Contribution.lean)
owns the FIR-specific rules, reviewed statement identity, retained assumptions
and contribution packet. Its “Mathematical homes and formal associations”
section covers canonical definitions, reference kinds and conceptual coverage
review. Draft targets live in `FirBlueprint/Targets/`;
production modules must never import them.

Follow [AGENTS.md](../AGENTS.md) for file ownership, coordination and integration.
The standing FIR root owns integration and package pins; W6 reviews its
mathematical claims. Source, trust and artifact evidence remain with their
production definitions and owner-maintained audits. The Blueprint distinguishes
checked associations, rough obligations and explicitly dated source evidence.

## Proof swarms and retirement

From the root, use a site built with `make blueprint` at the reviewed
revision. The coordinator can draft the mathematical part of an assignment
from a direct proof citation of `compiler-return-preservation`.

```sh
python3 scripts/proof_swarm.py brief source-invariant-readiness \
  --case 'External let binding' \
  --domain 'All admitted sites, operands, continuations and remaining budgets' \
  --consumer 'the source readiness argument at the next machine step' \
  --evidence 'derive operand and response readiness from the invariant at every admitted site'
```

Use `--premise` in place of `--case` for a premise. Name the full domain,
including resource conditions. The script checks the cited branch and
required fields. It cannot approve the claim or verify the mathematics.
Check statement validity and the actual dependency path before dispatch.
For a missing branch, review the proposed change to the argument first.
Supply the revision, owner, lease and publication boundary separately.
The script neither launches workers nor rebuilds the site.

```sh
python3 scripts/proof_swarm.py queue
python3 scripts/proof_swarm.py queue --all
```

Each row gives a review trigger, authored Blueprint label and site-relative
link. The queue reads the generated manifest once and follows each node's
selected metadata, including bodyless occurrences. The compact list query
can omit links. `make blueprint` exercises the full queue on the built site.
The default lists specialized proofs for comparison once general return
(`retire-after-return`) or the additional artifact bridge
(`retire-after-linking`) covers them. Use `--all` to include
`retain-control` and unresolved classifications (`review`). This is a
curated inventory of tagged nodes. One node can cover several declarations.
When adding a fixed-program proof, put both tags on the theorem, for example
`(tags := "program-instance, retain-control")`. Preserve existing tags.

Before retiring a route, inspect the claim and its clients. For example,
from `blueprint/` run the following queries.

```sh
lake exe vbp query node-compact paid-external-counter
lake exe vbp query used-by paid-external-counter
```

Check the actual Lean consumers too. The authored citations are incomplete
as a call graph. Apply the [replacement criteria](FirBlueprint/Chapters/Contribution.lean)
to each declaration and retain independent executable checks.

## CI and Pages publication

CI splits Talos verification (`talos`), Blueprint site generation
(`blueprint_site`), non-draft target/test auditing (`blueprint_targets`), and
retained-initializer checks (`retained_initializer`) into separate jobs with
Lake/toolchain caching (Mathlib continues to restore from Mathlib's cache).
`blueprint_site` checks persisted Blueprint data, local links, assets, section
lookups, and the Pages site size budget (`--max-total-mb 950`). Pull requests
run all checks with read-only repository permissions. The checked `html-multi`
output is uploaded for Pages on a push to `main`, or on a `workflow_dispatch`
run on `main` when `deploy_pages` is explicitly set to `true` (default `false`);
deployment waits for repository, Talos, Blueprint, and retained-initializer
checks to pass.

The repository's Pages source is configured as **GitHub Actions**, with the
`github-pages` environment allowing deployments from `main` only. The expected
public address is [the FIR Blueprint](https://ejgallego.github.io/lean-fir/).
Publication requires this workflow on the remote `main` branch and a successful
deploy-enabled CI run; configuring Pages alone does not deploy the site.

The workflow uses GitHub's official Pages actions and grants Pages/OIDC write
permissions only to the deployment job. No additional publication token is
needed in the build jobs.

To check an existing generated site locally (including the Pages size budget):

```sh
python3 blueprint/test-site.py
python3 blueprint/check-site.py blueprint/_out/site/html-multi --base-path /lean-fir/ --max-total-mb 950
```

The link check is network-free and exercises project-site URL resolution. It
checks generated local targets; dated external evidence links retain their
separate source-review role.
