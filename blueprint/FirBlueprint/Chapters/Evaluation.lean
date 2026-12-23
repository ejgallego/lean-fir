import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.ProofScope

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "VBP evaluation cases and parallel swarm checks" =>
%%%
tag := "evaluation-findings"
%%%

This chapter defines focused acceptance checks for evaluating Verso Blueprint
(`vbp`) on FIR v2's ~55-node `autoDeps := true` compiler graph.

# BP-FIR-01. Clean build and source snapshots

Run `make blueprint` and `make blueprint-targets` from the FIR root. Confirm
that `vbp discover`, `vbp build`, `proof_swarm.py queue --all`, `check-site.py`,
and `audit_blueprint_axioms.py --build` all pass, and that declaration source
links resolve across `Fir/`, `integration/talos/FirTalos/`, and
`blueprint/FirBlueprint/Targets/`.

# BP-FIR-02. Draft holes vs. proved theorems

Inspect {bpref "legacy-admission-external-spec"}[] and
{bpref "legacy-admission-of-validation"}[] alongside
{bpref "behavior-refines-trans"}[] and {bpref "probe-no-dropped-before-wrong"}[].
Confirm VBP clearly separates open draft holes (`sorry` in `Admission.lean`)
from kernel-checked theorems with zero custom axioms.

# BP-FIR-03. Bottom-up cross-chapter `autoDeps := true` inference

Every formal chapter (`ArchAndSemantics` → `ExecutionAndContract` →
`WasmAndBinary` → `Counterexamples` → `UnifiedFrontier` → `ProofScope`) enables
`set_option verso.blueprint.autoDeps true` with zero `autoDeps := false`
overrides. Verify via `lake exe vbp query uses behavior-refines-trans` and
`lake exe vbp query uses probe-no-dropped-before-wrong` that VBP infers
cross-chapter Lean dependencies accurately on both statement and proof axes.

# BP-FIR-04. Parallel Codex brief generation on `compiler-v2-refinement`

Run:

```
python3 scripts/proof_swarm.py queue --all
python3 scripts/proof_swarm.py brief bits32-vertical-slice \
  --case 'End-to-end 5-behavior vertical slice' \
  --domain 'Compiled bits32 entry with return, silent loop, I/O, refusal, and heap limit' \
  --consumer 'ArtifactRefines and NoExhaustionWithinHeadroom' \
  --evidence 'kernel-checked proof + lcnf-c-wasm differential match'
```

Verify that `proof_swarm.py` reads the generated manifest cleanly, lists the
`program-instance` controls ({bpref "bits32-vertical-slice"}[],
{bpref "control-reuse-preserved-scalar"}[]), and validates direct proof
branches of {bpref "compiler-v2-refinement"}[].
