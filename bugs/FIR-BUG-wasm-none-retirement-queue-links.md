---
id: FIR-BUG-wasm-none-retirement-queue-links
status: fixed
classification: validation-harness
lean-toolchain: leanprover/lean4:v4.37.0-rc2
lean-revision: 97c12b4b3a30da846df0acb6ea9bedffa21428ea
phase: wasm
pass: none
discovered-by: invariant-check
first-seen: 2026-12-19
reproduction: scripts/proof_swarm.py
regression: scripts/test_proof_swarm.py
---

# Summary

The FIR proof retirement inventory fails on the VBP generator performance candidate.

## Minimal reproduction

Use the reviewed FIR e23881953 site built with VBP e9b56ad67.
The default queue and the full inventory both need links.

## Exact commands

From FIR with that generated site and its matching CLI, run

```sh
python3 -B scripts/proof_swarm.py queue --all
(cd blueprint && .lake/packages/VersoBlueprint/.lake/build/bin/vbp query labels --tag program-instance)
```

## Expected semantics

Each tagged instance has a review stage, authored label and canonical link.

## Actual behavior

The inventory exits with code 2 on the absent href field.

## Proof or differential evidence

All 85 list results omit href. The unit test supplied a link on every
mock list result. The generated manifest contains the actual links.

## Semantic impact

Proof reviewers cannot use the advertised inventory on this site.
The result says nothing about theorem validity or retirement eligibility.

## Classification and triage

FIR assumed a compact list query provides detail fields. VBP documents
the node metadata in the site manifest and intentionally omits links from
list summaries on this version.

## Workaround

Use a node detail query for individual reviews.

## Upstream tracking

None.

## Resolution and regression

Fixed in 2f2d6da26. Read tags and links from the selected node metadata.
The generated-site check now exercises the entire queue. On the reviewed
site all 85 links resolved and the label set matched the public list query.
