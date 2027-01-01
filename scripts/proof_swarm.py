#!/usr/bin/env python3
"""Prepare a FIR proof brief or list reviews from a built Blueprint. No dispatch."""

import argparse
import json
from pathlib import Path
import subprocess

BLUEPRINT = Path(__file__).resolve().parents[1] / "blueprint"
MANIFEST = BLUEPRINT / "_out/site/html-multi/-verso-data/blueprint-manifest.json"
GOAL = "compiler-v2-refinement"

# Written by blueprint/FirBlueprint/Status/Emit.lean from the Lean statements.
STATUS = MANIFEST.with_name("fir-status.json")


def query(*args):
    # The coordinator has already built the site and its matching CLI.
    cli = BLUEPRINT / ".lake/packages/VersoBlueprint/.lake/build/bin/vbp"
    if not cli.is_file():
        raise ValueError("No project VBP executable. Run make blueprint at the FIR root.")
    result = subprocess.run([cli, "query", *args], cwd=BLUEPRINT, stdout=subprocess.PIPE, check=True)
    return json.loads(result.stdout)


def node_entries(manifest):
    """Yield (node, metadata_entry) pairs using VBP's node selection once."""
    previews = {entry["key"]: entry for entry in manifest["previews"]}
    for node in manifest["nodes"]:
        key = node["primaryKey"]
        entry = previews[key] if key is not None else node["bodyless"]
        if entry["label"] != node["label"]:
            raise ValueError(f"Wrong metadata for {node['label']}")
        yield node, entry


def program_instances(manifest):
    """Follow VBP's node metadata selection once, including bodyless nodes."""
    for _, entry in node_entries(manifest):
        if "program-instance" in entry["tags"]:
            yield entry


def counts(with_totals):
    """Print what Lean leaves open for each strategy count, and check the prose nodes against it."""
    with MANIFEST.open() as stream:
        manifest = json.load(stream)
    with STATUS.open() as stream:
        status = json.load(stream)
    cycles = [
        (r.get("key") or {}).get("node", "<unknown>")
        for r in manifest.get("frontier", {}).get("openRealizations", [])
        if "requirement-cycle" in r.get("codes", [])
    ]
    if cycles:
        unique_cycles = ", ".join(sorted(set(cycles)))
        raise ValueError(f"Blueprint has requirement-cycle realizations blocking completion: {unique_cycles}")
    open_nodes = {count["tag"]: [] for count in status["counts"]}
    for node, entry in node_entries(manifest):
        label = entry["authoredLabel"]
        matched = sorted(tag for tag in entry.get("tags", []) if tag.startswith("count-"))
        if not matched:
            continue
        if len(matched) > 1 or matched[0] not in open_nodes:
            raise ValueError(f"Node {label} needs exactly one known strategy count: {', '.join(matched)}")
        comp = node.get("completion")
        if not isinstance(comp, dict) or "satisfied" not in comp or "total" not in comp:
            raise ValueError(f"Missing completion metadata on tagged node {label}")
        if comp["satisfied"] < comp["total"]:
            open_nodes[matched[0]].append(label)
    for count in status["counts"]:
        tag, nodes = count["tag"], sorted(open_nodes[count["tag"]])
        if nodes and not count["open"]:
            raise ValueError(f"Lean has nothing open for {tag}, but these nodes are open: {', '.join(nodes)}")
        if count["open"] and not nodes:
            raise ValueError(f"No open node describes {tag}: {', '.join(count['open'])}")
    for count in status["counts"]:
        number = str(len(count["open"]))
        if with_totals and count["tag"] == "count-3-helpers":
            number += f"/{len(status['helpers'])}"
        print(count["tag"], number, count["description"], ", ".join(count["open"]) or "none", sep="\t")


def queue(include_controls):
    # Compact label queries omit href. Take tags and links from the same
    # selected resource without one manifest reload per theorem.
    with MANIFEST.open() as stream:
        rows = list(program_instances(json.load(stream)))
    if not rows:
        raise ValueError("No program instances found. Check the site revision and rebuild if stale.")
    for row in sorted(rows, key=lambda r: r["authoredLabel"]):
        tags = set(row["tags"])
        stages = tags & {"retire-after-return", "retire-after-linking", "retain-control"}
        held = tags & {"refuted", "open", "statement-review", "proposal", "active-design"}
        if len(stages) != 1 or held:
            stage = "review"
        else:
            stage = stages.pop()
        if include_controls or stage.startswith("retire-"):
            if not row["href"]:
                raise ValueError(f"No site link for {row['authoredLabel']}")
            print(stage, row["authoredLabel"], row["href"], sep="\t")


def brief(args):
    # Authored proof citations identify the branch of the argument only.
    branches = [r["label"] for r in query("uses", GOAL)["proofUses"]]
    if args.obligation not in branches:
        raise ValueError(f"Choose a proof obligation of {GOAL} from {', '.join(branches)}.")
    task = "Discharge the premise" if args.premise else "Prove the induction case"
    print(f"Work toward {GOAL} via {args.obligation}.")
    print(f"{task} — {args.premise or args.case}")
    print(f"Quantified domain — {args.domain}")
    print(f"Demonstrate use in {args.consumer}.")
    print(f"Acceptance evidence — {args.evidence}")
    print("Compare quantified inputs and remaining hypotheses. Show the actual proof use")
    print("or identify the missing bridge. Report counterexamples separately.")
    print("Use fixed programs as controls. Follow AGENTS.md and the assigned file lease.")


def required(text):
    if not text.strip():
        raise argparse.ArgumentTypeError("Supply a nonempty description.")
    return text.strip()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    q = commands.add_parser("queue", help="Print review stage, label and site-relative link as TSV")
    q.add_argument("--all", action="store_true", help="Include controls and unclassified instances")
    c = commands.add_parser("counts", help="Print the five proof-strategy counts (+ Covers) that the built Blueprint computed from Lean")
    c.add_argument("--with-totals", action="store_true", help="Also show the number of helpers in the table of the linker")
    b = commands.add_parser("brief", help="Draft the mathematical part of a compiler-return assignment")
    b.add_argument("obligation", help=f"Direct proof citation of {GOAL}")
    task = b.add_mutually_exclusive_group(required=True)
    task.add_argument("--premise", type=required)
    task.add_argument("--case", type=required)
    b.add_argument("--domain", required=True, type=required)
    b.add_argument("--consumer", required=True, type=required)
    b.add_argument("--evidence", required=True, type=required)
    args = parser.parse_args(argv)
    try:
        if args.action == "queue":
            queue(args.all)
        elif args.action == "counts":
            counts(args.with_totals)
        else:
            brief(args)
    except (OSError, subprocess.CalledProcessError, ValueError, KeyError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
