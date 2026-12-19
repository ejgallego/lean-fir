#!/usr/bin/env python3
"""Prepare a FIR proof brief or list reviews from a built Blueprint. No dispatch."""

import argparse
import json
from pathlib import Path
import subprocess

BLUEPRINT = Path(__file__).resolve().parents[1] / "blueprint"
MANIFEST = BLUEPRINT / "_out/site/html-multi/-verso-data/blueprint-manifest.json"
GOAL = "compiler-return-preservation"


def query(*args):
    # The coordinator has already built the site and its matching CLI.
    cli = BLUEPRINT / ".lake/packages/VersoBlueprint/.lake/build/bin/vbp"
    if not cli.is_file():
        raise ValueError("No project VBP executable. Run make blueprint at the FIR root.")
    result = subprocess.run([cli, "query", *args], cwd=BLUEPRINT, stdout=subprocess.PIPE, check=True)
    return json.loads(result.stdout)


def program_instances(manifest):
    """Follow VBP's node metadata selection once, including bodyless nodes."""
    previews = {entry["key"]: entry for entry in manifest["previews"]}
    for node in manifest["nodes"]:
        key = node["primaryKey"]
        entry = previews[key] if key is not None else node["bodyless"]
        if entry["label"] != node["label"]:
            raise ValueError(f"Wrong metadata for {node['label']}")
        if "program-instance" in entry["tags"]:
            yield entry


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
        else:
            brief(args)
    except (OSError, subprocess.CalledProcessError, ValueError, KeyError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
