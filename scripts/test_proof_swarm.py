"""Tests for the coordinator's use of Blueprint citations and review tags."""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
import unittest
from unittest.mock import patch

import proof_swarm as swarm


class ProofSwarmTests(unittest.TestCase):
    def run_cli(self, *args, fails=False):
        out = StringIO()
        with redirect_stdout(out), redirect_stderr(StringIO()):
            if fails:
                with self.assertRaises(SystemExit) as error:
                    swarm.main(args)
                self.assertEqual(error.exception.code, 2)
            else:
                swarm.main(args)
        return out.getvalue()

    @patch.object(swarm, "query")
    def test_brief_needs_a_direct_proof_branch_and_exactly_one_task(self, query):
        query.return_value = {"proofUses": [{"label": "branch"}],
                              "statementUses": [{"label": "definition"}]}
        fields = ["--domain", "all sites", "--consumer", "readiness", "--evidence", "compiled use"]
        for option in ("--case", "--premise"):
            result = self.run_cli("brief", "branch", option, "binding", *fields)
            for word in ("all sites", "readiness", "compiled use", "binding", swarm.GOAL):
                self.assertIn(word, result)
        query.assert_called_with("uses", swarm.GOAL)
        self.run_cli("brief", "definition", "--case", "call", *fields, fails=True)
        self.run_cli("brief", "branch", *fields, fails=True)
        self.run_cli("brief", "branch", "--case", "call", "--premise", "x", *fields, fails=True)
        self.run_cli("brief", "branch", "--case", "call", *fields[2:], fails=True)
        self.run_cli("brief", "branch", "--case", " ", *fields, fails=True)

    @patch.object(swarm, "MANIFEST")
    def test_queue_separates_controls_and_holds(self, path):
        later = "retire-after-return"
        cases = {"control": ["retain-control"], "mixed": [later, "retain-control"],
                 "unknown": [], "held": [later, "statement-review"], "false": [later, "refuted"],
                 "binary": ["retire-after-linking"], "entry": ["conditional", later]}
        manifest = {"previews": [], "nodes": []}
        for name, tags in cases.items():
            label = f"«{name}»"
            entry = {"label": label, "authoredLabel": name,
                     "tags": ["program-instance", *tags], "href": name + "/"}
            if name == "entry":
                manifest["nodes"].append({"label": label, "primaryKey": None, "bodyless": entry})
            else:
                key = label + "--statement"
                manifest["previews"].append(dict(entry, key=key))
                manifest["nodes"].append({"label": label, "primaryKey": key})
        # The second facet is a distinct display resource of the same theorem.
        manifest["previews"].append(dict(manifest["previews"][-1],
                                         key="«binary»--proof", href="proof/"))
        path.open.side_effect = lambda: StringIO(json.dumps(manifest))
        self.assertEqual(self.run_cli("queue").splitlines(), [
            "retire-after-linking\tbinary\tbinary/", "retire-after-return\tentry\tentry/"])
        full = self.run_cli("queue", "--all")
        self.assertIn("retain-control\tcontrol\t", full)
        self.assertEqual(full.count("review\t"), 4)
        self.assertEqual(len(full.splitlines()), len(cases))
        manifest["nodes"].clear()
        self.run_cli("queue", fails=True)

    @patch.object(swarm, "MANIFEST")
    def test_counts_reads_five_strategy_tags_from_manifest(self, path):
        nodes = [
            ("done-step", ["count-1-steps"], {"satisfied": 2, "total": 2}),
            ("open-hyp", ["count-1-hypotheses"], {"satisfied": 0, "total": 2}),
            ("open-pass", ["count-2-passes"], {"satisfied": 0, "total": 2}),
            ("open-help-a", ["count-3-helpers"], {"satisfied": 0, "total": 2}),
            ("open-help-b", ["count-3-helpers"], {"satisfied": 1, "total": 3}),
            ("done-help", ["count-3-helpers"], {"satisfied": 2, "total": 2}),
            ("open-link-hyp", ["count-3-hypotheses"], {"satisfied": 0, "total": 2}),
            ("open-cov", ["count-covers"], {"satisfied": 0, "total": 2}),
        ]
        manifest = {"previews": [], "nodes": [], "frontier": {"openRealizations": []}}
        for name, tags, completion in nodes:
            label = f"«{name}»"
            entry = {"label": label, "authoredLabel": name, "tags": tags, "href": name + "/"}
            manifest["nodes"].append({"label": label, "primaryKey": None,
                                      "bodyless": entry, "completion": completion})
        path.open.side_effect = lambda: StringIO(json.dumps(manifest))
        lines = self.run_cli("counts").splitlines()
        self.assertEqual(len(lines), len(swarm.STRATEGY_COUNTS))
        self.assertIn("count-1-steps\t0\t", lines[0])
        self.assertIn("\tnone", lines[0])
        self.assertIn("count-1-hypotheses\t1\t", lines[1])
        self.assertIn("count-2-passes\t1\t", lines[2])
        self.assertIn("\topen-pass", lines[2])
        self.assertIn("count-3-helpers\t2\t", lines[3])
        self.assertIn("\topen-help-a, open-help-b", lines[3])
        self.assertIn("count-3-hypotheses\t1\t", lines[4])
        self.assertIn("count-covers\t1\t", lines[5])
        with_totals = self.run_cli("counts", "--with-totals").splitlines()
        self.assertIn("count-3-helpers\t2/3\t", with_totals[3])

        # Reject missing category (0/0), missing completion, duplicate tags, and cycles.
        bad_missing = json.loads(json.dumps(manifest))
        bad_missing["nodes"] = [n for n in bad_missing["nodes"] if n["label"] != "«done-step»"]
        path.open.side_effect = lambda: StringIO(json.dumps(bad_missing))
        self.run_cli("counts", fails=True)

        bad_comp = json.loads(json.dumps(manifest))
        del bad_comp["nodes"][0]["completion"]
        path.open.side_effect = lambda: StringIO(json.dumps(bad_comp))
        self.run_cli("counts", fails=True)

        bad_dup_tag = json.loads(json.dumps(manifest))
        bad_dup_tag["nodes"][0]["bodyless"]["tags"].append("count-2-passes")
        path.open.side_effect = lambda: StringIO(json.dumps(bad_dup_tag))
        self.run_cli("counts", fails=True)

        bad_cycle = json.loads(json.dumps(manifest))
        bad_cycle["frontier"]["openRealizations"].append(
            {"key": {"node": "«v2-binary-core-placed»"}, "codes": ["requirement-cycle"]}
        )
        path.open.side_effect = lambda: StringIO(json.dumps(bad_cycle))
        self.run_cli("counts", fails=True)


if __name__ == "__main__":
    unittest.main()
