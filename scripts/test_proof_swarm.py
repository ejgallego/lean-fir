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

    @patch.object(swarm, "STATUS")
    @patch.object(swarm, "MANIFEST")
    def test_counts_come_from_lean_and_check_the_nodes(self, manifest_path, status_path):
        status = {"helpers": [{"name": "Nat.add"}, {"name": "Nat.pow"}, {"name": "Nat.div"}],
                  "counts": [
                      {"tag": "count-1-steps", "description": "steps", "open": []},
                      {"tag": "count-3-helpers", "description": "helpers", "open": ["Nat.pow", "Nat.div"]},
                      {"tag": "count-covers", "description": "covers", "open": ["covers"]}]}
        nodes = [("done-step", ["count-1-steps"], 2), ("help", ["count-3-helpers"], 0),
                 ("coverage", ["count-covers"], 1), ("plain", ["other"], 0)]
        manifest = {"previews": [], "nodes": [], "frontier": {"openRealizations": []}}
        for name, tags, satisfied in nodes:
            entry = {"label": name, "authoredLabel": name, "tags": tags, "href": name + "/"}
            manifest["nodes"].append({"label": name, "primaryKey": None, "bodyless": entry,
                                      "completion": {"satisfied": satisfied, "total": 2}})

        def run(change=lambda manifest, status: None, *args, fails=False):
            data = json.loads(json.dumps([manifest, status]))
            change(*data)
            manifest_path.open.side_effect = lambda: StringIO(json.dumps(data[0]))
            status_path.open.side_effect = lambda: StringIO(json.dumps(data[1]))
            return self.run_cli("counts", *args, fails=fails)

        self.assertEqual(run().splitlines(), [
            "count-1-steps\t0\tsteps\tnone",
            "count-3-helpers\t2\thelpers\tNat.pow, Nat.div",
            "count-covers\t1\tcovers\tcovers"])
        self.assertIn("count-3-helpers\t2/3\t", run(lambda m, s: None, "--with-totals"))

        def set_open(index, names):
            def change(_, s):
                s["counts"][index]["open"] = names
            return change

        # Lean closed it but a node is open; Lean opened it but no node is.
        run(set_open(2, []), fails=True)
        run(set_open(0, ["new.premise"]), fails=True)
        run(lambda m, s: m["nodes"][0].pop("completion"), fails=True)
        run(lambda m, s: m["nodes"][0]["bodyless"]["tags"].append("count-covers"), fails=True)
        run(lambda m, s: m["nodes"][0]["bodyless"].update(tags=["count-unknown"]), fails=True)
        run(lambda m, s: m["frontier"]["openRealizations"].append(
            {"key": {"node": "help"}, "codes": ["requirement-cycle"]}), fails=True)


if __name__ == "__main__":
    unittest.main()
