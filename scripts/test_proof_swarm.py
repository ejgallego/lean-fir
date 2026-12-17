"""Tests for the coordinator's use of Blueprint citations and review tags."""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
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

    @patch.object(swarm, "query")
    def test_queue_separates_controls_and_holds(self, query):
        later = "retire-after-return"
        cases = {"control": ["retain-control"], "mixed": [later, "retain-control"],
                 "unknown": [], "held": [later, "statement-review"], "false": [later, "refuted"],
                 "binary": ["retire-after-linking"], "entry": ["conditional", later]}
        query.return_value = {"labels": [
            {"label": name, "tags": ["program-instance", *tags], "href": name + "/"}
            for name, tags in cases.items()
        ]}
        self.assertEqual(self.run_cli("queue").splitlines(), [
            "retire-after-linking\tbinary\tbinary/", "retire-after-return\tentry\tentry/"])
        query.assert_called_once_with("labels", "--tag", "program-instance")
        full = self.run_cli("queue", "--all")
        self.assertIn("retain-control\tcontrol\t", full)
        self.assertEqual(full.count("review\t"), 4)
        query.return_value = {"labels": []}
        self.run_cli("queue", fails=True)


if __name__ == "__main__":
    unittest.main()
