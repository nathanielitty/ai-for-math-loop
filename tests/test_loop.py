import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(__file__).resolve().parents[1]
WORKERS = {"constructor", "challenger", "analyst"}


class LoopTests(unittest.TestCase):
    def setUp(self):
        scratch = TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.directory = Path(scratch.name)
        self.problem = self.directory / "problem.md"
        self.problem.write_text("A temporary research question.", encoding="utf-8")

    def adapter(self, name, source):
        script = self.directory / name
        script.write_text(source, encoding="utf-8")
        return shlex.join([sys.executable, str(script)])

    def run_cli(self, *args, expected=0):
        result = subprocess.run(
            [sys.executable, str(ROOT / "run.py"), str(self.problem),
             "--output", str(self.directory), "--rounds", "2", *args],
            capture_output=True, text=True, cwd=self.directory, timeout=30,
            env={**os.environ, "PATH": str(self.directory)},
        )
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        reports = list(self.directory.glob("*/report.json"))
        if expected == 2:
            self.assertEqual(reports, [])
            return result.stderr
        self.assertEqual(len(reports), 1)
        return json.loads(reports[0].read_text(encoding="utf-8"))

    def test_demo_runs_two_rounds_with_three_workers_and_no_verified_claims(self):
        report = self.run_cli()
        self.assertEqual(report["status"], "round_limit")
        self.assertEqual(report["problem"], self.problem.read_text())
        self.assertEqual(len(report["rounds"]), 2)
        for record in report["rounds"]:
            self.assertEqual(set(record["workers"]), WORKERS)
            self.assertTrue(all("submission" in w for w in record["workers"].values()))
            self.assertFalse(record["verification"]["target_met"])
            self.assertEqual(record["verification"]["established"], [])

    def test_verifier_can_combine_submissions_and_end_the_run(self):
        verifier = self.adapter("verify.py", """
import json, sys
r = json.load(sys.stdin)
assert len(r["workers"]) == 3 and r["problem"] == "A temporary research question."
print(json.dumps({"target_met": True, "established": ["Fixture target checked."], "feedback": "Done."}))
""")
        report = self.run_cli("--verifier-command", verifier)
        self.assertEqual(report["status"], "target_met")
        self.assertEqual(len(report["rounds"]), 1)
        self.assertEqual(report["rounds"][0]["verification"]["established"], ["Fixture target checked."])

    def test_worker_failure_preserves_siblings_and_feedback_reaches_next_round(self):
        self.install_cli_fixture("codex", """
if r["role"] == "orchestrator" and r["history"]:
    answer = dict.fromkeys(r["worker_roles"], r["history"][-1]["verification"]["feedback"])
elif r["role"] == "challenger":
    sys.exit(1)
""")
        report = self.run_cli("--team", self.team_file())
        first, second = report["rounds"]
        self.assertIn("error", first["workers"]["challenger"])
        self.assertIn("submission", first["workers"]["analyst"])
        self.assertEqual(second["workers"]["constructor"]["submission"]["artifact"], first["verification"]["feedback"])
        self.assertEqual(report["status"], "round_limit")

    def test_invalid_verifier_result_cannot_certify(self):
        verifier = self.adapter("invalid.py", """print('{"target_met":"false","established":[],"feedback":"ok"}')""")
        report = self.run_cli("--verifier-command", verifier, expected=1)
        self.assertEqual(report["status"], "verifier_error")
        self.assertEqual(len(report["rounds"][0]["workers"]), 3)

    def test_incomplete_plan_stops_before_dispatch(self):
        self.install_cli_fixture("codex", 'answer = {"constructor": "work", "challenger": "work"}')
        report = self.run_cli("--team", self.team_file(), expected=1)
        self.assertEqual(report["status"], "orchestrator_error")
        self.assertNotIn("workers", report["rounds"][0])

    def test_timed_out_workers_leave_a_report(self):
        self.install_cli_fixture("codex", """
if r["role"] != "orchestrator":
    import time
    time.sleep(10)
""")
        report = self.run_cli("--team", self.team_file(), "--timeout", "1", expected=1)
        self.assertEqual(report["status"], "worker_error")
        for worker in report["rounds"][0]["workers"].values():
            self.assertIn("timed out", worker["error"])

    def team_file(self, **overrides):
        team = {role: {"provider": "codex", "model": f"{role}-test-model"}
                for role in ("orchestrator", *WORKERS)}
        team.update(overrides)
        path = self.directory / "team.json"
        path.write_text(json.dumps(team), encoding="utf-8")
        return str(path)

    def install_cli_fixture(self, name, extra_code=""):
        script = self.directory / name
        script.write_text("#!" + sys.executable + "\n" + """
import json, sys
from pathlib import Path
args = sys.argv[1:]
def option(name):
    return args[args.index(name) + 1]
r = json.load(sys.stdin)
cli = Path(sys.argv[0]).name
model = option("--model") if "--model" in args else "default"
if r["role"] == "orchestrator":
    task = f"{cli}/{model} plan, round {1 + len(r['history'])}"
    answer = dict.fromkeys(r["worker_roles"], task)
else:
    answer = {"claim": f"{cli}/{model} submission", "artifact": r["assignment"], "open_question": ""}
""" + extra_code + """
if cli == "codex":
    assert "exec" in args and args[-1] == "-"
    assert option("--sandbox") == "read-only"
    schema = json.loads(Path(option("--output-schema")).read_text())
    Path(option("--output-last-message")).write_text(json.dumps(answer))
    print("Codex progress")
else:
    assert "-p" in args and option("--output-format") == "json"
    schema = json.loads(option("--json-schema"))
    print(json.dumps({"is_error": False, "structured_output": answer, "result": ""}))
assert sorted(schema["required"]) == sorted(r["response_example"]) == sorted(schema["properties"])
assert schema["additionalProperties"] is False
""", encoding="utf-8")
        script.chmod(0o755)

    def test_one_codex_plan_and_individual_worker_models_each_round(self):
        self.install_cli_fixture("codex")
        self.install_cli_fixture("claude")
        team = self.team_file(challenger={"provider": "claude", "model": "challenger-test-model"},
                              analyst={"provider": "claude", "model": "analyst-test-model"})
        report = self.run_cli("--team", team)
        self.assertEqual(report["team"], json.loads(Path(team).read_text()))
        for i, record in enumerate(report["rounds"], 1):
            for role, worker in record["workers"].items():
                provider = report["team"][role]["provider"]
                self.assertEqual(worker["assignment"], f"codex/orchestrator-test-model plan, round {i}")
                self.assertEqual(worker["submission"]["claim"], f"{provider}/{role}-test-model submission")

    def test_example_team_delegates_null_models_to_cli_defaults(self):
        self.install_cli_fixture("codex")
        self.install_cli_fixture("claude")
        report = self.run_cli("--team", str(ROOT / "team.json"), "--rounds", "1")
        for role, worker in report["rounds"][0]["workers"].items():
            self.assertEqual(worker["submission"]["claim"], f"{report['team'][role]['provider']}/default submission")
            self.assertIn("codex/default plan", worker["assignment"])

    def test_invalid_team_rejected_before_dispatch(self):
        for role, config, message in [
            ("orchestrator", {"provider": "claude", "model": None}, "codex"),
            ("analyst", {"provider": "codex", "model": "  "}, "model"),
            ("constructor", {"provider": "unsupported", "model": None}, "provider"),
        ]:
            with self.subTest(role=role):
                error = self.run_cli("--team", self.team_file(**{role: config}), expected=2)
                self.assertIn(message, error)

    def test_claude_error_envelope_is_reported(self):
        self.install_cli_fixture("codex")
        self.install_cli_fixture("claude", 'print(json.dumps({"is_error": True, "result": "Login required"})); sys.exit()')
        team = self.team_file(challenger={"provider": "claude", "model": None})
        report = self.run_cli("--team", team)
        self.assertIn("Login required", report["rounds"][0]["workers"]["challenger"]["error"])
