"""Run one orchestrator and three research workers over a shared problem."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import json
from pathlib import Path
import shlex
import sys
import tempfile

from adapters.providers import AdapterError, claude, codex, invoke


ROOT = Path(__file__).resolve().parent
WORKERS = ("constructor", "challenger", "analyst")
ROLES = ("orchestrator", *WORKERS)
LIVE_PROVIDERS = {"codex": codex, "claude": claude}
SUBMISSION_EXAMPLE = {
    "claim": "One precise claim or observation",
    "artifact": "Evidence, construction, proof sketch, or failed attempt",
    "open_question": "Remaining obligation, or an empty string",
}


def has_text(value):
    return isinstance(value, str) and bool(value.strip())


def work(role, assignment, request, agent, timeout):
    record = {"assignment": assignment}
    try:
        result = agent({
            **request, "role": role, "assignment": assignment,
            "response_example": SUBMISSION_EXAMPLE,
        }, timeout)
        if not (has_text(result.get("claim")) and has_text(result.get("artifact"))
                and isinstance(result.get("open_question"), str)):
            raise AdapterError("Expected claim, artifact, and open_question strings.")
        record["submission"] = {field: result[field] for field in SUBMISSION_EXAMPLE}
    except AdapterError as exc:
        record["error"] = str(exc)
    return record


def check_verdict(result):
    established = result.get("established")
    if not (isinstance(result.get("target_met"), bool)
            and isinstance(established, list) and all(map(has_text, established))
            and has_text(result.get("feedback"))):
        raise AdapterError("Expected target_met (boolean), established (list of claims), and feedback (text).")
    if result["target_met"] and not established:
        raise AdapterError("A completed target requires an established conclusion.")
    return {key: result[key] for key in ("target_met", "established", "feedback")}


def run_round(number, problem, history, prompts, agents, verifier, timeout):
    common = {"problem": problem, "round": number, "history": history}
    record = {"round": number}
    try:
        plan = agents["orchestrator"]({
            **common, "role": "orchestrator", "instructions": prompts["orchestrator"],
            "worker_roles": list(WORKERS),
            "response_example": dict.fromkeys(WORKERS, "Assignment for this worker"),
        }, timeout)
        if set(plan) != set(WORKERS) or not all(map(has_text, plan.values())):
            raise AdapterError("Expected one nonempty assignment for each of the three workers.")
    except AdapterError as exc:
        record["error"] = str(exc)
        return record, "orchestrator_error"

    with ThreadPoolExecutor(max_workers=len(WORKERS)) as pool:
        jobs = {role: pool.submit(
            work, role, plan[role], {**common, "instructions": prompts[role]}, agents[role], timeout,
        ) for role in WORKERS}
        record["workers"] = {role: job.result() for role, job in jobs.items()}
    if all("error" in worker for worker in record["workers"].values()):
        record["error"] = "All three worker calls failed."
        return record, "worker_error"

    try:
        verdict = invoke(verifier, {**common, "workers": record["workers"]}, timeout)
        record["verification"] = check_verdict(verdict)
    except AdapterError as exc:
        record["error"] = str(exc)
        return record, "verifier_error"
    return record, "target_met" if record["verification"]["target_met"] else "running"


def save_report(path, report):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    temporary.replace(path)


def positive_int(raw):
    value = int(raw)
    if value <= 0:
        raise argparse.ArgumentTypeError("must be a positive integer")
    return value


def command_args(raw):
    try:
        command = shlex.split(raw)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(str(exc)) from exc
    if not command or not command[0]:
        raise argparse.ArgumentTypeError("expected an executable command")
    return command


def load_team(path):
    team = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(team, dict) or set(team) != set(ROLES):
        raise ValueError(f"team must contain exactly these roles: {', '.join(ROLES)}")
    for role in ROLES:
        config = team[role]
        if not isinstance(config, dict) or set(config) != {"provider", "model"}:
            raise ValueError(f"{role}: expected provider and model fields")
        provider = config["provider"]
        if role == "orchestrator" and provider != "codex":
            raise ValueError("orchestrator: provider must be codex")
        if not isinstance(provider, str) or provider not in LIVE_PROVIDERS:
            raise ValueError(f"{role}: provider must be codex or claude")
        if config["model"] is not None and not has_text(config["model"]):
            raise ValueError(f"{role}: model must be a nonempty model name or null for the CLI default")
    return team


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path, nargs="?", default=ROOT / "problems/template.md")
    parser.add_argument("--rounds", type=positive_int, default=2, help="maximum rounds (default 2)")
    parser.add_argument("--timeout", type=positive_int, default=90, help="seconds per adapter call (default 90)")
    parser.add_argument("--output", type=Path, default=Path("runs"), help="parent directory for run reports")
    parser.add_argument("--team", type=Path, help="live team JSON with per-role models (omit for offline demo)")
    parser.add_argument("--verifier-command", type=command_args, help="verification adapter command (default manual review)")
    args = parser.parse_args()
    if args.team is None:
        mode = "offline demo"
        team = {role: {"provider": "demo", "model": None} for role in ROLES}
        demo = partial(invoke, [sys.executable, str(ROOT / "adapters/demo.py")])
        agents = dict.fromkeys(ROLES, demo)
    else:
        mode = "live"
        try:
            team = load_team(args.team)
        except (OSError, ValueError) as exc:
            parser.error(f"{args.team}: {exc}")
        agents = {role: partial(LIVE_PROVIDERS[config["provider"]], model=config["model"])
                  for role, config in team.items()}
    verifier = args.verifier_command or [sys.executable, str(ROOT / "adapters/review.py")]
    try:
        problem = args.problem.read_text(encoding="utf-8")
        if not problem.strip():
            parser.error("the problem file is empty")
        prompts = {role: (ROOT / "prompts" / f"{role}.md").read_text(encoding="utf-8")
                   for role in ROLES}
        args.output.mkdir(parents=True, exist_ok=True)
        path = Path(tempfile.mkdtemp(prefix="run-", dir=args.output)) / "report.json"
        report = {"status": "running", "agent_mode": mode, "team": team, "problem": problem,
                  "round_limit": args.rounds, "rounds": []}
        save_report(path, report)
        print(f"{mode} | report at {path}", flush=True)
        for number in range(1, args.rounds + 1):
            record, status = run_round(number, problem, report["rounds"], prompts, agents, verifier, args.timeout)
            report["rounds"].append(record)
            if status == "running" and number == args.rounds:
                status = "round_limit"
            report["status"] = status
            save_report(path, report)
            print(f"Round {number} | {status}", flush=True)
            if status != "running":
                break
    except (OSError, UnicodeError) as exc:
        parser.exit(1, f"{exc}\n")
    return int(report["status"].endswith("_error"))


if __name__ == "__main__":
    sys.exit(main())
