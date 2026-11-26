# AI for Math Loop

One **Codex orchestrator** plans each live round. The runner dispatches its three assignments concurrently. The **constructor** builds a candidate, the **challenger** looks for a failing case, and the **analyst** seeks an independent bound or check. A separate verifier evaluates their submissions together. Its feedback goes back to Codex for the next round.

## Choose the models

Edit [team.json](team.json) to set each role's `model`. The orchestrator always uses the `codex` CLI. Each worker can use `codex` or `claude` (Claude Code), including a different model from a teammate using the same CLI.

The starter assigns Codex to the orchestrator, constructor, and analyst, and Claude Code to the challenger. Each `"model": null` uses that CLI's configured default. Replace it with a model ID or alias your account supports to pass that value as `--model` on every call for the role. For example, a challenger entry can be `{"provider": "claude", "model": "sonnet"}`. The report records the requested provider and model for each role. [Codex CLI reference](https://developers.openai.com/codex/cli/reference/) · [Claude Code CLI reference](https://code.claude.com/docs/en/cli-reference)

From the repository root, copy the problem template, fill it in, and run one live round. Install and sign in to the CLIs selected in your team file first. Each round makes one planner call and three worker calls using those accounts.

```bash
cp problems/template.md problems/my_problem.md
# Edit problems/my_problem.md and team.json.
python3 run.py problems/my_problem.md --team team.json --rounds 1 --timeout 180
```

To keep several model lineups, copy the team file and select one with `--team`. Each role starts a fresh CLI session per round. The runner supplies the recorded history and verifier feedback.

## Try the offline demo

From the repository root, use Python 3.10 or newer. The demo runs locally using the standard library.

```bash
python3 run.py
```

The default run reads `problems/template.md`, executes two rounds of scripted responses, and prints the path to `runs/run-*/report.json`. Expect the final status `round_limit` and an empty list of established claims. The generic verifier leaves every submission open for review.

Open the report to see the problem as it was submitted, each worker's assignment and artifact, and the verifier's findings for each round. Each invocation creates a fresh directory. The runner saves the report after every completed round.

## Bring a problem

1. Copy `problems/template.md` to a new file and fill in the question, baseline, target, and evidence. Use this file for the details that change between problems.
2. Edit the role instructions in `prompts/` when you want a different division of work. The orchestrator assigns all three named workers in every round.
3. To verify claims automatically, copy `adapters/review.py` and implement `verify(request)` for the problem. Recompute the licensed conclusion from the artifacts and the original problem. Set `target_met` only when that conclusion meets the full run target.

After creating a problem and a verifier, run them with the selected team.

```bash
python3 run.py problems/my_problem.md --team team.json --rounds 3 --timeout 180 \
  --verifier-command "python3 adapters/my_check.py"
```

Omit `--verifier-command` to collect model submissions for manual review. Run output and local environment files are ignored by Git.

## Adapter contract

The bundled agent adapters send the role request to each CLI on stdin and request schema-constrained output. The Codex adapter reads the final message file. The Claude Code adapter reads the `structured_output` field of the result. [Codex noninteractive mode](https://developers.openai.com/codex/noninteractive/) · [Claude Code programmatic usage](https://code.claude.com/docs/en/headless)

A custom verifier is an executable in any language. It receives one UTF-8 JSON object on stdin and returns one JSON object on stdout. Write diagnostics to stderr. The timeout applies per call. Commands are launched directly in the caller's working directory.

Every request includes the full `problem` text, the one-based `round`, and `history` containing all prior completed rounds. The three workers run concurrently against the same history. They see one another's current submissions in the following round.

| Recipient | Additional request fields | Expected response |
|---|---|---|
| Orchestrator | `role`, `instructions`, `response_example`, `worker_roles` | An object mapping each of the three worker names to its assignment string |
| Worker | `role`, `instructions`, `response_example`, `assignment` | An object with `claim`, `artifact`, and `open_question` strings. Use an empty string for a fully discharged obligation. |
| Verifier | `workers`, keyed by role, with each assignment and its submission or error | An object with boolean `target_met`, a list of `established` conclusions, and a nonempty `feedback` string. A completed target needs at least one established conclusion. |

The verifier can establish a partial result with `target_met` set to `false`. Those conclusions remain in the report. If a worker fails, its error is recorded alongside the surviving submissions. A failed orchestrator, three failed workers, or an unusable verifier response ends the run with a nonzero exit code. Both normal outcomes, `target_met` and `round_limit`, exit with zero.

## Check the harness

```bash
python3 -m unittest discover -s tests -v
```

The design notes cover the intended evidence for each research area and a worked Shortest Common Superstring example. [Read the design](DESIGN.md)
