"""Noninteractive CLI providers for the harness JSON protocol."""

import json
import os
from pathlib import Path
import signal
import subprocess
from tempfile import TemporaryDirectory


class AdapterError(Exception):
    """The configured command failed or returned unusable output."""


def run_command(command, request, timeout):
    # A CLI may launch a separate engine. End the whole call on POSIX timeouts.
    try:
        with subprocess.Popen(
            command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            encoding="utf-8", start_new_session=os.name == "posix",
        ) as process:
            try:
                stdout, stderr = process.communicate(json.dumps(request), timeout=timeout)
            except (subprocess.TimeoutExpired, KeyboardInterrupt) as exc:
                if os.name == "posix":
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                else:
                    process.kill()
                process.communicate()
                if isinstance(exc, KeyboardInterrupt):
                    raise
                raise AdapterError(f"Command timed out after {timeout}s.") from exc
    except (OSError, UnicodeError) as exc:
        raise AdapterError(str(exc)) from exc
    if process.returncode:
        detail = stderr.strip()
        if command[0] == "claude" and stdout.strip():
            try:
                envelope = json.loads(stdout)
            except ValueError:
                envelope = None
            if isinstance(envelope, dict) and envelope.get("is_error"):
                detail = envelope.get("result") or detail
        raise AdapterError(f"{command[0]} exited with {process.returncode}. {str(detail)[-1000:]}".rstrip())
    return stdout


def json_object(text):
    try:
        result = json.loads(text)
    except ValueError as exc:
        raise AdapterError(f"Invalid JSON response: {exc}") from exc
    if not isinstance(result, dict):
        raise AdapterError("Expected a JSON object.")
    return result


def invoke(command, request, timeout):
    return json_object(run_command(command, request, timeout))


def response_schema(request):
    fields = request["response_example"]
    return {
        "type": "object",
        "properties": {field: {"type": "string"} for field in fields},
        "required": list(fields),
        "additionalProperties": False,
    }


def codex(request, timeout, *, model):
    model_args = ["--model", model] if model is not None else []
    try:
        with TemporaryDirectory(prefix="mathloop-codex-") as directory:
            schema = Path(directory) / "schema.json"
            answer = Path(directory) / "answer.json"
            schema.write_text(json.dumps(response_schema(request)), encoding="utf-8")
            run_command([
                "codex", "--ask-for-approval", "never", "exec", "--sandbox", "read-only",
                "--ephemeral", "--skip-git-repo-check", *model_args, "--output-schema", str(schema),
                "--output-last-message", str(answer), "-",
            ], request, timeout)
            if not answer.is_file():
                raise AdapterError("Codex finished without a final message.")
            return json_object(answer.read_text(encoding="utf-8"))
    except (OSError, UnicodeError) as exc:
        raise AdapterError(str(exc)) from exc


def claude(request, timeout, *, model):
    model_args = ["--model", model] if model is not None else []
    envelope = invoke([
        "claude", "-p", "--no-session-persistence", "--permission-mode", "dontAsk",
        "--tools", "Read,Glob,Grep", *model_args, "--output-format", "json",
        "--json-schema", json.dumps(response_schema(request)),
    ], request, timeout)
    if envelope.get("is_error") or envelope.get("subtype", "success") != "success":
        detail = envelope.get("result") or envelope.get("subtype") or "unknown error"
        raise AdapterError(f"Claude Code failed: {str(detail)[-1000:]}")
    answer = envelope.get("structured_output")
    if not isinstance(answer, dict):
        raise AdapterError("Claude Code finished without a structured_output object.")
    return answer
