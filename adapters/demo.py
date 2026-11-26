"""Offline protocol example. Replace this adapter to use a model."""

import json
import sys


def respond(request):
    role = request["role"]
    if role == "orchestrator":
        if request["history"]:
            feedback = request["history"][-1]["verification"]["feedback"]
            return {worker: f"Follow up from the {worker} perspective. {feedback}"
                    for worker in request["worker_roles"]}
        return {
            "constructor": "Outline a candidate construction.",
            "challenger": "Look for a counterexample to the target.",
            "analyst": "Identify a bound or independent check.",
        }
    return {
        "claim": f"Demo placeholder for the {role}'s round {request['round']} submission.",
        "artifact": f"Assigned task: {request['assignment']}",
        "open_question": "What evidence would settle this task for the chosen problem?",
    }


if __name__ == "__main__":
    print(json.dumps(respond(json.load(sys.stdin))))
