"""Generic verifier template. Every submission stays open for review."""

import json
import sys


def verify(request):
    count = sum("submission" in worker for worker in request["workers"].values())
    return {
        "target_met": False,
        "established": [],
        "feedback": f"{count} submissions await review. Identify the smallest independently checkable claim.",
    }


if __name__ == "__main__":
    print(json.dumps(verify(json.load(sys.stdin))))
