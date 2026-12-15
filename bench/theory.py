#!/usr/bin/env python3
"""Run small reference examples, record which paths executed and check the answers."""

import hashlib, json, os, sys
from pathlib import Path
from fractions import Fraction
from statistics import median
from time import perf_counter_ns

root = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(root / "tests"), str(root / "contraction")]
from deterministic import solve
from check import oracle, score

if not __debug__:
    raise RuntimeError("enable assertions")
report = {
    "python": sys.version,
    "affinity": sorted(os.sched_getaffinity(0)),
    "source_sha256": {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted((root / "contraction").glob("*.py"))
    },
    "runs": [],
}
for name, exercise in [
    ("flip3", False),
    ("flip3", True),
    ("signed", False),
    ("six-switches", False),
]:
    data = (root / "examples" / (name + ".txt")).read_bytes()
    it = iter(data.decode().split())
    n = int(next(it))
    a = [
        [None if (v := next(it)) in ("x", "-") else Fraction(v) for _ in range(n)]
        for _ in range(n)
    ]
    best = oracle(a)
    times = []
    for _ in range(4):
        start = perf_counter_ns()
        path, cost, stats = solve(a, exercise)
        times.append(perf_counter_ns() - start)
        assert sorted(path) == list(range(n)) and path[0] == 0
        assert score(a, path) == cost == best
    report["runs"].append(
        dict(
            example=name,
            exercise=exercise,
            sha256=hashlib.sha256(data).hexdigest(),
            tour=path,
            price=str(cost),
            warmup_ns=times[0],
            ns=times[1:],
            median_ns=median(times[1:]),
            stats=stats,
        )
    )
print(json.dumps(report, indent=2))
