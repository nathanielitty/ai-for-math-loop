#!/usr/bin/env python3
"""Tiny deterministic §4 integration timings. These include interpreter overhead."""

import csv
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from statistics import median
from time import perf_counter_ns

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "contraction"))
sys.path.insert(0, str(root / "tests"))
from queries import solve
from check import oracle, score

if not __debug__:
    raise RuntimeError("enable assertions")
writer = csv.writer(sys.stdout)
writer.writerow(
    ["example", "backend", "value", "queries", "median_ns", "best_hk_ns", "samples_ns"]
)
for name in ["flip3", "signed", "six-switches"]:
    text = (root / "examples" / (name + ".txt")).read_text()
    it = iter(text.split())
    n = int(next(it))
    a = [
        [None if (v := next(it)) in ("-", "x") else Fraction(v) for _ in range(n)]
        for _ in range(n)
    ]
    optimum = oracle(a)
    best = []
    for mode in ["hk", "stoian", "memo"]:
        rec = json.loads(
            subprocess.check_output([root / "atsp", mode, "22"], input=text, text=True)
        )
        assert Fraction(rec["cost"]) == optimum and score(a, rec["tour"]) == optimum
        best.append(median(rec["ns"][1:]))
        writer.writerow([name, mode, optimum, "", best[-1], "", json.dumps(rec["ns"])])
    for backend in ["row", "cells"] if name == "flip3" else ["row"]:
        samples = []
        for j in range(6):
            t = perf_counter_ns()
            path, v, stats = solve(a, backend, pooled=True)
            samples.append(perf_counter_ns() - t)
            assert v == optimum and score(a, path) == optimum
        writer.writerow(
            [
                name,
                "pooled-" + backend,
                optimum,
                stats["queries"],
                median(samples[1:]),
                min(best),
                json.dumps(samples),
            ]
        )
