#!/usr/bin/env python3
"""Paired follow-up on the original cases with extra dense sizes."""

import csv
import hashlib
import json
import os
import platform
import random
import subprocess
import sys
from argparse import ArgumentParser
from pathlib import Path
from statistics import median

from run import encode, graph, instances, validate

p = ArgumentParser()
p.add_argument("--out", type=Path, required=True)
p.add_argument("--cpu", type=int)
p.add_argument("--binary", type=Path, default=Path("atsp"))
p.add_argument("--br17", type=Path)
p.add_argument("--quick", action="store_true")
p.add_argument("--skip-tsplib", action="store_true")
args = p.parse_args()
if not __debug__:
    raise RuntimeError("enable assertions")
if args.cpu is not None:
    os.sched_setaffinity(0, {args.cpu})
out = args.out
out.mkdir(exist_ok=True, parents=True)
if (out / "raw.jsonl").exists():
    raise FileExistsError("choose a fresh output location")
binary = args.binary.resolve()
info = {
    "platform": platform.platform(),
    "cpu": next(
        (
            s.split(":")[-1].strip()
            for s in Path("/proc/cpuinfo").read_text().splitlines()
            if "model name" in s
        ),
        "unknown",
    ),
    "affinity": sorted(os.sched_getaffinity(0)),
    "python": sys.version,
    "binary_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
    "sources": {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(Path("src").glob("*"))
    },
    "g++": subprocess.check_output(["g++", "--version"], text=True).splitlines()[0],
}
(out / "environment.json").write_text(json.dumps(info, indent=2) + "\n")
baseline = ["hk", "memo", "stoian"]
modes = ["tensor"] + baseline
cases = list(instances(args))
if not args.quick:
    for n in (9, 10, 12, 14, 16):
        for i in range(3):
            cases.append(("dense", i, graph(n, n - 1, i)))
rng = random.Random(99075)
rows = []
with (out / "raw.jsonl").open("w") as log:
    for name, i, a in cases:
        text = encode(a)
        n = len(a)
        order = modes[:]
        rng.shuffle(order)
        row = dict(family=name, n=n, case=i)
        answers = []
        for mode in order:
            k = 22 if n < 9 else 6
            rec = json.loads(
                subprocess.check_output(
                    [binary, mode, str(k)], input=text, text=True, timeout=45
                )
            )
            assert rec["solver"] == mode and len(rec["ns"]) == k
            val = validate(a, rec)
            assert val is not None
            answers.append(val)
            row[mode] = median(rec["ns"][1:])
            if mode == "tensor":
                row.update(
                    {
                        field: rec[field]
                        for field in [
                            "states",
                            "nodes",
                            "pool_steps",
                            "peak_pools",
                            "pair_queries",
                        ]
                    }
                )
            log.write(
                json.dumps(
                    dict(
                        family=name,
                        case=i,
                        input_sha256=hashlib.sha256(text.encode()).hexdigest(),
                        result=rec,
                    )
                )
                + "\n"
            )
            log.flush()
        assert len(set(answers)) == 1
        if name == "br17":
            assert answers[0] == 39
        row["cost"] = str(answers[0])
        row["best_hk"] = min(row[h] for h in baseline)
        row["ratio"] = round(row["tensor"] / row["best_hk"], 4)
        rows.append(row)
        print(name, n, i, row["tensor"], row["best_hk"], row["ratio"], flush=True)
with (out / "cases.csv").open("w") as f:
    w = csv.DictWriter(
        f,
        fieldnames=[
            "family",
            "n",
            "case",
            "cost",
            *modes,
            "best_hk",
            "ratio",
            "states",
            "nodes",
            "pool_steps",
            "peak_pools",
            "pair_queries",
        ],
    )
    w.writeheader()
    w.writerows(rows)
with (out / "summary.csv").open("w") as f:
    w = csv.writer(f)
    w.writerow(["family", "n", "count", *modes, "best_hk", "paired_ratio", "wins"])
    for family, n in sorted({(r["family"], r["n"]) for r in rows}):
        g = [r for r in rows if r["family"] == family and r["n"] == n]
        w.writerow(
            [
                family,
                n,
                len(g),
                *[median(r[k] for r in g) for k in modes + ["best_hk"]],
                median(r["ratio"] for r in g),
                sum(r["tensor"] < r["best_hk"] for r in g),
            ]
        )
