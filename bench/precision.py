#!/usr/bin/env python3
"""Measure a change of units with a fixed graph, tour ranking and integer width."""

import argparse
import csv
import hashlib
import json
import os
import random
import subprocess
from pathlib import Path
from statistics import median

from run import encode, graph, validate

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--binary", type=Path, default=Path("atsp"))
parser.add_argument("--cpu", type=int)
parser.add_argument("--out", type=Path, required=True)
args = parser.parse_args()
if not __debug__:
    raise RuntimeError("Enable assertions")
if args.cpu is not None:
    os.sched_setaffinity(0, {args.cpu})
binary = args.binary.resolve()
out = args.out
out.mkdir(parents=True, exist_ok=False)
metadata = {
    "affinity": sorted(os.sched_getaffinity(0)),
    "binary_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
    "sources": {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(Path("src").glob("*"))
    },
    "warmups": 1,
    "timed_repetitions": 21,
    "seed": 88037,
    "rounds": 9,
}
(out / "environment.json").write_text(json.dumps(metadata, indent=2) + "\n")
order = [
    (case, extra, mode)
    for case in range(5)
    for extra in (0, 4, 8, 12)
    for mode in ("tensor", "memo")
]
rng = random.Random(metadata["seed"])
schedule = []
for block in range(metadata["rounds"]):
    rng.shuffle(order)
    schedule.extend((block, *entry) for entry in order)
costs = {}
states = {}
times = {}
with (out / "raw.jsonl").open("w") as log:
    for block, case, extra, mode in schedule:
        a = [
            [x << extra if x is not None else None for x in row]
            for row in graph(22, 3, case)
        ]
        data = encode(a)
        rec = json.loads(
            subprocess.check_output(
                [binary, mode, "22"], input=data, text=True, timeout=30
            )
        )
        price = validate(a, rec) / (1 << extra)
        assert rec["solver"] == mode and rec["bits"] == 10 + extra
        assert rec["width"] == ("bits128" if mode == "tensor" else "i32")
        assert rec["pool_steps"] == (rec["bits"] if mode == "tensor" else 0)
        assert len(rec["ns"]) == 22
        assert costs.setdefault(case, price) == price
        assert states.setdefault((case, mode), rec["states"]) == rec["states"]
        times.setdefault((case, extra, mode), []).append(median(rec["ns"][1:]))
        log.write(
            json.dumps(
                {
                    "case": case,
                    "extra": extra,
                    "round": block,
                    "result": rec,
                    "input_sha256": hashlib.sha256(data.encode()).hexdigest(),
                }
            )
            + "\n"
        )
times = {key: median(samples) for key, samples in times.items()}
with (out / "summary.csv").open("w") as dest:
    writer = csv.writer(dest)
    writer.writerow(
        ["bits", "graphs", "tensor_ns", "memo_ns", "tensor_vs_10", "memo_vs_10"]
    )
    for e in (0, 4, 8, 12):
        modes = ("tensor", "memo")
        row = [10 + e, 5]
        row.extend(median(times[i, e, m] for i in range(5)) for m in modes)
        row.extend(
            round(median(times[i, e, m] / times[i, 0, m] for i in range(5)), 4)
            for m in modes
        )
        writer.writerow(row)
        print(*row)
