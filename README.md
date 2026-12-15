# Exact ATSP · proof and solver experiments

[Plain-English guide](GUIDE.md) · [Interactive guide for local use](proof-guide.html) · [Implementation and results](TENSOR.md)

[Proof and priority review](ATSP-review.md) · [PDF edition](ATSP-review.pdf) · [Verification notes](Verification-notes.md) · [Independent checks](check_atsp.py)

The algorithm reads one digit of every edge cost at a time. The guide explains how a tour that starts behind can still win, why regrouping tours works and where to find each argument in Lean.

The Python reference connects the draft’s deterministic two-pass construction to signed tensor queries. The C++ transfer solver uses the same cost update and local four-copy pools with shared subset states. It matched the best cost on all 57 benchmark inputs. It beat dense Held–Karp on 20 sparse graphs. Memoized Held–Karp beat it on all 57. The full asymptotic algorithm remains unbenchmarked.

## Deterministic reference

The [deterministic solver](DETERMINISTIC.md) now connects weighted graph reduction, both block passes, local signed counting networks and the recursive contraction engine. All ordinary measurements used direct leaves. The theoretical speedup remains unmeasured. [The guide](proof-guide.html#8-can-we-run-the-theoretical-speedup) explains the size threshold.

```sh
python3 contraction/deterministic.py < examples/flip3.txt
python3 contraction/deterministic.py --exercise < examples/flip3.txt
make theory
```

Run these commands from the package directory with Python 3.10 or newer. The exercise uses deliberately small blocks to test both passes. Keep the exercise to the three-city example because its copy counts can make other cases expensive. [Schedule.lean](proof/Schedule.lean) adds two theorems about the recursion threshold to the cost proofs.

## Run locally

Use Linux, a C++20 compiler, GNU Make, GMP with its C++ headers and Python 3.10 or newer. Lean is needed only for the proofs. Run from the project directory.

```sh
make
./atsp tensor < examples/flip3.txt
./atsp tensor < examples/six-switches.txt
python3 contraction/queries.py --pooled --cells < examples/flip3.txt
python3 contraction/queries.py --pooled < examples/signed.txt
python3 contraction/queries.py --cells --scaled --pooled < examples/two.txt
```

The three-city example returns cost 2 via 0 → 2 → 1 → 0. The six-city example returns 0. The two-city example forces a scaled recursion for testing. For a larger demonstration of one recursive step use `python3 contraction/queries.py --scaled < examples/flip3.txt`. This can take tens of seconds. The Python reference needs only the standard library.

To run the earlier catalog implementations and the comparison solvers, use the same input format.

```sh
./atsp pool3 < examples/signed.txt
./atsp pool4 < examples/sparse22.txt
./atsp memo < examples/sparse22.txt
./atsp stoian < examples/dense6.txt
./atsp hk < examples/dense6.txt
./atsp enumerate < examples/dense6.txt
```

The signed example has optimum −43/30 and tour 0 → 2 → 1 → 3 → 0. The 22-city example has 35 tours and optimum 8449. Set `ATSP_SEED` to vary the §3 proposal order. An optional second argument repeats the solve within one process, resetting the seed each time.

Input is a vertex count followed by a square directed cost matrix. Use signed decimal integers or fractions with positive denominators. Use `x` or `-` for a missing arc. The diagonal is ignored. Vertex indices start at zero, and the output omits the closing zero. One vertex has cost zero. Two vertices require both arcs. A null cost with an empty tour means infeasibility. A C++ resource limit produces a message and exit code 2, never an infeasibility result. Reported costs use the original rational weights. The code clears denominators with an LCM and shifts negative weights uniformly. The C++ transfer solver uses GMP costs and 128-bit windows. The remaining C++ modes choose 32-bit, machine-long or GMP integer arithmetic using a conservative bound.

## What the C++ code implements

- **`tensor`** shares partial routes, checks a local four-copy decomposition on suffixes, and propagates achievable costs using shifts and unions. [Technical details and limits](TENSOR.md) explain how it differs from the two-pass reference.
- **`pool3`** follows §§2–3 with k = 2, p = 4. It draws j = 3 or 4 and samples productive entries with replacement. For an unsampled pool M, it tests for a witness in Dⱼ₋₁(S − M) by partitioning the residual multiset into selected and leftover tours. The search chooses a rare arc first and remembers failed states by remaining budget. Each accepted translate supplies a concrete hitting witness. The code pads it with copies of the new minimizer and removes duplicates. Proposals use a seeded pseudorandom generator. Every successful renewal covers all eligible tours by construction, so this version does not rely on a probability of hitting them.
- **`pool4`** follows §§2 and 4 with one full block per pass and h = 1. Greedy pair sums cover the eligible family of each productive old pool. The second pass combines the explicit totals across old pools. A compact index stores two tour IDs per occupied bucket. It compares full packed totals to resolve collisions. The query M − x ∈ 3F tries one more tour and checks the complement in the pair index. It can recover decompositions absent from the original witnesses.
- **`hk`** evaluates Bellman–Held–Karp with one fixed start, a contiguous subset table and a vectorized minimum across next destinations. **`memo`** uses the same recurrence top down with a flat hash table, exact keys, forced moves and degree tests. The DFS tour oracle uses the same degree tests. **`stoian`** implements the fixed-start batching in [Stoian’s Algorithm 1](https://arxiv.org/pdf/2405.03018#page=3), with a vectorized classical min-plus kernel. The [recent asymptotic min-plus result](https://hexagonmath.org/2612.01673v1) supplies no timing for these kernels. This comparison makes no claim to cover the fastest possible hardware, all public solvers or the best theoretical matrix-product exponent.
- **`enumerate`** times generation and direct scoring of the entire feasible family. It is a control. Neither catalog mode dispatches to Held–Karp, this scoring control or an assignment solver.

### Why the §3 changes preserve coverage

For k = 2, the number of distinct extracted totals and stored pools is at most 5ᵐ, and 5ᵐ ≤ 1/ρ. With exact counts, the ratio threshold in Algorithm 1 therefore accepts every nonempty residual. At least one sampled pool qualifies, so the batch-size test always passes. The implementation only needs nonemptiness. For sampled entries, it cycles through their eligible lists to construct sums hitting every required tour. For unsampled entries, a single residual witness U gives U + x for every eligible x by (3.2). It skips a redundant hit only after another retained pool already covers that tour. Initialization uses grouped feasible tours with padding. This replaces the hashing and probability estimates with explicit witnesses. It does not reproduce the draft’s runtime.

### Practical limits

The input interface accepts up to 60 vertices. The explicit tour oracles stop after two million search nodes. Section 3 allows 768 tours, up to 600 distinct used arcs, and three million extraction states. Section 4 allows 5,040 tours, 512 distinct used arcs and 13 million candidate pairs per cover. The pair index uses quadratic space in the number of tours. Larger instances can exceed memory well before the vertex limit. The DP solvers cap n at 26 and apply table size checks. These C++ modes omit the recursive contraction algorithm, the full sparsification pipeline and the asymptotic parameter schedule. In particular, the measured §3 solver uses k = 2 instead of the large-n choice tied to q². The draft’s choice of q first reaches 3 at n = 2^59049.

## Proof and verification

```sh
make proof
make check
make exhaustive
make windows
make contraction
```

Use Lean 4.19.0 with the standard library. [Transfer.lean](proof/Transfer.lean) adds 11 theorems about the bounded cost rows and the final signed objective. See [the proof guide](proof-guide.html) and [the checks](results/tensor/lean-check.txt). If necessary set `LEAN` to the absolute path of the compiler. [PoolCore.lean](proof/PoolCore.lean) preserves the original cost argument. [Active.lean](proof/Active.lean) adds 19 theorem declarations. The central statements are `pairedRebuild`, `fourLookup`, `groupSignedOptimal`, `paddedHit`, `explicitHits` and `listCover`. The last constructs a cover of a finite list of length m with exactly ⌈m/4⌉ entries before deduplication, using two adjacent-pair passes and padding. This is a witness for existence. The C++ greedy rule can use different pairs.

The group proof assumes that every emitted pool is admissible and the emitter hits each eligible component. The two-pass proof assumes a valid pair plan. The file proves these conditions suffice and provides concrete constructions. It also proves the one-survivor early return. Lean checks the mathematical statements. It does not verify the C++ implementation, the full graph-to-tensor reduction, the probabilistic hash procedure or either asymptotic rate. The [axiom reports](results/tensor/lean-check.txt) use only standard Lean axioms.

The in-process exhaustive test checks all 531,441 four-city instances over absent, −2 and 7 arcs against permutation enumeration. The [Python suite](tests/check.py) checks tours and costs on 324 more graphs. The transfer solver runs on all 324. Each catalog mode runs on 233 of those, with 12 further §3 seed replays. See the [C++ tests](results/tensor/tests.txt) and [reference tests](results/tensor/contraction.txt). Rebuild a sanitizer binary for a smaller suite with the following commands.

```sh
g++ -std=c++20 -O1 -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie src/main.cpp -o checked -lgmpxx -lgmp
python3 tests/check.py ./checked --quick
```

## Reproduce the current comparison

```sh
python3 bench/transfer.py --quick --out smoke-transfer
python3 bench/transfer.py --out rerun-transfer --cpu 4
python3 bench/reference.py > rerun-reference.csv
python3 bench/precision.py --cpu 4 --out rerun-precision
```

For strict CPU affinity in the reference command, prefix it with `taskset -c 4` or choose an available logical CPU. The [57-case measurements](results/tensor/cases.csv) and the [tiny integration examples](results/tensor/reference.csv) have separate timing methods. See [the report](TENSOR.md). Both C++ drivers accept the CPU and TSPLIB options described below.

The [precision experiment](results/precision/summary.csv) multiplies the same input prices by powers of two. This keeps the ranking of tours fixed while varying the number of bit passes. [Section 7 of the guide](GUIDE.md#7-should-the-solver-at-least-tie-heldkarp) explains how the timing comparison relates to the proposed running-time bound.

The archive uses neutral solver labels `pool3` and `pool4` and the module `contraction/queries.py`. Existing timing files retain their measured values. The environment records for the two earlier runs identify the builds used at measurement time. Renaming the command labels changed the main source and binary hashes. [The precision run](results/precision/environment.json) records the current C++ build.

## Original catalog benchmark

[The original interactive report](benchmark.html) and the files immediately under `results/` record the previous build and its hashes. The new results and hashes live in `results/tensor/`. To repeat the older comparison with the current build, run the following commands.

```sh
python3 bench/run.py --out smoke --quick
python3 bench/run.py --out rerun --cpu 4
```

Choose an available logical CPU, or omit `--cpu`. The full run downloads the public [TSPLIB br17 file](https://comopt.ifi.uni-heidelberg.de/software/TSPLIB95/atsp/br17.atsp.gz) and verifies its SHA-256. Use `--br17 PATH` for a local gzip copy or `--skip-tsplib` for a fully offline synthetic run. Choose a fresh output directory each time.

All timing fields are nanoseconds. Each instance has a median across repetitions after one warmup. The summary has medians across graphs, and its ratio columns are medians of the paired time ratios. The best Held–Karp result is the smallest of the three medians for that graph. The timing includes building the solver’s data structures, solving and tour reconstruction. Input parsing, shared normalization and independent witness checks are outside the timer. Results include [every measurement](results/raw.jsonl), [per-case costs](results/cases.csv), [aggregate timings](results/summary.csv) and [environment and source hashes](results/environment.json). The records cover fixed seeded examples on one machine. A comparison of these medians is descriptive.

Manuscript SHA-256 `ee3d972ade681dfbe51ce05a1195eda60a01c3235c204c088b0415ce90fa2dbb`. The manuscript and private correspondence are excluded from the package.
