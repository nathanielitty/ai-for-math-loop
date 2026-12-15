# How far the deterministic ATSP implementation goes

**The deterministic steps now run together. The predicted speedup remains unmeasured.** The program accepts a directed cost matrix, handles exact rational prices and returns one optimal tour or reports that no tour exists. It uses the deterministic construction from the December draft. The randomized construction has a different guarantee and is outside this implementation.

For a short explanation, see [the illustrated guide](proof-guide.html#8-can-we-run-the-theoretical-speedup). For the measurements of the separate C++ prototype, see [the earlier benchmark](TENSOR.md).

## Run a small example

Use Python 3.10 or newer from the package directory. The reference uses the standard library.

```sh
python3 contraction/deterministic.py < examples/flip3.txt
python3 contraction/deterministic.py < examples/signed.txt
python3 contraction/deterministic.py < examples/six-switches.txt
python3 contraction/deterministic.py --exercise < examples/flip3.txt
make theory
make proof
```

The first three return costs 2, −43/30 and 0. The closing edge to city zero is implicit. For a missing edge use `x` or `-`. The input is a square matrix with one entry per ordered pair. The diagonal is ignored. A single vertex has cost zero by convention. A resource error gives no answer.

The default program chooses the parameters from the input. The `finite` policy sets h = 1 with one full block in each pass when the published schedule is too short or q falls below 3. This is an exact small-input variant. The draft also permits direct enumeration there. The `proposition-4.2` policy selects the full schedule once the required inequalities hold. Neither policy calls Held–Karp.

Use `--exercise` on the three-city example to force the representative-matching construction and two blocks in each pass, with h = 1 and h = 2. This creates 64-tour pools and queries of up to 128 copies. It leaves the contraction threshold unchanged. Larger exercises can become intractable even with just one more city. The code can enumerate exponentially many branches, subsets and assignments, with no practical time or memory guarantee.

## Why the recursive speedup is out of reach

The [published contraction proof](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex) gives sufficient inequalities for choosing the recursive parameters. The implementation tests them conservatively. For network size parameter s, put λ = ⌈log₂ s⌉. At the root, u = ⌊λ / 131072⌋. The code requires both u ≥ 1 and u⁵ ≥ λ⁴.

Since 131072 = 2¹⁷, raising 2¹⁷u ≤ λ to the fifth power gives 2⁸⁵λ⁴ ≤ λ⁵ whenever the second test passes. Dividing by λ⁴ gives **λ ≥ 2⁸⁵**. Even writing s as a binary integer then takes at least 2⁸⁵ bits. That number is a necessary threshold for this branch of this implementation. It is neither a city count nor a prediction of the crossover with Held–Karp. A different parameter analysis or contraction strategy could change it.

[Schedule.lean](proof/Schedule.lean) proves the arithmetic implication and the precise floor-division guard. [Lean 4.19.0 reports](results/theory/lean-check.txt) include the earlier cost and coverage theorems. The proofs assume the stated mathematical hypotheses. They do not verify the Python interpreter, network compiler, resource analysis or the external theorem.

## Implementation map

| Draft step | Implementation | What the code does |
|---|---|---|
| §§2, 6.3 | [deterministic.py](contraction/deterministic.py) | Clears denominators, shifts prices, scans each binary column, renews the cover and recovers a witness by fixing coordinates. Checks its original cost. |
| §6.1 | [sparsify.py](contraction/sparsify.py) | Builds weighted representative matchings by binary elimination. Breaks ties by sums of distinct powers of two. Forms subgraphs from conditional edge frequencies. Uses the input itself when it already satisfies both sparsity bounds. |
| §§4.1–4.4 | [blocks.py](contraction/blocks.py) | Computes the block parameters using integers and fractions. Builds the sumsets, chooses the minimum growth ratio, greedily covers projections and completes each sender with actual witnesses. |
| §§5.1, 6.2 | [localnet.py](contraction/localnet.py) | Guesses cell counts with row and column margins. Encodes subsets by rank. Uses separate row, column, aggregate, residue and sign constraints, then joins occurrences of each variable by equality paths. |
| Theorem D.1 | [d1.py](contraction/d1.py) and [ring.py](contraction/ring.py) | Uses scalar modular contraction, with a direct leaf, packet construction, recursive evaluations, exact interpolation and recovery. |

Each first-pass query uses a fresh decomposition of the old pool for each member of the tuple. Only their designated first copies contribute to the new totals. Each second-pass sender carries its full vector, even when another sender has the same projection. Greedy selection can choose either representative for completing a sum.

The [contraction theorem](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex) permits scalar modular entries. The sign gate contributes +1 or −1 directly. The circuit uses one more bit of precision than its number of binary variables. The signed sum is a nonnegative tour count bounded by the number of assignments, so reduction modulo that power of two preserves it exactly. The chosen size parameter covers wire count, vertex count, precision and the degree bound. The code rounds the degree requirement up using integer arithmetic.

The first four stages are connected to the contraction engine. On a direct root, the implementation sums over a copy’s rank and mark choices, eliminates uniquely determined outputs and combines partial totals across copies. It may cache all surviving choices for a cell-count pattern. This work can be exponential. Only a direct root has this shortcut. Recursive descendants use the generic tensor evaluator. The implementation’s finite-difference basis for cross-group terms is described in [the contraction notes](TENSOR.md).

## What the tests establish

[Reproducible tests](tests/theory.py) and [the run log](results/theory/tests.txt) cover the following cases.

- The matching tests retained all 336 checked restrictions of the tie-broken optimum across 15 graphs. The elimination runs discarded 281 dependent candidates.
- The block tests covered all 255 nonempty families of three-bit vectors. They checked feasibility of every output sum and coverage of each original member after each pass. A separate synthetic schedule checks the partition arithmetic.
- The signed tests compared 48 constrained tuple counts with exhaustive tour products. In 24 cases they also evaluated the full occurrence network over free assignments and their deterministic extensions.
- The optimizer matched permutation enumeration on all 729 three-city matrices with directed edge values missing, −2 or 7, plus 15 signed rational inputs, boundary cases and the worked examples. A separate disconnected example had no tour.
- The tests force one recursive level on a four-wire equality network. [The earlier contraction suite](results/theory/contraction.txt) also checks scaled numerical examples, including two levels. These small tests do not execute the natural large-input schedule.

### Measured paths

The [measurement script](bench/theory.py) ran in Python on logical CPU 4. After one warmup it recorded three solves of each example. The times cover normalization through witness verification, excluding input parsing and the independent permutation oracle. These examples show what executed. They are too small to establish a growth rate.

| Input | Policy | Cost | Queries | Largest network in wires | Recursive calls | Median |
|---|---|---:|---:|---:|---:|---:|
| Three cities | Finite | 2 | 58 | 374 | 0 | 9.12 ms |
| Three cities | Exercise | 2 | 52 | 9,156 | 0 | 261.48 ms |
| Signed prices | Finite | −43/30 | 327 | 506 | 0 | 164.10 ms |
| Six cities | Finite | 0 | 218 | 704 | 0 | 386.27 ms |

[Raw timings, input hashes and execution counters](results/theory/runs.json) are included. Reproduce with `taskset -c 4 python3 bench/theory.py` on Linux, choosing a logical CPU available on the host.

**The remaining research problem** is finding a useful contraction schedule at reachable sizes. The theorem gives an asymptotic bound in an unbounded model. Python’s finite memory, index widths and exponent sizes impose further limits. No run has established that the entire implementation realizes the stated asymptotic rate or beats optimized Held–Karp.
