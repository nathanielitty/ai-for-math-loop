# Exact ATSP and the contraction experiments

[Plain-English proof guide](proof-guide.html) · [Lean files](proof/) · [Reproduction instructions](README.md)

**The C++ transfer solver matched all 57 optimal costs.** It beat dense Held–Karp on 20 graphs. Memoized Held–Karp was faster on all 57. The transfer solver also handled the 17-city benchmark that exceeded the tour limits of the earlier pool implementations. The full subexponential algorithm in the December 2026 draft remains unbenchmarked.

## What could improve?

The [classical Bellman–Held–Karp recurrence](https://arxiv.org/abs/2405.03018) uses O(n² 2ⁿ) additions and comparisons in the worst case. The December draft’s deterministic Theorem 1.1 gives a proposed $2^{o(n)}\,\mathrm{poly}(B)$ bound in bit operations, where B is the binary input length. With B polynomial in n, the proposed bound is subexponential in the city count. Large constants, preprocessing and the parameter thresholds leave the practical crossover unknown.

The draft uses bounded excess cost to ask small modular questions while reading even very long prices. A fast overall bound also needs sparsification, a short cover after each digit and a sufficiently efficient contraction for each query. Lean checks the cost and coverage arguments under explicit hypotheses. The C++ solver still has an exponential subset state space. Its timings cannot establish or refute the full bound.

## Which program is which?

These measurements predate the [integrated deterministic solver](DETERMINISTIC.md). Its network construction and separate measurements are described there.

| Program | What it runs | Where the work goes |
|---|---|---|
| `python3 contraction/queries.py --pooled --cells` | Draft §§2 and 4, one full coordinate block per pass and h = 1. Uses the §6.2 cell ranks and signs. | Exact tensor queries, with fused checks. The full initial block enumerates all feasible tour vectors. |
| `python3 contraction/queries.py --pooled` | The same pool schedule with a different representation of the query | One outgoing choice per row, signed partial sums and early checks. |
| `python3 contraction/queries.py` | The §2 update with implicit one-tour pools | Keeps earlier window conditions. Avoids enumerating the initial tour family. |
| `./atsp tensor` | A finite-size adaptation of the cost update with local four-copy pools | Shares partial paths using subset states and shifts rows of bits. The 57-case table below measures this version. |
| `./atsp pool3` and `./atsp pool4` | Earlier §3 and §4 experiments | Search and indexing over an explicit tour catalog. See the [original study](benchmark.html). |

The original Python reference in `queries.py` implements deterministic queries of types (a) and (b) in §2.3. It omits the randomized hash procedure, weighted sparsification and the large-instance block schedule. Fusing many constraints into one tensor can violate the degree hypothesis of the contraction theorem. These older experiments leave out steps needed for the asymptotic bounds.

## Measurements

The times below are microseconds. Each cell is the median across the indicated graphs of each graph’s median time. The last column chooses the fastest Held–Karp baseline **on each graph** before aggregating. This is a demanding retrospective comparison. It does not provide an automatic rule for selecting a solver in advance.

| Graph family | Graphs | Transfer | Dense HK | Memoized HK | Batched HK | Best HK |
|:--|--:|--:|--:|--:|--:|--:|
| Complete, 8 cities | 1 | 81.494 | 0.361 | 5.370 | 1.132 | 0.361 |
| Complete, 12 cities | 3 | 3,913.532 | 7.314 | 933.433 | 35.948 | 7.314 |
| Complete, 16 cities | 3 | 104,367.002 | 161.245 | 31,477.609 | 791.645 | 161.245 |
| Three outgoing arcs, 16 cities | 5 | 59.983 | 149.943 | 6.212 | 765.817 | 6.212 |
| Three outgoing arcs, 22 cities | 5 | 358.838 | 76,164.970 | 47.279 | 135,408.858 | 47.279 |
| TSPLIB br17 | 1 | 182,476.324 | 317.319 | 73,087.266 | 1,741.960 | 317.319 |

The dense baseline won 32 graphs, covering all complete instances and br17. The memoized baseline won the other 25, all sparse. The transfer solver beat the dense baseline on all 20 sparse instances at 16, 18, 20 and 22 cities. It beat the batched baseline on 23 of 57 graphs. Its record against the fastest baseline was 0 of 57. Even if we had chosen the memoized solver in advance for every case, the record would have been the same.

On sparse graphs the dense table includes many unreachable states. The memoized solver follows existing arcs, applies degree tests and handles forced moves without caching those states. The transfer solver also avoids impossible paths, but each weight bit requires another pass over the prefix graph. It also performs local pool checks. On br17 the transfer run built 515,073 states and 3,819,376 transitions. It returned cost **39**. On the same eight-city input as the [old catalog run](results/cases.csv), the old §4 program took 1.204 seconds and the transfer version took 81.494 microseconds. The two builds and algorithms differ, so that comparison cannot isolate the effect of contraction.

The C++ baseline implementations use a contiguous vectorized table, a memoized search with degree tests, and the batch structure of [Stoian’s Algorithm 1](https://arxiv.org/pdf/2405.03018#page=3) with a classical min-plus kernel. These are local implementations. We did not measure a universal best implementation or an asymptotically fast min-plus kernel.

The [driver](bench/transfer.py) ran the 42 original inputs plus 15 complete graphs on logical CPU 4 of an AMD Ryzen 5 9600X. It randomized solver order for each input. Each process ran one warmup, then 21 timed repetitions below nine cities or five otherwise. Timing includes data structures, optimization and reconstruction. Parsing, shared normalization and independent tour checks fall outside it. Sub-microsecond timings are sensitive to timer resolution and harness overhead.

[All sizes](results/tensor/summary.csv) · [Every instance](results/tensor/cases.csv) · [Every repetition, returned tour and input digest](results/tensor/raw.jsonl) · [Compiler, hardware and source hashes](results/tensor/environment.json)

### How much does reading more digits cost?

We repeated the five sparse 22-city cases with all prices multiplied by 1, 16, 256 and 4,096. Those factors append 0, 4, 8 or 12 zero bits to the integer prices. The graph, ranking of tours, arithmetic width of each solver and number of states it reported stayed fixed. We checked each returned route and divided its cost by the factor to recover the same original optimum.

| Price bits | Transfer passes | Transfer time relative to 10 bits | Memoized HK relative to 10 bits |
|--:|--:|--:|--:|
| 10 | 10 | 1.0000 | 1.0000 |
| 14 | 14 | 1.1476 | 1.0021 |
| 18 | 18 | 1.2954 | 0.9977 |
| 22 | 22 | 1.4313 | 0.9958 |

The [driver](bench/precision.py) ran nine rounds on CPU 4 with a shuffled order in each round. Each round used a fresh process per graph, scale and solver, one warmup and 21 timed repetitions. We took the median within each process and then across rounds. The table reports the median of the five within-graph ratios. It is a separate run from the 57-graph study. The result is consistent with a cost per digit. It does not isolate every source of overhead or predict a crossover on larger graphs.

[Summary](results/precision/summary.csv) · [Raw samples](results/precision/raw.jsonl) · [Build and settings](results/precision/environment.json)

### Timings for the direct implementation of the pool logic

The four-copy Python reference used 23 queries on [flip3](examples/flip3.txt), 133 on [signed](examples/signed.txt) and 76 on [six-switches](examples/six-switches.txt). Its row-based medians were 6.80, 79.45 and 69.04 milliseconds respectively. The cell-based median for flip3 was 352.72 milliseconds. The C++ baseline won all three tiny examples. Language, normalization, interpreter overhead and representation differ. These timings show whether the reference can be used interactively on examples. They cannot estimate an asymptotic speed ratio. [Reference samples](results/tensor/reference.csv) include a warmup followed by five Python or 21 C++ samples.

## How the reference answers a query

1. [queries.py](contraction/queries.py) clears rational denominators and shifts all costs uniformly. In four-copy mode it builds pools using greedy covers of pair sums twice. The first pass enumerates distinct feasible projections by fixing outgoing choices and asking whether a completion exists. The second pass merges the resulting pair totals across old pools. Both passes use a full block. With four copies, the modulus is 9n + 1. At the last bit, fixing the first copy’s outgoing choices recovers a tour.
2. [cells.py](contraction/cells.py) partitions the vertices into ⌈n^(1/4)⌉ consecutive groups. It enumerates cell sizes with the required row and column margins. A bit string specifies the lexicographic rank of a selected subset in its cell. The checks reject unused ranks, enforce one incoming and outgoing arc, and test total and modular constraints. The sign counts inversions within tail groups, then within head groups for different tail groups, then across both. The root cannot be marked. Toggling any other cycle cancels the two contributions, leaving exactly the tours. Intermediate deterministic values are calculated inside a fused check.
3. The alternative row representation tracks used heads, marked heads and tails, and the modular sums. It adds signed contributions that reach the same state. The `--direct` option instead sums literal assignments in the one-hot representation. A network with m wires has at most 2^m assignments with contributions 0, 1 or −1. Precision m + 1 bits distinguishes every possible final nonnegative count modulo 2^(m+1). In the cell version each branch has its own precision. Branch counts are added as integers.
4. In the default singleton mode, each prior window remains as a constraint. Its divisor is 3n + 1. Each earlier filter stays valid because a tour that can still win must have survived every earlier window. The number of predicates can grow with the input precision.

### What the recursive engine exercises

The reference follows the scalar case ℓ = 1 of the [Boolean contraction theorem](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex) and its [constructive proof](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex). The proof sets λ = ⌈log₂ s⌉ and the first parameter u = ⌊λ / 131072⌋. Even u ≥ 1 needs s > 2^131071. The other inequalities are stronger. The reference uses the leaf rule on all practical inputs. The ordinary row and cell evaluators simplify the sum at those leaves.

[ring.py](contraction/ring.py) performs exact arithmetic modulo a power of two with an extension polynomial irreducible modulo two. [d1.py](contraction/d1.py) balances labels by conditional expectation, packs wires, evaluates deformed matrices, enumerates cross-group terms under a precision budget, contracts child networks, interpolates and recovers the value at zero. It retains each tensor’s creation precision. One implementation change uses the finite Newton expansion on each tile. The b-th forward difference vanishes on powers of degree below b. The higher coefficients have at least b + 1 factors of two, so each difference has the required divisibility. The engine checks divisibility on retained modes.

`--scaled` forces one artificial level with (r,a,u) = (3,1,1). The tests also exercise two levels and a mode with precision weight two. These runs check numerical identities on small networks. The scaled calls intentionally bypass the size and shrinkage hypotheses. They supply no evidence for the theorem’s large-input running time.

## Why the practical transfer works

The [C++ transfer solver](src/transfer.hpp) uses exponentially many subset states in the worst case. Its main saving over the catalog is sharing paths that leave the same cities to visit and end at the same city. It never calls a Held–Karp solver. Its state space has the same underlying subset structure.

For a state v let Bᵥ be the cheapest old prefix cost. A bit at position k records whether some new prefix costs 2Bᵥ + k. At an edge u → v with old cost c and next digit d, define s = Bᵤ + c − Bᵥ. This is nonnegative. Shift the row for u by 2s + d, combine incoming rows by OR and keep positions 0 through 2n. Nothing shifted out of range can re-enter it during that bit. The first set position λᵥ is the increase over twice Bᵥ. Reprice the edge to 2s + d + λᵤ − λᵥ for the next bit. It is safe to store every slack greater than n as n + 1.

For the last four or fewer unvisited cities, a suffix is one of at most 24 orders. For a fixed cut state let σ = Bᵥ + c(suffix) − μ, where μ is the old global minimum. Retain orders with σ ≤ n. Group their labels into fours using the two pairing passes proved in `listCover`. For each total, intersect the exact set of possible first labels with the live list. Every live label is recovered. A total can also have other decompositions. **This local operation checks coverage and is redundant for speed.** The gain comes from sharing prefixes.

Shift each terminal row by 2σ plus the suffix digit sum. The first position Δ in the combined row gives μ′ = 2μ + Δ. Update σ to λᵥ + 2σ + the suffix digit sum − Δ. Retaining the best prefix per state for reconstruction is valid because every prefix at that state admits the same suffixes.

## Evidence and limits

- [Transfer.lean](proof/Transfer.lean) adds 11 checked theorems. `cutExact` assumes complete compatible prefix/suffix families, correct prices and exact prefix rows. `checkedTour` assumes exact steps, fixed tour length, matching shifted digits and a feasible witness at the final cost. [Lean 4.19.0 output](results/tensor/lean-check.txt) shows the requested axiom reports. The Lean files do not certify source code, graph encoding, the counting engine, resource bounds or novelty.
- [C++ tests](results/tensor/tests.txt) include every four-city matrix whose 12 directed off-diagonal entries are absent, −2 or 7. Each of the seven solvers matched permutation search on those 531,441 matrices. There were 324 further inputs. For the transfer solver a separate oracle checked 4,214 whole output windows across 165 graphs and all 16,995 distinct four-copy totals on 24 suffix orders. [Sanitizer checks](results/tensor/sanitize.txt) covered the quick suite and window tests.
- [Python checks](results/tensor/contraction.txt) compare 39 scaled contractions with direct results, check marks on all fixed-point-free permutations through seven cities, and test ordered tuples with prescribed totals and modular conditions. The three-city switch and two-city pooled example also run through forced recursion. These are finite tests.
- The C++ transfer caps are 60 vertices, 1.8 million states and 16 million transitions. The row reference permits 200,000 states per frontier. The projection and pair lists have a 600-entry cap. Literal one-hot calls permit 25 wires. The cell reference permits 20,000 branches and 22 wires per branch. The scaled command permits ten wires. Costs can exceed machine integers. Work can still become impractical below these limits. A limit error leaves feasibility undecided.
