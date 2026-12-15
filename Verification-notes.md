# What the second check establishes

**Exact ATSP · 14 December 2026 · Supplement to the proof review**

The deterministic argument still passes my review under the cited Boolean tensor contraction theorem. The accompanying Lean file establishes the cost reduction for arbitrarily many bits, subject to explicit hypotheses. The remainder of the running-time argument below is a mathematical check. The full ATSP theorem has not been machine-verified here.

## Read the Lean statement first

In [PoolCore.lean](proof/PoolCore.lean), start with `signedOptimal`, `Run`, `Initial` and `Rebuild`. The type `X` ranges over feasible solutions. For tours use one 0/1 coordinate per arc and let `n` be the number of arcs in each tour. The theorem proves that the returned solution costs at most every feasible competitor. No promise of a unique optimum is needed.

* **Objective.** Read the columns of shifted integer costs from left to right. The relationship between columns and the signed objective is an explicit hypothesis of `signedOptimal`. The proof accounts for the common shift using fixed tour length. For rationals, clearing positive denominators before this step is a separate elementary argument. Multiplication by their positive product preserves the order. The bit length of that product is bounded by the sum of the denominator bit lengths plus one.
* **A pool.** A list represents a witness decomposition. `Same` identifies lists with the same length and all the same coordinate totals. `Covers` quantifies over other decompositions, including those absent from the witness. `exactOffset`, `eligibleIff` and `firstIsOptimal` prove the no-wrap bound, eligibility equivalence and optimality of the first successful residue. `boundedScan` and `recoverFirst` connect the specification to the sequential scan and exact coordinate queries.
* **Renewal.** `BlockCover` assumes the completion property of the selected projection targets. `extendBlock` lifts witnesses without replacing the original full input. `loosenFirst` permits regrouping while keeping every component eligible. `chooseExtensions` and `sendOne` permit one chosen extension per input in the second pass. `dedupFirst` and `dedupSecond` permit merging equal totals at equal length. `transition` derives validity for the next bit. `optimizer` iterates this reasoning without assuming the true intermediate optima.
* **Existence.** `existsRun` starts with any feasible seed, the incidence bound and a nonempty list of binary columns. A single zero column covers an all-zero objective. The witness can retain all eligible singletons. This rules out vacuity and gives no efficiency guarantee. The optimality proof applies to every legal execution. Applying it to the fast algorithm requires checking that the compressed construction satisfies the formal specification.
* **Other steps.** `combineSparse` checks the final comparison given local optimality and preservation of a global optimum. `extractionTest`, `translate` and `cancelTranslation` check deterministic arithmetic within the randomized argument. Its sampling and failure bounds remain outside this formalization.

**Boundary of the proof.** Exact answers to feasibility queries, the small size and efficient construction of projection covers, the graph sparsification lemma, connectivity encoding, empty-family detection, bit complexity and contraction still require separate arguments. The file contains no executable fast ATSP solver. It does not assert a speed advantage on an individual instance.

## Independent check of the qualitative deterministic exponent

Here is a simpler parameter choice for the conclusion $2^{o(n)}B^{O(1)}$. This check uses the draft's greedy completion lemma and weighted sparsification. It also uses the [Boolean tensor contraction theorem, D.1](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex) with truncation length one. The [public Lean scope for that paper](https://github.com/openai/math/blob/main/lean/docs/378.md) specifies fixed-width counting. It does not by itself establish the general network interface.

**1. Choose the schedule by an integer budget.** Put $t=\lfloor\log_2 n\rfloor$, $h_i=2i^2$, $P_0=1$, $P_i=2h_iP_{i-1}$, $d_i=\lceil\log_2(P_i+1)\rceil$. Take the largest positive $J$ with

$$
(JP_J^2)^4\le t.
$$

Every fixed $J$ eventually fits. As $P_i=4^i(i!)^2$, we have $d_i=O(i\log(i+1))$. Hence $W=\sum_{i=1}^J 1/d_i$ tends to infinity by the divergence of the reciprocal logarithmic series. Choose the largest integer $q$ with $1024q^2\le W$. Then $q\to\infty$ and $q\le J\le t^{1/4}$. The tests are integer or rational comparisons. Use ordinary exact enumeration for the finite initial range where the parameter, capacity or arity checks fail.

**2. Fit both passes.** Split the schedule as soon as the partial sum reaches $W/2$. Give block $i$ width at most $\lfloor n/(qd_i)\rfloor$, shortening the final block of each pass. The capacity in either part is at least

$$
\frac n q (W/2-1)-J \ \ge\ 128qn
$$

eventually. This covers every arc after Lemma 6.1. The projection universe for a block has at most $2^{n/q}$ possible totals. Lemma 4.1 therefore gives at most $2^{n/(q h_i)}O(1+n)$ children. Since $\sum_i1/h_i<1$, each tree has at most $2^{O(n/q+J\log n)}=2^{o(n)}$ nodes. The single global second pass bounds the number of trees at the next bit independently of the number of preceding bits. Polynomial work on these lists and multiplication by the number of cost bits preserve the bound.

**3. Check the tour queries without ranks or hashing.** For each of $r\le P_J^2$ copies, use a selection bit and a marked-selection bit per available arc, and one mark per vertex. Force vertex 1 unmarked. Group consecutive vertices into $\lceil n^{1/4}\rceil$ nearly equal groups. Row and column tests check exactly one outgoing and incoming selected arc at every vertex. They also require the marked-selection bit to equal the selection bit times the mark of the tail and of the head, respectively.

These constraints allow exactly the unions of cycles avoiding vertex 1 to be marked. For marked vertices $U$ and selected permutation $\pi$, the sign $(-1)^{|U|}\operatorname{sgn}(\pi|_U)$ equals $(-1)^a$ for $a$ marked cycles. Every extra cycle cancels by pairing markings that differ on that cycle. Use independent marks for each copy and take the product sign. Count positive and negative assignments separately. Their difference counts exactly the qualifying tuples of tours. See also [arXiv 2611.02548, Appendix E.1](https://arxiv.org/pdf/2611.02548#page=24).

Rows count marked inversions internal to one tail group. Columns count inversions with different tail groups and equal head group. The other inversions follow from group-pair counts. These intermediate values have unique encodings. Check prescribed totals per edge and modular sums in blocks of at most $\lceil\sqrt n\rceil$ arcs, then combine the subtotals. The constant bound on group memberships per copy keeps total occurrences $O(nqr)$. The sign and subtotal overheads are $O(r\sqrt n\log n)$ and $O(rq\sqrt n\log n)$. The largest row or column test has arity $O(n^{3/4}q^2)$ from the degree bound. All other tests have arity at most $\sqrt n(\log n)^{O(1)}$. Thus all fit $s^{9/10}$ eventually for $s=\Theta(nqr)$.

**4. Bound the total.** The network uses equality paths to copy bits. With $P$ one larger than the Boolean variable count, a count modulo $2^P$ is exact. D.1 gives an exponent bounded by

$$
O\left(\frac{nqr}{\sqrt{\log n}}\right)
   = O\left(\frac{n}{(\log n)^{1/4}}\right)=o(n)
$$

because $qr\le JP_J^2\le t^{1/4}$. The sparsification exponent $O(n\log q/q)$ is also $o(n)$. Adding the exponents and retaining polynomial factors in the total input length $B$ proves the qualitative bound under the stated ingredients. This alternative calculation makes no claim about the sharper iterated-log rate.

## Replay and provenance

Run from the repository root with Lean 4.19.0 and its standard library. No external Lean library is required.

```sh
lean -DwarningAsError=true proof/PoolCore.lean
```

The checked copy compiled with zero warnings and errors on Lean 4.19.0, commit `6caaee842e94`. The 22 axiom reports contained only subsets of `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders or extra declared axioms. A clean replay establishes the formal statements. The correspondence of those statements to the paper still needs review.

| SHA-256 | File |
|---|---|
| `ee3d972ade681dfbe51ce05a1195eda60a01c3235c204c088b0415ce90fa2dbb` | December manuscript, 22 pages |
| `95f8fecc2c3e78276d68e0379dca8246726fd8e8ab31096cb16eae0b1cd6cbe4` | PoolCore.lean |

## Priority recheck

The December arXiv listings in the original seven categories were unchanged on recheck. A further 2,472 distinct December titles across cs.SC, cs.CG, cs.DC, math.IT and cs.AI were screened by keywords after deduplication. That brings the two screens to 11,871 distinct arXiv records. The additional listings were capped at 2,000 entries per category. A repeat [Hexagon ATSP search](https://hexagonmath.org/search?q=ATSP) again found [Tulsyan, Theorem 1.5 and §11](https://hexagonmath.org/pdf/2610.00672v1), with polynomial dependence on numerical weight magnitude. [Koana, Kumabe and Nederlof, §5.1](https://arxiv.org/pdf/2612.05927#page=12) preserve an optimum while sparsifying. Neither establishes the combined guarantee assessed here. [Stoian](https://arxiv.org/abs/2405.03018) already improved Bellman–Held–Karp's running time in 2024.

I found no verifiable earlier match for the combination of general directed inputs, arbitrary binary rational costs, deterministic exact optimization and $2^{o(n)}B^{O(1)}$ bit time. The limits of the original search still apply, including unavailable licensed indexes and unpublished work. Phrase priority as “to our knowledge.”
