# Exact ATSP with arbitrary rational costs

**Proof review and priority search · 14 December 2026**

Reviewed the 22-page December draft *Subexponential algorithms for the asymmetric traveling salesman problem with arbitrary weights*. Page and equation numbers below refer to that draft. The original is unchanged.

## Assessment

**Theorem 1.1 passes my mathematical review assuming the stated Boolean tensor contraction theorem.** I found no counterexample or fatal gap in the reduction. The deterministic argument applies to every finite directed input with binary-encoded rational arc costs, including ties, negative costs, missing arcs and graphs without a tour. The faster randomized algorithm decides feasibility exactly and returns a feasible tour whenever possible. Its optimality guarantee is at least 2/3 **per input**, over its internal randomness. A single run can return a suboptimal tour.

I checked the interface of the external contraction theorem against its source. I did not independently reprove the entire contraction theorem or formally verify the draft. The [scope of OpenAI’s Lean development](https://github.com/openai/math/blob/main/lean/docs/378.md) describes a fixed-width counting theorem. It should not be cited as machine verification of this ATSP result or of the precise general network interface used here.

**Priority looks promising for the combined guarantee.** I found no earlier substantiated result giving a classical exact algorithm on arbitrary digraphs in $2^{o(n)}B^{O(1)}$ bit operations, with $n$ vertices and total binary input length $B$. Several ingredients and weaker improvements have clear predecessors. The most distinctive contribution appears to be the two constructions that renew covers of near-optimal solutions without incurring a factor polynomial in the numeric weight range.

Suggested claim for the paper, subject to updating the search at submission time:

> To our knowledge, this is the first deterministic exact algorithm for ATSP on general directed graphs with arbitrary binary-encoded rational costs that runs in $2^{o(n)}B^{O(1)}$ bit operations. The principal new step is a reduction from linear optimization to feasibility queries on several copies of the feasible family, with query size independent of the original cost precision apart from polynomial preprocessing.

### What “improvement” means

This replaces the Bellman–Held–Karp approach. It does not accelerate an individual update of its recurrence or improve the Held–Karp LP relaxation. For $B=n^{O(1)}$ the resulting worst-case **bit time** is subexponential in $n$. With unbounded $B$, the guarantee retains its polynomial factor in $B$. Reading a sufficiently long input can itself take exponential time in $n$. No pointwise runtime or space advantage follows.

The parameter scale alone rules out interpreting the proof as a practical benchmark. In §6.3 the randomized choice $q=\lfloor(\log_2 n)^{1/10}\rfloor$ first satisfies Lemma 6.1’s $q\ge3$ at $n=2^{59049}$. This only identifies when that choice becomes admissible. The crossover remains unknown. A correct uniform implementation can use ordinary Held–Karp below the regime where the parameter and arity checks hold.

### The fixed-base target and an additive bit-complexity corollary

For any fixed $0<\varepsilon<1$, $\log_2(2-\varepsilon)>0$. If the exponent is $f(n)=o(n)$, then $f(n)<n\log_2(2-\varepsilon)$ eventually. **Both rates in Theorem 1.1 therefore clear the fixed-base target**, with the stated polynomial input factor. Here $B$ denotes the whole input, not a cap on bits per arc. For a simple graph with at most $b$ bits per rational cost, the explicit encoding has length $O(n^2(b+\log n))$ under a conventional edge-list or matrix representation.

**Additional consequence of Theorem 1.1.** The dependence on original precision can be separated even for inputs with extremely long weights. After the small-graph and parallel-edge cases, let $m\le n^2$ be the number of arcs. If $m<n$ there is no tour. Apply the rational [Frank–Tardos theorem, as stated in Theorem 6.4 here](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.66/LIPIcs.ITCS.2026.66.html) with threshold $K=2n+1$. In polynomial input time it produces integer weights $v$ with

$$
\|v\|_\infty\le 2^{4m^3}K^{m(m+2)},\qquad
\operatorname{sign}(w^\top z)=\operatorname{sign}(v^\top z)\quad\text{when }\|z\|_1<K,\ z\in\mathbb Z^m.
$$

For two tours $x,y$ the vector $z=x-y$ has $\ell_1$ norm at most $2n$. All pairwise comparisons, including ties, survive. The new instance has polynomially many bits in $n$. Run Theorem 1.1 on it and evaluate the returned tour on the original input. The resulting time bound is

$$
B^{O(1)}+2^{o(n)}
$$

with the same respective exponents after absorbing polynomial factors in $n$. This is a derived corollary. The compression alone would not suffice for a cost-distribution algorithm polynomial in the largest weight, since the compressed **values** can still be exponentially large. A bound independent of input-reading cost would need a different computational model.

## 1. Why the reduction works

### Exact costs and prefix updates · pp. 3–5

Let $D$ be the product of the positive denominators. Its bit length is at most one plus the sum of their bit lengths. Clearing denominators and shifting every arc cost by a common constant preserves all tour comparisons, since every tour has $n$ arcs. Each normalized cost has $O(B+1)$ bits. In a general Boolean family use the complement substitution at negative coordinates, then take $N=m$. These operations preserve ties.

Write $\mu$ for the old optimum, $c'=2c+d$ for the next prefix and $\Delta=\mu'-2\mu$. Every feasible $x$ has $0\le d(x)\le N$, so $0\le\Delta\le N$. Integrality gives

$$
c(x)>\mu+N\quad\Longrightarrow\quad
c'(x)-\mu'\ge 2(N+1)-N>N.
$$

Thus every new active solution was active previously, including at equality on the window boundary. If $M=x_1+\cdots+x_p$ is admissible, then in **any** feasible decomposition the nonnegative excesses sum to at most $pN$. Consequently any covered $x$ satisfies

$$
0\le c'(x)-2\mu\le (2p+1)N.
$$

The modulus must exceed this upper endpoint. The draft’s extra one is correct. An optimum is covered, so scanning residues $0,\ldots,N$ finds the true $\Delta$, and fixing bits with feasibility queries recovers an optimizer. The test in $[\Delta,\Delta+N]$ then selects exactly the eligible solutions among those covered. Extra covered solutions outside the window do no harm. This proves the inductive step provided the list is renewed correctly.

### Deterministic renewal · pp. 10–12

For a nonempty projection set $A$, the product of the $h$ successive sumset ratios from $h$ to $2h$ is at most $Z$. Some ratio is at most $Z^{1/h}$. The translate $u+(i-1)A$ has the same size for every $u\in A$. Double counting against any remaining uncovered set proves the claimed greedy coverage fraction. Padding to size $2h$ preserves every completion.

The first pass must restrict **each component** to eligible vectors covered by the one fixed old pool. Fresh witnesses do that. A tuple whose current projection is $u$ extends using $2h-1$ other tuples realizing a completion of $u$. They all have the same earlier total $z$, so the new earlier total is $2hz$. Forgetting the grouping can introduce further tuples, but every component is still eligible. Every leaf therefore gives an admissible new pool.

The second pass sends the actual full vector $M'$ plus a completion to a child. A representative only supplies completion terms. Replacing $M'$ itself by a representative could lose coverage. At a leaf all resulting full vectors coincide, so keeping one is valid. This one global tree bounds the outgoing list independently of the previous list length. The old decompositions are witnesses only. They never enlarge the next pool across cost bits.

With $J=\lfloor\sqrt{\log\log n}\rfloor$, $P_i=4^i(i!)^2$ and $d_i=\lceil\log(P_i+1)\rceil$, one has $d_i=\Theta(i\log(i+1))$. Thus $W_*=\Theta(\log\log J)=\Theta(\log^{(4)} n)$ and $P_J^2=(\log n)^{o(1)}$. The superscript in parentheses denotes iteration. Each half of the schedule supplies at least $an(W_*/2-1)-J$ coordinates, enough for $128qn$ eventually. Since $\sum_{i\ge1}1/(2i^2)<1$, the branching costs multiply to at most $2^{an+O(J\log n)}$ per tree. Multiplying by the number of old pools changes only the constant in the exponent. Finally

$$
q\asymp\sqrt{W_*\log W_*},\qquad
a=1000q/W_*=O\!\left(\sqrt{\log^{(5)} n/\log^{(4)} n}\right),\qquad
(\log q)/q=O(a).
$$

This accounts for the list work, sparsification and at most $P_J^2$ copies per query. The number of cost bits is a multiplicative polynomial factor.

### A shorter independent route for the deterministic tour queries

The deterministic result does not need the full compression in Lemma 6.2. After sparsification there are $m\le128qn$ arcs and both degrees are at most $64q^2$. Use $r\le P_J^2$ copies, with one selection bit and one marked-selection bit per available arc per copy, plus one mark per vertex. Force vertex 1 unmarked. For each copy use the same consecutive vertex groups as §6.2.

* A row test checks one selected outgoing arc per vertex and sets each marked-selection bit to the selection bit times the tail mark. A column test checks the corresponding incoming condition and the same bit against the head mark. Unselected arcs have a unique zero mark. On the permutation, exactly the unions of cycles avoiding vertex 1 can be marked.
* Compute the inversion parity within rows, within columns for distinct rows, and across cells as in (6.2). The last test reads counts and parities. Prescribed totals can be checked per edge. Compute each modular subtotal on blocks of at most $\lceil\sqrt n\rceil$ edges, then combine them. The group-incidence restriction in §2.3 bounds the total occurrences by $O(nqr)$. The subtotal overhead is $O(rq\sqrt n\log n)$ and the sign overhead is $O(r\sqrt n\log n)$. Both fit.
* Row and column arities are $O(n^{3/4}q^2)$ per copy, and the other arities are at most $\sqrt n(\log n)^{O(1)}$. All fit the degree condition for large $n$. The signed cancellation below applies verbatim. No cell-size guesses or hash bits are needed.

Thus one may use $s=O(nqr)$ in Corollary 5.2. Since $qr=(\log n)^{o(1)}$, the logarithm of the cost per query, excluding polynomial factors, is $O(nqr/\sqrt{\log n})=o(an)$. This independently checks the deterministic exponent. Retain the rank encoding in the paper for the sharper randomized rate.

## 2. Randomized construction and the graph interface

### Extraction, adaptivity and hashing · pp. 5–10, 13–15

For $V=S-M$, even if $M$ was **not** sampled, subtracting its nonnegative old excess gives $c(V)-(j-1)p\mu\le jpN$. When a decomposition exists, any designated $t$-sum $U$ has $0\le c'(U)-2t\mu\le(2jp+j)N$. Otherwise the query rejects. Appending an eligible $x$ and a decomposition of $M-x$ gives the injection (3.2). This uses the number of distinct totals, independently of their multiplicities.

The most delicate probability step is Lemma 3.3. The telescoped expectation and Markov’s inequality bound the bad probability of the last sampled position by $1/8$. Exchangeability conditional on $j$ transfers this bound to the expected bad fraction. With probability at least $3/4$, at least half the sampled positions are good. For each fixed possible total $V$ having too few good entries, discard the condition $S_j=V$ and bound the probability that half the independent draws lie in that fixed small set. A union bound gives

$$
(jp+1)^m 2^j \rho^{j/2} \le 2^{kb+j-4bj}\le 1/4.
$$

Subtracting gives the required $1/2$. Conditioning the draws on their sum before the binomial estimate would invalidate this step. The draft avoids that error.

The size estimates lose a factor of at most eight each, so an accepted entry has true ratio at least $\rho/64$. Isolation hits a specific required translate with probability at least $\rho/512$ in one trial. Equation (3.5) makes the miss probability at most $\eta 2^{-m}$, enough to union bound over distinct Boolean solutions. Fresh proposals and first-error accounting handle adaptive calls. The caps and a verified feasible fallback matter on unsuccessful runs. One optimum-preserving subgraph suffices for the success probability.

For Lemma 5.3 a nonzero difference $E$ gives at least $r$ nonzero rows of $AE$, each yielding at least $r$ nonzero columns in that row of $AEA^\top$. Any $r$ Vandermonde rows span. Hence the supported outer products span all matrices. The uniform independent shift gives pairwise independence, preserved under truncation. Each matrix stage is tested a row or column at a time. Its total occurrence cost is linear in the encoding length, even though the local computation can be more expensive.

### Sparsification and connectivity · pp. 15–19

The tie-broken minimum tour survives linear elimination on every restriction. For a fixed completion $Q$ the functional on a replacement with $c$ cycles is $2^{c-1}$ modulo two. A rejected optimal restriction would yield an earlier completing matching. It is disjoint from the fixed remainder by tails, contradicting minimality. The argument still works for overlapping endpoint sets via paths of length zero.

Each missing optimum edge added to the conditioning set shrinks the matching list by a factor strictly greater than $D$. All sets of up to $\ell$ optimal edges extend to a retained restriction. Since the starting list has size less than $D^\ell$, the process must stop early. Frequencies sum to $\ell$, which also proves the total edge bound.

For fixed selected permutations, a marked cycle of length $a$ contributes $(-1)^a(-1)^{a-1}=-1$. The cycle containing vertex 1 cannot be marked. Thus a cover with $h$ other cycles contributes $(1-1)^h$, equal to one precisely for a tour. Independent marks multiply across copies. All restrictions on tours ignore the marks. The three inversion classes are disjoint, and rank encodings, cell counts, marks on selected arcs and auxiliary computations are canonical. Counting positive and negative assignments separately with one more precision bit than variables suffices for exact subtraction. This avoids treating a count of decompositions as a count of projected sums.

The product of the cell binomial coefficients is at most $\binom mn$ because it counts a subfamily of the $n$-edge sets. Rounding adds at most $g^2$ bits per copy. Prescribed edge totals are checked within cells, and only a single designated aggregate needs a full digit vector. Thus $s_0=O(nq^4\log q)$ for $k=q^2$, $p=2k$, $r\le4k^2$. The branch cost $O(q^4\sqrt n\log n)$ is lower order. Equating $n\log q/q$ and $nq^4\log q/\sqrt{\log n}$ yields $q^5\asymp\sqrt{\log n}$, verifying the randomized exponent $O(n\log\log n/(\log n)^{1/10})$.

### Remaining scope

* **Theorem 5.4.** The local feasibility system uses fresh auxiliary bits. The occurrence count is $O(sk^2)$ in the randomized construction. Balancing $s\log k/k$ with $sk^2/\sqrt{\log s}$ gives the claimed exponent. Multiple auxiliary extensions are fine for existential queries.
* **Section 6.4.** [Fischer, Polak and Schmidt, Theorem 1.4 and §3.1](https://arxiv.org/pdf/2610.10153) support the comparison-addition transfer. Apply the sign test to both $z$ and $-z$. Unit-cost exact comparisons of sums of reals are a separate model. No bit bound for comparing arbitrary Euclidean radical expressions follows.
* **Section 7.** The product construction bounds the number of pools for general Boolean families. The antichain estimate applies after cancellation and complementation. Proposition 7.2 uses the one-way message restriction. Neither argument lower-bounds unrestricted ATSP runtime. I did not attempt to establish independent priority for these auxiliary bounds.
* **Degenerate cases.** Specify conventions for $n\le2$ before removing loops or bidirecting undirected edges. In simple undirected graph terminology, one edge on two vertices is not a simple cycle, although bidirecting it produces a directed two-cycle. For larger inputs, keeping a cheapest parallel arc is sufficient. A disconnected cycle cover alone never certifies a tour.

## 3. Prior work and what to change before submission

| Work | What it already supplies | Relationship to this claim |
|---|---|---|
| [Held and Karp, 1962](https://epubs.siam.org/doi/10.1137/0110015) and [Stoian, 2024, Theorem 1](https://arxiv.org/pdf/2405.03018#page=2) | Subset DP and the improvement to $O(2^n T(n)/n)$ using min-plus multiplication. | The first speedup over the textbook operation count predates this draft. Stoian’s specific 2024 corollary is historical. For example, substituting [Liu’s Dec 13 preprint](https://hexagonmath.org/2612.01673v1) gives $O(2^n n^{1.8549})$ in the corresponding deterministic real model if its claimed bound holds. The exponential factor survives. |
| [Fang, Guo, Lu and Yao, Oct 2026](https://arxiv.org/abs/2610.41178) | Exact arbitrary-real optimization with exponential base below two on undirected graphs having a sufficiently large independent set. | A restricted graph class. [Quantum results](https://arxiv.org/abs/2611.33730) also use a different computational model. |
| [OpenAI, Theorem D.1](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex) and [Koana, Kumabe and Nederlof, Appendix A](https://arxiv.org/pdf/2612.05927) | The network algorithm used in §5. Choose truncation length one and precision one larger than the number of Boolean variables. The allowed description, polynomial local computation, degree and edge bounds fit. | This is the external theorem the proof needs. The bare falsity of ETH, or an unspecified subexponential SAT algorithm, would not by itself supply this quantitative interface. |
| [Bhattacharjee, Hexagon 2610.00594, Theorems 6.1–6.2](https://hexagonmath.org/pdf/2610.00594v1) | Sparse weighted CSP profiles and optimization with a polynomial factor in the numerical bound on weights. | Add to the discussion of Theorem 5.4. The difference is the precision dependence. [Kundu et al., §12.2](https://arxiv.org/pdf/2612.03668) use the number of ones as Min-Weight SAT’s objective. |
| [Tulsyan, Hexagon 2610.00672, Theorem 1.5 and §11](https://hexagonmath.org/pdf/2610.00672v1) | Exact sparse TSP and ATSP, including optimum counts, in $2^{\delta n}(W+2)^{O(1)}$ for fixed density and fixed $\delta>0$, under the cited counting hypotheses. | The closest direct weighted result. If $W=2^n$, each weight takes only $n+1$ bits, but a dense cost distribution may need exponentially many entries. The draft only needs one optimum. A sparse-only comparison understates the overlap because other work supplies sparsification. |
| [arXiv 2611.02548, Corollary 10 and Appendix E.1](https://arxiv.org/pdf/2611.02548#page=24) | Directed cycle counting using the same root-excluded marked cycles and cancellation identity, plus subset-index encodings. | **Add this citation at (6.2).** It is a direct predecessor for Hamiltonian cycles and is absent from the draft’s references. |
| [Hajiaghayi and Mittal, v2, pp. 35–36](https://arxiv.org/pdf/2612.02338v2#page=35) | Cycle expansion and block-local sign of a permutation. Their main weighted result concerns Steiner tree with a cost-length restriction. | **Correct draft p. 17.** In v2 these are Lemmas **7.15 and 7.16**. Number 7.17 is a theorem and 7.18 concerns balance. The draft’s self-contained sign argument is intact. |
| [Koana, Kumabe and Nederlof, §5.1, p. 12](https://arxiv.org/pdf/2612.05927#page=12) | General directed Hamiltonicity and an explicit weighted sparsification remark preserving the minimum across sparse instances. | Preserving an optimum in the list leaves a separate task of finding an optimum within a sparse graph. |
| [Ajaykrishnan E S, Lokshtanov, Saurabh and Xue, Theorem 1.2 and §§3, 5](https://arxiv.org/pdf/2612.06420) | Binary integer cost preservation, the connector and frequency construction, and an explicit proposal for faster representative families on [p. 12](https://arxiv.org/pdf/2612.06420#page=12). | **Credit §5 as well as §3** in the introduction and Lemma 6.1. The draft gives a concrete elimination procedure and parameters useful for the weight reduction. |
| [Independent catalog of consequences of faster SAT](https://github.com/ono-work/sat-algorithm-consequences/blob/main/CANDIDATES.md#binary-weighted-tsp) | Lists binary-weighted TSP as a candidate and identifies the gap between weight magnitude and bit length. | Useful context, with no authority to establish priority. |

### Strongest combination I could reconstruct from earlier ingredients

The weighted sparsifiers and the signed permutation counter already get very close. For example, take the $O(n\log^2 n)$-edge graphs of Koana et al. Combining those with the Hamiltonian cycle counter in arXiv 2611.02548 permits a polynomial-range cost test by summing local edge costs in blocks. More directly, use the polylogarithmic-degree graphs in Ajaykrishnan et al. and one copy of the rank-and-sign construction. For $W=n^{O(1)}$, a canonical cell subtotal needs only $O(\log n)$ bits. A single final comparison, exact counting and binary search then suffice in subexponential time. This is a deduction from those ingredients, not a claim about the wording of their theorems.

For unrestricted binary costs the same direct comparison can require long shared subtotals. The draft addresses exactly that issue by retaining near-optimal solutions across prefixes and testing only small residues. Consequently even “first subexponential TSP on dense graphs” is needlessly broad. Include the weight encoding, polynomial dependence on bit length, general directed graphs and exact optimization in the priority sentence.

I also encountered much stronger claims outside this line of work. [Jiang’s 2021 manuscript](https://arxiv.org/abs/2104.13197) claims a polynomial symmetric algorithm. Its Lemma 3 does not justify why the best local deletion must extend to a globally best combination, so I could not validate that claim. [A December 11 Zenodo preprint](https://doi.org/10.5281/zenodo.25093182) explicitly separates its runtime criterion from universal global optimality. I found no established competing guarantee in either. A different title or an unverified claim alone is insufficient to settle priority.

## 4. What was searched

**Cutoff** — Publicly visible results during the review on 14 December 2026, New York time. Records can be announced later than their submission dates. No private submission or unannounced result is excluded by this search.

* **arXiv.** Screened 9,399 distinct title records across the October, November and December-to-date listings for cs.DS, cs.CC, cs.DM, cs.LO, cs.GT, math.CO and math.OC. The monthly counts were 3,717, 3,934 and 1,748. This was a keyword screen followed by inspection of relevant primary texts, not a full-text review of all 9,399 papers. Also ran all-fields searches without those date limits. [Example listing](https://arxiv.org/list/cs.DS/2026-12?show=2000) and [Hamiltonicity query](https://arxiv.org/search/?query=subexponential+AND+Hamiltonicity&searchtype=all).
* **Hexagon.** Searched the catalog directly, including [TSP](https://hexagonmath.org/search?q=TSP), [ATSP](https://hexagonmath.org/search?q=ATSP), [Hamiltonicity](https://hexagonmath.org/search?q=Hamiltonicity), [subexponential](https://hexagonmath.org/search?q=subexponential), spelling variants, cycle covers, weighted counting, weight scaling, min-plus and tensor contraction. The ATSP query returned Tulsyan. Relevant PDFs were checked for embedded results.
* **Other records.** Searched OpenAlex, Crossref, Semantic Scholar, Zenodo, the [2026 ECCC index](https://eccc.weizmann.ac.il/year/2026/), public GitHub repositories and the [STOC 2027 submission catalog](https://yuvalfilmus.github.io/stoc-2027-catalog/), screening 1,665 titles and 1,663 available abstracts in that catalog. Checked OpenAlex forward links from arXiv 2612.05927, 2612.06420, 2612.02338, 2611.02548 and 2405.03018. Followed primary references in both directions where available. Site-restricted web searches also covered DBLP, Dagstuhl, ACM, OpenReview, HAL, Optimization Online, INFORMS and zbMATH.
* **Query families.** Combined TSP, ATSP, traveling/travelling salesman or salesperson, minimum-weight Hamiltonian cycle, directed Hamiltonicity, Held–Karp and weighted SAT/CSP with subexponential, exact, arbitrary weights, binary weights, bit complexity, after ETH, tensor contraction, sparsification and min-plus. Separate searches covered optimization over Boolean assignments and cost compression.
* **Limits.** Direct Google Scholar access was rate-limited and DBLP’s API presented a browser challenge. Some Semantic Scholar queries were rate-limited. Other indexes returned ranked subsets. Some conference PDFs were unavailable via their public links. Web searches of a domain do not equal full searches of its licensed holdings. No exhaustive search of Scopus, Web of Science or MathSciNet was made. A negative search cannot certify worldwide priority, especially for recent preprints.

## 5. Reproducible checks

Run the accompanying **check_atsp.py** with Python 3.10 or later, without Python’s optimization flag. It uses only the standard library. Fixed seed 20261214. All assertions passed in the reviewed run.

| Check | Scope and result |
|---|---|
| Directed graphs | Each of the 4,096 loopless four-vertex digraphs with a seeded signed rational assignment, plus 24 complete cases including equal costs and large rational numerators. Agreement with an independent Held–Karp implementation on all 4,120 cases. |
| Exhaustive three-state arc model | Every one of $3^{12}=531{,}441$ labeled inputs with each arc absent, costing $-2$, or costing $7$. All 350,048 feasible inputs gave an optimum by direct enumeration. The other 181,393 had an empty tour family. Identical tour-cost signatures share a solve, yielding 8,929 distinct signatures including the empty family. |
| Boolean prefixes | All 255 nonempty families on three bits, 64 choices of old coefficients and eight next-bit vectors. All 130,560 combinations and 1,141,392 admissible size-two pool checks passed. Another 1,275 multibit optimizations exercised both passes. |
| Cancellation | All 46,233 permutations of sizes 1 through 8, with 204,556 allowed markings. The grouped inversion counts equaled direct inversion counts and the signed total was the single-cycle indicator. |
| Sparse matching step | Twelve complete seven-vertex instances including a full tie. Elimination discarded 1,680 dependent candidates and retained all 756 checked optimal restrictions of sizes one through three. |
| Extraction and hashing | 822 residuals checked, including 503 nonempty residuals from unsampled pools. All 1,160 tested translate inclusions held. For the eight-bit hash case all 255 nonzero input differences gave full rank over the specified field. |

The script supplies the feasible family by enumeration and uses small block schedules. It exercises the mathematical invariants, not a full implementation of the fast tensor algorithm, its asymptotic constants or the probability guarantee. The graph family is enumerated when testing optimization, so the empty cases are not an independent test of a tensor feasibility solver.

**Draft fingerprint** — SHA-256 ee3d972ade681dfbe51ce05a1195eda60a01c3235c204c088b0415ce90fa2dbb
