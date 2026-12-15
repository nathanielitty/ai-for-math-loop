#!/usr/bin/env python3
"""Independent finite checks for the December 2026 ATSP draft. Python 3.10+.

Run without -O. Uses enumeration in place of the tensor oracle. The small
block schedules exercise the correctness invariants, not the asymptotic
parameter choices. No claim to implement the full fast algorithm.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
rng = Random(20261214)
counts = Counter()


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def extend(A, B):
    return {add(a, b) for a in A for b in B}


def sums(F, t):
    # Distinct totals. Different decompositions never multiply a bucket.
    D = {(0,) * len(F[0])}
    for _ in range(t):
        D = extend(D, F)
    return D


@lru_cache(maxsize=10000)
def cover(A):
    """Lemma 4.1 at h=1. Return selected v and all u covered by v."""
    remaining = set(A)
    covered_by = defaultdict(set)
    for x in A:
        for y in A:
            covered_by[add(x, y)].add(x)
    chosen = []
    while remaining:
        v = max(sorted(covered_by), key=lambda s: len(covered_by[s] & remaining))
        chosen.append((v, frozenset(covered_by[v])))
        remaining -= covered_by[v]
    return tuple(chosen)


@lru_cache(maxsize=12000)
def first_pass(F, blocks):
    # A node stores the specified prefix z. Use exhaustive tuple sums to
    # implement its existence queries, including any new decompositions.
    Z = {()}
    length = 1
    all_sums = set(F)
    for end in blocks:
        groups = defaultdict(set)
        start = len(next(iter(Z)))
        for x in all_sums:
            if x[:start] in Z:
                groups[x[:start]].add(x[start:end])
        assert groups.keys() == Z
        Z = {
            add(z, z) + v for z, A in groups.items() for v, _ in cover(tuple(sorted(A)))
        }
        length *= 2
        if end < blocks[-1]:
            all_sums = extend(all_sums, all_sums)
    return frozenset(Z)


@lru_cache(maxsize=12000)
def second_pass(entries, blocks):
    entry_set = set(entries)
    start = 0
    for end in blocks:
        nodes = defaultdict(list)
        for x in sorted(entry_set):
            nodes[x[:start]].append(x)
        updated = set()
        for node in nodes.values():
            rep = {x[start:end]: x for x in node}
            choices = cover(tuple(sorted(rep)))
            for x in node:
                u = x[start:end]
                v = next(v for v, C in choices if u in C)
                # Send the actual x to its child, preserving all its coverage.
                updated.add(add(x, rep[sub(v, u)]))
        entry_set, start = updated, end
    return tuple(sorted(entry_set))


@lru_cache(maxsize=10000)
def covered(F, M, p):
    # Is M-x a sum of p-1 feasible vectors? Use exact search with pruning.
    @lru_cache(None)
    def member(v, t):
        if any(i < 0 or i > t for i in v):
            return False
        if t == 0:
            return True
        return any(member(sub(v, x), t - 1) for x in F)

    C = frozenset(x for x in F if member(sub(M, x), p - 1))
    assert C
    return C


def solve(F, weights, N, blocks):
    """Compute by prefix updates, compare every step to unrestricted minima."""
    p = 4 ** len(blocks)

    def rebuild(parts):
        entries = set()
        for part in set(parts):
            entries.update(first_pass(part, blocks))
        return second_pass(tuple(sorted(entries)), blocks)

    old = rebuild([F])
    mu = 0
    w = (0,) * len(weights)
    for bit in reversed(range(max(1, max(weights).bit_length()))):
        active = {x for x in F if dot(w, x) <= mu + N}
        C = [covered(F, M, p) for M in old]
        assert active <= set().union(*C)
        assert all(0 <= dot(w, M) - p * mu <= p * N for M in old)
        w = tuple(c >> bit for c in weights)
        residue = {
            x: (dot(w, x) - 2 * mu) % ((2 * p + 1) * N + 1) for x in set().union(*C)
        }
        assert all(residue[x] == dot(w, x) - 2 * mu for x in residue)
        delta = min(residue.values())
        assert 0 <= delta <= N
        mu = 2 * mu + delta
        assert mu == min(dot(w, x) for x in F)
        eligible = {x for x in residue if delta <= residue[x] <= delta + N}
        assert eligible == {x for x in F if dot(w, x) <= mu + N}
        assert eligible <= active
        if bit:
            old = rebuild(tuple(sorted(eligible & c)) for c in C if eligible & c)
        counts["prefixes"] += 1
    return min(residue, key=residue.get)


def check_boolean():
    cube = list(product(range(2), repeat=3))
    for mask in range(1, 256):
        F = tuple(x for i, x in enumerate(cube) if mask >> i & 1)
        for w in [
            (0, 0, 0),
            (1, 3, 4),
            (7, 15, 16),
            (21, 9, 9),
            tuple(rng.randrange(1 << 16) for _ in range(3)),
        ]:
            x = solve(F, w, 3, (1, 3))
            assert dot(w, x) == min(dot(w, y) for y in F)
            counts["boolean optimizations"] += 1
        # Exhaust every admissible size-2 pool, old two-bit coefficient
        # vector and next bit vector. Include alternative decompositions.
        pairs = defaultdict(set)
        for x, y in product(F, repeat=2):
            pairs[add(x, y)].update((x, y))
        for w in product(range(4), repeat=3):
            cost = {x: dot(w, x) for x in F}
            mu = min(cost.values())
            admissible = [C for M, C in pairs.items() if dot(w, M) - 2 * mu <= 6]
            union = set().union(*admissible)
            for d in cube:
                residual = {x: 2 * (cost[x] - mu) + dot(d, x) for x in F}
                delta = min(residual.values())
                assert delta <= 3
                assert {x for x in F if residual[x] <= delta + 3} <= union
                assert all(cost[x] <= mu + 3 or residual[x] > delta + 3 for x in F)
                for C in admissible:
                    assert all(residual[x] % 16 == residual[x] for x in C)
                counts["admissible pool/bit checks"] += len(admissible)
                counts["Boolean family/cost/bit triples"] += 1


def check_extractions():
    # Sections 3.1-3.2. At k=2, p=4 use j=3 and 4. Sample groups but
    # enumerate all possible extractions and test every productive M.
    cube = tuple(product(range(2), repeat=3))
    p, N = 4, 3
    for _ in range(24):
        F = tuple(sorted(rng.sample(cube, rng.randint(3, 7))))
        sf = [{(0, 0, 0)}]
        for t in range(1, 13):
            sf.append(extend(sf[-1], F))
        w = tuple(rng.randrange(8) for _ in range(3))
        b = tuple(2 * a + rng.randrange(2) for a in w)
        mu = min(dot(w, x) for x in F)
        new = min(dot(b, x) for x in F)
        R = {
            M: {x for x in F if sub(M, x) in sf[p - 1] and dot(b, x) <= new + N}
            for M in sf[p]
            if dot(w, M) <= p * (mu + N)
        }
        R = {M: C for M, C in sorted(R.items()) if C}
        for j in (3, 4):
            sample = rng.choices(list(R), k=j)
            S = tuple(map(sum, zip(*sample)))

            def D(t, V, sf=sf, b=b, mu=mu, j=j, new=new):
                out = set()
                for U in sf[t]:
                    if sub(V, U) not in sf[t * (p - 1)]:
                        continue
                    a = dot(b, U) - 2 * t * mu
                    assert 0 <= a < (2 * j * p + j) * N + 1
                    if a % ((2 * j * p + j) * N + 1) <= t * (new - 2 * mu + N):
                        out.add(U)
                return out

            large = D(j, S)
            assert large
            for M, C in R.items():
                small = D(j - 1, sub(S, M))
                if M in sample:
                    assert small
                if small and M not in sample:
                    counts["nonempty unsampled residuals"] += 1
                for x in C:
                    assert {add(x, U) for U in small} <= large
                    counts["translation checks"] += 1
                counts["extraction residuals"] += 1


def cycles(n):
    out = []
    for rest in permutations(range(1, n)):
        p = (0,) + rest
        out.append(tuple(sorted(zip(p, p[1:] + (0,)))))
    return out


def held_karp(n, costs):
    dp = {(1, 0): Fraction(0)}
    for mask in range(1, 1 << n, 2):
        for u in range(n):
            if (mask, u) not in dp:
                continue
            for v in range(1, n):
                if mask >> v & 1 or (u, v) not in costs:
                    continue
                key = (mask | (1 << v), v)
                val = dp[mask, u] + costs[u, v]
                dp[key] = min(val, dp.get(key, val))
    candidates = [
        v + costs[u, 0]
        for (s, u), v in dp.items()
        if s == (1 << n) - 1 and (u, 0) in costs
    ]
    return min(candidates, default=None)


def check_graphs():
    n = 4
    edges = list(permutations(range(n), 2))
    tours = cycles(n)
    for mask in range(4096 + 24):
        G = [e for i, e in enumerate(edges) if mask >= 4096 or mask >> i & 1]
        if mask < 4096:
            w = {e: Fraction(rng.randint(-9, 9), rng.randint(1, 6)) for e in G}
        elif mask == 4096:
            w = {e: Fraction(-7, 3) for e in G}
        else:
            w = {
                e: Fraction(
                    rng.choice([-1, 1]) * (2**200 + rng.randint(-5, 5)),
                    rng.choice([3, 5, 7]),
                )
                for e in G
            }
        ref = held_karp(n, w)
        F = tuple(
            sorted(
                tuple(int(e in tour) for e in G)
                for tour in tours
                if set(tour) <= set(G)
            )
        )
        if not F:
            assert ref is None
            counts["infeasible digraphs"] += 1
        else:
            L = prod(c.denominator for c in w.values())
            shift = max(0, -min(w.values()))
            W = tuple(int((w[e] + shift) * L) for e in G)
            x = solve(F, W, n, (len(G),))
            assert dot(tuple(w.values()), x) == ref
            counts["feasible digraphs"] += 1
        counts["graph comparisons"] += 1


def check_signs():
    for n in range(1, 9):
        for pi in permutations(range(n)):
            G = [x * 3 // n for x in range(n)]  # consecutive groups
            unused = set(range(n))
            components = []
            while unused:
                x = min(unused)
                cycle = set()
                while x in unused:
                    unused.remove(x)
                    cycle.add(x)
                    x = pi[x]
                components.append(cycle)
            total = 0
            for k in range(len(components)):
                for part in combinations(components[1:], k):
                    marked = sorted(set().union(*part))
                    cell = Counter((G[i], G[pi[i]]) for i in marked)
                    local = sum(
                        pi[i] > pi[j] and (G[i] == G[j] or G[pi[i]] == G[pi[j]])
                        for i, j in combinations(marked, 2)
                    )
                    cross = sum(
                        a * b
                        for (i, j), a in cell.items()
                        for (u, v), b in cell.items()
                        if i < u and j > v
                    )
                    inv = sum(pi[i] > pi[j] for i, j in combinations(marked, 2))
                    assert local + cross == inv
                    total += (-1) ** (len(marked) + local + cross)
                    counts["invariant markings"] += 1
            assert total == int(len(components) == 1)
            counts["permutations"] += 1


def check_matching():
    # The elimination recursion in Lemma 6.1 on complete digraphs, through
    # size 3, where nontrivial dependencies occur for disjoint X and Y.
    n = 7
    tours = cycles(n)
    edges = list(permutations(range(n), 2))
    for trial in range(12):
        weights = {
            e: (0 if trial == 0 else rng.randrange(-3, 4), 1 << i)
            for i, e in enumerate(edges)
        }

        def key(P, weights=weights):
            return tuple(map(sum, zip(*(weights[e] for e in P))))

        opt = min(tours, key=key)
        old = {((), ()): [()]}
        for t in range(1, 4):
            new = {}
            for X, Y in product(combinations(range(n), t), repeat=2):
                u = X[-1]
                candidates = [
                    P + ((u, v),)
                    for v in Y
                    if v != u
                    for P in old[X[:-1], tuple(y for y in Y if y != v)]
                ]
                kept, basis = [], {}
                for P in sorted(candidates, key=key):
                    vector = 0
                    for a in range(1 << t):
                        b = sum(1 << Y.index(P[i][1]) for i in range(t) if a >> i & 1)
                        vector |= 1 << ((a << t) + b)
                    while vector:
                        pivot = vector.bit_length() - 1
                        if pivot not in basis:
                            basis[pivot] = vector
                            kept.append(P)
                            break
                        vector ^= basis[pivot]
                    if not vector:
                        counts["dependent matchings discarded"] += 1
                new[X, Y] = kept
            old = new
            for P in combinations(opt, t):
                X, Y = zip(*P)
                assert P in old[X, tuple(sorted(Y))]
                counts["optimal restrictions retained"] += 1


def check_ternary():
    """All 3^12 digraphs with each possible arc absent or costing -2 or 7.

    Pool coordinates on absent arcs always vanish. For a fixed feasible
    family, the tour vector of high-edge counts determines every prefix
    comparison on every pool by additivity. Reuse those solves exactly.
    """
    n = 4
    edges = list(permutations(range(n), 2))
    incidence = tuple(sorted(tuple(int(e in T) for e in edges) for T in cycles(n)))
    arcs = [tuple(i for i, bit in enumerate(x) if bit) for x in incidence]
    solved = {}
    for costs in product((None, -2, 7), repeat=12):
        values = []
        for tour in arcs:
            a, b, c, d = (costs[i] for i in tour)
            values.append(None if None in (a, b, c, d) else a + b + c + d)
        key = tuple(values)
        if key not in solved:
            F = tuple(x for x, y in zip(incidence, values) if y is not None)
            if F:
                W = tuple(9 if c == 7 else 0 for c in costs)
                x = solve(F, W, n, (12,))
                solved[key] = incidence.index(x)
            else:
                solved[key] = None
        best = min((v for v in values if v is not None), default=None)
        i = solved[key]
        if i is None:
            assert best is None
        else:
            assert best is not None and values[i] == best
            counts["feasible ternary cases"] += 1
        counts["ternary cases"] += 1
    counts["ternary signatures (including infeasible)"] = len(solved)


def check_hash():
    """All nonzero differences at lambda=8, h=6, r=2, with zero padding.

    Check surjectivity in Lemma 5.3 by row reduction over GF(64).
    Elements use x^6+x+1. Each input difference contributes one column
    per R_ij. The independent shift is handled analytically.
    """

    def mul(a, b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            b >>= 1
            a <<= 1
            if a & 64:
                a ^= 67
        return v

    inverse = {a: next(b for b in range(1, 64) if mul(a, b) == 1) for a in range(1, 64)}
    A = [(1, i) for i in range(4)]
    for diff in range(1, 256):
        E = [(diff >> (6 * i)) & 63 for i in range(4)]
        basis = {}
        for a, b in product(A, repeat=2):
            v = [mul(x, y) for x in a for y in b]
            c = 0
            for x, y in zip(E, v):
                c ^= mul(x, y)
            col = [mul(c, x) for x in v]
            for j in range(4):
                if not col[j]:
                    continue
                if j not in basis:
                    basis[j] = [mul(x, inverse[col[j]]) for x in col]
                    break
                col = [x ^ mul(col[j], y) for x, y in zip(col, basis[j])]
        assert len(basis) == 4
        counts["full rank hash differences"] += 1


if __name__ == "__main__":
    for test in (
        check_signs,
        check_matching,
        check_extractions,
        check_hash,
        check_graphs,
        check_boolean,
        check_ternary,
    ):
        test()
        print("PASS", test.__name__, flush=True)
    for k, v in sorted(counts.items()):
        print(f"{k}: {v:,}")
