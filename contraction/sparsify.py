"""Weighted representative matchings and frequent-edge subgraphs, §6.1."""

from collections import Counter, defaultdict
from itertools import combinations
from math import comb


def column(matching):
    """Characteristic vector of (A,P(A)), encoded as a bitset over GF(2)."""
    y = sorted(v for u, v in matching)
    image = [1 << y.index(v) for u, v in sorted(matching)]
    t = len(y)
    result = 0
    for a in range(1 << t):
        b = sum(bit for i, bit in enumerate(image) if a >> i & 1)
        result |= 1 << ((a << t) | b)
    return result


def insert(pivots, x):
    while x:
        i = x.bit_length() - 1
        if i not in pivots:
            pivots[i] = x
            return True
        x ^= pivots[i]
    return False


def representatives(n, cost, length, stats):
    """Grow only nonempty pairs of domains and images. Add the largest tail last."""
    edges = tuple(sorted(cost))
    idx = {e: i for i, e in enumerate(edges)}
    prev = {((), ()): [(0, 0, ())]}
    for t in range(1, length + 1):
        cand = defaultdict(list)
        for (x, y), entries in prev.items():
            for u, v in edges:
                if (x and u <= x[-1]) or v in y:
                    continue
                key = (x + (u,), tuple(sorted(y + (v,))))
                for price, order, m in entries:
                    cand[key].append(
                        (price + cost[u, v], order | (1 << idx[u, v]), m + ((u, v),))
                    )
        prev = {}
        for xy, options in cand.items():
            pivots = {}
            selected = []
            for item in sorted(options):
                stats["candidates"] += 1
                if insert(pivots, column(item[2])):
                    selected.append(item)
                else:
                    stats["dependent"] += 1
            prev[xy] = selected
        if not prev:
            break
    return [matching for entries in prev.values() for _, _, matching in entries]


def sparse_graphs(n, cost, q, stats, force=False):
    if not 3 <= q <= n:
        raise ValueError("q outside the lemma")
    ell = (n + q - 1) // q
    D = 64 * q * q
    if (
        not force
        and len(cost) <= 128 * q * n
        and all(
            max(Counter(e[i] for e in cost).values(), default=0) <= D for i in (0, 1)
        )
    ):
        stats["already_sparse"] += 1
        yield cost
        return
    family = representatives(n, cost, ell, stats)
    stats["retained"] += len(family)
    if not len(family) <= comb(n, ell) ** 2 * 4**ell < D**ell:
        raise ArithmeticError("representative family size")
    # One counter for each nonempty sublist, indexed by its conditioning set.
    buckets = defaultdict(Counter)
    for match in family:
        for k in range(ell + 1):
            for subset in combinations(match, k):
                buckets[subset].update(match)
    seen = set()
    for freq in buckets.values():
        size = sum(freq.values()) // ell
        edges = frozenset(e for e, x in freq.items() if x * D >= size)
        if edges in seen:
            continue
        seen.add(edges)
        if len(edges) > 128 * q * n or any(
            max(Counter(e[i] for e in edges).values(), default=0) > D for i in (0, 1)
        ):
            raise ArithmeticError("degree or size bound")
        yield {e: cost[e] for e in sorted(edges)}
