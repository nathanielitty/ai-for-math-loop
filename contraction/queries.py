"""ATSP §§2, 4 and 6.2, scalar feasibility queries via the D.1 interface.
Choose row contraction or ranked cells with fused checks. See TENSOR.md.
"""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import lcm

from d1 import Engine, Vertex, leaf


@dataclass(frozen=True)
class Test:
    copies: tuple
    w: dict
    offset: int
    modulus: int
    low: int
    high: int


@dataclass(frozen=True)
class Total:
    copies: tuple
    coords: dict


def factor_data(n, arcs, r, totals, tests):
    if n < 2 or r < 1:
        raise ValueError("need at least two vertices and one copy")
    if any(i == j or not 0 <= i < n or not 0 <= j < n for i, j in arcs):
        raise ValueError("invalid arc")
    for c in (*totals, *tests):
        if (
            not c.copies
            or len(set(c.copies)) != len(c.copies)
            or any(not 0 <= i < r for i in c.copies)
        ):
            raise ValueError("invalid group")
    if any(c.modulus < 1 or not 0 <= c.low <= c.high < c.modulus for c in tests):
        raise ValueError("invalid residue interval")
    rows = [tuple(j for j in range(n) if (i, j) in arcs) for i in range(n)]
    byrow = [[] for _ in range(n)]
    for c in totals:
        for (i, j), v in c.coords.items():
            if not (0 <= i < n and 0 <= j < n):
                raise ValueError("bad coordinate")
            byrow[i].append((c.copies, j, v))
    return rows, byrow


def start(r, tests):
    # Each copy tracks incoming heads, marked heads and marked tails.
    return ((0, 0, 0),) * r, tuple(c.offset % c.modulus for c in tests)


def accept(state, tests):
    # All n heads are distinct at the terminal. The marked head/tail
    # equality tests below were enforced as soon as both values were known.
    parts, mod = state
    return all(heads == tails for _, heads, tails in parts) and all(
        c.low <= x <= c.high for x, c in zip(mod, tests)
    )


def step(state, i, targets, marks, tests, checks):
    parts, mod = state
    if any(sum(targets[k] == j for k in copies) != v for copies, j, v in checks):
        return None
    later = []
    parity = 0
    for (used, heads, tails), j, m in zip(parts, targets, marks):
        if used >> j & 1 or (m and (not i or not j)):
            return None
        if j < i and ((tails >> j) & 1) != m:
            return None
        if used >> i & 1 and ((heads >> i) & 1) != m:
            return None
        # A selected marked arc contributes -1, as does every inversion
        # against an earlier marked arc. Unmarked arcs contribute +1.
        if m:
            parity ^= 1 ^ ((heads >> (j + 1)).bit_count() & 1)
            heads |= 1 << j
            tails |= 1 << i
        later.append((used | 1 << j, heads, tails))
    updated = tuple(
        (x + sum(c.w.get((i, targets[k]), 0) for k in c.copies)) % c.modulus
        for x, c in zip(mod, tests)
    )
    return (tuple(later), updated), (-1 if parity else 1)


def query(
    n,
    arcs,
    r=1,
    totals=(),
    tests=(),
    backend="row",
    stats=None,
    schedule=None,
    limit=200000,
):
    """Count ordered feasible tuples. No tour catalog is constructed.
    'cells' compiles the ranked cells of §6.2 with fused checks.
    'row' contracts the specified network by a sparse transfer at its root
    leaf. 'direct' forces literal summation at leaves. An explicit schedule
    exercises the recursive engine, always with generic child leaves.
    """
    rows, checks = factor_data(n, arcs, r, totals, tests)
    if backend == "cells":
        from cells import cell_query

        return cell_query(n, arcs, r, totals, tests, stats, schedule)
    if backend not in ("row", "direct"):
        raise ValueError("unknown backend")
    left = []
    wires = []
    for i, row in enumerate(rows):
        for k in range(r):
            ports = tuple(range(len(wires), len(wires) + len(row) + (i != 0)))
            wires.extend(ports)
            left.append(Vertex(ports, lambda bits, d=len(row): int(sum(bits[:d]) == 1)))

    def joint(bits):
        state = start(r, tests)
        pos = 0
        sign = 1
        for i, row in enumerate(rows):
            targets = []
            marks = []
            for k in range(r):
                v = bits[pos : pos + len(row)]
                if sum(v) != 1:
                    return 0
                targets.append(row[v.index(1)])
                pos += len(row)
                marks.append(bits[pos] if i else 0)
                pos += int(i != 0)
            choice = step(state, i, targets, marks, tests, checks[i])
            if not choice:
                return 0
            state, s = choice
            sign *= s
        return sign if accept(state, tests) else 0

    right = [Vertex(tuple(wires), joint)]
    if len(wires) > 25 and (backend == "direct" or schedule):
        raise ValueError("literal leaf test capacity")

    def row_leaf(L, B, R):
        # For a child the original row factorization no longer applies.
        if engine.stats["active"]:
            return leaf(L, B, R)
        frontier = {start(r, tests): 1}
        for i, row in enumerate(rows):
            new = defaultdict(int)
            for state, count in frontier.items():
                if not count:
                    continue
                options = []
                for k, (used, heads, tails) in enumerate(state[0]):
                    available = [j for j in row if not (used >> j & 1)]
                    forbidden = {
                        j for copies, j, v in checks[i] if k in copies and not v
                    }
                    available = [j for j in available if j not in forbidden]
                    forced = [
                        j
                        for copies, j, v in checks[i]
                        if k in copies and v == len(copies)
                    ]
                    if forced:
                        available = [
                            j for j in available if all(j == h for h in forced)
                        ]
                    options.append(available)
                for tgt in product(*options):
                    for mark in product(range(2 if i else 1), repeat=r):
                        choice = step(state, i, tgt, mark, tests, checks[i])
                        if choice:
                            after, sgn = choice
                            new[after] = (new[after] + sgn * count) & R.mask
                            if len(new) > limit:
                                raise RuntimeError("row frontier capacity")
            frontier = {q: a for q, a in new.items() if a}
            if stats is not None:
                stats["max_frontier"] = max(stats.get("max_frontier", 0), len(frontier))
            if not frontier:
                break
        return R.scalar(sum(a for q, a in frontier.items() if accept(q, tests)))

    engine = Engine(schedule, leaf if backend == "direct" else row_leaf)
    result = engine.contract(left, right, len(wires) + 1)
    if result > 1 << len(wires):
        raise ArithmeticError("negative signed count")
    if stats is not None:
        for k, v in engine.stats.items():
            if k.startswith("max_"):
                stats[k] = max(stats.get(k, 0), v)
            else:
                stats[k] = stats.get(k, 0) + v
        stats["queries"] = stats.get("queries", 0) + 1
    return result


def greedy_pairs(points):
    """Lemma 4.1, h=1. Index the set of summands for each candidate sum."""
    index = defaultdict(set)
    points = sorted(set(points))
    if len(points) > 600:
        raise RuntimeError("reference pair capacity")
    for j, p in enumerate(points):
        for q in points[j:]:
            index[bytes(a + b for a, b in zip(p, q))].update((p, q))
    live = set(points)
    while live:
        m = max(index, key=lambda z: len(index[z] & live))
        live.difference_update(index[m])
        yield m


def four(n, w, backend, stats, schedule):
    """§§2,4, h=1, one full block per pass. A prefix of the full
    projection is expanded only when a tensor query admits a completion.
    """
    arcs = tuple(sorted(w))
    out = [[j for a, j in arcs if a == i] for i in range(n)]

    def exists(pool, test, fixed):
        r = 1 if pool is None else 4
        totals = [] if pool is None else [Total((0, 1, 2, 3), dict(zip(arcs, pool)))]
        if fixed:
            totals.append(Total((0,), fixed))
        return (
            query(n, w, r, totals, [test] if test else [], backend, stats, schedule) > 0
        )

    def projected(pool, test):
        # An outgoing arc fixes the entire row of copy zero. Every feasible
        # projection occurs exactly once, regardless of its witness count.
        def visit(i, fixed, used):
            if i == n:
                yield bytes(int(e in fixed) for e in arcs)
                return
            for j in out[i]:
                if j in used:
                    continue
                after = {**fixed, (i, j): 1}
                if exists(pool, test, after):
                    yield from visit(i + 1, after, used | {j})

        yield from visit(0, {}, set())

    def rebuild(pools, test):
        pairs = set()
        for m in pools:
            if m is not None and not exists(m, test, {}):
                continue
            vectors = []
            for x in projected(m, test):
                if len(vectors) >= 600:
                    raise RuntimeError("reference projection capacity")
                vectors.append(x)
            pairs.update(greedy_pairs(vectors))
            if len(pairs) > 600:
                raise RuntimeError("reference second pass capacity")
        result = list(greedy_pairs(pairs))
        stats["rebuilds"] = stats.get("rebuilds", 0) + 1
        stats["peak_pools"] = max(stats.get("peak_pools", 0), len(result))
        return result

    pools = rebuild([None], None)
    if not pools:
        return [], None
    mu = 0
    mod = 9 * n + 1
    for b in reversed(range(max(1, max(w.values()).bit_length()))):
        coeff = {e: (a >> b) % mod for e, a in w.items()}

        def test(lo, hi, coeff=coeff, mu=mu):
            return Test((0,), coeff, -2 * mu, mod, lo, hi)

        for delta in range(n + 1):
            pick = test(delta, delta)
            pool = next((p for p in pools if exists(p, pick, {})), None)
            if pool is not None:
                break
        else:
            raise ArithmeticError("no successful pool")
        if b:
            pools = rebuild(pools, test(delta, delta + n))
        else:
            x = next(projected(pool, pick))
            succ = {i: j for (i, j), yes in zip(arcs, x) if yes}
            path = [0]
            for _ in range(n - 1):
                path.append(succ[path[-1]])
            if len(set(path)) != n or succ[path[-1]] != 0:
                raise ArithmeticError("invalid cycle")
            return path, 2 * mu + delta
        mu = 2 * mu + delta


def solve(matrix, backend="row", schedule=None, pooled=False):
    """Use four-copy renewal if requested. By default use PoolCore.rawRenewal.
    Keep the old windows as a conjunction rather than listing singletons.
    Recover a minimizer by progressively fixing its outgoing arcs.
    """
    n = len(matrix)
    if not n or any(len(row) != n for row in matrix):
        raise ValueError("bad matrix")
    if n == 1:
        return [0], Fraction(0), {}
    original = {
        (i, j): Fraction(a)
        for i, row in enumerate(matrix)
        for j, a in enumerate(row)
        if i != j and a is not None
    }
    den = lcm(*(x.denominator for x in original.values()))
    w = {e: int(a * den) for e, a in original.items()}
    shift = -min([0, *w.values()])
    w = {e: a + shift for e, a in w.items()}
    prior = []
    stats = {}
    if pooled:
        path, mu = four(n, w, backend, stats, schedule)
        if not path:
            return [], None, stats
        edges = list(zip(path, path[1:] + [0]))
        if sum(w[e] for e in edges) != mu:
            raise ArithmeticError("pool cost mismatch")
        return path, sum(original[e] for e in edges), stats

    def exists(checks, fixed=None):
        totals = (Total((0,), fixed),) if fixed else ()
        return query(n, w, 1, totals, checks, backend, stats, schedule) > 0

    if not exists([]):
        return [], None, stats
    mu = 0
    for b in reversed(range(max(1, max(w.values()).bit_length()))):
        # p=1, so d(new)-2mu lies between 0 and 3n on this family.
        m = 3 * n + 1
        coeff = {e: (v >> b) % m for e, v in w.items()}

        def window(lo, hi, coeff=coeff, mu=mu, m=m):
            return Test((0,), coeff, -2 * mu, m, lo, hi)

        for delta in range(n + 1):
            if exists(prior + [window(delta, delta)]):
                break
        else:
            raise ArithmeticError("no successful residue")
        prior.append(window(delta, delta + n if b else delta))
        mu = 2 * mu + delta
    path = [0]
    fixed = {}
    for _ in range(n - 1):
        i = path[-1]
        for j in range(1, n):
            if j in path or (i, j) not in w:
                continue
            if exists(prior, {**fixed, (i, j): 1}):
                fixed[i, j] = 1
                path.append(j)
                break
        else:
            raise ArithmeticError("no consistent outgoing arc")
    edges = list(zip(path, path[1:] + [0]))
    if sum(w[e] for e in edges) != mu:
        raise ArithmeticError("witness cost mismatch")
    return path, sum(original[e] for e in edges), stats


if __name__ == "__main__":
    import argparse
    import json
    import sys

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--pooled", action="store_true", help="use the two full-block passes of §4"
    )
    mode = parser.add_mutually_exclusive_group()
    parser.add_argument(
        "--cells",
        action="store_true",
        help="use cell counts and lexicographic subset ranks",
    )
    mode.add_argument(
        "--direct", action="store_true", help="literal Boolean assignment sum"
    )
    mode.add_argument(
        "--scaled",
        action="store_true",
        help="force a tiny experimental recursive level",
    )
    args = parser.parse_args()
    if args.cells and args.direct:
        parser.error("--direct uses the one-hot network. Use --cells separately.")
    tokens = iter(sys.stdin.read().split())
    n = int(next(tokens))

    def weight(x):
        return None if x in ("-", "x", "X") else Fraction(x)

    a = [[weight(next(tokens)) for _ in range(n)] for _ in range(n)]
    if next(tokens, None) is not None:
        raise ValueError("extra matrix entries")
    if (
        args.scaled
        and not args.cells
        and n > 1
        and (
            sum(
                i != j and v is not None
                for i, r in enumerate(a)
                for j, v in enumerate(r)
            )
            + n
            - 1
        )
        * (4 if args.pooled else 1)
        > 10
    ):
        parser.error("scaled command limited to 10 wires")
    tour, cost, stats = solve(
        a,
        "direct" if args.direct else ("cells" if args.cells else "row"),
        [(3, 1, 1)] if args.scaled else None,
        args.pooled,
    )
    print(
        json.dumps(
            dict(tour=tour, cost=None if cost is None else str(cost), stats=stats)
        )
    )
