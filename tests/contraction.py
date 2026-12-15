#!/usr/bin/env python3
import random
import sys
from fractions import Fraction
from itertools import permutations, product
from math import factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "contraction"))
from check import oracle, score
from d1 import Engine, table
from queries import Test, Total, query, solve

if not __debug__:
    raise RuntimeError("enable assertions")
rng = random.Random(310244)


def arbitrary(m):
    # Random scopes, vertex order, parallel ports, empty scopes, negative values.
    wires = list(range(m))
    rng.shuffle(wires)
    pieces = [[] for _ in range(rng.randint(1, m + 2))]
    for e in wires:
        rng.choice(pieces).append(e)
    return [table(p, [rng.randint(-8, 8) for _ in range(1 << len(p))]) for p in pieces]


def network_tests():
    for i in range(38):
        m = i % 5 + 1
        L = arbitrary(m)
        B = arbitrary(m)
        p = rng.choice([1, 2, 7, 17, 65, 114])
        expected = Engine().contract(L, B, p)
        plan = [(rng.choice([2, 3, 4]), 1, 1)] if i % 4 else [(2, 2, 2)]
        if i < 2:
            plan = [(2, 1, 1), (2, 1, 1)]
        e = Engine(plan)
        got = e.contract(L, B, p)
        assert got == expected, (i, got, expected)
    # A forced grid with a nonconstant mode inside a tile.
    L = [table((j,), [j + 2, -j - 1]) for j in range(4)]
    R = [table((j,), [2, -5]) for j in range(4)]
    e = Engine([(2, 2, 2)])
    assert e.contract(L, R, 10) == 32 and e.stats["max_weight"] == 2
    print(
        "PASS 39 recursive comparisons incl. 2 levels, weight-2 mode and 114-bit arithmetic",
        flush=True,
    )


def cycles(n, arcs):
    for tail in permutations(range(1, n)):
        t = (0,) + tail
        edges = set(zip(t, t[1:] + (0,)))
        if edges <= set(arcs):
            yield edges


def oracle_tests():
    g = {(i, j) for i in range(4) for j in range(4) if i != j}
    dis = {(0, 1), (1, 0), (2, 3), (3, 2)}
    assert query(4, dis) == query(4, dis, backend="direct") == 0
    assert query(4, g) == query(4, g, backend="direct") == 6
    for size in range(2, 10):
        a = {(i, j) for i in range(size) for j in range(size) if i != j}
        assert query(size, a) == factorial(size - 1)
    tours = list(cycles(4, g))
    count = 0
    for r in [1, 2, 3, 4]:
        for _ in range(12):
            sample = [rng.choice(tours) for i in range(r)]
            fixed = {e: sum(e in t for t in sample) for e in g}
            if rng.randrange(4) == 0:
                fixed[0, 1] += 1
            weights = {e: rng.randint(-33, 33) for e in sorted(g)}
            mask = tuple(range((r + 1) // 2))
            extra = Total((0,), {(1, 3): int((1, 3) in sample[0])})
            test = Test(mask, weights, -7, 19, 2, 15)
            count += 1

            def good(xs, extra=extra, fixed=fixed, weights=weights, mask=mask):
                if int((1, 3) in xs[0]) != extra.coords[1, 3]:
                    return False
                if any(sum(e in x for x in xs) != c for e, c in fixed.items()):
                    return False
                return (
                    2 <= (sum(weights[e] for i in mask for e in xs[i]) - 7) % 19 <= 15
                )

            expected = sum(map(good, product(tours, repeat=r)))
            got = query(4, g, r, [Total(tuple(range(r)), fixed), extra], [test])
            assert expected == got, (r, fixed, expected, got)
    # Real tour predicate sent through two D.1 execution choices.
    for arcs in [dis, {(0, 1), (1, 2), (2, 3), (3, 0)}]:
        stats = {}
        assert query(4, arcs, schedule=[(3, 1, 1)], stats=stats) == len(
            list(cycles(4, arcs))
        )
        assert stats["active"] == 1 and stats["products"] > 0
    print(
        "PASS",
        count,
        "multi-copy totals + modular tests, connected/disconnected cancellation, counts through n=9",
        flush=True,
    )


def solves():
    for i in range(42):
        n = 2 + i % 5
        g = [
            [
                None
                if x == y or rng.random() < 0.21
                else Fraction(rng.randint(-10, 12), rng.choice([1, 2, 3]))
                for x in range(n)
            ]
            for y in range(n)
        ]
        path, val, stats = solve(g)
        assert val == oracle(g) and (not path or score(g, path) == val)
    print("PASS 42 signed rational instances with singleton renewal", flush=True)
    count = 0
    for i in range(24):
        n = 2 + i % 3
        a = [
            [
                None
                if x == y or rng.random() < 0.25
                else Fraction(rng.randint(-4, 4), rng.choice([1, 2, 3]))
                for x in range(n)
            ]
            for y in range(n)
        ]
        path, c, st = solve(a, pooled=True)
        assert c == oracle(a) and (not path or score(a, path) == c)
        count += 1
    for name in ["flip3", "six-switches", "signed"]:
        tokens = iter(
            (Path(__file__).resolve().parents[1] / "examples" / (name + ".txt"))
            .read_text()
            .split()
        )
        n = int(next(tokens))
        a = [
            [
                None if (v := next(tokens)) in ("-", "x") else Fraction(v)
                for _ in range(n)
            ]
            for _ in range(n)
        ]
        path, c, st = solve(a, pooled=True)
        assert c == oracle(a) and score(a, path) == c
        count += 1
        print("PASS", name, "via two passes, optimum", str(c), st, flush=True)
        if name == "flip3":
            assert solve(a, backend="direct")[1] == c
            path, c, st = solve(a, schedule=[(3, 1, 1)])
            assert path == [0, 2, 1] and c == 2 and st["active"] == st["queries"] > 0
            print("PASS flip3 via scaled recursion", st, flush=True)
    print("PASS", count, "pooled solves", flush=True)
    small = [[None, 1], [2, None]]
    path, c, stats = solve(small, schedule=[(2, 1, 1)])
    assert c == 3 and stats["active"] == stats["queries"]
    print("PASS two-city scaled-recursion solve", stats, flush=True)


def cell_tests():
    from itertools import combinations

    from cells import grid, sign, unrank

    for size in range(9):
        for k in range(size + 1):
            for idx, x in enumerate(combinations(range(size), k)):
                assert tuple(unrank(tuple(range(size)), k, idx)) == x
    for n in range(2, 8):
        group, _, _ = grid(n, [])
        for pi in permutations(range(n)):
            if any(i == j for i, j in enumerate(pi)):
                continue
            subtotal = 0
            for mask in range(1 << (n - 1)):
                marks = (0,) + tuple((mask >> i) & 1 for i in range(n - 1))
                subtotal += sign(n, group, pi, marks)
            seen = set()
            j = 0
            while j not in seen:
                seen.add(j)
                j = pi[j]
            assert subtotal == int(len(seen) == n)
    print(
        "PASS rank decoding through 8 elements and cycle cancellation on all derangements through n=7",
        flush=True,
    )
    for n in (2, 3, 4, 5):
        g = {(i, j) for i in range(n) for j in range(n) if i != j}
        assert query(n, g, backend="cells") == factorial(n - 1)
    dis = {(0, 1), (1, 0), (2, 3), (3, 2)}
    assert query(4, dis, backend="cells") == 0
    a = [[None, 1, 2], [0, None, 1], [1, 0, None]]
    assert solve(a, backend="cells")[1] == 2
    assert solve(a, backend="cells", pooled=True)[1] == 2
    g = {(i, j) for i in range(3) for j in range(3) if i != j}
    assert (
        query(
            3,
            g,
            2,
            [Total((0, 1), {e: 1 for e in g})],
            [Test((0,), {(0, 2): 1}, 0, 2, 1, 1)],
            "cells",
        )
        == 1
    )
    print(
        "PASS cell network, modular/total tests and flip3 singleton solve", flush=True
    )
    p, val, st = solve(
        [[None, 1], [0, None]], backend="cells", schedule=[(2, 1, 1)], pooled=True
    )
    assert p == [0, 1] and val == 1 and st["active"] == st["queries"] > 0
    print("PASS pooled, cell-ranked, scaled recursive solve", st, flush=True)


network_tests()
cell_tests()
oracle_tests()
solves()
