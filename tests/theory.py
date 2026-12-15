#!/usr/bin/env python3
"""Independent finite checks for the deterministic construction."""

import sys
from pathlib import Path
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction
from math import factorial
from random import Random
from check import oracle, score

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "contraction"))
from blocks import add, cover, first_pass, second_pass, parameters, partition, root_q
from deterministic import solve
from localnet import Ranked, Circuit, Engine
from queries import Total, Test
from sparsify import sparse_graphs, representatives

if not __debug__:
    raise RuntimeError("enable assertions")
rng = Random(4417)


def tours(n, w):
    for rest in permutations(range(1, n)):
        path = (0,) + rest
        edges = frozenset(zip(path, path[1:] + (0,)))
        if edges <= w.keys():
            yield edges


def matching_tests():
    subcases = kept = discarded = 0
    for n in (3, 4, 5, 6, 7):
        for case in range(3):
            w = {
                (i, j): (0 if case == 0 else rng.randint(-8, 12))
                for i in range(n)
                for j in range(n)
                if i != j and (case != 2 or rng.random() < 0.44 or (i + 1) % n == j)
            }
            # Compute the unique cost-then-powers-of-two optimum by permutations.
            ids = {e: i for i, e in enumerate(sorted(w))}

            def rank(t, w=w, ids=ids):
                return sum(w[e] for e in t), sum(1 << ids[e] for e in t)

            best = min(tours(n, w), key=rank)
            stats = Counter()
            for k in range(1, (n + 2) // 3 + 1):
                family = set(representatives(n, w, k, stats))
                for part in combinations(sorted(best), k):
                    assert part in family
                    kept += 1
            discarded += stats["dependent"]
            got = False
            for sparse in sparse_graphs(n, w, 3, Counter(), True):
                assert sparse.keys() <= w.keys() and len(sparse) <= 128 * 3 * n
                if best <= sparse.keys():
                    got = True
                subcases += 1
            assert got
    assert discarded > 0
    print(
        "PASS matching reduction:",
        kept,
        "optimal restrictions retained,",
        discarded,
        "dependent candidates rejected,",
        subcases,
        "subgraphs checked",
        flush=True,
    )


def cover_tests():
    assert parameters(2**16)[0] == [(2, 3), (8, 7)]
    assert parameters(2**512)[0][-1] == (18, 12)
    assert [root_q(Fraction(x)) for x in [1, 2, 4, 5, 8, 16]] == [0, 1, 2, 3, 4, 8]
    # Synthetic budget to exercise the split and the two width truncations.
    schedule = partition(100, 25000, [(1, 2)] * 10, Fraction(5), 3)
    assert (
        schedule.policy == "proposition-4.2"
        and schedule.first == schedule.second == ((25000, 1),)
    )
    for h in [1, 2, 3, 4]:
        A = {(0, 1), (1, 0), (1, 1), (2, 1)}
        a = cover(A, h)
        assert set(a) == A
        for x, (v, parts) in a.items():
            assert len(parts) == 2 * h - 1 and set(parts) <= A
            for y in parts:
                x = add(x, y)
            assert x == v
    universe = list(product(range(2), repeat=3))
    for trial in range(1, 256):
        A = [x for i, x in enumerate(universe) if trial >> i & 1]
        # Independent sums of distinct binary vectors with repetitions allowed.
        reach = [{(0, 0, 0)}]
        for _ in range(16):
            reach.append({add(x, u) for u in A for x in reach[-1]})

        def ok(length, z, reach=reach):
            return any(v[: len(z)] == z for v in reach[length])

        first = first_pass(((1, 1), (2, 1)), ok, Counter())
        last = second_pass(((2, 1), (1, 1)), first, Counter())
        for p, rows in [(4, first), (16, last)]:
            assert set(rows) <= reach[p]
            for x in A:
                assert any(
                    tuple(u - v for u, v in zip(z, x)) in reach[p - 1] for z in rows
                )
    print(
        "PASS exact schedule arithmetic, h=1..4, both passes on all 255 nonempty three-bit families",
        flush=True,
    )


def direct_network(net, shapes, totals, tests):
    # Independent of the optimized root sum. Enumerate all free bits,
    # propagate gate outputs and evaluate each actual tensor on its ports.
    c = net.compile(shapes, totals, tests)
    L, R, m, d, s = c.network()
    assert d**10 <= s**9 and c.variables + 1 <= s
    out = {i for gate in c.gates for word in gate.outputs for i in word}
    inputs = sorted(set(range(c.variables)) - out)
    assert len(inputs) <= 16
    result = 0
    for mask in range(1 << len(inputs)):
        values = [0] * c.variables
        for k, i in enumerate(inputs):
            values[i] = mask >> k & 1

        def read(word, values=values):
            return sum(values[b] << j for j, b in enumerate(word))

        for gate in c.gates:
            if gate.outputs:
                data = gate.fn(tuple(map(read, gate.inputs)))
                if data is None:
                    break
                for ports, x in zip(gate.outputs, data, strict=True):
                    assert 0 <= x < 1 << len(ports)
                    for i, k in enumerate(ports):
                        values[k] = x >> i & 1
        else:
            wires = [None] * m
            for i, gate in enumerate(c.gates):
                word = tuple(k for word in gate.inputs + gate.outputs for k in word)
                for e, k in zip(R[i].ports, word, strict=True):
                    wires[e] = values[k]
            # Copy to the two subdivided path ports from their direct occurrence.
            for v in L:
                for e in v.ports[1:]:
                    wires[e] = wires[v.ports[0]]
            assert None not in wires
            term = 1
            for v in L + R:
                term *= v.entry(tuple(wires[e] for e in v.ports))
            result += term
    return result


def network_tests():
    for n in (2, 3, 4, 5):
        w = {(i, j): i - j for i in range(n) for j in range(n) if i != j}
        net = Ranked(n, w)
        assert net.query(1, [], [], Counter(), count=True) == factorial(n - 1)
    dis = {(0, 1): 1, (1, 0): 1, (2, 3): 1, (3, 2): 1}
    bad = Ranked(4, dis)
    assert bad.query(1, [], [], Counter(), count=True) == 0
    assert sum(direct_network(bad, (z,), [], []) for z in bad.shapes) == 0
    checks = full = 0
    for n, r in [(3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3)]:
        w = {
            (i, j): rng.randrange(-8, 10) for i in range(n) for j in range(n) if i != j
        }
        net = Ranked(n, w)
        paths = list(tours(n, w))
        for trial in range(8):
            copies = tuple(range(r))
            x = [rng.choice(paths) for _ in copies]
            fixed = {e: sum(e in t for t in x) for e in w if rng.randrange(3) == 0}
            if trial % 4 == 0:
                fixed[0, 1] = r + 1
            testing = tuple(range(0, r, 2))
            tests = [Test(testing, w, -3, 7, 1, 5), Test((0,), w, 0, 1, 0, 0)]
            totals = [Total(copies, fixed)]
            expected = sum(
                all(sum(e in t for t in xs) == v for e, v in fixed.items())
                and 1 <= (sum(w[e] for k in testing for e in xs[k]) - 3) % 7 <= 5
                for xs in product(paths, repeat=r)
            )
            got = net.query(r, totals, tests, Counter(), count=True)
            assert got == expected, (n, r, trial, got, expected)
            if n == 3 and r <= 2 or (n == 4 and r == 1):
                raw = sum(
                    direct_network(net, sh, totals, tests)
                    for sh in product(net.shapes, repeat=r)
                )
                assert raw == expected
                full += 1
            checks += 1
    # Literal equality path and a deliberately scaled recursive contraction.
    c = Circuit()
    bit = c.word(1)
    c.gate([bit], (), lambda x: x[0])
    c.gate([bit], (), lambda x: x[0])
    left, right, m, d, s = c.network()
    assert m == 4 and Engine().contract(left, right, 2, s) == 1
    e = Engine([(2, 1, 1)])
    assert e.contract(left, right, 2, s) == 1 and e.stats["active"] == 1
    print(
        "PASS",
        checks,
        "constrained copy counts,",
        full,
        "complete circuit comparisons, disconnected cancellation and forced four-wire contraction",
        flush=True,
    )


def check_matrix(a, exercise=False):
    expected = oracle(a)
    path, cost, stats = solve(a, exercise)
    assert cost == expected, (a, path, cost, expected, stats)
    if path:
        assert (
            path[0] == 0
            and sorted(path) == list(range(len(a)))
            and score(a, path) == cost
        )
    else:
        assert expected is None
    assert stats.get("recursive_calls", 0) == 0
    return stats


def solver_tests():
    for a in [[[None]], [[None, -2], [7, None]], [[None, None], [9, None]]]:
        check_matrix(a)
    for vals in product((None, -2, 7), repeat=6):
        it = iter(vals)
        check_matrix(
            [[next(it) if i != j else None for j in range(3)] for i in range(3)]
        )
    for _ in range(15):
        a = [
            [
                None
                if u == v or rng.random() < 0.26
                else Fraction(rng.randint(-6, 7), rng.choice([1, 2, 3]))
                for v in range(3)
            ]
            for u in range(3)
        ]
        check_matrix(a)
    print(
        "PASS 729 three-city matrices, 15 signed rational cases and 3 small boundary cases",
        flush=True,
    )
    for name in ["flip3", "signed", "six-switches"]:
        it = iter((root / "examples" / (name + ".txt")).read_text().split())
        n = int(next(it))
        a = [
            [None if (v := next(it)) in ("x", "-") else Fraction(v) for _ in range(n)]
            for _ in range(n)
        ]
        stats = check_matrix(a)
        assert stats["policy"] == "finite"
        print("PASS", name, stats, flush=True)
        if name == "flip3":
            stats = check_matrix(a, True)
            assert stats["max_pool_size"] == 64 and stats["max_copies"] == 128
            print("PASS four-block exercise", stats, flush=True)
    check_matrix(
        [
            [None, 0, None, None],
            [1, None, None, None],
            [None, None, None, 0],
            [None, None, 0, None],
        ]
    )


matching_tests()
network_tests()
cover_tests()
solver_tests()
