"""Exact directed TSP. Deterministic construction of §§2, 4, 5.1 and 6."""

from collections import Counter
from fractions import Fraction
from math import lcm
from blocks import parameters, schedule, first_pass, second_pass
from localnet import Ranked
from queries import Test, Total
from sparsify import sparse_graphs


class Optimizer:
    def __init__(self, n, w, plan, stats):
        self.net = Ranked(n, w)
        self.arcs = self.net.arcs
        self.w = w
        self.n = n
        self.plan = plan
        self.stats = stats
        if any(
            sum(width for width, h in blocks) != len(w)
            or any(width <= 0 or h < 1 for width, h in blocks)
            for blocks in (plan.first, plan.second)
        ):
            raise ValueError("bad coordinate partition")

    def possible(self, pool, rule, length=1, prefix=()):
        """Use fresh witnesses for each selected tour of the projection tuple."""
        p = self.plan.p if pool is not None else 1
        totals = []
        tests = []
        indices = tuple(i * p for i in range(length))
        if pool is not None:
            counts = dict(zip(self.arcs, pool, strict=True))
            for i in indices:
                totals.append(Total(tuple(range(i, i + p)), counts))
                tests.append(Test((i,), *rule))
        if prefix:
            totals.append(
                Total(indices, dict(zip(self.arcs[: len(prefix)], prefix, strict=True)))
            )
        return self.net.query(length * p, totals, tests, self.stats)

    def renew(self, old, rule, weights, mu):
        first = set()
        for pool in old:

            def check(length, prefix, pool=pool):
                return self.possible(pool, rule, length, prefix)

            if check(1, ()):
                first.update(first_pass(self.plan.first, check, self.stats))
        pools = second_pass(self.plan.second, first, self.stats)
        if not pools:
            raise ArithmeticError("lost every tour during renewal")
        p = self.plan.p
        for z in pools:
            price = sum(x * weights[e] for e, x in zip(self.arcs, z, strict=True))
            if sum(z) != self.n * p or not p * mu <= price <= p * (mu + self.n):
                raise ArithmeticError("invalid pool mass or cost")
        self.stats["rebuilds"] += 1
        self.stats["peak_pools"] = max(self.stats["peak_pools"], len(pools))
        return pools

    def witness(self, pool, rule):
        prefix = ()
        for _ in self.arcs:
            yes = int(not self.possible(pool, rule, 1, prefix + (0,)))
            prefix += (yes,)
        if not self.possible(pool, rule, 1, prefix):
            raise ArithmeticError("inconsistent fixing")
        out = {i: j for (i, j), x in zip(self.arcs, prefix, strict=True) if x}
        path = [0]
        for _ in range(self.n - 1):
            path.append(out[path[-1]])
        if sum(prefix) != self.n or len(set(path)) != self.n or out[path[-1]] != 0:
            raise ArithmeticError("invalid recovered tour")
        return path

    def solve(self):
        if not self.possible(None, None):
            return [], None
        mu = 0
        pools = self.renew([None], None, dict.fromkeys(self.arcs, 0), mu)
        m = (2 * self.plan.p + 1) * self.n + 1
        for bit in reversed(range(max(1, max(self.w.values()).bit_length()))):
            weights = {e: x >> bit for e, x in self.w.items()}
            coeff = {e: x % m for e, x in weights.items()}
            shift = (-2 * mu) % m
            for d in range(self.n + 1):
                rule = (coeff, shift, m, d, d)
                found = next(
                    (pool for pool in pools if self.possible(pool, rule)), None
                )
                if found is not None:
                    break
            else:
                raise ArithmeticError("no least attainable offset")
            mu = 2 * mu + d
            self.stats["bit_steps"] += 1
            if not bit:
                path = self.witness(found, rule)
                if sum(self.w[e] for e in zip(path, path[1:] + [0])) != mu:
                    raise ArithmeticError("witness cost mismatch")
                return path, mu
            pools = self.renew(pools, (coeff, shift, m, d, d + self.n), weights, mu)


def solve(matrix, exercise=False):
    n = len(matrix)
    if not n or any(len(row) != n for row in matrix):
        raise ValueError("expected nonempty square matrix")
    if n == 1:
        return [0], Fraction(0), {"policy": "trivial"}
    original = {
        (i, j): Fraction(x)
        for i, row in enumerate(matrix)
        for j, x in enumerate(row)
        if i != j and x is not None
    }
    if n == 2:
        ok = len(original) == 2
        return (
            ([0, 1] if ok else []),
            (sum(original.values()) if ok else None),
            {"policy": "trivial"},
        )
    den = lcm(*(x.denominator for x in original.values()))
    costs = {e: int(v * den) for e, v in original.items()}
    offset = max(0, -min(costs.values(), default=0))
    weights = {e: v + offset for e, v in costs.items()}
    _, _, raw = parameters(n)
    q = 3 if exercise else max(3, min(n, raw))
    stats = Counter()
    stats["recursive_calls"] = 0
    stats["subgraphs"] = 0
    stats["raw_q"] = raw
    stats["q"] = q
    winner = []
    price = None
    policies = set()
    for sparse in sparse_graphs(n, weights, q, stats, force=exercise):
        stats["subgraphs"] += 1
        if any(len({e[k] for e in sparse}) != n for k in (0, 1)):
            continue
        plan = schedule(n, len(sparse), exercise)
        if plan.q != q:
            raise ArithmeticError("parameter mismatch")
        policies.add(plan.policy)
        stats["max_pool_size"] = max(stats["max_pool_size"], plan.p)
        stats["max_blocks"] = max(
            stats["max_blocks"], len(plan.first) + len(plan.second)
        )
        tour, cost = Optimizer(n, sparse, plan, stats).solve()
        if not tour:
            continue
        actual = sum(original[e] for e in zip(tour, tour[1:] + [0]))
        if actual * den + n * offset != cost:
            raise ArithmeticError("normalization mismatch")
        if price is None or actual < price:
            price = actual
            winner = tour
    return (
        winner,
        price,
        {**stats, "policy": ",".join(sorted(policies)) or "degree rejection"},
    )


if __name__ == "__main__":
    import argparse, json, sys

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--exercise",
        action="store_true",
        help="force representative matchings and four small blocks for testing",
    )
    args = parser.parse_args()

    def parse(x):
        return None if x in ["x", "X", "-"] else Fraction(x)

    try:
        words = sys.stdin.read().split()
        if not words:
            raise ValueError("missing matrix")
        n = int(words[0])
        if n < 1 or len(words) != 1 + n * n:
            raise ValueError("invalid matrix size")
        matrix = [
            [parse(v) for v in words[1 + i * n : 1 + (i + 1) * n]] for i in range(n)
        ]
        path, value, stats = solve(matrix, args.exercise)
    except (
        ValueError,
        ZeroDivisionError,
        ArithmeticError,
        MemoryError,
        OverflowError,
        RecursionError,
    ) as e:
        parser.error(f"no result ({type(e).__name__}) {e}")
    print(
        json.dumps(
            dict(tour=path, cost=str(value) if value is not None else None, stats=stats)
        )
    )
