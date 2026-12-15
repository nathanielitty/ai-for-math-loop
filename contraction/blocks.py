"""Deterministic projection trees, §§4.1–4.4. Tuples use unbounded integers."""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt, prod
from itertools import accumulate


@dataclass(frozen=True)
class Plan:
    q: int
    first: tuple
    second: tuple
    policy: str

    @property
    def p(self):
        return prod(2 * h for _, h in self.first + self.second)


def parameters(n):
    """Exact integer floors of log log n, square roots and q (all logs base 2)."""
    if n < 3:
        raise ValueError("n must be at least 3")
    J = isqrt((n.bit_length() - 1).bit_length() - 1)
    P = 1
    steps = []
    for i in range(1, J + 1):
        h = 2 * i * i
        P *= 2 * h
        steps.append((h, P.bit_length()))
    W = sum((Fraction(1, d) for _, d in steps), Fraction())
    return steps, W, root_q(W)


def root_q(W):
    if W <= 1:
        return 0
    # k^2 <= W log_2 W iff 2^(k^2 den) den^num <= num^num.
    top, bot = W.numerator, W.denominator
    q = 0
    a, b = pow(top, top), pow(bot, top)
    while (b << ((q + 1) ** 2 * bot)) <= a:
        q += 1
    return q


def schedule(n, m, exercise=False):
    if not m:
        raise ValueError("need at least one coordinate")
    steps, W, q = parameters(n)
    if exercise:
        # Two genuine blocks in both passes on toy instances.
        if m < 2:
            raise ValueError("two nonempty blocks needed")
        half = ((m // 2, 1), (m - m // 2, 2))
        return Plan(3, half, half, "exercise")
    return partition(n, m, steps, W, q)


def partition(n, m, steps, W, q):
    if 3 <= q <= n:
        split = next(
            i
            for i, x in enumerate(accumulate(Fraction(1, d) for _, d in steps), 1)
            if x >= W / 2
        )

        def interval(xs):
            left = m
            rows = []
            for h, d in xs:
                width = min(left, (1000 * q * n * W.denominator) // (d * W.numerator))
                if width:
                    rows.append((width, h))
                    left -= width
                if not left:
                    return tuple(rows)
            return ()

        one = interval(steps[:split])
        two = interval(steps[split:])
        if one and two:
            return Plan(q, one, two, "proposition-4.2")
    # A finite initial range. Use a valid two-pass schedule with h=1.
    return Plan(max(3, min(q, n)), ((m, 1),), ((m, 1),), "finite")


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def cover(points, h):
    """For each input u return a chosen total v and 2h-1 witnesses for v-u."""
    A = sorted(set(points))
    if not A:
        return {}
    if h < 1:
        raise ValueError("h must be positive")
    zero = (0,) * len(A[0])
    sums = [{zero: ()}]
    for _ in range(2 * h):
        level = {}
        for x, parts in sums[-1].items():
            for u in A:
                level.setdefault(add(x, u), parts + (u,))
        sums.append(level)
    i = min(
        range(h + 1, 2 * h + 1), key=lambda j: Fraction(len(sums[j]), len(sums[j - 1]))
    )
    pad = (A[0],) * (2 * h - i)
    index = {v: {} for v in sums[i]}
    for x, parts in sums[i - 1].items():
        for u in A:
            index[add(x, u)][u] = parts
    todo = set(A)
    assignments = {}
    while todo:
        v = max(index, key=lambda x: len(todo.intersection(index[x])))
        total = tuple(a + (2 * h - i) * b for a, b in zip(v, A[0], strict=True))
        hit = todo.intersection(index[v])
        if not hit:
            raise ArithmeticError("invalid cover")
        for u in hit:
            assignments[u] = (total, index[v][u] + pad)
        todo.difference_update(hit)
    return assignments


def projections(check, length, prefix, width):
    """Prune a coordinate prefix only if no tuple in this node extends it."""
    level = [prefix]
    for _ in range(width):
        level = [
            z + (k,)
            for z in level
            for k in range(length + 1)
            if check(length, z + (k,))
        ]
        if not level:
            break
    return [z[len(prefix) :] for z in level]


def first_pass(blocks, check, stats):
    nodes = {()}
    length = 1
    for width, h in blocks:
        children = set()
        for z in sorted(nodes):
            stats["first_nodes"] += 1
            A = projections(check, length, z, width)
            scaled = tuple(2 * h * v for v in z)
            for v, _ in cover(A, h).values():
                children.add(scaled + v)
        length *= 2 * h
        nodes = children
    return nodes


def second_pass(blocks, points, stats):
    nodes = {(): set(points)}
    for width, h in blocks:
        children = {}
        for z, items in nodes.items():
            stats["second_nodes"] += 1

            def project(x, start=len(z), size=width):
                return x[start : start + size]

            reps = {project(x): x for x in sorted(items)}
            assignment = cover(reps, h)
            for x in sorted(items):
                v, parts = assignment[project(x)]
                dest = tuple(2 * h * k for k in z) + v
                full = (
                    x  # Keep the actual sender, even if its projection is duplicated.
                )
                for part in parts:
                    full = add(full, reps[part])
                if full[: len(dest)] != dest:
                    raise ArithmeticError("bad second-pass projection")
                children.setdefault(dest, set()).add(full)
        nodes = children
    if any(items != {z} for z, items in nodes.items()):
        raise ArithmeticError("incomplete second pass")
    return sorted(nodes)
