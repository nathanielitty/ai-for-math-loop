"""Deterministic §6.2 queries compiled to the bounded-degree network of §5.1."""

from collections import Counter
from dataclasses import dataclass
from itertools import product, chain
from math import comb
from cells import unrank
from queries import factor_data
from d1 import Engine, Vertex, leaf


def size_for_degree(degree):
    """Smallest integer s with s**(9/10) >= degree. Safe rounded-up padding."""
    lo, hi = 0, max(2, degree**2)
    target = degree**10
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**9 < target:
            lo = mid
        else:
            hi = mid
    return hi


def branches(n, arcs):
    g = 1
    while g**4 < n:
        g += 1
    sizes = tuple(n // g + int(i < n % g) for i in range(g))
    group = tuple(i for i, x in enumerate(sizes) for _ in range(x))
    cells = [[] for _ in range(g * g)]
    for i, j in sorted(arcs):
        cells[group[i] * g + group[j]].append((i, j))
    # Iterate the northwest minor. The margins force the remaining cells.
    free = [i * g + j for i in range(g - 1) for j in range(g - 1)]
    shapes = []
    for a in product(
        *(range(1 + min(len(cells[h]), sizes[h // g], sizes[h % g])) for h in free)
    ):
        z = [0] * (g * g)
        for i, k in zip(free, a):
            z[i] = k
        for i in range(g - 1):
            z[i * g + g - 1] = sizes[i] - sum(z[i * g : i * g + g - 1])
        for j in range(g):
            z[(g - 1) * g + j] = sizes[j] - sum(z[i * g + j] for i in range(g - 1))
        if all(0 <= x <= len(cell) for x, cell in zip(z, cells, strict=True)):
            shapes.append(tuple(z))
    return g, group, tuple(map(tuple, cells)), shapes


def flat(xs):
    return tuple(chain.from_iterable(xs))


@dataclass(frozen=True)
class Gate:
    inputs: tuple
    outputs: tuple
    fn: object

    def entry(self, bits):
        vals = []
        j = 0
        for ports in self.inputs + self.outputs:
            vals.append(sum(bits[j + i] << i for i in range(len(ports))))
            j += len(ports)
        k = len(self.inputs)
        result = self.fn(tuple(vals[:k]))
        if self.outputs:
            return int(result is not None and result == tuple(vals[k:]))
        return result


class Circuit:
    """A gate defines its output bits uniquely or rejects the assignment."""

    def __init__(self):
        self.variables = 0
        self.gates = []

    def word(self, width):
        offset = self.variables
        self.variables += width
        return tuple(range(offset, self.variables))

    def gate(self, inputs, widths, fn):
        words = tuple(self.word(b) for b in widths)
        self.gates.append(Gate(tuple(inputs), words, fn))
        return words

    def network(self):
        # Test vertices on the right, occurrence vertices on the left.
        # Subdivision vertices on the right keep each equality path bipartite.
        right = []
        left = []
        uses = [[] for _ in range(self.variables)]
        m = 0
        for gate in self.gates:
            ids = flat(gate.inputs + gate.outputs)
            ports = tuple(range(m, m + len(ids)))
            m += len(ids)
            right.append(Vertex(ports, gate.entry))
            for i, p in zip(ids, ports, strict=True):
                uses[i].append(p)

        def equal(x):
            return int(all(z == x[0] for z in x))

        for ports in uses:
            if not ports:
                right.append(Vertex((m,), lambda _: 1))
                ports.append(m)
                m += 1
            last = ()
            for j, p in enumerate(ports):
                now = (p,) + last
                last = ()
                if j + 1 < len(ports):
                    now += (m,)
                    right.append(Vertex((m, m + 1), equal))
                    last = (m + 1,)
                    m += 2
                left.append(Vertex(now, equal))
        degree = max((len(v.ports) for v in left + right), default=0)
        s = max(
            2, m, self.variables + 1, len(left) + len(right), size_for_degree(degree)
        )
        if degree**10 > s**9:
            raise ArithmeticError("degree accounting")
        return left, right, m, degree, s


def inversions(arcs, group, cross):
    # Within one row count all inversions. In a column exclude equal tail groups.
    return (
        sum(
            i < k and j > l and (not cross or group[i] != group[k])
            for i, j in arcs
            for k, l in arcs
        )
        & 1
    )


class Ranked:
    def __init__(self, n, arcs):
        self.n = n
        self.arcs = tuple(sorted(arcs))
        self.g, self.group, self.cells, self.shapes = branches(n, self.arcs)
        self.field = {e: h for h, cell in enumerate(self.cells) for e in cell}
        self.units = {}

    def decode(self, h, k, num):
        return tuple(unrank(self.cells[h], k, num))

    def copy(self, circuit, shape):
        g = self.g
        ranks = tuple(
            circuit.word((comb(len(cell), k) - 1).bit_length())
            for k, cell in zip(shape, self.cells, strict=True)
        )
        # The mark of vertex zero is a constant zero (a zero-width word).
        marks = tuple(circuit.word(int(i != 0)) for i in range(self.n))
        edge_marks = []
        counts = []
        parity = []
        for i in range(g):
            ids = tuple(range(i * g, i * g + g))
            vertices = tuple(v for v, b in enumerate(self.group) if b == i)

            def row(args, ids=ids, vs=vertices):
                mark = dict(zip(vs, args[g:], strict=True))
                emitted = []
                marked = []
                seen = set()
                for h, num in zip(ids, args[:g], strict=True):
                    if num >= comb(len(self.cells[h]), shape[h]):
                        return None
                    word = 0
                    for t, (u, v) in enumerate(self.decode(h, shape[h], num)):
                        if u in seen:
                            return None
                        seen.add(u)
                        if mark[u]:
                            marked.append((u, v))
                            word |= 1 << t
                    emitted.extend((word, word.bit_count()))
                if len(seen) != len(vs):
                    return None
                return (*emitted, inversions(marked, self.group, False))

            out = circuit.gate(
                [ranks[h] for h in ids] + [marks[x] for x in vertices],
                flat((shape[h], shape[h].bit_length()) for h in ids) + (1,),
                row,
            )
            edge_marks.extend(out[:-1:2])
            counts.extend(out[1:-1:2])
            parity.append(out[-1])
        for j in range(g):
            ids = tuple(range(j, g * g, g))
            vertices = tuple(v for v, b in enumerate(self.group) if b == j)

            def column(args, ids=ids, vs=vertices):
                mark = dict(zip(vs, args[2 * g :], strict=True))
                seen = set()
                marked = []
                for h, num, word in zip(ids, args[:g], args[g : 2 * g], strict=True):
                    if num >= comb(len(self.cells[h]), shape[h]):
                        return None
                    for t, (u, v) in enumerate(self.decode(h, shape[h], num)):
                        if v in seen or mark[v] != (word >> t & 1):
                            return None
                        seen.add(v)
                        if mark[v]:
                            marked.append((u, v))
                if len(seen) != len(vs):
                    return None
                return (inversions(marked, self.group, True),)

            parity.extend(
                circuit.gate(
                    [ranks[h] for h in ids]
                    + [edge_marks[h] for h in ids]
                    + [marks[x] for x in vertices],
                    (1,),
                    column,
                )
            )

        def sign(args):
            sizes = args[: g * g]
            inv = sum(
                x * y
                for h, x in enumerate(sizes)
                for k, y in enumerate(sizes)
                if h // g < k // g and h % g > k % g
            )
            return -1 if (sum(args) + inv) & 1 else 1

        circuit.gate(counts + parity, (), sign)
        return ranks, marks

    def compile(self, shapes, totals, tests):
        c = Circuit()
        ranks = [self.copy(c, sh)[0] for sh in shapes]
        for t in totals:
            checks = [[] for _ in self.cells]
            for e, v in t.coords.items():
                if e in self.field:
                    checks[self.field[e]].append((e, v))
                elif v:
                    c.gate((), (), lambda _: 0)
            for h, pairs in enumerate(checks):
                if not pairs:
                    continue

                def verify(args, h=h, pairs=pairs, sub=t.copies):
                    used = Counter()
                    for k, x in zip(sub, args, strict=True):
                        size = shapes[k][h]
                        if x >= comb(len(self.cells[h]), size):
                            return 0
                        used.update(self.decode(h, size, x))
                    return int(all(used[e] == v for e, v in pairs))

                c.gate([ranks[k][h] for k in t.copies], (), verify)
        for t in tests:
            sums = []
            for h in range(len(self.cells)):

                def subtotal(args, h=h, t=t):
                    amount = 0
                    for k, x in zip(t.copies, args, strict=True):
                        size = shapes[k][h]
                        if x >= comb(len(self.cells[h]), size):
                            return None
                        amount += sum(t.w.get(e, 0) for e in self.decode(h, size, x))
                    return (amount % t.modulus,)

                sums.extend(
                    c.gate(
                        [ranks[k][h] for k in t.copies],
                        ((t.modulus - 1).bit_length(),),
                        subtotal,
                    )
                )
            c.gate(
                sums,
                (),
                lambda a, t=t: int(t.low <= (sum(a) + t.offset) % t.modulus <= t.high),
            )
        return c

    def unit(self, shape):
        """Root-leaf simplification only. Eliminate a copy's unique auxiliary
        bits in gate order. Sum opposite signs before combining copies."""
        if shape in self.units:
            return self.units[shape]
        c = Circuit()
        ranks, marks = self.copy(c, shape)
        result = []
        for nums in product(
            *(
                range(comb(len(cell), k))
                for k, cell in zip(shape, self.cells, strict=True)
            )
        ):
            mass = 0
            for mark in range(1 << (self.n - 1)):
                env = dict(zip(ranks, nums, strict=True))
                env.update((word, (mark << 1) >> i & 1) for i, word in enumerate(marks))
                # All zero-width words denote the same constant zero.
                env[()] = 0
                for gate in c.gates:
                    vals = gate.fn(tuple(env[w] for w in gate.inputs))
                    if vals is None:
                        break
                    if gate.outputs:
                        env.update(zip(gate.outputs, vals, strict=True))
                    else:
                        mass += vals
            if mass:
                arcs = frozenset(
                    flat(
                        self.decode(h, k, num)
                        for h, (k, num) in enumerate(zip(shape, nums, strict=True))
                    )
                )
                if mass != 1:
                    raise ArithmeticError("invalid signed contribution")
                result.append(arcs)
        self.units[shape] = tuple(result)
        return self.units[shape]

    def simplified_sum(self, shapes, totals, tests):
        """Contract additive restrictions over copies by partial integer totals.
        Only used at direct root leaves, never as a substitute for recursion."""
        equalities = [(t.copies, e, v) for t in totals for e, v in t.coords.items()]
        goal = tuple(v for _, _, v in equalities)
        states = {
            (tuple(0 for _ in goal), tuple(t.offset % t.modulus for t in tests)): 1
        }
        for i, shape in enumerate(shapes):
            choices = Counter()
            for edges in self.unit(shape):
                add = tuple(
                    int(i in copies and e in edges) for copies, e, _ in equalities
                )
                inc = tuple(
                    sum(t.w.get(e, 0) for e in edges) % t.modulus
                    if i in t.copies
                    else 0
                    for t in tests
                )
                choices[add, inc] += 1
            remaining = [sum(k > i for k in sub) for sub, _, _ in equalities]
            later = Counter()
            for (old, res), mult in states.items():
                for (add, inc), ways in choices.items():
                    new = tuple(a + b for a, b in zip(old, add, strict=True))
                    if any(
                        x > y or x + d < y
                        for x, y, d in zip(new, goal, remaining, strict=True)
                    ):
                        continue
                    rem = tuple(
                        (a + b) % t.modulus
                        for a, b, t in zip(res, inc, tests, strict=True)
                    )
                    later[new, rem] += mult * ways
            states = later
            if not states:
                return 0
        return sum(
            mult
            for (chosen, z), mult in states.items()
            if chosen == goal
            and all(t.low <= x <= t.high for x, t in zip(z, tests, strict=True))
        )

    def query(
        self, r, totals, tests, stats, *, count=False, levels=None, literal=False
    ):
        factor_data(self.n, self.arcs, r, totals, tests)
        stats["queries"] += 1
        stats["max_copies"] = max(stats["max_copies"], r)
        answer = 0
        # Full prescribed cell totals also determine the sum of the
        # cell sizes across the selected copies. Prune inconsistent guesses.
        margins = []
        for t in totals:
            for h, cell in enumerate(self.cells):
                if cell and all(e in t.coords for e in cell):
                    margins.append((h, t.copies, sum(t.coords[e] for e in cell)))
        for shapes in product(self.shapes, repeat=r):
            if any(
                sum(shapes[i][h] for i in copies) != need for h, copies, need in margins
            ):
                stats["skipped_branches"] += 1
                continue
            c = self.compile(shapes, totals, tests)
            left, right, m, d, s = c.network()
            stats["branches"] += 1
            stats["max_wires"] = max(stats["max_wires"], m)
            stats["max_degree"] = max(stats["max_degree"], d)
            stats["max_size"] = max(stats["max_size"], s)

            engine = Engine(levels)

            def root(L, B, R, engine=engine, shapes=shapes):
                if engine.stats["active"] or literal:
                    return leaf(L, B, R)
                stats["root_sums"] += 1
                return R.scalar(self.simplified_sum(shapes, totals, tests))

            engine.leaf_fn = root
            value = engine.contract(left, right, c.variables + 1, s)
            engine.leaf_fn = leaf
            stats["recursive_calls"] += engine.stats["active"]
            if value > 1 << c.variables:
                raise ArithmeticError("unexpected signed sum")
            answer += value
            if answer and not count:
                return True
        return answer if count else False
