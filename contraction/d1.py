"""Scalar Boolean tensor contraction, following Theorem D.1 (see TENSOR.md).
All networks are bipartite. A port name can occur exactly once on each
side. Values use the creation precision of the immutable tensor.
"""

from dataclasses import dataclass
from itertools import combinations, product
from math import comb, isqrt

from ring import ONE, ZERO, Ring, cauchy, interpolate, recover, val


@dataclass(frozen=True)
class Vertex:
    ports: tuple
    entry: object


def validate(left, right):
    def unique(side):
        ports = [i for vertex in side for i in vertex.ports]
        if len(ports) != len(set(ports)):
            raise ValueError("repeated port on one side")
        return ports

    p = unique(left)
    if set(p) != set(unique(right)):
        raise ValueError("unpaired wires")
    return p


def table(ports, values):
    ports = tuple(ports)
    rows = tuple(values)
    if len(rows) != (1 << len(ports)):
        raise ValueError("wrong table length")
    return Vertex(ports, lambda bits: rows[sum(x << i for i, x in enumerate(bits))])


def leaf(left, right, R):
    """Literal leaf, with one Boolean assignment per set of wires."""
    ports = validate(left, right)
    index = {e: k for k, e in enumerate(ports)}
    tensors = [([index[e] for e in v.ports], v.entry) for v in left + right]
    total = ZERO
    for x in range(1 << len(ports)):
        term = ONE
        for ids, entry in tensors:
            term = R.mul(term, entry(tuple((x >> i) & 1 for i in ids)))
            if not term:
                break
        total = R.add(total, term)
    return total


def balance(left, right, r, a):
    """Minimize conditional expected pair collisions one vertex at a time.
    Scores scaled by (r**a)**2 avoid all floating point comparisons.
    """
    ends = [
        {e: (s, j) for j, v in enumerate(side) for e in v.ports}
        for s, side in enumerate((left, right))
    ]
    pairs = list(combinations(ends[0], 2))
    labels = {}
    count = r**a

    def factor(x, y):
        if x == y:
            return count
        if x not in labels or y not in labels:
            return 1
        return count if labels[x] == labels[y] else 0

    def score(label):
        labels[node] = label
        return sum(
            factor(ends[0][i], ends[0][j]) * factor(ends[1][i], ends[1][j])
            for i, j in pairs
        )

    # Choosing a label for an isolated vertex has no effect.
    for j in range(max(len(left), len(right))):
        for s, side in enumerate((left, right)):
            if j >= len(side):
                continue
            node = (s, j)
            labels[node] = (
                min(product(range(r), repeat=a), key=score)
                if side[j].ports
                else (0,) * a
            )
    return labels


def pack(left, right, labels, a):
    """Omit all-empty packets. Within a packet its slot determines orientation."""
    endpoints = [
        {e: labels[s, j] for j, v in enumerate(side) for e in v.ports}
        for s, side in enumerate((left, right))
    ]
    counters = {}
    slots = {}
    for edge, row in endpoints[0].items():
        col = endpoints[1][edge]
        k = counters.get((row, col), 0)
        counters[row, col] = k + 1
        code = tuple((min(x, y), max(x, y)) for x, y in zip(row, col))
        slot = 0
        for i, (x, y) in enumerate(zip(row, col)):
            if x == y:
                slot |= (k & 1) << i
                k >>= 1
            elif x > y:
                slot |= 1 << i
        packet = slots.setdefault((code, k), {})
        if slot in packet:
            raise ArithmeticError("slot collision")
        packet[slot] = edge
    return list(slots.values()), endpoints


def groups_for_node(packets, endpoints, i):
    return [
        (
            {x: endpoints[0][e][i] for x, e in packet.items()},
            {x: endpoints[1][e][i] for x, e in packet.items()},
        )
        for packet in packets
    ]


def modes(packets, groups, W, i, R, stats):
    """Finite-difference form of the geometric modes. Each b-th difference
    is divisible by 2**(b+1). The exact binomial expansion is finite."""
    step = 1 << (i + 1)
    all_modes = []
    for h, packet in enumerate(packets):
        row, col = groups[h]
        tiles = {}
        for y in packet:
            tiles.setdefault(y % step, []).append(y)
        for y0, ys in tiles.items():
            source = col[ys[0]]
            xs = [x for x in packet if row[x] != source]
            if not xs:
                continue
            target = row[xs[0]]
            if not all(row[x] == target for x in xs):
                raise ArithmeticError("bad target")
            # Expand on a dense tile grid up to its last real column.
            # Empty slots have X=0 but are valid evaluation points.
            maxj = max(y // step for y in ys)
            seq = {x: [W[y0 + step * j - x] for j in range(maxj + 1)] for x in xs}
            for b in range(min(maxj + 1, R.p - 1)):
                coeff = {x: v[0] for x, v in seq.items() if v[0]}
                if any(c % (1 << (b + 1)) for elem in coeff.values() for c in elem):
                    raise ArithmeticError("crossing mode precision")
                form = {y: comb(y // step, b) for y in ys if y // step >= b}
                if coeff and form:
                    all_modes.append((h, source, target, b + 1, coeff, form))
                    stats["max_weight"] = max(stats["max_weight"], b + 1)
                seq = {
                    x: [R.sub(w, v) for v, w in zip(a, a[1:])] for x, a in seq.items()
                }
    return all_modes


def budgets(items, p):
    """Only nonzero coefficients can contribute. Limit target degrees too."""
    degree = {}
    for h, src, dst, w, coeff, form in items:
        degree.setdefault((h, dst), set()).update(coeff)
    remaining = {k: len(v) for k, v in degree.items()}
    # Iterative DFS avoids the interpreter recursion limit for large mode lists.
    index = 0
    beta = [0] * len(items)
    while True:
        if index == len(items):
            yield tuple(beta)
            index -= 1
        else:
            beta[index] = 0
            index += 1
            continue
        while index >= 0:
            h, _, dst, w, _, _ = items[index]
            key = h, dst
            if remaining[key] and p > w:
                p -= w
                remaining[key] -= 1
                beta[index] += 1
                index += 1
                break
            remaining[key] += beta[index]
            p += w * beta[index]
            index -= 1
        if index < 0:
            return


def packet_tensor(h, g, packet, groups, W, items, beta, R):
    row, col = groups[h]
    xs = [x for x in packet if row[x] == g]
    ys = [y for y in packet if col[y] == g]
    targets = []
    sources = []
    for (hh, src, dst, w, coeff, form), exp in zip(items, beta):
        if h != hh or not exp:
            continue
        if dst == g:
            targets.append((coeff, exp))
        if src == g:
            sources.append((form, exp))
    ports = tuple([(0, packet[x]) for x in xs] + [(1, packet[y]) for y in ys])

    def entry(bits):
        active = [y for j, y in enumerate(ys) if bits[len(xs) + j]]
        val0 = ONE
        for form, k in sources:
            val0 = R.scale(val0, pow(sum(form.get(y, 0) for y in active), k, R.N))
        if not val0:
            return ZERO
        # Coefficient extraction by depth-first expansion; no polynomial
        # table with an exponential number of monomials is materialized.
        # An explicit stack also works for packets deeper than the host
        # interpreter's recursion limit.
        linear = []
        for j, x in enumerate(xs):
            z = ZERO
            for y in active:
                z = R.add(z, W[y - x])
            terms = [(-1, z if bits[j] else R.sub(ONE, z))]
            for t, (coeff, _) in enumerate(targets):
                if x in coeff:
                    v = coeff[x]
                    terms.append((t, v if bits[j] else R.sub(ZERO, v)))
            linear.append(terms)
        todo = [(0, val0, tuple(k for _, k in targets))]
        out = ZERO
        while todo:
            j, acc, need = todo.pop()
            if not acc or sum(need) > len(xs) - j:
                continue
            if j == len(xs):
                out = R.add(out, acc)
                continue
            for t, v in linear[j]:
                if t < 0:
                    rest = need
                elif need[t]:
                    rest = need[:t] + (need[t] - 1,) + need[t + 1 :]
                else:
                    continue
                todo.append((j + 1, R.mul(acc, v), rest))
        return out

    return Vertex(ports, entry)


class Engine:
    """No schedule means the theorem schedule. For small active-path tests
    only, each explicit level supplies (r,a,u). Forced levels are recorded.
    """

    def __init__(self, schedule=None, leaf_fn=leaf):
        self.schedule = schedule
        self.leaf_fn = leaf_fn

    def contract(self, left, right, p, s=None):
        left, right = list(left), list(right)
        M = len(validate(left, right))
        self.s = s if s is not None else max(2, M)
        if self.s < 2 or p < 1:
            raise ValueError("bad size or precision")
        self.lam = (self.s - 1).bit_length()
        self.H = (self.s + isqrt(self.lam) - 1) // isqrt(self.lam)
        self.stats = dict(
            active=0, leaves=0, products=0, max_weight=0, max_depth=0, points=0
        )
        e = 4 * self.lam
        if self.schedule:
            # A scaled call can violate the theorem's field-size bound.
            e = max(
                e,
                max(
                    (max(1, M) * (2 * (1 << a) - 1) * (1 << i) + 1).bit_length()
                    for i, (_, a, u) in enumerate(self.schedule)
                ),
            )
        R = Ring(e, p)

        def lift(v):
            return Vertex(v.ports, lambda bits: R.scalar(v.entry(bits)))

        out = self._rec(list(map(lift, left)), list(map(lift, right)), R, 0)
        if len(out) > 1:
            raise ArithmeticError("result outside scalar subring")
        return out[0] if out else 0

    def _rec(self, left, right, R, depth):
        M = sum(len(v.ports) for v in left)
        self.stats["max_depth"] = max(self.stats["max_depth"], depth)

        def direct():
            self.stats["leaves"] += 1
            return self.leaf_fn(left, right, R)

        if self.schedule is not None:
            if depth >= len(self.schedule) or M == 0:
                return direct()
            r, a, u = self.schedule[depth]
            if r < 1 or not 1 <= u <= a:
                raise ValueError("bad experimental schedule")
        else:
            if M <= self.H:
                return direct()
            r = 64
            u = self.lam // (131072 << depth)
            if not u or M < u or u**5 < self.lam**4:
                return direct()
            a = 2 * sum(self.lam // (131072 << j) for j in range(depth + 1))
            L = 1 << a
            arr = r ** (2 * a)
            # ceil(s^(9/10)), no floating point.
            lo, hi = 0, self.s
            while hi - lo > 1:
                k = (lo + hi) // 2
                if k**10 < self.s**9:
                    lo = k
                else:
                    hi = k
            if (
                M < 2 * arr * arr * hi
                or M < L * arr
                or 2 * L > hi
                or max(len(v.ports) for v in left + right) > hi
            ):
                return direct()
        self.stats["active"] += 1
        labels = balance(left, right, r, a)
        packets, ends = pack(left, right, labels, a)
        L = 1 << a
        h = (3 * M + u - 1) // u
        jets = {}
        for t in range(-L, L):
            if not t or val(t) >= u:
                continue
            i = val(t)
            count = h * (u - i)
            T = Ring(R.e, R.p + 8 * h * (L >> i) + 8 * M * (a + 1))
            grouped = groups_for_node(packets, ends, i)
            retained = {}
            for side, vs in enumerate((left, right)):
                for j, v in enumerate(vs):
                    g = labels[side, j][i]
                    # Entries always come from their immutable creation ring.
                    retained.setdefault(g, []).append(
                        Vertex(tuple((side, e) for e in v.ports), v.entry)
                    )
            tasks = {
                g: [
                    k
                    for k, (rg, cg) in enumerate(grouped)
                    if g in rg.values() or g in cg.values()
                ]
                for g in retained
            }
            values = []
            for point in range(M * (2 * L - 1) + 1):
                W = cauchy(T, L, t, T.point(point))
                items = modes(packets, grouped, W, i, T, self.stats)
                value = ZERO
                for beta in budgets(items, T.p):
                    self.stats["products"] += 1
                    term = ONE
                    for g, vs in retained.items():
                        children = [
                            packet_tensor(k, g, packets[k], grouped, W, items, beta, T)
                            for k in tasks[g]
                        ]
                        if (
                            self.schedule is None
                            and 8 * sum(len(v.ports) for v in vs) > M
                        ):
                            raise ArithmeticError("child failed to shrink")
                        term = T.mul(term, self._rec(vs, children, T, depth + 1))
                        if not term:
                            break
                    value = T.add(value, term)
                values.append(value)
                self.stats["points"] += 1
            jets[t] = T, interpolate(T, values, count)
        return recover(R, L, jets)
