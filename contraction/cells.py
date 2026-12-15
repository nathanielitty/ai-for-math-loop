"""§6.2 cell counts, subset ranks and the three disjoint inversion counts.
The small-instance compiler fuses the deterministic checking circuit.
"""

from itertools import product
from math import comb

from d1 import Engine, Vertex, leaf


def unrank(cell, k, index):
    """Lexicographic k-subset, in polynomial space."""
    if index < 0 or index >= comb(len(cell), k):
        raise ValueError("invalid rank")
    for i, e in enumerate(cell):
        if not k:
            break
        size = comb(len(cell) - i - 1, k - 1)
        if index < size:
            yield e
            k -= 1
        else:
            index -= size


def grid(n, arcs):
    g = 1
    while g**4 < n:
        g += 1
    sizes = [n // g + int(i < n % g) for i in range(g)]
    group = [i for i, size in enumerate(sizes) for _ in range(size)]
    cells = [[] for _ in range(g * g)]
    for i, j in sorted(arcs):
        cells[group[i] * g + group[j]].append((i, j))

    # Row and column margins equal the corresponding vertex counts.
    def visit(h, left, right, prefix):
        if h == g * g:
            yield tuple(prefix)
            return
        i, j = divmod(h, g)
        hi = min(left[i], right[j], len(cells[h]))
        lo = max(left[i] if j == g - 1 else 0, right[j] if i == g - 1 else 0)
        for k in range(lo, hi + 1):
            left[i] -= k
            right[j] -= k
            yield from visit(h + 1, left, right, prefix + [k])
            left[i] += k
            right[j] += k

    return group, cells, visit(0, sizes.copy(), sizes.copy(), [])


def sign(n, group, succ, marks):
    if len(set(succ)) != n or -1 in succ:
        return 0
    if any(marks[i] != marks[j] for i, j in enumerate(succ)):
        return 0
    picked = [(i, j) for i, j in enumerate(succ) if marks[i]]
    # Tail groups tied, then head groups tied among different tail groups.
    parity = len(picked)
    counts = {}
    for i, j in picked:
        key = group[i], group[j]
        counts[key] = counts.get(key, 0) + 1
        for a, b in picked:
            if a < i and b > j and (group[a] == group[i] or group[b] == group[j]):
                parity += 1
    # Remaining inversions have two different row and column groups.
    parity += sum(
        v * w
        for (i, j), v in counts.items()
        for (a, b), w in counts.items()
        if i < a and j > b
    )
    return -1 if parity & 1 else 1


def cell_query(n, arcs, r, totals, tests, stats, schedule):
    group, cells, shapes = grid(n, arcs)
    choices = []
    for shape in shapes:
        choices.append(shape)
        if len(choices) ** r > 20000:
            raise ValueError("cell branch capacity")
    answer = 0
    for counts in product(choices, repeat=r):
        # Slots at a cell encode its subset rank, least significant bit first.
        layout = []
        left = []
        m = 0
        for copy in counts:
            row = []
            for cell, k in zip(cells, copy):
                bound = comb(len(cell), k)
                width = (bound - 1).bit_length()
                ports = tuple(range(m, m + width))
                m += width
                if width:
                    left.append(
                        Vertex(
                            ports,
                            lambda bits, b=bound: int(
                                sum(v << i for i, v in enumerate(bits)) < b
                            ),
                        )
                    )
                row.append((cell, k, ports))
            layout.append(row)
        mark_start = m
        # A loopless cycle has at least two vertices. Reject masks with
        # a singleton color class before decoding any selected subsets.
        for _ in range(r):
            left.insert(
                0,
                Vertex(
                    tuple(range(m, m + n - 1)), lambda v: int(sum(v) not in (1, n - 1))
                ),
            )
            m += n - 1
        if m > 22 or (schedule and m > 10):
            raise ValueError("cell assignment capacity")

        def check(bits, layout=layout, mark_start=mark_start):
            maps = []
            sgn = 1
            for z, row in enumerate(layout):
                succ = [-1] * n
                for cell, k, ports in row:
                    if not k:
                        continue
                    rank = sum(bits[i] << j for j, i in enumerate(ports))
                    if rank >= comb(len(cell), k):
                        return 0
                    for i, j in unrank(cell, k, rank):
                        if succ[i] != -1:
                            return 0
                        succ[i] = j
                p = mark_start + z * (n - 1)
                sgn *= sign(n, group, succ, (0,) + bits[p : p + n - 1])
                if not sgn:
                    return 0
                maps.append(succ)
            for total in totals:
                for (i, j), x in total.coords.items():
                    if sum(maps[z][i] == j for z in total.copies) != x:
                        return 0
            for t in tests:
                a = t.offset + sum(
                    t.w.get((i, j), 0) for z in t.copies for i, j in enumerate(maps[z])
                )
                if not t.low <= a % t.modulus <= t.high:
                    return 0
            return sgn

        # At a root leaf the left factors are independent 0/1 predicates.
        # Iterate their individual supports. Recursive children instead have
        # general ring entries and must use the generic leaf evaluator.
        def supported(L, B, R):
            if engine.stats["active"]:
                return leaf(L, B, R)
            vector = [0] * len(B[0].ports)
            total = R.scalar(0)

            def visit(k):
                nonlocal total
                if k == len(L):
                    total = R.add(total, B[0].entry(tuple(vector)))
                    return
                v = L[k]
                for bits in product((0, 1), repeat=len(v.ports)):
                    if not v.entry(bits):
                        continue
                    for i, b in zip(v.ports, bits):
                        vector[i] = b
                    visit(k + 1)

            visit(0)
            return total

        engine = Engine(schedule, supported)
        count = engine.contract(left, [Vertex(tuple(range(m)), check)], m + 1)
        if count > 1 << m:
            raise ArithmeticError("negative branch count")
        answer += count
        if stats is not None:
            for k, v in engine.stats.items():
                if k.startswith("max_"):
                    stats[k] = max(stats.get(k, 0), v)
                else:
                    stats[k] = stats.get(k, 0) + v
            stats["branches"] = stats.get("branches", 0) + 1
    if stats is not None:
        stats["queries"] = stats.get("queries", 0) + 1
    return answer
