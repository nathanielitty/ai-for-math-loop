"""Arithmetic for the scalar (ell=1) specialization of contraction theorem D.1.
A ring element is a trimmed tuple, least significant coefficient first.
"""

from fractions import Fraction
from functools import lru_cache
from math import prod


def mod2(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def gcd2(a, b):
    while b:
        a, b = b, mod2(a, b)
    return a


def irreducible(f, e):
    # Any proper factorization has an irreducible factor of degree <= e/2.
    x = 2
    for _ in range(e // 2):
        x = mod2(sum(1 << (2 * i) for i in range(e) if (x >> i) & 1), f)
        if gcd2(f, x ^ 2) != 1:
            return False
    return True


@lru_cache(None)
def modulus(e):
    return next(f for f in range((1 << e) + 1, 2 << e, 2) if irreducible(f, e))


def val(x):
    if not x:
        raise ValueError("v2(0)")
    return (x & -x).bit_length() - 1


ZERO = ()
ONE = (1,)


class Ring:
    def __init__(self, e, p):
        if p < 1 or e < 2:
            raise ValueError("bad precision")
        self.e, self.p, self.N = e, p, 1 << p
        self.mask = self.N - 1
        f = modulus(e)
        self.steps = [e - i for i in range(e) if (f >> i) & 1]
        self.inverses = {}

    def scalar(self, x):
        x &= self.mask
        return (x,) if x else ZERO

    def point(self, x):
        if x < 0 or x >= 1 << self.e:
            raise ValueError("insufficient field size")
        return tuple((x >> i) & 1 for i in range(x.bit_length()))

    def norm(self, v):
        r = [x & self.mask for x in v]
        while r and not r[-1]:
            r.pop()
        return tuple(r)

    def add(self, a, b):
        if not a:
            return b
        if not b:
            return a
        if len(a) < len(b):
            a, b = b, a
        c = list(a)
        for i, x in enumerate(b):
            c[i] += x
        return self.norm(c)

    def sub(self, a, b):
        if not b:
            return a
        c = list(a) + [0] * (len(b) - len(a))
        for i, x in enumerate(b):
            c[i] -= x
        return self.norm(c)

    def scale(self, a, n):
        if not n or not a:
            return ZERO
        if n == 1:
            return a
        return self.norm([x * n for x in a])

    def mul(self, a, b):
        if not a or not b:
            return ZERO
        if len(a) == 1:
            return self.scale(b, a[0])
        if len(b) == 1:
            return self.scale(a, b[0])
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    c[i + j] += x * y
        for j in range(len(c) - 1, self.e - 1, -1):
            if c[j]:
                for step in self.steps:
                    c[j - step] -= c[j]
        return self.norm(c[: self.e])

    def power(self, x, k):
        ans = ONE
        while k:
            if k & 1:
                ans = self.mul(ans, x)
            k >>= 1
            if k:
                x = self.mul(x, x)
        return ans

    def inv(self, x):
        if not any(y & 1 for y in x):
            raise ArithmeticError("nonunit")
        if len(x) == 1:
            return self.scalar(pow(x[0], -1, self.N))
        if x not in self.inverses:
            f = Ring(self.e, 1)
            y = f.power(f.norm(x), (1 << self.e) - 2)
            k = 1
            while k < self.p:
                y = self.mul(y, self.sub((2,), self.mul(x, y)))
                k *= 2
            if self.mul(y, x) != ONE:
                raise ArithmeticError("Hensel inverse")
            self.inverses[x] = y
        return self.inverses[x]

    def rational(self, q):
        if q.denominator % 2 == 0:
            raise ArithmeticError("precision loss in recovery")
        return q.numerator * pow(q.denominator, -1, self.N) & self.mask


def interpolate(R, values, length):
    """Newton divided differences, then Horner conversion truncated at length."""
    x = [R.point(i) for i in range(len(values))]
    a = list(values)
    for j in range(1, len(a)):
        for i in range(len(a) - 1, j - 1, -1):
            a[i] = R.mul(R.sub(a[i], a[i - 1]), R.inv(R.sub(x[i], x[i - j])))
    coeff = [ZERO] * length
    for i in range(len(a) - 1, -1, -1):
        for j in range(length - 1, 0, -1):
            coeff[j] = R.sub(coeff[j - 1], R.mul(x[i], coeff[j]))
        coeff[0] = R.sub(a[i], R.mul(x[i], coeff[0]))
    return coeff


def cauchy(R, L, t, z):
    """Evaluate all entries W(q) with q=y-x, cancelling 2-adic content first."""
    grid = range(-L, L)
    alpha = 2 * L
    den = prod(-q for q in grid if q)
    odds = pow(den >> val(den), -1, R.N)
    factors = {}
    for q in grid:
        if t == q:
            continue
        shift = val(t - q)
        factors[q] = R.add(R.scalar((t - q) >> shift), R.scale(z, alpha >> shift))
    out = {}
    for omit in grid:
        w = R.scalar(odds)
        for q, f in factors.items():
            if q != omit:
                w = R.mul(w, f)
        if omit != t:
            w = R.mul(w, R.scale(z, alpha >> val(t - omit)))
        out[omit] = w
    return out


def recover(R, L, jets):
    """Recover at the origin from tapered jets with independently lifted precision."""
    total = [Fraction(0) for _ in range(R.e)]
    for t, (T, terms) in jets.items():
        local = terms.copy()
        weight = Fraction(1)
        for q, (_, other) in jets.items():
            if q == t:
                continue
            weight *= Fraction(-q, t - q) ** len(other)
            factor = T.rational(Fraction(2 * L, t - q))
            for _ in other:
                for j in range(1, len(local)):
                    local[j] = T.sub(local[j], T.scale(local[j - 1], factor))
        for term in local:
            for i, x in enumerate(term):
                total[i] += weight * x
            weight *= Fraction(-t, 2 * L)
    return R.norm([R.rational(x) for x in total])
