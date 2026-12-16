"""Reproduce the two scalar certificates in G10 and G11 (TeX 5789-5921).

Use Python 3.10+ and standard-library Fraction.  All interval endpoints and
partial derivatives are rational and all comparisons and bisections are exact.
"""
from fractions import Fraction as Q
from itertools import product
import sys

LAMBDA = Q(17, 4)
A_MIN, A_MAX, V_MAX = Q(".362"), Q(".38766"), Q(1, 62)
EXTRA, FLOOR = Q(".35"), Q(1, 10**10)
R_BOX = ((Q(0), Q(1)), (Q(0), V_MAX))
T_BOX = ((A_MIN, A_MAX), (Q("2.4"), Q("4.6")), (Q(0), V_MAX))
G_VALUES = [Q(n, 1000) for n in (655, 665, 680, 690, 705, 720)]
ROWS = (
    (0, 2, 27040, 125916, 10063, 75637, 1887, 3009,
     0, 20484, 2067, 5593, 1834, 1395),
    (2, 6, 27170, 111430, 9611, 70155, 1898, 1944,
     7219, 15993, 893, 4711, 1654, 1218),
    (6, 15, 27279, 87113, 8960, 64812, 1914, 909,
     23250, 1631, 730, 3969, 1426, 994),
    (15, 45, 27170, 43203, 7978, 65765, 1239, 265,
     33898, 0, 0, 0, 2497, 3999),
)


class Range:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, other):
        if isinstance(other, Range):
            return Range(self.lo+other.lo, self.hi+other.hi)
        return Range(self.lo+other, self.hi+other)

    def __neg__(self):
        return Range(-self.hi, -self.lo)

    def __mul__(self, other):
        if not isinstance(other, Range):
            if other >= 0:
                return Range(self.lo*other, self.hi*other)
            return Range(self.hi*other, self.lo*other)
        a, b = self.lo, self.hi
        c, d = other.lo, other.hi
        # Equivalent to taking all four products, omitting redundant terms.
        if a >= 0:
            return Range(a*c if c >= 0 else b*c, b*d if d >= 0 else a*d)
        if b <= 0:
            return Range(a*d if d >= 0 else b*d, b*c if c >= 0 else a*c)
        return Range(min(a*d, b*c), max(a*c, b*d))

    def __pow__(self, n):
        a, b = self.lo, self.hi
        if n < 0:
            assert a > 0
            return Range(b**n, a**n)
        if n == 0:
            return ONE
        if n % 2:
            return Range(a**n, b**n)
        return Range(Q(0) if a <= 0 <= b else min(abs(a), abs(b))**n,
                     max(abs(a), abs(b))**n)


ZERO = Range(Q(0), Q(0))
ONE = Range(Q(1), Q(1))


class Jet:
    __slots__ = ("value", "grad")

    def __init__(self, value, grad):
        self.value, self.grad = value, grad

    def __add__(self, y):
        if isinstance(y, Jet):
            return Jet(self.value+y.value, tuple(a+b for a, b in zip(self.grad, y.grad)))
        return Jet(self.value+y, self.grad)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.value, tuple(-a for a in self.grad))

    def __sub__(self, y):
        return self+(-y)

    def __rsub__(self, y):
        return (-self)+y

    def __mul__(self, y):
        if isinstance(y, Jet):
            return Jet(self.value*y.value, tuple(a*y.value+b*self.value
                for a, b in zip(self.grad, y.grad)))
        return Jet(self.value*y, tuple(a*y for a in self.grad))

    __rmul__ = __mul__

    def __pow__(self, n):
        slope = (self.value**(n-1))*n
        return Jet(self.value**n, tuple(a*slope for a in self.grad))


def pos(t):
    if not isinstance(t, Jet):
        return max(Q(0), t)
    if t.value.lo >= 0:
        return t
    slope = Range(Q(0), Q(1)) if t.value.hi > 0 else ZERO
    return Jet(Range(Q(0), max(Q(0), t.value.hi)), tuple(a*slope for a in t.grad))


def expressions(row):
    lo, hi, *coeffs = ROWS[row]
    low, high = Q(lo, 100), Q(hi, 100)
    I, A, D, E, y, w, *pieces = (Q(z, 100000) for z in coeffs)
    terms = [(Q(i, 20), c/(1-Q(i, 20))) for i, c in enumerate(pieces, 8) if c]
    K, H = y/Q(".63")**9, w*Q("1.5")**20

    def F(u):
        return u**9*K+sum(pos(u-p)*c for p, c in terms)

    def G(u):
        return (1+u)**(-20)*H

    def R(u, v):
        t = u*(1+u)**(-1)
        z = t*(u-v)*(1+u-v)**(-1)
        x = (u-v)*(1-v)**(-1)
        f = x**2+LAMBDA*x**8
        up = (u-1)*F(u+v)+(low-1+3*u)*t*F(u)+(1-u)*z*F(u-v)*Q(1, 3)
        down = (1-u)*G(u+v)-(2+high)*t*G(u)+(1-4*high+u)*z*G(u-v)
        return t*(I+E*v)+A*(z-A_MIN*t)+D*(t*(1/A_MIN)-1)-(t-z)*f+up+down

    def select(x, g):
        def T(a, b, v):
            B, C = 1-a, b-2+a
            V = x-a*g
            denom = b-2+x+(Q(".5")-a)*(1/Q(".61234"))-Q(".53")*v
            J = I+A*(a-A_MIN)+D*(1/A_MIN-b)+E*v
            L = J*(B-V)*denom-B*V*(B+LAMBDA*C-(1+LAMBDA)*denom)
            return 17*B**3*C*V**2-L**2
        return T
    return R, select


def check(expr, initial):
    stats = [0, 0, 0, 0, 0]  # nodes, depth, skipped, direct, midpoint
    pending = [(initial, 0)]
    while pending:
        box, depth = pending.pop()
        stats[0] += 1
        stats[1] = max(stats[1], depth)
        if len(box) == 3:
            (al, ar), (_, br), (vl, vr) = box
            if al > A_MAX-EXTRA*vl or br*(ar+vr) < 1+vr:
                stats[2] += 1
                continue
        result = expr(*(Jet(Range(l, h), tuple(ONE if i == j else ZERO
                         for j in range(len(box)))) for i, (l, h) in enumerate(box)))
        if result.value.lo > FLOOR:
            stats[3] += 1
            continue
        error = [max(abs(g.lo), abs(g.hi))*(r-l)/2
                 for g, (l, r) in zip(result.grad, box)]
        mid = tuple((l+r)/2 for l, r in box)
        if expr(*mid) > sum(error)+FLOOR:
            stats[4] += 1
            continue
        assert depth < 32, (box, depth, error, mid)
        i = error.index(max(error))
        l, r = box[i]
        for interval in ((mid[i], r), (l, mid[i])):
            pending.append((box[:i]+(interval,)+box[i+1:], depth+1))
    assert 2*sum(stats[2:]) == stats[0]+1
    return stats


def main(rows):
    if not __debug__:
        raise RuntimeError("Run without -O")
    total, maximum = [0, 0], [0, 0]
    print("row expression nodes depth outside direct midpoint")
    for row in rows:
        R, select = expressions(row)
        tests = [("R", R, R_BOX)]
        for j, edge in product(range(6), range(2)):
            tests.append((f"T{j+1}{'LR'[edge]}", select(Q(43+j+edge, 100),
                          G_VALUES[j]), T_BOX))
        for name, expr, box in tests:
            counts = check(expr, box)
            print(row+1, name, *counts, flush=True)
            i = int(name != "R")
            total[i] += counts[0]
            maximum[i] = max(maximum[i], counts[1])
    print("G10/G11 all passed, node counts", total, "maximum depths", maximum)


if __name__ == "__main__":
    main([int(i)-1 for i in sys.argv[1:]] or range(4))
