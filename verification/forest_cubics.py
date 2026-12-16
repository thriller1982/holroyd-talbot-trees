"""Reproduce the finite verifications in §§2–3 of the supplied TeX paper.

Run Python 3.10+ without optimization. Uses only exact rational and integer
arithmetic from the standard library. The input constants are transcribed
from formulas (I)–(III) and the table at lines 953–977.
"""
from fractions import Fraction as F
from math import comb, lcm
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active")


class Poly(tuple):
    """Univariate, low degree first, coefficients in Q."""
    def __new__(cls, data):
        if isinstance(data, (int, F)):
            data = [data]
        a = list(map(F, data))
        while len(a) > 1 and not a[-1]:
            a.pop()
        return tuple.__new__(cls, a)

    def coef(self, j):
        return self[j] if j < len(self) else F(0)

    def __add__(self, other):
        b = Poly(other)
        return Poly(self.coef(j) + b.coef(j) for j in range(max(len(self), len(b))))

    __radd__ = __add__

    def __neg__(self):
        return Poly(-c for c in self)

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        b = Poly(other)
        v = [F(0)] * (len(self) + len(b) - 1)
        for i, x in enumerate(self):
            for j, y in enumerate(b):
                v[i + j] += x * y
        return Poly(v)

    __rmul__ = __mul__

    def __pow__(self, n):
        v = Poly(1)
        for _ in range(n):
            v *= self
        return v

    def __call__(self, x):
        v = F(0)
        for c in reversed(self):
            v = v * x + c
        return v

    def diff(self):
        return Poly([i * self[i] for i in range(1, len(self))] or [0])


t = Poly([0, 1])
x = t * (1 - t)
L = 1 + 3*t - F(1, 3)*t**2
A = 2*x - (1-2*t)*L
DL = x*L.diff()
assert A == Poly([-1, 1, F(13, 3), -F(2, 3)])
assert x*(t*L).diff() == t*(1+5*t-7*t**2+t**3)


def formula(kind, a=0, s=0, i=0, j=0, short=False):
    """Return f, Y and the offset u = k - B."""
    b = F('.265') if short and a == 2 and j >= 7 else F('.24636')
    f = F('.38766') - t + b*A
    if kind == 'I':
        return f, b*DL - F('.025'), 0
    if kind in ('II0', 'II1'):
        m = int(kind[-1])
        gamma, b, c = map(F, [('.62503', '.30172', '.28'),
                              ('.81958', '.34709', '.22')][m])
        return gamma*(1-m*x) - (2*t-t**2) + b*A, b*(1-t)*(t*L).diff() - c, 0
    assert kind == 'III'
    c = F('-.020') + F('.205')*a - F('.058')*s
    if (a, s) == (2, -4):
        c = F('.620')
    c += F('.23')*j - F('.31')*i
    return f, c + b*((i - (i+j+a)*t)*L + s*x + DL), a+j


def numerator(f, Y, u, n):
    """Build (n-1)(n-2) B_{K,B}(kf+Y) via falling products, p symbolic."""
    p = t
    k = n*(1-p)+u
    val = Poly(0)
    frac = Poly(1)
    assert len(f) <= 4 and len(Y) <= 4 and n >= 3
    for d in range(4):
        if d:
            frac *= (n*p-(d-1)) * F(1, n-d+1)
        val += frac * (k*f.coef(d) + Y.coef(d))
    return (n-1)*(n-2)*val


table3 = [
    (0,-6,0,0,3880,3879,3878,3877),
    (0,-6,9,0,3941,3918,3897,3877),
    (0,-6,0,9,4327,4167,4018,3877),
    (0, 6,0,0,3841,3853,3865,3877),
    (0, 6,9,0,3899,3891,3884,3877),
    (0, 6,0,9,4296,4145,4006,3877),
    (2,-6,0,0,3972,3940,3908,3877),
    (2,-6,9,0,4044,3984,3928,3877),
    (2,-6,0,9,4442,4237,4050,3877),
    (2, 6,0,0,3934,3915,3898,3877),
    (2, 6,9,0,4004,3958,3915,3877),
    (2, 6,0,9,4415,4216,4040,3877),
    (2,-4,0,0,3965,3936,3906,3877),
    (2,-4,9,0,4037,3980,3926,3877),
    (2,-4,0,9,4437,4234,4048,3877),
]
small = [(k, 0, 0, 0, 0, *v, F('3876.5')) for k, v in
         [('I', (3150,3440,3680)), ('II0', (3200,3515,3750)),
          ('II1', (3330,3570,3760))]]
table = small + [('III', *v) for v in table3]
assert {v[:4] for v in table3} == {(a, s, i, j)
                                   for a, s in [(0, -6), (0, 6), (2, -6),
                                                (2, 6), (2, -4)]
                                   for i, j in [(0, 0), (0, 9), (9, 0)]}


def tangents():
    v_min, gap_min = {}, {}
    for kind, a, s, i, j, *zs in table:
        f, Y, u = formula(kind, a, s, i, j)
        if kind == 'III':
            n0, pmax, bs = 160, F('.55'), (280000,8000,130,1)
        else:
            n0, pmax, bs = 4 if kind == 'I' else 3, F('.5'), [F('.4')]*4
        ps = [numerator(f, Y, u, n0+d) for d in range(5)]
        for d in range(4):
            U = ps[0]
            assert len(U) <= 5
            z, b = F(zs[d], 10000), bs[d]
            assert 0 <= z <= pmax
            V = U.diff().diff()(pmax - t) - b
            assert len(V) <= 3
            c = min(V.coef(h) for h in range(3))
            gap = 2*b*U(z) - U.diff()(z)**2
            assert c >= 0 and gap > 0, (kind, a, s, i, j, d, V, gap)
            v_min[kind] = min(v_min.get(kind, c), c)
            gap_min[kind] = min(gap_min.get(kind, gap), gap)
            ps = [q-p for p,q in zip(ps, ps[1:])]
        assert ps == [Poly(0)]
    print('Tangent checks:', len(table), 'rows,', 4*len(table),
          'discriminants and', 12*len(table), 'coefficient inequalities')
    for key in v_min:
        print(' ', key, 'min V coefficient =', v_min[key],
              'min 2bU-(U\' )^2 =', gap_min[key])


def direct():
    count = defaultdict(int)
    smallest = {}
    worst_ratio = F(0)

    def run(kind, kmin, kmax, a=0, s=0, i=0, j=0, short=False):
        nonlocal worst_ratio
        f, Y, u = formula(kind, a, s, i, j, short)
        key = kind if not short else f'III(a={a}, k<100)'
        n0 = 160 if kind == 'III' else (4 if kind == 'I' else 3)
        LCM = lcm(*(c.denominator for c in (*f, *Y)))
        f0 = [int(f.coef(h)*LCM) for h in range(4)]
        Y0 = [int(Y.coef(h)*LCM) for h in range(4)]
        for k in range(kmin, kmax+1):
            B = k-u
            Ktop = k-i-int(kind.startswith('II'))
            if kind == 'III':
                ratio = F(k-i-1, 2*k-a-i-j-2)
                assert ratio <= F(11, 20)
                worst_ratio = max(worst_ratio, ratio)
            W = [k*c+d for c,d in zip(f0,Y0)]
            for K in range(Ktop + 1):
                n = K+B
                if not short and n >= n0:
                    break
                # Integer evaluation, with an explicit positive denominator.
                if n >= 3:
                    nn = n*(n-1)*(n-2)
                    num = W[0]*nn + W[1]*K*(n-1)*(n-2) + \
                        W[2]*K*(K-1)*(n-2) + W[3]*K*(K-1)*(K-2)
                else:
                    nn = comb(n, K)
                    num = sum(W[d]*comb(n-d, K-d) for d in range(K+1))
                assert num >= 0, (kind, k, K, a, s, i, j, num)
                count[key] += 1
                den = LCM*nn
                if key not in smallest or num*smallest[key][1] < den*smallest[key][0]:
                    smallest[key] = num, den, (k, K, a, s, i, j)

    run('I',1,3)
    run('II0',1,2)
    run('II1',1,2)
    for i in range(10):
        for j in range(10-i):
            for a in range(3):
                for s in (-6,6):
                    run('III',100,170,a,s,i,j)
            run('III',100,170,2,-4,i,j)
            for a in (0,2):
                run('III',60+a,99,a,0,i,j,True)
    print('Direct tests:', sum(count.values()), 'maximum dual ratio =', worst_ratio)
    for key, n in count.items():
        num, den, indices = smallest[key]
        print(' ', key, n, 'min transformed value =', F(num,den),
              'at (k,K,a,s,i,j) =', indices)


def other_inequalities():
    a, rho = F(1,3), F(11,20)
    # L.662, g>=1, D>=max(1,g-1): extreme g=D+1 and D=1.
    D = 1+t
    assert min(2*(1-rho)/rho+(4-a*rho)*(D-1)-a*(D+2)) > 0
    assert 1-a*(2+rho) > 0
    eta = (1-2*a*rho)*(1-rho)/(1+rho)**2
    c = a+(1+a+eta)**2/(4*eta)
    assert c < 5 and 5*rho < 3 and 3-2*rho < 2 and 2*a*rho < 2
    assert 4-a*rho > 1+a
    print('Forest constants: eta =',eta, 'bound in l.748 =',c)
    # L.1395, polynomial identity in w with degree <=3 in K.
    for K in range(4):
        n = 2*K+t
        assert n*(n-1)*(n-2)-3*K*(n-1)*(n-2)+4*K*(K-1)*(n-2)-3*K*(K-1)*(K-2) \
            == K**2*(K-1)+(4*K**2-7*K+2)*t+3*(K-1)*t**2+t**3
    K = 2+t
    assert min(4*K**2-7*K+2) > 0
    # L.1555–1565: clear positive denominators and set r=62+t.
    r = 62+t
    assert min(4*(2*r-5)*(2*r-10)*(r-2)*(r-3)-6*(2*r-3)*r**3) > 0
    assert min((2*r-15)*(r-4)-48*(2*r-4)) > 0
    assert min(3*F('.00009')*r**2-1) > 0
    print('Pivotal numerator and central cost inequalities: passed')


if __name__ == '__main__':
    tangents()
    direct()
    other_inequalities()
