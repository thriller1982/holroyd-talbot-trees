"""Reproduce the star lower bound (C1), TeX 2171--2755.

Arithmetic in the test uses integers and fractions.Fraction only.
Run with Python 3.10+ without -O. No manuscript or data files required.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions (do not use -O).")

rho = F('.38766')
half = F(1, 2)
grid = 1 << 24
survive = [F(2, 3)**u for u in range(15)]
hit = [3*(1-q) for q in survive]


def down(a):
    return F((a*grid)//1, grid)


def up(a):
    return -down(-a)


@lru_cache(maxsize=None)
def limit(k, M, D, tail=False):
    """Top endpoint of 24 bisections, by integer comparisons on a fixed grid."""
    assert 0 <= D <= 2*M
    test = 160 if tail else k
    index = 158 if tail else k
    # y = p/q. Write denominator of f as d/(q^2 * h).
    h = max(1, 12*(index-1))
    q = 2*grid
    lo, hi = 0, grid
    while hi - lo > 1:
        p = (lo + hi)//2
        correction = max(0, 4*(index-1)*p*p - q*q)
        d = (q + 3*p)*q*h - correction
        assert d > 0
        if (M*p-test*q)*d + D*p*(q-p)*h*q > 0:
            hi = p
        else:
            lo = p
    return F(hi, q)


def check_roots():
    # f_k <= .115: positive quadratic with negative discriminant.
    c = F('.115')
    assert (1-3*c)**2 < 4*c*(1-c/3)
    assert 9 - 10*half - 15*half**2 > 0
    finf = rho*(1-rho)/(1+3*rho-rho**2/3)
    assert rho + finf > half and 1-rho > F(6,48)
    # E[2] <= R, r=3, k=1.
    x = rho - F('.44')/3
    assert 4*x + 3*x*(1-x)/(1+3*x) > 1

    # Recover the polynomial at lines 2456--2464 by interpolation at r=4,...,9.
    # After clearing denominators the degree is <=5, since r*R is linear.
    def poly(r):
        x = rho - F('.44')/r
        den = 1 + 3*x - x*x/3 + F(1,12*(r-3))
        return 12*(r-3)*r**3*(( (2*r-2)*x - (r-2) )*den+(2*r-3)*x*(1-x))
    diff = [poly(r) for r in range(4, 10)]
    coeff = [F(0)]*6
    basis = [F(1)]
    for j in range(6):
        for i, b in enumerate(basis):
            coeff[i] += b*diff[0]
        diff = [b-a for a,b in zip(diff,diff[1:])]
        basis = [(a-j*b)/(j+1) for a,b in zip([F(0)]+basis,basis+[F(0)])]
    assert all(v > F(t) for v,t in zip(coeff, ['285','449','189','27','.85','.0004']))
    assert sum(c*6**j for j,c in enumerate(coeff)) == poly(10)
    print("C1: coefficients of cleared E[2] test =", *(str(x) for x in coeff))

    # Analytic tail in (C12). The two comparisons are affine in r.
    assert rho-F('.44')/160 >= F('.38491')
    assert (half-rho)/(1-rho)-F('.53')/160 > F('.1795')
    for x, i in [(F('.392'),4), (F('.40'),14)]:
        f = x*(1-x)/(1+3*x)
        assert x+f > half and 319*x + (319-i)*f > 159
    for x, b in [(F('.392'),2), (F('.40'),3), (half,8)]:
        assert x*(1-hit[b]*F('.1795')) < F('.276')
    assert c*160*F('.276')/(F('1.75')*159*F('.38491')) < F('.0475')


def verify():
    stats = Counter()
    updates = Counter()
    minima = {}
    def record(label, x, witness):
        assert x > 0, (label, witness, x)
        if label not in minima or minima[label][0] > x:
            minima[label] = x, witness
        stats[label] += 1
    for n in range(3, 161):
        all_large = n == 160
        h = half if all_large else F(n-1,2*n-1)
        a = half if all_large else F(n-2,2*n-2)
        v = (1, 1-a, F(1,4) if all_large else (1-a)*F(n-1,2*n-3))
        def table(j):
            return [limit(n-j,2*n-j,max(2*n-1-i,0),all_large)
                    for i in range(max(40,2*n))]
        H, E = table(1), table(2)
        rmin = rho-F('.44')/n
        rmax = rho if all_large else rmin
        tmax = rho if all_large else min(rho,limit(n-1,2*n-1,2*n))
        # W_i is affine in d for fixed i. Precompute coefficients.
        slopes = [ (n*(E[i]/rmin-1)*H[i]/(i-2),hit[min(14,(i+1)//2)])
                   for i in range(3,2*n)]
        for jj in range(290,388):
            t, top = F(jj,1000), F(jj+1,1000)
            if t > tmax:
                stats['tmax skip'] += 1
                continue
            d = (half-top)/(1-rho)-F('.53')/n
            dplus = (half-t)/(1-rho)-(0 if all_large else F('.53')/n)
            assert 0 < d <= dplus < 1
            mlo = (t + (1-rmax)*d)/2
            mhi = (top + (1-rmin)*dplus)/2
            if top < d/(1-d)-F(1,4*(n-1)):
                stats['C8 skip'] += 1
                continue
            pair = n,jj
            record('C9',(1+1/h)*d + sum(v)*(t-a*d)-1,pair)
            for k, first in [(3,0),(2,1),(1,3)]:
                for b in range(first,15):
                    h1,e1 = (h,a) if b == 14 else (H[k*b],E[k*b])
                    result = ((1+1/h1)*d + sum(v[:k-1])*max(d,t-e1*d)
                              + v[k-1]*hit[b]*d)
                    record('C10',result-1,(n,jj,k,b))
            if d*(1+H[2]) > H[2]:
                stats['support skip'] += 1
                continue
            if all_large:
                W = F('.0475')
            else:
                W = max(F(0),max(c*(1-g*d) for c,g in slopes))
                stats['W_i'] += len(slopes)
            rhs = 1 - top + F('.88')*(half-top)/(1-rho)-F('1.06')*(1-rmin)
            record('C13',rhs-W/(t+(half-rmax)*d),pair)
            mult = 1 if d*(2+1/H[0]) > 1 else 2
            cls = [(H[mult*b], E[mult*b]) for b in range(14)]+[(h,a)]
            cores = [(hh,ee,max(F(1),ee/rmin)) for hh,ee in cls]
            support = (H[2],min(E[2],rmax),F(1))
            forced = d >= mhi
            for j,(hj,ej,tauj) in enumerate(cores+[support]):
                is_s = j == 15
                U = hj/(1+hj) if is_s else hj*(1-hit[j]*d)
                def lower(u):
                    return down((t-ej*u-rmax*mhi)/(1-rmax))
                L = max(F(0),lower(U))
                step = 0
                while True:
                    if L >= mhi or U*tauj < mlo:
                        stats['contradiction by bounds'] += 1
                        break
                    assert step < 12, (n,jj,j,step,U,L)
                    allowed = [z for b,z in enumerate(cores)
                               if is_s or z[0]*z[2]*(1-hit[b]*d-survive[b]*mlo/tauj) >= L]
                    if not allowed and not is_s and (j == 0 or forced):
                        stats['no candidate'] += 1
                        break
                    X = L/max([F(1)]+[tau for _,_,tau in allowed])
                    if is_s:
                        V = hj*(1-X)/(1+hj)
                    else:
                        C = max([support[1] if j else 0]+[e for _,e,_ in allowed])
                        G = hit[j]*d
                        if forced or not j:
                            G += survive[j]*X
                        G = max(G,(2-C)*X)
                        if j:
                            G = max(G,d+2*X/3)
                        V = hj*(1-G)
                    U = min(U,up(V))
                    L = max(L,lower(U))
                    step += 1
                updates[step] += 1
    print('C1: counts', dict(stats))
    print('C1: centers by number of updates', dict(sorted(updates.items())))
    count = sum(j*n for j,n in updates.items())
    print('C1: total updates', count)
    print('C1: exact minimum margins')
    for label,(margin,case) in minima.items():
        print(' ',label,str(margin),'at',case)
    assert stats['C9'] == 7011
    assert sum(updates.values()) == 112176
    assert count == 17632 and max(updates) <= 4
    print('C1: all tests passed.')


if __name__ == '__main__':
    check_roots()
    verify()
