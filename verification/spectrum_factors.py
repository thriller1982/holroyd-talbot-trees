"""Reproduce the spectral factor tests (TeX 5567-5646), using integers only
or fractions built from integers.  Also check scalar margins in G5, G9, G11.
Run with Python 3.10+ without optimization.
"""
from fractions import Fraction as Q
from math import comb, factorial


def small():
    # D_i = C(k,i)^2/C(s,i)^2, E_i/D_i = (k+1)s/((k+1-i)(s-i)).
    # The common denominator for 1-c*i* is M = m*2*s^3*(s-1).
    combinations = [[comb(n, i)**2 for i in range(n+1)] for n in range(400)]
    count = 0
    ties = 0
    for s in range(61, 400):
        cd = 2*s**3*(s-1)
        ds = combinations[s]
        for k in range(1, s):
            m = s+k
            cn = cd-k**2*(2*k*(s-1)-(s-1)-k)
            M = m*cd
            offset = s*(k+1)
            scale = M*M
            numerator = 4*k*k*s**6+17*k**8
            left_a = s**8*4*scale
            left_b = s**8*17*offset
            right = numerator*scale
            dk = combinations[k]
            for i in range(1, k+1):
                U = (k+1-i)*(s-i)
                diff = M-cn*i*(m+1-i)
                lhs = dk[i]*(left_a*U+left_b*diff*diff)
                rhs = ds[i]*right*U
                assert lhs <= rhs, (s, k, i)
                ties += (lhs == rhs)
                count += 1
    print("G3: all s=61..399 passed", count, "individual comparisons,", ties, "ties")


def grid():
    count = 0
    smallest = (Q(100),)
    for j in range(9500):
        p, q = Q(j, 10000), Q(j+1, 10000)
        top = 1-p**3+q*q*(1+q)/798
        upper = (q+Q(1, 400))*Q(400, 399)
        for i in range(2, 33):
            E = upper**i*q**(i-2)
            gap = 1+Q(17, 4)*p**6-(q**(2*i-2)+Q(17, 4)*E*max(0, top*i-1)**2)
            assert gap > 0, (j, i)
            smallest = min(smallest, (gap, j, i))
            count += 1
    gap, j, i = smallest
    print("G3: u<=.95 grid passed", count, "minimum gap >=",
          (gap*10**10)//1, "* 1e-10 at j, i =", j, i)


def scalar():
    lam = Q(17, 4)
    def f(u):
        return u*u+lam*u**8

    def ex(x):
        return sum(x**i/factorial(i) for i in range(9))

    def L(d):
        return Q("1.526")*d+Q(".519")

    assert 1/(1-Q(".95")**3) < Q("7.1")
    assert Q(".95")*(Q(".95")+Q(1, 400))*Q(400, 399) < Q(".953")**2
    assert Q(".953")*(1+1/(32-Q("7.1"))) < 1
    assert max(Q(".36")+lam, 1+Q(".36")*lam) < f(Q(60, 61))
    # m>1.95s, s>=400, k>.95s.
    factor = 1+Q(1, 780)
    assert Q(3, 2)*factor <= Q("1.526")
    assert (1/Q(".95")+Q(400, 399))*factor/4 <= Q(".519")
    assert 1/ex(2/L(2)) < Q(".572")
    max_value = (Q(0), 0)
    for d in range(2, 100):
        a = L(d)
        t = ((a-1)*(d-1)/(a*(d+1)))**(d-1)*4*(a-1)**2/(d+1)**2
        assert t < Q(".72"), d
        max_value = max(max_value, (t, d))
    assert 4*Q("1.526")**2 / ex(99/L(100)+Q(198, 101)) < Q(".70")
    assert Q(".572")+lam*Q(".72") < f(Q(".95"))
    print("G3: d'=2..99 passed, 98 cases, maximal at", max_value[1],
          "value <=", -((-max_value[0]*10**10)//1), "* 1e-10")
    a = Q(".362")
    assert 1-2*a < Q("2.45")*a*(1-a)/(1+3*a-a*a/3+Q(1, 720))
    assert Q(63, 62)**20 < 2
    assert Q(63, 62)/(Q(".38766")+Q(1, 62)) > Q("2.4")
    assert (Q(".27279")+Q("1.25916")*(Q(".38766")-a)
            + Q(".10063")*(1/a-Q("2.4")) + Q(".75637")/62
            < (1+lam)*(1-Q(".38766")))
    print("G3/G5/G9/G11 auxiliary bounds passed")
    assert Q(59, 60)*Q(58, 60)*Q(".6")**3 > Q(".2")
    assert Q(4, 27)/(1-Q(2, 62)) < Q(".154")
    assert Q(".774")+Q(".646")*a > Q(".98")
    q = Q(".253")
    assert Q(53, 210) < q
    assert sum(q**i for i in range(1, 11))+q**10/2 < Q(".344")
    print("I2 and the first-contraction end rank auxiliary bounds passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    scalar()
    small()
    grid()
