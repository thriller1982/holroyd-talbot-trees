"""Verify exact scalar comparisons for (M1)--(M8), (S1)--(S5).

Run directly with Python 3.10+ without -O. Endpoint reductions are
explained in stars_review.md and inline. No binary floating point.
"""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions (do not use -O).")

rho = F('.38766')
D = F('.17745')
D1 = F('.1989')
lamb = (1-rho)/(1+rho)
half = F(1,2)
T0,T1,T2,T3,T4 = map(F,['.362','.368','.372','.3735','.38'])


def ds(t):
    return 1-(F('1.45')*t+F('.075625'))/F('.7753125')


def L(t):
    return 1+3*t-t*t/3


def X(t):
    return (1-2*t)*L(t)/(t*(1-t))-2


def f(t):
    return t*(1-t)/L(t)


def B(t):
    return t+(1-rho)*ds(t)


def h(t):
    return t-(1+rho)*ds(t)


def g(t):
    return min(F('.005'),lamb*(t-(1+2*rho)*ds(t)))


def gb(b):
    return 3*(1-F(2,3)**b)


def ub(b):
    return sum((1/F('1.401'))**j for j in range(b))


def table():
    # t <= rho - .35/r puts a positive 1/r correction into delta.
    assert F('1.45')*F('.35')/F('.7753125') > F('.48')
    assert ds(rho) > D and ds(T0)<F('.22545') and ds(T2)-F('.48')/62>D1
    # (M2): absorb the finite-r correction. X+2 has negative log derivative:
    # L'/L <=3 < 2/(1-2t), and t(1-t) is increasing.
    assert F(62,60*12)*(1-2*T0)<(1-rho)*L(T0) and 3 < 2/(1-2*T0)
    for t,bound in [(T0,'.441'), (T2,'.269'), (T4,'.131')]:
        assert X(t)<F(bound)
    assert F(2*62,192*(62-3))<F('.012')
    margins = []
    for i,first,second in [(3,rho,rho),(9,'.40',rho),(10,'.40','.40'),
                           (15,'.41','.41'),(18,'.404','.398'),(23,None,'.401')]:
        for j,q in enumerate([first,second],1):
            if q is None: continue
            x = F(q)
            assert L(x)>=2 and x+f(x)>=half
            diff = (124-j)*x+(123-i)*f(x)-F('.012')-(62-j)
            assert diff>0,(i,j,diff)
            margins.append(diff)
    print('M ratio table and M4: minimum substitution margin', str(min(margins)))
    assert (3+gb(6))*D>1
    assert F('2.125')*D + F('1.75')*T0 > 1
    assert (1+1/F('.41')-F('1.5')*F('.41'))*D + F('1.5')*T0 > 1
    assert F('3.6')*D + T0 > 1
    assert (1+1/F('.40')+gb(4))*D>1
    assert (1+1/F('.40')+gb(2))*D1>1
    # (M5).
    assert F('.404')*(1-gb(5)*D)<F('.218')
    assert (1-ub(10)*D)/2<F('.218')
    assert F('.115')*F('.218')*62/(F('1.75')*61*rho*(T0+(half-rho)*D))<F('.10')
    # Terminal support estimates (M6). At w=.35 both L(w)>=2
    # and f'(w)<0. The comparison for larger w follows by monotonicity.
    low = F('.35')
    err = F('.05')*F('.441')+F('.43')/62
    assert rho-err >= low and L(low)>2
    assert 1-2*low-F(8,3)*low**2 < 0 and f(rho)>F('.112')
    assert F('2.441')*62/(192*59)<F('.02')
    assert 1-2*F('.43')-F('.02') > 0 and F('.112') > 2*F('.05')
    assert h(T0)>F('.049') and ds(T0)*err<F('.0066')
    assert F('.049')/2>F('1.5')*(F('.0066')+F('.005'))


def terminal():
    # Direct product formula and binomial coefficients (not the recurrence).
    for k,c,threshold,t in [(6,F('.0415'),F('.0411'),T0),
                            (5,F('.06'),F('.059'),T1)]:
        assert F('.2')**2 < c
        maximum = F(0)
        loc = None
        for m in range(200,500):
            a,b = F(m,1000),F(m+1,1000)
            prod = 1
            den = 1
            for j in range(k):
                factor = a - j*(1-a)**2/(62-j)
                assert factor>0
                prod *= factor
                den += (1-b)*comb(k,j+1)*prod
            ratio = b*b/den
            if ratio>maximum: maximum,loc = ratio,m
        assert maximum<threshold<c
        print('M6: k =', k, 'max ratio',str(maximum),'at m =',loc)
        assert lamb*(h(t)-c)>F('.003')
    # For 1<=k_v<k minimize e/rho+k_v*lamb*(.049-e)_+
    # at either e=0 or e=.049.
    assert lamb*F('.049')>F('.003') and F('.049')/rho > 5*F('.003')
    # First-range clipping.
    assert B(T0)<F('.50005') and B(T0)>B(T2)
    assert T0/(1+rho)>B(T0)/2
    assert T0-F('.50005')/2>F('.1119')
    assert F('.404')*F('.398')*(1-5*D1/3)<F('.1119')
    assert (1-gb(7)*D1)/4 < F('.1119')
    assert rho**2*(1-D1)<F('.121')
    assert (T0-F('.121')-rho*F('.50005')/2)/(1-rho)>F('.235')
    assert 2*rho*F('.235')>F('.182')
    assert rho**2*(1-D1-2*F('.182')/3)<F('.1119')
    assert rho**2*(1-F('1.5')*F('.182'))<F('.1119')
    # First-range budget: two concave pieces.
    const = (1-T2-F('.10')-F('.96')*(1-rho)+F('.86')*D1*(1-F('.441'))
             -5*(F('.0066')+F('.003')))
    assert const > -F('.013')
    vals = [2*B(t)-1+F('.01989')*x*(1-x)+F('.006')*max(0,1-k*x)
            for t,k in [(T1,6),(T2,5)] for x in [F(0),F(1,k),F('.441')]]
    assert min(vals) > F('.00037') and 62*min(vals)+const>0
    print('M first range: min coefficient',str(min(vals)),'constant',str(const))


def second_range():
    assert g(T2)>F('.00219')
    assert (1+3*rho)*D + 2*F('.00219')/lamb > rho
    # (M7): monotonicity in delta, then endpoints in t.
    for a,b in [(F('.388')**2,1),(F('.404')*F('.398'),F(5,3))]:
        assert a*b <= (1-rho)/2
        for t in (T2,rho):
            assert a*(1-b*ds(t))<=t-B(t)/2
    for a,b in [(F('.404')*F('.398'),ub(4)),(F(1,4),ub(10))]:
        assert a*b <= 1+rho
        for t in (T2,T3):
            assert a*(1-b*ds(t))<=h(t)-(t-(1+2*rho)*ds(t))
        for t in (T3,rho):
            assert a*(1-b*ds(t))<=h(t)-F('.005')/lamb
    assert (1-rho)/rho>=3*lamb
    assert lamb*h(T2)/2>=F('.005')
    # (M8) and the last budget comparison: four endpoint values.
    vals, final = [], []
    for lo,hi,x in [(T2,T4,F('.269')),(T4,rho,F('.131'))]:
        assert 2*(1-x)-F(17,62)>0 and 124*(1-x)-17>0
        for t in (lo,hi):
            c = 2*B(t)-1+2*(1-x)*g(t)
            vals.append(c)
            final.append(62*c-17*g(t)+1-t-F('.10')-F('.96')*(1-rho)
                         +(2*(1-x)-F(17,62))*F('.43')*(ds(t)-F('.48')/62))
    assert min(vals)>F('.00039') and min(final)>F('.028')
    print('M second range: min coefficient',str(min(vals)),'min difference',str(min(final)))


def single():
    def q(t):
        return 1-(half-t)/(1-rho)
    # W_{i,j}: check small j and induction polynomial from j=4.
    for j in range(1,4):
        for i in range(j):
            w = F(sum(comb(i+j-2*z,i-z) for z in range(i+1)),comb(i+j,i))
            assert w<=min(F('1.4'),F(4,3)+F('.35')/j)
    j = 4
    assert 23*j*j-86*j+42>=0 and 46*j>86
    assert 1+F('1.4')*j/(2*(2*j-1))<=F('1.4')
    # Extra endpoint. After m=5 reciprocal binomial bound decreases.
    assert F(1,comb(8,3))<F('.05')
    m = 4
    for K,answer in [(3,F('1.4')),(4,F(10,7))]:
        num = sum(comb(K+m-1-2*i,K-1-i) for i in range(m-1))
        num += comb(K+m-2*(m-1),K-(m-1))
        assert F(num,comb(K+m-1,K-1))==answer
    # S3.
    corners = [(F('.6996875')-F('.34')*w)*(q(a)+F('.53')*w)-F('1.45')*a
               for a in (F('.32'),rho) for w in (0,F(1,5))]
    assert min(corners)>0
    assert (F('.6996875')-F('.34')/5)/(1+F('.32')+F(1,27))>F('1.45')*F('.32')
    print('S3: min corner margin',str(min(corners)))
    # S4, L and g. Count monomials by each bit 1 in the cut:
    # contribution t^(number of previous 0 + 1)*(1-t)^(number of previous 1).
    def poly(bits):
        return sorted((bits[:n].count('0')+1,bits[:n].count('1'))
                      for n,b in enumerate(bits) if b=='1')
    assert poly(format(165,'08b'))==[(1,0),(2,1),(4,2),(5,3)]
    assert poly(format(91,'08b'))==[(2,0),(3,1),(3,2),(4,3),(4,4)]
    # P>=binomial; the binomial grows by factor >2 whereas r+1<=2r.
    assert comb(123,61)>6200
    assert 1-gb(2)*D<F('.705') and 1-gb(5)*D<F('.54')
    c = (1+F(1,119))/4
    assert 62*((1+c)*(1+c*c/2)-F('1.2890625')) <= F('.18')
    assert rho*F('.18')<F('.115')*F('1.2890625')
    caps = [F('.82')*rho*F('1.2890625')]+[
        F(y)*F(yl)*(F('1.2890625')+F('.18')/62) for y,yl in [('.705','.40'),('.54','.50')]]
    assert max(caps)<F('.41')
    print('Vertex degree: max C1(s0) upper bound',str(max(caps)))
    assert F(59,2*117)<F('.253')
    assert F(4*59,27*57)<F('.154')
    assert 1+F('.253')+F('.154')*(1+F('.253')+F('.154')) < F('1.47')
    assert F(4*62,27*61)<F('.151')
    # S5: first-row multiplier below 1 and both corner tests.
    assert F(4,3)>2*F('1.47')*rho
    margins = []
    for a in [T0,rho]:
        for w in [F(0),F(1,62)]:
            Q = q(a)+F('.53')*w
            base = F('1.47')*a + F('.01')*w
            m = F(4,3)*rho-F('1.47')*rho**2+(F('.35')*rho+F('1.47')*F('.151'))*w
            c = F(4,3)**2/(4*F('1.47'))+(F('.175')+F('1.47')*F('.151'))*w
            assert 0 < m < 1
            margins += [Q*(1-m)-base,Q-base-F('.705')*c]
    assert min(margins)>0
    print('S5: min corner margin',str(min(margins)))


if __name__ == '__main__':
    table()
    terminal()
    second_range()
    single()
    print('All matching and vertex tests passed.')
