"""Section 4.1 exact certificates, TeX 1836--2168.

Coefficient lists ascend by degree. Work with integers after homogenizing
each affine-in-r coefficient. No dependency other than the Python stdlib.
"""
from fractions import Fraction as F
from math import comb, lcm, prod

if not __debug__:
    raise RuntimeError("Enable assertions (do not use -O).")

def add(*arrays):
    p = [0]*max(map(len,arrays))
    for arr in arrays:
        for i,c in enumerate(arr):
            p[i] += c
    return p


def scale(s,p):
    return [s*c for c in p]


def mul(p,q):
    r = [0]*(len(p)+len(q)-1)
    for i,c in enumerate(p):
        for j,d in enumerate(q):
            r[i+j] += c*d
    return r


def power(p,n):
    x = [1]
    for _ in range(n):
        x = mul(x,p)
    return x


def numerator(p,K,B):
    return sum(c*comb(K+B-j,K-j) for j,c in enumerate(p) if j<=K)


def fall(a,m):
    return prod(a-i for i in range(m))


rho = F('.38766')
x = [0,1,-1]
L = [1,3,F(-1,3)]
A = add(scale(2,x),mul([-1,2],L))
rows = [tuple(map(F,row)) for row in [
    ('1.45','.075625','.3003125'),
    ('1.76','.0929','.1475'),
    ('1.86','.0883','.1011'),
    ('1.88','.0886','.0916'),
    ('1.88','.0911','.0911')]]


def test_list():
    b = F('.24636')
    mean = add([rho,-1], scale(b,A))
    for nu,c in [(0,F('.35')),(4,F('.115'))]:
        residual = add([-c],scale(b,add([1,5,-7,1],scale(-nu,x))))
        yield 'nu='+str(nu), 1, mean, residual, 0, (28 if nu else 5), False
    for d,(s,i0,i1) in enumerate(rows,1):
        if d == 1: continue
        fd = mul([0,2,-1],add(*(power(x,i) for i in range(d))))
        for j,intercept in enumerate([i0,i1]):
            g = add(fd,scale(1 if j or d == 5 else 0,power(x,d)))
            yield (f'd={d},j={j}', j, add([intercept,s],scale(-1,g)),
                   [F('.35')], F('.14'), 5, d==5)


def homogeneous(n,i,j,f,c):
    # Homogeneous integer numerator at u=U/V. This performs the
    # subinterval substitution BEFORE taking the forward differences.
    m = len(f)-1
    U,V = [i,i+1],[128,128]
    shift = scale(n,U)
    rn = add(scale(n+1-j,V),scale(-1,shift))
    current = [1]
    p = []
    for k in range(m+1):
        factor = add(scale(f[k],rn),scale(c[k],V))
        value = mul(mul(current,factor),power(V,m-k))
        p = add(p,scale(fall(n-k,m-k),value))
        current = mul(current,add(shift,scale(-k,V)))
    assert len(p)==m+2
    return p


def check_polynomials():
    total_small = total_large = 0
    for label,j,f,c,bonus,start,skipdiag in test_list():
        m = len(f)-1
        c += [0]*(m+1-len(c))
        den = lcm(*(v.denominator for v in f+c))
        lf,lc = ([int(z*den) for z in poly] for poly in (f,c))
        count = nonnegative = zeros = 0
        for i in range(64):
            values = [homogeneous(n,i,j,lf,lc) for n in range(32,32+m+2)]
            for s in range(m+2):
                assert min(values[0]) >= 0, (label,i,s,values[0])
                nonnegative += len(values[0])
                zeros += values[0].count(0)
                values = [[b-a for a,b in zip(row,nxt)]
                          for row,nxt in zip(values,values[1:])]
        least = None
        for r in range(start,33):
            B = r-1+j
            poly = add(scale(r,f),c,[bonus if r<9 else 0])
            for K in range(r):
                if K+B >= 32 or (skipdiag and K==B): continue
                v = F(numerator(poly,K,B),comb(K+B,K))
                assert v >= 0, (label,r,K,v)
                count += 1
                if least is None or v<least[0]: least = (v,r,K)
        total_small += count
        total_large += nonnegative
        print(label,'signed coefficients',nonnegative,'zeros',zeros,
              'finite cases',count,'least transform',str(least[0]),'at',least[1:])
    print('Total coefficients:',total_large,'finite cases:',total_small)


def check_scalars():
    # d=1: tangents and r=5,6,7. Error estimates are decreasing
    # after multiplication by r, so check the threshold.
    slope = rows[0][0]
    for j in [0,1]:
        c = rows[0][1+j]
        assert c == (2+j-slope)**2/(4*(1+j))
        for r in range(5,8):
            for K in range(r):
                poly = [c+F('.34')/r, slope-2-j, 1+j]
                assert numerator(poly,K,r-1+j) >= 0
        assert F(4*8*(1+j),27*(8-2+j)) <= F('.34')
        assert F(4*30*(1+j),27*(30-2+j)) <= F(['.16','.308'][j])
    # e_m recurrence. If e_{m-1}<=.6/m then need
    # 1.6(m+1)<=1.2(2m-1), valid from m=4 on.
    e = F(-1)
    for m in range(1,4):
        e = (1+m*e)/(2*(2*m-1))
        assert e == [None,0,F(1,6),F('.15')][m]
        if m>=2: assert e<= F('.6')/(m+1)
    assert F('1.6')*5 <= F('1.2')*7
    for r,c in [(5,F('.49')),(9,F('.35'))]:
        assert F('.6') <= F('.0311')*r+c
    def q(a):
        return 1-(F('.5')-a)/(1-rho)
    assert rho-F('.35')/8 < F('.362')
    for d,(l,i,j) in enumerate(rows,1):
        beta = 1-j+i
        s = l-beta/(1-rho)
        c = F('.34') if d == 1 else F('.35')
        top = F('.34') if d == 1 else F('.49')
        a = F('.362') if d==1 else F('.372')
        delta = l*rho+i-beta*q(rho)
        assert i<=j and s>0 and delta>0 and F('.53')*beta>top
        assert l*a+i-beta*q(a)<0 and F('.35')*l>c
        rank = (F('.53')*beta-c+F('.35')*s)/delta
        assert rank > [29,70,79,80,79][d-1]
        cap = (l*rho+i)/beta
        assert cap < F('.823' if d==1 else '.82')
        print('row',d,'rank >',str(rank),'Q <',str(cap))
    l,i,j = rows[0]
    assert 1/(1-rho)>l
    assert (q(F('.362')) - l*F('.362') - i)/(j-i) > F('.774')
    assert 6*F('.177') > 1 and 1-F('.774') < F('1.5')*F('.177')
    l = F('1.26')
    C = F('.1369')
    Cp = (3-l)*rho-2*rho*rho
    cp = F('.308')-F('.115')*(3-4*rho-l)
    B = 1-Cp+C
    assert 3-4*rho>l>B/(1-rho) and B>(cp-F('.16'))/30
    assert Cp>C and F('.35')*l>cp>F('.16')
    assert (l*rho+C)/B < F('.82')
    d0 = l*rho+C-B*q(rho)
    d1 = F('.35')*l-F('.16')+B*(F('.53')-F('.35')/(1-rho))-(cp-F('.16'))*q(rho)
    d2 = (cp-F('.16'))*(F('.53')-F('.35')/(1-rho))
    assert d0<F('.002388') and d1>F('.1462') and d2<0
    assert F('.1462')/F('.002388')>61
    print('Final d=1 expression d0-d1/r+d2/r^2:',*(str(a) for a in (d0,d1,d2)))


if __name__ == '__main__':
    check_polynomials()
    check_scalars()
    print('All truncated-series tests passed.')
