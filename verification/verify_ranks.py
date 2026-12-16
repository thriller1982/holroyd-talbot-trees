"""Sections 5--6 and a few scalar bounds used later. Exact rational arithmetic.
Printed decimal approximations of strict bounds are rounded down."""
from fractions import Fraction as F
from math import comb
from itertools import combinations

if not __debug__:
    raise RuntimeError("Enable assertions (do not use -O).")

def lower(x, places=8):
    a,b=divmod(int(x*10**places),10**places)
    return f'{a}.{b:0{places}}'

R=F('.38766')
def q0(a):
    return 1-(F('.5')-a)/F('.61234')

def p_bound(r):
    w=[1,2*r,comb(2*r+1,2)-4*r+1,comb(2*r+2,3)-2*r*(4*r-1)+4*r-2]
    for j in range(4,r):
        w.append(F(max(0,2*r-5*(j-1)),j)*w[-1])
    assert (2*r-4)*comb(2*r-2,r-2)>=comb(2*r-1,r-1)
    assert (4*r-4)*(2*r-F(1,2))>=w[2]
    assert (4*r-4)*(2*r*r-4*r+F(7,3))>=w[3]
    return F(sum(v*comb(2*r-1-j,r-1-j) for j,v in enumerate(w)))

def transforms(r,d,j):
    # f_d=(t+t*q)*sum(x^p). Use prefix counts directly, independent
    # of expansion in powers of t. No negative failure count contributes.
    b=r-1+j
    for k in range(r):
        def prefix(i,h):
            if i>k: return 0
            assert h<=b
            return comb(k+b-i-h,k-i)
        total=sum(prefix(p+1,p)+prefix(p+1,p+1) for p in range(d))
        if j: total+=prefix(d,d)
        yield F(total,comb(k+b,k)), F(k,k+b)

def small():
    # d=n-16. Check the claimed polynomial signs by forward differences.
    # Positive differences at d=0 suffice for the integer range.
    def r4(n):
        return 76*(comb(n-1,3)-(n-1)*(n-3)+n-2) - 274*(comb(n,2)-(n-1)-2*n+3)
    v=list(map(r4,range(16,20)))
    while v:
        assert v[0]>=0
        v=[b-a for a,b in zip(v,v[1:])]
    assert p_bound(4)==274 and F('.45')*274>comb(10,3) and 114<F('.45')*274
    tests=0
    z=F('.45')
    mins={}
    for r in range(4,22):
        P=p_bound(r)
        eta=F(r-2,4*r-4)
        e=comb(2*r-2,r-2)+1
        E,Ep=(2,17) if r==4 else (comb(2*r-4,r-4)+comb(2*r-6,r-5)+2,
                                   comb(2*r-2,r-2)+comb(2*r-6,r-5)+2)
        assert e<=Ep
        assert (F('.70')-z)*P>Ep
        if r>=5:
            assert z*P>comb(2*r+3,r-1)
            assert 1+max(comb(2*r-4,r-4),comb(2*r-5,r-4))<=E
        I=2 if r==4 else 3
        assert comb(2*r-2-I,r-1-I)+1<=e
        A=F(76,274) if r==4 else R-F('.35')/r
        L=min(A,F('.29'))
        low=lambda u: 1/(1+u+F(4,27*(r-1)))
        assert low(A)>F('.70')
        # (F,high,low) minimised over d and applicable intervals after
        # maximising over all manuscript slopes in each case.
        goals={'F':2*e,'high':E,'low':Ep}
        best={name:None for name in goals}
        for d in range(1,r+1):
            data=[list(transforms(r,d,j)) for j in [0,1]]
            maxima={}
            for idx in range(251):
                slope=F(idx,100)
                c0,c1=(max(v-slope*u for v,u in arr) for arr in data)
                D=max(0,c1-c0)
                lines=[('high',1-D,c0,P*eta),('low',1,c0+z*D,P)]
                if d==r: lines.append(('F',1,c1,P))
                for name,B,C,scale in lines:
                    if B<=0: continue
                    for part,points in [('lower',[(L,low(L))]),
                            ('upper',[(u,q0(u)+F('.53')/r) for u in (L,A)] if A>=F('.29') else [])]:
                        if points:
                            score=scale*min(B*Q-slope*u-C for u,Q in points)
                            key=(name,part)
                            if key not in maxima or score>maxima[key]: maxima[key]=score
            assert len(maxima)==(2+(d==r))*(1+(A>=F('.29')))
            for (name,part),val in maxima.items():
                tests+=1
                assert val>goals[name], (r,d,name,part,val)
                if best[name] is None or val<best[name]: best[name]=val
                mins[name]=min(mins.get(name,(10**10,)),(val/goals[name],r,d,part))
        if r==4:
            assert all(best[name]>F(v) for name,v in zip(goals,('33.99','2.20','29.35')))
            print('r=4 minima (F, high, low for d>=1):',*[lower(x) for x in best.values()])
    print('Slopes 0:0.01:2.50, interval comparisons:',tests,'plus 18 d=0 cases.')
    for name in mins:
        ratio,r,d,part=mins[name]
        print(f'{name} minimum score / target >= {lower(ratio)}, at {r=}, {d=}, {part}')

def activation():
    # Lines 4252--4298. Model the activation G(C) from lines 1733--1744
    # directly on the six positions of the positive sections for r=4.
    def G(C):
        end=6
        while end in C:
            end-=1
        assert end>=1
        return 1-sum(F(1,2**i) for i in C if i<end)
    for k,target in [(2,1),(3,F(1,2))]:
        sets=[C for C in combinations(range(1,7),k) if {5,6}<=set(C)]
        assert len(sets)==comb(4,k-2) and min(map(G,sets))==target
    # At (k,b)=(3,3), the prefix 100 for terms of orders 0,1
    # contributes C(6-j-3, 3-j-2) in the mixture.
    assert [comb(3-j,1-j) for j in (0,1)]==[3,1]
    assert 3+4>1+comb(4,1)
    print('r=4 endpoint activations and prefix gain passed.')

def large():
    rows=[tuple(map(F,line.split())) for line in [
        '1.45 .075625 .3003125 .34','1.76 .0929 .1475 .35',
        '1.86 .0883 .1011 .35','1.88 .0886 .0916 .35','1.88 .0911 .0911 .35']]
    for r,eps,bounds in [(22,F('.0012'),[28,69,79,80,78]),(29,F('.00005'),[29,70,79,80,79])]:
        R2=F(16*r*r*comb(2*r-2,r-1),(r-2)*comb(3*r+2,r-1))
        assert R2<eps
        # 3 factors in numerator, compare denominator growth to 5.
        v=[(3*k+3)*(3*k+4)*(3*k+5)-5*k*(2*k+4)*(2*k+5) for k in range(22,26)]
        while v:
            assert v[0]>0
            v=[b-a for a,b in zip(v,v[1:])]
        assert 4*F(23,22)**2<5
        rb=[]
        for i,(lam,c0,c1,c) in enumerate(rows):
            beta=1-c1+c0
            U=F('.362' if i==0 else '.372')
            assert c1>=c0 and beta>0
            assert beta/(1+F('.32')+F(1,27))>lam*F('.32')+c0+(c+eps)/r
            s=lam-beta/F('.61234')
            delta=lam*R+c0-beta*q0(R)
            const=F('.53')*beta-c-eps
            assert min(s,delta,const)>0 and lam*U+c0<beta*q0(U)
            limit=(const+F('.35')*s)/delta
            rb.append(lower(limit,5))
            assert limit>bounds[i]
            assert F('.35')*lam>c+eps
            assert (lam*R+c0)/beta<F('.823' if i==0 else '.82')
            if r==29: assert (c+eps)/beta<F('.44')
            for x in [F('.362'),R]:
                assert (lam*x+c0)/beta<=(F('1.45')*x+F('.075625'))/F('.7753125')
        print(f'R2 at r={r}: [{lower(R2,10)}, {eps}), R4 lower bounds:',*rb)
    assert q0(F('.362'))>F('.774')
    assert (q0(F('.362'))-F('1.45')*F('.362')-F('.075625'))/F('.2246875')>F('.774')
    C=F('.1369')
    Cp=F('1.74')*R-2*R*R
    cp=F('.308')-F('.115')*(F('1.74')-4*R)
    B=1-Cp+C
    assert Cp>C and F('.35')*F('1.26')>cp+F('.00005') and cp>F('.16')
    assert F('1.26')>B/F('.61234') and B-(cp-F('.16'))/30>0
    assert (F('1.26')*R+C)/B<F('.82')
    delta=F('.53')-F('.35')/F('.61234')
    num=F('.35')*F('1.26')-F('.16005')+B*delta-(cp-F('.16'))*q0(R)
    assert F('1.26')*R+C-B*q0(R)<F('.002388')
    assert num>F('.14615') and (cp-F('.16'))*delta<0
    assert F('.14615')/F('.002388')>61
    assert 2*F('.4')+2*F('.4')*F('.6')/(1+3*F('.4'))>1
    print('R1: link and rank threshold >61 passed.')

def extra():
    # Moment slack, initial second contraction, geometric bound, J8.
    assert F(4,27*59)<min(F('.147')-F('.38')**2,F('.003'))
    assert F(1,3*62**3)<F('.000002')
    assert F(59,60)*F(58,60)*F('.6')**3>F('.2')
    assert F(4,27)/(1-F(2,60))<F('.154')
    assert F('.774')+F('.646')*F('.362')>F('.98')
    assert F(53,2*105)<F('.253')
    b=F('.253')
    assert sum(b**i for i in range(1,11))+b**10/2<F('.344')
    assert F('.34')*62<=F('.35')*61 and F('.52')*62<=F('.53')*61
    print('P1, I2, paired prefix tail and J8 scalar tests passed.')

if __name__=='__main__':
    large()
    extra()
    activation()
    small()
    print('PASS')
