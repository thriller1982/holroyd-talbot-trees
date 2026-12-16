"""Section 7.1. Exact DP for the 8 remaining bits and exact polytope clipping.
Bit 1 in the two-bit prefix denotes membership, in the local convention
of the paper. We traverse the success subtree before the failure subtree.
"""
from fractions import Fraction as F
from itertools import combinations, accumulate
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Enable assertions (do not use -O).")

def dp(a, prefix):
    def rec(i,j,mass):
        if i+j==10:
            yield mass
            return
        cap=F('.38766') + F(max(0,-20+205*a+230*j-310*i),1000*(60+a))
        assert 0<cap<1
        yield from rec(i+1,j,mass*cap)
        yield from rec(i,j+1,mass*(1-cap))
    out=list(accumulate(rec(prefix.count('1'),prefix.count('0'),1),initial=0))
    assert len(out)==257 and out[-1]==1
    return out

def vertices():
    # b>=C>=.18, j>=b, j<=.388(1-b-C).
    k=F('.388')
    a=F('.18')
    e=k*(1-a)/(1+k)
    f=k/(1+2*k)
    V=[(a,a,a),(a,a,k*(1-2*a)),(e,a,e),(f,f,f)]
    for b,C,j in V:
        slacks=(C-a,b-C,j-b,k*(1-b-C)-j)
        assert min(slacks)==0 and sum(x>0 for x in slacks)==1
    return V

eps=F('.000002')
def values(point,u,v):
    b,C,j=point
    A=F('.5')-F('.61234')*C
    lo=F('.76')*j-F('.147')*(1-b-C)
    hi=F('.388')*j
    delta=F('.253')*(j+b-C)-F('.612')*lo
    D0=F('.853')-F('1.24')*A-j+F('1.612')*lo
    D1=A+(j-lo)*u+delta
    D2=j*(1+u+F('.388')+F('.388')**2*(1-u))
    F1=1+delta+F('.612')*lo*u-D0*v
    F2=1-F('.362')-j+2*hi+F('.41')-D0*v
    F3=A+j+delta+(F('.24')*A+F('.147'))*(1-v)-lo
    F3+=(F('.24')*hi+F('.147')*j)*v+(j-F('1.612')*lo)*u
    F4=F('.41')+hi+(F('.24')*A+F('.147')-F('.612')*lo)*(1-v)
    return [D1+eps,D2+eps,F1+C+eps-1,F2+C+eps-1,F3+C,F4+C]

def clipped(V,h):
    for i,c in enumerate(h):
        if c>=0: yield V[i],str(i+1)
    for i,j in combinations(range(4),2):
        if h[i]*h[j]<0:
            t=F(h[i],h[i]-h[j])
            assert 0<t<1
            yield tuple((1-t)*x+t*y for x,y in zip(V[i],V[j])),f'{i+1}-{j+1}'

if __name__=='__main__':
    store=defaultdict(list)
    V=vertices()
    B,C,D,E=dp(0,'01'),dp(2,'10'),dp(0,'00'),dp(2,'11')
    for z in range(1,257):
        u,v=B[z],1-C[257-z]
        for i in [0,1]:
            h=[values(p,u,v)[i+2] if z>2 else 1 for p in V]
            for p,name in clipped(V,h):
                row=values(p,u,v)
                assert z<=2 or row[i+2]>=0
                for d in [0,1]:
                    store[f'F{i+1}/D{d+1}'].append((row[d],z,name))
        u,v=D[z],1-E[257-z]
        for vertex,p in enumerate(V,1):
            row=values(p,u,v)
            for i in [4,5]:
                store[f'F{i-1}+C'].append((row[i],z,str(vertex)))
    for key,bound in zip(['F1/D1','F1/D2','F2/D1','F2/D2','F3+C','F4+C'],
                         ['.486','.486','.470','.465','.975','.905']):
        best,z,name=max(store[key])
        assert best<F(bound)
        if key.endswith('+C'): assert F(bound)+eps<1
        num=best*10**10
        upper=(num.numerator+num.denominator-1)//num.denominator
        print(f'{key}: max <= 0.{upper:010d} < 0{bound}, z={z}, '
              f'vertex/edge={name}, tests={len(store[key])}')
    print('PASS')
