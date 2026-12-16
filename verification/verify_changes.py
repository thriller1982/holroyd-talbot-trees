"""Sections 8.1--8.3.  With no arguments replay a certificate using only Python ints.
The distributed checker reads the archived witnesses without modifying them.
The list of rows, not their order in a simplex tableau, defines the certificate.
Each file line is [system, J4 row, dyadic path, nonzero (row,weight) pairs].
Row numbers start at zero.  Divide weights by their sum.
"""
import sys, json
from pathlib import Path
from fractions import Fraction as F
from functools import cache

if not __debug__:
    raise RuntimeError("Enable assertions (do not use -O).")

BASE = Path(__file__).resolve().parent
CERT = BASE / "changes_witnesses.jsonl"
S = 10**6 * 30617  # includes the denominator arising from .61234
J4 = [(430,440,655,840), (440,450,665,850), (450,460,680,870),
      (460,470,690,880), (470,480,705,890), (480,489,720,910)]
LIMITS = [[1109], [143,141,147,125,139,243], [757,835,603,639,769,721]]
NVAR = {2:4, 5:2, 7:4}
NCUT = {2:3, 5:2, 7:4}
SIZE = 4096

def moment_columns():
    # Multiply out D*m_h and D*d as bivariate polynomials (y,z).
    # m0 serves as a per-column denominator. No approximate conversion.
    for b in range(3):
        coeff = []
        for h in range(16):
            poly = {(0,0):1}
            for v in range(15):
                out = {}
                for i in [0,1]:
                    for j in [0,1]:
                        if v==14:
                            c = (6+b+i)*j if h==15 else 366
                        else:
                            c = (61*(b+i) if v<h and h<15 else 366) - 6*v*j
                        for (a,e), value in poly.items():
                            key = (a+i,e+j)
                            out[key] = out.get(key,0) + c*value
                poly = out
            coeff.append(poly)
        for y in range(16):
            for z in range(16):
                row = tuple(p[y,z] for p in coeff)
                assert row[0]>0
                yield row

COLS = list(moment_columns())
assert len(COLS)==768

@cache
def prefix(k):
    # Expand L_(k/4096), success before failure.
    assert 0<=k<=SIZE
    if k==0 or k==SIZE: return (int(k>0),)
    if 2*k<=SIZE: return (0,)+prefix(2*k)
    A = prefix(2*k-SIZE)
    B = list(A)+[0]
    B[1] += 1
    for i,c in enumerate(A): B[i+1] -= c
    return tuple(B)

class Expr(tuple):
    def __add__(self, x):
        return Expr(map(int.__add__,self,x))
    def __sub__(self, x):
        return Expr(map(int.__sub__,self,x))
    def __neg__(self):
        return Expr(-x for x in self)

def make_system(kind, index):
    n = NVAR[kind]
    groups = range(1 if kind==5 else 2)
    width = n+16*len(groups)
    def var(i):
        return Expr(S if j==i else 0 for j in range(width))
    def moment(p, number, group=None):
        c = F(number)*S
        assert c.denominator==1
        x = [0]*width
        for j in groups:
            if j==group or group is None: x[n+16*j+p]=int(c)
        return Expr(x)
    def const(x): return moment(0,x)
    def a(x): return moment(1,x)
    eps = const(F(2,10**6))
    Y = moment(0,1,1)
    B0 = const(1-F(1,2)/F('.61234')) + a(1/F('.61234')) + moment(15,'.52')
    common = [const('.362')-a(1),a(1)+moment(15,'.34')-const('.38766'),
              moment(2,1)-a('.38766')]
    if kind!=5: common.append(Y-const('.82'))
    @cache
    def bracket(weights,k):
        # A weight is the coefficients in degrees -1,0,1,2 for each j.
        x = [0]*width
        for j in groups:
            for power,c in enumerate(weights[j],-1):
                if not c: continue
                for i,b in enumerate(prefix(k)):
                    if not b: continue
                    p = power+i
                    if p==-1:
                        assert k==SIZE and c*b==1 and all(w[0]==1 for w in weights)
                        p,b = 0,5
                    assert 0<=p<=14
                    x[n+16*j+p] += S*c*b
        return Expr(x)
    def wt(fn):
        return tuple(tuple(fn(j)) for j in groups)
    T = wt(lambda j:(0,0,1))
    if kind==2:
        y,u,w,z = map(var,range(4))
        D = y+u+w+z
        f0 = wt(lambda j:(0,0,j))
        f1 = wt(lambda j:(0,j,-j))
        f2 = wt(lambda j:(0,1-j))
        f3 = wt(lambda j:(1,-1-j,j))
        def build(box):
            (cl,c),(sl,s),(hl,h) = box
            h=min(c,h)
            cap = bracket(f3,SIZE-cl)
            K=const('.489')
            return common + [
                y+u+w-const('.43'), K-D, y+z-const('.41'),
                K-y-bracket(f1,c)-bracket(f2,c)-eps, y-bracket(f0,c),
                u-bracket(f1,s), w-bracket(f2,s), z-bracket(f1,SIZE-sl),
                u+z-bracket(f1,h)-bracket(f1,SIZE-hl)-eps,
                K-y-w-bracket(f1,h)-eps, B0-D-cap-eps, Y-D-cap-eps]
        return build
    l,h,g0,g1 = (F(x,1000) for x in J4[index])
    if kind==5:
        x,y = map(var,range(2))
        D = x+y
        q = wt(lambda j:(0,1,-1))
        q2_t = wt(lambda j:(1,-2,1))
        def build(box):
            (sl,s),(pl,p) = box
            return common + [const(l)-D, D-const(h), a(g0)-x, x-a(g1),
                   x-bracket(T,s), y-bracket(q,p),
                   B0-D-bracket(q2_t,SIZE-sl)-bracket(q,SIZE-pl)]
        return build
    x,y,z,w = map(var,range(4))
    D = x+y+z+w
    f = [wt(lambda j:(0,0,0,j)), wt(lambda j:(0,0,j,-j)),
         wt(lambda j:(0,0,1,-j)), wt(lambda j:(0,1,-1-j,j))]
    # q*f_(5-i)/t, derived by shifting and subtracting coefficients.
    rev = [tuple(w[1:]+(0,) for w in weight) for weight in reversed(f)]
    rev = [tuple(tuple(c-d for c,d in zip(w,(0,)+w)) for w in weight) for weight in rev]
    def build(box):
        b1,b2,b3,b4 = [bracket(weight,SIZE-lo) for weight,(lo,up) in zip(rev,box)]
        cap = D+eps+b1+b2
        return common + [const(l)-D, D-const(h), x+z-a(g0), a(g1)-x-y-z,
            x-bracket(f[0],box[0][1])-eps, y-bracket(f[1],box[1][1]),
            z-bracket(f[2],box[2][1]), w-bracket(f[3],box[3][1]),
            a(g1)-bracket(T,box[0][1])-eps, x+y-const('.41'),
            B0-cap-b3-b4, Y-cap-b3-b4, B0-cap-const('.41')+x+y]
    return build

def valid(rows,n,mu):
    # Impose sum b = 1. Take p to be the negative part of the ordinary
    # columns. Check the resulting lower bound >= 10^-7 in every column.
    if not mu or not all(type(w)==int and w>0 and 0<=i<len(rows) for i,w in mu):
        return False
    W=sum(w for _,w in mu)
    vec=[sum(w*rows[i][j] for i,w in mu) for j in range(len(rows[0]))]
    penalty=sum(max(-x,0) for x in vec[:n])
    for base in range(n,len(vec),16):
        v=vec[base:base+16]
        v[0] -= penalty
        nz=[(i,w) for i,w in enumerate(v) if w]
        for col in COLS:
            if 10**7*sum(w*col[i] for i,w in nz)<S*W*col[0]: return False
    return True

def run(kind, index, limit, reader):
    build = make_system(kind,index)
    n,c = NVAR[kind], NCUT[kind]
    nodes=pruned=skips=deep=0
    def visit(box,path):
        nonlocal nodes,pruned,skips,deep
        nodes += 1
        deep=max(deep,len(path))
        if kind==2 and box[2][0]>box[0][1]:
            skips+=1
            return
        rows=build(box)
        mu=reader.get((kind,index+1,path))
        if mu:
            assert valid(rows,n,mu), (kind,index,path)
            pruned+=1
            return
        assert len(path)<12*c,(kind,index,path,box)
        k=len(path)%c
        a,b=box[k]
        assert a<b and (b-a)%2==0
        mid=(a+b)//2
        for i,interval in enumerate([(a,mid),(mid,b)]):
            sub=box.copy()
            sub[k]=interval
            visit(sub,path+str(i))
    visit([(0,SIZE)]*c,'')
    print(f'J{kind} row {index+1}: boxes={nodes} (bound {limit}), '
          f'certificates={pruned}, order skips={skips}, depth={deep}',flush=True)
    assert nodes<=limit
    return nodes,pruned,skips

if __name__=='__main__':
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python -B verify_changes.py")
    reader = {}
    for k, r, path, mu in map(json.loads, CERT.read_text(encoding="utf-8").splitlines()):
        key = k, r, path
        assert key not in reader, ("duplicate witness", key)
        reader[key] = mu
    assert len(reader) == 3111, ("unexpected witness count", len(reader))
    out=[]
    for kind,limits in zip([2,5,7],LIMITS):
        for i,limit in enumerate(limits):
            out.append(run(kind,i,limit,reader))
    assert len(reader)==sum(t[1] for t in out)
    print('PASS. Total boxes, certificates, order skips:',*[sum(t) for t in zip(*out)])
