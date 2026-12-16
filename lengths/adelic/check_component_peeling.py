"""Exact finite-field tests of the component-peeling and regular-mask criterion.
Python 3.10+ and networkx. No global positive solutions are used.
"""
from itertools import combinations
from math import prod, gcd
from random import Random
from functools import lru_cache
import networkx as nx
from sympy import primerange, Poly, symbols
import warnings
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings('ignore', category=SymPyDeprecationWarning)

rng = Random(686)

def mul(a,b,L,p):
    c=[0]*L
    for i,x in enumerate(a[:L]):
        for j,y in enumerate(b[:L-i]): c[i+j]=(c[i+j]+x*y)%p
    return tuple(c)

def shift(a,c,p):
    return ((a[0]+c)%p,*a[1:])

def fseries(k,x,L,p):
    r=(1,)+(0,)*(L-1)
    for i in range(k):r=mul(r,shift(x,i,p),L,p)
    return r

@lru_cache(None)
def branch(k,i,j,L,p):
    assert L>=2
    x=[-i%p]+[0]*(L-1);y=(-j%p,1)+(0,)*(L-2)
    fy=fseries(k,y,L,p); inv=pow(prod(h-i for h in range(k) if h!=i)%p,-1,p)
    for h in range(1,L):x[h]=((4*fy[h]-fseries(k,x,L,p)[h])*inv)%p
    assert fseries(k,x,L,p)==tuple(4*v%p for v in fy)
    return tuple(x),y

def coeffs(I):
    a=[1]
    for i in I:
        b=[0]*(len(a)+1)
        for h,c in enumerate(a): b[h]+=c;b[h+1]+=i*c
        a=b
    return a

def diff_gcd(graph,k,r):
    rows=[coeffs([i for i in range(k) if (i,j) in graph]) for j in range(k)]
    assert all(len(a)==r+1 for a in rows)
    g=0
    for h in range(1,r+1):
        seq=[a[h] for a in rows]
        for _ in range(h+1):seq=[y-x for x,y in zip(seq,seq[1:])]
        for v in seq:g=gcd(g,abs(v))
    return g

def factors(k,p):
    # A monic factor is determined by its roots at Y=0. Lift each subset
    # of these simple roots as formal series through degree k. If the
    # coefficient of X^(r-h) has Y-degree <=h and the complementary
    # subset also does, both are exact factors: their product has total
    # degree <=k and agrees with the target modulo Y^(k+1).
    L=k+1; zero=(0,)*L; one=(1,)+(0,)*(L-1)
    roots=[branch(k,i,0,L,p)[0] for i in range(k)]
    @lru_cache(None)
    def subset_poly(mask):
        if not mask:return (one,)
        b=mask & -mask;i=b.bit_length()-1
        old=subset_poly(mask^b); out=[zero]*(len(old)+1)
        for h,c in enumerate(old):
            out[h]=tuple((x+y)%p for x,y in zip(out[h],c))
            v=mul(c,roots[i],L,p)
            out[h+1]=tuple((x-y)%p for x,y in zip(out[h+1],v))
        return tuple(out)
    def is_poly(mask):
        a=subset_poly(mask)
        return all(not any(c[h+1:]) for h,c in enumerate(a))
    full=(1<<k)-1; remaining=full; masks=[]
    for r in range(1,k//2+1):
        for I in combinations(range(k),r):
            mask=sum(1<<i for i in I)
            if remaining & mask != mask:continue
            if is_poly(mask) and is_poly(full^mask):
                masks.append(mask);remaining^=mask
    if remaining:masks.append(remaining)
    assert sum(m.bit_count() for m in masks)==k
    cells={(i,j) for i in range(k) for j in range(k)}
    out=[]
    for mask in masks:
        a=subset_poly(mask);r=mask.bit_count();assert is_poly(mask)
        graph=set()
        for i,j in cells:
            val=sum(sum(c[h2]*pow(-j,h2,p) for h2 in range(h+1))*pow(-i,r-h,p) for h,c in enumerate(a))%p
            if not val:graph.add((i,j))
        assert len(graph)==k*r
        assert all(sum((i,j) in graph for i in range(k))==r for j in range(k))
        assert all(sum((i,j) in graph for j in range(k))==r for i in range(k))
        out.append((r,graph))
    assert set().union(*(g for r,g in out))==cells
    assert sum(len(g) for r,g in out)==k*k
    return out

def rank(rows,p,ncols):
    A=[list(x) for x in rows];r=0
    for j in range(ncols):
        pivot=next((i for i in range(r,len(A)) if A[i][j]%p),None)
        if pivot is None:continue
        A[r],A[pivot]=A[pivot],A[r]
        inv=pow(A[r][j]%p,-1,p);A[r]=[(x*inv)%p for x in A[r]]
        for i in range(r+1,len(A)):
            c=A[i][j]%p
            if c:A[i]=[(x-c*y)%p for x,y in zip(A[i],A[r])]
        r+=1
        if r==len(A):break
    return r

def hdim(b,e):
    return sum(max(0,e-i+1) for i in range(b))

def rho(k,S,b):
    # integral max-cost b-factor on the complete bipartite grid.
    G=nx.DiGraph();src='s';sink='t'
    G.add_node(src,demand=-k*b);G.add_node(sink,demand=k*b)
    for i in range(k):
        G.add_edge(src,('x',i),capacity=b,weight=0)
        G.add_edge(('y',i),sink,capacity=b,weight=0)
        for j in range(k):G.add_edge(('x',i),('y',j),capacity=1,weight=-(int((i,j) in S)))
    return -nx.min_cost_flow_cost(G)

def possible_degrees(k,p):
    T=symbols('T')
    D=[0]
    for f,m in Poly(T**k-4,T,modulus=p).factor_list()[1]:
        assert m==1
        D+= [d+f.degree() for d in list(D)]
    return set(D)

counts={s:0 for s in ['curve_factorizations','reducible_curves','proper_component_unions','line_checks','rank_tests','surjective_forcing_tests','peeling_strict','cutoff_tests','mask_prime_cutoff_tests','rank_deficient_tests','flow_tests','constructed_kernel_tests']}
# First test all primes in a moderate range; choose all reducible and a
# deterministic subset of irreducible curves for more expensive rank tests.
curves=[]
for k in range(3,8):
    for p in primerange(k+1,42):
        C=factors(k,p);counts['curve_factorizations']+=1
        assert all(r!=1 or (k,p)==(3,5) for r,g in C);counts['line_checks']+=1
        if p==k+1 and p>3:assert len(C)==1
        if len(C)>1:
            counts['reducible_curves']+=1
            for bits in range(1,(1<<len(C))-1):
                b=sum(r for j,(r,g) in enumerate(C) if bits>>j&1)
                S=set().union(*(g for j,(r,g) in enumerate(C) if bits>>j&1))
                if b>k-b:b=k-b;S={(i,j) for i in range(k) for j in range(k)}-S
                g=diff_gcd(S,k,b)
                if k>=4:assert g and g%p==0 and g<=(2*(k-1))**b
                counts['proper_component_unions']+=1
            curves.append((k,p,C))
        elif p in (next(primerange(k+1,42)),19,31):curves.append((k,p,C))

for k,p,C in curves:
    cells={(i,j) for i in range(k) for j in range(k)}
    degrees=possible_degrees(k,p)
    assert all(r in degrees for r,g in C)
    for L in (2,3,4):
        # Use e values on both sides of the forcing range as well as masks
        # made from actual components (negative controls).
        mono=sorted(((r,s) for r in range(k) for s in range(k*L)),key=lambda z:(sum(z),z))
        rows={}
        for z in cells:
            x,y=branch(k,*z,L,p);one=(1,)+(0,)*(L-1)
            xp=[one];yp=[one]
            for _ in range(k-1):xp.append(mul(xp[-1],x,L,p))
            for _ in range(k*L-1):yp.append(mul(yp[-1],y,L,p))
            rows[z]=list(zip(*(mul(xp[r],yp[s],L,p) for r,s in mono)))
        masks=[set(rng.sample(sorted(cells),rng.randrange(0,k*k+1))) for _ in range(4)]
        if len(C)>1:masks+=[g for r,g in C]
        for idx,S in enumerate(masks):
            e=(2*k-1 if L>=3 and idx%2==0 else rng.randrange(k,(L+1)*k-1))
            e=min(e,L*k-1);O=cells-S
            n=sum(sum(m)<=e for m in mono)
            nullity=n-rank([row[:n] for z in O for row in rows[z]],p,n)
            left=list(C);remaining=e;old=sum(r for r,g in C if L*len(g & O)<=e*r)
            while True:
                hit=next(((r,g) for r,g in left if L*len(g&O)>r*remaining),None)
                if hit is None:break
                left.remove(hit);remaining-=hit[0]
            b=sum(r for r,g in left)
            assert remaining==e-k+b
            assert nullity<=hdim(b,remaining)
            if b<old:counts['peeling_strict']+=1
            if not b:assert nullity==0
            if nullity:counts['rank_deficient_tests']+=1
            if len(C)>1 and idx>=4 and e>=k-sum(r for r,g in C if g==S) and L*len(O)>0:
                # Product of all other components is a nonzero kernel witness
                # when S contains precisely the surviving component.
                assert nullity>0;counts['constructed_kernel_tests']+=1
            if k>=4:
                eligible=[]
                for b0 in sorted(degrees-{0,1,k-1}):
                    if b0>k or e<k-b0:continue
                    rr=rho(k,S,b0);counts['flow_tests']+=1
                    if L*(k*b0-rr)<=b0*(e-k+b0):eligible.append(b0)
                if not eligible:assert nullity==0
                else:assert nullity<=max(hdim(b0,e-k+b0) for b0 in eligible)
                if L*len(O)>k*e:
                    counts['cutoff_tests']+=1
                    assert k not in eligible
                    rmax=max((min(b0,k-b0) for b0 in eligible),default=0)
                    if p>max(5,(2*(k-1))**rmax):assert nullity==0;counts['mask_prime_cutoff_tests']+=1
                if L>=3 and e==2*k-1 and nullity==0:counts['surjective_forcing_tests']+=1
            counts['rank_tests']+=1
for key,v in counts.items():print(key,v)
print('reducible examples:',[(k,p,[r for r,g in C]) for k,p,C in curves if len(C)>1])
