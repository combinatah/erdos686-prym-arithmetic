"""Exact checks of directional contact inequalities; synthetic data, no ratio-four solutions."""
from random import Random
from fractions import Fraction
from collections import Counter
from math import prod, comb
import sympy as S
rng=Random(686); counts=Counter(); U,V,w=S.symbols('U V w')

def mult(P,u,v):
    terms=[(i,j,int(c)) for (i,j),c in P.terms()]
    for h in range(P.total_degree()+1):
        for a in range(h+1):
            b=h-a
            if sum(c*comb(i,a)*comb(j,b)*u**(i-a)*v**(j-b) for i,j,c in terms if i>=a and j>=b):return h
    raise AssertionError("zero polynomial")

def layers(P,k,a,weights):
    deg=P.total_degree(); r=P.degree(V); R=P; bs={}
    for u in range(1-k,k):
        line=S.Poly(U-u,U,V); b=0
        while R.rem(line).is_zero:
            R=R.exquo(line); b+=1
        bs[u]=min(a,b)
    assert R.degree(V)==r and sum(bs.values())<=deg-r
    Q={u:sum(weights[i,j] for i in range(k) for j in range(k) if j-i==u) for u in bs}
    T=sum(max(weights[i,j] for i in range(k) for j in range(k) if j-i==u) for u in bs)
    arr=sorted(Q.values(),reverse=True); x=min(Fraction(deg-r,a),len(arr)); j=int(x)
    G=sum(arr[:j])+(x-j)*arr[j] if j<len(arr) else sum(arr)
    assert sum(bs[u]*Q[u] for u in bs)<=a*G
    return R,bs,Q,T,G

# Plane multiplicities: polynomial factors intentionally have nonuniform incidence.
for _ in range(40):
    k=rng.randint(2,6); a=rng.randint(1,3)
    expr=prod((U-u)**rng.randrange(3) for u in rng.sample(range(1-k,k),rng.randint(0,3)))
    expr*=prod((V+j)**rng.randint(1,3) for j in rng.sample(range(k),rng.randint(1,min(3,k))))
    if rng.randrange(2):expr*=U+2*V+rng.randrange(k)
    P=S.Poly(expr,U,V); weights={(i,j):(rng.randrange(1,20) if mult(P,j-i,-j)>=a else 0) for i in range(k) for j in range(k)}
    R,bs,Q,T,G=layers(P,k,a,weights); r=P.degree(V)
    assert r*T>=a*(sum(weights.values())-G)
    for u in bs:
        assert sum(max(0,a-bs[u]) for (i,j),wt in weights.items() if j-i==u and wt)<=r
        counts['plane_fiber_checks']+=1
    counts['plane_polynomials']+=1

# Curve-contact example: use C^a plus products of lines. Adding C^a does
# not change the required directional derivative contacts through t<a.
for k in (3,4,5):
    F=lambda z:prod(z+i for i in range(k))
    C=S.Poly(F(U+V)-4*F(V),U,V)
    for a in (1,2,3):
        t=a-1
        u0=rng.randrange(1-k,k); j0=rng.randrange(k)
        P=S.Poly((U-u0)**a*(V+j0)**a,U,V)+C**a
        # At these cells both summands vanish to ambient multiplicity a;
        # ordinary directional derivatives therefore have the stated curve contacts.
        weights={(i,j):rng.randrange(1,20) if j-i==u0 or j==j0 else 0 for i in range(k) for j in range(k)}
        R,bs,Q,T,G=layers(P,k,a,weights); r=P.degree(V)
        bad=0
        for i,j in weights:
            if not weights[i,j]:continue
            assert mult(P,j-i,-j)>=a
            tang=C.diff(V).eval({U:j-i,V:-j})==0
            if tang:bad+=weights[i,j]
            else:
                for h in range(max(0,min(t+1,a-bs[j-i]))):
                    assert S.Poly(S.diff(R.as_expr(),V,h),U,V).eval({U:j-i,V:-j})==0
                    counts['directional_derivative_checks']+=1
        assert r*T>=(t+1)*(sum(weights.values())-G-bad)
        counts['curve_polynomials']+=1

# Exact maximum number of cells covered by u difference or reflected lines.
for k in range(2,100):
    lengths=sorted([k-abs(u) for u in range(1-k,k)],reverse=True)
    for j in range(2*k):
        assert sum(lengths[:j])==k*j-j*j//4
        counts['top_diagonal_counts']+=1
    for _ in range(3 if k<=20 else 0):
        fam=[(1,0),(0,1),(1,-1),(1,1)]
        sets=[]
        for a,b in fam:
            offs=sorted({a*i+b*j for i in range(k) for j in range(k)})
            sets.append(set(rng.sample(offs,rng.randrange(min(k,len(offs))+1))))
        hit=sum(any(a*i+b*j in T for (a,b),T in zip(fam,sets)) for i in range(k) for j in range(k))
        u,v=len(sets[2]),len(sets[3]); budget=sum(map(len,sets))
        assert hit<=k*budget-u*u//4-v*v//4
        counts['mixed_line_union_checks']+=1
print(dict(counts))
