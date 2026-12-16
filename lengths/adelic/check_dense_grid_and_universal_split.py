"""Exact finite-field factor enumeration and square congruence tests.
No global ratio-four solutions assumed; tests do not replace the proofs.
Python 3.10+, standard library only.
"""
from itertools import combinations
from math import prod, gcd
from random import Random
from collections import Counter
rng=Random(686)
counts=Counter()

def mul(a,b,L,p):
    c=[0]*L
    for i,x in enumerate(a[:L]):
        if x:
            for j,y in enumerate(b[:L-i]): c[i+j]=(c[i+j]+x*y)%p
    return tuple(c)

def shift(a,c,p):return ((a[0]+c)%p,*a[1:])
def series(roots,x,L,p):
    r=(1,)+(0,)*(L-1)
    for i in roots:r=mul(r,shift(x,-i,p),L,p)
    return r

def components(I,J,p,c):
    k=len(I);L=k+1;zero=(0,)*L;one=(1,)+(0,)*(L-1)
    y=(J[0],1)+(0,)*(L-2);gy=series(J,y,L,p)
    roots=[]
    for i in I:
        x=[i]+[0]*(L-1);inv=pow(prod(i-h for h in I if h!=i)%p,-1,p)
        for j in range(1,L):x[j]=((c*gy[j]-series(I,x,L,p)[j])*inv)%p
        assert series(I,x,L,p)==tuple(c*a%p for a in gy)
        roots.append(tuple(x))
    def poly(ids):
        out=[one]
        for i in ids:
            ans=[zero]*(len(out)+1)
            for h,a in enumerate(out):
                ans[h]=tuple((x+y)%p for x,y in zip(ans[h],a))
                v=mul(a,roots[i],L,p)
                ans[h+1]=tuple((x-y)%p for x,y in zip(ans[h+1],v))
            out=ans
        return out
    def proper(A): return all(not any(a[h+1:]) for h,a in enumerate(A))
    rem=set(range(k));out=[]
    for r in range(1,k//2+1):
        for ids in combinations(range(k),r):
            if not set(ids)<=rem: continue
            # Necessary first-trace test, avoiding most full expansions.
            if any(sum(roots[i][j] for i in ids)%p for j in range(2,L)):continue
            a=poly(ids)
            if proper(a) and proper(poly(set(range(k))-set(ids))):
                out.append(a);rem.difference_update(ids)
    if rem:out.append(poly(sorted(rem)))
    assert all(proper(a) for a in out) and sum(len(a)-1 for a in out)==k
    return out

def check(I,J,p,c):
    I,J=sorted(I),sorted(J);k=len(I);h=p-k;g=gcd(k,p-1)
    fs=components(I,J,p,c);rs=[len(a)-1 for a in fs]
    # Actual linear factors from affine maps of the two root sets.
    lines=[(a,b) for a in range(1,p) if pow(a,k,p)==c for b in range(p)
           if {(a*y+b)%p for y in J}==set(I)]
    assert rs.count(1)==len(lines)
    counts['factorizations']+=1
    counts['reducible_controls']+=len(fs)>1
    if 2<=h and k>=2*h:
        large=[r for r in rs if r>k-h]
        assert len(large)==1 and k-large[0]<=g
        counts['giant_component']+=1
        for f in fs:
            r=len(f)-1
            if r>k-h:continue
            top=[a[j]%p for j,a in enumerate(f)]
            slopes=[a for a in range(1,p) if sum(v*pow(a,r-j,p) for j,v in enumerate(top))%p==0]
            assert len(slopes)==r and all(pow(a,k,p)==c for a in slopes)
            counts['rational_slope_factors']+=1
            if r>1: assert h*r>=p+1
        if g*h<p+1:
            assert sorted(rs)==sorted([1]*len(lines)+[k-len(lines)])
            counts['dense_classification']+=1
        if not any(pow(a,k,p)==c for a in range(1,p)):
            assert rs==[k]
            counts['no_rational_slope']+=1
        if I==J and c!=1:
            assert len(lines)<=1
            if lines:
                assert lines[0][0]==c and pow(c,h,p)==1
                counts['same_set_line']+=1
            if g*h<p+1 and pow(c,h,p)!=1:
                assert rs==[k]
                counts['same_set_irreducible']+=1
    if h==1:
        assert rs==([1]*k if c==1 else [k])
        counts['one_omission']+=1

# Exhaust all pairs of omitted singleton or doubleton sets in F_7
# for selected multipliers; add same-set and distinct-set controls.
for h in (1,2):
    p=7; subsets=[set(range(p))-set(z) for z in combinations(range(p),h)]
    for I in subsets:
        for J in subsets:
            for c in (1,2,4):check(I,J,p,c)
# Random dense masks, including different root sets and all multipliers.
for p in (11,13,17):
    for h in (2,3,4):
        if p-h<2*h:continue
        for t in range(6 if p<17 else 3):
            I=set(range(p))-set(rng.sample(range(p),h));J=I if t%2==0 else set(range(p))-set(rng.sample(range(p),h))
            for c in (1,4,rng.randrange(1,p)):check(I,J,p,c)
# Construct line controls for c=4 or another nonidentity slope by taking
# the omitted set to be a full orbit of an affine map with fixed point 0.
for p in (7,11,13,17):
    for c in range(2,p):
        orbit={1};v=c
        while v!=1:orbit.add(v);v=v*c%p
        h=len(orbit)
        if 2<=h and p-h>=2*h:
            I=set(range(p))-orbit;check(I,I,p,c)
print('finite-field checks:',dict(counts),flush=True)

# Exact coefficient proof checks for all k=8r up to 512.
def sym_coeff(k):
    a=[1]
    for i in range(k//2):
        v=i*(k-1-i);b=[0]*(len(a)+1)
        for j,c in enumerate(a):b[j]+=c;b[j+1]+=v*c
        a=b
    return a # descending coefficients of Phi(U)
for k in range(8,513,8):
    r=k//8;eps=r%2;Q=sym_coeff(k)
    assert Q[0]==1
    for j,v in enumerate(Q[1:],1):
        assert (v-(4*eps if j in (1,2) else 0))%8==0
        counts['mod8_coefficients']+=1
    counts['mod8_lengths']+=1
    # Square root at the boundary: for units U, the unit 1+Q(1/U)
    # is congruent to an odd square modulo 8. Check exact residue lifts.
    for u in (1,3,5,7,11,13,17,31):
        m=1<<18;V=pow(u,-1,m);v=sum(a*pow(V,j,m) for j,a in enumerate(Q))%m
        a=1+2*eps*V
        assert (v-a*a)%8==0
        # Starting with an odd root modulo 8, lift square root by one bit.
        x=a%8
        for n in range(3,18):
            if (x*x-v)% (1<<(n+1)):x+=1<<(n-1)
            assert (x*x-v)%(1<<(n+1))==0
        counts['boundary_unit_sqrt']+=1
print('all counts:',dict(counts),flush=True)

# General finite fields: coefficients represented by base-p digits.
# The defining monic irreducibles are T^2+1 over F_3,
# T^4+T+1 over F_2, and T^2+2 over F_5.
def extension_check(p,mod,I,J,c):
    m=len(mod);q=p**m;k=len(I);h=q-k;g=gcd(k,q-1);L=k+1
    def digits(x):return [(x//p**i)%p for i in range(m)]
    def enc(v):return sum((a%p)*p**i for i,a in enumerate(v))
    digs=list(map(digits,range(q)))
    A=[[enc([x+y for x,y in zip(a,b)]) for b in digs] for a in digs]
    def mm(a,b):
        z=[0]*(2*m-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):z[i+j]+=x*y
        for i in range(2*m-2,m-1,-1):
            for j,v in enumerate(mod):z[i-m+j]-=z[i]*v
        return enc(z[:m])
    M=[[mm(a,b) for b in digs] for a in digs]
    neg=[next(y for y in range(q) if A[x][y]==0) for x in range(q)]
    inv=[0]+[next(y for y in range(1,q) if M[x][y]==1) for x in range(1,q)]
    def fpow(x,n):
        a=1
        for _ in range(n):a=M[a][x]
        return a
    def sm(it):
        a=0
        for v in it:a=A[a][v]
        return a
    def fm(a,b):
        z=[0]*L
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b[:L-i]):z[i+j]=A[z[i+j]][M[x][y]]
        return tuple(z)
    zero=(0,)*L;one=(1,)+(0,)*(L-1)
    def fs(roots,x):
        z=one
        for i in roots:z=fm(z,(A[x[0]][neg[i]],*x[1:]))
        return z
    I,J=sorted(I),sorted(J);y=(J[0],1)+(0,)*(L-2);gy=fs(J,y);roots=[]
    for i in I:
        x=[i]+[0]*(L-1);d=1
        for j in I:
            if j!=i:d=M[d][A[i][neg[j]]]
        for n in range(1,L):x[n]=M[A[M[c][gy[n]]][neg[fs(I,x)[n]]]][inv[d]]
        assert fs(I,x)==tuple(M[c][a] for a in gy)
        roots.append(tuple(x))
    def poly(ids):
        z=[one]
        for i in ids:
            zz=[zero]*(len(z)+1)
            for j,a in enumerate(z):
                zz[j]=tuple(A[x][y] for x,y in zip(zz[j],a))
                v=fm(a,roots[i]);zz[j+1]=tuple(A[x][neg[y]] for x,y in zip(zz[j+1],v))
            z=zz
        return z
    def proper(z):return all(not any(a[j+1:]) for j,a in enumerate(z))
    rem=set(range(k));fac=[]
    for r in range(1,k//2+1):
        for ids in combinations(range(k),r):
            if not set(ids)<=rem or any(sm(roots[i][j] for i in ids) for j in range(2,L)):continue
            a=poly(ids)
            if proper(a) and proper(poly(set(range(k))-set(ids))):fac.append(a);rem.difference_update(ids)
    if rem:fac.append(poly(sorted(rem)))
    assert all(proper(z) for z in fac)
    rs=[len(z)-1 for z in fac];assert sum(rs)==k
    lines=[(a,b) for a in range(1,q) if fpow(a,k)==c for b in range(q) if {A[M[a][y]][b] for y in J}==set(I)]
    assert rs.count(1)==len(lines)
    large=[r for r in rs if r>k-h];assert len(large)==1 and k-large[0]<=g
    for z in fac:
        r=len(z)-1
        if r>k-h:continue
        sl=[a for a in range(1,q) if sm(M[v[j]][fpow(a,r-j)] for j,v in enumerate(z))==0]
        assert len(sl)==r and all(fpow(a,k)==c for a in sl)
        if r>1:assert h*r>=q+1
    if g*h<q+1:assert sorted(rs)==sorted([1]*len(lines)+[k-len(lines)])
    if I==J and c!=1:
        assert len(lines)<=1
        if lines:assert lines[0][0]==c and fpow(c,h)==1
    counts['extension_field_factorizations']+=1
    counts['extension_field_reducible_controls']+=len(rs)>1
    if g*h>=q+1:counts['extension_large_gcd']+=1

for p,mod,hs in [(3,[1,0],[2]),(2,[1,1,0,0],[3,5]),(5,[2,0],[7])]:
    q=p**len(mod)
    for h in hs:
        for n in range(4 if q<25 else 1):
            I=set(range(q))-set(rng.sample(range(q),h));J=I if n%2==0 else set(range(q))-set(rng.sample(range(q),h))
            for c in (1,rng.randrange(1,q)):
                extension_check(p,mod,I,J,c)
print('including extension fields:',dict(counts),flush=True)
