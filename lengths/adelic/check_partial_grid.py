"""Exact finite-field tests for modular factor lifting and partial-grid jets.
No global positive solutions are assumed or constructed. Python 3.10+, standard library.
"""
from itertools import combinations
from math import comb, factorial, prod
from random import Random

rng=Random(686)

def rank(rows,p,ncols):
    A=[list(x) for x in rows]
    r=0
    for j in range(ncols):
        pivot=next((i for i in range(r,len(A)) if A[i][j]%p),None)
        if pivot is None: continue
        A[r],A[pivot]=A[pivot],A[r]
        inv=pow(A[r][j]%p,-1,p)
        A[r]=[(x*inv)%p for x in A[r]]
        for i in range(r+1,len(A)):
            c=A[i][j]%p
            if c: A[i]=[(x-c*y)%p for x,y in zip(A[i],A[r])]
        r+=1
        if r==len(A): break
    return r

def mul(a,b,L,p):
    c=[0]*L
    for i,x in enumerate(a):
        for j,y in enumerate(b[:L-i]): c[i+j]=(c[i+j]+x*y)%p
    return c

def shift(a,c,p):
    b=a.copy();b[0]=(b[0]+c)%p;return b

def fseries(k,x,L,p):
    r=[1]+[0]*(L-1)
    for i in range(k): r=mul(r,shift(x,i,p),L,p)
    return r

def branch(k,i,j,L,p):
    L=max(L,2)
    x=[-i%p]+[0]*(L-1); y=[-j%p,1]+[0]*(L-2)
    fy=fseries(k,y,L,p); inv=pow(prod(h-i for h in range(k) if h!=i)%p,-1,p)
    for h in range(1,L): x[h]=((4*fy[h]-fseries(k,x,L,p)[h])*inv)%p
    assert fseries(k,x,L,p)==[(4*v)%p for v in fy]
    return x,y

def mat(k,L,p):
    cells=[(i,j) for i in range(k) for j in range(k)]
    mons=sorted(((r,s) for r in range(k) for s in range(k*L)),key=lambda z:(sum(z),z[0]))
    out={}
    for z in cells:
        x,y=branch(k,*z,L+1,p)
        one=[1]+[0]*L
        xp=[one];yp=[one]
        for _ in range(k-1): xp.append(mul(xp[-1],x,L+1,p))
        for _ in range(k*L-1):yp.append(mul(yp[-1],y,L+1,p))
        out[z]=list(zip(*(mul(xp[r],yp[s],L+1,p) for r,s in mons)))
    return cells,mons,out

def rows_for(cells,table,length,n):
    return [row[:n] for z in cells for row in table[z][:length]]

counts={'duality':0,'extra_jet':0,'outside_grid':0,'factor_searches':0,'factorizations':0,'rational_lift_tests':0}
# All matrices in the first loop are reduced normal-form matrices.
for k in range(2,8):
    for L in (1,2,3):
        for p in (next(v for v in (3,5,7,11,13,17) if v>k),19):
            cells,mons,table=mat(k,L,p); top=(L+1)*k-2
            for _ in range(12):
                S=rng.sample(cells,rng.randint(1,len(cells))); O=[z for z in cells if z not in S]
                d=rng.randint(-1,top)
                n=sum(sum(z)<=d for z in mons); m=sum(sum(z)<=top-d-1 for z in mons)
                A=rows_for(S,table,L,n); B=rows_for(O,table,L,m)
                assert L*len(S)-rank(A,p,n)==m-rank(B,p,m)
                counts['duality']+=1
                # Find exact first degree attaining surjectivity, then check the next degree.
                lo,hi=-1,top
                while hi-lo>1:
                    mid=(lo+hi)//2; nn=sum(sum(z)<=mid for z in mons)
                    if rank(rows_for(S,table,L,nn),p,nn)==L*len(S):hi=mid
                    else:lo=mid
                # Use all ordinary monomials in the next degree, including powers of F(Y).
                D=hi+1; allmons=[(r,s) for r in range(k) for s in range(D-r+1) if D-r>=0]
                alltab={}
                for z in S:
                    x,y=branch(k,*z,L+1,p); one=[1]+[0]*L
                    xp=[one];yp=[one]
                    for _ in range(k-1):xp.append(mul(xp[-1],x,L+1,p))
                    for _ in range(D):yp.append(mul(yp[-1],y,L+1,p))
                    alltab[z]=list(zip(*(mul(xp[r],yp[s],L+1,p) for r,s in allmons)))
                AA=rows_for(S,alltab,L,len(allmons)); rr=L*len(S);z=rng.choice(S)
                assert rank(AA+[alltab[z][L]],p,len(allmons))==rr+1
                counts['extra_jet']+=1
                # Outside S: choose a point on the affine curve modulo p (when available).
                # Grid points in O are always valid; other points are included too.
                pts=[(x,y) for x in range(p) for y in range(p)
                     if (prod(x+i for i in range(k))-4*prod(y+i for i in range(k)))%p==0
                     and (x,y) not in {(-i%p,-j%p) for i,j in S}]
                if pts:
                    x,y=rng.choice(pts); row=[pow(x,r,p)*pow(y,s,p)%p for r,s in allmons]
                    assert rank(AA+[row],p,len(allmons))==rr+1
                    counts['outside_grid']+=1

# Exhaustive monic low-degree factor search from split fibers over Z/qZ.
def coeffs(I):
    a=[1]
    for i in I:
        b=[0]*(len(a)+1)
        for h,c in enumerate(a):b[h]+=c;b[h+1]+=i*c
        a=b
    return a

def differences(seq):
    out=[]
    while seq:
        out.append(seq[0]);seq=[b-a for a,b in zip(seq,seq[1:])]
    return out

def pred(seq,j,q):
    return sum(comb(j,h)*c for h,c in enumerate(differences(seq)))%q

def xpow_rem(k,g,q):
    r=len(g)-1; a=[0]*r;a[0]=1
    for _ in range(k):
        lead=a[-1];a=[0]+a[:-1]
        for i in range(r):a[i]=(a[i]-lead*g[r-i])%q
    return a

def factor_search(k,r,q):
    C=[coeffs(I) for I in combinations(range(k),r)]
    found=0
    def rec(seq):
        nonlocal found
        j=len(seq)
        if j==k:
            g=[1]+[(-1)**h*differences([c[h] for c in seq[:h+1]])[-1]*pow(factorial(h),-1,q)%q for h in range(1,r+1)]
            rem=xpow_rem(k,g,q)
            if rem==[4%q]+[0]*(r-1):
                found+=1
                assert q<=max(5,(2*(k-1))**r)
                # At least one finite difference fails to lift unless q divides 3 or 5.
                diffs=[]
                for h in range(1,r+1):
                    for start in range(k-h-1):
                        diff=differences([c[h] for c in seq[start:start+h+2]])[-1]
                        assert diff%q==0
                        assert abs(diff)<=2**h*comb(r,h)*(k-1)**h
                        diffs.append(diff)
                if q>5:
                    assert any(diffs)
                counts['rational_lift_tests']+=1
            return
        hmax=min(r,j-1)
        preds=[pred([c[h] for c in seq[:h+1]],j,q) for h in range(1,hmax+1)]
        for c in C:
            if all(c[h]%q==v for h,v in enumerate(preds,1)):rec(seq+[c])
    rec([])
    counts['factor_searches']+=1;counts['factorizations']+=found
    return found

for k in range(2,8):
    for r in range(1,k//2+1):
        for p in (3,5,7,11,13,17,19):
            if p<=k:continue
            for q in (p,p*p): factor_search(k,r,q)
        # One prime-power modulus strictly above the theorem threshold.
        p=next(p for p in (3,5,7,11,13) if p>k);q=p
        while q<=max(5,(2*(k-1))**r):q*=p
        factor_search(k,r,q)

for key,v in counts.items():print(key,v)
