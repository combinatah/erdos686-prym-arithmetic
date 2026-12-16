"""Exact checks for multiplication amplification of the complementary grid map.
Requires SymPy and the preceding row-Hermite test source in the same directory.
No global ratio-four solutions are assumed.
"""
from pathlib import Path
from math import factorial, lcm, prod
from random import Random
from collections import Counter
import sympy as S
ns={};exec(Path(__file__).with_name('check_row_hermite_spectrum.py').read_text().split('# A row set J')[0],ns)
matrix, vp, smith_p = ns['matrix'], ns['vp'], ns['smith_p']
x,y=S.symbols('x y');rng=Random(686); C=Counter()

def smith_witness(A,p,prec):
    mod=p**prec; A0=A; A=[[a%mod for a in row] for row in A];m,n=len(A),len(A[0]);V=[[int(i==j) for j in range(n)] for i in range(n)];out=[]
    for j in range(n):
        best=prec;pivot=None
        for i in range(j,m):
            for c in range(j,n):
                if A[i][c] and vp(A[i][c],p)<best:
                    best=vp(A[i][c],p);pivot=(i,c)
                    if best==0:break
            if best==0:break
        assert pivot is not None
        i,c=pivot;A[i],A[j]=A[j],A[i]
        if c!=j:
            for row in A+V:row[j],row[c]=row[c],row[j]
        out.append(best);D=p**best;mod1=mod//D;inv=pow(A[j][j]//D,-1,mod1)
        for i in range(j+1,m):
            a=A[i][j];assert a%D==0
            q=a//D*inv%mod1;A[i][j]=0
            for c in range(j+1,n):A[i][c]=(A[i][c]-q*A[j][c])%mod
        for c in range(j+1,n):
            a=A[j][c];assert a%D==0
            q=a//D*inv%mod1;A[j][c]=0
            for row in V:row[c]=(row[c]-q*row[j])%mod
        # After clearing below the pivot, column clearing changes only its row.
    v=[row[-1] for row in V];b=out[-1]
    assert min(vp(a,p) for a in v)==0
    assert min(vp(sum(a*c for a,c in zip(row,v)),p) for row in A0)==b
    return out,v

def F(k,z):return S.prod(z+i for i in range(k)).expand()
def basis(k,mons):
    K=factorial(k)*lcm(*range(1,k+1));fy=F(k,y)
    return [S.Poly(S.Rational(1,factorial(a)*factorial(b)*K**v)*S.prod(-x-i for i in range(a))*S.prod(-y-j for j in range(b))*fy**v,x,y,domain=S.QQ) for a,b,v in mons]
def D(k,e):return factorial(k-1)**2*(factorial(k)*lcm(*range(1,k+1)))**(e//k)
def l1(P):return sum(abs(c) for c in P.coeffs())

# A normal polynomial is reconstructed in the scaled basis by triangular division.
def scaled(P,mons,B):
    # Each basis vector has unique leading (X-degree,Y-degree), lex order.
    order=sorted(range(len(mons)),key=lambda j:B[j].monoms()[0],reverse=True)
    v=[0]*len(B)
    for j in order:
        a=B[j].monoms()[0];c=P.coeff_monomial(a)/B[j].LC();v[j]=c;P=P-c*B[j]
    assert P.is_zero and all(c.q==1 for c in v)
    return [int(c) for c in v]

for k in range(3,9):
    f=F(k,x)-4*F(k,y);L=4
    for _ in range(3):
        e=rng.randint(k-1,k+2);Delta=rng.randint(1,max(1,k//2));E=e+Delta
        need=k*E//L+1
        if need>k*k:continue
        O=set(rng.sample([(i,j) for i in range(k) for j in range(k)],rng.randint(need,k*k)))
        t=k*E//len(O)+1
        A,mons=matrix(k,e,L,O);AE,monsE=matrix(k,E,t,O);N=len(monsE)
        BS=basis(k,mons);BE=basis(k,monsE);den=D(k,E)
        assert all(l1(P)<=1 for P in BE)
        assert all(c.q==1 for P in BE for c in (den*P).coeffs())
        for a,b in rng.sample([(a,b+k*v) for a,b,v in monsE],min(3,N)):
            P=S.Poly(x**a*y**b,x,y,domain=S.QQ);v=scaled(P,monsE,BE)
            assert sum(map(abs,v))<=den*(k+1)**E
            C['inverse_coefficient_bound']+=1
        for p in (2,3,5):
            ex,v=smith_witness(A,p,90);b=ex[-1]
            Eex=smith_p(AE,p,90);assert len(Eex)==N
            H=sum((a*P for a,P in zip(v,BS)),S.Poly(0,x,y,domain=S.QQ))
            H=D(k,e)*H;assert all(c.q==1 for c in H.coeffs())
            mu=min(vp(int(c),p) for c in H.coeffs());H=H.mul_ground(S.Rational(1,p**mu))
            Hp=S.Poly(H.as_expr(),x,domain=S.GF(p).frac_field(y))
            fp=S.Poly(f,x,domain=S.GF(p).frac_field(y))
            rank=k-Hp.gcd(fp).degree();assert 1<=rank<=k
            multipliers=[(a,j) for a in range(min(rank,Delta+1)) for j in range(Delta-a+1)]
            m=len(multipliers);c=vp(den,p)
            assert Eex[N-m]+c>=b
            assert Eex[N-Delta-1]+c>=b
            C['prime_quantile_checks']+=1;C['positive_original_exponent']+=b>0;C['nontrivial_budget_checks']+=b>c
            if b>c: print("nonvacuous",k,e,E,p,b,c,rank,m,Eex[N-m],flush=True)
            C['rank_below_k']+=rank<k;C['rank_one']+=rank==1
            # Directly reconstruct a few product witnesses in the extended space.
            for a,j in rng.sample(multipliers,min(3,m)):
                R=S.Poly(S.rem(H.as_expr()*x**a*y**j,f,x),x,y,domain=S.QQ)
                assert all(z.q==1 for z in R.coeffs()) and min(vp(int(z),p) for z in R.coeffs())==0
                coeff=scaled(R,monsE,BE)
                assert min(vp(z,p) for z in coeff)<=c
                assert all(sum(u*z for u,z in zip(row,coeff))%p**b==0 for row in AE)
                C['product_witness_checks']+=1
        C['grid_masks']+=1
# Explicit rank-one reduction, demonstrating why the uniform rank assumption cannot be made.
for k in range(2,33):
    f=S.Poly(F(k,x),x,modulus=2);H=f.exquo(S.Poly(x,x,modulus=2))
    assert k-f.gcd(H).degree()==1
    C['rank_one_controls']+=1
print(dict(C))
# Exact positive-definiteness checks for the real conditioning bound.
# Test a conservative rational threshold below the proved singular-value bound.
for k in (3,4):
    L=3;M=lcm(*range(1,k+1));Q=32*k*k*M*M*2**(k-1)
    for e,Delta in [(k-1,1),(k,1),(k,2)]:
        E=e+Delta;need=k*E//L+1
        O=set(rng.sample([(i,j) for i in range(k) for j in range(k)],need))
        t=k*E//len(O)+1
        A,mons=matrix(k,e,L,O);AE,monsE=matrix(k,E,t,O)
        N=len(mons);NE=len(monsE);m=Delta+1
        R=N*D(k,e)*(k+1)**e*2**E*(E+1)*NE*Q**(t-1)*(Delta+1)*k**Delta
        norm2=sum(a*a for row in AE for a in row);r=(NE-m+m-1)//m
        q=S.Rational(1,2*R**2*norm2**r)
        G=S.Matrix(A).T*S.Matrix(A)-q*S.eye(N)
        # Fraction-free LDL would also work; SymPy's exact LDL suffices here.
        L0,D0=G.LDLdecomposition(hermitian=False)
        assert all(D0[i,i]>0 for i in range(N))
        C['real_positive_definite_checks']+=1
print('including real bound:',dict(C))
