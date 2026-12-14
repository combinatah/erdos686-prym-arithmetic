from collections import Counter
import sympy as s
T=s.symbols('T')
coef=[9,64,0,-200,0,64,144]
for p, expected, a1, a2, ell, disc in [(11,(17,127),5,15,7,53),(19,(24,418),4,36,23,24)]:
 F=s.Poly.from_list(coef,gens=T,modulus=p)
 assert F.degree()==6 and F.gcd(F.diff()).degree()==0
 ns=next(a for a in range(1,p) if pow(a,(p-1)//2,p)==p-1)
 counts=[]
 for r in (1,2):
  A=[(a,b) for a in range(p) for b in (range(p) if r==2 else [0])]
  def mul(x,y):return ((x[0]*y[0]+ns*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
  sq=Counter(mul(a,a) for a in A)
  def ev(a):
   v=(0,0)
   for c in coef:
    v=mul(v,a);v=((v[0]+c)%p,v[1])
   return v
  counts.append(2+sum(sq[ev(a)] for a in A))
 assert tuple(counts)==expected
 t1,t2=p+1-counts[0],p*p+1-counts[1]
 assert -t1==a1 and t1*t1-t2==2*a2
 Z=s.Poly(T**4+a1*T**3+a2*T**2+p*a1*T+p*p,T)
 H=s.Poly(T*T+a1*T+a2-2*p,T)
 assert Z.is_irreducible and a2%p!=0 and H.discriminant()==disc
 assert int(Z.discriminant())%ell!=0
 factors=s.factor_list(Z.as_expr(),T,modulus=ell)[1]
 assert all(e==1 for f,e in factors)
 assert sorted(s.degree(f,T) for f,e in factors)==[1,1,2]
 print(p, counts, Z.as_expr(), H.as_expr(), factors)
p=13
d=Counter((t*(t*t-1)*(t*t-4))%p for t in range(p))
assert sum(c*d[4*v%p] for v,c in d.items())+sum(t**5%p==4 for t in range(p))==30
print("Checks passed")
