from math import gcd
from functools import reduce
import sympy as sp

k=5; D=7; a=29
mon=[(s,t) for s in range(k) for t in range(D+1-s)]

def mul(a,b,N):
 c=[0]*N
 for i,x in enumerate(a[:N]):
  if x:
   for j,y in enumerate(b[:N-i]):
    if y: c[i+j]+=x*y
 return c

def coeffs(i):
 c=[1]
 for l in range(1,k+1):
  c=mul(c,[l-i,1],len(c)+1)
 return c

def jet(i,j):
 c,b=coeffs(i),coeffs(j); A=c[1]; U=[0]*a
 # U(V) from c(A U)-4b(A^2 V)=0 divided by A^2.
 for n in range(1,a):
  v=0; power=U
  for s in range(2,k+1):
   power=mul(power,U,n+1)
   v+=c[s]*A**(s-2)*power[n]
  U[n]=(4*b[n]*A**(2*n-2) if n<=k else 0)-v
 # Series u=A U, v=A^2 V.
 up=[[1]+[0]*(a-1)]
 for s in range(1,k): up.append(mul(up[-1],[A*z for z in U],a))
 cols=[]
 for s,t in mon:
  cols.append([0]*t+[x*A**(2*t) for x in up[s][:a-t]])
 # Independently verify the scaled implicit equation modulo V^a.
 residual=U[:]
 power=U[:]
 for s in range(2,k+1):
  power=mul(power,U,a)
  residual=[z+c[s]*A**(s-2)*w for z,w in zip(residual,power)]
 for s in range(1,k+1): residual[s]-=4*b[s]*A**(2*s-2)
 assert not any(residual)
 M=sp.Matrix(a,len(mon),lambda r,c:cols[c][r]); ns=M.nullspace(); v=ns[0]
 v=[int(x*sp.ilcm(*[q.q for q in v])) for x in v]
 gg=reduce(gcd,v); v=[x//gg for x in v]
 assert M*sp.Matrix(v)==sp.zeros(a,1)
 H=sum(map(abs,v)); assert 0<H<10**388; return H

if __name__=='__main__':
 assert len(mon)==30
 assert 86016*10**(5*388)<10**1945
 assert 16*24**58*10**388<10**470
 assert (2*6000)**29<10**120
 for i in range(1,k+1):
  for j in range(1,k+1):
   H=jet(i,j); print(i,j,len(str(H)),flush=True)
