"""Exact point counts and Newton identities; no numerical approximations."""
from collections import Counter
from itertools import product
from sympy import Poly, symbols

class Field:
    def __init__(self,p,r):
        self.p,self.r,self.q=p,r,p**r
        z=symbols('z')
        self.mod=next(c for c in product(range(p),repeat=r) if c[0] and Poly(z**r+sum(c[i]*z**i for i in range(r)),z,modulus=p).is_irreducible) if r>1 else (0,)
        self.digits=[tuple((a//p**i)%p for i in range(r)) for a in range(self.q)]
        self.powers=[p**i for i in range(r)]
    def add(self,a,b):
        p=self.p
        return sum(((x+y)%p)*w for x,y,w in zip(self.digits[a],self.digits[b],self.powers))
    def scale(self,a,c):
        return sum((x*c%self.p)*w for x,w in zip(self.digits[a],self.powers))
    def mul(self,a,b):
        p,r=self.p,self.r
        if r==1:return a*b%p
        A,B=self.digits[a],self.digits[b]
        c=[0]*(2*r-1)
        for i,x in enumerate(A):
            for j,y in enumerate(B): c[i+j]+=x*y
        for i in range(2*r-2,r-1,-1):
            v=c[i]%p
            for j in range(r):c[i-r+j]-=v*self.mod[j]
        return sum((c[i]%p)*self.powers[i] for i in range(r))
    def evaluate(self,coef,a):
        b=0
        for c in coef:b=self.add(self.mul(b,a),c%self.p)
        return b

def point_counts(p,r):
    F=Field(p,r)
    squares=Counter(F.mul(a,a) for a in range(F.q))
    hist=Counter(F.evaluate([1,0,-5,0,4,0],a) for a in range(F.q))
    D=sum(v*hist[F.scale(a,4)] for a,v in hist.items())
    D+=sum(F.evaluate([1,0,0,0,0,-4],a)==0 for a in range(F.q))
    C=2+sum(squares[F.evaluate([9,64,0,-200,0,64,144],a)] for a in range(F.q))
    return D,C

def coefficients(traces):
    a=[1]
    for j in range(1,len(traces)+1):
        v=-sum(a[j-i]*traces[i-1] for i in range(1,j+1))
        assert v%j==0
        a.append(v//j)
    return a

def complete(a,p,g):
    assert len(a)==g+1
    return a+[p**(j-g)*a[2*g-j] for j in range(g+1,2*g+1)]

if __name__=='__main__':
    T=symbols('T')
    expected={7:[1,10,55,214,638,1498,2695,3430,2401],11:[1,8,33,134,523,1474,3993,10648,14641],13:[1,8,24,-22,-312,-286,4056,17576,28561]}
    for p in expected:
        counts=[point_counts(p,r) for r in range(1,5)]
        A=complete(coefficients([C-D for D,C in counts]),p,4)
        C=complete(coefficients([p**r+1-counts[r-1][1] for r in range(1,3)]),p,2)
        assert A==expected[p],(p,A)
        assert Poly(sum(c*T**i for i,c in enumerate(A)),T).is_irreducible
        if p==11:
            assert C==[1,5,15,55,121]
            assert Poly(sum(c*T**i for i,c in enumerate(C)),T).is_irreducible
        print(p,counts,'L_C=',C,'L_A=',A,flush=True)
