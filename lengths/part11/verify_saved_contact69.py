"""Replay the saved exact integer vectors (stdlib only).
This verifies the identical coefficient data committed in Contact69Data.lean
up to the JSON-to-Lean representation, whose coefficient checks run in Lean.
No bounded search for Diophantine solutions.
"""
import json
from pathlib import Path
from math import gcd
from functools import reduce
a=69
D=15

def add(x,y):
    z=[0]*a
    for i,c in enumerate(x[:a]): z[i]+=c
    for i,c in enumerate(y[:a]): z[i]+=c
    return z

def mul(x,y):
    z=[0]*a
    for i,b in enumerate(x[:a]):
        for j,c in enumerate(y[:a-i]):
            z[i+j]+=b*c
    return z

def scale(c,x): return [c*b for b in x]

def horner(cs,x):
    z=[0]*a
    for c in reversed(cs):
        z=add([c],mul(x,z))
    return z

def coeff(i):
    p=[1]
    for j in range(1,6):
        q=[0]*(len(p)+1)
        for k,c in enumerate(p): q[k]+=(j-i)*c; q[k+1]+=c
        p=q
    return p

def main():
    data=json.loads(Path(__file__).with_name("contact69-certificates.json").read_text())
    Q=10**100
    l,h=Q,2*Q
    while h-l>1:
        t=(l+h)//2
        if t**5<4*Q**5:l=t
        else:h=t
    assert l**5<4*Q**5<h**5
    for d in data:
        i=int(d["i"]); A=int(d["A"])
        c=coeff(i)
        U=list(map(int,d["jet"]))
        C=list(map(int,d["left"])); R=list(map(int,d["right"]))
        B=[list(map(int,row)) for row in d["rows"]]
        assert A==c[1] and C==[c[s]*A**(s-2) for s in range(2,6)]
        assert R==[0,16,0,-20*A**4,0,4*A**8]
        assert len(U)==a and U[0]==0
        V=[0,1]
        F=add(add(U,mul(mul(U,U),horner(C,U))),scale(-1,horner(R,V)))
        assert not any(F)
        W=[0]*a
        for row in reversed(B):
            W=add(horner(row,scale(A*A,V)),mul(scale(A,U),W))
        assert not any(W)
        assert len(B)==5 and all(len(row)==16-s for s,row in enumerate(B))
        H=sum(abs(c) for row in B for c in row)
        assert H==int(d["norm"]) and H>0
        assert reduce(gcd,(abs(c) for row in B for c in row))==1
        assert 16*abs(A)**138*H<10**({1:1211,2:1516}[i])
        e=max(s+t for s,row in enumerate(B) for t,c in enumerate(row) if c)
        top=[(s,c) for s,row in enumerate(B) for t,c in enumerate(row) if s+t==e]
        w=sum(c*l**s*Q**(4-s) for s,c in top)
        ht=sum(abs(c) for s,c in top)
        lo=abs(w)-32*ht*Q**3
        assert lo>0 and 336*H*Q**4<10**10*lo
        print(f"cell ({i},3): saved jet, contact, primitive vector, cap and interval passed")
    assert 2**69*10**(5454+181*69)<10**18000
    print("All saved certificates passed.")

if __name__=="__main__":main()
