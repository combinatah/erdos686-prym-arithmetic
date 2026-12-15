"""Finite checks of the singleton metric, local valuations and a line cover.
Standard library, Python 3.9+. All local points here are congruence data.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod
from random import Random

from grid import basis, contact_rows
from scheme import choose


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def gram(A):
    return [[dot(a,b) for b in A] for a in A]


def det(A):
    # Bareiss elimination over the integers.
    if not A:
        return 1
    R = [list(r) for r in A]
    sign,previous = 1,1
    for i in range(len(R)-1):
        pivot = next((j for j in range(i,len(R)) if R[j][i]),None)
        if pivot is None:
            return 0
        if pivot != i:
            sign = -sign
            R[i],R[pivot] = R[pivot],R[i]
        for j in range(i+1,len(R)):
            for h in range(i+1,len(R)):
                num = R[i][i]*R[j][h]-R[i][h]*R[j][i]
                assert num%previous == 0
                R[j][h] = num//previous
        previous = R[i][i]
    return sign*R[-1][-1]


def delta(A):
    if not A:
        return 1
    g = 0
    for c in combinations(range(len(A[0])),len(A)):
        g = gcd(g,det([[r[j] for j in c] for r in A]))
        if g == 1:
            break
    assert g
    return g


def cut(row,V):
    # Unimodular operations on a Z-basis. Keep the exact kernel.
    V = list(V)
    lead = V[0]
    a = dot(row,lead)
    for i in range(1,len(V)):
        v,b = V[i],dot(row,V[i])
        while b:
            u = a//b
            a,b = b,a-u*b
            lead,v = v,[x-u*y for x,y in zip(lead,v)]
        V[i] = v
    assert a
    return V[1:]


def saturated(A,n):
    V = [[int(i==j) for i in range(n)] for j in range(n)]
    for row in A:
        V = cut(row,V)
    assert len(V) == n-len(A)
    assert all(dot(v,r)==0 for v in V for r in A)
    return V


def projection_sq(p,V):
    # Gram--Schmidt on the integer kernel, independent of the minors.
    O = []
    for v in V:
        u = list(map(Q,v))
        for r in O:
            c = dot(u,r)/dot(r,r)
            u = [x-c*y for x,y in zip(u,r)]
        assert any(u)
        O.append(u)
    return sum(dot(p,r)**2/dot(r,r) for r in O)


def contact(k,d,S):
    return [r for i,j in S for r in contact_rows(k,d,i,j)]


def metric_tests():
    count = 0
    for k in (2,3):
        d = 7*k//4
        n = len(basis(k,d))
        G = list(product(range(1,k+1),repeat=2))
        for q in range(2):
            for S in combinations(G,q):
                A = contact(k,d,S)
                V = saturated(A,n)
                for Q0 in G:
                    if Q0 in S:
                        continue
                    p = contact_rows(k,d,*Q0)[0]
                    p = [(count%5+1)*x for x in p]  # allow nonprimitive rows
                    g = gcd(*(dot(p,v) for v in V))
                    assert g>0
                    D = A+[p]
                    quotient_sq = Q(det(gram(A))*delta(D)**2,
                                    det(gram(D))*delta(A)**2)
                    assert g*g/projection_sq(p,V) == quotient_sq
                    assert Q(det(gram(V)),det(gram(cut(p,V)))) == quotient_sq
                    count += 1
    return count


def evaluation(k,d,m,n):
    return [choose(-m,a)*choose(-n,b%k)*choose(-n,k)**(b//k)
            for a,b in basis(k,d)]


def hensel(k,i,j,l,e):
    # Lift with Y+j = l^e to precision l^(2e+1).
    modulus = l**(2*e+1)
    def f(x):
        return prod(x+a for a in range(1,k+1))
    inv = pow(prod(a-i for a in range(1,k+1) if a!=i),-1,l)
    x,y = -i,-j+l**e
    for t in range(1,2*e+1):
        step = l**t
        error = f(x)-4*f(y)
        assert error%step == 0
        x += step*((-error//step)*inv%l)
    assert (f(x)-4*f(y))%modulus == 0
    assert gcd(x+i,modulus) == l**e
    return x,y


def image_content(A,p,l,modulus):
    # Unit pivot elimination over Z/l^t Z. The row rank check also
    # ensures the integral kernel surjects onto this modular kernel.
    R = [[u%modulus for u in row] for row in A+[p]]
    for i in range(len(A)):
        v = R[i]
        t = next(j for j,x in enumerate(v) if x%l)
        inv = pow(v[t],-1,modulus)
        for j in range(i+1,len(R)):
            c = R[j][t]*inv%modulus
            R[j] = [(x-c*y)%modulus for x,y in zip(R[j],v)]
    return gcd(modulus,*R[-1])


def local_tests():
    count = 0
    rng = Random(686682)
    for k in range(2,9):
        d = 7*k//4
        G = list(product(range(1,k+1),repeat=2))
        for _ in range(2):
            rng.shuffle(G)
            S = G[:max(1,k*k//6)]
            A = contact(k,d,S)
            for i,j in (S[0],G[-1]):
                for l in (101,1009,1000003):
                    for e in (1,2,4):
                        x,y = hensel(k,i,j,l,e)
                        p = evaluation(k,d,x,y)
                        g = image_content(A,p,l,l**(2*e+1))
                        assert g == (l**(2*e) if (i,j) in S else 1)
                        count += 1
    return count


def runs(I):
    return sum(a-1 not in I for a in I)


def cover_tests():
    count = 0
    for k in range(20,221,20):
        s = k//20
        S = {(i,j) for i,j in product(range(1,k+1),repeat=2)
             if 9*s<=abs(i-j)<=11*s}
        assert 3*len(S)<=k*k
        assert len({i for i,j in S}) == len({j for i,j in S}) == k
        levels = {i-j for i,j in S}
        diagonals = {t:{i for i,j in S if i-j==t} for t in levels}
        for i,j in S:
            D = levels-{i-j}
            X = diagonals[i-j]-{i}
            assert i-j not in D and i not in X
            assert len(D)+len(X) <= (7*k//4-1)//2
            assert runs(D)+runs(X)<=5
            assert sum(len(diagonals[t]) for t in D)+len(X)==len(S)-1
            count += 1
    return count


if __name__ == '__main__':
    assert __debug__, "Do not use Python -O"
    print("Singleton determinant identities",metric_tests(),flush=True)
    print("Local evaluations on lifted congruences",local_tests(),flush=True)
    print("Individual line covers on the dense supports",cover_tests())
