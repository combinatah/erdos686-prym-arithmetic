"""Rational polynomial identity checks for the two-solution gap.
No symbolic packages. The manuscript gives interpolation degree bounds.
"""
from fractions import Fraction as F
from itertools import product
from math import comb

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def coefficients(t):
    H = (1-t)/3
    J = 2*(1-t)*(1-4*t)/45
    K = 16*(1-t)*(1-4*t)*(1-16*t)/2835
    L = 2*(1-t)*(1-4*t)*(1-9*t)*(1-36*t)/1575
    return H, J, K, L


def moments(k):
    t = F(1,k*k)
    mu = [sum(F(2*i-k-1,k)**(2*j) for i in range(1,k+1))/k
          for j in range(5)]
    h = mu[1]

    def central(j):
        return sum(comb(j,i)*(-h)**(j-i)*mu[i] for i in range(j+1))

    j = central(2)/2
    assert coefficients(t) == (h,j,central(3)/3,central(4)/4-3*j*j/2)


# All series are in z=1/T with terms of degree 6 or more discarded.
def series(*a):
    return tuple(map(F,a)) + (F(0),)*(6-len(a))


def add(*p):
    return tuple(sum(c) for c in zip(*p))


def mul(*p):
    r = series(1)
    for a in p:
        if isinstance(a,tuple):
            r = tuple(sum(r[i]*a[j-i] for i in range(j+1)) for j in range(6))
        else:
            r = tuple(a*i for i in r)
    return r


z = series(0,1)


def branch(t,u):
    H,J,K,L = coefficients(t)
    f = (F(1),H,J,K,L)
    power = [F(2),F(u)]
    for i in range(3):
        power.append(u*power[-1]-power[-2])
    # s/T and (p/T)^2. Products are symmetrized in l and 1/l.
    s = series(*(a*power[abs(i-1)] for i,a in enumerate(f)))
    p2 = [F(0)]*5
    for i,j in product(range(5),repeat=2):
        if i+j <= 4:
            p2[i+j] += f[i]*f[j]*power[abs(i-j)]/2
    p = [F(1)]
    for j in range(1,5):
        p.append((p2[j]-sum(p[i]*p[j-i] for i in range(1,j)))/2)
    p = series(*p)
    return p,s,add(mul(p,p),mul(-H,s,z))


def chord(t,u,v):
    D = 4*(1-4*t)/15
    f = -32*(1-4*t)*(3-13*t)/105
    g = 64*(1-4*t)*(1-16*t)/(105*(1-t)**2)
    h = 27*(1-9*t)/(28*(1-4*t))
    a,b,c = branch(t,u)
    d,e,l = branch(t,v)
    Z,Q = add(a,mul(-1,d)),add(c,mul(-1,l))
    R = add(mul(Q,add(a,d)),mul(-2*D,z,Z,add(b,e)))
    E = add(mul(Z,R),mul(-f,Z,Z,z,z),mul(-g,Z,Z,Z,Z),mul(-h,Q,Q))
    P,M = u+v,u-v
    lead = (1-t)**2*(1-4*t)*(1-9*t)*(
        (982*t-22)/33075 - (1+551*t)*P**2/330750
        + (139-10099*t)*M**2/2381400)
    assert E == series(0,0,0,0,0,M*M*P*lead)


if __name__ == "__main__":
    for k in range(5,14):
        moments(k)
    for k,u,v in product(range(5,14),range(2,8),range(2,8)):
        chord(F(1,k*k),u,v)
    print("PASS 9 moment nodes and 324 chord nodes, coefficients 0 through 5.")
    assert 54**2310 < 10**4202
    assert 110*127248 < 14*1000000-2634
    assert 2200*49032 < 108*1000000-123798-4202
    print("PASS contact and radical exponents.")

