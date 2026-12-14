"""Independent exact checks for the local calculations in Part XLVI.

Requires Python 3.9+ only. The planted positive points are overlapping.
They test local assertions, not the disjoint-block existence question.
"""
from fractions import Fraction as Q
from math import gcd, prod

if not __debug__:
    raise SystemExit("Enable assertions")


def mul(a, b):
    n = len(a)
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(n)]


def poly(f, x):
    v = [0]*len(x)
    for a in f[::-1]:
        v = mul(v, x)
        v[0] += a
    return v


def shifted(k, i):
    v = [1]
    for j in range(1, k+1):
        v = [(j-i)*a+b for a, b in zip(v+[0], [0]+v)]
    return v


def branch(k, i, j, n):
    f = shifted(k, i)
    a = f[1]
    g = shifted(k, j)
    g = [4*b for b in (g+[0]*n)[:n]]
    v = [Q(0)]*n
    for r in range(1, n):
        v[r] = Q(g[r]-poly(f, v)[r], a)
        assert (v[r]*a**(2*r)).denominator == 1
    assert poly(f, v) == g
    v[0] -= i
    return v


def local(k, depth):
    f = shifted(k, 0)
    cells = poles = planted = nontrivial = 0
    # k=3d gives F(d)=4F(d-1). These points exercise the denominator test.
    if k % 3 == 0:
        m, n = k//3, k//3-1
        assert prod(m+j for j in range(1, k+1)) == 4*prod(n+j for j in range(1, k+1))
    for j in range(1, k+1):
        roots = [branch(k, i, j, depth) for i in range(1, k+1)]
        for i, v in enumerate(roots, 1):
            a = shifted(k, i)[1]
            # Synthetic division by X-v(t), coefficients in Q[t]/t^depth.
            coeff = [[Q(0)]*depth for _ in range(k)]
            coeff[-1][0] = 1
            for r in range(k-2, -1, -1):
                coeff[r] = mul(coeff[r+1], v)
                coeff[r][0] += f[r+1]
            assert all((a**(2*b)*row[b]).denominator == 1
                       for row in coeff for b in range(depth))
            for z, w in enumerate(roots, 1):
                value = [Q(0)]*depth
                for row in coeff[::-1]:
                    value = [x+y for x, y in zip(mul(value, w), row)]
                if z == i:
                    assert value[0] == a
                else:
                    assert not any(value)
                poles += 1
            cells += 1
            if k % 3:
                continue
            # Evaluate every truncated pole exactly and clear just the cell gcd.
            for l in range(1, depth+1):
                phi = sum(row[b]*m**r*Q(a**(2*l), (n+j)**(l-b))
                          for r,row in enumerate(coeff) for b in range(l))
                g = gcd(m+i, n+j)
                assert (g**l*phi).denominator == 1
                nontrivial += phi.denominator > 1
                planted += 1
    return cells, poles, planted, nontrivial


def budgets():
    count = 0
    for k in [2,3,4,5,7,11,20,101,1024,10003]:
        for r in range(1, 51):
            for delta in (Q(r,50), Q(1,2**r)):
                D = -(-8*k//delta)
                M = k*(D+1)-k*(k-1)//2
                assert 8*k <= delta*D <= 9*k
                assert M-(1-delta/8)*k*D >= delta*k*D/16
                assert (1-delta/8)*(1+Q(49,100)*delta)-Q(k,D) >= 1+delta/6
                assert 113*Q(1,16) > 7 and 100*Q(3,16) > 7+4
                assert 118*k*D/delta < 1156*k*k/delta**2
                assert 107*k*D/delta < 1156*k*k/delta**2
                assert (34+Q(2,34))**2+34**2+4 < 2400
                count += 1
    return count


def remaining_budgets():
    count = 0
    for k in [3, 4, 7, 15, 16, 17, 29, 50, 97, 1001]:
        for v in range(12, min(4*k, 64)+1):
            e = Q(v,4)
            if e < 16:
                D = 8*k
                M = k*(D+1)-k*(k-1)//2
                q = Q(5*D*k,4)/e
                sq = Q(25*D**2,16)/e
                assert M-q >= Q(k*D,2)
                assert 2*D*q+Q(5*k,2)*sq < 5*(M-q)*D
                assert Q(5*D,4)-k >= Q(9*D,8)
            else:
                D = -(-8*k//e)
                assert 8 <= D < k and D*e <= 9*k
                assert Q(9*D**2,8)/e+Q(3*D*k,2)/e <= D**2//3
                assert Q(3*D,2)-1 >= Q(9*D,8)
            count += 1
    assert 2312+8+Q(2,4) < 2400
    return count


if __name__ == '__main__':
    results = [local(k, 6) for k in range(2, 13)]
    totals = [sum(col) for col in zip(*results)]
    assert totals[-1] > 0
    print("cells, branch evaluations, planted pole tests, nonintegral values", *totals)
    print("parameter checks", budgets())
    print("complementary range checks", remaining_budgets())
    print("PASS")
