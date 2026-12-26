from math import comb, gcd, prod, factorial, lcm
from fractions import Fraction as F

count = 0
for k in range(3, 201):
    N = k - 1
    H, S = [F(0)], [F(0)]
    for i in range(1, k):
        H.append(H[-1] + F(1, i))
        S.append(S[-1] + F(1, i*i))
    for i in range(N//2 + 1):
        for j in range(i+1, N//2 + 1):
            d, s = j-i, N-i-j
            U = prod(range(k-j, k-i))
            V = prod(range(i+1, j+1))
            G = gcd(U, V)
            M = lcm(*range(s-d+1, s+d))
            assert G % factorial(d) == 0 and M % (G//factorial(d)) == 0
            assert (comb(s+d-1, 2*d-1)*lcm(*range(1, 2*d))) % M == 0
            assert U * k**d >= V * (k+s)**d
            h, g = H[N-i]-H[i], H[N-j]-H[j]
            assert h*h*(S[j]+S[N-j]) > g*g*(S[i]+S[N-i])
            count += 1
print(count, "folded pairs passed")
