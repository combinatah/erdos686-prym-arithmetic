"""Independent integer-only proof for the bounded range. Python >= 3.9."""
from math import isqrt
def P(x):
    return x*(x*x-1)*(x*x-4)

def search(bits):
    bound = 1 << bits
    solutions = [(x,y) for y in range(3,min(8,bound+1))
                 for x in range(y+1,2*y) if P(x)==4*P(y)]
    a,b,c,d = 1,1,2,1
    visits = below = square = 0
    while b+d <= bound:
        p,q = a+c,b+d
        assert b*c-a*d==1
        visits += 1
        A = p**5-4*q**5
        assert A
        if A>0:
            c,d = p,q
            continue
        a,b = p,q
        below += 1
        B,C = 5*(4*q**3-p**3),4*(p-4*q)
        D = B*B-4*A*C
        if D%64 not in (0,1,4,9,16,17,25,33,36,41,49,57): continue
        if any(pow(D,(l-1)//2,l)==l-1 for l in (3,5,7,11,13,17,19,23,29,31)): continue
        if D<0 or isqrt(D)**2!=D: continue
        square += 1
        for numerator in {-B+isqrt(D),-B-isqrt(D)}:
            u,r = divmod(numerator,2*A)
            if r or u<1 or isqrt(u)**2!=u: continue
            x,y = p*isqrt(u),q*isqrt(u)
            if 8<=y<=bound:
                assert x>y and P(x)==4*P(y)
                solutions.append((x,y))
    print(bits, "bits,", visits, "mediants,", below, "lower,", square,
          "square discriminants, solutions", solutions)
    return solutions

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    for bits in [288,6138]:
        assert search(bits)==[]
