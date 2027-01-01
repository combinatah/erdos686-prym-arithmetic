"""Exact checks for Part LXXIV. Run with Python 3.10 or later, without -O."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import factorial, isqrt

if not __debug__:
    raise SystemExit("Assertions must be enabled")

# Natural logarithms of the rational endpoints of the integration intervals.
@lru_cache(None)
def logs(x):
    x = Q(x)
    assert 1 <= x <= 5
    t = (x-1)/(x+1)
    lo = 2*sum(t**(2*i+1)/(2*i+1) for i in range(30))
    hi = lo + 2*t**61/(61*(1-t*t))
    return lo, hi

def down(x, digits=9):
    a = 10**digits
    n = x*a//1
    return f"{n//a}.{n%a:0{digits}d}"

# Per unit valuation of a powered term.  Integrate each linear piece
# against dz/z^2 using the appropriate endpoint of the log enclosure.
def gain(k, b, c, w, j):
    S = logs(2)[1]/2 + (logs(3)[1]/4 if j else -logs(3)[0]/4)
    total = -S*w/2
    for l, h, r in [(Q(1), b, 1), (b, c, 2), (c, Q(5), 1)]:
        cap = 1-Q(2*(r-1), k)
        pts = sorted({l, h} | {v for v in (cap/w, (2-cap)/w) if l < v < h})
        for x, y in zip(pts, pts[1:]):
            mid = w*(x+y)/2
            mass = 1/x-1/y
            low, high = logs(y/x)
            if mid <= cap:
                term = w*low
            elif mid >= 2-cap:
                term = 2*mass-w*high
            else:
                term = cap*mass
            total += term*r/4
    return total

profiles = [
    (7, Q(5,3), Q(7,2), Q(2,5), Q(4,15), Q(".1611")),
    (9, Q(11,6), Q(7,2), Q(".395"), Q(".272"), Q(".2092")),
    (11, Q(2), Q(7,2), Q(".39"), Q(".275"), Q(".236")),
    *((n, Q("2.23"), Q("3.77"), Q(".38"), Q(".288"), Q(r))
      for n,r in [(13,".244"), (15,".26"), (41,".30")])
]
rates = {}
print("k   short       long        lower rate  claimed")
for k, b, c, w0, w1, rho in profiles:
    mass2 = 1/b-1/c
    R = Q(4,5)+mass2
    assert Q(3,25) < 2*mass2/3 and R < Q(6,5)
    g0,g1 = [gain(k,b,c,w,j) for j,w in enumerate([w0,w1])]
    ratio = (g0+g1-R/6)/(2*mass2/3)
    assert ratio > rho and 0 < g0 < 1 and 0 < g1 < 1
    rates[k] = rho
    print(f"{k:2}", down(g0), down(g1), down(ratio), down(rho,4))

# Norm nonvanishing by complete splitting at an auxiliary prime.
def check_grid(k, p):
    h = k//2
    assert all(p % d for d in range(2,isqrt(p)+1))
    alphas = [u for u in range(p) if pow(u,k,p)==4]
    assert len(alphas)==k
    offsets = range(-h,h+1)
    cells = list(product(offsets, repeat=2))
    def form(t,z):
        out=1
        for r in offsets:
            out=out*(t-r*z)%p
        return out
    count=0
    for (i,j),(a,b) in combinations(cells,2):
        for u,v in product(alphas,repeat=2):
            if u==v:
                continue
            z=(u-v)%p
            Y=(a-i+u*j-v*b)%p
            X=(u*a-v*i+u*v*(j-b))%p
            assert (X-i*z-u*(Y-j*z))%p==0
            assert (X-a*z-v*(Y-b*z))%p==0
            assert (form(X,z)-4*form(Y,z))%p, (i,j,a,b,u,v)
            count+=1
    assert count==k*k*(k*k-1)//2*k*(k-1)
    print("grid", k, "prime", p, "distinct-slope tests", count, "roots", *alphas)

def constants():
    L=2**27
    for k, sigma, cost, target in [(7,".1465",100000,".96"),(9,".115",350000,"1.66")]:
        assert 5*64**k < 2**(6*k+3)
        assert 5*8**k < 2**30
        assert 5*(4*factorial(k-1))**k < 2**180
        upper = 10+180+(k*k-1)*(2*30+(6*k+3)*k*(k-1))
        assert upper < cost
        value = rates[k]*k*((1-Q(sigma))*L-1)-1500-cost
        assert value>Q(target)*L and rates[k]*k*(1-Q(sigma))>Q(target)
        print("grid", k, "exception budget", upper, "private lower exponent", down(value/L))
        # Ensure the cross-length height hypothesis at (k,3k).
        assert 30000*k*k*9*(logs(Q(3*k,16))[1]+5*logs(2)[1]) < L*logs(2)[0]
    for k, t, bound, target in [(7,4,Q(154,15),".11"), (9,2,Q("8.1"),".22")]:
        gain1 = Q(t)-(1-4*rates[k])*bound
        assert gain1 > 3*Q(target)
        # +4 on log M, +40 on relative error, 6000 spectral loss,
        # and at most 4000 bits lost upon removing block primes.
        assert (gain1*L-4-40-6000)/3-4000 > Q(target)*L
        print("simple",k,"external lower exponent", down(((gain1*L-4-40-6000)/3-4000)/L))
    for k in (11,13):
        assert (2-(1-4*rates[k])*k)/3>Q(".46")
        assert (1-(1-4*rates[k])*k)/(3*k) > Q(".0116")
    assert (Q(".04")*Q(".49")+Q(1,39))/3 > Q(".015")
    assert Q(".2")*Q(".49")/3 > Q(".032")
    assert Q(".0115") - Q(3,3000) > Q(1,100)
    assert Q(".384")/33-Q(".0001") > Q(".0115")
    assert Q(65,100)/15-Q(11,10)/100>Q(1,32)

def interpolation():
    for tau, slack, dim, coeff, index, const in [
        (Q(9,4),Q(1,7),Q(7,2),70,10,30000),
        (Q(41,20),Q(1,21),Q(33,14),220,50,1000000),
        (Q(41,20),Q(1,7),Q(45,14),220,50,1000000)
    ]:
        equations=(tau+slack+Q(1,49000))**2/2
        columns=Q(999,1000)*dim
        assert equations<columns
        assert (coeff-1)*(columns-equations)>14*equations
        assert tau*Q(999,1000)-2-Q(2,index)>Q(1,200)
        assert (coeff+6)*36 < const*(Q(1,index)-Q(36,7000))
        print("tensor", tau, "row bound",down(equations+Q(1,10**9)),
              "column bound",down(columns),"coefficient constant",coeff)
    # Normalized root bound for specializing the second factor.
    assert 7*2*220+14<30000

if __name__=="__main__":
    constants()
    interpolation()
    check_grid(7,100801)
    check_grid(9,110251)
    print("PASS")
