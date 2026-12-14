"""Reproduce ten exact quadratic exclusions at k=5, standard Python 3.9+.

The reduction and reciprocal iteration only propose integers. Each witness
passes two direct integer tests. Neither proof trusts lattice optimality.
Run without -O. The --quick switch checks only the first four windows.
"""
import hashlib
import sys

if not __debug__:
    raise SystemExit('Assertions must be enabled')

# Untrusted search for a short triple. Reduce a 3-row basis at gradually
# increasing vertical scales. Truncation is only used in the search.
def mm(a,b):
    (u,v,w),(x,y,z),(i,j,k)=b
    return [(d*u+e*x+f*i,d*v+e*y+f*j,d*w+e*z+f*k) for d,e,f in a]

def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def sub(x,m,y):
    return (x[0]-m*y[0],x[1]-m*y[1],x[2]-m*y[2])
def nearest(n,d):
    return (n+d//2)//d
def reduce3(B):
    U=[(1,0,0),(0,1,0),(0,0,1)]
    a,b,c=B
    v,w,t=U
    while True:
        aa=dot(a,a)
        m=nearest(dot(b,a),aa)
        if m:
            b=sub(b,m,a);w=sub(w,m,v)
        bb=dot(b,b)
        if 4*bb<3*aa:
            a,b=b,a; v,w=w,v
            continue
        ab=dot(a,b)
        det=aa*bb-ab*ab
        m=nearest(aa*dot(c,b)-ab*dot(c,a),det)
        if m:
            c=sub(c,m,b);t=sub(t,m,w)
        n=nearest(dot(c,a),aa)
        if n:
            c=sub(c,n,a);t=sub(t,n,v)
        if 4*(aa*dot(c,c)-dot(c,a)**2)<3*det:
            c,b=b,c;t,w=w,t
            continue
        return [v,w,t]

def shorten(B,s):
    h=max(abs(z).bit_length() for r in B for z in r)-3*s-48
    if h>0:
        B=[tuple(z>>h for z in row) for row in B]
    if s<=10:
        return reduce3([(x,y,z<<(3*s)) for x,y,z in B])
    l=s//2
    U=shorten(B,l)
    D=[(x,y,z<<(3*l)) for x,y,z in mm(U,B)]
    return mm(shorten(D,s-l),U)

def inverse(n):
    # Seed for 4 beta^5 = 1, followed by fixed-point Newton steps.
    if n <= 32:
        return 3254976541 >> (32-n)
    m = n//2 + 10
    r = inverse(m)
    return (r*(6*(1 << (5*m))-4*r**5) >> (6*m-n)) // 5


def propose(n, p):
    D = 1 << n
    root = inverse(n+16)
    L = (root**4) >> (3*n+62)
    W = root >> 16
    K = (L*L) >> n
    U = shorten([(D,0,K-D), (0,D,L-D), (0,0,D)], p)
    return L, W, [(a,b,j-a-b) for a,b,j in U]


# Proof checks. Coefficients have no assumed size or reduction properties.
def check(lo, hi, n, L, W, triples):
    assert 4 <= lo < hi and n > 2*hi and L > 0 and W > 2
    D = 1 << n
    assert L**5 <= (4 << (5*n)) < (L+1)**5
    assert (W-2)*(L+1) <= (1 << (2*n)) <= (W+2)*L
    K = (L*L) >> n
    for a,b,c in triples:
        H = max(abs(a),abs(b),abs(c))
        E = abs(a*K+b*L+c*D) + 5*H
        tail = (6250*H) << (n-2*lo)
        bound = (E << (2*hi)) + tail
        V = 4*(2*a*(K-D)+b*(L-W))
        delta = abs((V+D//2) % D-D//2) - 44*H
        if delta <= bound:
            continue
        # Second test uses only b in the distance. W selects a trial
        # integer. The two inequalities themselves do not depend on W.
        j = (4*b*(L+W)) >> n
        left = 4*b*(K+D) - j*L
        right = L-left
        alt = min(left,right) - 16*abs(b)-abs(j)-1
        assert alt > 2*(bound+8*E)
        assert delta > D//8 and bound < D//64
        return (a,b,c), (delta >> (n-12)), (alt >> (n-11)), 1+(bound >> (n-12))
    raise ArithmeticError('No certificate produced')


def main(quick):
    assert (1 << 6644) <= 2*10**2000
    assert 2*10**1000000 + 6 <= (1 << 3321930)
    lo = 6644
    print("lower upper direct/4096 alt/4096 errorUpper/4096 sha256", flush=True)
    for i in range(4 if quick else 10):
        hi = min(32+(8192 << i), 3321930)
        p = hi+9
        n = 3*p+130
        abc, direct, alt, ceiling = check(lo,hi,n,*propose(n,p))
        encoded = b''.join(d.to_bytes((p+24)//8,'big',signed=True) for d in abc)
        print(lo,hi,direct,alt,ceiling,hashlib.sha256(encoded).hexdigest(),flush=True)
        lo = hi
    assert lo == (65568 if quick else 3321930)
    print("PASS through doubled centre 2^%d" % lo)


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['--quick']):
        raise SystemExit('Usage: python3 verify_five.py [--quick]')
    main(bool(sys.argv[1:]))
