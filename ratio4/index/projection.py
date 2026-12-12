"""Three explicit projections. Recompute enclosures. Run from ratio4."""
import sys
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from fractions import Fraction as Q
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from flint import arb,ctx
from cusp_bounds import verify_677_ratio_four_lattice as j
if not __debug__:
    raise RuntimeError("Run without -O")

U=[[-1,0,-1,2,-6],[0,0,0,0,1],[0,1,-1,1,-1],[-1,2,-4,3,-6],[1,-1,2,-2,4]]

def dist(x):
    n=(x+arb(1)/2).floor().unique_fmpz()
    assert n is not None and abs(x-n)<arb(1)/2
    return abs(x-n)

def enclose(bits):
    with ProcessPoolExecutor(max_workers=4) as pool:
        rows=dict(zip(j.COMPONENTS,pool.map(partial(j.component,bits=bits),j.COMPONENTS)))
    logs=j.normalized_logs(rows,bits)
    def pair(s):
        return tuple(arb(t,2)/2**bits for t in rows[s])
    p=pair('p')
    q=tuple(r-l for r,l in zip(pair('right'),pair('left')))
    return logs,p,q

def small():
    logs,p,q=enclose(384)
    vs=[tuple(sum(U[i][j]*logs[i][k] for i in range(5)) for k in range(2)) for j in range(5)]
    det=p[0]*q[1]-q[0]*p[1]
    alpha=arb(4).root(5)
    for m,n,X,Y,N,E,S,A,B in [
        (15792459440,5546906517,3556,512,207,726,478,41121,23153893345),
        (323727,113663,9,32,14,22296,447,161,474681)]:
        a=(m*q[1]-n*p[1])/det
        b=(n*p[0]-m*q[0])/det
        assert abs(a+alpha*b)<A and abs(b)<B
        assert sum(dist(m*x+n*y)**2 for x,y in vs)*10**12 < E**2
        assert dist(m*logs[5][0]+n*logs[5][1])*1000>S
        assert 4*(3*X+22)<=N*N
        upper = Q(N*E,10**6)+Q(A,8*Y**2)+Q(B,8*Y**4)
        assert upper<Q(S,1000)
        print('Excluded',Y,'<= y < 2^',X,'by',upper,'<',Q(S,1000))

def large():
    logs,p,q=enclose(10100)
    m,n=map(int,Path('index/large.txt').read_text().split())
    assert abs(m)+abs(n)<2**7100
    assert all(dist(m*a+n*b)*2**2820<1 for a,b in logs[:5])
    assert dist(m*logs[5][0]+n*logs[5][1])*4>1
    assert max(sum(abs(t) for t in row) for row in U)<=16
    assert 32**2*(3*2**5601+22)<2**(2*2807)
    assert Q(5,2**13)+Q(96,2**12)<Q(1,4)
    print("Excluded y >= 2^3556 under log(y) < 2^5600")

if __name__=='__main__':
    j.check_real_period_identity()
    small()
    if '--small' not in sys.argv:
        large()
    def P(t):
        return t*(t*t-1)*(t*t-4)
    assert all(P(x)!=4*P(y) for y in range(3,32) for x in range(y+1,2*y))
    print('Checked 3 <= y < 32 directly.')
