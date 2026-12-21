"""Independent numerical test of Part LXIV Lemma 1 (expansion of lambda - X/Y).
For each k and real Y >= 6k^2/5 we solve G(X)=4G(Y) on the real branch X>Y with
Newton's method at high precision, then test
  |w*delta - C - D/w| <= k^5/w^2  and  |w*delta^2 - C^2/w| <= k^4/w^2.
We report the worst ratio (actual error)/(claimed bound); it must stay below 1."""
import sys
from mpmath import mp, mpf, log, fsum
mp.dps = 120
def run(k, Ys):
    offs = [2*i-k-1 for i in range(1, k+1)]
    lam = mpf(4)**(mpf(1)/k)
    B2 = mpf(k*k-1)/3; B4 = mpf((k*k-1)*(3*k*k-7))/15
    ell = (lam-1/lam)/2; C = B2*ell
    D = B4/4*(lam-lam**-3) - C*C/(2*lam) - B2*C/lam**2
    logG = lambda T: fsum(log(T-a) for a in offs)
    dlogG = lambda T: fsum(1/(T-a) for a in offs)
    worst1 = worst2 = mpf(0)
    for Y in Ys:
        target = logG(Y) + log(4)
        X = lam*Y - C/Y
        for _ in range(60):
            X -= (logG(X)-target)/dlogG(X)
        w = Y*Y; delta = lam - X/Y
        e1 = abs(w*delta - C - D/w)/(k**5/w**2)
        e2 = abs(w*delta**2 - C*C/w)/(mpf(k)**4/w**2)
        worst1 = max(worst1, e1); worst2 = max(worst2, e2)
        assert X > Y and 0 < delta <= k/w
    return worst1, worst2, C, D
for k in [5,6,7,8,11,16,33,64,101,256,1024,2048]:
    Y0 = mpf(6)*k*k/5
    Ys = [Y0*(mpf(2)**(e/4)) for e in range(0, 40)]
    w1, w2, C, D = run(k, Ys)
    ok = "OK" if w1 < 1 and w2 < 1 and 0 < C <= k/2 and abs(D) <= mpf(3)*k**3/10 else "FAIL"
    print(f"k={k:5d}  max err1/bound={float(w1):.3e}  max err2/bound={float(w2):.3e}  C/k={float(C/k):.4f}  D/k^3={float(D/k**3):.4f}  {ok}")
