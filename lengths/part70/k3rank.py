"""k = 3: F_3(m) = s^2 F_3(n) <=> x^3 - x = s^2 (y^3 - y), x = m+2, y = n+2.
The plane cubic C_s has the 9 points with x, y in {-1,0,1} (plus (s^(2/3):1:0) if s is a cube).
C_s(Q) is in bijection with E_s(Q), E_s its Jacobian (C_s has a rational point).
If ellrank gives rank upper bound 0 and #E_s(Q)_tors equals the number of trivial points,
then C_s has no other rational points, so s^2 is not a k=3 ratio.
Usage: python3 k3rank.py SMIN SMAX"""
import sys, cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9, silent=True)
smin, smax = map(int, sys.argv[1:])
for s in range(smin, smax+1):
    N = s*s
    E = pari.ellinit(pari(f"ellfromeqn(x^3 - x - {N}*(y^3 - y))"))
    E = pari.ellminimalmodel(E)
    r = pari.ellrank(E)              # [lower, upper, ...]
    lo, hi = int(r[0]), int(r[1])
    tors = int(pari.elltors(E)[0])
    cube = round(N ** (1/3)) ** 3 == N
    trivial = 9 + (1 if cube else 0)
    cond = pari.ellglobalred(E)[0]
    verdict = "NO k=3 representation (rank 0, only trivial points)" if hi == 0 and tors == trivial else \
              ("rank 0 but extra torsion: check" if hi == 0 else f"rank in [{lo},{hi}]")
    print(f"s={s:4d} N={N:6d} rank[{lo},{hi}] tors={tors} trivial={trivial} conductor={cond}  {verdict}")
