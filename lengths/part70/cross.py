"""Second implementation. Work in F_1009[t]/(t^7-4) rather than splitting.
Uses only NumPy for small exact int64 matrix operations."""
from rankcheck import tests
from locate import matrix,rk,P
for a,b,d,U in tests:
    T=matrix(d,len(U)-1,U)
    z=rk(T)
    if z!=T.shape[0]: raise ValueError((a,b,z))
    print(P,a,b,d,U,z,flush=True)
print("PASS")
