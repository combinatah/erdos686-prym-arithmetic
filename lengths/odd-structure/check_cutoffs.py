"""Exact checks of constants only; not a replay of the original search."""
def cutoff(k):
    D = 3*k
    N = 7*k*k
    M = 8*(16*k**3)**D
    U = (4*N*M)**2
    V = 2*(N*U)**2*(6*k)**(2*D)
    return k*V.bit_length()+3

recorded = {3:1347, 7:9397, 17:69465, 31:264030,
            51:790299, 101:3512480, 127:5774185}
for k in range(3,128,2):
    H = cutoff(k)
    assert H >= ((64*k)**(5*k*k)).bit_length()
    if k in recorded:
        assert H == recorded[k]
assert 2**13-2 == 8190
print("All 63 cutoff dominance checks, seven tabulated values, and subset count passed.")
