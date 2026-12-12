"""Small-height exhaustive checks of the rational candidate enumerator."""
from verify import candidates, floor_root5
from math import gcd

for H in (10,50,100,500):
    Q=1 << (2*H.bit_length()+4)
    A=floor_root5(4*Q**5)+1
    expected={(a,b) for b in range(1,H+1)
              for a in range(b+1,2*b+3)
              if gcd(a,b)==1 and 0<(A*b-Q*a)*b<2*Q}
    actual=list(candidates(H))
    assert len(actual)==len(set(actual))
    assert set(actual)==expected
    print(H,len(actual),'complete')
