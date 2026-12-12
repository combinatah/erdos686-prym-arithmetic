"""Generate approximations. All rounding is certified separately in search.cpp."""
from flint import arb, ctx
for k in range(3,1025):
    b = max(1024,k*(4+(k-1).bit_length())+4)
    ctx.prec = 2*b+100
    a = (arb(4).root(k)*2**(2*b+4)).ceil().unique_fmpz()
    assert a is not None
    print(k,hex(int(a))[2:])
