"""No dependencies. Check the last 128 bits with five residue tables."""
if not __debug__: raise RuntimeError('Run without -O')
def P(t):
    return t*(t*t-1)*(t*t-4)
assert all(P(x)!=4*P(y) for y in range(3,8) for x in range(y+1,2*y))
primes=(283,383,239,307,47)
squares=[{x*x%l for x in range(l)} for l in primes]
hits=[0]*len(primes)
a,b,c,d=1,1,2,1
steps=0
while b+d<=2**128:
    assert b*c-a*d==1 and a**5<4*b**5 and c**5>4*d**5
    p,q=a+c,b+d
    steps+=1
    A=p**5-4*q**5
    assert A
    if A>0:
        c,d=p,q
        continue
    a,b=p,q
    delta=25*(p**3-4*q**3)**2-16*A*(p-4*q)
    assert delta==9*p**6+64*p**5*q-200*p**3*q**3+64*p*q**5+144*q**6
    for i,l in enumerate(primes):
        if delta%l not in squares[i]:
            hits[i]+=1
            break
    else:
        raise AssertionError((p,q))
assert steps==526 and hits==[181,76,32,15,5]
print(steps,'mediants,',sum(hits),'lower fractions. First exclusions',dict(zip(primes,hits)))
