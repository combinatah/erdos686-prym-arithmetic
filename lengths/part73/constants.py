"""Check the interpolation parameters, cap arithmetic and counts in Part LXXIII."""
from fractions import Fraction as F
from math import comb, isqrt, prod

if not __debug__:
    raise SystemExit("enable assertions")


def interpolate(b,D,t,J,sigma):
    L=2**b
    N=sum(a+c<=D and (a+c)%2==0 for a in range(9) for c in range(D+1))
    assert N==9*D//2-11 and N<2**14 and 3*N<2**16
    slack=(N-8*t)*J-(16+3*D)*8*t-29*4*t*(t-1)
    assert slack>0
    assert 9*(J+14)+14*D<2*L and J+14+D<F(23,100)*L
    g=1-(F(D)+F(23,100))/(2*t)-F(161,L)
    assert g>sigma
    print("bits",L,"N",N,"dimension surplus",N-8*t,"count slack",slack,"g exponent >",sigma)
    return g


def E(k,u):
    return 2**64*u**6*((k*u).bit_length()+1)**5


def cap(k,d):
    old=E(k,k)+4
    if d==1:
        u=(k-1)//2
        assert F(2*u+1,u)*F(k-1,k)==2
        new=2*E(k,u)+32+8*(k-1).bit_length()
    else:
        u=(k+1)//4
        assert F(2*u+1,u)*F(k-2,k)<=2-F(1,k*u)
        new=E(k,u)+6
    assert 32*new<old
    print("length",k,"d",d,"u",u,"old",old,"new",new,"floor ratio",old//new)


if __name__=="__main__":
    assert 5*prod(1+i*i for i in range(1,5))==8500
    for i in range(9):
        v=comb(8,i)
        assert (4*70*v)%70==0 and (4*70*70)%v==0
        assert 4*v<=280
    assert all(840%j==0 for j in range(1,9))
    assert 840*70==58800 and 840**2%58800==0 and 840**2<2**20
    assert F(7,8)**8/8>F(33,32)**8/32
    assert 58800*8960<2**29
    assert F(30,1)*F(5,4)/9*F(64,63)<8
    assert F(5,4)**9>4
    interpolate(24,794,444,3720000,F(1,10))
    interpolate(27,2670,1499,29800000,F(1093,10000))
    saving=(83*F(1093,10000)-9)*2**27/36-F(37,36)*16-F(2,36)
    assert saving>268000 and 8*9*2**8<2**15
    print("log2 abc gain >",int(saving))
    total=0
    for p,orders in [(7,6),(13,22)]:
        assert pow(p,9,27)==1 and pow(p,3,27)!=1
        assert pow(4,6,p)==1 and pow(4,2,p)!=1
        n=p**6+p**4+p**2+1
        assert n*(p**3-p)==p**9-p
        total+=orders*n
        print("prime",p,"orders",orders,"classes",n)
    assert total==107542480
    print("rank tests",total)
    # Check that all residual roots over a ninth root of four are simple.
    # Arithmetic in F_13[T]/(T^9-4), in ascending order of powers.
    def term(i,c):
        v=[-4*c]+[0]*8
        v[i]=c
        return v
    def product(*items):
        z=[1]+[0]*8
        for w in items:
            a=[0]*9
            for i,x in enumerate(z):
                for j,y in enumerate(w):
                    a[(i+j)%9]+=x*y*(4 if i+j>=9 else 1)
            z=[b%13 for b in a]
        return z
    a,b,c,d=[term(j,v) for j,v in [(7,-30),(5,273),(3,-820),(1,576)]]
    disc=[(w-4*x-4*y-27*z+18*t)%13 for w,x,y,z,t in zip(
        product(b,b,c,c),product(a,c,c,c),product(b,b,b,d),product(a,a,d,d),product(a,b,c,d))]
    assert disc==[7,4,12,4,1,9,1,9,9]
    print("residual discriminant mod 13",disc)
    for d in (1,2):
        for k in range(3 if d==1 else 7,10000,2):
            if d==2 and 12*isqrt((k*k-1)//12)**2!=k*k-1:
                continue
            if k in (3,7,9,11,97,1351):
                cap(k,d)
    print("PASS")
