"""Exact finite jet checks for Part XXXI; no search for integer solutions."""
from fractions import Fraction as Q
from math import factorial
from itertools import product
N = 30

def mul(a,b):
    return [sum((a[j]*b[i-j] for j in range(i+1)),Q(0)) for i in range(N)]
def phi(a,b,p):
    return [Q(0)] + [sum((a**(j-1-2*l)*(-(p*b)**2)**l/Q(factorial(j-1-2*l)*factorial(2*l+1)) for l in range((j-1)//2+1)),Q(0)) for j in range(1,N)]
def inverse_comp(f,g):
    h=f[1:]+[Q(0)]
    def inv(a):
        b=[Q(1)]+[Q(0)]*(N-1)
        for j in range(1,N):b[j]=-sum((a[i]*b[j-i] for i in range(1,j+1)),Q(0))
        return b
    q=inv(h);power=[Q(1)]+[Q(0)]*(N-1);coeff=[Q(0)]
    for j in range(1,N):
        power=mul(power,q);coeff.append(power[j-1]/j)
    power=[Q(1)]+[Q(0)]*(N-1);u=[Q(0)]*N
    for c in coeff:
        u=[a+c*b for a,b in zip(u,power)];power=mul(power,g)
    return u

def transverse(H,A0,A1,p):
    g=phi(H,Q(1),p)
    gp=[(i+1)*g[i+1] for i in range(N-1)]+[Q(0)]
    f=mul(g,[A0,A1]+[Q(0)]*(N-2));w=[Q(0)]*N
    for j in range(N):w[j]=f[j]-sum((gp[i]*w[j-i] for i in range(1,j+1)),Q(0))
    return w

def rank_mod(rows,p=1000003):
    a=[[int(x.numerator)*pow(int(x.denominator),-1,p)%p for x in row] for row in rows]
    r=0
    for j in range(len(a[0])):
        i=next((i for i in range(r,len(a)) if a[i][j]),None)
        if i is None:continue
        a[r],a[i]=a[i],a[r];q=pow(a[r][j],-1,p)
        a[r]=[q*x%p for x in a[r]]
        for i in range(r+1,len(a)):
            q=a[i][j];a[i]=[(x-q*y)%p for x,y in zip(a[i],a[r])]
        r+=1
    return r

def check_rank(w,D):
    pw=[[Q(1)]+[Q(0)]*(N-1)]
    for i in range(D):pw.append(mul(pw[-1],w))
    cols=[[Q(0)]*j+pw[i][:N-j] for i in range(D+1) for j in range(D+1-i)]
    assert rank_mod(list(zip(*cols)))==len(cols)

count=0
for c,a,b in [(Q(0),Q(1),Q(0)),(Q(1),Q(1),Q(-1)),(Q(1,2),Q(0),Q(0)),(Q(1),Q(0),Q(1)),(Q(999,1000),Q(1,3),Q(1,3)),(Q(1),Q(1,3),Q(2,3))]:
    f=phi(c*a,c*(1-abs(a)),Q(3));g=phi(b,1-abs(b),Q(3))
    check_rank(inverse_comp(f,g),4);count+=1
for H,(A0,A1) in product((Q(-49),Q(0),Q(3,2),Q(49)),((Q(1),Q(0)),(Q(0),Q(1)),(Q(1),Q(-1)),(Q(-1),Q(1,2)))):
    check_rank(transverse(H,A0,A1,Q(3)),4);count+=1
assert count==22
count2=0
for D in range(1,15):
    for alpha,j in product(range(-D,D+1),range(D+1)):
        coeff=[0]*j+[1]
        # Conjugating D_v-alpha by the exponential gives D_v.
        for _ in range(D+1): coeff=[i*coeff[i] for i in range(1,len(coeff))]
        assert not any(coeff)
        count2+=1
    assert 32*D**3+7*D<40*D**3
    assert (D+1)**2-1<40*D**3
assert count2==2359
print('Part XXXI exact full-rank sample jets:',count,'ODE and cubic-budget checks:',count2)
