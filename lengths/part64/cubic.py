"""Finite arithmetic for the length-three argument, in Z[T]/(T^3-2)."""
from itertools import product


def need(x):
    if not x:
        raise ArithmeticError("invalid cubic table")


def mul(v, w):
    a,b,c = v
    x,y,z = w
    return a*x+2*b*z+2*c*y, a*y+b*x+2*c*z, a*z+b*y+c*x


def norm(v):
    a,b,c = v
    return a**3+2*b**3+4*c**3-6*a*b*c


def main():
    one = (1,0,0)
    e, inv = (1,1,1), (-1,1,0)
    need(mul(e,inv)==one)
    units = {v for v in product(range(-2,3),repeat=3) if norm(v)==1}
    need(units=={one,e,inv,mul(inv,inv)})
    need(all((a**3+4*b**3-20)%9 for a,b in product(range(9),repeat=2)))
    need(all((a**3+4*b**3)%5 or (a-b)%5==0
             for a,b in product(range(5),repeat=2)))
    E = one
    for _ in range(10):
        E = mul(E,e)
    need(E==(236845,187984,149203))
    need(tuple(x%31 for x in E)==(5,0,0))
    centers = []
    sols = []
    for d in range(1,61):
        if 60%d or d%4==2 or d==20:
            continue
        v = one
        for p,u in [(3,(1,1,0)),(4,(0,0,1)),(5,(1,0,1))]:
            if d%p==0:
                v=mul(v,u)
        need(norm(v)==d)
        rows = []
        for j in range(10):
            a,t,b = v
            if t%31==0:
                need(t==0)
                q,r = divmod(mul(v,E)[1],31)
                need(r==0 and q%31)
                rows.append((-j, a, b, q%31))
                sols.append((d,a,b))
                if a<0<b and (a+4*b)%d==0:
                    g2 = (a+4*b)//d
                    need(g2==1)
                    centers.append((-a,b))
            v = mul(v,inv)
        print(d, rows)
    need(len(sols)==9 and centers==[(1,1),(3,2)])
    print('Positive centres', centers)


if __name__=='__main__':
    main()
