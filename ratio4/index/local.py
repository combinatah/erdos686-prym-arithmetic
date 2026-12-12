"""Upper bounds on the common divisor in primitive Kummer duplication."""
from collections import Counter
from itertools import product
from height import F, E, d

assert d == 2**28 * 3**6 * 5**6 * 139 * 349
assert [row[0] for row in F] == [0,0,0,0,1]
assert (2**16 * 3**6 * 5**2)**2 * 2**103 < d*d * 30**6

def derivative(poly, j):
    terms = []
    for c, e in poly:
        if e[j]:
            a = list(e)
            a[j] -= 1
            terms.append((c*e[j], a))
    return terms

def evaluate(poly, powers):
    return sum(c*powers[0][a]*powers[1][b]*powers[2][s]*powers[3][t]
               for c,(a,b,s,t) in poly)

forms = [[(c,e) for c,e in zip(row,E) if c] for row in F]
derivatives = [[derivative(poly,j) for j in range(4)] for poly in forms]

def exclude(p,n):
    nodes = Counter()
    def visit(k,h,j):
        # k + h Z_p^4, with coordinate j fixed to one. h is a power of p.
        nodes[h] += 1
        powers = [[1,x,x*x,x**3,x**4] for x in k]
        for i,poly in enumerate(forms):
            v = evaluate(poly,powers)
            if v % h:
                return
            if v % (p**n) == 0:
                continue
            if v % (h*h) == 0:
                continue
            # v has valuation r < 2*ord_p(h). If every linear variation
            # is divisible by p^(r+1), all lifts have that same valuation.
            mod = p
            while v % mod == 0:
                mod *= p
            if all(h*evaluate(derivatives[i][m],powers) % mod == 0
                   for m in range(4) if m!=j):
                return
        if h == p**n:
            raise AssertionError((p,n,k))
        for z in product(range(p),repeat=3):
            digits = list(z)
            digits.insert(j,0)
            visit([x+h*t for x,t in zip(k,digits)],h*p,j)
    for j in range(4):
        for z in product(range(p),repeat=3-j):
            visit([0]*j+[1]+list(z),p,j)
    print('Excluded common divisibility by', p,'^',n,'nodes',sum(nodes.values()))
    return sum(nodes.values())

def run():
    return [exclude(2,17),exclude(3,7),exclude(5,3)]
