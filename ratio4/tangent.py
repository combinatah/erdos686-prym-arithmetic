"""128-bit reduction using the periods and integration routines of T. Julsgaard."""
from cusp_bounds import verify_677_ratio_four_lattice as j
from flint import arb, ctx, fmpz_mat
from pathlib import Path
import json
if not __debug__: raise RuntimeError("Run without -O")
bits=640
j.check_real_period_identity()
data={s:j.component(s,bits) for s in j.COMPONENTS}
ctx.prec=800
logs=j.normalized_logs(data,bits)
assert all(abs(v)<2 for pair in logs for v in pair)
def pair(s):
    return tuple(arb(t,2)/2**bits for t in data[s])
p=pair('p')
q=tuple(r-l for r,l in zip(pair('right'),pair('left')))
def original(v):
    return tuple(v[0]*a+v[1]*b for a,b in zip(p,q))
alpha=arb(4).root(5)
def nearest(a):
    n=(a+arb(1)/2).floor().unique_fmpz()
    assert n is not None and abs(a-n)<arb(1)/2
    return int(n)
def make_row(i,v):
    a,b=v
    return [int(i==k) for k in range(6)]+[nearest(2**256*a),nearest(2**512*(b-alpha*a))]
M=fmpz_mat([make_row(i,v) for i,v in enumerate([*map(original,logs),p,q])])
B,T=M.lll(transform=True)
assert T*M==B and abs(T.det())==1
G=B*B.transpose()
last=1
exponents=[]
for n in range(1,9):
    det=int(fmpz_mat([[G[i,k] for k in range(n)] for i in range(n)]).det())
    assert det>=last*2**(2*95)
    exponents.append(((det//last).bit_length()-1)//2)
    last=det
print('Lower exponents for Gram-Schmidt lengths',exponents)
if Path("certificate.json").exists():
    assert json.loads(Path("certificate.json").read_text())["M"]==[[int(x) for x in r] for r in M.tolist()]
    print("Regenerated matrix matches the stored certificate.")
else:
    Path('certificate.json').write_text(json.dumps(dict(M=M.tolist(),T=T.tolist()),default=int,indent=1)+'\n')
