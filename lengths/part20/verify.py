"""Integer-only nonvanishing check for the saved contact polynomials."""
import json
from pathlib import Path
Q=10**9; H=10**10
l=1319507910; L=l-1; U=l+2
def verify():
    assert l**5<4*Q**5<(l+1)**5
    assert (4*Q**5-l**5)*H**2>20*Q**5 and H>=2*Q
    data=json.loads((Path(__file__).resolve().parents[1]/"part11"/"contact69-certificates.json").read_text())
    for z in data:
        rows=[[int(c) for c in row] for row in z["rows"]]
        assert len(rows)==5 and all(len(row)==16-s for s,row in enumerate(rows))
        lower=upper=norm=0
        for s,row in enumerate(rows):
            for t,c in enumerate(row):
                norm+=abs(c)
                hi=U**s*Q**(4-s)*H**(s+t)
                if s+t==15:
                    lo=L**s*Q**(4-s)*H**15
                    lower+=c*(lo if c>=0 else hi)
                    upper+=c*(hi if c>=0 else lo)
                else:
                    # Either original or reflected-and-negated lower terms.
                    lower-=abs(c)*hi
                    upper+=abs(c)*hi
        assert lower<=upper
        assert (lower>0 if z["i"]==1 else upper<0)
        assert norm==int(z["norm"])
        assert 16*abs(int(z["A"]))**138*norm<10**({1:1211,2:1516}[z["i"]])
        den=Q**4*H**15*norm
        print("certificate",z["i"],"sign",("+" if lower>0 else "-"),
              "scaled normalized bounds (rounded outward):",
              lower*10**12//den,-((-upper*10**12)//den))
    assert 2**69*10**(5454+181*69)<10**18000
    print("All integer interval and coefficient-cap checks passed.")
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    verify()
