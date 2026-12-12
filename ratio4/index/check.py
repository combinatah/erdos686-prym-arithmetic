"""Exact saturation check. Run from ratio4 with python index/check.py."""
from pathlib import Path
import sys
import json
import subprocess
import tempfile
from math import prod, gcd
from fractions import Fraction as Q
from itertools import permutations

if not __debug__:
    raise RuntimeError("Run without -O")
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from height import F, E, u
import local

def normalize(a):
    g = gcd(*a)
    assert g
    if next(x for x in a if x)<0:
        g = -g
    return tuple(x//g for x in a)

def step(k):
    mons = [prod(x**a for x,a in zip(k,e)) for e in E]
    b = [sum(x*y for x,y in zip(row,mons)) for row in F]
    assert b[0]==0
    return normalize(b[1:])

def interval(k):
    # Ordinary naive height differs from the canonical one by [-12,13].
    for _ in range(6):
        k = step(k)
    b = max(map(abs,k)).bit_length()
    return Q(b-14,4096), Q(b+12,4096)

def det(a):
    n = len(a)
    return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
               *prod(a[i][p[i]] for i in range(n)) for p in permutations(range(n)))

def pairing(pairs):
    assert set(pairs)=={(i,j) for i in range(1,6) for j in range(i,6)}
    heights = {ij:interval(k) for ij,k in pairs.items()}
    trace = sum(heights[i,i][1] for i in range(1,6))
    print("Trace upper bound:",trace)
    assert trace<8
    mid = [[0]*5 for _ in range(5)]
    for (i,j),(a,b) in heights.items():
        if i!=j:
            a = (a-heights[i,i][1]-heights[j,j][1])/2
            b = (b-heights[i,i][0]-heights[j,j][0])/2
        mid[i-1][j-1] = mid[j-1][i-1] = (a+b)/2
        assert (b-a)/2 <= Q(20,4096)
    for i in range(5):
        mid[i][i] -= Q(100,4096)+Q(1,4)
    assert all(det([row[:n] for row in mid[:n]])>0 for n in range(1,6))
    print("Height pairing strictly above Id/4")

def box():
    with tempfile.TemporaryDirectory() as tmp:
        path = str(Path(tmp)/'box')
        subprocess.run(['c++','-O3','-std=c++17','index/box.cpp','-o',path],check=True)
        data = subprocess.check_output([path],input=' '.join(map(str,F[0])),text=True)
    rows = [tuple(map(int,line.split())) for line in data.splitlines()]
    assert len(set(rows))==len(rows)==537 and all(normalize(k)==k for k in rows)
    return rows

def survivors(rows):
    current = {k:k for k in rows}
    for n in range(1,5):
        updated = {}
        for k,v in current.items():
            w = step(v)
            if all(abs(x)<=a*30*2**(2*4**n) for x,a in zip(w,u)):
                updated[k] = w
        current = updated
        print("After",n,"doublings:",len(current))
    return set(current)

def main():
    assert max(sum(map(abs,row)) for row in F[1:]) < 2**36
    assert local.run()==[175687,1444,4031]
    data = subprocess.check_output(['gp','-fq','-s','256M','index/witnesses.gp'],
                                   stdin=subprocess.DEVNULL,text=True)
    lines = [json.loads(line) for line in data.splitlines()]
    assert len(lines)==25 and lines.pop()==[2,1]
    print("Original determinant 2. Corrected determinant 1.")
    pairing({(i,j):k for i,j,k in lines[:15]})
    rows = survivors(box())
    rows.remove((0,0,0,1))
    assert len(rows)==9
    witnesses = {normalize(k):v for v,k in lines[15:]}
    assert len(witnesses)==9
    realized = set()
    for k in sorted(rows):
        image = step(step(k))
        v = witnesses[image]
        realized.add(image)
        lo,hi = interval(k)
        assert 0<lo<hi<2
        print(k, 'matches up to sign',v,'height in',str(lo),str(hi))
    assert len(realized)==9
    print("All representatives verified. Saturation index 1.")
if __name__=='__main__':
    main()
