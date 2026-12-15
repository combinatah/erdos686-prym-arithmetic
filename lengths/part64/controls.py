"""Negative tests for both replay programs. Usage: python3 controls.py BIN_DIR"""
from pathlib import Path
import subprocess as sp
import sys


def need(ok):
    if not ok:
        raise RuntimeError("unexpected verifier response")


def check(cmd, data, accept):
    p = sp.run(cmd, input=data, text=True, capture_output=True)
    need(p.returncode == (0 if accept else 1))
    if accept:
        need(p.stdout.startswith("CHECK 6 "))
    else:
        need("invalid" in p.stderr)


folder = Path(sys.argv[1]).resolve()
args = ['6','6','1','0']
lines = sp.check_output([str(folder/'upper'),*args,'1'],text=True).splitlines()
cmd = [str(folder/'replay_upper'),*args]
check(cmd, '\n'.join(lines), True)
for j, pos, val in [(0,3,"1"),(1,2,"30"),(-1,4,"0")]:
    changed = lines.copy()
    line = changed[j].split()
    line[pos]=val
    changed[j]=' '.join(line)
    check(cmd, '\n'.join(changed), False)
changed = lines.copy()
changed[1]=' '.join(lines[1].split()[:4]+['0','0','0'])
check(cmd, '\n'.join(changed), False)
check(cmd, '\n'.join(lines[:-1]), False)
check(cmd, '\n'.join(lines+['EXTRA']), False)
from lower import generate
L,rows=generate(6)
data = [6,L,len(rows)] + [z for r in rows for z in r]
cmd=[sys.executable, str(Path(__file__).with_name('replay_lower.py')),'6','6','1']
check(cmd, ' '.join(map(str,data)), True)
for pos in [1,2,3]:
    bad=data.copy()
    bad[pos]=0
    check(cmd, ' '.join(map(str,bad)), False)
bad=data.copy()
bad[4:7]=[0,0,0]
check(cmd, ' '.join(map(str,bad)), False)
print('Controls passed. 2 genuine streams accepted and 10 altered streams rejected.')
