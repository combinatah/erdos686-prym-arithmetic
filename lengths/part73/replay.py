from pathlib import Path
import subprocess, sys

if not __debug__:
    raise SystemExit("enable assertions")
EXE=Path("sieve.exe" if sys.platform=="win32" else "sieve").resolve()
assert EXE.is_file()
for p,orders in [(7,list(range(4,10))),(13,[2,3]+list(range(10,30)))]:
    files=[f"m{p}-{i}.bin" for i in orders]
    subprocess.run([sys.executable,"systems.py",str(p),"build"],check=True)
    out=subprocess.run([str(EXE),str(p),*files],check=True,stdout=subprocess.PIPE,text=True)
    print(out.stdout,end="",flush=True)
    assert out.stdout.splitlines()[0]==f"p {p} classes {p**6+p**4+p**2+1}"
    assert len(out.stdout.splitlines())==len(orders)+1
    for i,name,line in zip(orders,files,out.stdout.splitlines()[1:]):
        count={2:188,3:1}.get(i,0)
        assert line==f"{name} {4*i} {5*i-i//2} {4*i+i//2} hits {count}"
    subprocess.run([sys.executable,"systems.py",str(p),"audit"],check=True)
print("PASS all 28 orders")
