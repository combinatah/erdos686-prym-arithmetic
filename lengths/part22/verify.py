"""Exact verification; generator is not part of the mathematical trust boundary."""
import sys,json,hashlib,subprocess,tempfile,argparse
from pathlib import Path
from math import comb,gcd
sys.set_int_max_str_digits(0)
assert __debug__, "Run without -O"
ROOT=Path(__file__).resolve().parent
D=24; ORDER=110; CAPS={1:571,2:746}

def coefficients(i):
 c=[1]
 for l in range(1,6):
  q=[0]*(len(c)+1)
  for j,v in enumerate(c):q[j]+=(l-i)*v;q[j+1]+=v
  c=q
 return c

def mul(a,b,N):
 c=[0]*N
 for i,x in enumerate(a[:N]):
  if x:
   for j,y in enumerate(b[:N-i]):
    if y:c[i+j]+=x*y
 return c

def matrix(i):
 mon=[(s,t) for s in range(5) for t in range(D+1-s)]
 c,b=coefficients(i),coefficients(3);A=c[1];U=[0]*ORDER
 for n in range(1,ORDER):
  z=0;power=U
  for s in range(2,6):
   power=mul(power,U,n+1);z+=c[s]*A**(s-2)*power[n]
  U[n]=(4*b[n]*A**(2*n-2) if n<=5 else 0)-z
 up=[[1]+[0]*(ORDER-1)]
 for s in range(1,5):up.append(mul(up[-1],[A*z for z in U],ORDER))
 M=[]
 for n in range(ORDER):
  r=[up[s][n-t]*A**(2*t) if n>=t else 0 for s,t in mon];g=gcd(*r)
  M.append([v//g if g else 0 for v in r])
 return mon,M

def transform(rows,abcd):
 a,b,c,d=abcd
 H=[[0]*(n+1) for n in range(len(rows)+len(rows[0]))]
 for s,row in enumerate(rows):
  for t,z in enumerate(row):
   if not z:continue
   for l in range(s+1):
    for m in range(t+1):H[s+t][l+m]+=z*comb(s,l)*comb(t,m)*a**l*b**(s-l)*c**m*d**(t-m)
 return H

def local_multiplier(i,rows,order):
 abcd=(1,2,1,3) if i==1 else (-3,8,1,-3)
 assert abcd[0]*abcd[3]-abcd[1]*abcd[2]==1
 B=transform(rows,abcd)
 f=[[0]*6 for _ in range(6)]
 for j,c in enumerate(coefficients(i)):f[j][0]=c
 for j,c in [(1,-16),(3,20),(5,-4)]:f[0][j]=c
 F=transform(f,abcd);d=F[1][1];assert F[0]==[0] and F[1][0]==0 and d>0
 den=1;qs=[]
 for n in range(1,order):
  r=[den*(B[n][j] if n<len(B) else 0) for j in range(n+1)]
  for h in range(2,min(n,5)+1):
   for j,fj in enumerate(F[h]):
    for l,ql in enumerate(qs[n-h]):r[j+l]-=fj*ql
  assert r[0]==0
  g=gcd(d,*r[1:]);fac=d//g;den*=fac
  if fac>1:qs=[[fac*q for q in row] for row in qs]
  qs.append([v//g for v in r[1:]])
 # Reconstruct and check every coefficient of the final identity.
 for n in range(order):
  hpoly=[0]*(n+1)
  for h in range(1,min(n,5)+1):
   for j,fj in enumerate(F[h]):
    for l,ql in enumerate(qs[n-h]):hpoly[j+l]+=fj*ql
  assert hpoly==[den*(B[n][j] if n<len(B) else 0) for j in range(n+1)]
 assert den>0 and den&(den-1)==0
 return den

def box(rows,D,den):
 Q=10**50;H=10**100;low,high=Q,2*Q
 while high-low>1:
  m=(low+high)//2
  if m**5<4*Q**5:low=m
  else:high=m
 assert low**5<4*Q**5<high**5 and (4*Q**5-low**5)*H**2>20*Q**5 and H>=2*Q
 L,U=low-1,high+1;S=Q**4*H**D;lo=hi=0
 for s,row in enumerate(rows):
  for t,c in enumerate(row):
   b=U**s*Q**(4-s)*H**(s+t)
   if s+t==D:
    a=L**s*Q**(4-s)*H**D
    lo+=c*(a if c>=0 else b);hi+=c*(b if c>=0 else a)
   else:lo-=abs(c)*b;hi+=abs(c)*b
 assert lo>0 or hi<0
 M=den*max(abs(lo),abs(hi));cap=0;T=S
 while T<=M:T*=10;cap+=1
 assert M<10**cap*S
 return cap,'+' if lo>0 else '-'

def check(path,i):
 raw=path.read_bytes();z=json.loads(raw);rows=[list(map(int,r)) for r in z['rows']]
 assert (z['i'],z['D'],z['a'])==(i,D,ORDER)
 assert [len(r) for r in rows]==[25,24,23,22,21]
 den=local_multiplier(i,rows,ORDER);cap,sign=box(rows,D,den)
 assert den==2**z['den_power'] and cap==z['cap']<=CAPS[i] and sign==z['sign']
 print('verified',i,'cap',cap,'multiplier',den.bit_length()-1,'sha256',hashlib.sha256(raw).hexdigest(),flush=True)

def generate(out):
 out.mkdir(parents=True,exist_ok=True)
 with tempfile.TemporaryDirectory() as td:
  tmp=Path(td)
  for name in ('rref','saturated_lll'):
   subprocess.run(['g++','-O3','-std=c++17',str(ROOT/(name+'.cpp')),'-lgmpxx','-lgmp','-o',str(tmp/name)],check=True)
  for i in (1,2):
   mon,M=matrix(i);mat=tmp/'matrix';rr=tmp/'rref.txt';basis=tmp/'basis'
   mat.write_text(f'{ORDER} {len(mon)}\n'+'\n'.join(' '.join(map(str,r)) for r in M)+'\n')
   with mat.open() as a,rr.open('w') as b:subprocess.run([str(tmp/'rref')],stdin=a,stdout=b,check=True)
   with rr.open() as a,basis.open('w') as b:subprocess.run([str(tmp/'saturated_lll')],stdin=a,stdout=b,check=True)
   ans=[]
   for j,line in enumerate(basis.read_text().splitlines()):
    v=list(map(int,line.split()))
    assert len(v)==115 and gcd(*v)==1 and all(sum(x*y for x,y in zip(r,v))==0 for r in M)
    rows=[[v[l] for l,(s,t) in enumerate(mon) if s==r] for r in range(5)]
    den=local_multiplier(i,rows,ORDER);cap,sign=box(rows,D,den)
    ans.append((cap,j,rows,den,sign))
   cap,j,rows,den,sign=min(ans)
   z={'i':i,'D':D,'a':ORDER,'row':j,'den_power':den.bit_length()-1,'cap':cap,'sign':sign,'rows':[[str(c) for c in r] for r in rows]}
   p=out/f'strong_{i}_24_110.json';p.write_text(json.dumps(z,sort_keys=True,separators=(',',':')));check(p,i)

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--generate',action='store_true');p.add_argument('--directory',type=Path,default=ROOT/'generated');args=p.parse_args()
 if args.generate:generate(args.directory)
 else:
  for i in (1,2):check(args.directory/f'strong_{i}_24_110.json',i)
 assert 10**4202>54**2310
 print('All exact checks passed.')
