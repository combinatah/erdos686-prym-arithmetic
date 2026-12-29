"""Audit the recorded outputs. This is NOT a substitute for regenerating them.
Run the checks in README.md first to re-prove the computational parts.
No third-party dependencies are used in this file.
"""
import pathlib,re
from fractions import Fraction as Q
from rankcheck import require, tests
HERE=pathlib.Path(__file__).resolve().parent
def lines(path):
    return (HERE/path).read_text(encoding="utf-8").strip().splitlines()
for prime,path in [(631,'ranks.log'),(953,'ranks953.log')]:
    log=lines(path)
    require(log[0].startswith('prime '+str(prime)+' roots '),'prime')
    require(len(log)==18 and log[-1]=='PASS','rank log')
    for (a,b,d,U),line in zip(tests,log[2:-1]):
        aa,bb,dd,e,rows,cols,rank,margin=line.split()
        require((a,b,d,len(U)-1)==tuple(map(int,(aa,bb,dd,e))),'test')
        require(int(rank)==int(rows)==7*sum(U)+len(U)<=int(cols),'rank')
        require(Q(margin)>=Q(1,20),'exponent')
cross=lines('ranks1009.log')
require(len(cross)==16 and cross[-1]=='PASS','cross length')
for (a,b,d,U),line in zip(tests,cross):
    require(line==' '.join(map(str,(1009,a,b,d,U,7*sum(U)+len(U)))),'cross check')
print('PASS: 15 exact ranks in each of three runs')
pref=lines('prefix.log')
require(pref[0]=='PASS 16 <= y < 2^65, exact pairs 4071','prefix')
nextlo=66
for line in pref[2:-1]:
    lo,hi,d,e=map(int,line.split())
    require(lo==nextlo<hi and d>e,'prefix quadratic bands')
    nextlo=hi
require(nextlo==32770 and len(pref)==14 and pref[-1]=='PASS through y=2^32769','prefix coverage')
require(4*4**7<5**7 and Q(14*29**2,29**2-9)<15,'prefix small estimates')
require(16*(4*40+4)<17150 and Q(5,4)*(15+8+Q(9,2))<40,'prefix errors')
log=lines('run45.log')
nextlo=65536
for line in log[1:-1]:
    lo,hi,k,m,bits,err,tag=line.split()
    lo,hi,k,m,bits,err=map(int,(lo,hi,k,m,bits,err))
    rho=Q(k,1000)
    require(nextlo==lo<hi and Q(5,7)<rho<1,'continuity')
    require(lo*(rho/5-Q(1,7))**2>625*rho/5,'Habegger')
    require(m-rho*hi>=399 and (2-rho)*lo-m>=399,'margin')
    require(m-255<=bits<=m+256 and err<=256-m,'log bounds')
    require(re.fullmatch('[a-f0-9]{16}',tag),'tag')
    nextlo=hi
require(2**5*8*6*14400<2**25,'height constant')
require(nextlo==268435458 and len(log)==22 and log[-1]=='PASS through U=2^268435458','U cutoff')
require(nextlo>=2*2**27 and (2**27)>2**24,'cutoff comparison')
print('PASS: prefix and 20 U bands. Lower bound on log2(y) exceeds 2^27')
K=Q(99,50)
d0=2000000
require((Q(7,16000)-Q(100,d0))/2>=Q(3,16000),'corollary dimension')
require(Q(3*640000,16000)>14*Q(81,10),'corollary box')
require(1-Q(1,16000)-K/2>Q(99,10000),'corollary first margin')
require((4-K)*Q(d0-1,2*d0)-1>Q(99,10000),'corollary second margin')
require((Q(99,10000)-Q(77,16000))*2**27>640100,'corollary error')
require(K*d0/2==1980000 and 4/K==Q(200,99),'corollary powers')
print('PASS: scalar constants in the optional 200/99 corollary')
# The following are supplementary to the paper. These are log checks only.
sweep=lines("all.log")
require(sweep[2]=='PASS: k=7 parameters','parameters')
require(sweep[-2]=='lengths, lower bands, upper bands, cut tests','trailer')
data=[line.split('\t') for line in sweep[3:-2]]
keys=list(range(5,1024,2))+list(range(32770,36001,2))
require([int(row[0]) for row in data]==keys,'length coverage')
for k,row in zip(keys,data):
    require(len(row)==5 and re.fullmatch('[a-f0-9]{64}',row[4]),'digest')
    require(int(row[3])==(k//2 if k%2 else 0) and min(map(int,row[1:3]))>0,'counts')
counts=[len(data)]+[sum(int(r[i]) for r in data) for i in (1,2,3)]
require(counts==list(map(int,sweep[-1].split())),'totals')
for parity in (0,1):
    rr=[row for k,row in zip(keys,data) if k%2==parity]
    print('odd' if parity else 'even',len(rr),'lengths. Lower, upper, cuts',*[sum(int(r[i]) for r in rr) for i in (1,2,3)])
print('PASS: supplementary sweep',*counts)
