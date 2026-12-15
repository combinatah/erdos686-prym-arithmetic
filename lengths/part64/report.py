"""Join independently checked lower and upper windows and audit the index sets."""
import sys
import hashlib
from pathlib import Path


def need(x):
    if not x:
        raise ValueError("summary or coverage mismatch")


def read(file, keys, tag="CHECK"):
    rows = {}
    for line in file.read_text().splitlines():
        label, *entries = line.split()
        need(label == tag and len(entries)==4)
        k,first,last,count = map(int, entries)
        need(k not in rows and 0 < first and count > 0)
        rows[k] = first,last,count
    need(list(rows) == list(keys))
    return rows


def main(folder):
    all_k = range(5,16385)
    extra = [2**i for i in range(15,21)]
    evens = range(6,16385,2)
    odds = range(5,16384,2)
    low = read(folder/'vl64.txt', all_k)
    low.update(read(folder/'vlp64.txt', extra))
    gen = read(folder/'ver_l.txt', all_k, "OK")
    gen.update(read(folder/'ver_lp.txt', extra, "OK"))
    need(low == gen)
    counts = [0,0,0]
    for name, ks, file in [('even',evens,'e'),('odd',odds,'o'),('additional powers',extra,'p')]:
        upper = read(folder/('ver_'+file+'.txt'), ks)
        records = []
        for k in ks:
            first,mid,x = low[k]
            lo,hi,y = upper[k]
            b = (k-1).bit_length()
            need(first*5 >= 6*k*k and first < 1<<mid)
            need(mid == 3*b+32 and lo<=mid and hi>lo)
            if k%2:
                need(hi == 65536)
            else:
                nu = 1+(k%4==0)
                need(hi == max(3*b+48,(k+1+(k//2+nu-1)*b+nu-1)//nu))
            records.append([k,first,mid,x,lo,hi,y])
        result = [len(ks),sum(r[3] for r in records),sum(r[6] for r in records)]
        counts = [a+b for a,b in zip(counts,result)]
        print(name, *result, 'max upper exponent', max(r[5] for r in records))
        norm = ''.join(' '.join(map(str,r))+'\n' for r in records)
        print('summary sha256', hashlib.sha256(norm.encode('ascii')).hexdigest())
    print('total lengths, lower rows, upper rows', *counts)
    print('verified intervals', sum(counts[1:]))


if __name__=='__main__':
    main(Path(sys.argv[1]))
