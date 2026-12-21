"""Join replayed lower and upper certificates for a set of even lengths, with the
same coverage checks and summary format as lengths/part64/report.py.
Usage: python3 join_report.py FIRST LAST STEP LOWER_REPLAY [LOWER_REPLAY...] -- UPPER_REPLAY [...]"""
import sys, hashlib
def need(x):
    if not x: raise SystemExit("coverage mismatch")
def read(paths):
    rows = {}
    for p in paths:
        for line in open(p):
            tag, *e = line.split()
            need(tag == "CHECK" and len(e) == 4)
            k, a, b, c = map(int, e)
            need(k not in rows and a > 0 and c > 0)
            rows[k] = (a, b, c)
    return rows
args = sys.argv[1:]
first, last, step = map(int, args[:3])
sep = args.index("--")
low, up = read(args[3:sep]), read(args[sep+1:])
ks = list(range(first, last+1, step))
need(set(ks) <= set(low) and sorted(up) == ks)
low = {k: low[k] for k in ks}
recs = []
for k in ks:
    f, mid, x = low[k]; lo, hi, y = up[k]
    b = (k-1).bit_length()
    need(k % 2 == 0)
    need(f*5 >= 6*k*k and f < 1 << mid)          # lower start below every solution, Y > 6k^2/5
    need(mid == 3*b+32 and lo <= mid and hi > lo)  # lower and upper ranges overlap
    nu = 1 + (k % 4 == 0)
    need(nu*hi >= 1+k+(k//2+nu-1)*b)               # upper end passes the Part IX cutoff
    recs.append([k, f, mid, x, lo, hi, y])
norm = ''.join(' '.join(map(str, r))+'\n' for r in recs)
print("lengths", len(ks), "lower rows", sum(r[3] for r in recs), "upper rows", sum(r[6] for r in recs),
      "max upper exponent", max(r[5] for r in recs))
print("summary sha256", hashlib.sha256(norm.encode('ascii')).hexdigest())
