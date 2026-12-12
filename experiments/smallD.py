import sys
from math import gcd
from redD import maxlen
b = int(sys.argv[1])
for a in [int(x) for x in sys.argv[2:]]:
    if gcd(a, b) != 1: continue
    M = a*a + a + 1
    vals = {D: maxlen(a, b, D, M + 2*b + 1) for D in range(3, 2*a + 1)}
    w = max(v for v in vals.values() if v)
    print(f"b={b} a={a}: max line positions over D in [3,2a] = {w} (= {w/a:.2f} a)  per D: {[vals[D] for D in range(3, 2*a+1)]}", flush=True)
