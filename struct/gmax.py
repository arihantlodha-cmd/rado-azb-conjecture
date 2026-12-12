"""Max T for the local instance with D-structure and (G) only for w in Gset. Usage: gmax.py a b Gset(comma, or 'all') D..."""
import sys, time
from core import Inst
a, b = int(sys.argv[1]), int(sys.argv[2])
def gset(T): return tuple(range(1, T//b + 1)) if sys.argv[3] == 'all' else tuple(map(int, sys.argv[3].split(',')))
for D in map(int, sys.argv[4:]):
    t0 = time.time(); lo, hi = D, 6*D + 6*a
    ok = lambda T: Inst(a, b, D, T, G=gset(T)).solve()
    if ok(hi): print(f"a={a} b={b} G={sys.argv[3]} D={D}: max T >= {hi}"); continue
    while lo < hi:
        mid = (lo + hi + 1)//2
        if ok(mid): lo = mid
        else: hi = mid - 1
    print(f"a={a} b={b} G={sys.argv[3]} D={D}: max T = {lo}  (D+2a+8 = {D+2*a+8})  {time.time()-t0:.0f}s", flush=True)
