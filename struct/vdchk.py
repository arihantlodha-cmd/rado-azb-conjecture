"""Dense case VD(c): every window of c*D positions contains all three colours. Max T (monotone, so one SAT call per T)."""
import sys, time
from core import Inst
def ok(D, T, w):
    I = Inst(50, 3, D, T, G=())
    for s in range(0, T + 2 - w):
        for k in range(3): I.S.add_clause([I.F(j,k) for j in range(s, s+w)])
    return I.solve()
c = int(sys.argv[1])
for D in map(int, sys.argv[2:]):
    w = c*D; t0 = time.time()
    lo, hi = w - 1, 4*w
    if ok(D, hi, w): print(f"D={D} w={w}: >= {hi}", flush=True); continue
    while lo < hi:
        mid = (lo + hi + 1)//2
        if ok(D, mid, w): lo = mid
        else: hi = mid - 1
    print(f"D={D} window {w}: max T = {lo} ({lo/w:.2f} w)  {time.time()-t0:.0f}s", flush=True)
