"""VD(w) with w = c1*D + c0: every window of w positions has all 3 colours. Max T. Usage: vdw.py c1 c0 D..."""
import sys, time
from core import Inst
def ok(D, T, w):
    I = Inst(50, 3, D, T, G=())
    for s in range(0, T + 2 - w):
        for k in range(3): I.S.add_clause([I.F(j,k) for j in range(s, s+w)])
    return I.solve()
c1, c0 = int(sys.argv[1]), int(sys.argv[2])
for D in map(int, sys.argv[3:]):
    w = c1*D + c0; t0 = time.time()
    lo, hi = w - 1, 5*w
    if ok(D, hi, w): print(f"D={D} w={w}: >= {hi}", flush=True); continue
    while lo < hi:
        mid = (lo + hi + 1)//2
        if ok(D, mid, w): lo = mid
        else: hi = mid - 1
    print(f"D={D} w={w}: max T = {lo} ({lo/w:.2f} w, {lo/D:.1f} D)  {time.time()-t0:.0f}s", flush=True)
