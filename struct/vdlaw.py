"""Window law: for w >= w_min, every w-window 3-coloured => T <= 3w-2. Checks UNSAT at T = 3w-1 (monotone in T)."""
import sys, time
from core import Inst
def sat(D, T, w):
    I = Inst(50, 3, D, T, G=())
    for s in range(0, T + 2 - w):
        for k in range(3): I.S.add_clause([I.F(j,k) for j in range(s, s+w)])
    return I.solve()
mode = sys.argv[1]
for D in map(int, sys.argv[2:]):
    ws = range(max(2, (2*D)//3 - 1), 3*D + 1) if mode == 'low' else sorted({3*D-1, 3*D, 4*D, 6*D, 8*D})
    bad = []; t0 = time.time()
    for w in ws:
        if sat(D, 3*w - 1, w): bad.append(w)
    print(f"D={D} {mode}: law fails for w in {bad}  ({time.time()-t0:.0f}s)", flush=True)
