"""Window law for every w in [3D-1, 8D]: UNSAT at T = 3w-1."""
import sys, time
from core import Inst
def sat(D, T, w):
    I = Inst(50, 3, D, T, G=())
    for s in range(0, T + 2 - w):
        for k in range(3): I.S.add_clause([I.F(j,k) for j in range(s, s+w)])
    return I.solve()
for D in map(int, sys.argv[1:]):
    bad = []; t0 = time.time()
    for w in range(3*D - 1, 8*D + 1):
        if sat(D, 3*w - 1, w): bad.append(w)
    print(f"D={D} all w in [{3*D-1},{8*D}]: law fails for {bad}  ({time.time()-t0:.0f}s)", flush=True)
