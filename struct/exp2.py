"""Without (G) (or with G=1,2 via flag), max T such that every h-window of f has all 3 colours."""
import sys
from core import Inst
def ok(D, T, h, G):
    I = Inst(int(sys.argv[1]), 3, D, T, G=G)
    for s in range(0, T + 2 - h):
        for k in range(3): I.S.add_clause([I.F(j,k) for j in range(s, s+h)])
    return I.solve()
def maxT(D, h, G, hi):
    lo = h - 1
    while lo < hi:
        mid = (lo + hi + 1)//2
        if ok(D, mid, h, G): lo = mid
        else: hi = mid - 1
    return lo
a = int(sys.argv[1]); G = () if sys.argv[2] == '0' else (1, 2)
for D in (3, 5, 10, 20):
    print(f"a={a} G={G} D={D}:", ' '.join(f"h={h}:{maxT(D, h, G, 160)}" for h in (6, 10, 15, 20, 30)), flush=True)
