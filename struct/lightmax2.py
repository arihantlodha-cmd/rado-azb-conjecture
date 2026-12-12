"""Max of min(|A_0|,|A_1|) in VD(w) configurations on [0,T]. Usage: lightmax.py D w T"""
import sys
from core import Inst
from pysat.card import CardEnc, EncType
D, w, T = map(int, sys.argv[1:4]); w = w if w > 0 else T + 2
def sat(k):
    I = Inst(50, 3, D, T, G=())
    for s in range(0, T + 2 - w):
        for c in range(3): I.S.add_clause([I.F(j,c) for j in range(s, s+w)])
    top = I.top
    for c in (0, 1):
        enc = CardEnc.atleast(lits=[I.F(j,c) for j in range(T+1)], bound=k, top_id=top, encoding=EncType.seqcounter)
        top = max(top, enc.nv)
        for cl in enc.clauses: I.S.add_clause(cl)
    r = I.solve(); return r, (I.f if r else None)
lo, hi, best = 1, T//2, None
while lo < hi:
    mid = (lo + hi + 1)//2
    r, f = sat(mid)
    if r: lo, best = mid, f
    else: hi = mid - 1
print(f"D={D} w={w} T={T}: max min(|A0|,|A1|) = {lo}")
if best: print("  f:", "".join(map(str, best)))
