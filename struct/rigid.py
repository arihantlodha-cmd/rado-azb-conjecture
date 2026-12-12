"""RIGIDITY (no (G)): max T such that every colour has >= 3 points in [1,T-1]."""
import sys
from core import Inst
from pysat.card import CardEnc, EncType
def ok(D, T, m=3):
    I = Inst(50, 3, D, T, G=())
    for k in range(3):
        enc = CardEnc.atleast(lits=[I.F(j,k) for j in range(1, T)], bound=m, top_id=I.top, encoding=EncType.seqcounter)
        I.top = max(I.top, enc.nv)
        for c in enc.clauses: I.S.add_clause(c)
    r = I.solve(); return r, (I.f if r else None)
for D in map(int, sys.argv[1:]):
    lo, hi = D, 12*D + 20
    if ok(D, hi)[0]: print(f"D={D}: >= {hi}", flush=True); continue
    while lo < hi:
        mid = (lo + hi + 1)//2
        if ok(D, mid)[0]: lo = mid
        else: hi = mid - 1
    r, f = ok(D, lo)
    print(f"D={D}: max T = {lo} ({lo/D:.2f} D)  f = {''.join(map(str, f)) if f else '-'}", flush=True)
