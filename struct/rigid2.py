"""RIGIDITY with margin (no (G)): can every colour have >= 3 points in [m, T-m]?  Report max T (cap 12D+20)."""
import sys
from core import Inst
from pysat.card import CardEnc, EncType
def ok(D, T, mg):
    if T - 2*mg + 1 < 3: return False
    I = Inst(50, 3, D, T, G=())
    for k in range(3):
        enc = CardEnc.atleast(lits=[I.F(j,k) for j in range(mg, T-mg+1)], bound=3, top_id=I.top, encoding=EncType.seqcounter)
        I.top = max(I.top, enc.nv)
        for c in enc.clauses: I.S.add_clause(c)
    return I.solve()
mult = float(sys.argv[1])
for D in map(int, sys.argv[2:]):
    mg = int(mult*D); lo, hi = 2*mg, 14*D + 20
    if ok(D, hi, mg): print(f"D={D} margin={mg}: >= {hi} (cap)", flush=True); continue
    while lo < hi:
        mid = (lo + hi + 1)//2
        if ok(D, mid, mg): lo = mid
        else: hi = mid - 1
    print(f"D={D} margin={mg}: max T = {lo} ({lo/D:.2f} D)", flush=True)
