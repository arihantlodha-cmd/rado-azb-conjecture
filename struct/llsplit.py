"""Largest T with both 0,1 >= 3 in [2,T-2] when both psi-classes B_0, B_1 have >= s elements in [1,D-1]."""
import sys
from core import Inst
from pysat.card import CardEnc, EncType
def bad(D, T, s, m=2):
    I = Inst(50, 3, D, T, G=()); top = I.top
    for c in (0, 1):
        for lits in ([I.F(j,c) for j in range(m, T-m+1)], [I.P(u,c) for u in range(1, D)]):
            enc = CardEnc.atleast(lits=lits, bound=3 if len(lits) > T - 2*m else s, top_id=top, encoding=EncType.seqcounter)
            top = max(top, enc.nv)
            for cl in enc.clauses: I.S.add_clause(cl)
    return I.solve()
D = int(sys.argv[1])
for s in map(int, sys.argv[2:]):
    sats = [T for T in range(10, 4*D) if bad(D, T, s)]
    print(f"D={D} both psi-classes >= {s} below D: max T = {sats[-1] if sats else None} ({(sats[-1]/D if sats else 0):.2f} D)", flush=True)
