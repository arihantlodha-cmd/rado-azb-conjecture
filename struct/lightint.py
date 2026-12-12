"""Max of min(|A_0 ∩ [m,T-m]|, |A_1 ∩ [m,T-m]|) over all valid configurations (no window condition). Usage: lightint.py D T m..."""
import sys
from core import Inst
from pysat.card import CardEnc, EncType
D, T = int(sys.argv[1]), int(sys.argv[2])
def sat(k, m):
    I = Inst(50, 3, D, T, G=()); top = I.top
    for c in (0, 1):
        enc = CardEnc.atleast(lits=[I.F(j,c) for j in range(m, T-m+1)], bound=k, top_id=top, encoding=EncType.seqcounter)
        top = max(top, enc.nv)
        for cl in enc.clauses: I.S.add_clause(cl)
    return I.solve()
for m in map(int, sys.argv[3:]):
    k = 1
    while sat(k, m): k += 1
    print(f"D={D} T={T} margin {m}: max interior min = {k-1}", flush=True)
