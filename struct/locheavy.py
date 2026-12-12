"""Max k such that some valid configuration on [0,T] has >= k points of colour 0 AND >= k of colour 1 inside [s, s+L-1]."""
import sys, time
from core import Inst
from pysat.card import CardEnc, EncType
def ok(D, T, s, L, k):
    I = Inst(50, 3, D, T, G=()); top = I.top
    for c in (0, 1):
        enc = CardEnc.atleast(lits=[I.F(j,c) for j in range(s, s+L)], bound=k, top_id=top, encoding=EncType.seqcounter)
        top = max(top, enc.nv)
        for cl in enc.clauses: I.S.add_clause(cl)
    return I.solve()
for D in map(int, sys.argv[1:]):
    out = []
    for (T, L) in [(D-1, D), (2*D, D), (3*D, D), (3*D, 2*D)]:
        s = (T + 1 - L)//2; k = 1
        while ok(D, T, s, L, k+1): k += 1
        out.append(f"T={T},L={L}:{k}")
    print(f"D={D}: max min(n0,n1) in a centred window: " + "  ".join(out), flush=True)
