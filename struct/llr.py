"""Is the light colour always r = psi(1)?  Fix psi(1)=0 and ask for >= k points of colour 0 in [m, T-m]."""
import sys, time
from core import Inst
from pysat.card import CardEnc, EncType
def heavy_r(D, T, k=3, m=2):
    I = Inst(50, 3, D, T, G=()); top = I.top
    I.S.add_clause([I.P(1, 0)])
    enc = CardEnc.atleast(lits=[I.F(j,0) for j in range(m, T-m+1)], bound=k, top_id=top, encoding=EncType.seqcounter)
    for cl in enc.clauses: I.S.add_clause(cl)
    return I.solve()
for D in map(int, sys.argv[1:]):
    t0 = time.time()
    mx = max([T for T in range(D+2, 4*D+3) if heavy_r(D, T)], default=None)
    print(f"D={D}: max T with >=3 points of colour psi(1) in [2,T-2]: {mx}  (3D+1={3*D+1}) {time.time()-t0:.0f}s", flush=True)
