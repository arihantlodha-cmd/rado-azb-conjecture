"""For each m = max(d_0, d_1) (d_k = min psi^{-1}(k)), the largest T <= 4D with both 0,1 >= 3 in [2,T-2]."""
import sys
from core import Inst
from pysat.card import CardEnc, EncType
def sat(D, T, m, marg=2):
    I = Inst(50, 3, D, T, G=()); top = I.top
    for c in (0, 1):
        enc = CardEnc.atleast(lits=[I.F(j,c) for j in range(marg, T-marg+1)], bound=3, top_id=top, encoding=EncType.seqcounter)
        top = max(top, enc.nv)
        for cl in enc.clauses: I.S.add_clause(cl)
    # max(d_0,d_1) = m: both colours appear in [1,m], and one colour is constant on [1,m-1]
    for c in (0, 1): I.S.add_clause([I.P(u, c) for u in range(1, m+1)])
    if m > 1:
        sel = top + 1; top += 1
        for u in range(1, m): I.S.add_clause([-sel, I.P(u, 0)]); I.S.add_clause([sel, I.P(u, 1)])
    return I.solve()
D = int(sys.argv[1])
for m in range(2, D):
    Ts = [T for T in range(2*D, 4*D) if sat(D, T, m)]
    print(f"D={D} m={m}: max T = {Ts[-1] if Ts else '<2D'}", flush=True)
