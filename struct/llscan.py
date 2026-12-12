"""Light lemma scan: for T >= 4D, is min(|A_0 ∩ [2,T-2]|, |A_1 ∩ [2,T-2]|) <= 2 ? (SAT for >= 3 means counterexample)"""
import sys, time
from core import Inst
from pysat.card import CardEnc, EncType
def bad(D, T, m=2):
    I = Inst(50, 3, D, T, G=()); top = I.top
    for c in (0, 1):
        enc = CardEnc.atleast(lits=[I.F(j,c) for j in range(m, T-m+1)], bound=3, top_id=top, encoding=EncType.seqcounter)
        top = max(top, enc.nv)
        for cl in enc.clauses: I.S.add_clause(cl)
    return I.solve()
for D in map(int, sys.argv[1:]):
    t0 = time.time(); fails = [T for T in range(4*D, 10*D + 1, max(1, D//3)) if bad(D, T)]
    print(f"D={D}: T in [4D,10D] step {max(1,D//3)}: counterexamples at T={fails} ({time.time()-t0:.0f}s)", flush=True)
