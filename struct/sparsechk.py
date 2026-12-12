"""Sanity check of the sparse rigidity theorem (no (G)): if f misses colour z on some window of 5D positions,
then z occurs at most twice in [3D+1, T-3D-1]. SAT search for a counterexample, window placed at s."""
import sys
from core import Inst
from pysat.card import CardEnc, EncType
def bad(D, T, s, z):
    I = Inst(50, 3, D, T, G=())
    for j in range(s, s + 5*D): I.S.add_clause([-I.F(j, z)])
    lits = [I.F(j, z) for j in range(3*D + 1, T - 3*D)]
    if len(lits) < 3: return False
    enc = CardEnc.atleast(lits=lits, bound=3, top_id=I.top, encoding=EncType.seqcounter)
    for c in enc.clauses: I.S.add_clause(c)
    return I.solve()
for D in map(int, sys.argv[1:]):
    found = []
    for T in (6*D + 8, 8*D, 11*D, 14*D):
        for s in sorted({0, (T - 5*D)//2, T + 1 - 5*D}):
            for z in range(3):
                if bad(D, T, s, z): found.append((T, s, z))
    print(f"D={D}: counterexamples {found}", flush=True)
