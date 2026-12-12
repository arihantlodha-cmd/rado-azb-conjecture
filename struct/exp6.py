"""No (G). If f avoids colour z on [s, s+W], can colour z still occur >= 3 times in [0,T]?"""
import sys
from core import Inst
from pysat.card import CardEnc, EncType
D, T, W, s = map(int, sys.argv[1:5])
for z in range(3):
    I = Inst(50, 3, D, T, G=())
    for j in range(s, s+W+1): I.S.add_clause([-I.F(j, z)])
    enc = CardEnc.atleast(lits=[I.F(j, z) for j in range(T+1)], bound=3, top_id=I.top, encoding=EncType.seqcounter)
    for c in enc.clauses: I.S.add_clause(c)
    r = I.solve()
    print(f"D={D} T={T} z-free window [{s},{s+W}] z={z}: >=3 z-points {'SAT' if r else 'UNSAT'}", flush=True)
    if r: print("  f:", ''.join(map(str, I.f)))
