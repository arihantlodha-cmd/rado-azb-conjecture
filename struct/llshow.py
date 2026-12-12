import sys
from core import Inst
from pysat.card import CardEnc, EncType
D, T, m, n = map(int, sys.argv[1:5])
I = Inst(50, 3, D, T, G=()); top = I.top
for c in (0, 1):
    enc = CardEnc.atleast(lits=[I.F(j,c) for j in range(m, T-m+1)], bound=3, top_id=top, encoding=EncType.seqcounter)
    top = max(top, enc.nv)
    for cl in enc.clauses: I.S.add_clause(cl)
for t in range(n):
    if not I.solve(): print("UNSAT"); break
    print("f  :", "".join(map(str, I.f)), " psi[1..D]:", "".join(map(str, I.psi[1:D+1])))
    I.S.add_clause([-I.F(j, I.f[j]) for j in range(T+1)])
