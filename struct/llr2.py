import sys
from core import Inst
from pysat.card import CardEnc, EncType
D, T, c, n = map(int, sys.argv[1:5]); k = int(sys.argv[5]) if len(sys.argv) > 5 else 3
I = Inst(50, 3, D, T, G=()); top = I.top
I.S.add_clause([I.P(1, 0)])
enc = CardEnc.atleast(lits=[I.F(j,c) for j in range(2, T-1)], bound=k, top_id=top, encoding=EncType.seqcounter)
for cl in enc.clauses: I.S.add_clause(cl)
for t in range(n):
    if not I.solve(): print("UNSAT"); break
    print("f:", "".join(map(str, I.f)), " psi:", "".join(map(str, I.psi[1:D+1])), [I.f.count(x) for x in range(3)])
    I.S.add_clause([-I.F(j, I.f[j]) for j in range(T+1)])
