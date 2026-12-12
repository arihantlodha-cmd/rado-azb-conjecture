import sys
from core import Inst
D, w, T = map(int, sys.argv[1:4]); n = int(sys.argv[4]) if len(sys.argv) > 4 else 3
I = Inst(50, 3, D, T, G=())
for s in range(0, T + 2 - w):
    for k in range(3): I.S.add_clause([I.F(j,k) for j in range(s, s+w)])
for t in range(n):
    if not I.solve(): print("UNSAT"); break
    print("f  :", "".join(map(str, I.f)))
    print("psi:", "".join(map(str, I.psi[1:min(T,4*D)+1])), " counts", [I.f.count(k) for k in range(3)])
    I.S.add_clause([-I.F(j, I.f[j]) for j in range(T+1)])
