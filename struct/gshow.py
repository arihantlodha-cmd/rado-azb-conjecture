import sys
from core import Inst
a, b, D, T, n = map(int, sys.argv[1:6])
I = Inst(a, b, D, T, G=(1, 2))
for t in range(n):
    if not I.solve(): print("UNSAT"); break
    f, psi = I.f, I.psi
    print("f  :", "".join(map(str, f)), " counts", [f.count(k) for k in range(3)])
    print("psi:", "".join(map(str, psi[1:])), f" psi(b)={psi[b]} psi(2b)={psi[2*b]}")
    I.S.add_clause([-I.F(j, f[j]) for j in range(T+1)])
