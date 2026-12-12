"""Print extremal configurations: no (G), every h-window 3-coloured, length T."""
import sys
from core import Inst
D, T, h = map(int, sys.argv[1:4])
I = Inst(50, 3, D, T, G=())
for s in range(0, T + 2 - h):
    for k in range(3): I.S.add_clause([I.F(j,k) for j in range(s, s+h)])
print("SAT" if I.solve() else "UNSAT")
if hasattr(I, 'f'):
    print("f  :", ''.join(map(str, I.f)))
    print("psi:", ''.join(map(str, I.psi[1:])))
    for k in range(3):
        A = [j for j in range(T+1) if I.f[j] == k]; print(f" A_{k} ({len(A)}):", A)
