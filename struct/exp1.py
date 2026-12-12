"""Without (G): can every window of length w (inside [0,T]) contain all three f-colours?"""
import sys
from core import Inst
D, T = int(sys.argv[1]), int(sys.argv[2])
for w in map(int, sys.argv[3:]):
    I = Inst(50, 3, D, T, G=())
    for s in range(0, T + 2 - w):
        for k in range(3): I.S.add_clause([I.F(j,k) for j in range(s, s+w)])
    r = I.solve()
    print(f"noG D={D} T={T} every {w}-window has 3 colours: {'SAT' if r else 'UNSAT'}", flush=True)
    if r: print("  f:", ''.join(map(str, I.f))); print("  psi:", ''.join(map(str, I.psi[1:])))
