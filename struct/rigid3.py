"""No (G). Colour k has 3 points p1<p2<p3 in [D,T-D] with p2-p1 >= S and p3-p2 >= S (for every k)?"""
import sys
from core import Inst
D, T, S = map(int, sys.argv[1:4])
I = Inst(50, 3, D, T, G=())
for k in range(3):
    # first(j): some k-point at position <= j ; encode via chain of positions
    lo, hi = D, T - D
    # choose p1, p2, p3 via selector vars
    sel = {}
    for t in range(3):
        sel[t] = [I.new() for _ in range(lo, hi+1)]
        I.S.add_clause(sel[t])
        for idx, j in enumerate(range(lo, hi+1)): I.S.add_clause([-sel[t][idx], I.F(j, k)])
    for i1, j1 in enumerate(range(lo, hi+1)):
        for t in range(2):
            for i2, j2 in enumerate(range(lo, hi+1)):
                if j2 - j1 < S: I.S.add_clause([-sel[t][i1], -sel[t+1][i2]])
r = I.solve()
print(f"D={D} T={T} spread S={S}: {'SAT' if r else 'UNSAT'}")
if r:
    print(" f:", ''.join(map(str, I.f)))
