"""No (G). Force f on [0,W] to avoid colour z, length T. Sample solutions with random extra assumptions; print f."""
import sys, random
from core import Inst
D, T, W, z, nsamp = map(int, sys.argv[1:6])
random.seed(1)
I = Inst(50, 3, D, T, G=())
for j in range(W+1): I.S.add_clause([-I.F(j, z)])
shown = 0
for t in range(200):
    assum = [I.F(j, random.randrange(3)) for j in random.sample(range(W+1, T+1), 3)]
    if I.solve(assum):
        print(''.join(map(str, I.f)), " psi<=2D:", ''.join(map(str, I.psi[1:2*D+1])), " A_z:", [j for j in range(T+1) if I.f[j] == z])
        shown += 1
        if shown >= nsamp: break
print("total SAT samples", shown)
