"""Window light lemma: for (f,psi) on [0,T] with (P), psi([1,D-1])={0,1}, psi(D)=2 (no (G)),
is it impossible that both colours 0,1 occur >= k+1 times in f([m,T-m])?  UNSAT = lemma holds.
Usage: winlight.py D T [k=2] [m=2]"""
import sys, time
from core import Inst
from pysat.card import CardEnc, EncType
D, T = int(sys.argv[1]), int(sys.argv[2])
k = int(sys.argv[3]) if len(sys.argv) > 3 else 2
m = int(sys.argv[4]) if len(sys.argv) > 4 else 2
t0 = time.time()
I = Inst(50, 3, D, T, G=()); top = I.top
for c in (0, 1):
    enc = CardEnc.atleast(lits=[I.F(j,c) for j in range(m, T-m+1)], bound=k+1, top_id=top, encoding=EncType.seqcounter)
    top = max(top, enc.nv)
    for cl in enc.clauses: I.S.add_clause(cl)
r = I.solve()
print(f"D={D} T={T} k={k} m={m}: {'SAT (lemma fails)' if r else 'UNSAT (lemma holds)'} {time.time()-t0:.1f}s", flush=True)
if r: print("  f:", "".join(map(str, I.f))); print("  psi:", "".join(map(str, I.psi[1:])))
