"""Identity: |S| = (2a+1+|L0|+|B|-U)/2, U = #t-edges (x,x+t) with x,x+t not in S. So Lemma P <=> U >= |L0|+|B|-1.
Print L0, B, uncovered edges for tight sets (|S| = a+1) to guess an injection."""
import sys, random
from hlspan import build
from pysat.card import CardEnc, EncType
a = int(sys.argv[1]); t = int(sys.argv[2]); k = int(sys.argv[3]); samples = int(sys.argv[4]); random.seed(int(sys.argv[5]))
n = 2*a + t + 1; sig = n - 1; seen = set()
for s in range(samples):
    S, x, top = build(a, 10**6, n)
    enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=k, top_id=top, encoding=EncType.seqcounter)
    for cl in enc.clauses: S.add_clause(cl)
    ass = [x(i) if random.random() < 0.5 else -x(i) for i in random.sample(range(1, n-1), 4)]
    if not S.solve(assumptions=ass): continue
    P = frozenset(i for i in range(n) if S.get_model()[i] > 0)
    if P in seen: continue
    seen.add(P)
    L0 = sorted(p for p in P if p < t); B = sorted(p - 2*a for p in P if p > 2*a)
    U = [p for p in range(0, sig - t + 1) if p not in P and p + t not in P]
    assert len(P) == (2*a + 1 + len(L0) + len(B) - len(U)) // 2
    print(f"|S|={len(P)} L0={L0} B={B} need>={len(L0)+len(B)-1} U-starts={U}  S={sorted(P)}")
    if len(seen) >= 8: break
