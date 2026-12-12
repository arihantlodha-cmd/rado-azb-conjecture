"""Cauchy-Davenport route to Lemma P. In Z_2a: C = L0 u M u L2 (fold), M+F, (L2\{t})-t should be pairwise disjoint.
Then |C| <= a+1. Check the two unproven disjointness conditions on diverse valid S:
 (6) M+F hits L0+2a   (7) M+F hits 2a-t+(L2\{t}).  Also report |F| >= |L0| (always true)."""
import sys, random
from hlspan import build
from pysat.card import CardEnc, EncType
a = int(sys.argv[1]); samples = int(sys.argv[2]); kmin = a - int(sys.argv[3]); random.seed(13)
tot6 = tot7 = 0
for t in range(1, a):
    n = 2*a + t + 1; sig = n - 1; seen = set(); c6 = c7 = 0
    for s in range(samples):
        S, x, top = build(a, 10**6, n)
        enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=kmin, top_id=top, encoding=EncType.seqcounter)
        for cl in enc.clauses: S.add_clause(cl)
        ass = [x(i) if random.random() < 0.5 else -x(i) for i in random.sample(range(1, n-1), 4)]
        if not S.solve(assumptions=ass): continue
        P = frozenset(i for i in range(n) if S.get_model()[i] > 0)
        if P in seen: continue
        seen.add(P)
        L0 = [p for p in P if p < t]; L2 = [p - 2*a for p in P if p > 2*a]; M = [p for p in P if t < p < 2*a]
        F = {b - al for b in L2 for al in L0 if b > al}
        MF = {m + f for m in M for f in F}
        h6 = MF & {al + 2*a for al in L0}; h7 = MF & {2*a - t + b for b in L2 if b != t}
        if h6: c6 += 1
        if h7: c7 += 1
        if (h6 or h7) and c6 + c7 <= 2: print(f"  t={t} collision6={sorted(h6)} collision7={sorted(h7)} S={sorted(P)}")
    tot6 += c6; tot7 += c7
    print(f"a={a} t={t}: {len(seen)} S, collisions (6):{c6} (7):{c7}", flush=True)
