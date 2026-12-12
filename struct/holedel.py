"""Induction test: for valid S (span 2a+t, t>=2), is there a hole p (0<p<sigma, p not in S) whose deletion
(shift everything right of p left by 1) keeps Delta(S') disjoint from Delta(S')+2a ?  Sample diverse valid S."""
import sys, random
from hlspan import build
from pysat.card import CardEnc, EncType
def valid(S, a):
    D = set(y - x for x in S for y in S if y > x)
    return not any((v + 2*a) in D for v in D)
def deletable(S, a, sigma):
    out = []
    for p in range(1, sigma):
        if p in S: continue
        S2 = [x if x < p else x - 1 for x in S]
        if valid(S2, a): out.append(p)
    return out
a = int(sys.argv[1]); samples = int(sys.argv[2]); kmin = a - int(sys.argv[3]); random.seed(9)
for t in range(2, a):
    n = 2*a + t + 1; seen = set(); fails = 0
    for s in range(samples):
        S, x, top = build(a, 10**6, n)
        enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=kmin, top_id=top, encoding=EncType.seqcounter)
        for cl in enc.clauses: S.add_clause(cl)
        ass = [x(i) if random.random() < 0.5 else -x(i) for i in random.sample(range(1, n-1), 4)]
        if not S.solve(assumptions=ass): continue
        pos = frozenset(i for i in range(n) if S.get_model()[i] > 0)
        if pos in seen: continue
        seen.add(pos)
        if not deletable(sorted(pos), a, n - 1):
            fails += 1
            if fails <= 2: print(f"  t={t} NO deletable hole, |S|={len(pos)} S={sorted(pos)}")
    print(f"a={a} t={t}: {len(seen)} distinct S, no-deletable-hole cases {fails}", flush=True)
