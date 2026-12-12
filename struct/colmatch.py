"""Hypothesis: two-point columns (minus the exception: 01-col 0 or 12-col t) can be matched injectively into empty columns,
each c matched to c+t or c-t (mod a). Test on diverse valid S (any size >= kmin)."""
import sys, random
from hlspan import build
from pysat.card import CardEnc, EncType
def match(a, t, S):
    w = lambda c: sum((c + r*a) in S for r in range(3))
    two = []
    for c in range(a):
        if c in S and c + a in S: two.append(c)
        elif c + a in S and c + 2*a in S: two.append(c)
    emp = {c for c in range(a) if w(c) == 0}
    adj = {c: [d for d in {(c + k*t) % a for k in OFFS} if d in emp] for c in two}
    m = {}
    def aug(c, seen):
        for d in adj[c]:
            if d in seen: continue
            seen.add(d)
            if d not in m or aug(m[d], seen): m[d] = c; return True
        return False
    matched = sum(1 for c in two if aug(c, set()))
    return matched >= len(two) - 1, two, sorted(emp)
OFFS = [int(v) for v in sys.argv[4].split(",")]
a = int(sys.argv[1]); samples = int(sys.argv[2]); kmin = a - int(sys.argv[3]); random.seed(5)
for t in range(1, a):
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
        ok, two, emp = match(a, t, pos)
        if not ok:
            fails += 1
            if fails <= 2: print(f"  t={t} FAIL two={two} empty={emp} S={sorted(pos)}")
    print(f"a={a} t={t}: {len(seen)} distinct S (|S|>={kmin}), matching failures {fails}", flush=True)
