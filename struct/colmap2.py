"""Improved column map with diverse sampling. type01 c -> c+t if c+t<a else c-t ; type12 c -> c+a-t.
Report: failures (non-empty target / collision) and >1 exception, by t, for random valid S with |S| >= a-1."""
import sys, random
from hlspan import build
from pysat.card import CardEnc, EncType
def check(a, t, S):
    w = lambda c: sum((c + r*a) in S for r in range(3))
    img = {}; fails = []; exc = 0
    for c in range(a):
        if c in S and c + a in S:
            if c == 0: exc += 1; continue
            d = c + t if c + t < a else c - t
            kind = "01+" if c + t < a else "01-"
        elif c + a in S and c + 2*a in S:
            if c == t: exc += 1; continue
            d = c + a - t; kind = "12"
        else: continue
        if not (0 <= d < a) or w(d) != 0: fails.append((kind, c, d, "nonempty")); continue
        if d in img: fails.append((kind, c, img[d], "collide")); continue
        img[d] = (kind, c)
    return exc, fails
a = int(sys.argv[1]); samples = int(sys.argv[2]); kmin = a - int(sys.argv[3]); random.seed(11)
for t in range(1, a):
    n = 2*a + t + 1; bad = {}; exc2 = 0; seen = set()
    for s in range(samples):
        S, x, top = build(a, 10**6, n)
        enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=kmin, top_id=top, encoding=EncType.seqcounter)
        for cl in enc.clauses: S.add_clause(cl)
        ass = [x(i) if random.random() < 0.5 else -x(i) for i in random.sample(range(1, n-1), 4)]
        if not S.solve(assumptions=ass): continue
        pos = frozenset(i for i in range(n) if S.get_model()[i] > 0)
        if pos in seen: continue
        seen.add(pos)
        exc, fails = check(a, t, pos)
        if exc > 1: exc2 += 1
        for f in fails:
            key = (f[0], f[3]); bad[key] = bad.get(key, 0) + 1
            if bad[key] == 1: print(f"  t={t} {f} S={sorted(pos)}")
    print(f"a={a} t={t}: {len(seen)} distinct S, failures {bad}, two-exceptions {exc2}", flush=True)
