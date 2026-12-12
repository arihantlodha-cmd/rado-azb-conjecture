"""Along +t cycles of Z_a: segments between consecutive two-point columns. Claim: every segment contains an empty column,
except at most one segment overall, and an exceptional segment passes through column 0 or column t.
Exhaustive-ish via SAT sampling of valid S with |S| >= kmin."""
import sys, random
from math import gcd
from hlspan import build
from pysat.card import CardEnc, EncType
def analyse(P, a, t):
    w = lambda c: sum((r*a + c) in P for r in range(3))
    g = gcd(a, t); bad = []
    for c0 in range(g):
        cyc = [(c0 + i*t) % a for i in range(a // g)]
        twos = [i for i, c in enumerate(cyc) if w(c) == 2]
        L = len(cyc)
        for j, i in enumerate(twos):
            nxt = twos[(j + 1) % len(twos)] if len(twos) > 1 else i + L
            if nxt <= i: nxt += L
            mids = [cyc[k % L] for k in range(i + 1, nxt)]
            if not any(w(c) == 0 for c in mids): bad.append((cyc[i], mids))
    return bad
a = int(sys.argv[1]); samples = int(sys.argv[2]); kmin = a - int(sys.argv[3]); random.seed(int(sys.argv[4]))
for t in range(1, a):
    n = 2*a + t + 1; seen = set(); nbad = {}; spec_fail = 0; ex = None
    for s in range(samples):
        S, x, top = build(a, 10**6, n)
        enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=kmin, top_id=top, encoding=EncType.seqcounter)
        for cl in enc.clauses: S.add_clause(cl)
        ass = [x(i) if random.random() < 0.5 else -x(i) for i in random.sample(range(1, n-1), 4)]
        if not S.solve(assumptions=ass): continue
        P = frozenset(i for i in range(n) if S.get_model()[i] > 0)
        if P in seen: continue
        seen.add(P)
        bad = analyse(P, a, t); nbad[len(bad)] = nbad.get(len(bad), 0) + 1
        for c, mids in bad:
            if 0 not in mids and t not in mids and c not in (0, t):
                spec_fail += 1; ex = ex or (sorted(P), c, mids)
    print(f"a={a} t={t}: {len(seen)} S; #bad-segments histogram {dict(sorted(nbad.items()))}; non-special bad {spec_fail} {ex or ''}", flush=True)
