"""Claim Q': every bad segment (two-point ... two-point along +t, no empty column between) contains the cycle edge 0 -> t."""
import sys, random
from math import gcd
from hlspan import build
from pysat.card import CardEnc, EncType
def bad_segments(P, a, t):
    w = lambda c: sum((r*a + c) in P for r in range(3))
    g = gcd(a, t); out = []
    for c0 in range(g):
        cyc = [(c0 + i*t) % a for i in range(a // g)]; L = len(cyc)
        twos = [i for i, c in enumerate(cyc) if w(c) == 2]
        for j, i in enumerate(twos):
            nxt = twos[(j + 1) % len(twos)] if len(twos) > 1 else i + L
            if nxt <= i: nxt += L
            seg = [cyc[k % L] for k in range(i, nxt + 1)]
            if not any(w(c) == 0 for c in seg[1:-1]): out.append(seg)
    return out
a = int(sys.argv[1]); samples = int(sys.argv[2]); kmin = a - int(sys.argv[3]); random.seed(int(sys.argv[4]))
for t in range(1, a):
    n = 2*a + t + 1; seen = set(); viol = 0; ex = None; multi = 0
    for s in range(samples):
        S, x, top = build(a, 10**6, n)
        enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=kmin, top_id=top, encoding=EncType.seqcounter)
        for cl in enc.clauses: S.add_clause(cl)
        ass = [x(i) if random.random() < 0.5 else -x(i) for i in random.sample(range(1, n-1), 4)]
        if not S.solve(assumptions=ass): continue
        P = frozenset(i for i in range(n) if S.get_model()[i] > 0)
        if P in seen: continue
        seen.add(P)
        segs = bad_segments(P, a, t); multi += len(segs) > 1
        for seg in segs:
            if not any(seg[i] == 0 and seg[i+1] == t for i in range(len(seg) - 1)):
                viol += 1; ex = ex or (sorted(P), seg)
    print(f"a={a} t={t} ({'t<a/2' if 2*t < a else 't>=a/2'}): {len(seen)} S; >1 bad: {multi}; bad without edge 0->t: {viol} {ex or ''}", flush=True)
