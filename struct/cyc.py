"""Row-sets R_c along +t cycles of Z_a for valid S (Lemma P). Print cycles for sets with |S| >= a (tight-ish)."""
import sys, random
from math import gcd
from hlspan import build
from pysat.card import CardEnc, EncType
a = int(sys.argv[1]); t = int(sys.argv[2]); k = int(sys.argv[3]); samples = int(sys.argv[4]); random.seed(int(sys.argv[5]) if len(sys.argv) > 5 else 1)
n = 2*a + t + 1; seen = set(); shown = 0
for s in range(samples):
    S, x, top = build(a, 10**6, n)
    enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=k, top_id=top, encoding=EncType.seqcounter)
    for cl in enc.clauses: S.add_clause(cl)
    ass = [x(i) if random.random() < 0.5 else -x(i) for i in random.sample(range(1, n-1), 4)]
    if not S.solve(assumptions=ass): continue
    P = frozenset(i for i in range(n) if S.get_model()[i] > 0)
    if P in seen: continue
    seen.add(P); shown += 1
    lab = lambda c: "".join(str(r) for r in range(3) if r*a + c in P) or "-"
    g = gcd(a, t); cyc = []
    for c0 in range(g):
        c = c0; seq = []
        for _ in range(a // g):
            seq.append(lab(c) + ("|" if c + t >= a else "")); c = (c + t) % a
        cyc.append(" ".join(seq))
    print(f"|S|={len(P)} S={sorted(P)}"); [print("    " + z) for z in cyc]
    if shown >= 6: break
