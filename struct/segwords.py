"""Collect the words (row-sets + wrap marks) of bad segments (2,1,...,1,2 along +t without an empty column)."""
import sys, random
from math import gcd
from collections import Counter
from hlspan import build
from pysat.card import CardEnc, EncType
a = int(sys.argv[1]); samples = int(sys.argv[2]); kmin = a - int(sys.argv[3]); random.seed(int(sys.argv[4]))
words = Counter(); multi = 0
for t in range(1, a):
    n = 2*a + t + 1; seen = set()
    for s in range(samples):
        S, x, top = build(a, 10**6, n)
        enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=kmin, top_id=top, encoding=EncType.seqcounter)
        for cl in enc.clauses: S.add_clause(cl)
        ass = [x(i) if random.random() < 0.5 else -x(i) for i in random.sample(range(1, n-1), 4)]
        if not S.solve(assumptions=ass): continue
        P = frozenset(i for i in range(n) if S.get_model()[i] > 0)
        if P in seen: continue
        seen.add(P)
        R = lambda c: "".join(str(r) for r in range(3) if r*a + c in P) or "-"
        w = lambda c: len(R(c).strip("-"))
        g = gcd(a, t); nb = 0
        for c0 in range(g):
            cyc = [(c0 + i*t) % a for i in range(a // g)]; L = len(cyc)
            twos = [i for i, c in enumerate(cyc) if w(c) == 2]
            for j, i in enumerate(twos):
                nxt = twos[(j + 1) % len(twos)] if len(twos) > 1 else i + L
                if nxt <= i: nxt += L
                seg = [cyc[k % L] for k in range(i, nxt + 1)]
                if any(w(c) == 0 for c in seg[1:-1]): continue
                nb += 1
                lab = []
                for c in seg:
                    tag = "@0" if c == 0 else ("@t" if c == t else "")
                    lab.append(R(c) + tag + ("|" if c + t >= a else ""))
                words[(t > a/2, " ".join(lab[:-1]) + " " + lab[-1].rstrip("|"))] += 1
        multi += nb > 1
print(f"a={a}: sets with >1 bad segment: {multi}")
for (big, wd), c in sorted(words.items(), key=lambda kv: -kv[1])[:40]: print(f"  {'t>a/2' if big else 't<=a/2'}  {wd:40s} x{c}")
