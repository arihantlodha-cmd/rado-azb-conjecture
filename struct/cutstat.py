import random, sys
from collections import Counter
from cutind import valid, randmax
def cuts_all(S, a, t):
    s = 2*a + t; out = []
    for j in range(1, a - t):
        for c in range(1, s - 2*j + 1):
            W = [x for x in S if c <= x < c + 2*j]
            if len(W) > j: continue
            S2 = {x for x in S if x < c} | {x - 2*j for x in S if x >= c + 2*j}
            if valid(S2, a - j, t): out.append((j, c, len(W)))
    return out
rng = random.Random(2)
for a in range(5, int(sys.argv[1]) + 1):
    for t in range(1, a - 1):
        minj = Counter(); fails = 0; tf = 0; ex = None
        for it in range(150):
            S = randmax(a, t, rng); cs = cuts_all(S, a, t)
            if not cs:
                fails += 1
                if len(S) >= a: tf += 1; ex = sorted(S)
            else: minj[min(j for j, c, w in cs)] += 1
        print(f"a={a} t={t}: min j dist {dict(sorted(minj.items()))} fails {fails} (|S|>=a: {tf}) {ex if ex else ''}", flush=True)
