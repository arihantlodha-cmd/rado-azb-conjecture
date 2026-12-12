import random, sys
from collections import Counter
from cutind import valid, randmax
def reductions(S, a, t, first=True):
    s = 2*a + t; out = []
    # R2: remove empty window of length j anywhere strictly inside, t -> t-j
    for j in range(1, t):
        for c in range(1, s - j + 1):
            if any(c <= x < c + j for x in S): continue
            S2 = {x for x in S if x < c} | {x - j for x in S if x >= c + j}
            if valid(S2, a, t - j):
                out.append(("R2", j, c))
                if first: return out
    # R1: remove [c,c+2j) with <= j points, a -> a-j
    for j in range(1, a - t):
        for c in range(1, s - 2*j + 1):
            W = [x for x in S if c <= x < c + 2*j]
            if len(W) > j: continue
            S2 = {x for x in S if x < c} | {x - 2*j for x in S if x >= c + 2*j}
            if valid(S2, a - j, t):
                out.append(("R1", j, c))
                if first: return out
    return out
if __name__ == "__main__":
    rng = random.Random(3)
    for a in range(4, int(sys.argv[1]) + 1):
        for t in range(2, a):
            kinds = Counter(); fails = []
            for it in range(int(sys.argv[2])):
                S = randmax(a, t, rng); r = reductions(S, a, t)
                if not r: fails.append((len(S), sorted(S)))
                else: kinds[r[0][0]] += 1
            msg = f"a={a} t={t}: {dict(kinds)}"
            if fails:
                fails.sort(reverse=True); msg += f"  FAIL {len(fails)} e.g. |S|={fails[0][0]} {fails[0][1]}"
            print(msg, flush=True)
