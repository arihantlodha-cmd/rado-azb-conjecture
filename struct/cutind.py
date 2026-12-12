# Induction-by-cut test for Lemma P.
# S valid for (a,t): S in [0,2a+t], 0,2a+t in S, Delta(S) and Delta(S)+2a disjoint.
# Cut: remove window [c,c+2j) with |S cap W| <= j, shift right part by -2j; new a* = a-j, need t <= a*-1, S* valid.
import random, sys
def diffs(S):
    S = sorted(S); return {y - x for i, x in enumerate(S) for y in S[i+1:]}
def valid(S, a, t):
    s = 2*a + t
    if 0 not in S or s not in S or max(S) > s or min(S) < 0: return False
    D = diffs(S); return not any(d + 2*a in D for d in D)
def cuts(S, a, t):
    s = 2*a + t; out = []
    for j in range(1, a - t):
        for c in range(1, s - 2*j + 1):
            W = [x for x in S if c <= x < c + 2*j]
            if len(W) > j: continue
            S2 = {x for x in S if x < c} | {x - 2*j for x in S if x >= c + 2*j}
            if valid(S2, a - j, t): out.append((j, c, len(W))); 
        if out: return out
    return out
def randmax(a, t, rng):
    s = 2*a + t; S = {0, s}; order = list(range(1, s)); rng.shuffle(order)
    for x in order:
        if valid(S | {x}, a, t): S.add(x)
    return S
if __name__ == "__main__":
    rng = random.Random(1)
    for a in range(5, int(sys.argv[1]) + 1):
        for t in range(1, (a - 1)//2 + 1):     # a >= 2t+1 so some j=t... any j < a-t
            fails = 0; n = 0; tight_fail = 0
            for it in range(300):
                S = randmax(a, t, rng); n += 1
                if not cuts(S, a, t):
                    fails += 1
                    if len(S) >= a: tight_fail += 1; ex = sorted(S)
            if fails: print(f"a={a} t={t}: no cut in {fails}/{n}; with |S|>=a: {tight_fail}", (ex if tight_fail else ""), flush=True)
    print("done")
