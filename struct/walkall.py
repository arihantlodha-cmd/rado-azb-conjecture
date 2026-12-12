"""Enumerate ALL bad walks (two-point, singles..., two-point along +t; W = {0,sigma} u walk valid), special or not.
Then test Claim Q exactly: no two column-disjoint bad walks (or sharing an end two-point column consistently) are jointly valid."""
import sys
from collections import Counter
a = int(sys.argv[1]); ts = list(map(int, sys.argv[2:])) if len(sys.argv) > 2 else range(1, a)
def valid(W):
    L = sorted(W); D = set()
    for i in range(len(L)):
        for j in range(i + 1, len(L)): D.add(L[j] - L[i])
    return not any(d + 2*a in D for d in D)
for t in ts:
    sig = 2*a + t
    rows = lambda c: [0, 1, 2] if c <= t else [0, 1]
    two_sets = lambda c: [(0, 1), (1, 2)] if c <= t else [(0, 1)]
    base = {0, sig}
    def colpts(c, R): return {c + r*a for r in R}
    def consistent(c, R):   # column c with exactly rows R must agree with base points
        pts = colpts(c, R)
        for p in base:
            if p % a == c and p not in pts: return False
        return True
    walks = []
    def dfs(c, W, cols, path):
        n = (c + t) % a
        if n in cols and not (len(path) > 1 and n == path[0][0]): return
        for R in two_sets(n):
            if not consistent(n, R): continue
            if n == path[0][0] and R != path[0][1]: continue
            W2 = W | colpts(n, R)
            if valid(W2): walks.append((tuple(path + [(n, R)]), frozenset(W2)))
        if n in cols: return
        for r in rows(n):
            if not consistent(n, (r,)): continue
            W2 = W | {n + r*a}
            if valid(W2): dfs(n, W2, cols | {n}, path + [(n, (r,))])
    for c0 in range(a):
        for R in two_sets(c0):
            if not consistent(c0, R): continue
            W = base | colpts(c0, R)
            if valid(W): dfs(c0, W, {c0}, [(c0, R)])
    lens = Counter(len(w) - 1 for w, _ in walks)
    # pairwise joint validity with column-consistency
    bad_pairs = 0; ex = None
    for i in range(len(walks)):
        for j in range(i + 1, len(walks)):
            (p1, W1), (p2, W2) = walks[i], walks[j]
            d1 = dict(p1); d2 = dict(p2)
            interior1 = {c for c, _ in p1[1:-1]}; interior2 = {c for c, _ in p2[1:-1]}
            if interior1 & set(d2) or interior2 & set(d1): continue   # segments must not overlap in interiors
            if any(d1[c] != d2[c] for c in set(d1) & set(d2)): continue
            U = W1 | W2
            # columns of each walk must keep exact content in the union
            ok = all({p for p in U if p % a == c} == colpts(c, R) for c, R in list(p1) + list(p2))
            if ok and valid(U): bad_pairs += 1; ex = ex or (p1, p2)
    print(f"a={a} t={t}: {len(walks)} bad walks, lengths {dict(sorted(lens.items()))}; jointly valid pairs: {bad_pairs} {ex or ''}", flush=True)
